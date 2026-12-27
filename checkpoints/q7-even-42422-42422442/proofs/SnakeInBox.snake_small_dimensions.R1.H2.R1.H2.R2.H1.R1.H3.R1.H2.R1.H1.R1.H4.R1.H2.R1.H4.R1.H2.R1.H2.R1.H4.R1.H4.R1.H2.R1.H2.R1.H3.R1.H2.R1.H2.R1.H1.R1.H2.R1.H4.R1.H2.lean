import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1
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
private def s28928 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 8264852992934283558928) (lf 155655) (lf 155655)) (node (lf 57728185999399) (lf 109963242962996) (lf 57728185999399) (lf 57728185999399)) (node (lf 5436416069) (lf 81373390077966) (lf 5436416069) (lf 5436416069)) (lf 1153054011597586640)) (node (node (lf 13490004103) (lf 8264898036627138740254) (lf 13490004103) (lf 13490004103)) (node (lf 1071961176664260774) (lf 139650862661696) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 62128917192721) (lf 1153022670682914852) (lf 62128917192721) (lf 62128917192721)) (lf 3162371)) (node (node (lf 44531361898505) (lf 7084324435803647606824) (lf 44531361898505) (lf 44531361898505)) (node (lf 9076653869361651826838) (lf 936833943771676680) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1549291054145634376) (lf 1153029269094957112) (lf 1549291054145634376) (lf 1549291054145634376)) (lf 3457327)) (node (node (lf 101165137297544) (lf 9371864818334892130348) (lf 101165137297544) (lf 101165137297544)) (node (lf 8523341879) (lf 91268592222216) (lf 8523341879) (lf 8523341879)) (lf 1908935) (lf 3391859))) (node (node (node (lf 2483101701) (lf 7822194185559232315408) (lf 2483101701) (lf 2483101701)) (node (lf 828755251310133384) (lf 9371909858729212428340) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 114912455598217) (lf 1153035863346249742) (lf 114912455598217) (lf 114912455598217)) (lf 17114783959)) (node (node (lf 13624270987) (lf 7084360459103108497438) (lf 13624270987) (lf 13624270987)) (node (lf 1482805) (lf 117661166649416) (lf 1482805) (lf 1482805)) (node (lf 1080987069898621072) (lf 1153022670817132582) (lf 1080987069898621072) (lf 1080987069898621072)) (lf 3293449)) (node (node (lf 12013723795) (lf 7527172394363048755240) (lf 12013723795) (lf 12013723795)) (node (lf 106115288719529) (lf 747682760361295894) (lf 106115288719529) (lf 106115288719529)) (node (lf 1728715) (lf 8560226106682844512324) (lf 1728715) (lf 1728715)) (lf 3375425)) (node (node (lf 8191210140077751713934) (lf 7084369475098456277038) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1441187619047702584) (lf 8707745983091911983112) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 16175145161) (lf 810734798842003486))) (node (node (node (lf 13221798021) (lf 7379562399781945344016) (lf 13221798021) (lf 13221798021)) (node (lf 59927477723173) (lf 112162400469046) (lf 59927477723173) (lf 59927477723173)) (node (lf 59928551661581) (lf 90170020102166) (lf 59928551661581) (lf 59928551661581)) (lf 1007731)) (node (node (lf 112711552835723) (lf 7379562407478526738462) (lf 112711552835723) (lf 112711552835723)) (node (lf 134702322573477) (lf 8265096220299510841420) (lf 134702322573477) (lf 134702322573477)) (node (lf 134704470204565) (lf 135252279214136) (lf 134704470204565) (lf 134704470204565)) (lf 3293463)) (node (node (lf 954862087049461892) (lf 7896161319033439420456) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 11585104751533025017898) (lf 15570526312) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 1810637) (lf 8781695128555888640080) (lf 1810637) (lf 1810637)) (lf 3391821)) (node (node (lf 29140078338053) (lf 9371846805035894243374) (lf 29140078338053) (lf 29140078338053)) (node (lf 55531042086981) (lf 1153051256106614792) (lf 55531042086981) (lf 55531042086981)) (lf 69826572574827) (lf 12214362166))) (node (node (node (lf 10134610055) (lf 117657408552976) (lf 10134610055) (lf 10134610055)) (node (lf 8707709974640019669132) (lf 9372026953419035902006) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8707854109071898132676) (lf 1153035863883120662) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 1153061708850118878)) (node (node (lf 25840603750411) (lf 116558836432926) (lf 25840603750411) (lf 25840603750411)) (node (lf 65424767508503) (lf 139653010145376) (lf 65424767508503) (lf 65424767508503)) (node (lf 1108007568553951430) (lf 135253889826896) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 3309861)) (node (node (lf 12282159239) (lf 9371756731943835041836) (lf 12282159239) (lf 12282159239)) (node (lf 4094074925) (lf 1044943975603830854) (lf 4094074925) (lf 4094074925)) (lf 17248821471) (lf 3408225)) (node (node (lf 88858040197222780681601030) (lf 9371909855430677545006) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 12027664485213765386246) (lf 135249326424076) (lf 12027664485213765386246) (lf 12027664485213765386246)) (lf 1657386792662171752) (lf 14362001475)))) (node (node (node (node (lf 548883) (lf 6420223621556246741008) (lf 548883) (lf 548883)) (node (lf 57727112224777) (lf 7896125296833490157620) (lf 57727112224777) (lf 57727112224777)) (node (lf 57729259970569) (lf 107761669537806) (lf 57729259970569) (lf 57729259970569)) (lf 7852679253)) (node (node (lf 13490004101) (lf 7822194193255813709854) (lf 13490004101) (lf 13490004101)) (node (lf 8781505959233624260750) (lf 9371900858127027437632) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 132505178579145) (lf 1153049058962374692) (lf 132505178579145) (lf 132505178579145)) (lf 3260675)) (node (node (lf 1225023080250851336) (lf 8264925063722461151272) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 31339772813353) (lf 9396248588) (lf 31339772813353) (lf 31339772813353)) (node (lf 778315) (lf 9002947957855609290808) (lf 778315) (lf 778315)) (lf 3391797)) (node (node (lf 156134677839884) (lf 131952938975276) (lf 156134677839884) (lf 156134677839884)) (node (lf 12953575607) (lf 107761266884616) (lf 12953575607) (lf 12953575607)) (lf 1958055) (lf 3449251))) (node (node (node (lf 2483200005) (lf 95667175669776) (lf 2483200005) (lf 2483200005)) (node (lf 1044936279962452104) (lf 7379562420672666271798) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 936859236700815496) (lf 101165002326036) (lf 936859236700815496) (lf 936859236700815496)) (lf 139654554370230)) (node (node (lf 1140957195) (lf 8264952079822667284510) (lf 1140957195) (lf 1140957195)) (node (lf 64324987412517) (lf 7896161336625625464904) (lf 64324987412517) (lf 64324987412517)) (node (lf 14295916691) (lf 9076734924254977064998) (lf 14295916691) (lf 14295916691)) (lf 3375377)) (node (node (lf 3556941843) (lf 8265042157312772997160) (lf 3556941843) (lf 3556941843)) (node (lf 12953526453) (lf 1071941933532561430) (lf 12953526453) (lf 12953526453)) (node (lf 1810525) (lf 1153035866970128452) (lf 1810525) (lf 1810525)) (lf 3506497)) (node (node (lf 1581201) (lf 8264961095818015064110) (lf 1581201) (lf 1581201)) (node (lf 175926223011896) (lf 8560181037701221892104) (lf 175926223011896) (lf 175926223011896)) (lf 131957033337000) (lf 963857187447791646))) (node (node (node (lf 1543577607) (lf 7527172381168909221904) (lf 1543577607) (lf 1543577607)) (node (lf 11068532857727317475340) (lf 116560447045686) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 100344827939109294114947084) (lf 8560036930209727168534) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 17248919741)) (node (node (lf 112711552835717) (lf 9371810767442782191646) (lf 112711552835717) (lf 112711552835717)) (node (lf 134702859460773) (lf 9371909871923351961676) (lf 134702859460773) (lf 134702859460773)) (node (lf 1098995421161226388) (lf 127556503011396) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 3473693)) (node (node (lf 47832447049751) (lf 9371909852132142661672) (lf 47832447049751) (lf 47832447049751)) (node (lf 1548443) (lf 16510050422) (lf 1548443) (lf 1548443)) (node (lf 6510338079) (lf 9076870055333542608976) (lf 6510338079) (lf 6510338079)) (lf 3342673)) (node (node (lf 88255274414894044026257412) (lf 8265060175009817395246) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 117111747322053) (lf 81373255860236) (lf 117111747322053) (lf 117111747322053)) (lf 1648379043718709294) (lf 12885450816))) (node (node (node (lf 13355901063) (lf 8855391997673941401616) (lf 13355901063) (lf 13355901063)) (node (lf 61026049810471) (lf 7896107289032050409536) (lf 61026049810471) (lf 61026049810471)) (node (lf 8707854107422429315212) (lf 1153012775078117412) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 1148553160883421374)) (node (node (lf 96216999387271) (lf 139648580960286) (lf 96216999387271) (lf 96216999387271)) (node (lf 93694038668630720082395158) (lf 9371909876321398472788) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1108007568553853078) (lf 134155988795496) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 3260711)) (node (node (lf 118209782145171) (lf 9371765739143089799212) (lf 118209782145171) (lf 118209782145171)) (node (lf 12953559213) (lf 9076428662987640897544) (lf 12953559213) (lf 12953559213)) (lf 1153045214564942032) (lf 3539297)) (node (node (lf 100617059377319) (lf 7379517383576880857140) (lf 100617059377319) (lf 100617059377319)) (node (lf 117661167575174) (lf 9076626823570268815372) (lf 117661167575174) (lf 117661167575174)) (lf 141303419363565) (lf 17046683715)))) (node (node (node (node (lf 1204357) (lf 7527028265980833103888) (lf 1204357) (lf 1204357)) (node (lf 10920940896786378440712) (lf 117659824472116) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 7047028745) (lf 130851414065166) (lf 7047028745) (lf 7047028745)) (lf 2023543)) (node (node (lf 13490266249) (lf 9371720695450234617886) (lf 13490266249) (lf 13490266249)) (node (lf 7717953587) (lf 8855446067257749012544) (lf 7717953587) (lf 7717953587)) (node (lf 132505178579089) (lf 127554489745446) (lf 132505178579089) (lf 132505178579089)) (lf 3416479)) (node (node (lf 14026940559) (lf 8264952085320225423400) (lf 14026940559) (lf 14026940559)) (node (lf 3825655849) (lf 698140415144149006) (lf 3825655849) (lf 3825655849)) (node (lf 12765696389844770111562) (lf 9076843020541638803512) (lf 12765696389844770111562) (lf 12765696389844770111562)) (lf 3408183)) (node (node (lf 1279072875734794252) (lf 8265105209906579554348) (lf 1279072875734794252) (lf 1279072875734794252)) (node (lf 12819292319) (lf 130851011411976) (lf 12819292319) (lf 12819292319)) (lf 1908841) (lf 3359103))) (node (node (node (lf 10000343173) (lf 98965710602256) (lf 10000343173) (lf 10000343173)) (node (lf 90068884478223274941366282) (lf 7896071254737473241142) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 7181279307) (lf 7231952420594004721684) (lf 7181279307) (lf 7181279307)) (lf 974953)) (node (node (lf 3020038157) (lf 7379517371482252951582) (lf 3020038157) (lf 3020038157)) (node (lf 93089501971846011145191444) (lf 9371954905720602493000) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 46734814781461) (lf 1153049059096592422) (lf 46734814781461) (lf 46734814781461)) (lf 3522833)) (node (node (lf 5704687637) (lf 7822338313941447966760) (lf 5704687637) (lf 5704687637)) (node (lf 516157) (lf 11141079078) (lf 516157) (lf 516157)) (node (lf 6241820749) (lf 8560226107782356140102) (lf 6241820749) (lf 6241820749)) (lf 3195205)) (node (node (lf 303139) (lf 7822284274044454305838) (lf 303139) (lf 303139)) (node (lf 17248559289) (lf 8781587002582412951560) (lf 17248559289) (lf 17248559289)) (lf 13429734148749316948012) (lf 1144008871808360492))) (node (node (node (lf 2617368583) (lf 8265042144118633463824) (lf 2617368583) (lf 2617368583)) (node (lf 130303739125925) (lf 139650191573046) (lf 130303739125925) (lf 130303739125925)) (node (lf 130305886871749) (lf 127553416003606) (lf 130305886871749) (lf 130305886871749)) (lf 140753327849660)) (node (node (lf 918828891648401546) (lf 8265042151815214858270) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 9002857885867424759956) (lf 117661971955796) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 5839052823) (lf 127556637229126) (lf 5839052823) (lf 5839052823)) (lf 3408159)) (node (node (lf 10256777044238822162438) (lf 95669054717996) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 1466539) (lf 882806692436803640) (lf 1466539) (lf 1466539)) (node (lf 15101321431) (lf 1153056760107286632) (lf 15101321431) (lf 15101321431)) (lf 3277145)) (node (node (lf 99517413499013) (lf 131953073193006) (lf 99517413499013) (lf 99517413499013)) (node (lf 116561924391109) (lf 91268860657676) (lf 116561924391109) (lf 116561924391109)) (lf 17114718383) (lf 1144024264971190339))) (node (node (node (lf 22541129293831) (lf 6420223629252828135454) (lf 22541129293831) (lf 22541129293831)) (node (lf 11142328850567594852390) (lf 7822338327135587500096) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 62127843418185) (lf 114360215797796) (lf 62127843418185) (lf 62127843418185)) (lf 141304358904033)) (node (node (lf 711647915559436422) (lf 9371900839435329765406) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 93696104730989123407757334) (lf 8855446079352376918102) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 712789) (lf 135255768875116) (lf 712789) (lf 712789)) (lf 3309867)) (node (node (lf 7896026205551422750854) (lf 8265006130714777223212) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1548461) (lf 9076437670186895654920) (lf 1548461) (lf 1548461)) (lf 7047258149) (lf 3309929)) (node (node (lf 100617059360903) (lf 8264961099116549947444) (lf 100617059360903) (lf 100617059360903)) (node (lf 57729259987013) (lf 8560172032700990390284) (lf 57729259987013) (lf 57729259987013)) (lf 132507057856721) (lf 6346391609265000529936)))) (node (node (node (node (lf 80273610948740) (lf 8855193839290336739344) (lf 80273610948740) (lf 80273610948740)) (node (lf 101716168319113) (lf 7896161325630509187124) (lf 101716168319113) (lf 101716168319113)) (node (lf 128107132035271) (lf 9002839848374808018958) (lf 128107132035271) (lf 128107132035271)) (lf 8523800631)) (node (node (lf 9597722763) (lf 7822203200455068467230) (lf 9597722763) (lf 9597722763)) (node (lf 12282405043) (lf 7896125307828606435400) (lf 12282405043) (lf 12282405043)) (node (lf 132506252353681) (lf 7305739406784581795878) (lf 132506252353681) (lf 132506252353681)) (lf 3547567)) (node (node (lf 936828446616682632) (lf 9371765736944066543656) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 4362543145) (lf 10403086356) (lf 4362543145) (lf 4362543145)) (node (lf 1810587) (lf 7674737355146901635140) (lf 1810587) (lf 1810587)) (lf 3473723)) (node (node (lf 1288081174635470870) (lf 9371954890327439704108) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 17114325151) (lf 9076626821371245559816) (lf 17114325151) (lf 17114325151)) (lf 7584161865) (lf 3506559))) (node (node (node (lf 11074117765) (lf 7822239221555506102288) (lf 11074117765) (lf 11074117765)) (node (lf 95669055742090) (lf 109963377180726) (lf 95669055742090) (lf 95669055742090)) (node (lf 59928551710789) (lf 8560226080294565445652) (lf 59928551710789) (lf 59928551710789)) (lf 958521)) (node (node (lf 5167489029) (lf 7896026205547059920926) (lf 5167489029) (lf 5167489029)) (node (lf 93091568025198314593222676) (lf 123158993305676) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 64327135043605) (lf 127555697705016) (lf 64327135043605) (lf 64327135043605)) (lf 3162391)) (node (node (lf 12147925125) (lf 117659019165736) (lf 12147925125) (lf 12147925125)) (node (lf 516139) (lf 12349038648) (lf 516139) (lf 516139)) (node (lf 15101305037) (lf 1153049061244076102) (lf 15101305037) (lf 15101305037)) (lf 3211591)) (node (node (lf 1351717) (lf 7527172397661583638574) (lf 1351717) (lf 1351717)) (node (lf 614467) (lf 8707908112678497615880) (lf 614467) (lf 614467)) (lf 132507057627309) (lf 864790088998453300))) (node (node (node (lf 9597689991) (lf 7822338300747308433424) (lf 9597689991) (lf 9597689991)) (node (lf 846771849111306380) (lf 8265105215404137693238) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 130306155323533) (lf 7231952421693516349462) (lf 130306155323533) (lf 130306155323533)) (lf 14093884496544902398014)) (node (node (lf 17043571204107) (lf 7822338308443889827870) (lf 17043571204107) (lf 17043571204107)) (node (lf 1499191) (lf 123159664394326) (lf 1499191) (lf 1499191)) (node (lf 118211661586583) (lf 127557308317776) (lf 118211661586583) (lf 118211661586583)) (lf 3522847)) (node (node (lf 14429642899) (lf 7379508371979579588652) (lf 14429642899) (lf 14429642899)) (node (lf 1548349) (lf 1107986671658254392) (lf 1548349) (lf 1548349)) (lf 14967038111) (lf 3490139)) (node (node (lf 98967322140804) (lf 8855392014166615818286) (lf 98967322140804) (lf 98967322140804)) (node (lf 116561924366468) (lf 114358605185036) (lf 116561924366468) (lf 116561924366468)) (lf 62129856946257) (lf 1144026463994478659))) (node (node (node (lf 79791760605864921497911300) (lf 7527028273677414498334) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 96218744414351) (lf 116561118134336) (lf 96218744414351) (lf 96218744414351)) (node (lf 62127843418129) (lf 135250937036836) (lf 62127843418129) (lf 62127843418129)) (lf 17248952513)) (node (node (lf 783713206178758790) (lf 8855446048566051340318) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 7010591510958326464662) (lf 747682759421771784) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6510256201) (lf 17181884534) (lf 6510256201) (lf 6510256201)) (lf 3506477)) (node (node (lf 1515671) (lf 112161729380396) (lf 1515671) (lf 1515671)) (node (lf 4362592287) (lf 8707538817509052563464) (lf 4362592287) (lf 4362592287)) (lf 7852564517) (lf 3375473)) (node (node (lf 31338833174565) (lf 7896071253637961613364) (lf 31338833174565) (lf 31338833174565)) (node (lf 44535120453641) (lf 9002947933666353479692) (lf 44535120453641) (lf 44535120453641)) (lf 1153054011731837160) (lf 7526983229984559317008))))) (node (node (node (node (node (lf 548871) (lf 8855148803294062952464) (lf 548871) (lf 548871)) (node (lf 57727112241161) (lf 8855337974269622157364) (lf 57727112241161) (lf 57727112241161)) (node (lf 57729796874309) (lf 90169483231246) (lf 57729796874309) (lf 57729796874309)) (lf 7986896947)) (node (node (lf 9731907717) (lf 8855193846986918133790) (lf 9731907717) (lf 9731907717)) (node (lf 1071952929991475342) (lf 7896161332227578953792) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 12396716473473078755400) (lf 8560181053094384680996) (lf 12396716473473078755400) (lf 12396716473473078755400)) (lf 3195139)) (node (node (lf 44531361882121) (lf 7527046293573482151976) (lf 44531361882121) (lf 44531361882121)) (node (lf 9076653868811560468630) (lf 1044920334828765192) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 778333) (lf 7674737348549831868472) (lf 778333) (lf 778333)) (lf 3506479)) (node (node (lf 1302683) (lf 116559775957036) (lf 1302683) (lf 1302683)) (node (lf 4228243487) (lf 8707610875103090622472) (lf 4228243487) (lf 4228243487)) (lf 1908903) (lf 3252619))) (node (node (node (lf 4630585349) (lf 9371720687753653223440) (lf 4630585349) (lf 4630585349)) (node (lf 1044936279962468516) (lf 8855446060660679245876) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 128106595131529) (lf 90169885884436) (lf 128106595131529) (lf 128106595131529)) (lf 17114783927)) (node (node (lf 13624500363) (lf 7379508364282998194206) (lf 13624500363) (lf 13624500363)) (node (lf 31339638579237) (lf 123158724870216) (lf 31339638579237) (lf 31339638579237)) (node (lf 8855446076609772716176) (lf 8560181054193896308774) (lf 8855446076609772716176) (lf 8855446076609772716176)) (lf 3326217)) (node (node (lf 14161207443) (lf 109962437656616) (lf 14161207443) (lf 14161207443)) (node (lf 12953526455) (lf 10403102742) (lf 12953526455) (lf 12953526455)) (node (lf 1728667) (lf 8707800059272789360708) (lf 1728667) (lf 1728667)) (lf 3408193)) (node (node (lf 1302673) (lf 100067235512366) (lf 1302673) (lf 1302673)) (node (lf 1441187619047702584) (lf 9076680864566774104072) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 16175145129) (lf 900806791725080606))) (node (node (node (lf 7231862348606289805445) (lf 105562780467216) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 59926403915789) (lf 7822338321638029361206) (lf 59926403915789) (lf 59926403915789)) (node (lf 100344827939109294114947140) (lf 8560027923010472411158) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 1007723)) (node (node (lf 95117487743109) (lf 105563719991326) (lf 95117487743109) (lf 95117487743109)) (node (lf 134702322573461) (lf 9371900864724097204300) (lf 134702322573461) (lf 134702322573461)) (node (lf 1098999269653364932) (lf 17181376568) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 3375389)) (node (node (lf 1237015) (lf 8265096200508301541416) (lf 1237015) (lf 1237015)) (node (lf 1564861) (lf 15838961772) (lf 1564861) (lf 1564861)) (node (lf 1826911) (lf 9003056057440805912656) (lf 1826911) (lf 1826911)) (lf 3457357)) (node (node (lf 55528894341157) (lf 112161863598126) (lf 55528894341157) (lf 55528894341157)) (node (lf 97926681079912863791333380) (lf 1153056753664835592) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 62129856929839) (lf 963870381587324982))) (node (node (node (lf 11208351879) (lf 123154966773776) (lf 11208351879) (lf 11208351879)) (node (lf 1062952877763625100) (lf 7527172407557188288576) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 8117504253868195217548) (lf 8707908120375079010326) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 1153061708850118846)) (node (node (lf 25840603750407) (lf 117658348077086) (lf 25840603750407) (lf 25840603750407)) (node (lf 30239992635415) (lf 139654083887216) (lf 30239992635415) (lf 30239992635415)) (node (lf 999917328870719638) (lf 17181573200) (lf 999917328870719638) (lf 999917328870719638)) (lf 3326245)) (node (node (lf 14429642887) (lf 7084369473998944649260) (lf 14429642887) (lf 14429642887)) (node (lf 499765) (lf 1044949473161969744) (lf 499765) (lf 499765)) (lf 15101305041) (lf 3473761)) (node (node (lf 10846892702916925472774) (lf 8855446057362144362542) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 14430052551) (lf 17181016076) (lf 14430052551) (lf 14430052551)) (lf 1657386792662171728) (lf 15033172003)))) (node (node (node (node (lf 77978150488493595035746308) (lf 6641584550441164013584) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 57728185999369) (lf 8265060178308352278580) (lf 57728185999369) (lf 57728185999369)) (node (lf 7047094345) (lf 114358739402766) (lf 7047094345) (lf 7047094345)) (lf 7852433461)) (node (node (lf 11342585993) (lf 7895981169550786134046) (lf 11342585993) (lf 11342585993)) (node (lf 1466419) (lf 8265105220901695832128) (lf 1466419) (lf 1466419)) (node (lf 114912724066449) (lf 101166210285606) (lf 114912724066449) (lf 114912724066449)) (lf 3293443)) (node (node (lf 1225023080250834952) (lf 9371729708147047514152) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 3825655861) (lf 828747552983023628) (lf 3825655861) (lf 3825655861)) (node (lf 1007711) (lf 9076734934150581715000) (lf 1007711) (lf 1007711)) (lf 3424565)) (node (node (lf 156136825323532) (lf 139649520484396) (lf 156136825323532) (lf 156136825323532)) (node (lf 12953575599) (lf 108860778528776) (lf 12953575599) (lf 12953575599)) (lf 2023623) (lf 3187075))) (node (node (node (lf 4630683653) (lf 7822203192758487072784) (lf 4630683653) (lf 4630683653)) (node (lf 1400875) (lf 7527136373262611120182) (lf 1400875) (lf 1400875)) (node (lf 1044945627757707400) (lf 114359142055956) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 7986913385)) (node (node (lf 3020005387) (lf 8855247890182446678046) (lf 3020005387) (lf 3020005387)) (node (lf 31339638464533) (lf 9371900862525073948744) (lf 31339638464533) (lf 31339638464533)) (node (lf 14430134419) (lf 1153035864956862502) (lf 14430134419) (lf 14430134419)) (lf 3408145)) (node (node (lf 5704425491) (lf 8855337967672552390696) (lf 5704425491) (lf 5704425491)) (node (lf 12416622761) (lf 1107970730551590934) (lf 12416622761) (lf 12416622761)) (node (lf 6510321749) (lf 9003056050843736145988) (lf 6510321749) (lf 6510321749)) (lf 3522881)) (node (node (lf 1843345) (lf 9371765740242601426990) (lf 1843345) (lf 1843345)) (node (lf 12953575609) (lf 1153030365385375752) (lf 12953575609) (lf 12953575609)) (lf 7449976939) (lf 864783491727163427))) (node (node (node (lf 2617319431) (lf 109960827043856) (lf 2617319431) (lf 2617319431)) (node (lf 11068532865973856059404) (lf 117659958689846) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 100344827939107644646129676) (lf 101165136543766) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 140753864851676)) (node (node (lf 774698310208405636) (lf 7527172388865490616350) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 134702322458773) (lf 8855446073854818779212) (lf 134702322458773) (lf 134702322458773)) (node (lf 1098999269653250196) (lf 130855037943876) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 3490077)) (node (node (lf 10256632915856606773254) (lf 8855446054063609479208) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1564851) (lf 16509788278) (lf 1564851) (lf 1564851)) (node (lf 8523604055) (lf 1153052360450097232) (lf 8523604055) (lf 8523604055)) (lf 3490133)) (node (node (lf 99517413531813) (lf 116559910174766) (lf 99517413531813) (lf 99517413531813)) (node (lf 112713432342661) (lf 7674521151578461880332) (lf 112713432342661) (lf 112713432342661)) (lf 17114734831) (lf 1144019866924638272))) (node (node (node (lf 13356032135) (lf 9371900831738748370960) (lf 13356032135) (lf 13356032135)) (node (lf 61026049810447) (lf 8855337980866691924032) (lf 61026049810447) (lf 61026049810447)) (node (lf 8707854109071898083468) (lf 101166076067876) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 17249067249)) (node (node (lf 96217938911371) (lf 7896161313535881281566) (lf 96217938911371) (lf 96217938911371)) (node (lf 93696104730989123407855654) (lf 8855446078252865290324) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 9076798001593970114710) (lf 135255500439656) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3309863)) (node (node (lf 118208171532423) (lf 105564659515436) (lf 118208171532423) (lf 118208171532423)) (node (lf 1581245) (lf 1152998479547695112) (lf 1581245) (lf 1581245)) (lf 876645) (lf 3195235)) (node (node (lf 11745435815) (lf 7527091336166825705524) (lf 11745435815) (lf 11745435815)) (node (lf 1646665) (lf 1153022669072302092) (lf 1646665) (lf 1646665)) (lf 141303419363561) (lf 1080987063388209187)))) (node (node (node (node (lf 1138823) (lf 92368640737296) (lf 1138823) (lf 1138823)) (node (lf 10920940896786378424328) (lf 123157382692916) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 114912455614661) (lf 135249460641806) (lf 114912455614661) (lf 114912455614661)) (lf 8523800691)) (node (node (lf 7379454313395251101828) (lf 7084333437505344225310) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 3691405331) (lf 9371954901322555981888) (lf 3691405331) (lf 3691405331)) (node (lf 132506252353737) (lf 135251071254566) (lf 132506252353737) (lf 132506252353737)) (lf 3449251)) (node (node (lf 9731940489) (lf 100066832859176) (lf 9731940489) (lf 9731940489)) (node (lf 35737953542185) (lf 747682759824424974) (lf 35737953542185) (lf 35737953542185)) (node (lf 1827037) (lf 1153049060304551992) (lf 1827037) (lf 1827037)) (lf 3424567)) (node (node (lf 1302559) (lf 8855401020266358947884) (lf 1302559) (lf 1302559)) (node (lf 17114325175) (lf 134149546344456) (lf 17114325175) (lf 17114325175)) (lf 7584161893) (lf 3383707))) (node (node (node (lf 11074084997) (lf 7822230214356251344912) (lf 11074084997) (lf 11074084997)) (node (lf 11745468587) (lf 8265006136212335362102) (lf 11745468587) (lf 11745468587)) (node (lf 13758980235) (lf 1153022669609173012) (lf 13758980235) (lf 13758980235)) (lf 974905)) (node (node (lf 5167521805) (lf 7527091324072197799966) (lf 5167521805) (lf 5167521805)) (node (lf 93091568025198314593337380) (lf 9372026963314640552008) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 7852433477) (lf 107764488110136) (lf 7852433477) (lf 7852433477)) (lf 3178773)) (node (node (lf 10182981059645083369476) (lf 8265060171711282511912) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 499763) (lf 828753601303609382) (lf 499763) (lf 499763)) (node (lf 761941) (lf 8707800060372300988486) (lf 761941) (lf 761941)) (lf 3293509)) (node (node (lf 319523) (lf 7896071250339426730030) (lf 319523) (lf 319523)) (node (lf 1153027620231151800) (lf 9002947931467330224136) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 13429734148748914294828) (lf 963865983540641827))) (node (node (node (lf 2617434119) (lf 8855337954478412857360) (lf 2617434119) (lf 2617434119)) (node (lf 130303739125901) (lf 8265096208204882935862) (lf 130303739125901) (lf 130303739125901)) (node (lf 112713566560397) (lf 130851950936086) (lf 112713566560397) (lf 112713566560397)) (lf 134156258083004)) (node (node (lf 918828891447050372) (lf 8855337962174994251806) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 9002839869819446395028) (lf 123159530176596) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 7986667543) (lf 130855172161606) (lf 7986667543) (lf 7986667543)) (lf 3440927)) (node (node (lf 10256777044239291965446) (lf 7822203208151649861676) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 1466523) (lf 891813891691561016) (lf 1466523) (lf 1466523)) (lf 17114603743) (lf 3342681)) (node (node (lf 810742502202318980) (lf 139649654702126) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 954875284611965060) (lf 7674593209172499939340) (lf 954875284611965060) (lf 954875284611965060)) (lf 139654084812974) (lf 13690830883))) (node (node (node (lf 40134926016521) (lf 6715371534432717832222) (lf 40134926016521) (lf 40134926016521)) (node (lf 11142328842320922066958) (lf 7896125303430559924288) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 44535388905489) (lf 127554355527716) (lf 44535388905489) (lf 44535388905489)) (lf 141304358904001)) (node (node (lf 783705509597364358) (lf 8265105202209998159902) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 101717107957927) (lf 9371954913417183887446) (lf 101717107957927) (lf 101717107957927)) (node (lf 6510272585) (lf 17181802604) (lf 6510272585) (lf 6510272585)) (lf 3375405)) (node (node (lf 1237141) (lf 9371810775139363586092) (lf 1237141) (lf 1237141)) (node (lf 1564735) (lf 8707529810309797806088) (lf 1564735) (lf 1564735)) (lf 7315693637) (lf 3178861)) (node (node (lf 12282355879) (lf 7379562419573154644020) (lf 12282355879) (lf 12282355879)) (node (lf 40136939708425) (lf 7674737324360576057356) (lf 40136939708425) (lf 40136939708425)) (lf 141303419347153) (lf 6420178585559972954128)))) (node (node (node (node (lf 1089541) (lf 9371702673355143708688) (lf 1089541) (lf 1089541)) (node (lf 128105521160357) (lf 8265096207105371308084) (lf 128105521160357) (lf 128105521160357)) (node (lf 114912455614601) (lf 9076626824669780443150) (lf 114912455614601) (lf 114912455614601)) (lf 7986667575)) (node (node (lf 11476770955) (lf 7895990176750040891422) (lf 11476770955) (lf 11476770955)) (node (lf 12148170899) (lf 8855355999663247949896) (lf 12148170899) (lf 12148170899)) (node (lf 1008921229187940496) (lf 7674674288259443916838) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 3383707)) (node (node (lf 1543675923) (lf 105564391079976) (lf 1543675923) (lf 1543675923)) (node (lf 106115288719541) (lf 9933119508) (lf 106115288719541) (lf 106115288719541)) (node (lf 1827027) (lf 8560181070686570725444) (lf 1827027) (lf 1827027)) (lf 3506491)) (node (node (lf 1288081174635470862) (lf 98967723868206) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 9371810785588483047582) (lf 7305793433487435923464) (lf 9371810785588483047582) (lf 9371810785588483047582)) (lf 7584161833) (lf 3539327))) (node (node (node (lf 13221601413) (lf 7896026197850478526480) (lf 13221601413) (lf 13221601413)) (node (lf 1417261) (lf 8265042165009354391606) (lf 1417261) (lf 1417261)) (node (lf 59928820162629) (lf 9002947938064399990804) (lf 59928820162629) (lf 59928820162629)) (lf 860217)) (node (node (lf 5167751181) (lf 8264961087021922041886) (lf 5167751181) (lf 5167751181)) (node (lf 101716973740197) (lf 131955086458956) (lf 101716973740197) (lf 101716973740197)) (node (lf 102762974726246480931749908) (lf 129754720993336) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 3211543)) (node (node (lf 14295408773) (lf 123156577386536) (lf 14295408773) (lf 14295408773)) (node (lf 1007679) (lf 13154607172) (lf 1007679) (lf 1007679)) (node (lf 1843421) (lf 1153051260267364422) (lf 1843421) (lf 1843421)) (lf 3260743)) (node (node (lf 29140078370853) (lf 109962840309806) (lf 29140078370853) (lf 29140078370853)) (node (lf 680003) (lf 9076842994153359736840) (lf 680003) (lf 680003)) (lf 15906480301) (lf 12080144436))) (node (node (node (lf 10134560903) (lf 8265060158517142978576) (lf 10134560903) (lf 10134560903)) (node (lf 1062952877763674276) (lf 8855401025763917086774) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 130306960629957) (lf 1153022669743390742) (lf 130306960629957) (lf 130306960629957)) (lf 14093884496544365527102)) (node (node (lf 17043571204103) (lf 7896125284738862252062) (lf 17043571204103) (lf 17043571204103)) (node (lf 31339772796967) (lf 131955757547606) (lf 31339772796967) (lf 31339772796967)) (node (lf 135804116164759) (lf 129756331606096) (lf 135804116164759) (lf 135804116164759)) (lf 3178789)) (node (node (lf 10671546503) (lf 7527082324569524437036) (lf 10671546503) (lf 10671546503)) (node (lf 4362575925) (lf 891820488761327684) (lf 4362575925) (lf 4362575925)) (lf 17114587295) (lf 3539291)) (node (node (lf 98967590576260) (lf 9371900848231422787630) (lf 98967590576260) (lf 98967590576260)) (node (lf 1630279) (lf 127552744914956) (lf 1630279) (lf 1630279)) (lf 62129856913489) (lf 14227767331))) (node (node (node (lf 9740205152082650513412) (lf 92369580261406) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 131404458746023) (lf 117660629778496) (lf 131404458746023) (lf 131404458746023)) (node (lf 62128917192777) (lf 17181212708) (lf 62128917192777) (lf 62128917192777)) (lf 17248821441)) (node (node (lf 1187857) (lf 9371954882630858309662) (lf 1187857) (lf 1187857)) (node (lf 9076653869361651925158) (lf 10402988040) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 794709) (lf 7305793459875714990136) (lf 794709) (lf 794709)) (lf 3522861)) (node (node (lf 1220745) (lf 7822338316140471222316) (lf 1220745) (lf 1220745)) (node (lf 8523358271) (lf 90169080578056) (lf 8523358271) (lf 8523358271)) (lf 6778560549) (lf 3408241)) (node (node (lf 22542605918217) (lf 8265006135112823734324) (lf 22542605918217) (lf 22542605918217)) (node (lf 7047028807) (lf 9076734909961325903884) (lf 7047028807) (lf 7047028807)) (lf 1085498367919587536) (lf 86871082516496))))) (node (node (node (node (node (lf 155659) (lf 9371657637358869921808) (lf 155659) (lf 155659)) (node (lf 31338833158153) (lf 9371846808334429126708) (lf 31338833158153) (lf 31338833158153)) (node (lf 7047028805) (lf 91268994875406) (lf 7047028805) (lf 7047028805)) (lf 111830139851395719213236274)) (node (node (lf 110510650499205) (lf 9371702681051725103134) (lf 110510650499205) (lf 110510650499205)) (node (lf 1071961176664260750) (lf 8265096213702441074752) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 12396716465226405969936) (lf 8707908128071660404772) (lf 12396716465226405969936) (lf 12396716465226405969936)) (lf 3219847)) (node (node (lf 1224988445433233416) (lf 8264916056523206393896) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 1515577) (lf 738675560435449868) (lf 1515577) (lf 1515577)) (node (lf 761931) (lf 1153030368606601272) (lf 761931) (lf 761931)) (lf 3277107)) (node (node (lf 1269907) (lf 117659287601196) (lf 1269907) (lf 1269907)) (node (lf 8523341871) (lf 1153012773199069192) (lf 8523341871) (lf 8523341871)) (lf 2023663) (lf 3277175))) (node (node (node (lf 1409392645) (lf 6715398548333900709904) (lf 1409392645) (lf 1409392645)) (node (lf 1044928033423917192) (lf 9371954894725486215220) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 128107132035209) (lf 91269397528596) (lf 128107132035209) (lf 128107132035209)) (lf 140204310192311)) (node (node (lf 7453250302387237781643) (lf 98966650126366) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 31339638579221) (lf 131954818023496) (lf 31339638579221) (lf 31339638579221)) (node (lf 7718215763) (lf 8560226090190170095654) (lf 7718215763) (lf 7718215763)) (lf 3162383)) (node (node (lf 7748434236364146507923) (lf 7822320299542938452008) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12416639145) (lf 828747553654112278) (lf 12416639145) (lf 12416639145)) (node (lf 1663131) (lf 9002947964452679057476) (lf 1663131) (lf 1663131)) (lf 3440961)) (node (node (lf 1581215) (lf 7822239238048180518958) (lf 1581215) (lf 1581215)) (node (lf 175926223028284) (lf 1153029265873731592) (lf 175926223028284) (lf 175926223028284)) (lf 15638012073) (lf 918821190502998046))) (node (node (node (lf 1105927) (lf 7822284257551779889168) (lf 1105927) (lf 1105927)) (node (lf 11068316684945203691532) (lf 7896125297933001785398) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 100344237589254090412032012) (lf 91269531746326) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 17248985325)) (node (node (lf 112709673787525) (lf 7822284265248361283614) (lf 112709673787525) (lf 112709673787525)) (node (lf 101716973625493) (lf 8265105227498765598796) (lf 101716973625493) (lf 101716973625493)) (node (lf 990909030104334484) (lf 108864805060676) (lf 990909030104334484) (lf 990909030104334484)) (lf 3391773)) (node (node (lf 30238650327059) (lf 9371900844932887904296) (lf 30238650327059) (lf 30238650327059)) (node (lf 1548467) (lf 15973179502) (lf 1548467) (lf 1548467)) (node (lf 6510338135) (lf 9076843033735778336848) (lf 6510338135) (lf 6510338135)) (lf 3539277)) (node (node (lf 88255274378863047984037892) (lf 7822338317239982850094) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 97926681115941660810297348) (lf 78074720927756) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 69826572574767) (lf 1008906378532012067))) (node (node (node (lf 13355835527) (lf 131951059927056) (lf 13355835527) (lf 13355835527)) (node (lf 1433647) (lf 109964048269376) (lf 1433647) (lf 1433647)) (node (lf 8707800064226900869260) (lf 91270471270436) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 1153061708849987774)) (node (node (lf 9961448974183116652550) (lf 123155906297886) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 65424633258007) (lf 8265105231896812109908) (lf 65424633258007) (lf 65424633258007)) (node (lf 1108007568553951382) (lf 129757942218856) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3162407)) (node (node (lf 14429905047) (lf 7896026213243641315372) (lf 14429905047) (lf 14429905047)) (node (lf 499757) (lf 76974940848136) (lf 499757) (lf 499757)) (lf 17248821469) (lf 3490145)) (node (node (lf 10846928731713944436742) (lf 9371954891426951331886) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 118210990497927) (lf 7231952416195958210572) (lf 118210990497927) (lf 118210990497927)) (lf 1657386792662138960) (lf 15033172035)))) (node (node (node (node (lf 1106053) (lf 7084306408210998558736) (lf 1106053) (lf 1106053)) (node (lf 10920724715757726105608) (lf 9371864822732938641460) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 5436416009) (lf 127552879132686) (lf 5436416009) (lf 5436416009)) (lf 16443416757)) (node (node (lf 13490069641) (lf 8264916051025648255006) (lf 13490069641) (lf 13490069641)) (node (lf 3691421747) (lf 8855401031261475225664) (lf 3691421747) (lf 3691421747)) (node (lf 132506252353741) (lf 108862791794726) (lf 132506252353741) (lf 132506252353741)) (lf 3326211)) (node (node (lf 79724190736521) (lf 6715425583125804515368) (lf 79724190736521) (lf 79724190736521)) (node (lf 35737953558569) (lf 891797947766325260) (lf 35737953558569) (lf 35737953558569)) (node (lf 680011) (lf 1153035866164822072) (lf 680011) (lf 680011)) (lf 3506485)) (node (node (lf 156136825651220) (lf 7896161321232462676012) (lf 156136825651220) (lf 156136825651220)) (node (lf 17114341567) (lf 114358336749576) (lf 17114341567) (lf 17114341567)) (lf 2023591) (lf 3219847))) (node (node (node (lf 4630814725) (lf 7895990169053459496976) (lf 4630814725) (lf 4630814725)) (node (lf 3154485291) (lf 105565330604086) (lf 3154485291) (lf 3154485291)) (node (lf 1044949476249747592) (lf 127553281785876) (lf 1044949476249747592) (lf 1044949476249747592)) (lf 974965)) (node (node (lf 5167489035) (lf 9371756724247253647390) (lf 5167489035) (lf 5167489035)) (node (lf 64325255864341) (lf 8855401035659521736776) (lf 64325255864341) (lf 64325255864341)) (node (lf 117661972979858) (lf 8707908129171172032550) (lf 117661972979858) (lf 117661972979858)) (lf 3457297)) (node (node (lf 3556941829) (lf 9371846801737359360040) (lf 3556941829) (lf 3556941829)) (node (lf 12953526441) (lf 11007123492) (lf 12953526441) (lf 12953526441)) (node (lf 6510321741) (lf 1153049061109858372) (lf 6510321741) (lf 6510321741)) (lf 3547567)) (node (node (lf 1843393) (lf 7379562416274619760686) (lf 1843393) (lf 1843393)) (node (lf 17248559295) (lf 8560226073697495678984) (lf 17248559295) (lf 17248559295)) (lf 1941613) (lf 11543273516))) (node (node (node (lf 4764803079) (lf 7822320286348798918672) (lf 4764803079) (lf 4764803079)) (node (lf 11068532865973856010252) (lf 123157516910646) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 100344827939109294114897932) (lf 108861718052886) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 140753864851644)) (node (node (lf 918813498284261508) (lf 109961766567966) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 6936804533563976614036) (lf 9371954907919625748556) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1761367) (lf 17181474884) (lf 1761367) (lf 1761367)) (lf 3522845)) (node (node (lf 10256777031044682629126) (lf 9371954888128416448552) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1564843) (lf 2097307) (lf 1564843) (lf 1564843)) (node (lf 6376054815) (lf 1153052362060709992) (lf 6376054815) (lf 6376054815)) (lf 3178841)) (node (node (lf 95119098552453) (lf 117659421818926) (lf 95119098552453) (lf 95119098552453)) (node (lf 117111478853765) (lf 90169349013516) (lf 117111478853765) (lf 117111478853765)) (lf 16175194287) (lf 13422362659))) (node (node (node (lf 7305658333200028598407) (lf 8265105194513416765456) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 61026049777679) (lf 9371846814931498893376) (lf 61026049777679) (lf 61026049777679)) (node (lf 1712209) (lf 107763145932836) (lf 1712209) (lf 1712209)) (lf 17249067233)) (node (node (lf 96217938911367) (lf 8265096195010743402526) (lf 96217938911367) (lf 96217938911367)) (node (lf 93696104730989123407855638) (lf 9371954912317672259668) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 6510272597) (lf 17181769832) (lf 6510272597) (lf 6510272597)) (lf 3326247)) (node (node (lf 118209782210711) (lf 7822284272944942678060) (lf 118209782210711) (lf 118209782210711)) (node (lf 12685058221) (lf 78074452492296) (lf 12685058221) (lf 12685058221)) (lf 13060808272824710479906) (lf 3309923)) (node (node (lf 100616656707719) (lf 100067638165556) (lf 100616656707719) (lf 100616656707719)) (node (lf 44535120453701) (lf 7305793435686459179020) (lf 44535120453701) (lf 44535120453701)) (lf 141303419363537) (lf 1144046255204073539)))) (node (node (node (node (lf 1204359) (lf 7822176171160722800656) (lf 1204359) (lf 1204359)) (node (lf 92919941079177) (lf 131953475846196) (lf 92919941079177) (lf 92919941079177)) (node (lf 128106595147973) (lf 17181032462) (lf 128106595147973) (lf 128106595147973)) (lf 7986896951)) (node (node (lf 1138699) (lf 7379481342685233922078) (lf 1138699) (lf 1138699)) (node (lf 7717969971) (lf 112163608428616) (lf 7717969971) (lf 7717969971)) (node (lf 123709085524113) (lf 17181229094) (lf 123709085524113) (lf 123709085524113)) (lf 3482023)) (node (node (lf 14026940557) (lf 7822239234749645635624) (lf 14026940557) (lf 14026940557)) (node (lf 4362543157) (lf 10403037198) (lf 4362543157) (lf 4362543157)) (node (lf 1810643) (lf 9076897063737167347768) (lf 1810643) (lf 1810643)) (lf 3359035)) (node (node (lf 1288063580368977934) (lf 9371909854331165917228) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 12819226783) (lf 135249057988616) (lf 12819226783) (lf 12819226783)) (lf 7047258153) (lf 3408255))) (node (node (node (lf 13221568645) (lf 9371756716550672252944) (lf 13221568645) (lf 13221568645)) (node (lf 11611234443) (lf 9371810780636921724982) (lf 11611234443) (lf 11611234443)) (node (lf 13691871370) (lf 7674728321559367811092) (lf 13691871370) (lf 13691871370)) (lf 958569)) (node (node (lf 42334217707533) (lf 100066161770526) (lf 42334217707533) (lf 42334217707533)) (node (lf 93091568025198314593337364) (lf 116561923440716) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 5704818709) (lf 108863999754296) (lf 5704818709) (lf 5704818709)) (lf 3195157)) (node (node (lf 12147925139) (lf 9371864816135868874792) (lf 12147925139) (lf 12147925139)) (node (lf 499755) (lf 1044926383417786406) (lf 499755) (lf 499755)) (node (lf 761933) (lf 9076734941847163109446) (lf 761933) (lf 761933)) (lf 3342661)) (node (node (lf 352291) (lf 8265006131814288850990) (lf 352291) (lf 352291)) (node (lf 565315) (lf 9076734907762302648328) (lf 565315) (lf 565315)) (lf 16175177933) (lf 1008901980485435427))) (node (node (node (lf 4764917767) (lf 9371846788543219826704) (lf 4764917767) (lf 4764917767)) (node (lf 130304812884133) (lf 8855392018564662329398) (lf 130304812884133) (lf 130304812884133)) (node (lf 130306155323589) (lf 135249997512726) (lf 130306155323589) (lf 130306155323589)) (lf 2089087)) (node (node (lf 918828891648401540) (lf 9371846796239801221150) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 9002857884217955877012) (lf 131955623329876) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 65426780905495) (lf 135253218738246) (lf 65426780905495) (lf 65426780905495)) (lf 3473695)) (node (node (lf 10671546515) (lf 7895990184446622285868) (lf 10671546515) (lf 10671546515)) (node (lf 1400987) (lf 936849887965347896) (lf 1400987) (lf 1400987)) (lf 15101321375) (lf 3359067)) (node (node (lf 98967590600869) (lf 7896161322331974303790) (lf 98967590600869) (lf 98967590600869)) (node (lf 112163609419908) (lf 101164465455116) (lf 112163609419908) (lf 112163609419908)) (lf 1974385) (lf 13690830915))) (node (node (node (lf 9740061023700435124228) (lf 7084306415907579953182) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 11142328850567594852366) (lf 8265060184905422045248) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 62128917192781) (lf 129753378816036) (lf 62128917192781) (lf 62128917192781)) (lf 141304358772929)) (node (node (lf 783713206245908618) (lf 8855401012569777553438) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 135801968418983) (lf 9372026971011221946454) (lf 135801968418983) (lf 135801968418983)) (node (lf 794711) (lf 134156391448686) (lf 794711) (lf 794711)) (lf 3391789)) (node (node (lf 12416376981) (lf 109962706092076) (lf 12416376981) (lf 12416376981)) (node (lf 4362592311) (lf 7231799291609604079624) (lf 4362592311) (lf 4362592311)) (lf 7315693605) (lf 3285391)) (node (node (lf 819750800968704134) (lf 105565196386356) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 5436416071) (lf 1153030365653811212) (lf 5436416071) (lf 5436416071)) (lf 141303419314385) (lf 7084261372214724771856)))) (node (node (node (node (lf 872488965) (lf 7379472327789397770256) (lf 872488965) (lf 872488965)) (node (lf 128104447385737) (lf 8265105214304626065460) (lf 128104447385737) (lf 128104447385737)) (node (lf 128106595147913) (lf 8560226076996030562318) (lf 128106595147913) (lf 128106595147913)) (lf 69826975031351)) (node (node (lf 13624254603) (lf 8264925058224903012382) (lf 13624254603) (lf 13624254603)) (node (lf 12282388627) (lf 9371864833728054919240) (lf 12282388627) (lf 12282388627)) (node (lf 1080978823225868432) (lf 8560118003799113007142) (lf 1080978823225868432) (lf 1080978823225868432)) (lf 3178761)) (node (node (lf 3422740499) (lf 7822284270745919422504) (lf 3422740499) (lf 3422740499)) (node (lf 101717107974313) (lf 828747553519894548) (lf 101717107974313) (lf 101717107974313)) (node (lf 1827019) (lf 8707755023276515573828) (lf 1827019) (lf 1827019)) (lf 3522875)) (node (node (lf 10551960982613777367054) (lf 7896017207143898185774) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 1581121) (lf 7674728314962298044424) (lf 1581121) (lf 1581121)) (lf 7047028777) (lf 711647910458277904))) (node (node (node (lf 11074183301) (lf 8264961079325340647440) (lf 11074183301) (lf 11074183301)) (node (lf 24741897609229) (lf 8855337975369133785142) (lf 24741897609229) (lf 24741897609229)) (node (lf 44535388872717) (lf 1153035863748902932) (lf 44535388872717) (lf 44535388872717)) (lf 1693418338862825528)) (node (node (lf 95117487743115) (lf 8855256897381701435422) (lf 95117487743115) (lf 95117487743115)) (node (lf 134702591025331) (lf 139651667968076) (lf 134702591025331) (lf 134702591025331)) (node (lf 134704470319301) (lf 130854232637496) (lf 134704470319301) (lf 134704470319301)) (lf 3227927)) (node (node (lf 14295670933) (lf 131952670539816) (lf 14295670933) (lf 14295670933)) (node (lf 417835) (lf 13288824902) (lf 417835) (lf 417835)) (node (lf 14832804045) (lf 1153056757825585222) (lf 14832804045) (lf 14832804045)) (lf 3293511)) (node (node (lf 55528357437477) (lf 7896107279136445759534) (lf 55528357437477) (lf 55528357437477)) (node (lf 1613893) (lf 1153049057083326472) (lf 1613893) (lf 1613893)) (lf 131957301805228) (lf 963869282075697204))) (node (node (node (lf 11208302727) (lf 8855355968876922372112) (lf 11208302727) (lf 11208302727)) (node (lf 1062944631225090188) (lf 8855446061760190873654) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 121509793800333) (lf 8560181045397803286550) (lf 121509793800333) (lf 121509793800333)) (lf 115457101795695841518534718)) (node (node (lf 25839664226311) (lf 8265060166213724373022) (lf 25839664226311) (lf 25839664226311)) (node (lf 31339772698647) (lf 139652339056726) (lf 31339772698647) (lf 31339772698647)) (node (lf 135804653068487) (lf 130855843250256) (lf 135804653068487) (lf 135804653068487)) (lf 3195173)) (node (node (lf 12282224791) (lf 98967589650476) (lf 12282224791) (lf 12282224791)) (node (lf 4362575917) (lf 1044942876092203076) (lf 4362575917) (lf 4362575917)) (lf 1843297) (lf 3318163)) (node (node (lf 1368103) (lf 8265105211006091182126) (lf 1368103) (lf 1368103)) (node (lf 12027664485213765386246) (lf 129751768203276) (lf 12027664485213765386246) (lf 12027664485213765386246)) (lf 62129722695761) (lf 14227767363))) (node (node (node (lf 9731907719) (lf 7822176178857304195102) (lf 9731907719) (lf 9731907719)) (node (lf 131403384938639) (lf 123158187999296) (lf 131403384938639) (lf 131403384938639)) (node (lf 53331750363153) (lf 7231952429390097743908) (lf 53331750363153) (lf 53331750363153)) (lf 141303419248833)) (node (node (lf 9346855575561) (lf 9372026940224896368670) (lf 9346855575561) (lf 9346855575561)) (node (lf 9076653869361651925142) (lf 828747552714588168) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 696393) (lf 7674728341350577111096) (lf 696393) (lf 696393)) (lf 3359023)) (node (node (lf 1515669) (lf 7896125292435443646508) (lf 1515669) (lf 1515669)) (node (lf 4228309039) (lf 8707601867903835865096) (lf 4228309039) (lf 4228309039)) (lf 1958121) (lf 3457393)) (node (node (lf 57727112241189) (lf 9371810779537410097204) (lf 57727112241189) (lf 57727112241189)) (node (lf 4899528713) (lf 1153035863212032012) (lf 4899528713) (lf 4899528713)) (lf 1153054011731837136) (lf 7822131135164449013776))))) (node (node (node (node (node (lf 548875) (lf 6346436645261274316816) (lf 548875) (lf 548875)) (node (lf 57728185999397) (lf 112162266251316) (lf 57728185999397) (lf 57728185999397)) (node (lf 4899512329) (lf 101164599672846) (lf 4899512329) (lf 4899512329)) (lf 2007157)) (node (node (lf 11342520453) (lf 94568603549726) (lf 11342520453) (lf 11342520453)) (node (lf 1071961176664227982) (lf 8855392024062220468288) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 123709085556937) (lf 9076843009546522525732) (lf 123709085556937) (lf 123709085556937)) (lf 3227907)) (node (node (lf 1225023080250851340) (lf 95668786282536) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 35737953558581) (lf 10403020812) (lf 35737953558581) (lf 35737953558581)) (node (lf 1007709) (lf 8560226100085774745656) (lf 1007709) (lf 1007709)) (lf 3375413)) (node (node (lf 1269899) (lf 123156845821996) (lf 1269899) (lf 1269899)) (node (lf 8523341855) (lf 101164197019656) (lf 8523341855) (lf 8523341855)) (lf 1958087) (lf 3424633))) (node (node (node (lf 2483134469) (lf 7379481334988652527632) (lf 2483134469) (lf 2483134469)) (node (lf 1044936279962468488) (lf 9372026952319524274228) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 1044949476249747652) (lf 8560036929110215540756) (lf 1044949476249747652) (lf 1044949476249747652)) (lf 16577650871)) (node (node (lf 1155085) (lf 7896017198347805163550) (lf 1155085) (lf 1155085)) (node (lf 29140480991253) (lf 139651399532616) (lf 29140480991253) (lf 29140480991253)) (node (lf 14430150867) (lf 8707800042780114944038) (lf 14430150867) (lf 14430150867)) (lf 3244303)) (node (node (lf 1220629) (lf 7896107275837910876200) (lf 1220629) (lf 1220629)) (node (lf 106115288703145) (lf 891797948437413910) (lf 106115288703145) (lf 106115288703145)) (node (lf 999920077649821850) (lf 9076734940747651481668) (lf 999920077649821850) (lf 999920077649821850)) (lf 3473729)) (node (node (lf 1843359) (lf 7896026214343152943150) (lf 1843359) (lf 1843359)) (node (lf 175926223028280) (lf 7674737322161552801800) (lf 175926223028280) (lf 175926223028280)) (lf 132506789159081) (lf 10603749406))) (node (node (node (lf 1006706695) (lf 9371810759746200797200) (lf 1006706695) (lf 1006706695)) (node (lf 11068532865973856059428) (lf 8265060179407863906358) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 100344827885064449117683724) (lf 6789149499130388987926) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 17248985277)) (node (node (lf 112711552868493) (lf 8265006123018195828766) (lf 112711552868493) (lf 112711552868493)) (node (lf 134702591025317) (lf 8855401037858544992332) (lf 134702591025317) (lf 134702591025317)) (node (lf 1098999269653364884) (lf 114362363281476) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 3440925)) (node (node (lf 47830836371475) (lf 8265105207707556298792) (lf 47830836371475) (lf 47830836371475)) (node (lf 1548459) (lf 16375832692) (lf 1548459) (lf 1548459)) (node (lf 8523620447) (lf 1153049061915164752) (lf 8523620447) (lf 8523620447)) (lf 3178833)) (node (node (lf 88255274414891845003001860) (lf 7896125293534955274286) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 97926681115943859833552900) (lf 9076437672385918910476) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 69826438324271) (lf 12885426211))) (node (node (node (lf 11208417415) (lf 139647641436176) (lf 11208417415) (lf 11208417415)) (node (lf 25841409253391) (lf 7822320312737077985344) (lf 25841409253391) (lf 25841409253391)) (node (lf 8707854109071898132620) (lf 8707610890496253411364) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 1153061708313116862)) (node (node (lf 96216999387275) (lf 131951999451166) (lf 96216999387275) (lf 96216999387275)) (node (lf 65424633159703) (lf 8855401042256591503444) (lf 65424633159703) (lf 65424633159703)) (node (lf 1108003719927611542) (lf 130857453863016) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3211559)) (node (node (lf 118208171532435) (lf 8264961094718503436332) (lf 118208171532435) (lf 118208171532435)) (node (lf 12953559221) (lf 7674476113383164837896) (lf 12953559221) (lf 12953559221)) (lf 17248821457) (lf 3514795)) (node (node (lf 10846928735012479320070) (lf 7084369478396991160372) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 13490512007) (lf 7674674273965792755724) (lf 13490512007) (lf 13490512007)) (lf 1657386792527921232) (lf 16107044931)))) (node (node (node (node (lf 1138821) (lf 7379454313390888255504) (lf 1138821) (lf 1138821)) (node (lf 10920940896786378440740) (lf 116560312827956) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 57729796874249) (lf 129751902421006) (lf 57729796874249) (lf 57729796874249)) (lf 16443408564)) (node (node (lf 110512261177481) (lf 8855211861385427648542) (lf 110512261177481) (lf 110512261177481)) (node (lf 3557187603) (lf 9371909865326282195008) (lf 3557187603) (lf 3557187603)) (node (lf 123709085556881) (lf 114360350015526) (lf 123709085556881) (lf 123709085556881)) (lf 3350935)) (node (node (lf 9731956877) (lf 98967321215016) (lf 9731956877) (lf 9731956877)) (node (lf 4362543159) (lf 1044920335097200652) (lf 4362543159) (lf 4362543159)) (node (lf 1007699) (lf 9003056044246666379320) (lf 1007699) (lf 1007699)) (lf 3359031)) (node (node (lf 156136825651212) (lf 8265096202707324796972) (lf 156136825651212) (lf 156136825651212)) (node (lf 12819292335) (lf 127552476479496) (lf 12819292335) (lf 12819292335)) (lf 1630375) (lf 3416479))) (node (node (node (lf 9463472261) (lf 7379508356586416799760) (lf 9463472261) (lf 9463472261)) (node (lf 3020251147) (lf 7822284278442500816950) (lf 3020251147) (lf 3020251147)) (node (lf 1044949476249731208) (lf 17181081620) (lf 1044949476249731208) (lf 1044949476249731208)) (lf 7986913337)) (node (node (lf 1140957189) (lf 7084369466302363254814) (lf 1140957189) (lf 1140957189)) (node (lf 64324987297813) (lf 8855446071655795523656) (lf 64324987297813) (lf 64324987297813)) (node (lf 1744981) (lf 9076843010646034153510) (lf 1744981) (lf 1744981)) (lf 3490065)) (node (node (lf 5704425477) (lf 112161460944936) (lf 5704425477) (lf 5704425477)) (node (lf 864792845495992488) (lf 11141341222) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 794717) (lf 1153056757691367492) (lf 794717) (lf 794717)) (lf 3178821)) (node (node (lf 123158188507280) (lf 105564793733166) (lf 123158188507280) (lf 123158188507280)) (node (lf 17248559293) (lf 8707800026287440527368) (lf 17248559293) (lf 17248559293)) (lf 62129722466349) (lf 1008900880973791267))) (node (node (node (lf 1543626759) (lf 7896107262643771342864) (lf 1543626759) (lf 1543626759)) (node (lf 95119232770189) (lf 131953610063926) (lf 95119232770189) (lf 95119232770189)) (node (lf 114912724082885) (lf 114359276273686) (lf 114912724082885) (lf 114912724082885)) (lf 140753864720572)) (node (node (lf 7527046280383705464964) (lf 7896107270340352737310) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 9002857885867424759972) (lf 9372026965513663807564) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 7986667591) (lf 114362497499206) (lf 7986667591) (lf 7986667591)) (lf 3359007)) (node (node (lf 10256777044239291965458) (lf 9372026945722454507560) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 1564827) (lf 2097275) (lf 1564827) (lf 1564827)) (node (lf 8523603999) (lf 9076897090125446414440) (lf 8523603999) (lf 8523603999)) (lf 3211609)) (node (node (lf 99517145063557) (lf 123156980039726) (lf 99517145063557) (lf 99517145063557)) (node (lf 117111747289221) (lf 1153011673955860492) (lf 117111747289221) (lf 117111747289221)) (lf 140203907735727) (lf 13422362691))) (node (node (node (lf 1122313) (lf 9371954874934276915216) (lf 1122313) (lf 1122313)) (node (lf 11142112669538808283150) (lf 112163071557696) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 53331750395977) (lf 108862657576996) (lf 53331750395977) (lf 53331750395977)) (lf 17249067201)) (node (node (lf 6420178585566483398790) (lf 8855392005370522796062) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 93696104703966975552176150) (lf 9372026969911710318676) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 5839167561) (lf 130857722298476) (lf 5839167561) (lf 5839167561)) (lf 3457321)) (node (node (lf 118209782145159) (lf 7896071249239915102252) (lf 118209782145159) (lf 118209782145159)) (node (lf 1548469) (lf 7674485120582419595272) (lf 1548469) (lf 1548469)) (lf 7047258181) (lf 3342691)) (node (node (lf 12282306727) (lf 7896026217641687826484) (lf 12282306727) (lf 12282306727)) (node (lf 4899528773) (lf 7674728317161321299980) (lf 4899528773) (lf 4899528773)) (lf 141303419347177) (lf 6198817656675055681552)))) (node (node (node (node (lf 1204363) (lf 8264898028930557345808) (lf 1204363) (lf 1204363)) (node (lf 128104447402121) (lf 139650057355316) (lf 128104447402121) (lf 128104447402121)) (node (lf 110514274869385) (lf 7231952417295469838350) (lf 110514274869385) (lf 110514274869385)) (lf 8523800663)) (node (node (lf 1006739467) (lf 95668115193886) (lf 1006739467) (lf 1006739467)) (node (lf 92487031301390908245950482) (lf 7822338331533634011208) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 132505178546321) (lf 7231952430489609371686) (lf 132505178546321) (lf 132505178546321)) (lf 3514795)) (node (node (lf 14026940553) (lf 8264961092519480180776) (lf 14026940553) (lf 14026940553)) (node (lf 3825639465) (lf 828747553117241358) (lf 3825639465) (lf 3825639465)) (node (lf 1810635) (lf 1153056756886061112) (lf 1810635) (lf 1810635)) (lf 3391803)) (node (node (lf 1288081172555022350) (lf 8855446056262632734764) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 17114325167) (lf 17180983304) (lf 17114325167) (lf 17114325167)) (lf 57731139051561) (lf 3441023))) (node (node (node (lf 10000375941) (lf 100065222246416) (lf 10000375941) (lf 10000375941)) (node (lf 11745452171) (lf 7527172402059630149686) (lf 11745452171) (lf 11745452171)) (node (lf 1679437) (lf 8560181044298291658772) (lf 1679437) (lf 1679437)) (lf 7852597305)) (node (node (lf 3020005381) (lf 7822239229252087496734) (lf 3020005381) (lf 3020005381)) (node (lf 93091568025196665124454420) (lf 117661435084876) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 7852433429) (lf 114361557975096) (lf 7852433429) (lf 7852433429)) (lf 3277077)) (node (node (lf 14295408787) (lf 116559507521576) (lf 14295408787) (lf 14295408787)) (node (lf 516147) (lf 12349300792) (lf 516147) (lf 516147)) (node (lf 15101305045) (lf 1153035867104346182) (lf 15101305045) (lf 15101305045)) (lf 3162439)) (node (node (lf 417827) (lf 9371810776238875213870) (lf 417827) (lf 417827)) (node (lf 581699) (lf 1153035862943596552) (lf 581699) (lf 581699)) (lf 16175177901) (lf 819754092724666420))) (node (node (node (lf 4765048839) (lf 112159850332176) (lf 4765048839) (lf 4765048839)) (node (lf 130303739076749) (lf 9371900852629469298742) (lf 130303739076749) (lf 130303739076749)) (node (lf 114912724033677) (lf 17181098006) (lf 114912724033677) (lf 114912724033677)) (lf 14093884496544902529086)) (node (node (lf 1171471) (lf 112160789856286) (lf 1171471) (lf 1171471)) (node (lf 9002857885867424645268) (lf 139652204838996) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 135804116164807) (lf 17181491270) (lf 135804116164807) (lf 135804116164807)) (lf 3490079)) (node (node (lf 12282159251) (lf 8264925065921484406828) (lf 12282159251) (lf 12282159251)) (node (lf 855787295240175770) (lf 1044936279022436408) (lf 855787295240175770) (lf 855787295240175770)) (lf 17114587351) (lf 3391835)) (node (node (lf 94569275629700) (lf 8265096203806836424750) (lf 94569275629700) (lf 94569275629700)) (node (lf 116561655931012) (lf 107761535320076) (lf 116561655931012) (lf 116561655931012)) (lf 62129856946281) (lf 1008918473160097859))) (node (node (node (lf 9740205138888510980100) (lf 7379454321087469649950) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 11142328850567594819598) (lf 9371864829330008408128) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 53331750395921) (lf 134151425392676) (lf 53331750395921) (lf 53331750395921)) (lf 17248952545)) (node (node (lf 783713206245908614) (lf 9371909846634584522782) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 135802505322663) (lf 9372026976508780085344) (lf 135802505322663) (lf 135802505322663)) (node (lf 712777) (lf 17181818990) (lf 712777) (lf 712777)) (lf 3457325)) (node (node (lf 1237129) (lf 8265042159511796252716) (lf 1237129) (lf 1237129)) (node (lf 4362592303) (lf 8559964864919107715080) (lf 4362592303) (lf 4362592303)) (lf 7852564549) (lf 3342703)) (node (node (lf 1384489) (lf 7822284277342989189172) (lf 1384489) (lf 1384489)) (node (lf 57729796874311) (lf 8560226075896518934540) (lf 57729796874311) (lf 57729796874311)) (lf 9445818464107210014928) (lf 7379409277394614468624)))) (node (node (node (node (lf 1409359877) (lf 94567664025616) (lf 1409359877) (lf 1409359877)) (node (lf 128105521160329) (lf 8855401024664405458996) (lf 128105521160329) (lf 128105521160329)) (node (lf 128107132035269) (lf 9076734911060837531662) (lf 128107132035269) (lf 128107132035269)) (lf 13798732086116386258998)) (node (node (lf 11476787339) (lf 9371729702649489375262) (lf 11476787339) (lf 11476787339)) (node (lf 100067639189650) (lf 116561655005256) (lf 100067639189650) (lf 100067639189650)) (node (lf 1080987069898653840) (lf 8707691956389057855526) (lf 1080987069898653840) (lf 1080987069898653840)) (lf 3211529)) (node (node (lf 12013707411) (lf 8265006128515753967656) (lf 12013707411) (lf 12013707411)) (node (lf 12416639157) (lf 140747421474836) (lf 12416639157) (lf 12416639157)) (node (lf 1826971) (lf 1153030369411907652) (lf 1826971) (lf 1826971)) (lf 3350935)) (node (node (lf 10671546511) (lf 8264952088618760306734) (lf 10671546511) (lf 10671546511)) (node (lf 1441187619047702584) (lf 8560172030501967134728) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 13282160193960214593576) (lf 9664225296))) (node (node (node (lf 13221666949) (lf 9371765723749927010320) (lf 13221666949) (lf 13221666949)) (node (lf 59926403964965) (lf 9371846809433940754486) (lf 59926403964965) (lf 59926403964965)) (node (lf 59928820162573) (lf 1153049057888632852) (lf 59928820162573) (lf 59928820162573)) (lf 1040507)) (node (node (lf 112709673787531) (lf 9371765731446508404766) (lf 112709673787531) (lf 112709673787531)) (node (lf 99517816152213) (lf 7896161338824648720460) (lf 99517816152213) (lf 99517816152213)) (node (lf 134705007206597) (lf 134152767569976) (lf 134705007206597) (lf 134705007206597)) (lf 3277079)) (node (node (lf 117110136283269) (lf 139649252048936) (lf 117110136283269) (lf 117110136283269)) (node (lf 1007659) (lf 13959913552) (lf 1007659) (lf 1007659)) (node (lf 1810645) (lf 8707908152260916215888) (lf 1810645) (lf 1810645)) (lf 3342663)) (node (node (lf 55528894308389) (lf 8265042160611307880494) (lf 55528894308389) (lf 55528894308389)) (node (lf 46734412161093) (lf 9003074032256896827400) (lf 46734412161093) (lf 46734412161093)) (lf 1957999) (lf 1144013269854871604))) (node (node (node (lf 13355786375) (lf 116557896908816) (lf 13355786375) (lf 13355786375)) (node (lf 1062952877763674252) (lf 9371954895824997842998) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 130305886822541) (lf 1153030366324899862) (lf 130305886822541) (lf 130305886822541)) (lf 141304358953199)) (node (node (lf 25840603766799) (lf 9371864810638310735902) (lf 25840603766799) (lf 25840603766799)) (node (lf 65424767508519) (lf 131956428636256) (lf 65424767508519) (lf 65424767508519)) (node (lf 122609976533143) (lf 134154378182736) (lf 122609976533143) (lf 122609976533143)) (lf 3260709)) (node (node (lf 14429708439) (lf 8264952087519248678956) (lf 14429708439) (lf 14429708439)) (node (lf 532541) (lf 140750642700356) (lf 532541) (lf 532541)) (lf 1585320401457348688) (lf 3375457)) (node (node (lf 30239724216359) (lf 8855401021365870575662) (lf 30239724216359) (lf 30239724216359)) (node (lf 1468213065706651654) (lf 134149814779916) (lf 1468213065706651654) (lf 1468213065706651654)) (lf 13577312605488510992464) (lf 14362001443))) (node (node (node (lf 11342520455) (lf 7895963155152276619294) (lf 11342520455) (lf 11342520455)) (node (lf 855780147877691534) (lf 131954281152576) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 62127843385361) (lf 9076626836764408348708) (lf 62127843385361) (lf 62127843385361)) (lf 1157564758318907584)) (node (node (lf 44531361898509) (lf 6715389554328785485864) (lf 44531361898509) (lf 44531361898509)) (node (lf 9076626847213796245654) (lf 891797947497889800) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 794697) (lf 9076680890955053170744) (lf 794697) (lf 794697)) (lf 3408175)) (node (node (lf 1515657) (lf 8265060173910305767468) (lf 1515657) (lf 1515657)) (node (lf 4228309023) (lf 1153011673687425032) (lf 4228309023) (lf 4228309023)) (lf 2023657) (lf 3482023)) (node (node (lf 31338833174537) (lf 7527172400960118521908) (lf 31338833174537) (lf 31338833174537)) (node (lf 57729259986953) (lf 1153049057351761932) (lf 57729259986953) (lf 57729259986953)) (lf 1153054011731804368) (lf 7895918111459421437968))))))
set_option maxRecDepth 524288 in
private def p28928 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1d7434546c18eba1b023a1c77f0e851bbe3bf86ee8d5b1dfc356470b8f121c2a302c78f0c091bc63c786f08d131e3c34447418f1e1d0238bc7930e2d1c3e3c9870e852f1dd414b47558eea1e12340c78b0d0118163c086048adb1dbc2b647198eda15b2288c75b0a211c5e3aa85108e0b1d6428846f18eae14421a0c71906811a2638b8340852f1c1414b42318de208c2005c68900151a1e343800a8d031a04005468b8d16002a346c68d00150bde1fe82f6804f15d40134e378aa638da6fcc1831bf104960c281248343060c0d04df5872637d26cac5411b29397e22b83d49cbb0d441a682fa9cb7129c270426382aa006212ec25d068e098a374c0530366390c35f86e88f0710143c14e4580561e0a6c1ce4507bd1c6e1c78d828d971b2c1a087670e35396621984669caf1a0c39c4783876a15bc3c14e55832606ba729cd8b073d0f861db83e09c9706cc13681e2878b0ed41e24de986de0d5a3bbc1b307be09b472544dd803e01ea1f0c4d107c1135e26e84d6800b001407246ed8a8e37a2352c78b0d4917262e486ed0e3e1dda38ac7930e2a0d02728c11b0e7b12d401581328997134426543dd876e0f72265c3b703fe1cf416e81e48993132428a84ca8e7b1cf41f04e4f8a4214742704e4986a209fa35cc78b0d71117601d845c9c87046c0a8473d9c861cf222ec45f07a9114e22e84530a4d135e26b85268f1b00dc06642f7809a392217ac2f505ee0d5a3b5c78d0ed615b2726c3b500460f1270acd890da11cc670a87308aef008c2bb41e583660792725c73d1c86078a724c3b7099e0f82723c03f030139166d887389c871d743754e418a3a11822bbc3b50aee12cc1e244e98542183a273c4e70a3613a271fc4a709c91e0e25a83c48d43054416b873a86031d7435042ff85fe0d2c18046a78f061a9a374c05303c91afe37482d78eea1afa09fc1cf027e0b4e16b834505a538f66b481989c77057c2ac84e49c7300e40e94e37868619b43334e35890e14e423546f78efe1bda37dc72d0df538ce11682749c6302640654e2f871e0be2684cd091c5e34246834e2f8c72350a0e2c48108f22ae2013c1b1004e090c0e24d098c7618d46844e2d813203ba067c099019d38ae66d8cdd0bae3362714c38b1b81389e66f863519b1389629b853907b1388e3cd871d86821cb438e47138f121c4a710c25b04c608d40664e1f8132033270ec1870199386e04c80f09c3308d400c4e11809a38421efc3b707bd345631a863b1a29385e14c83568dcb1b9434e46dd80f21b7470ac78d0d3d384e70287469c230edc1ef8de180f21cde39b878b0d39005600a8de09c1f08cc13f4e0d8902204a705c3410e421e4c38a4e09836236b40e44e0786ee0e823c3c35f07451a4e349878687870ed41e14e058f161cda701c5190a4a118a700c1b1038937fe1da856f08060f0a6fec233013e03ba6fdc60d0c9d37e60af8559034103562ad83990ccd0346068800f01a937de29e83c908c537d62ab86250cc937ce2af8df1874a37be3b287670e5119d61c685530cea14162c28664889b154c6f74447888e14142264def8cea37b61c686669bd7150432846858d3e1a0e00586850d0537a62af865b1bcf359c3af4de3872e19a26a2c571038912fe024804d097e35146264dab8726198a6a2c4bf0092012c2c78c44991b19146d544bf9a8a012c0268de3191912f625e84bf0a4d37962ae81ae9bc735140268179196a18ec2c18cd09bc3005c07841978d36065a6efc29905f535160bc858f0096322c2c0863b1921342e6a28d070c62342a6a2c63b0c6635126eeccb70c7633626edc39d035d33ae67586310c7633026ecc4a70a4d0b2616082c906ad1ad63c686b49baf0d9c0d74dd580820f52399c75d0e65374e3c686dc8dc7047c1ab468f8d1e1b8a052c18701491d463ba87509ba302840784ceb997218cc6754dcf8b0e163c1404dcd81f606ba6e3c1cd00311b3e6e386ce9b9716fc142469b8d361b3a6e4c5890b1a19a26e3c7930ebd371609b813b0031370e1b485bb1b35370611982849b7f14f42624dbd834a22326ddc66d0cd62b2a35bc7750d6d36e62da85bb132d36de29c84629b6b369c2804db38a760dbc3284db18f1a1cc26d7cd890ec11bd63c786f48d371a6c3af855e9b5b1ccc3ae86e09b5715042344da986d2366a6d3c7310f1a1d3a362c70b0f121b1a348c6910d8a06326d2c37b070a26b26d1c59b037631ca3bcc7790bc51e4611982808ef31e443c987789b430e1c458477d827e0f3c26546958d2a1df26cfc3031b3b0d441444d9b8466097a6ccc3151409365e21985269b2b0dc42dd86529b27166c2f24d9180c203c26c7c3751af9363634a86ad020d362e3918d898f1e1b12357c729020e1a5e34b86ae9b0f072c1b682589b0b1c8c384c78f0e11360e14c8d8184660db41ab4d7f8cbe33026bec28d05d935ee36d86e58f161b9207bcd61074d03d607a801301ed35e639083a08e571e6c1d086998d321caa380c77f0e011bf63c986fc9aef129c2634d7586f235ce1d28d71833635be3908d6d8f261b3a6b5c19b1ad31e6436bc7670dad359e3c987909acb0db412d4d63874a35863c887930e41357e1bb8d5d86be0e940588729031e356e34b86ca9ab302c40c78d57820e0ea6362878f0d550e9e1d48331074d3556297835f0319354e2a483790331) (ReplayFast.packedGroup 6 0x10e34f8074804f010c5a08571004d1cce59d8085167d15c631a87328adf15bc2b88b3b00822cb221ec1d104b1021622a83d4808706140c38019160e0d541a7801b00862cec0428afb080e15f42c185810afe2cbc1408b3d1692012c39b8e8105ed02160218b3b006600c458c834906aa096458385190a4612d42628783167e380c21e840112b62a5c058808510b11e0e28f8523084a16042bf8b3d169213841f784cf15511cce5a386451699010e0208035165a2bec02187328e6f061c0c180fb01fa03bc58a4733806a2bec00d85830b0215fc5978b3d1692133c39b404383f625ea013cf5716862c1c0218b3b006a2bec01383fd08221cca013c03515f60104596801b1ce61e0c0134e73841207ec5a0897b8b062cba021cb0716863d5c00d85730086090c5968033007a2bec58c84071ce61cd435180b100ee240e026804b167a163c59747339eba2d02021c5190a4a0ef42348b07168611047ab834906aa097c021803d16320ef428c852312f5010e28c8525077a11a45838b4308823d5c00d834906aa097c4ad804302fa2bec59684410ae62cdc102802712061b84114873307860fcc7aec5811679256e59680311632256c155817f166d256e1a4835312b605fc166497b898a12d44bd4f5b830e060c07c4f5986f20e8a7abc1851eab061c00c4dfb8a7e0dbc6fd4f538176063a7a8c1e9064a089a7a7c32b03013d361ba82e9074605ae389872482cf059c0b580189e9712241e48f3a8de3151c31f852f0de13d2625384c49e8f08dc1424f45885e16042144f438b6a11a22f5c1e91c5e089c1a885eb05013d062978f389d730e0475c4f3f8a5e3ce46d7855e8d631ac43b44f3d80e6042a79dc5a1066b0f8c213424d8a4214742724249849a0cd41244f3986ca02c40c74f378a8e15244644f359a422eb41f98d309e6707a41414c678b2208925bec35d1e150a1e5be8c850406319a141c287069a0a0a798c1e905fd3cae2e78f2a9e5f184417d4f1d8c4a3c724f4c315061e27a2796c1e91cbb39741404f2b872e199a794c3a11ac21962793c4ab02493c961b586509e4714542724f2180c607d278fc5c51e353c760b282fc9e370e1c2a7865a9e33166c6764f178aae37b265fccbb0c8a32fa78ac36103760c5c15c4e238c7e18641468e230cb1372e06b8dca8e0709d436b87029e27077c1374f11867a0aca787c5c50cad3c36146830b05653ae62a38eb89e1708b41254f0983e238ba783c68b0e313c161bd8ee18a963b82781c37b0cb13c061898e069d8f161417d47798ef2178c2848ec70ef53bfe2a9866d07263bf633285850ccd3b8e1b88ee29deb030c77a4efb84660e5c1424ef986260e8277bc5c50cb53bd605e80189de70a641684ef18a3a119a777c59b19713bb629084669dd714ec3274ee983ba0baa0cec37f0a9a052430d819d05da1b4e38986d29dc714ec7714ebd8c32196475e863c9dcf12a40924ee583f63242771c6771d993b8630b86589dbf076412c4edd8b36179a76dc64504b53b6634a85e49daf129c2714ed583be0baa769c31119713b4630c859b0c793b3e03180189d9b16dc3284ecb8b723b26063825e8ef31de432d4ec78e8211226b5c3871ad61962762c25f014610d2761c35104b53b0625384c29d7f14242244ebd8d261e5a382c7050f313aee30e86589d73186432c4eb5851a1c52222ceb508893ade09881909d6b1d0c3644eb3886a149a758c03f07a9074e01e81d29d5f050c756c61105f93aae05d888e9d5307a413f4ea780d20fa239bc04b07fa01ec39b83dc9d4b00cc0eb4de98c1e0a646f447838dc20c0425f807a8e631bfc13a44dd803e137439887828593003c04f82c903b139ce00f84071ce53a8e01c81d69d431c841d24e8f807a3a3a74fc00d03b13a7614f83569d3700f416581d89d3300ec1e94e9780820f6274ac04107ad11ae2278526838f11ac0e34e938826397a748c30109b9033e2bd83c31c0210dc11d80ce8f0300fc3c04e5f8076397a747c21b058b0b140ec4e85803a03f47424e8d803a040c7084e8b827a0b42744c29905f911ae23581329d0f012c0808e8584da01e4372c6e503c53a0e20a83d49d031cdc03b4e7f85320e3c17e4e7d8a26139273dc36d1b3539e606384649cef04f46bb4e7582b20492739c4b5078939c626883f507b9395e1a6825e8dbf046c04b802507c30edc72b83e088d71adc36f446588ca145c2354e6f8b7217ea736ce0507bd0f8602a83e09cd71bdc1a04e6982ee3102733c2990599399606f89cc9cc7026c11c4e6189022b6a722c4f510c1367e29d864a9b1f1c5c3614d598a7211826a2c4d318f11e4e1a183028d0f1a1c072478f806a0f523c5c17f18e61e2631d8c6a842f085c02e80928f0b20c418a88428ebb1d7463546878d4e1a1a3c0c4c107ad1dfe02f83e88efb156c0d04775886602923b7c38f1b3d1db61a883028ecf1a2c37547659ada06623aecc73040231922e4c5ab0b911d6e1b28d588997015c265467583623512226c67508991d6629e877c839306c40e441c78362071a1e3c3b5078d1d5e1838d8e83cf06cc0f341e1836607820f1c1b303c5195e31f86568cbb18fc32e46598c7e196232dc63f0cb51cb62028e448db31cb436c46cd8e5a1b32358c72d0d611c163b387048e971d9c3b2471f8ece1d2a346c71f0d191a8e38f86a28d17)) (q (ReplayFast.packedGroup 6 0x7ac3c84b0b8a5a11d42af4b079e220912582c5351ea52bf629a83a31b163d4a22ecdd508ba096257cc3870cb11d960a1876492070dbc09e860d05a1213e0f48e2e8f07152c75d477d8a7212342b4477786ba0e7a3b8c5331e711cfe2a78d6d1ace0664170865888b714d422d47378536167a39ac1eb0b9a1e42399c3811b411b866f386588dbf0e3c75446dd8ab60e64332468f82ba0e4417c467586a20d140e5825a8b3f0a0414280991d9d15c629a80b3020e1aa43558d6d0e823afc0cd456f8b7637aa22dc0b3031d0fe61cb85cf0cc50c061cc877c85e300e412b81da85df114422d8526823f0bc419b82ee8227047c14f408596da30341018c0480f3300c60281fb16d9016e0c28187060101160228afb162e2ca45a1805b07d602140138e1d07f2117c03c40858102016e5a1851f0a4615bc01383e100be016c271808516822cf4591811309a2213a089cb0512f6102c59f40858ade009c089857d069e01741aa805904fe0214597456f96522d0c22e8f5700be017402c805b0ae22c142be857f0add15c65a183f900f115be7b38b1089bb05dc27243f9830e095c0654079965a2cec01680788787015c3bb40cf805a15ec7004085968a016458a826d00fe241a03cc1131686061c06680cb086e08ec12b8b2d0af60212022cb43078601e40228b3f09ba15bc59e83f9009a044c0c38e8d1c220f7c58380fb02021ce422e80cb162a36c46e98b3b04ae033c59643c3803a1b7c5834085878636b47004079808a2cfc5a184dd0ade2cf41fc806f022610a403c8e8d160d01e65a184dd0ade2cf41fc81130dbe117c70e80fb1c2101165a184dd0ade2cf41fc804d008a044c0c38085167601e40118b3d07c215c42bf8b48810b107c04243f987d60fcc1fc873289bb0034013803b1676101c26e8b3d0adf160402244dd801a0114089804d0b0615f45978b450f061ddc58a440f821e386a022c73f008a2d02180c039003101e622c8b2101a603ec11d82570dba2cb2022c40f008a003401d803702262cec58c8079162a011c26e4079821e060c70d4045881e167c1808079022615bc02240799686061c07d80cb0e6a36b439b4045808a01e22b7cb430d3e36c439b4045830a061c0228018860315bc7ae859f081e044c0c380d31c3a08ec07d868f0cea1b8418080790096011c0878b128d1f2d0c0c380d304ae2cb22cfc40f0dbe2d0a2b7c40f02262d0c0c38b3d009a1a3c36f80790d3e0c046d88dd30ee21cd439b80d30ade167c2ea85bc8e6f10dc22c845f167e37fc59d473582262d0c11d82570cea2cb236fc1870dbd1a3e0268b43030e03ec347801b0046033422f8b3a8d1f03ec0898b43030e1cdc0668b21019610dc22f8b3f0476095c59d8dff165a1cd434786748e6f03ec0898039165a1cdc01d8b3b0ade10dc6c183c28e6f034411d86751cda1b6a36fc01b0046008459d8b2d08be095c069440f881e2cf45a086df003a2c1a36fc3ff07c2044c708440f804e01ac20780650226161c5978b450e6e009c02283e10dbe1bac18080790e7f10445a046df83c609b458a440f804e0194035804502262d0c20785870dbe2d1459d8b2f162a2d0458384091d091b7e20986de881f009c032806b02262cbc58a8b41160e2cfc00e840f1d0e161c5a246df88aa3752089cb4303ee1b7c0898b5d1206085c013806b0e7e044a481cb4104122cb2089c11315f51cfe36f81f71bc22cf45a0890304122cb41ef82170e7e0f8458386a3003a01da41dcb4104162cda36fc57f069e160c28f857d0cd21b7c0fb8217004e00340ec811315f620ec1638e8f0a4616040eb8519098e2d342f785a9076219fc6ca8e970ace10a241dcb2f03fe2cda10bc039042d1b7e0898583165e2cb40fd8afa800b00140a844cb89962c0c57c820115f9132e2658b5704062cca265c20b03fe2cd210bc25703ad044e0bb817b164e2ca458581f702fe2ca40898b17042e024c02c805f165e2c8c28f852309c605fc1a9834f05f20d5416e827f167a2c5426884cb1075044e58586df042e017408980268dbf2ccc36f8b17822601f40134b0b830a061c554c08100311b7e592805303662c7428f85230126016402f8b1709c62d4c2688aa912f611745aa8b0b07ea1b7a554cb1d0a32148c2628b51096a0fbc5544b27964e2ca6006802f004d2c9e5a0817f164e2cbc1008b36964f06140c3805d00312c8622c8e1c9623147c1aa834f0512148c2718b1116422c9c5948b2b099e09b44e64f678a3e050c29184eb069e0d5413f8b15167a2cbc5a28b4904da13544e641c78af20abc0e34f659af638027b1c03b08ae38727b0c3550692061c06680d10072096a7afc02f01253d760c2818700d6006236ec57b005a1b747004f5b87d601da740c54f033539ce03180f89c07052430e8b2a9bc32d041ff8b3c9af3060c0d74b5d965e080c5a04b5b9ada35e25a3c32907650f8601383550a3e0d3c2918b0707c22c5407e8afb00b6017402f8b2304fe2cf427184d102fe132e5978b23069e0d4c0c18b3705f20b7445c80df134d0f86022805900ca018c0308afb167a2cbc591801d03660ff42658b37015205f41f0811b16312c165a3840516092d1e5ad83fb16b92c161f78b6092f700d421080848f070d541a7878292b70cac110485982ca06023c1c2811eb51cde010801d160915c60268de105ed) (ReplayFast.packedGroup 6 0x39b45754f8d9e860d7c1d287231b121c841b7867f01f63e7459c81af1b76322c7898f8f01621dc479c818917aa049c7c6860d05a6085c29486529f1b275c0ef8a52969b18345a64f139212241411687710e2a250c736c28b120536ee1cc855b1b91055639b836d02aa297c33f856f061e0d7c56682119b420e9a0aac36d1f1a0c1419581550ade3d0c1af839f0e46362422d8e6d159505567c68305074e1c9c37787231b121c8438786fd1e8603ec1af81af08b60cac182836d02aa24cc7d18fa51b76077c2cd8211041e06e4789818f031214a429981271dee183416a84c70516129c76a90138c362b12789c0a701fa0964115826e82ab0e640c1832b1b2a16ec30682c71c22097411580a70192063c0aa853301ae275c5298f1312853e3607d8f8d035d355e0598d569f1b3e34808c0d50b0a1b72807c30f1f363e92805c30f14b93e3607d8f8d035d40161308ffd8c8a0b4a7c6cf4306be0e943918d891f1a072c7fe835f1f4f0e943918d891f4d3ff61b68d950b7618347fe8261014e3fe40c74ffd86a20b34093818d1ff314cc5694f8d86be3d0c1d287231b12116c3908f9d1ff236ec4998f8d0b363ff27fccf9d06be36543068ff9014e063c29989d714a62bac4a181df0b36322c7fec58319713fe62dd8b3906da3d0c12f825d0456074438a81551ff229320aac39902b60c040aa8e189ff33c847fac19f19160b8c62547378e6e0c7c7fa47378e6e0c147fe90052016297c4cc837506be2bf43bb8d8b1ff1402e80283050cd63f447b6900aa00b0db411985b71cf6096c05382c70ca614a41af818f1b162d727fec737060a3d0c80287870e4636247fe900aa00b1cdc7a1830506da3fbc8028fef01f640040d74ff596a61cda7e6c0fb1f993afe4f2899915da14cc6af4b53853203ec0d7815d0d1e0e442c682fc8e6f29347fa83750e6e2d4c1b790071d7e26645669003861e3fee1af8afc9d7f03ec75f4fd58122126a5a9c37506da3f545a9830f20051cde1ba8ff506be0c3c1d187231b12116c7fd80fb06da2cdc0d783951b0219ac2db8acd1b3617340648736a01b04e4166500b8f0e0dbc6fd90070e463624804c35f1dee116c3b8897ea00f16d46f5500596a6400e1af8e52a003172c06a4ff59e863fd452f836f0cd60d7c6fd83a514a61c8c2998d891e723e944b385b91bd53ffe1af845a9ffb0d7c22d8ffb8cd63fe64cc8acd06de16d43b8854115da3fde30686529feb0c3c7f78cc296a716dc6f5835f16a53fce0538ff18a66063a7f7c66b15c13ea613b8fa91fdb16fc3088e009fd70e540d74fe98c323ea27f3c03b09893f9628186589fc7163c2734fe182c60f94273473786960d4439b4fdf9c7a2be2757caf91d5e06627eec5150a4211a27edc0871f093f660dc82d29faf0dd47cd4fd5872e173c1fc858d0f213f4e1ba8e529fa3173c06a4dcb9e36372c7404fcf8a263bc27e6cd790e353dce6b686fd1ee61c52788c54f1e213f2e1878cc29f233e444f14fc986da0d5c16681d11c3136366c686d49f8f05547734fc5829215347e1c39f1adf35bc0cc4fa98e1e1bf40ef830d1f513f060e582229f7f0a2c38a4269867a09a41754fbd8706066a7ddc185053636027c2c0ed1f093ee60e8813905a53ede6038f2119153ed60dc82cc9f67037c1c18de09f63018c0794b7d96fa3ebe37b86c89f5b0c3c5264fab81ae0c027cec3191f393ea676a833d04dd3e9e22d8ab89f4b116c5234fa388b62722737c4891cdd3e8665e8c8b04d21c527cfc3c91e913e7618789169f37362c1d24f998a7a39c26ffc5a71bfd3a866b68ea09f2f0f242324f9585a62c742644ebf8b9e3afa7c9c36d06a20afc12c4f9181be23e27c7c9571f16259a7c6ca47139224cc7c5c1df061a322a7c4c30f11753e1e1a88347059d3e1607580189f0711542154f819c0206ba7bfc2cf05a200f40eb4f7d86ea0e927bdc3a50e4636240c44f7984660db43c882851cf6096c04c80631ec207446c08f77853600620adc55b02b606827bac55b02e606827b9c26f05c606527b8c6970e5108e621982389edf00ec2174f6d86f20dd445d4f6b81ea3af40424f4386ee3d0a7b4c3751b593d9e58e842a9ebb362c1d34f53845609827a1c37513513c760bc83009e23037c0cd4ef788b62b02708c36d1c213af675e89ce9d9f116c4994ebf81aa06ba75ec0df11c93aee6718c15020205fc5cb4ea980760f62747c49f19c53a3602e81f49d0f24cc0e28edc9d0b127c0e28ce29ce30f242304e6d9266291c4e4859b03be33b42c18c949c23096c15d83569c03156c1cc86689bff07a404882269bc315340cd4dd386f2066a6d6c3a31b431c8c6c1cd8908b535ae1c883569a2b0ddc1ba89e50e36297a59ec5a716792d7618283a696af05242a6819896ab0f2409e84c896a7116c5664b518b7e09c25a6c3c909912d061a88260849306e41244b3f816a092a59ec0911677072c1144b358466096a164c18705912cce1c08ebc8ddb18fc3764b2b870a3bda594c3931e392c9e2a08f42964b153c6b54b2380aa39c2302c6410c090a5e0db8296846306d41184b2186ca2c1257cc54f15f11e0e1c0878283c7015c0f14577880e15da161c6311a29044e1618112963b01040eb4b19843a3a9258bc4230f1d2c5602081da96270e1c6b68d670a9e2be40cc861102861392588c3970ba2))) (q (q (ReplayFast.packedGroup 6 0x29c0c44f798b6e049c1bd85b31d7e029c1af8f7a8b673e7409e812706f60e9c39087231ace36241af85b30c3219645a0c503031916ce5298533031916c65a98b408ad716cc2b585b096832d04119836f013e0dec7bc81cb05a6096c32285bb19860d7c8074f799682027c32a80fb1f3a3de47da4fa986be3e92768c35f1da23b3a7bccd7904660dbc2db825b035e0e546c082c11b2a17347bc4b4186de027c32a8fa903960b347f2867f06f60dbc2b78fe916823f4a7f4c9a9148e0d7c22d900f1b16381a7e9c30f1fa53c3e30c8f0e9fcb16dc33a4b4186de072c166828b014e2d042dd8fe50166291a7f2c30f074e1c8c6c48fe506be3e8a7f2c3a70e420dec1af870f1ace18fc38a86191faf09a432b4dad86be36b27d4cfa91f3a027c1d387231b123f5c1af818f1f4a14cc6ca860d14a53f5e7ce8fd3874e1c8c6c487211ace0dec1af86191f9b3f940c74fa99f3a027c32a8fa91f6b19fc6614fa99f3a029c2db8b41149a273c1d381b90e4e1bbc7d480fd1276077c1064fa98e420dec7f4893a9f1f1c8c6c4872106f63fa47674f8183d60a027b9c6c30ee13da605887210e461c546c486f50516098c7da82449e0f18442df865c96830db45a082cc9d7f072c12e4e8786be3f5c22d4e6d9f3606326dcc5b904b9345623c8ac4967f0e9c1d2830f06ba259a575c22b04891cde07a8c0685c735b406f81559ee6142c0cd409f81f61cdc0aa8299063e027c1c7836f12062bac7e682e313322bdc576835f01621dc46bc86c906ae1bdc115824b0b5a16bc6f58acc85c70c7c14c836f01f60b8a575c155063e0a6439b809f06de03ec33f82e3835e0e3c0c1815d0d1e0d5c13c8300813f055418f82990e6e240c04f82e31d7d027e39b8155013e0dbc2b782e313ca2b342d5c35f06ee12e67cd845a85c7027c07d81af063e0a64347858d0db9027e07d867f035e0e4c18f829906de03ec0c1815d0d1e0d5c180809f1f61055639b815509720c145758dfb05c616ac5758dfb060a36e41af8a5d1fa63cf2171c73702aa12e41b78aeb0ade0c1407d82e31af23452575caeb060a0e9c3918d890cfe2cfc6dcc305074e1c8c6c48e6d06be1c9434986f501f606bc131839706de0cac18281830ab63da41ab822b06de36e432982d50b5a06e412389869b73181c30685d11bc6184431e859b120a1dc44a14b3f86be098c19583051e7a2c444a58b4d155e16a4039859d02fe2e3a575c67f05c70e5c1198305074e1c9c34a87231b1203ec1af8aeb035e116c119836f0656060c6c082bd0576365474385ad0ca6098429482e295d70d7c11d836f060a2c446dc8d950c1a0b1c57544b99f5a1cdc0aa84b9167d16ae52f899915da0dd41af85aa967f02a466145ab873e362c3b840a99f5a02a225fc1cf05990a4e2d78b3e82b7073c16940a9874e1c8c6c4872106de19fc1cb80fb1af20d7c1318b39035e02a47b4890306ae0b347c6822b046e073c1ba815b0e2a09e47fa40a996720e9c3918d8906be098c390836f072e3da4481835705a20b347c6822b0c0e2c740eb8375197e32cc00d803900661c542e883b50ae62f545c381b705260a5465e80a9097e16ac7834f6986a23a161cb85d10502163470042499b1239b41af845b0dea0dbc804897f0c1a02c41244263824e04f40c681890a6602c44c7415b82b6098c1804dc98dea36241b789971e7a02c4736860d027a092225cc73702aa12e46e4836d0ade402c07d8e849b930db439b8155097215bc07d8b11093e071465b4d1586be2b3468a8dac96230d7c52e8f69159512e633f84b916223e7225cc35f0cfe0e5c7dd823301f60e9c59b8723035e36046c4845b1b923e0458884b89f030e5c7dd860d1f723e142e88efa89730d7c1d387231b12116c39286930e4e1bbc11980fb1f0224cc77b859b0a66063c0c680a7024e3e3c25c81ae9f1f0db48024c198c8a098225cc1b903a20b0474b82131f0a03f460c84b9182d3e06119836d1b2a16ec30382c104c2029c0c785331286166c31e85d10c223e026e4c36d04762b2c6dc8d950c1a0b04575caeb1fe60982171c0a7031d055639b81551e860b8c7c783050f0e1c8c6c48dfb1b9226643b88aec9f1f3d0c1af8f9b1bf6330c1878f8d92ce1dc45294f3d932e1dc457542e38cfe0b8c6e4cf43060a1e1c39386ad0e463624195835f1b92278c4848fa312ae02c43b8818913ae049c5a689bf08fe3cf26e4cf43060a1e1c3918d891b9239b62a0853f201137261af8f43060a1e1c39186f51b121c84195836f1f1a39b44b380b10ee23c2c6e48a529cdb3d0c07d8e6d035d3e361b78905016208b43b8824b1b92250a736c6fd03be05e418080d71f5137262d68ff685c73d0c1af83a50e46362437a82e31f4615047df42e39f1a3d0c1af83a50e4a1a4c39386950e46362439082e3061e259c3b88f39045a294c2838e6c85c719fc07d8b39035e156c1cc8f8f1b920b8c4b38771045a39b45294fbf86de255c05887710312275c093860d0493194c16985ad04910b8e1b782e29cdb39b438a42e399160b8c11182210b2205ec0bb82d31896181c173863c85c7322c59b8b3901f6073c1718bd5019638c404d8c0706ae099c7df42e399162ce40589017197208745c380fd0206301c2f2819f0b7e312c1718fa0a02f16442cc8227202b02444bb4f8f93c6265c11687710e2a) (ReplayFast.packedGroup 6 0x69433786790996160c2c48ed31c52035c5a2897718372c94607c61914992d161888a4c94770db40e88edb1f71132e3c884cb0afa3b4c2d889779dde2bda265c4cb0b620c4445d44cb8622297a165c7910afa132a164c187046609fc02c801881530694054866f06da03be1c683b2815302a444e88fb01de23e42e282c911760e2460782991f1e3b1c0b08157168a28ea164c881113a0b640ef8f130b123a342c18b91197a082c67340ef91020db407d86790b6e401c1d9834d0712096c12f88bb03a2033460d801303e902a616480a901de24244a68b7f129503be16480a906da0b2c1d68d691b1a279406f8c0f05320db407d8f8f1d8e05cc0bb897702c2055c16680ef05a136365a98c0f8b1a30262c18cea96a7153c1c3829905f63e3c32ec61102863f7a165c56f07660dcc1c489a914be291c52e80df1e2202cc23c8d8c81530db407d86790b6e37ec80383b30c9a0d341b9838904b6097c4d48a5f03a20b2c74b80df1e22387c60086d9181e02a460442c981f60b641bf82c912122534788854f0dae1e645a9836d0cf216dc80386190cba16fc7f542c985b23da40ee8f211d1a160c1644f918cf216dc2fc4f6998363da4188861919822c947c8859b0afe32e27b4cf6913c915c623c85709f1b02cc0c54c1b86da03ec33c85b71bd60ecc1a6825b04be074470f8f8d06223fac2c28c1a9fd717f42fc85a109353e360ef8f8c9fd316fc78d4d178c32345a7f2c17b1fa7160c1144fc982ee139a7dfc61919f138f61c3854f1c7a3c6a7dbc61714b13b4e47c88bb0b363b4a7dac5230a3e138a7d4c3f1174d16c61c385b09f1f0a6417c4f8d9d7a30125b6c42b09352bee5b68bc50206302a41dc83b15f5306e4f286191d7a306a606c61b19810b2675e82c8965f2db45b280ff17190b265b68fb704163032077c0fb01de0b245978a3a859307fc5b6826d172103be16480ee9ef715f42bf86689ef318645924f6983be3c4e1888c8a970b069407a443988722e12768c57d0afe198a767c12705993ab602c8093001e03ba6b4cd69135137f603781809b9315341c38783029238f26b4ca5d1176297c5bfc3830b652d4e484894b122e22044a6837d0b652cfe1c28ee0964f16fc33347038e0629f2588c0fb0e363eec0c3804507c200642d680c91ec125de59b8977180d28ee1b683571f9204e470c497786ae01846fe45b1846609fc3c880d70b7e16c474047d78b060a023c3c5890b1a198a3b5cd8903151c0e1ce809e8b67171478885b19ad23c6a2caca5d0b3228ea298c16d05f912c62c6858f03ea019c273443996fe07f45de4249824e3dea08fc6250cd104762e2870281bb08cc1b785b70ca60b1c12d40a98c7e294c52388bb0a6212c421c854f0a21027e06e835f013e0dec0548305063e1e1c39087231ace362408e8fa90c321964281845b1e7225fa08ec0dd013e0dec05483050f0e1c8c6c487211ace0c7c32a811d0cfe37ec124411d8a820dec3c387231b121c846b3836f0b6a194c3068248815303741af809f06f604741d287211ace047c1b7863f01f602a414c838f1af20d5c1158f691dc207cc4c881651c5d02a604f80dd06be04741bd83a50e4636243908d67023e02a46fd8e6d04c702c44c3411f86be0dec1318541023d098e1af837b074a098c39087231ada359c6c486f51b920a644818fbf1e2217140a6865702ba0e44756426386be0dec1d287231b920dec1d287230dea36243908d671f7e171459586570a06357c30c8966823b037404f811d04c60d7c1bd811f874a047c391426386be0dbc1bd85410b6a194c30683a50e421c8c6b38d8904920e3c14c837b06de0e943918d890e42359c2da85410ca6183431f8263109e07a40ae82fb029a0aee3088af884c70dbc14c83a50e46362413182cd071e075c58e8039164e14941ab822b1ed2261a124cb531e72261a08ec0dd06be027c1bd83a50e46047408fcd8906be098c124411d81ba0d7c04f837b074a0dbc2a085b50ca6183408e811f0532150439186f51b121c846b6836f04c63efc1668f11029a0574347821503010536446877111d9047e1b785b50a82194c306835f06f60e9439186f51b121c846b38d6d04c63e345a98fbf0f06357c788888d131e26440af84fd202a060208ec0dd06be027c08e829906f618fc1d287210e4636241b785b51e26098c16681d7163a0c64019803908ca2e1c5ea848900e602c44bb411d86de16d42a086530c1a0dec7ce8b3f0e46362437a835f12763e347df81df191618642c68cc081bb0dbc04f86550b620c14195831f01ba19fc2b783a716221c8c39387251b121a543498fa91da2181c32685ad038a3b741af8ece81bb16c41b7809f01f616dc7bc80dd046639ec12d80391c3a0aec7f58d8081bb16dc18f832b060a0dbc1bd85b3074e1c8439187270e4a35b46b3870f1b121bbc349835f1f4a3b3c7d187830c32077c7c78f111daa195c08f80dd051606dc08e82950b8e053435d8fb505aa181c31e85950ed6116c3eb4fb5860a0dbc0dc82c7041a194c07e853f1cd93de62db85b1063e027c6ca82c70c1a0c141d387231b121c846b3837b06be09740538e6d831e2d4e28185330cb2186452945b1813e2d4c1b786550cfe15bc2d8813d024e0d7c1bd83a51cda1c8c6c485331ded39b61bd8e6c8d231a443914b53813e16c45a98f789ef7)) (q (ReplayFast.packedGroup 6 0xecc120864502b612fc4818fd304c62f6a25fc38b1d5e12fc718867484832b84054826320820dbc31b85410ca6181c5a9828b05823f4c04f873f16aa18fc1c38cbf18d62b4c120823f0d961dc25a9c36f2082027c05480fb039e2d4c4c38bdb97aa1cfe526809f0e7e2d56476877106ca403c361473f87021cfc7b98ad296a712fc065818706ad073e0e7900c8c6f02a44c380fb01520344820863717a92cce7f486c28c6f03ec068863717ba16bc46e8a4720762b0231bca5d11f23cf41a0c3810e7e1b0a0a6c09f07160dbc05480fb029a0a6481b83410c6e02a4777894d17aa410c5b24af78a9e0e1c0cc46378152027c1c5814d034a2bdc31b8ee495ef03ec054809f06de0e2c0a68341053240dc48181a517aa2d9457b90431286407c7b9434185320d0409c8173019638bc17e8187046e0bd257bc88d0c6f07cc5a9414d95c240d40549031034a027c1c58af70c8a098c054836f1efe0d4407d809f1fb22f7c5ea8b33029a2d542d4863717b50536054903f029a410c81e4b33815216f257bc0a92062069404f838b06de2bdc2a086530c0e3764772854f1fbe02c44cb8967166624127efc0b1207d37661b780a9034a027c1c58fdf1bb22f527efc36f208202a40d2809f071640fc81e8dd91fbe410e0ff820b17a2160c5ed4fdf8152069404f838b06de2d940a68351206d376607d8dd9001a04e41a083511c3625da57bd0410152027c07d80d1165e2f745ea903f06ca3f7c3618af70b5e237481c8a46a0830dbc306853f0ca50536054809f029a035c4bb503f92ce0c44482503d922e22044a1903b87021cfc7b94b338b362cca81cc3870e7d40de0bd902ca06b0dbc04f86a987160eca0a6c1050d521aac6b68d89029a3a061c38e80a067071456f5031813e2d1e1c5836f0cf22d1a817cadf08fe2a8a816d01700660b32815c3e3085940a61ba839ea04f16fc06b8282a04b129c811c3c91b7d4086395865aa03f25341678880a03b155c334501b850a0a040318e1aa03308245c3501783ae0b3280acae1201f29347f488e495ef297457b8fe911f13fde0f582829d5f3abc7fb5009894e14f41e484c29feb18ac1754fe99ace3fa431f837f1ada359c7408f2f01ae3fd438a4ff787160d9c71884bf05093fd611582849fb33abc6ec4f2f8702153c57c82e503313abe01b803905a512fe1a88237019600dc25f4dd99c62032c11b86751e8d36f629e8dd8965f02c4059897e95f72cbc57d80fd02022f62633c1b918cd35ae6c48f38813f027c19487029ad335845a8c35d074914a60ee8b5086833a8c16642cf8a9e0e1c6b68d671d5d0b2e14c8d6a823b037c08e8f1081df037c592409f86de0b2c05480ef013e35a41b280b1045a3f64167828b0a52194c2d6824b0df21bdc6ad8f390a0e3cbc1bb83408a5308b4058836501f614a42a08d5f01a22c247974d6981de35a23bcc5410ef1027e077809e8ef316d432940ef86de0b2c7fb89cf01de19bc3bc8365016208b47ec82cf05160a6417187150c7e141c57b8f390d921bdc78585ad0b5e194c2a08acc8ef303bc7fb89cf0152265c337899916fe36f2077c0a91fee273c1b782cb1bf6193432785ad0a5215047fa899712fe1de407789988ef302cc3bc50059ace2be27fbc36f059619e46fd864d200e16b44e78fd31feb0d94058822d1fbe3fce7d7824a9fe3077417d415b8272056a7f2c37b07493f661b286c30de606247ec8244859f0d9416782d10372049c7f24fd786fa359c3878fd70e293fae30886569fcb3c4c0c44fd9824e3f62797c28b05321c541be8a32813f027c4da4d698152027c4b842cb85961c0a298c2990a612f866b48244964f15640b681a08597069416542e386fa0e1452f42cb9fa6273c16588e50cde0e34116860d06ce037c13a86f30d860d940588fdf04960b6e2d68dea84eb0e0c6b686fd033609d42a18b2685973f4c4e7822d0c1a0d9c0548f0905b60b2c14c838905c623ec0a688f90d8617146b386fd04e2195c0ee8f2e85c7037c116836501620b8c57b8aed0a661dc43ad86c30d921bf437b82750bb2092a171cf110da236245bf8f3c85973c2417188fb029a23e445d86c31ace0b2a171c22d06ca0b8c36187711e7a2dfc57642db8cf2401c1d9838901f60344784822d06ca02c45ea8be11fbe1b0c37e826f05c623ec45d863f05b61c52171cd6d05c63c4452f4fdf86ca1dc477b4be19e12037c47d88bb029a18fc30c86c30e2a0b6c5e8858d17c13f4e05489868d0b1a1403d4f6985c61b0a790c1dd04413c4e7d782449e1f081c6484f0987060e1447d4ed3871a3b4a777c0b113313b96058888c9da719cc1d94ecf8a261312763c1df127539b61af83a30e421c8c6b38d891cda063c2998aec8ef311e41c285c50ef10ea61d4810a9d1b0d7c7f84e2d9c5a003470f42c9859231cc7728b8e85930b24101820918c9363625b863c9ad306e4767405d80b2017413f4b1182c23c2251dc3510582096a054c0a90e0525de14286758b1209fa054c0a906da0c9c58883b3039619d4322897705a519d60e5836d0cea28ea5a2cfd304412c460e5832706da0d2c51dc2cd12ef3f940bd822089970db4708825b0a320b1c32942cb86fa3c3a164cb7b03fa2e02054c329127602a4119836d07160ecc51d8fbb09961c6c16481f116210b2616482ca899702a41b6838b0766) (ReplayFast.packedGroup 6 0xd947f287210e46359c6c48f390a06303c78140a9829a03ec0d780f3016207840548711871e07a4192868f06a2173414040a981f6034405446f38b4e1802373c2231fbe089a34bc315152507860a680fb03c206ba144c5bf051111660ae830083c303cc0a680b1013e284c0f082b7862a29f20f0ca13071e07a413283250306150421b82d917d632840ae868f18b60d141a880531bd6193c0f082f108be1b9c6f48c811a0236c425781c303820f1a156c38106160a342a78af9164a388c3cb80d704561c4c774827e854716b4151414d829a24ea151c6070ca5053607d80f31522053406881a501620d94337838b013e2c2415182ad1152282c51289f116662c12156c0b106ca1a5c22c830b1f490a8e1d88b090cde19e415188a91cba2892151c1e917a20b6413282a3026204b415682ab17be2f343228b1503b62f745eb80870ae62d9402581e10dce36c41e38e4d08760fac2518bd8829b027c50981a50162027c07d82b70de60ec40a646f38616293234bc30b14bd11663618d671ada18fc18588bb070e372c1158ff8829b069407d838b013e02c415b854106ca19bc5848459149a405436186f30e0e3ce40a6850315c219bc30c83811c46330439886290c8a35da22ccb3707160dac2a080fb02f600dc5c38e310196301c11b810106ae32dc08984590ca50ade0f483210d2e2c2415182ab056e2f3421981db001a021c07882270afa0a0a151c1e905450ade15582ad179a2f7c58a8c8c85470d940c48bc90d921b1c0bd86f70e160884151863903720ada34bc1e90d2e1b7c3888e308d2f07a41a88237109e032c0bb869696130ec45ea4a9181e60dac49d8a2387160a9619683b281e703cc4c3411d86d6193a079c0f301f604740d74275816209d208fc393023d09d681f87230eee3fe4152411d81f60dac08e8679200e034459780f304e91be61c48321076509d607d8ebd01ea2f1208ec0b106ca0dac079809f0df222a4511899f01be08b408e8a250cde0e3413a90430de63c2a08ec3830239184e30986050f2a2be237cc6f9139d1cc61b586530c0e2c1c11f8cbe8dff04c430582b48df303cc37f866f0df20e0c47246f99d7a08b412586f90da216fc4728ded0a86066a37fcae1045a03cc784824b0dfe1b443ca83651e22220447c85c504e2077419687311e72140c59547318c7e1b0c38a828b051a22ec1c48feb05f503ce079898684ef181c13b4711810e1a5e01c822081e7273c04f8a1301e6069434b866b01aa16fc53e822d06ca0ddc12586f90e46035c1cf8301060e057452646f9845a092c3984697834a411c34b822d04961c8c5a84697834a29f2079cc1b139e0694079869706ee0df4826891e8d2f0c14116836504961c8c5ed424b8162362481f85071e7103ce11680b106ca39ac0d280fb0e220ddc1be891f152228cc079815d0602035c1258189024e0aac12286f90d2e37f4082424b845a02c41b286c30d921bf435686f7020e0414122824b0bb201bc0dc8f2104e503ce5ea815d060238c404c800d01e51c4611680b106ca0e6407d8711054a1b246c486f70e4609141d282ab123e2c6c5848f74854b02c41b28f390312141c1524b09845a1b0c7fc86fd20962c22388c22d06ca0e6459c8bd5207e1bfc3888723074a247c82583011bf2050c0ae8a8b1afa186c519504b81ae38c41378039005e3c826bec39f1afa28ca735c1a5013e39ac4fd8a23144a267c1b28377074a357c39085031ace2caa735c1a51cd6273c823822d01620c148278f390a06141c81f87950e461ddc825504fa08e08b418283610d8636243918777123e2a4c31f8715051a41361928a32964f0e445934e6b8cfe39aa825ca9116562a4a735ce6b136a412618a8cc29cd708b48239049208e08b405883611e7206242838cc3054b0aac1528e6b048941260589048963730a458d8ff8a0932d3c6618ff986c23fe2823c377070a2a4a7d7cf0b1f5e2c12822c53f0c1d0b8e17189a907022792821c5ad0b5e37ac505503f86ca362437a868903120a9e15382448ecf07a43b741e380ae1d9c0f14e5d871e07a4190903f0dae1e6457c8f1b0c2216fc72e503f86420e1c2a78e810332035c0a19037a06e1b7a81ec0fb1bb540ee11f82b2a06f0d444274fdb86a20a747ed827ea06b1c8c7f25031853a213a80fc3770eed403e254829ea01b0dd43bb4ff98d861b2438a86f705453f7e01981da85470cf415182449fb304a4096868c9fa707c413f4fd18192030400c8dc5053a055c7734f97867209127bfcbe31c7231ea7b9cd6d1ace0b3c1a88dca84ef06e4159427384ee0ce41394f3d89123e5a777d0230a4237da772c3630a6604c40c64eaf8ab2057c2538eae9b970e1c6e54eaf8c2213925abc37f16ad0486090829e8da701040ec41498292153417686d3033137661cf8d859b0a0aca60dc09f14252f6e1cf8a7c86130c244f8831314650c26184830d13f52d5636282b496a7097c12d873f80720762381c039006e0b32365c66b1fa118de25f8fb714bd12fe30c861b15e5098e802872084830d74123409f8e060ca404f40a981f6127c8198bd8813f027c1c5836f0152056e33783b2829b3fe479c40a9813e0e2c0a680a90532213c0f4817705f615fc7a840a995c2027c0a6838b034a02a41a881eb04fe035c60d88e4815303ec054809f06de05341c59031034a)))) (q (q (q (ReplayFast.packedGroup 6 0x356c07d81af1afa01ec00f809f03da284c1af814f1f460c547ae414f83060e642ad835f013e0ddc80883a50e421c8c3878d8908b6053c29f831504e636ec523828d05da36142ca817f02fa2d543038653098e403c1ab8f7b04a208925aac315074a1c943498b2f18ce18f22cacb391afe3e820f6cc1b1bd235f40f68f4300f636ec1af8d5b003e027c5ee85950ab636543038f431b760e647bd8a4d165e06e45aa45958ab63654303866b07323dec111859503722cba2cac227197202442ca41ed80f60e646be801f04e60c541d3872302ba36240f68ee513ad09ce1af8377074a1c8437e815d064a188c1394de98ade007a6d0c3631b4107b619285bb0c4607b26ecc1b91ea536863428ee49b0b184430d8e3f15890bb60a1815f20260bb2139c30101ae09ca6becd5b14f909ce700827305fd356e03d801f0cde24ec1c682a49a2f08cc74242a586d20a92679c37d1d6909ce0ee85bf04e532fe3128e3e9943032412c407b80f62b82646c4ab053d32061b885bb16a5316e2db8b5280f701ec49d45b38c32098a03dc5b300f637325eecbdd13f60c3c4f84bdd862a0c2c5194bdb83d20e3c2d84bd7851a0aca59bc1e9071e1e4203dc01f06e201ea2b5c37b20410bc65cb8be30206338a03dc07b003e0bc46cd85b70ad51dde30c8fb68ad7007c03d82f11b3616cc33f85bb01f62cda178c07b003e0bc41ca873485e301ec00f82330b66027c33f856f05c60bc43bb8183072a0d5c07d856a8eef0e540f487770f2200bc2be822496ab05fc112477784661ddc11986df053a3e1259bc49f2066338a3bbc39503060d5a34bc017002203322d9c07b003e06941b4838b013e16cc509823306c61a5c355c6ab0ee61b0c0798fa48ee735b46b38dca8d570d8c45d88dd07020a34185861908b61b0c6b3870f0cae0bac2df81dd0f211a5e1b185bb1b2a366c59a8607014e06e434b80f314991a5e1b188bb07020a34185861905661c1c3868d671ab63f322d9ce5d11c915ae14f89770022387a171c64d208a194203dc93b00f62b82125c35b049501ee03d89ce83db0bfc17e81ed06a23f4412f407b80f6007c04f8f090ad63c446b687210b660b8c1b18f111ada1c8435545b386e2027c2d985b70cf23c94822864c8b673c242d98ade8ad701ec07d81af00f6027c4548363003e0dc42b585b70cf23c9432686f90ade14fc30388bb11da053c146830b0d0915ae03d88f90b8a03ec75e80f50ba63042171c9fb04eb0d7c1d2414f86c61dda03dc93b034a007c04f814f05c60dc413a8a5f144a2a4c34b835f051a0e7c3918d8908b62b342dd8d950c0e2cbc0dc825d04b6029c115807b031d09d604f8a7d14260b8c4e7835b074a1c841ad8315149a054e1468274829f069404f814f133e27944da835f04960dec39087231ace36247708ee513ba2f5c4eb414f834a2cdc33f904714fa2b8400f809f029e2d541ad8fa6829f284c2db85d506b60e943908d67086e0b640c9823b02ba0c9418a8b3f1976312c2b587730d72054c000814e97af05742ac8b658c4e38fa59bc1a5003e027c1b8856f166e267c4f289b513920d8c6d0824a966f069400f904706e215bc04f8b3713f62d5650584b986be12e259bd04706e215bc1b18fa714f92cbe14683071bb12c6e30884e6960b36247724afd9b163b92548cd8920691dde7728ef68e63073404382288d573f9453e468f876e2b82342c13116a90ede4e785c515bd0ab601780cc84eb18fc30c8fd6803f007c4c3424b86f6053618a83a2820b16d432540f38c320ab2054c61b0ead007e49d814d01f606bc00f80f3013e02a412586cb14260c5405886ab06ca0e9c3918d891e7206242838129025a29341ba828d04ea06d411783b70602035c0838105205e0fac3f28685009601247a643b7874e1c8438781430eae18442e88e0083c70edc0f1424b8152007c1b280f3013e17ac1d287210e46359c6c48f390a06092c4f88a250c323c0a125c3650bd60e943918d891e72140c05887210e1e359c1ca824b04560cf43bb83150bd639b4398868e8eef077414085bf0cb62b82398cf4d05d6050c30884bf0dbb156471f468f8bd6297c7708f031d5e29622f5c37506f6297a00fc14d01f6007c0d742899ada359c7408f1b01ae0a2200fc01f01e61b741c781e902ba0c943478fdb0bd51b76079814d003e02a436e867e8d5f1abc1d346e582ba3eaa355c3650d561ab46c486f50e4e06241d283a705563e5a36ec1e901620d9404f8a13062a0e9c3918d890312049c0ae83250d1e0c0414e8f8503c3021c0c040a9829a29f200fc93b029a02a400f8a7d149a0dd41b2809f03c2282c7cd8b0483c329341ba8365060e2bf455c401f829a007c6e6407b8a0e1a2200fc54101520534079801f200e16d41a3864b072a1b2c03d8607013e078436e83050dca0dd4806872319e6284c3848365051a40ec12546e586ca027c4f88a5f0c7e0dec13a877719e60cf411f8d848dbb027c36e86e5144a0c3c68b46e586ea02c41b283070eee2ce465d872304ea1bd4384823f160d1b7682489f083c301ec5198fbf152501ee2c28f80803f02a4058814d01e6099404f81e10dba184453e8a4d06ea3f2c1828f1d0eee035c39386ad020e041481783eb142602c41b283750eee1c8c6c48189003e1c84387828d0eae0bac02486e500f507860a68ae114fa) (ReplayFast.packedGroup 6 0xe04376507d83762f3283dc55d093541e60878026a0ef0de45a85075824e029c0c54c6786ca319a0adc36b02b53fc61bc82749d6f14bc1af8eb690bb217423a8ff087ff0ffc5ce50738e861d8a833c39720cd36ee06b846d1b753b5676a8760a0e30dc4328506f861e0e9a836cd891e8119361b885b70c993b361b88ecca0d714fc834c6790b6e3c92833c5cf050941962db8b34a0c719e46fd50618cfe007a82fc28d0616052630d8148a0bb14fc262505b82862c6a82cc5910855415e23b855ea0ab050c6a95053843a0762828c53b0aa619b42b4504f8aa21382826c55109c5045e08b84a09c1f0e2c707504b8a7641262a885689f53155c29343c787de0fec5cf402d805a0f1a367c54906fe1b3a204c4091f51411e20083ef174d3c4618f8f10a08b06d40db8688888b02cc2225043812210aa81fc37b074539362ac8e4c9edf00bc7b7407581fa01d2767c4a71d9e3b5a1f8c92707e13a2e3068e8aa0770f54262503588ea2a52557c46f08f62aea514ccd9040e32da494c5530941205e40b894b0b3224a240bc59b0b3a2aba162c09f102d00f601e82c485f7160c17d41e38366078a4f4c9e914520c2c4f950338b02089a6bdce95090e3a5a067cd7b019d40c62e286ec9d6f0de42a48df28af30e3c75b43c78af60f1a0e4c0290af20722817c2c70e7d408623d8471126540567cd8d549f03151c7c08f0295fb2bf41cf501397120fbc5c54de78a92157c6f38af8a01b154476b4ff98a3615a242ecff910a611bc42e4ff988fa11dc54d4f5f92823d7a704c3810dc3151c37044c38a7a130a1e3ce09078d3fc623d84811091390629c8e410ad13fae1b5864c9fbf14dc6bb4e8b85320c7c7454fdb8b6a19ac3254fd786d619e48034fd1872e198a794c37b1e513f361ad83150e553f2e1c38ee09f8f0d6c0a64fc186c60632493c92708120ffc6624e9f9d3e07d27c6c5351f192d3609e8b4c9bff0c946ff456f864a15ba7dfc1371f8d3ef61aa80450b5a0d2412f4b0786c22c1a711c3811c4526861c089a09f570d7c7d549ab86f60ddc1ba89aa9f6f0d940c74faf802600340694fab9ca6063a73ac1351ce93e9e5c681fb191d3e9675c88b89f47151c2a4854511ed209641287f29f43037c7de49418026003406546cf8d9e157a493ccc907e63342492c941124a13b4493494189f213cc4a043f1971e2e241f88b8a8a2f148428b84c69f2f0dbc3294f819bd21e62370c6e10abd3dfe2a38f029eeb151c1bd8df29bdf37bc1d34f738b1e089a761c0cd03a23b0c38142cb83060b2a7b5c5b720813d4e01d83d69e9b0db40e88fb914760b32790c35f031d3c7674a84649ceb12ac73a4f1182ca3e3a742c47d08ee13ec54b49219d0a248440741ff971a07fc6474f0b89ea13ec4754a3b86da28ea574c4f509f62ba277bc54108c13ba61af8f58832f15240cb4a6989fe29a2062c0c5003139d614d8e74905b16341414825904a2d5c4164ed98e06033276acd89164121d643a8319061e21ca768c05f0066024a367c6cf03313ad60588eb49d7b0de46b84eb78c4619a275ac0bb0ff13abe0cf81809d0b11f4237881099233a146458c9104162e02742ce85171e08045c34e85840607fc65c4e6d82fe0b4a735c4f509f62a0a726c15f09c538e603080631f1d38c67bb83569bfb0cac7e04de98e96157a426c4fb09fe21326e5c06100b206024adc1cb12b536ee2a4837916b7157c367819a915f2d6c0cd487590ea0c444574a6789fe13ec533492188ee24826c2c37d1da935fe27d88d89afb359c6b68233071e372a133c38304cd35e65908d5b9b162d42395c37b0e563b8264ac37b06f223ea633c0bb0b5e3eba565c22d04e11c060dd8c22861338e423242e98c163682133cd6d0e1e1c540ca826705d10bce0b081f105fd03561ab82f304fd01c6184891712220c1c48f401f81f61c040d7801f00e203541cc8589192a2b2c661817f172e3b441018cec959708047688cec8f0f05fc1644701803e1c04038838d06d20ecc0d2817f15961e1c63385d10cc532ae007800d01e1319e1c682330b1a1614140478781f61e1c7b545718706037c2b84c61837631aa61ec42b09412b2e1c68ed08d7f0c8c1d9414986fe052232ec3630cb91aae0dd891e8cbb14cc75b456f82ae40c2038c07115c1052e1bd84b880e3027c50986ab01f606bc07d86ab1af21974380809f0ade08cc1ca814f06e20d5c5658071065e03ec24f8d5a80e309940c9801f01f60b640ae849f20663184686817d02fe0bcc61e8bb71956046c038814b0d7e079a565c6ab003e0c4c53e46ab8e020da40d2814f15960e2c1d9832304660d8c3554acb8e0206940a78acb18ce273c23c801f0b8a0d8c22d859b1db21b22633cc6711b9356e8198d0c9a2f0d8c0794c6796fe2722565c701029e2b2c1b1845b0d8635b468b823307161dcc6334d1793c60e147888c67834a23e260dc3851e212d561c78f728e03306c32e8987003e06ec04f80b11efd1b561368c948cbb07dc00f459586b60ad22b7c5d3076f0edc67b42ed860e2932154c35b06ba257a139c22d06c21a22137c38f03d20e1c2a7884f0cba0bea123c6f50d120aa412342258da21b54344870105163fc4137414f86e215ba03dc28d06ea40a40b582ea803f356c07d81af003e01ec68b814e83db0dc41ab414f9276053c1b8801e829f)) (q (ReplayFast.packedGroup 6 0xb1c0ec4cdb830a3bd47de4a29945231c2622c38f188932fe2ab8cbe965f336c5ec407b86b601ea557c35b165d203e29e880e8c3b19dc30e4409a1522aba201c403081132fe0b28cbea09314dc824504786d21aa218dc38906353b0629b8ec09d170dbc74541c9855e0722123c361048d03561c780d480f70c1c03d4b2f86ea2cba7a6c1391e9909a61be8268839f0cac0e74de38aae18846f150278aae19963108664a043155c80cc38d0cde14146f6501596aa1c827fec66b200d3f6e240893c9f270a740ab8e2e83cb19b40f24ec986e216ec7644db9818e36e27c1c39706ad30f661e8f589ee314d47d540f781ee3c7a2cac307051a16526b8c35f06f2152475b83a501fe35c27b1c52f1e470d7c7ba4f0f86be04c480a4ef186e24192761c35f20293af62a38f3e9cef14cc09883150d2139c62a48d749c7b0d8c22d4e0f86323fea701c4791aae3ffa3c3c7870eb937be1bc84b89bbf0c3c6f78b0a9b570d7c29a818c861b0c341d14c8f9e4615a2645c5331ab901ae18e806a9693154c5a44c3d8e4235b46b38938969319c43be494986be249a49cce81204e3c6a49ac5411fb5249e2a4852f07463eac3908729014e35b43a5819b0abe035c2368118924309b4647487381620622436d06d0e4521462818f5c85c3098c81f42df90a20b8416f8c4a85c30b9c1708c8a90a333041708c54907b16fc36a483b86163302407c4891ce120066358b8703f6322a3ffc307074d1c0e391903e8c5f121c2b4461d8a761df424685b51de117b62a4854f15c1149675e83a689d7188c6d543c78c4209521a9c087039a088215fc60d1ced0676425814988fa11ec432406b83d2377a02ec4811311016e0a48fbd07163eec119836706a61c0c2cf83b3057e0b340e5857d00b601740358e390b0a2d2441d82c50cde067448c861b12910b1628f852309c106762c2851f0a46060c0ce88730c3a138443f419d8b7e147c2918e3d028613ac49c8e03122505260a482bf07160d9c1d9819d04ae3ff20cec38b029236041198d65147600e46ca81a91c3e25da0a4c19d0292160c2be908a833b161c2c7908a829306741e3817709ce05220cec5850b1a422a0a4c5ed07160d9c11982591b0e07446c085251eee1c6c4bb80e7035a3eec7c280d7051605243178e45058a20f44368311033918be3ff84f5100105261c58367046609646c381d11b021c6c4bb83c7035a01bc7dd8f8501ae0a2c04f81490c5e19f624088e68c5f0e2c1b38d811cf608cc292897704b207447bb80e7035a0b0468485bb093d05260a4854902121ab43b190828293120449e8adb149e0c440a445ed87160d9c33c83b2878f0e2c1b3823304b2074429289771b023ddc07382c11cf60afc1d9862f0b1e17b421688510cfa16e41ea83c70992203c4268e851a1121462f6842d03a216ec1ea83c70cf6203c42e8d08901f027c42845ed8be617b2317c38b06ce08cc12c81d11f761c6c29289771f0a36047bb80e7058239ec1d9908b0bd2161c2e885850bda16ec2168e7b07160d9c1d9908b0bd216fc648823304b207446c383d50cf60f1c162862f101d14961c582bf0a4a372c33a462f9ee224842d8862f016624d22f6c567093e3e0c25045259c52018c84542bf84660d9c1c582bf1f263ef41ab42bf87163eec11980370b3e15f41c582331c1e35941b382bf06ae016c0358927018e017401b8fbb0b3e0ecc29285671ec617b461e406b80ca01ac13f45258466383c6b2836707160afc1ab805b0a32249c292846100ba00dc216813d07ad249e1c582331c1e35941b382bf06ae061c0d48ec2878f249c82383c71735081e7879021040e4062810cb7b041631aa7b8c877110621e4442887311024084296907e9c1f0e2c11980371f76167c2c48e0f021e16ec70f4f659f0a0a12009c013001a033277ec3771af13a861bc8ea11f41384e1bc835f1ac537062a48fa0992702c47f98f408ceb08cc33a4c45846619d46e0469186be1a4481f4aa99ee2042a241d073088509562ab866083cb154c77e4021804207ec0258f6503c90946128825506ad0b8617082dd19250b7e62a82df18890fde0448aa887bf0fdc2418e1307bd3d767ae8f3880eb01941f44047808e007403a4e5b8aa2396a829c5f50b5100ce019905287a700d41e950b58b1a0bf40fa4e0b9c160e82859c2730e4542c656e89cd0b8a2b6a857c37906be14bc7cdcf9b031d3f4e2408df29b8f097c12d80991b8d38e61c7823305321c6c7dd81871f7a1c0c00c8e391fa540761c6901ca15b0d441a382cca157010458e8e7b03b1031605f80c4a06b016c0134aaf955e40d454d50a9886e11bc81a8aa48c5f2fe45f3862f17f5429e2a4836106f237ca852c333074539fe18f8e7ea1470c145aa50a186320e9a77cc35b1df1427e1bd8b50a13b049c80a509b86f609d284cc31f1d11425e14c82cea12b1c847ac50939bf63dac33f50918cfe053a82dcd6d1ace354c82d8f02a11f154c330503f86be40fa843c389210d0c6e18d8ddea11b1204818c3852061056e1c6815a8dab305436a8cf6a1170e2c3c850898a8e415a6f6c66f1bd9421e18d8e88a10b10e40fd820919613c3e1d88c73171e081465c4d29876208a23aec75d1a5207e478750838a5e157a66dc24319b542060598bd89f4f3e9c6384d29991607f465c4bb79a5234dc1f98bb6a0ff) (ReplayFast.packedGroup 6 0xa4a6ecc35d0ec21da437a869905270a4c19c8b508247048c2564a8f8a8e120a131c26320dd28c654786191461361657a861914b51f663ec89949ae30d8c0c74d158a920d7c7504c1b9b8235b43af85490a5a415a5afc0131c3517962f28fed0c792cae7b78e1e963f029c7e74287862e0a1a3d2c37b0f491ea61bb87a892ab35744c247ed86ee27323f4c86101a21f2c5f147e18ce63caa3eec68b0e311f6630c89648fab152447147d181ea305473288e28d4f1a9c47b47cf9592186452247cb816602c44be469b8a921a6c6e047c9890234523e1cd6715ba3c6c47147c186f60de447b47bf86da097a288c51107ad000e001906c8d0f000c34347bd80063f62005c00300151a36001868c8d03000c340471980061c622b6c0030ad91a2e001868a8d07000c34147bb86f20ddc44d47b9872a16e41198e7b019217347dd8f648f6f162c21347b19eea2b723d4c375134d1e9e7ba8af48f4b0ddc4f047a38b7e15aa3d0c28d1b091e7e23b8ab68f3b120423b8ac68e2f1c5c24089928e3b157c2a38adc8e2f26544aa903113251bc66b890ae8db3226c84688f4844b0e1c31f8c1b01be08b4592861104491af65aa875e8d4f186445c42bb9ace0aea159c50b0e2a37641594511802212b2260c72320dd120e1bd8d631655112e1c3863f1ada359c797871484df0a6418e826e888b3b5458543bb8cf206ba1dcc32900b50d0629a83871ee20d0479043b5869a0b3a0a6c6d10f2a2be457b86110286421a004c66b1d99000e22284f50fc2002400181a30f3d002600480030fba435c253844509fe05343e487c106be3df418783750e4636b46c487d51aaa049c81187ce8677029c7d5400380061e9a0a6c003034a1e9a003c08b0231000e00387dd094e14440018557023b0f1c2c2858709c1000e3ee85111bf614fc00384450a92000c3df84ff0fa204740938f9f0fb2053479286510f960dc418a90ed0f61053600184450b5a112c24187ec823b000c6fd87bf06c614fc222852f076a0eec1dc818d0d86362438b872306762d7c58f814d098204743e5451180121a9c1bc80070fba144436c8d6d0e4205347be8cbf0d791b6622280070aae1f746a981430d9b38fc2c58ed68d7b14fc15f87b68d4f002400390210f91144629f800306be0d8c288866f057e1efa288c53f057e1ee217ec08b0301002600187e8800f111427a87e0800711142978009000e000c1dd83b90c7e151c37885110f2a1b443b0855f21e61f743668f1b0db20e1c7408af715f2050c308879d1d721f0c0a8838906463a2c17e86bd0f7a0a2c35383630e3a434413580e48f3b0eec1dc84450de21b342a3852f0ec2157c1c387dd0a7e43cc31f82bf0f760d8c86881a90f3d1b363ee853f21e6111429783bb0772144436686f10ec21ea40d282bf0f4213fc7e087a3024e3e7c0d487a521121e723d4d0f3088a13d40d287a88fbb111427d87dca1e71f2422283bb07721bc4391909a8897111429783b5077216b42db844a8a23111429783bb077218fc2a3851088971ec405d8b2108961b22878c1bb041d43be04683c9091610ba7e2c35f1f8943b629a80bb06f23eaa864c28d06160ba26c7c48b1ddd059e2ac816703411f9611a8eb28e0b40545a84483876a0ee4296847509062c2a36cc3bb07721c141c386d8888b11143f247e78b960f1a3d6c66b1be914c61cc86250a611ba61cc8df88ccf16ec6ca84c11cf1111622290c8889b0b9c3744445889a1f3c3d6844509fa13dc3ee90ed0fc21544824877d08da1f9c2cc8d8f1fe21fa439386950bce17942d685bf0cce0d0c6f550ed8ac219b46c787e8a1d7154471f50e99b8a00641e784c4a1cf18346ca46d98db243962698af8888b11143ea50e38cee1df2870c3e9001a0f5286fc3d51d81111622681ab0f9e1e7c2398444a1bb0d3c0f250db872e079286cc3cd1e91435e0b686250db9433e14c831f1651113622687ad834e1e9a225c7430895113686787ad089a1f22867c7ad20a211b424384950faa1e7c222c3b507723ffc29a84448f5b1fa43d6867b0f9215846c7c54f070e18fc1dd83b91fe21c846b68d670e2e066457c8ee10a66050c30887e11c7e1f723d6d0d7219e435c3ea90db21b2153c31f83bb0772053c3d685331b1e1dc286dd0db0a7615a428d87dd0792408c0bd8f44a1b71f5486bd0d721b306ac3cf50d7870e06b425c87c88db30eec1dc85110db2066286acd6d0dae1c843cc8f590c663c0a317c5390c5d434e0cd8d6d0e423fc2868c3bb0772144436c86cd033603fc0c750cf890e1f52866c08d0301432e2198dc4a19306b43e450c78ab23b5a862c9d101be239a010c2e7004115e62e88578a1873e140d04e0b86f618fc116835d1c1543068448daf9b5e38f2796c38f1e593ec613e80991f6142fe22a83d0a17b157c2a38549217713ec47850b986ee37ca844c52d211136761a58d9c8f230e5c3c8508582f2139a656c4811e7d31a60209064977304f4583c80f0a42408a143c1bb160d04162a08104838f12dc01481c684130d6c7ba41fd850e07f465681fb177107f610481fd17052df61898ffa887302ec5be8b208407421421c8c690406322285bceb91ac241ba854c5410ca541fe2c4858d0cc141ce0e88f76a0db046c02786808d0f013c04b86869bef0a7479341c78236071a124c51d0a3637dc1249022a0cb))) (q (q (ReplayFast.packedGroup 6 0x302a2cfc5d10b3d1f762a487d989f623823e8c1cb1ac91f3e1a88fb104bd1f2e1cc8621204e17a470047c990ca171441447c389f620e23e0c4fb10bd1ee627d886a8f67145473e479d89f61ff233dc67b00311df6240847715751c7627d89d888070f8c2d2842687ff3cd420183ff1a311c5e1bd838513411be670c80a48d7f11dc55e46bd872a430a358c6b102151a9e36e858b218d19ee70c877488fb11f423b8a948c9b151c844855f09022aea30ec4fb1585182675c8a2c8c0b059473f452b89f6272a165c163059512fe27d8a7886b316dc6cd42f389f62ad216fc47714dd0b3e27d88c48597056400c40f387ca10a2077c05b05260dac07985b70c9a0b2c11280ef1b361aa48178ef0844b0e2435f40ef81e603bc167829320d214fc02d814f0a5e2184112886100b6053c07782cb01e60b3c31482930c9a16dc1b5832914760ecc1a6825f00263b640fa801702e20b7c52282df134e306c45c42cf852641a428985cb1bd90b2e077829301e641a429f805b0b6e053c297836b10c21be4152834d071a096c0e58225859611dc11242cb948a28248648abe844b182485e40f390c2157402d814f0c0a3a3a077c1a50525016e14988610cf619bc33c805b01de26440588991013e2874079832315e6069438e88f31cba251c0dd831718d63a8c58440f394b20c2c3148a59097e0ec466040ef80b60a4c43086790cde03bc19183890a5e0694079848113262bd447a83651e721b0c5aa822513bd03ce7d1852f1e7e157c4ca87170d7a222a077c0ef071614bc0d280f313262bd452d88f506ca2ccc79c40f39f4614bc2408f3f0fb226546f3888a81df14bc38b8f390d861ee40d282ca80b70a4c337867b10c20eb41d880ef0466016c0d282cf143a23cc57983630ee603cc3618a591c7a2f6c6408ac4859f016c11986790cde19ec1b582cf06b216ec6408b370dbe15bc2c282f31b8d0d662978fa30c0a157c3af87611b120d645aa88a72182236a1accac91c7a2882167cfa3046614bc16785bb1b36029c1ac855f090223d457a8a1f1a2e296a1acc52f0ebe1d846b38d890f3a063c3b9836314410b3e2978fa30c0a157c3af86091ace236c3e78af9159103be14983b1075a19e4337867b10c2069438e8fa301de14bc1ac82cb05b20b3c297875f0ec235b46c4861d1b82036c06c87b313c2267457b8fc1023605440968dd886b31c747d186a70f721d7c167c3590abd03be3be8d950b761c747d19041147614ac29780ef059e120427d8ae6859f157c3af82cf15d103be3dc875f0abe120457489df1b0a03ba3dccd6d1ace37044f08eb9134d1df638e8fa30c0a14bc3be855f0f721d7c3b08d6d1ace36246e08e3d13c2267475c9097134d18263af87611ace362471e860914411eee8568edb05a51ee65638ac92062271a3d4c1cb1b0e09743228f868a570b2c29588ea8d4f18a445c86a71076229a1d5c3ab064e3a721fcc62307f11e767d288f68efb236c29682ca8e3b2bcc57889dd16fe23ca30ecdc11d022782302c7c90f3a2bc21acce6115b10a4e14987a90cee1c742da848d1c82187401d8ee30196005c3be854316921814803836f068e0d641a18a7b15ba218450888e304961c8475087c3139a16fc2cf47a994f618143d487c106be2b741d2872111c635b46b387c315ee3a0457c85bf2162050c06b86110c32292c3d8c1f30edd1ea630282930cda436c3e888608f4f0cdc174471d94f60a4c43087a7156e0a4c33690db0e39185630a87228f4f2adc25c81a70f811e960f8876e8e3b218453d871d0f7612e238eca7b10c240443d284b88c0b069c149cad9035e1c7453d88610c0a0a4a3cfcf3d101e2c1c4a090ca8c0b0dec297895485271c743028a7b0526218456e8ffd0d960d644c287ed10da0e9238ec2930c0a29ec430871d0df606ba38ec52f0e3a0dc47fe87a50b6a3c8c23e8aa11d86049c27d8b0715a11cd61af8f9a8e3b0dc47fe8adc8df73bc41b885b51b3600e43dc83950e6a0762302ca7b0c0a21843cf8f628c133ae44f7460594f60a4c302860915ba1b9636581ae8c13182433587e88c132b243d28d791329181643083710b6e14bc3cf86051de208cc6cd80391c3e419c304460590c218143cf852f06be1ec436cc66b202118566c48ffe8c0b181423b88db1a2a271a149c29315b10a9e37a835b06ee08b41538272852721841498615151a3984297835f0f4d18561498861090229ec30a86fb1d7a2b7230ad091090214bc791852f090218265648fff1b121d8438e41c18382070c3ee42cb8db223da149cadb10c229ec16586f111c614bc14984ff09f626145508ad11eba2d3418a8a10852714bc1af84810f963c843648d890d5a1c8c08383a501ae0dd4180815d12ca0a4c52242cb94f618240d7835f04660dc443086150b761b946c48723074e0e941ba8a4b062a0b2c50846e58a5e3c840538d9a8c2b2adc25c8e0306ea035c22c8a4a8c1321847308adb14f6218430489850a5e357c4e6460994f6218430a86050c122ada30ac5bb139a14bc1af83771d860e9409387231b123c8405384ff09f62a8456883c91fba408a304c4b91c061b943d446058f763adc25c88da894b04ac346856d0c12129430a86049ccb05446ecc2d700151d161bd852f1ab91bee7b1899485270d74240852d016a16bc6ec8b0b0a1211243a286990df6) (ReplayFast.packedGroup 6 0x89a01bc51d012200da326c1090aba19e4250451d8a3a2cdc01b8d950c1e169459d4037821219e401b855d0941147601b855d1faa042401b8b3706d2157428e849f0bea3dcc4d1451da0f600da259c5a51a51093e1d6816905ea15fc2c182c506a608844ad80cd049e07b400b829e85eb0eb41b487311a522cec70e80cd049e005c74e41698b1e40ca01bc1090cf200da0a0c07f0281059e2c7858b05fd00de08483ad166e0da401b816702d2024406080c90596060417a83911fc10bd6064867b1106088412786e282d300dc0488afa82cf00dc048877d006e2cdc0848afb014e059c0d2852f0fba1d7c3b08d6d1b12063c0c5833106c6049c0c081430b1e256c45285490331059e7548428824305a46fb403782120eb459b8149006e04840b3802f00fe19ec73a8a2082cf059c043807f02ee19ec25584e30a2614741eb846282cf163c2c08dfd1441048657d80a7019203040b3852f05961f740c08761024e1daa01bcb370f1a00dc090817704af189c273425383961eea090c109166e1e3401b814907a206940bb852f0fba139c3af86210afe359c4418dfd0c1e12cc3264037966e1e340a4810906d22bec009812102ca00dc27385ad04ae094c02282f5044104861d68369024216342c18d0a8243089c110857f039640d412784e702420d5a3c6c1490b161604685414182f637dc33d403786d205940c080370f1a388400b81cb02812cce2be822693a712ac70c8b32807336a401c825a921723a406f89d2907b20f4376890a83ff07fc65b44b3982a12cc25a817b18753056692817b096e30d25fdc03507b12ed62c084e0976307341114b5d84660da476f4b5b81ea2d560d28108967b148c5994b3787620422438c8710d36241a371c1850dc5220e2c787c8907b1a6c4428385107a1bb2438c88510e240c44414b33991a0d5a594c0df0b8a23a2104c411080a2e72084c20902112c9e27d8a86961311d4818420995d20822304c60915012c1e2f98f3a8213042425f4a8989f62a22574c53f057d2b762138035085928262ab8f2a82df05bc0b4867a934b04f481249a3885a10ac2f98e9704ba00ec71041098aba06bc0af85590d9a04224caca091c7d1f262c684e6821304243e043918b1615fc21642e986be4272142c58709cd067e3e4886680d3129c27080691c7d0426084855d0d4e06ba084c55d021206ba0b6c37b06ea22fa084c10902da0e5411985cd05020a142c7858d033d05b61af820905d20e641d287211ace13ec326839102da189c84c47a7877a1192326cad71d7229221ccc37b06ee274a174c2e90213060c104855d02120e6433f814f0e3619321ccc10906be082437483990efa035c1798d5708b519361af852f0f4e151c1bd864d1fa61d846c18aba8f4f2af47438a50821315743d3810921211f3e1ba83771345042610490cf06be1f3c37480d704121e9c29787230e4e36243568f211aaa029c09385411b2a16ec0af810908da119c290824d0b163932084c0a7021201bc0c082c704b91f2e2c084e68f4f14bc3e587a70ec236247ff877d1576270c8188abc8f4f0d7c3d383a506f613ec4ca47a78a5e1c8c6c48fff0f4d1f2e10490cf06be1f2c3e7c3a506ea0ddc27d89a48f971c8c6c48fff05e51e9e3268abc87330e54119818306da1ba44a08fbb01da03ac7c2907319410ba62ac83990cd61992104c209108615740d786a70412217c4188ee51b121c8c3c287a71f8d08263e7820905d21f2c56e88c30a9214bc5838d890ec22ba42af4b079c7a3f045378af1824e4092574c2df09023d2c53f4add8d4e1f2e10484be85d327d4104c7cf0412120423b82e90de2239c46b8f4b0fb10ba610487cb0d4e11dc240831515ba36243918fc7066e0ddc17489cb15aa1bec55a4add9dca288455a47cb8f9e082424084770a5e281c50a85b90f961c8c27d8d89141e3c840538f3c8f9708242408a1506be3df44f68b2716ba1f2c7f28a1695870dc47fe42098aba08240d7474b8ba2378a104cac30e961a9c297820909f62b5a3a5c6a715861f3c3a5816d0c4a0f8c273474b8e962b2627d8a488e970c541b8835f0a5e0dd4864828d20de36b47d587210e461ca455a80a70e121d2c2dd8d950abe181c1594ac386be14bc5618f75142d2b0e55f84a70c4238ea55fc4fb141d2a361878faa94b713fc42547cf8aba39543e78a5b09fe1fda52dc7cf0ab2057c42690c70b1638fa52cc4ff11991f763ee855e8f9f15743e781ae94973b944fa4a3b819219ea3e7c7cf0d4f057c35349fd89f62a7a4ceca891dca27f23e7ca67147626743e74a458a423bda4cec371072a1bec7788359007237e23e7ca3b0f9e2674510c60f1b291f3e3358a208f971f2c0af85590c4a047c59482ff068a1f3a51dc15f0d4e1574407867f1443284450ec3710a2a183c3274a1182be156471d8a098b16138a407c15f0c42203a0a4c14909022a920cfc19f09cd27be6718c1502022e5a01cc0391c3d26762978e8509fe3c8c4ce49db88ee1a6a4e6c86b10d240c44154853904e2154818885293430d0c72b499d94da27042d58a9c932b2b0c54485ab13b519ee33d80c10031264e432847510ad25961958b3c92ab15243fd494184663e0a475c3791f8d229e2fa8c9090db15245ad483b97f62ed407e8c1e901f139c3fec5871c011fb65d68bb10bae2eba3f4ce2b218a)) (q (ReplayFast.packedGroup 6 0xe3c03543e186f23f0a1dcc54720b50eb61b28c9286430db471c42f586e216dc32942c586ee0dec1bc889e857f358475c42a58d7e219a14fca6f08de2992127cb2112d503260648a2c844729fc23a8a6e83ff02e40f6c11b0d0d05be35b800a82831524461410986ea3fea066c37716a1032686489f480db171453f4063962a10aa00bc109002e0f8400b810900c60ee40d2838b04660da42dd82f5190236a400a8dc7203601b40b1851f019101b61c5823306d23a72031c109002e0ee40d2838b04660bd400a8b5f1f7a0a7c0f640178212005c83581fe806302442d38062802f04240d2801706d2088c07a85d3105200c436a822502dd00c603680310b1e12c40b287c8806304241d8822303fe129c036801706d214fc06682bf028205ec01884c70c8a0764710875d204a16a2111d021021107fe00b87c083df217c41b90c9106107362ab907e82df01b4258414182120ec400b8c910b52050481281730a2d05062ae814082d314b45844141893e264c0ff40cd9032202440d852f1c1a40c2036c10900da005c152838d029e264c066852d10ad0336414886720622192036c109170a01b4048816900da04240668a21039612ca036c06d0b0601b40b480170aba16ec2c4819d094238ac432406d82d2042403683210282088411381cd0afe05bc17f406d82122cdc03681ef002e067429784ff10a507be1d683690aae3dec3108223176240740e58587058a01fc4e9824e80db15742508b3702d2088411381cb0afe16042dd8d950c1e129c0368fcf09c105a60b4809109f105a60b481ef07fd13e600b8a5a87ff04240b48321044e15fc0b282fe82d32d5407a816907fe11760bb888287ff05a40488169166e042400b836910ba0eb442583ff02ee05ec043807f0a5e1be427c89cd094e3b3c3c68dd508ba096a37cc0170aae3b5c42643ff90ba042400b836900be162c2c0858704462ec480e8f57039637544e9817702f614bc3d984f9098a27320b4c16907fe163c2ae849f0b0610b21ffc169166e09f62d28226849f155c31084e082d3005c4c9855d093e05a4425858f166e042439883d50b060ffa0b4cb370212089c110857f039a05a412784e702b2058c1658e4f0df1005e084801704fa1eec17a8b5507721f740328cab081e2d723eed04702f20da411283b9071608cc00a829f1f6a0d5a3ddc27d0212005c1b48a228d6316242c185f884fb005c0a78109002e09f478b81a50d621eec2d08f908d6303d42ae849f1d7603d42ae849f0d611eee2ae847d0936338a358c77d1842352c68690c512162ca444b89c3070e14b431986e0805b1104016427d96b615f413e81770ceb1614142427d82120da400b86750b1206942df827d0d620ecc6488ed306e614bc4f7846d10791ac62c28179050919d62c2858900c6161c7e4466586d238441d9427d8ba6155c1c6866481b7036c06c868a819308cc2c2829f09ca148c1ab4063865a089a00bc109002e032417a81a504fa422c0318e1b1b8509f6084801701920bd41dc81a5046609f42dd8c811b520cb470d807f16650326084801701920f8619183c382ca062a064c109002e0f0c06483b9034a0e2c11981ed002a0a7a1e1c01702120bd6714838b0ce9062e0f98036807308cc1b48038819301141f085ad1ec1005e064846d05ea005c08483690aba0eb41e181a501ea1eec33984890a5e1f740378421083605ec0bb818b1d9e029c35890bc8fbb12242fa83b106d2229c103858f0962268c5b681650da604f40c047bb834a03d424f87dd02f605dc04080890f751f7624f81a501ea0ec46ca87dd040e324474d885909611f762a085bb0832107c2bf8fe11c9e139c234815914750f0e084867907851f46253905c81932d6c064451787c609462bf84e68193042433c80c88317020404483e103161e3412c825f03b209441608e31160e029428b8e968f1b0d440928e1881930bd4064817b0f1a12043be902509f62b523c6c0c902ee05ec17a80810112005c3c687bb8cf639d4793835119011e36064817702120bd41e183b1002e0f8c273878d0a2a144c271478d8afe28a421386d3057e3a5a0c5c08101121484255818a8787005c08481a50a5e19bc7ed887083171be41fb40c982120ec457d80a707861eec06480c1034a0b2c0c081270f1a120433e89d11b8214bc70a818a8f771df43c6ccb703fe082c2c18cd8823f155c08f43c382120ec417a80171fb632dc319863b19b2160c1f5857d07c615fc6a48d35183e0f0c654476b8afa10b2326c57f1c9d0bd60848b850c9a0bd40848017034a0ec433c85a90292174c3f486451a11128e2c285fa85eb19bc084420b84162e3200bc109170a005a01bc62705fd00ce8568d86802f005c04881090cf200dc00b810906d215740d2808700fe05dc0bd867b1cea3c9c1a884a1029219bc2dd85d304b600cc3f44037806e14fc00b84a7006202440bd903a806300d401884c4802f00dc00b8b370212157433c806d15f61284066c3c907c61694215406d8192030416581811b8a05a4273858d00d9005e59b801702ca05a412b401782122cdc2ae80170cf2127c0b485a50859005e2ae849b166e128c084876b075a0da457d8e1d05ea03342f78017046a1f4474e476b839a168c69444a382122cdc2ae84a3049e2bea398c1cd1a52160c110414182ca021c0a0451d83de) (ReplayFast.packedGroup 6 0x32547fd46ff8c0e1b6e29f8d7689df0fe40d18c9513321b6c5128e8b15da13bc707894c89df0e3c6ff81e915623c442778af28db7068c4cc8c9502291a5e80a83a2852f002c14b869713ca255c1bd8d7883231c8439187151b121bd414581908d2f3bf44c34603834623ea14bc4eb0c06255c4d4829716421b0c6b68b5709662772301c603130d1a2e0d1888c8c0713ac7a186028d0b19ac1b786510a2617e62fc86608c0708b41ae8ffb13460c147ce81b90116168c114459793ba0ede27889d6857713c44c7429783462272005c00b157108364c987bd0c8215b200ec5350e69002e53e81a3003a0edc005820d11f20d7c4a5837b1af2265c34283190d2e2972106c1a3041a2392135c35f06f618fc81f8723208a1ea2106c0fb04ca08341af837b0c7e09ac7ce84c10f5109ae622869701d241e418a871b1425083619c89050f5e0c643d441ff85761fa20dfc5170b51002e0d180fb03fe1fac47c89e30016252a06ac35f01a9002e1af854f06f618fc1d28a910e421c8c393890b1b5635b46b386ef015a02e457b819b1e362be408d804f0006171c135826d0d16002c34e86890896180c38c8297037e0c4c107820d0b2e01da0ffc1a301f623941bd854f06be0e9424187210e461ed46b68d8915ee066c48581ff1b550ede00e86db076d1a162a786848db71bfc36d47a98a9e0d7c29a837b207e3eac1f086910e4202e408d8d6d0d0e066a37fc1a311ca0d7c1a9854f0d0a2932260c35f036a06dc3e2868909811b6e1bd81a314b6265c47c8ffb0756402a342c2eb061e1e8a1dbc01d0caa174c33f83b6876b0d441da459f86e208cc6cd83971f76167a32fc3630dfd19761b1865d0c161a122cac4f115150d4e0f4856f07fe0c941a9443f81ce00621a9c0e901ce0d4c00c425584aa1b1432e427786e209da12ac13104a90ec62cd8d8c850b0c5470340438d06010a09ac135027200620aacd6d02a909563058594803b007453e41cd8286035c272865f1df5072629f836306e23f040c78127014e131c3228d9a803b2b8456f81a311ca2c1c0e4801d0f221b8c142401d83920de4583801d050a273c526906f061e1c9c7b88695076228a449d81cd0b36077c21f8cb10b7e15fc12a43b18aae0ec408e401d9bea0de41af89cf0fc62b642a683a50e421c8c39387251ada362437786950d2637840cc890b1b560384071811b014e02e409386810db6007418a8319142600ce019893a83932c1c0e487910e960a123c8c5d103e61e420e4cb0703920a142ab837906e214d44e78a4d20de0c3c39187270e4a3dc46c486ef0d2a1a4c0538dab024e2c245098ae90f522b4c49d859b03be10fc6c6820f0b7e18440dc866906960d3460c82d49613049c1b890c915a614fc25384c71f7a19147628fa8850b2b644e98a4c83932c1c0e4811f02ca189414241c986f20d7c29a89cf0fc62b642a683a50e421c8c39387251ada362437786950d26066c0cc890b1b56038407181470172000c36d801d062a0c6450987a91275007611d801d1276166c21f871304da07241074b0794b62b7a565c325206d298e1bc8d7894b70ce44c3403383960cac01941cf839e006251dc89d13ae267c18a8ee51b163ba221fc59b087d28a61958cc28f530dc419587a8943b02ec4b849d3861e081a4e6cf5907460ddc44e47e186322442389c4d30c7905be0b78132803b0c9459c801d008f06d40db8714803b025c0fb832501162e1c00e87e1008d07460e880188de70c641d045f98afe17e20c8cbe103211a5e6be909485d7153c1bc8619061e2c9478180d70f2e1e6c14187130d32077485282ea861b0ddc18646658a6a0dec7b880b9015a40fc34887211ada359c2f0cb3f0bc1146624986f287572c84361837b21463fea08ac3151ff5035677283131ca500e6119838b06d219e483485b706b2045435485190072199434b8b5301aa0eaa4d1c0bb1e262c824c9c377060e0a34859901e92c70c1c4adc28d1c1516ce2d9824a87f319ac1fc492186c6388a3d4c7a920ea094a485c5351e41178657b8e8115f2046c07186191cc910fe2f0843f1b25229e2b38d0684c71864131489f86e241045a948719a42101c5d647e78a9e120a2c4c3e3085514a62c4858d211d07b657b81ed1d0113ae33584ea86070e4c3348529060513ae2e584ea84ef096c13b8652868f2d5c4b1433d846e1f9a168c351068e0b4206ec71b0642146406e424186b606ec120833d05611d563aa800a90bb16dc2fd42bf857e3df242cc47b14c516be0dd881a867316bc19c48538a8e2a02262cef506b10ce61ae8d7906721312193c3270d5120f62e68ff68fd3359c6b68af71272050c7f147e7871e385a3f0c6810d391f76073876d81d2006236fc1e90eda1b7a371c397204d132e3358a0884370dec7fd4121871e08cc1b88359188a030c05e80e900321b8c090411586d61aa41c582331de20d642db84cb16a6086c08a44cb8b6e132a087cc45021e0d623ddc5570fc11e3623a88e68efb0df40ef8aca898b2c8405d8ff283a72c740e984c48c03151c4744115822a1802398ccdd1242302a37ccb21103d1ade05980bb1045147e29f90d885bf0b7c42144f99216219a1d8c4a71439081e1bf8fc4833b0ec4103414982920672259c66b0fcd12c63be899282db0de40b6435986e20d62077c01701dd0ffe11986de80d7))))) (q (q (q (q (ReplayFast.packedGroup 6 0x55481f457995da279418a860b09e209c46d08af3129a0a2c0b28325109d15b633583f91bea165a252c1a3094a15b453e8361152206f22b6cf0906c22a4c576831515f91296021866b1bea129418a850ba03e1c8c6c481bc894b165454243b5958213c456243b194660424523439395260424566435d8b6a12441064303a192275a17ac88118c222a215dc38705750bb60f482e4857735b46b38e8115ee035c0a18f331e0e0aea172c37b06be30f44468ffb11b90836062820c84cf0c5c13342b192220a3448b42a78b0615fc18d424184822b82151cec7139d09c630581311dca1b1478a40438352010a133c1d518d5091e18883b0811f023c2458118848317144e7404394fa2b7c0218986847b156c2bc4043808606da106c46508ce0f3c21980188087010c2f6820d06f208f45a887211ada359c0cd81990cb6196406b81430b7e18443d88c0e847b010c570420d80860bd44e740779b123edc0c48507054d010e03b874b0085070e0958e64837b284c7728ad2808701dc1ce800b06be090402141558e462c14569404386f2010c5a88721149a05544e7404383863eb41bc8b510e461c9434987270dde1c8452689cf15d22b4c2998d89031a04ac09786fd1ada0d743f180e30d1a08340cc850b04ce0a54021893b0b361df40ef85c3041e06f42b6404381f607dc045832b008508362998d89031a04bc37e87e3041a24ec2cd877d03be36342e1820f05ca06f4252420d8286049c0458f4e83870de4176839f0e4235b40e1819b0a16284c5268993139d070e1bc82ed073e1c8c3848d890a821f8c509835d1dca2934569828d094e08f409384c70c0e2f5c4e781c301c6264c321820c847b1c246c4818d03120ac415a8507048608f4123424180ee0d7c867837916a21c8437e8d6d023e16fc3128557032609040ca8e33028638fc51d424186f22d443918d890e421bf408f85bf0c4a0b642ab84cd0caa064c65f8165147608b413880e101c60c0c0d981dd05160bfc38a83050a16141c32083e1031a063c5a5811b016e1d5430f407780ee0de42fc8b5082ab08b40aa407785460d7c03b8603060a0de41c9814316a21c846b6824087270e4c1da460386f20e7c3908d6d0c06051c0cc81430c4639fa301c7211ada0de418f860302860902301c29906de0e4c30190171f1e003485a460387260c741dac6231d1101de03b8603060a0ed42e886231e59180e0a3837906be0e7c6b7837906be0e7c3908d6d0cca035c3018a128ccb378456c460386f20d7c1cf87270dde01dc0a18acb0c4624ec2cd81bb041e07742e8876e8a9b1644877881685fb1614141407780ee0c54509407794260de41af839f0e4235b403b82418332051e2a68ad880ef0de41af839f0e4235b456c8de106f20d7c1cf814706ba013c3f18ad9068a1c9c37782a301f60904096812900061a7417e83251276166c0dd821309ee01da17ec35d0fc6050c1c982f9219a077417e893b102e43c217ec04f01f607dc045804380862e1a120cc29064a24ec0ea8700828f0e74005837906be0e7c39386ef0e4235b4151854101f62b642a68de10332013c0a38241025a1f8c1ae86830d3e0bf419281d51276166c0dd8da304263d6c2d442fd8286433417e85a9102e32e217ec14305f90d7607089ce84830de41cf87230e121bd41208c29064a24ea151c35d06be180a120c24105463c52301c12706f2180c176813d0cca14cc6ad818c8ccb294c4e98ae485db0bb4509460386f20e7c2fcc7211ada2b645ab8a4c86bb0de41ae8b5089df18b478a43b5862a1f821aec3790e4235b41af81270e4636245a08199028605f43118c0905fd0bd62f6835d09062b8215dc38f0dbd00ce005810902a200cc15d89a9133e3dac4eb84f113ba12cc13189e485770aec570863f06f21304526830f0cc90aee2db866b1d9a144c2e585f8806713ac2db837114262b8418f835f15220aec6d5890b0632049c053803285d7168c59d41518212002c0a882eb05e90eae766853f06e216dc80088bb11da0954053825f09e20d3481388f285eb3b3429f8ad321922932175c2a102a22f74084800b05d60bd213bc70904ee1a2217ac2a117ba0bd40d1835b117622740a9872113990bd6335860284ef08ac13b42eb8cd63d0c1ad83710b6e064c7b889cd014e1c84391825d04be362438481b904563b94175863f0896130433289a885d7297c5768bd70a7e181c17a4151801604240a882a10b6e0dc41714151801604240a881b7834623920a8c53505b20d6c1b885b703260de47f7863f0a9e0c547b889cd0d220f8405380ad01721c84094825f1ada08ac7408715009e06dc34186bb1f9a054215dc37903263dc44e680a70e420ed412f429786960d444bb41098756002c14b84ef0212259c4af835f0d160c3c15d89990a9e1e8c17542bb899619ac4c88dfb0575042600582970756298c084821b03463e2239ac35d0e5623ca084c735061e042439aca5f0d9622ea1a0c34113e113be1508bdd09de259c39a89990d1609ee1ad8d1705d609ec61e47358d96132c446905f132113be1508bdd04360a845ee90ed0c061b2c47243ab80160a5c1af83f90346325427787350756257c446831f04de1a5c18c890487570fe40d18c951ff6068c18c83ab1102022c2d18f508e6b068c13280fb0e6a1ebc44683150f511cd618a83f90346) (ReplayFast.packedGroup 6 0x340b8408f811e0824438408f8802102c2068b9e80872eb41fd8ba68067311438d80e919b5002e021800b0b6e00cc6dc84911cf2023c7b58e950b4239bc2c3808d0859023e0058043006636e42db84911cf2010406383711d9608d41158d950372181c6cd8fd7011e076404581190346035c73980f900c203745ee812113f628cc0c588c6824340fc1af87210e4635b43848e8111522f5c45d40dd869a0d4419282f8806706a453e81a311ca010c0058121006603740a88f9d06b2029c047837b04c606f2079c07d092e03ca019ca7d006606da0a8c08b06560baa090c043001616dc047863f02a20d64053810f17ba068c090853f038627ec51988c70c320d8c1c0828d03222be20e1c8e5011e0dec0de81c3011e0dec00580430b6e18fc1ad828d04ee1c0a0decf71148d048602181510346002c0878359014e04840de88a91176095447641bd811e06f40e1c341141506f6252808e832309dc3ca415183460644463815111b9064653e803380662ae20a8c1511151002e0d4800a8317153c490400b811e195402190910015023e0478272824328cc5428bdd04e227ea047c1a3011e010c1b8812104f623940218371018e16ec6cd89cf0086053c1ce867f06e2031c2dd8d9b0316410475f8f9d149a081c7748ad90e4e2b7c56982a3127639d431086ef0b36083c27e81b9154609842458fe11c320f2c73c418b86be010c0a7839d0cfe0dc406385bb1b2a181c7b6818b17ba155c5268ee90e421c8c5098d6d1b121c2414682b3033206f40a181558c4238fa090c08f1eda0e74021800b024223ec5668a5f0a6a00cc187833b06b104861ce800b008619ac76685130a7e3cac0908033158213c415b4121808619ac2db83ab1152172c342408f8346010c1b8808f024236540a7827b073a19fc0a3d0cf197e183a090c39d0086002c09081910f5a2b32047c04306e2055413d88e50086053c1ce867f0f22365430381c313ba023c74583b6811f27744f1814706f2031c1af899f14760c544e683e10e421c946b686930cca1c4c06b85990a9a023c4df41c380863654303818b1d162b642788ad28317051c063835f15be2b64509831509e20a141f0852515a61c9406b86930e2616642a6808f154505561ce800b02aa062c0c8c39d006606da0c5c10f008505562758acc8213122c3338eee8087261c0d1804302123f5c53e82e511ca133415d804302aa04242da9041031606441318a528323010c08482bb0c7e0dec2da84c103220d942488263038626a437985cd122e168c2fd419186ca08b406687210896070a0c5c04302aa04242da904115a6055418f816503160b6426682bb06de14cc0c8837b06ca1ed41d281c38a660d9439087231ada36247408af71e42063402780b70156070a172c2bb06f6010c0aa81090b6a410417682e50eee35a457c42e582aa0c7c17242ed876a23b2172c2bb06f6010c0aa81090b6a41041728ae50c2e3b84170879b06321a644a180cd04de275a172c53305760dec1b2815506de064427889dd04de1a5c18c894683230dec1b2863f045a033454887210e4606440c68d6d1ace411405b80ab0bc10aee0aa804302120dbc13dcffd15c109ce0d48a7c821306a453e81a902122ae20aac987142606a40aa420d811a020c1ea4155834629f40aa80430576124415a82730b6a2f74172832f041a318417a891704f62532172c36105ca3db41d0872111ca359c6b681eb12710b9624882b51eda23ec77487210bda35b40cd80d7107909ce02181550576124413982b58b6a19ac7fe83430b96198c2bf85f684e705545ee8ae104e62b840aa89a90b662272139c63f1eda0d841d08723208a1c846b6872b12b609cc45d828f05690aee02183b1021223742d9905f07260ade2598ac482ab068c0aa42138a7e0d72106cb15061105560aa8a7c81a73ebc0698dc51fcd076e0738f4682ab0aec15b804302aa13ac1b0853f192a0c5417285b50922076c10688810e6a06ec37984a71e961c9c0e988d10dde31c42ce840d04250836248831506c2153c81f82e107c215ac3908611028616fc6b6829d1d02083406b87a5139d076e02185b50a7e076c4e742e585760c5415b89cf0212237412582ed05c20b94393893303ba1bbc0dd8631041d0aee15b804302aa13ac1b0853f152623ec4f28393192a0c541c785b50922076c4a681bb073e1c843918d6d0dea17b40cd819901ae050c14e820d00fa07c408c827f014e2baa0edc49101160c940f4856f0442083400681da856f0adc15d8a7c853b0a7409b8ee68577010c2758ae10c7e3c2411682d906c21cac80f87210e4635b438a9045051e239415ac3611d0201dc57b80e301c202dc732415583520552138c28d0cb9055650981a306c205545ee82bb04e22a1454988c71466182c098828d0c320ad4802870684e30aec0aa82710606129612585b30e462c14529430394be432457642bb808619ac15d8303150a26d4504859486070aec0aa8302876b13c4479430380860ed4265830313510ed602183b50c1e24d21dac10907690aee1b0815517ba010c11682bb150a231c519860b0a6604c41bf828d056a1974383870d014e287438a871f14ea143c25d85b509221e9a15dcbdd0a1509c645d90c911d9055650981a3094a010c2b68155150a26d454988c70a9e09c4772891f05761b0a0aac579062a)) (q (ReplayFast.packedGroup 6 0xd4429780eb02fe03b415282df06f61f0423b8d5d12f103b6182856d15d214bc1ca8df9034a086c076814b0f861ee41c086190dc1052e06b836f0b12193c32985ef1c4d03b61b7839503060af4163835704f23e9a075c351072a37e407680eb026a39d4574815f034a06041fb884d09e6081c0a58a668417082c66c456d95d214bc73a83951bf203b4075813501ae057c1b781a50aba11b424d851707ee06042b685950f6618442cb87c31c121ee22cbc36f0b2a0c1423685888b2b193c2f986528b132ba4297815f0f6618441d68f810d5e1adc30e432789f625b210dc3271022201c406821b103515b6182846d06de06941ca8183057a0b1c1ab82790f0e14bc19384fb10290c9e2b683270abd15b63b087691b121a647a083a712010d4657483951bf2057c0f0836f034a060c13d87790b6a17341a882bd058e0d5c13c856d0bf615e62bf87ca8adb11b424490530f0e21341038a670a5e1d147c0861911fd0d460f0836f0b9a0e546fc80ed01d604d40af83510b1a15b4140435186de0e546fc80ed01d604d40af818109ce40b41a88dce83c30694104855902be39d435e81390af20cac0f045798ab239d40af86bd034a157433f857902fe16541b7855d1bd6162467181490a2e0f8c56e45898942115428b85888b2b12c474745798ab239d40af86bd02720dbc2b683951b9e057c3e48675050115b61a8902d03010d861b78fd706c115364028f3911210d9e09383668a8b1b446c483668a5b05b45a840a5846e039c21980bf014912962a287d4844f07ac113443d8a2a3bb21dbce0d1fb620621b3c3650a5e06321a2c5d1050109f60f5827c864f151c49f42f38afa160c14142db86ce0c9a139c4910b6a173414185830bf506de119836d087906463378dfa802f0eac1a281b7002e0eac17c819106520d9c0d48fd710c214bc7698fa304e63e844ed86d11ad625f2139c88b04e6236a0dbc19105f20eac00b81b705b606a402d84fb1bf62b9a16dc52f076e06a443041b786ce23d40d4814d90c2016c077888b18ce06dc16d88da802f0eac17984a50352064417c80170a9a0ca433c906309660532276c5a70859053621b80d10a5a276c3dc84ed01762c845f586c31b1240e40a687c28a9b06a483184b3002e15343b08d89164213022a6c52d217a11dc3ce44a585f20bcc29684a513b615241d58ae90352005c2a684fb10d1153658587611b121be2252c3ab05e60be40c881a9002e153425287f118ce200a252c52d094a223c8468890894b11dc79f8c670949153600b866f093f10dc068855d0f1a127c5fe80b31d561fc44aa844485e715341d58fd720c60bca2a6c3ab0352153417c8ae90a5e13ec56a83b710bd15361d582f9032206a42a6452b8a5623a22a6c8d71fae1534574852f0f3a423427d88ee8a9b005c81088fd100a2244240852f1e82362457485318ec242f2295c5c511cd149677e89848a1f0c3c18c89128a1713ec4c144f389f613fc54b44ed89f6208226ac4ff14c9130627d888886070d7c7618eb7074a049c20483030e4112ee8628864894b151c47e43b789021a6a1d5c2f907560edc53d83830a9214bc1af8ec3074a1c843918d6d1b12066c6a98f2101c2038c08d8025094a12bc09986b30fbe1a02252c4fb15a10ede1d583ad05f20e0c2a4852f06be3b0c1d287210e4635b46c4819b1aa63c8407080e30236009457484fb02dd0ed6046811882df1f6c0b743b188ea21621d6cae9097d0eae0c888e303222ba43ec439386be2a3a1aec67d0ff50be617c899a868b06a407743039ada415486642f983220be444b8549060606a48318fd709ea13ec077882b138a09cc4a943038a9206a427a830315d2016c6fd43038e3a13d427d80ef105632b44a942f983220d141c9830306ba13d427d89d505763a2c4f08263134d05162a48d6d2072354c0cd8fab0d22051417c43998d8618cc802439389ea13ec44d8ae91131070e15d81c286c33ff40e1434583220c0c1a2836109ea277a1b0c54909ea0d7427f84fb137a27545a68e8b138e377c4d3435d89ea26ca1a2c4f511350d0618f833b82ca0c263138fe305fd0c0e574852a85f30094343427b86de401a0c8c27b032206944d7427b84f606440d289f485eb315c66b84d519f109ee0d1827a85db162c3fe42eb9cd60f3415142e586da0cac129427b834a09ea15dc66b1bf509ee0c8827b0412005c0d284b30dd2035c15bc52f108629fc4b584810eb509ee0d1827a854713d453442858c2e28c213dc191034a210c142827b15010a164218a81050a005c7b58e6a850b151c142896b05263cfc27f82df09f629944d28a7884f714bc13d42858a8e25ac1168f3f075a13b427982df0b5a29e45dc8a6484f7423453f427388ee3cfa0c8c1a3032109c618789ea84c3120c50a4255818e16e478e8db883870dbc0e141bd846a1dd20c8c1bd0322266a0e1c60d1bf61de433f4191832206f44144191837a09840e186d912a209541ce852f1aba3d7479f87cf060a15140c84255890227420e1c9510a5e070a0dec2551062095413081bc84ab09541ce84f509f60a4c574885e84ab0954130c4f501dd095612a852f09f6357c4c14255873a2ba4104c4f50525081e27f84fb1555070e1cc8d5c837b14bc6af895c836f08b41d641918a620a4a0c5c53d21d105460ea8c7082430d143c940118022) (ReplayFast.packedGroup 6 0x1c843918eb71d8635b403b819b0156038c3ed87bd0e920a2627f8484830706d41af8182800b0d7c6b6813306f215246a98005033509ce0b8823104e609e6137898284e705c4118826f15aa09bc1af852f20ee1c8c75b8d8908da11ec0c780a7076a2a7a137c3791e1d001602784850e8e1a9435c80048463004455f422789ea286210dc01114290836076820791ce235c19c888683d703b40b741db86ee225a0e1c37b11d10646076889711c20ddc787417181da1f620b7c011114905464b6891d037605420adc24f14dd052629e85270866062a076c1a501da068c27a86a7052505164118477130104fe2978011104626044b08daf0abd04f62af8481149d044e80781131b7d04e623b8ab481db13ec07684fb0346004442f89830a5e3d7418a8a0e821700444ae40ed834a29e2075cee5106a1dc44b040c5864a3cc2033c31118190046150801109ea005a008c0eb002203b40628e8b15d2042c1af839d0aba019c15d81c3027213d415f88b880cf03b406290411bf618341b7853f00ce0e7409e855d027e056a085c4f5111503b600880eb00ce06a44614067821603140338dfa802305bc076835f06f200440a481a9018a04f42ae860d03863e542648305041a249a076c0c51d1600440a481a90a92031408581450a5e06a409e855d0a7e0dbc3068dfb2082070c15d85950bd217bc076855f053e0234216842f098e163c1f382eb095210fc14140ed8ebe1d846b38d89164203b4539416f818a00440a4808b065637ec82085ef044d05260a480c5002206a409e855d0a7e0dbc3068dfb2082056e33f83970992131c58e851b05aa1744334858d0b7a3674052875901d23dda0a4c0c50022157409f414589ea25ba09fc32b035204f43068dfb120604fc168867f06960a6c2e8897703b61db2085cae9018903c62228a6e80230314075855d0022418c0d74011818a1524075855d0216376c0788011018a0cac306813d05a2240c1a58ae91bf6016c74585490ebe35b45ab81eb051205145308cad107d05160c88a2c81e300440628ae91bf6016c2a480f10ebe042e841810b169a0522085c4b1210503c6062832b12060d2c306813d05a22ba47458d6d04362d5c0c8877312d1039614c884e818b142c07880e50a5e03ac0858f0b1cea132c0a2816d1aba1e740628d7f02722c847fd86c31ace18cc7bf40c58b6a1504248827301d2173406285fb08ce16043264145863e0f0a09cc16d117e400c46f410b968e0b3a078c0eb01ca03c4785874b068214b43908d6702b613ec0b840f181d6039429782cf1e1606a41c5816f0f3a00440788f390272151c3618cad1ace3ae445e40f181d623f4075852f119206a42a688051b12120429840e589f60514085820706ca0dbc29786f101e2060c2a490d51aa63a040a180d7046209cc11b84f301ca290a11bc37916420e647fd4231802209bc3e1420782160d940a284fb0a5e03c411881838de20de4103886b011a249c18c830f03c237fc0c140f18b9e19ac7e8858d0afe03c2118c65506ca03ac13282d902661c840ff41b58b9e19ac4168fd0828b042c5a38e6b168e0eb2099c52f0de20de40a281b50895042e0858265054213ec05b40e5811a0c7c09a8180816f1bc429783790a922d4476187210e4635b46c48d5303363edc027811b016e02ac09980e50d4a1aca085c10b09f60d942978231150e2bbc0d4838b10d2004479c826f0d863fa452a42318a9232b442f81a914f105be33781a905b60042085c2a1021613ec1bc852f0a922d4476187210e4635b46c48d5303363edc08d804f016e02ac0b7410b8a9213ec085823103521d2c7354231908a08c4008410b9e7e120407d810b164e08c633782da84370d1c4b7420b8b1e0ee20ffc16d074904e60f48f108023004409c813d0c1a3a9473641398f82042e1b7810b02720ca40ce820b09f6260c2a48f3f090207fa105c54909ea13ec4c68cad15cd04e627d8a790de2042e1b7801100de03ac260852f027202c47a082cf0d920ca40ce86ad06ba042a02cc059081d07fe56a8f410f761b0c0ff8ad68413036c1184139873a082418c82cf09823d743ce401180220ca409c41e189f625120c1c4fb14ad05c675c88f082b713ec45b40f1850636ec2ff401181d615746eb81af07160ecc008817301e2056c0338883037e3242033c4f500b500462ae80eb1bae06bc1c583b30aba03ac0d7818101d615746eb815b01e205c4008816303060bcc2be806682e30a9c0f98c9082b715740758dd702b603c40b8813d026a082429783b7217a1d7c6b3893f15f2186427d891482e3056c078818101d605c40f08ae90286082429783b7217a1b3c3af89191ada2bda104c4fb10f907862ae80eb1bae00420b8c1810aba375c7458e6702ca2c740d782a702e207cc2c5831a833b19e435440f18aba03ac6eb80f10d5206ba078c55d0775019e1c58cab01e2075c11b87d703390046008901706960a6c03341718856249209ac2991622052c09a415b81d615740ad81ae80cf00440b890171b96019c7244183992206740c1858f1ecd060e2ae84a10292082c65b415f8a9218020a5c187067904e62ae81af01d7068c075880f034a0822075c0eb0532057418f81f31c5d03b653b8783145503ae0d280eb04120cac1ca855902be37e473a86bd0272021c75740eb834a08240f081a515d2))) (q (q (ReplayFast.packedGroup 6 0x60c07680e10006042c08a88d71dfa225a08ac0ed01ce03a444380ed02de045426583f9116a0dd41838ffb09ea236a08ac0ed02de0d7c0088a5904f202ec46f84fb057e3f3446c88b311b63714071851f0031042e07680e1040d02de2e780b681c7055c14e40e181c207ac0ed819081c303b444380ed053614bc0768011114a23a41bd8b510e4636246aa8f211dca049c0538a591b1e238205bc5b50cd617f2055c08b1ea100160a180c4800703b42ae81af000a02ac00180b701a7004425984eb13ea29ec82f8a2c819b00444fa40ab800603b405580cd00222a0431f88c3070e25ac1b289af14de27d43e3824f045a02ec36186c90e2a35b46b386f7051e0a447408f1b048a038c07085c703810336002800301562a0429780ed1e6e042c537824f0d86362427a8d670ec229ec78d86090abe129c58985bf071e11b414f8f47011a046428980d28157000c106407d9dc229ea002c0ed1186000e05b807d000a04940da8003015613d425985248157254417c83790229000e4bc835f03e20de42a485d501f600440668eb71d861c843918a070fa604b46b680771aa6066c05580030e8e0a220f8c4f50966271a0dac005036a03b444b8efd110d06d603e8272824b001403e8125011a03b416282a506be06d40f8820a836b06d40088a06854b004446b82790176221a105c01105f23bf44ae4125800a03b4162807d0a5e29642a48125036a082c2af846f13763bf44ba420b8ed21a647e341b593862af415d8978824b00440924005816e06d405b820b00fa125c0468119014e0fac076801104f20de4002823786b607c2002c01101da09e42a482650baa03ec2978f210d8636243b0855f000a257411b8a16800b283427a800484f314bc7908d890e462294137c24b11d1082e03e813304de0a9c1af837909fe045454e84f5062a092c1058a9884df004413784ff12b109be27f8a05046e27fa099c0ed14b101f605b8491056a01f2092c4ff140101f605b810b00fa049407682c509220044099808d079210bc2d38949062a0c6448741338baa0044099826f09fe280415d897484df13fc55341338a5e152421b80fb05f204cc27a84ff054a092a099c4ff138104960858133016d0296248812480fb02dc248810b0266049429785490922029403e8d890ec2157c1af87231eb21b0c13284370baa03ec00884f509fe00146cc420b8e42082c61e4133892203b452c8125811a03c61e48f4480fb14bc6aa8f21024e029c08c807d010605dc00c84a9052e049205bc0b714fe09bc09980b701e109be05b820d841a042a10dc4ff1359083626a808d0792122c7a240f192d6152407841d388f62992099c0b7017f03b446140b782662624085820d016e04cc00880bf03a613d427f8aa504f22b6a05fc0bf03a7274477e8aba817f14f427a81d3043609bc1e4848b017e10cc231421b89fe2a920e9c9df143e0aec57a4133816e08340858133058e074c27a821b12ea261413cc08d09160f2421484a70aae409413783e5026e05260c38148843711ec75b41d386be15244a88483131504ce085820d0a5e41dc75b872308da362479080a70266074a101c53f098d074e1da8408826714bc83b87231b123c8405387211ada354c0a183791d86049c75b847b08da0d7c2a482791dde120c27a8aa704062a8205bc20d021602dc0e9898906f213d410d8133057a293c65f8115158d0af61af83790a920c1c1f08ffb02862b1c101c4a70aae2652099c21b0a5e09941bc80fb0266293c15e81651596080c27f824b046e429c0028720857b0de46bc8ac682670de418381331ff62b3a101cacf16fa253a0e9c0b7041a042c10d81d30a5e0de43a5820309160c547d580a705d23bba101c4f509fe2ab20e9c21b06be0de40e9808d03e30c5449341d389ea029410d853d04ca00442ae84ff155a2acc2538133147a059414e8acb0cfe062c49585a903a601f40f88202816f083408584af057a02dc163c35f06f215246f88b0b12f102de297826506f2152407d80b7067241dc76187210e4604b40948d6d1b12354c0cd8f210fa61a1a15ec20d02160994052827909ea261413782a789fe25d213cc52f06f2152425780fb016e41dc75b8ec30e421c8c236847b024e04b40948d6d1b12354c0cd8f21014e1a1c77787cc84df02341e4848b204a10a41f28dc4841b042c137820d03b703b427a81db1d86238c5788a5884df042c076801104de22ac10384f511ea14bc3a588fd062a13fc3488af111a509be106810b01da060c13c80ed04de0a6e3a584f511c509be1bd826e84f30d7c2978b511d861c8c0938d891e42029c13c902514b109e62528df308da11ec77784f5119d09ce07688d684df03b44744231814e363a0c1c0ed110d042e08584be82e335b46b390e515ed042e0b88273030609e4085418386f208c4137829b03060aec16380fb046e0de4153418386f2060c15e82c7822a271215ecefd15690a6e29785d506f2152407d843705360aec7e68fc709fe0a96152872085770aec31f835f0a5e0de42a480cd15221c84761818f1ada359c023812d025202ac6a9819b0cb2134c0718dd91c850aee4b18132854f0a9c3908fc6854f099429785d506f215246b68d671aa619642698fc709fe0a9639480051bd104ce1af87ff02661c8214dc43704de0d7c2ea83790a9203ec0c189cb019a) (ReplayFast.packedGroup 6 0xc119852f0f22011476484090abe1da434c81a913d23ba45324083835213fc04184f5002e2802041c4ff14ca020c27d83630a9213fc003831509ea0f840a18aa10aae055454f40b7800e000c27f80090a7e27f2041c4ff009f068c46640078352000c04181a309fe001c2ae867f009e29b446a8379016e022c1a98949061e28fa05bcab30b523c64496404f800e157433f84ff0006020c0d18233009e233405b8ec90a5e02e413186190762379a05cc52f146e11d41c386e10c3228e205bc003034623341c780ad83e616c2027c003034629ac469835f057e0dec51e8033009d020e0d484ff154e13fc6d280070aba19fc00180fb015a13d400b804f029e14bc27a80170a8e020c1b180b72062120c1d840b7935a26e418a826a809f29ac501804f029e2a6a056c0070aba19fc27f8003015a068c0a780b6815b068c4694007835213fc0018007034608cc2978359021e3b2405380ad14da235451f8379151902b6399852f015a28e41318619053e1b82056c8c1216e22c2003c1a909fe2a9c27f85470346000c2db855d015a36e4063849101da39e47e78ec90cce0d843698235000e168c07c885d0946372c03485bf060a05141af82a2815b36944668a65152a13d400b8a01009f098c29784f506be151c31f831504963eac34883e1115e1c8405680b90252013c72180471bb105162b582a2828316dc33585cb0bf904fe07984c4827b0c7c19041398b6e227a074c35b1e0101161cb80e91f76167c3ee85ad052e01146c041338292062a085c31f026903b6248825481bb0de406e40e9818606da070c36b033900e67eb8038819b0be44cf40178542005a05fc0c1037901762a790d480630dc462d401186da094a001c0030062004481084f513090046066803100ba02fc2a480e90022207c085895c80bb000c7eb84ff017e03840768031002213d44ae88870a9214bc40f805d12ea157c3b08d89130a2bc47e040cd81da221c018c003017e04cc0688031019a152409c86790b4213d409e80b11e823cfc23b8bff156e1b0c31890211ace2be435f413d806202fc0998139000619e427a80cd0b420344430902110ce215c37c80bb0d862ffc6b3863115f104e609980bf006214bc2a484b11e7e157c3b08d891642215a099c0031fae02fc018852f01c203342a48003002204cc09c8ae309ea21940588f411e7e285456d86c30d921b1c6c490091ada359c37b870b0ec2181c6e08eb9050e04f44e88e5d076d04e681084f515b504ce05f803106ca14bc07080cd0a92000c0088cad027204cc27a883110c240940938173031a1b0c3638d891ada359c38587611d022be478d8eb909de157c06b86110b7e067c41b8767076d04e68108e44826700c42a48cad017e219a066c0bf09fe00c42a48003109632b479f8aa51fae11f2031cb2f18e100c605f8003019a018c0f58673071a04cc07680111fae12cc0688eb50b96198c2c6803103aa2f3c0dd84f510fd018e09980cd000600442d08139065a00c4048858f00c608a209cc0bf000603b40668fd71d6a034433c816f002207545e781bb0fde22148608878819b03b447380e1019a02fc00180ed0a5e04e433790190a36150c1ae849f195a157c3fc8761204636241b34139817e03b43008cad0ff5033606680bf000603b480c854306ba04e479f88028273000c1b580cd0cde02fc076835d203224a42a19021002204e4511813f09ea053209cc5a903aa04e42cc8d46819b03b405f84ff019904fe65687f2819b03343fb41399146368c43b41259ada0e1c74082090e29042e860897881d3051409f40e18a1613ec00180ed11c203840748fd70a9204e479f40e989f6038407688e10a9232b456a40e189f602fc42f40d38a56225a066c8d511a6151c65640bf8352000a05bc8cb11aa05a444a408393fe0be450181691409000e00180ed01c2230c069808280c313d44fc400381da038403088c30006035c5408e81019a1b42030c0ed0aba06bc05f80e10106000c00880b70922035c2da80a5056a03a4109806100ca2a041518b1b164903a629780e301d20d8c5408e81164a1b4430882851b1205640c78b1f1c7d03a627f89f2816f02fc07080ed0282020c00180d7002202dc08580dd03361b446c48a4b14f102de24880e9016e2a22074c5410b6a14bc7408b250da21b5c3088a671cd60c9c6c487991f6e3c6c05385bf08ce11942fd84151c9d039e27d89f681bb0e1c1c189b6810714bc07080ed0282020c111855f0ec203366c4815a810704940708a7f01c2020c23681d3011a13ec0788a788107020c05f80e101da0504297800301ae0044436855f032e0dcc198837f07061d840a18d89031e0634053812701ce363c07480cd09163b94517815103d203741a240cd81c20332074c2f91dca26c2073c0bf0a5e000c06b886d01c20e0c041821b0e960a8a041c0e10006035c15b80e114fe02fc29780e10006035c00889f50106074c4b58a811d021b442a28d89024e04c47db823114f1020e05f80e101da0504297800301ae00442ae886d0abe065c1c3837f07061d840a18973146a26dc6c480e701d23edc4ce8dc5014e0a746c780190cfe020c1e787d10a5e035c436838714da0e0c4db80e907d204445db40bf81c202fa092c0ed1bc9045669f8d2108822fda085c49105690386076855d035e0d7c00180d71ce2)) (q (ReplayFast.packedGroup 6 0x1a3a120c003048109be00182b084c3000c1ef425580064182129c003102d007e001801e80e3000c038424f800617aa122c0031e8508de001885a8463000c280422d800626a2114c00313e1089e0018a468447000c519421b8006297a109c003158108360018a528417000c54242098006275a103c00315d907ce00188ba83e3000c45441eb800629d20f4c00312bd07860018a0a83b7000c50d41d3800627ea0e8c00314490736001897e8393000c4b841c18006263a0dec003122106de0018908836b000c482419d800622020cdc003122d065e001891e8323000c4a6418b8006250a0c1c003126505be00189c882d3000c4da415f80062a4a0aac00310dd054e00189e482a3000c4cc414d86ca21ca086c099021a0ab20a5c003127505260018986828b000c56f414180062b4a005c003001504fe0018ab88273000c4e741298006284a08cc0030356002a088c1110586343c3198d4e8223181c31682c30c723442087c4571d31042e00189fb0c162a12084c101180d03e600189710d5627ea077ccb91966101407740f3800612d421d8ac081df000c65c8cb318521cb425a8db481db000c15440e780062a8a063c00310c5030e31a8639197102f60018a7c8173000c47240b786f61c1204fc003013d02961858152811b000c5264083800618da036c00315c101862d7882280bb0f24821404f9fae06ba003c36d063e052c08582991cce2c440e84003800e13d40778002808b160c17f403386b640a200bc717136e0df451a40078352013c00180170466001c29783711d9200cc1cb804500da1e4402e82230106279c030837f0d9e155c3718b3d039a21b2041c04f0a5e152400b80030066001c03682331d920174111855f0ec61a543b087091b121d7c3878791072e0dc41b18d71014e3ef412c8d9b128206e42d6828b14fe28b41bf830b1e1a21b406b8efb04fe16fc0ee8ff50bbd0176001801700661e440038045009e02341bc80b9016d00ce001801704663b2405e8033014a013c2a4852f00ba088c2af875f1ace28b475c8a8880bb001c046804f06f225241878033014a2b22019c0a50106013c2a48003002e001c04683530066311406b80e706be0de44a4819b063201740f040bd814a020c001801704663b240278007011a3bc40878e97017a25940618e6b1cea04fa061c3790a1e252205ec0e706f202de4a4830f13d902960418003009e005c003808d0aba424c05289f506f22524182830f063209f44864083809e001c04684fb017229e4003808d0006005c02780b904663b241b8855d0a7e020c33f864f0c0e02941b185490a5e088c2af87611b121c240c780a704b206e47868a2c814b08cc046838f188a07cc6e781110ed60a02027c1a90006005c0d1804f014a22842ae804521260b3a052c04f0006005c0d180b7014a013c0018017034602f41af88b5057e42ea05ec1a300662292052c04f0006005c0d18007014a02de02288a4814b1574041867f1bf62292027c1a3009e230a041c233092e04e42d385cd10b9013e02780170006068c3c884fb0a5e13d447188b511c21b8c25387ff1b160722027c003002e08cc76482a10346013c04188d702be2c2c3b4869904dd020e001837109f60c541b182a1002e068c11980070a5e23f4477837b1f9a0afc3488fab11ea22f409380a70a3e0d4c76f404f8006005c0d18359014e09e200bc1a9009e13d400b89f5009e0be4052808309ea005c1c18549000e0234001835f12920c1405b8a07018e122c08c80d71ae502de1c184370605029605b804f8352029405e8007009e030c27d808d017229e400180ed018e0422076c08d01720e0c2a4852f0446157c436875f0ec2035c6b68d89033235c47e08143014e049c08c84f514f6155c76b84130fa102f60d48007017a0292061c06d000502f604689af01730de411b40a58352020c0278007034613d444b88c309f6238429783771f8e1c8c6c48fc1024e1d043848721062a3eac05383630006363c1b8853f11c6235c7a48cbf094e1e3485c83bd116a131c2848443051a181c2d682b28107000c027800700db125c0a0404f8352013c001855d0cfe020c03682f909ea005c4fa85490a5e0d7c0528a27217211d40a78a0c814b1524130406d810603740528a81009e020c06e80a50aba19fc00180dd0a5e053c11186ed00da26ba052c007011a08da041c04f01060be405284f5075502960d188ab11420e4c4564083814a02f40418385017102f60d182c4814b013c2ae867f0006053c29780a510a6088c2af875f1ace020c32d806d0173068c44940a59f8e1c846b380a5034623a2052c5470cb6068c069408383462322027c1a9017a013c27a801713e9013e05c8007010602f402780030b6e0dc40c98497011a14bc05280c3014e097c12e8119046a3a5c07c80f309f6089a027c1930a5e000c7b5804f014e27d4061c35f1e422a4450b40bd800e023404180dd046e13ec27a8a790006001c15081930a5e013c05380c3017a35c454086c31ace29ec3048af901c618447f08018809f16dc1b88497011a013a041c1a9010602de05b80b989ea005a05bc1a31149020e04181a31185020e15080030b6e0dc404140a586e2029430787788107001c24b8003011a068c13c80a7009f097c12e8119046a03e4006806509da0762003c00709fe020c05b804f0a92) (ReplayFast.packedGroup 6 0x9fa073c2670a7609fa06ccdd51d2a113c6de40cd86de19dc8034043885a010c02440af87e2012204fc3bf009101ee2a890e2809301ec0248a6480f706b40734049815e2a9c073807b013e0ddc1af83a50e4e1a5477f8a39061e414423687210e1e1c8c3368b4f1986011c06685ad0bc63b742f385c30b2618c4134817d0d1205fc0bc8c2f052a2e5c62b871900923a42066c66d0a76154c32883430a0a38da04fc0d9137501ee06680e700f62d24552407b81b203ac03d882706ee02bc42a80e710ca19c4424839d0a763b8c40e809f1ff616b418a865106de20ba03dc0d900f62a5206cc0e721b6033655380af815e2a940738ee3019a0dec4ba8d791529033607380cd0cee09ec246801301d60e741498fcd1401033655280af81da03ac425815106f618fc1af83a50e421c8c6b68d67008e3624466854f16fe04b46e981991e3603642e08153153e1dc429980d512ea3c840c68a01015e046c0668f2f0249054e07580e7073a03820a8c92302a2039c0d388cc82a30d7c096854f06f6426c3908d6d1ace374c0cc8af91e36035c0a186110b7e1d9c1318a38825b153c24189ba81db069c07340eb8356039a070c54f070e35b46b38af70cb23f2c0a1861121d60a4a066c13d147102b628a8ff8814b1544647409f908220744248439104d01ee2d589ba80f304640d7407186d6089201cc1a9007201ec027403980e219bc0368039034a02e41c480ac8073069405c80390cf201c201cc1a9018e051401c8b7f027100e60d481a50646055439b807903a20c5c0d2807b0072064403c81a9018e01c40ce809f037a06dc1c582330ee61b0c6408e3d030500e601c813900da06940d480c700e202e404fcb7f0cf2051201cc1a5007201b472e80b8807306a401c407b8cde01c203cc1a904fd01c6038801f0baa0da4112800880e306a4063404f818e00e412a85d5001100e60d280b9011a00e47bc806c8073031c06f8139018e00242ea8255013e0e2c0948d1700d9004e33b904a8013073407d8145009e002404f808306e216dc009867920d600e47f581a500621ac4115834d076605f40bf807906c601c411481e1037a07c40ef80b301be2f447168c0480f303ec038807b00f208a4113820d03e602cc09880df179238b4600407983be309414f81df166203ec059845b17a21b0c8178e2d19e601e406f81f080f7066c03d818280e308b410480cc8027073404f801300670d8c1af81d2802707340278009013e004c03881bd0336060c0cb803308b5004e0278145039a002404f807101f6020c2db801304ba0d6405286d31d3e0cbc65d8cb308820a72009c0710b6e0dc4009873f1de2096c0fa8235055a0cbc40040a5865e2f52041c149013e05a407d80d103aa052c83e812880f70df40ce8f6908b501de0f080b503d100260a281cd009e00247eb8dcc8013150403d86cb001201da03dc09f1fae01ec13b8a21049e01c407d80ed02920e7c39087231ace362415a80eb02a101ee13b8fd7013e01c407d85b50db21a9c197824f0526020c3148cf116b201ec076879f03aa0e7c63f87210292039c121823f17d21c547af826f00e62e6203dcfd700e21bec1d387211ace02343c181d102a605ac0c8404f839a0514070804f013e3f5c05286cb0df603b40a480fb050a01ec04186a70446093c1d187231b1203ae3b88289041901ee7eb80a50d961bec0768149072a099407d828503ee01ec13b824f07421c843918d670e1e36240a881d1043603ac0588757046e0624103811b045608bc09686a703c618a46e78cd484ef3f5c05e40ed81da0d8c0e9407b817a052407d8285049e0e843908d6702a2074403d821a82a30a9432c40a59fae16d42a080770012365430380bd013e0d7c0af80fb050a023409483a10e460a34557827703720cfc12e80a7046d01de7eb86d902be03ec14280bd013e0e9c0768723014a07440a9807702a102961d38721013e03b404680a50271013e0e680fb028a013c070c1cd028a0aec04f80fb035e19e41b5832d01c20afc2db82e2857f03ec068816901f603d45e282b7856e02e20b4c0fb02d10aee15d81cc857b027c09442bb834a0aec05e813f011a18543ff42bb81f60694142809f045207840e983751b59073600580c68147028c1ab4169816605a40e642b781be04e215ac0eb040d05560aa80df02a50ace1ad8077816201da158ccb509a2312a154c09f1c7a074a10fc21f0b510a9e67485db19e90a8e67285d919cd099e29d800a837706ec133423786ea1ffc183828d1f561c842838714816b08dc05a85351eb902d611d81d501f608ec21b80d101f202d45e6423781f60a120b4c0b1017608da01fd0df1d8200fc7ef415f854605a41c2815e85470dec1bb815284e712d41394209a1920822109c2a30a66084a111c1d30446432410540a58c32029479481e9054b140c6ae42a386be3ffc0c6829f83c204c4109429d83d605bc7c58226853700d472340339b1600ca0b5c35b061a05ac3d0426b81ee09aa14bcf450b51010e021840d08160fd45d44043808610441fe8d308007000c2e98d4c85230d543f2428fa026101c1fe8cc480fb01f4540428b89b63aca09ac1351de5039618e80e48513186410341c5838a0512142c27f017a0c54094427f813e031a13ec42304f300d41eb402d848600b2139c4050e5a369c11840038006)))) (q (q (q (ReplayFast.packedGroup 6 0x94e117823715750286050809908d108f670d8dd108d1088e1118b9d04523462111cb8d0446333a10dc5d91996086c66941eb957a2c4c46b41e198862ddc0fd8c488147028c29341b598a20824627414b81de18ec67641478b52094c676405d839a03ec142805d017a09ec1d340e39b2a13240f0814880bb002c02e823d035d01760058285017a031c14483a70e4636243908d6d028a09fc0da85bb1b2a051c149805d08da08bc09c81291f663b9405c81410ab6038c7cc8521026501760058289018e06d46ca81470526181c0a2828504fe02f409c83a70e4a1a4c39386950e4636243908d6d1f6604a405c85e503d63b94176859103ea052c02e8140836b002c14280bd018e09fc0da4289817a002c063827f050a0a2456181b5827205240da81288513002c37242458346031a108ce5d029507ce6668cd704462e5a0e4c0430ace07160e28229039107ae2cd85e483c3049c0a641c99756083469c41b5a03e0acc39141838c8a29120b7c1f51a8d041e114821f171103a6146823f051102d6018849a810705fc04740778baa002405e872b09d601b2018c031092600e424b82bb018e122404140318926122409f8497092600c405e827f018e0c1401982108063124c244813f0926125c06380b30926125c13f82bb018e122401880e900ee060c05a81b481d3072405a81ea80ef124c24b827f09120aec063803100ee03441898bd48063124c24b82bb091211b40a58031017a09fc06380e90d5a041c06b82b702de07843918d8903e604fa0f0cef9025105be122845902bd03a6364872703e60784074816e8063125c249827f046600c415dc4930baa002404885a7064a1472137c10119c109b65b3820d17ed09a65de823f174907165de8227175505d65f7823f17ed045e33c807081e703cc5c68229199d03ce112822d171501365cb822d19c5012e028826d0b91008e08b8b7b0046083411482c718e5008e011811716f6012c632804d0b1e31ba011c11716f60b446398023059e31b2011c3bd00460aec63c862d18ee31ec1688c7304d2045c5bd8175058631bc02d8419057e09343d9864508c1008e01182bb18f231ec3198c6b05a231cc08b8b7b02ea31bc20a841918da31c415f826f07ca0b0c0638103020207145e68c030bde386c0be8c750dba03cc61142c38046002a137c2690016016a011c2bb18f231ec1688c7304d2045c5bd826f095e08c43a687531c0a1a8c17b8c6f082a31b401182bf1eb643ac07d805a84df0b4463982bb18f218cc635826f18de105463682bf02fa310463c862d18ee09a461182c30e9e1ad42748e50857f0aec63c8633057d0b463188c790577162c08b82bb16f50b3e20a82bb82ea31ba137c11702ea2dea08bc11704de108c3c5426f822e09bc20e878a84df045c15d8c6f18da09bc638817718822c8c39d875105a20b0e25a82308577045c212878a822f0b0c637822718e6089463882bb058631bc1678225022e31c2167c2c318de089c639821f18da2c5c13e853d044a31c4227897b165a123c167826f02b10b3e2a88dbc84df09bc73442c38b02162c639863118f109a6134822b05b20b0c62084d118de107416742d998f2351431982bf18810b3e1678b7a84d331cc318826918f10b562c782c884d30b0c62084d104d10b460bd8c22858705dc1618b7a859f05d4163c58118dd0b0e1348175845205d4161806f07210afe0bc8c6a82eb05d4636841f057e159c63d42bf98e61e2415f84d102f2310215fc04d058e31ac127873b0ea208c431c84af057e31da163c04d059e31dc16384b702fa308a167c2bf095e0b1e118874d1c0a093a161c3db18f2133c3198c7b18d60b0c005908500b50b0e63c84cf0c6631ac63d83db210a06ac02d417587b601bc1de8429058612541638c79099e0bdc39d863318f61d44635805b0462139c25a817518450b1e1ed806f077a15fc21542c387b601bc1de842b05861cbc70282f70afe31e2161c3db00de0ef4215857718ee15fc63c84cf05ee1cec3a88231095e0afe075860e857717d463d42b581c21c82154c49300250a960d680c6847308e47318466842f2c746ac82171b6d0a76117829c854719b40a7429f9a66087c691429d83ea179a099c3c9026602047a24185830e06141fb42978b16413214ac53720750a3e0ef8d2a83e315440f88ed6851b332410f8cd08513089c662427b8e4636247ff813e84ef34f410f8d2e84df13446a282698b1631ba118c3eb0461099e1f583c4849f0fac1ee4049880e012211fc405009101ce0398048846f11cc024423589fa0122117c47f009108b62068048845713dc024422987fa0122113c3fb009108961fa804884470fcc024421f87de012210dc3ed0091083620880488413102c02441f58b3201220f9cfff055104d618f813480a3014472540179356005a091c4db0245033606680ea81cf039c7cb41f18b1643aa0f1c04907a20a3a0efc401009107562538bb482b3016c792829280d3129c0348e3f02b204ca0dec4d1099e31520dbc425043d067662684d319a9066e43d80df120d065e2fd815510c9062633b856882ab38ac0aa82a282d7136426f82ee82d32e345c785db1721055671585db0bba33ba084ccb702122e1a0a9c4a71c9e149a0a8c517066904b614b808f811e10bc024412588e20122076ccb9196e176c65e40eb8016) (ReplayFast.packedGroup 6 0x219419c881f02d2038c08b86450152007c03c81510af204640b981650db607ba0a8c1110c22219c3c282e080f305a407181170c8a004c00f811915d23ee41ec81ed025a05dc0df8d0902a201e20f6cae9003e05a407181170c8a3ee41ec81cb05a605ec0b98403041d07a60b4858b09b9071e0ed8177008505f60b4857f176902a60548129034a23a20b5c3751915047e32280e3022d02a609c8129118604a408c87fb002604a40b480e3022e1914473837b0b5a0d7c25c8fe511ae1c8c39385bb1b121a54443829d0ee240244704025804a07b2005c00b04120a3a011c3d702d60a6a00fc01302f215e4011817f0232007c021858701522192011c17f02f2084a00fc1790af205f40b4821701be045c32286db034a05e40bf812902720464047804308a2117c00f821307ae00dc26b8cab004620ec136824501fa18b45d94023845e047a00fc21702fe023c22f8451008605a406f81170c8a16ec0bc817d065607a42c7801f004608440e383e30481091660e820d16dd0906117893c842f05fc0be817902d2038c08b86450db6083c109c5172055071e61581c7189d08465ef8cdf02062e4a107c3d10af2023a105c169097902f610582250179082e67e821f1a0502d648e8a830622000c5174009816a0022055c0ab0011042e0858008826304c4004420785120022102cdb3001107c6806800883d3085c00441e5855200220edd04d0011074e14a800883a30a8c00441cd83e20022070c0e1001101ee03d800883933bac00441c18c5e0022056c0ad0011004e0098008807f00fc00441bd914e00220ddc529001106e628c8008836f079400441afa1ba00220d6d08f001106ae86d80088353412400441a79cb600220d2d0510011068e6bd800883233b8c004418b9dfe00220c4ce250011060671a800882d3154400441498a6e00220a3c677001105162a98008828319b4004413f8aaa002209cc1ad001104a60d38008824b121c00441178ad20022089c5670011041e2b2800881ef158c00440eb8ac20022071c53b0011037e29c8008818f08d453840bd83be33ea05cc0090ace01c2057c20d047e2e2200fc1f7003d02a601d820d02d1028630b80f8811b413c004406d84a601e442b405d885602ba027c1c9001100e601c8107198900ce0118033100100e60838049171500ce0fc82051701007e0478b1d059100260e6801f0baa002400f811701f606bc00f85d500ba002200fc04f00ba02e4019801f009e19bc1918039057a0a84046814900da39740dd8210811b04e4019801f0cde013c02e814501f6099406f80f50119013e019801f0cde03ec027408d8ba609046084033817a03ec075839d00660a141d387231b12116c09f854101f603ac1ce801f018e0a141d387250d261c8c6c487210e1e40f402e8129011a3b940a086a700b60bb430d80a90456050c1e4830101c6044c30386451f7e18f405083f720b1031e1ce825480cb01946e840b58a760622055c4ab209902966668049172d01e6092806184a62192022c20d04122e3201dcb8f045a3362005cd43047e3492001c00b0076000c022805d00f20ebc0d4849b0ef21282022c0030ace00ea001c0610356059401d8061018e000c2d483250089000e01d8061018e05140fa803b00c2031c6fa80030156051a030c061094e00ec05284a1142202d40d740a582ca03da030c03b02ca02940c58060814b01742508117035d018601d800b02ca15e4030807184d208340248d2c80c342fc6cf403b82ca00ec030862701490186030803b00e101162bf80448077059401d825682cf08b411281df1735047e50a8ae314fe39dc56a403b82ca00ec0bf81668077163c0b2862705fe0c8c01d806180ba01e201dc1650b1e189c17f831f064a160404783230016069c0d590eb0cee1b4c2c782ff060a161c1eb83d1023e32ac01d876f1b2a2bec01182c900c103de31390ea806f00dc5b1820d160100de11682091605002e01b805d06760c8c0d7800b006f05942a88b65006e0c7c307406190ca202440587ef00c203dc4064037832205940c087810af202bc2c78036832305940c5c17f0611057e62f84d31a790576408809f1029053668f823f1a7207cc0db8d050afe18cc13b413188ce10f414b824c82170ad4125406f824211b4085806f026205344b583a912150536236810b00de04c429a83a91f6d04c65378979155241da090c0b3016225e2085c1ad016b031c7eb80b481ab02ec40f40c78932002a03bc07703be08fc66c4077998e0824664405d80ee069402e4077834a068c063828504fe00cc12a80d50d4e01dc14940d581aa068c0d280c700ba095207cc54b06f6358c78140d5848a03ec0d285d5001202f40de827f00660354094828502be0e7c3918d891dca050206ac27f035e06f438880f90216074410381911dca035418986c7066e1c2c32f410b81f206bc388815d04fe031c019837b050a0e7c39087230e4e359c6c486f50e121bbc7ff82130df616d40988ee50242070408588511e0504c60ed877103d10486772818b038202c4143410b8c22181c854812103ba042c3b8814d03b6062c31582af041d042e0e0860b03d103e60d7871104fe074c1058ee50d8e1c2c105827f03a604c4019828502160ae40dc8ef101f106f62ea8009022e01720cec1bd03390a2629c8e5884f70a7c0ef82251a39)) (q (ReplayFast.packedGroup 6 0x40bb8119002200b40f8803507ae018400081770232004401681f104fa02ac0bd842107ee002c014863b18b900a604a84210366076c28a81f104fa133402982dd0c7630dc08d8e430d761a0c0148bfb0262320c0608b1c80c304640088001005a05fc65a402d806a017c20b80928037046c350824e800300440bb817f02f604a408c84cd000201842c7802d00ee30c462c8c9700360b9c2c58cfe8037014c7688c7d0362046c02f8093005e2f9400d8e430d761b0434186eb012e305c756826503cd01de09c817b00221f440308003099a08d403f402d8232000402f801100c2024c017858f1da205dc0bd823f00ee01e40168113187e01840bd8011000601dc3e88139099a12d403fc0b506320c3c48a402d847e077c00187d100161194638802d187101e62c08000805b077c25a82ab00f22f4c0168ca680f307e40ae8931122a02cc16e8bca80ef00042c08061047e077c0bd817f099a06f403b406180c205fc000841d02f6133407740618002018431d841d19910186000863b00c101be06580d1013a3bda030c4cd02ee004420e80890836002c030817b1859018625a8273005608c43a78db10d6a099c2bd857318c6022c6424001802205dc0bd84cd00c202240378427022601e403f8087096a09cc01582310e9e36c435a82670af6000462e8c830117022c7284001805612d4118874f1b62099c2bd874d1c0a1ad4139824f0002015439e8c4301170a840ec40878c7630fa03fc06100de109c0898d2d0c7601e6030806f084e044c0bf817b099a01de6898c3304e63402037c17704a101860bb825101d1005e0308209002d0186030822503be346a030c0791a410146030821f047e34e2008c177012200440378051022601dc2bc8061043e053203bc06f00a2044c0bd817f099a16040a5406f8122021c0bb81cd07ad004603d801080a3002c008817702d229140f484e2802305dc2bc8051002205ec048808707aa1f440bb817f00ee01fc037860f022101fe0c884e70b1a1b9a03bc09102321274008406f81ee01fc043806f00ee3d5426b40778a4207a2037c4ab03d10146008811300a20812030cd1f044e34b2028c0610022024408c849d0022044c0bb817f023217c402880d100da02cc06a406d97d618ec5ff40618022044c04881770252046442b8205003217c4028806f11ad01464418dfc8033046424e401182f6024404383d50fa2000c0bb817f0272014400c808b00c2004403b40618fa2031c0368cfd0af20182045c09100a2004c129406d862a09c2028c091010e0f5408c885700a2004c036405182f61f44048800302fe04e408c805119fa08d441c830f1089018e7098f1a80a3022c00c8091013e10dc1e9800b00a20344410806301762c640ba40518116024400188390016026c12e80510559026e10c821d039620cc0308307054a2112030c23f1a0d014604d800b00c1006621b808b0016006410e805104ba0ab404d806186e2096a028c091011610dc11b80d1210100660488019086e0f4c11b80510b0e005a028c091086e0f4c11b80191a42087c2c38d308033024411b843707a6002c00c810d016605d200cc091046e10dc1e9808b03ee0064638806100a2163c00b8079843e34c2028c437047e04546a08ca5183a0344028823b019d018669080170b1618c46934019812208dc21b83d3042a17ec141873102aa276404f8cc6802f089c11f8d18802316042bf800b034a004c0b484e1015a039c32385230a2a139c0b1817702f2050c094811900f20d0473a801f0022005c00c85a500c102a665a863319a900661cd858304420b041ab85a50472078a00bc5a90ed6160c0968b1d215a00cc166834b0502005c48d80f506be07fc3908d6d1026066c084819510e900467a68e1900221efc00c812d01823aa2030c57d168a160c1418e95047a09ec111821b00c101e60b98250804705240e98037001e3aca00fc169003e05cc366401f803e129c82e8023079a01e4741857f034d01e6253802307c6071a011c4a720ba1b6c00f816902fa1e3c0e98037001e10d425e401f894e05a40be80690b16071a005c16900f2047c00584a72012130c36d817d05de05ec01b400b80f202a4009801f027204640d285bb0016207c43288671086153c1af8263090620dc05b8828801701e42dd80a90272002c0a181650179002e01185170015008e00580790b76069405481390232000c2bc8143004602f60d280bd14a22a0456b816b131502f657b8d6d0dae1c843cc8af90c323fc4516402390ce20dc13188428017047c00f80c3004609e400581bf0c7202f20dfc11f003e162c0884023818601e400f8043011e00dc01140c3a05601e42dd811f0026007c0bb80890122075c1f184e70b0a16343ae8d0901860a9c49e413581be061c6cb411f82d201e406f8645022d01e60b4811f026a04e45378119027204d442181190272004c09a81bf02a2007c05981eb00f203420f5cbf90c722f9a03cc139026a069454080b30b5a046400980a902a201e44fa8e3d0d861b246b680e10e862bdc53c84470286145c04f41bf823204e4009813502a2007c684415194de210c23c8a7e826b05440548013025205a407181a5022e191432481bf157605a47f8872103d62af4253826316fe2ad452089c31cee04d450341bf82a237bc05441518232004c09c81a510ae) (ReplayFast.packedGroup 6 0x464016403f8852012a00ac125011d003e0898be2800f05dc01f80910232033c23680cd019600b409c8011052606742c6800f02fe02f401f809100be033c23680cd01961d7404986d3163a3e4c003400f817a00fc04881390232004414980cf08da0334065802d02ee0674094808901020614063818901560f2404982fd00b2374400a8467095a003c0a286288127002408c803f0122033c23680cd00be032c0498865025205fc86280f5180e080460240bd807e024408c80cf08da0334065802d027205dc00880d5052500fe08c8139002200fa02fc0cf08da0334073805f001a022405e83e901d1039e004893d0127046401680cd019e05dc09c811900220a4c0ce80d50bb6024c268858518a5024e2c28cd280bf033c23680cd0196033408c809300be03a206ccff11b163a32067c0cf02fe03346ee841b023204e40bb801105260ac40bb80cf02fe03346ee841b0272046400882930c76035666884d118a1033e06681190272004414980cf0efe035466884d102ee314206ac0110efe089c0898cd6819f04e408c80110526033466c8227199e162c0bb8ce109a606d2066c119027203340bb8581019d02ae08c80090155033e2bf819c819b004414940cb811e05fc3db8cea818f163c2c6819c80d30504056401b80d204ec0b4801a815f07842698bbb195e07ec64340ad8afe15f40d6406982d21f441e7801b803601a204dc379038500660048018806302cc46f4023811e008c021400f85de0f62004c09b0062069400480cb027229bc007809b015a03ec01880b3015e051c0c880d117f9003e09c8a80801304e400480cb001e0e1c540400f813604e406380ad025203ec0c885b50f3e13c4462400980121b0c6b380cb0272003c03e40098196033405683650ee2032c04d8139006200241248a78819b031c05680fb013604e40c885b50f3e13c44b640cb813602b40c8835f0062002409480cd019622440678885063242847ae87230a6614d46c488e10492237a067c147013602b407d80310122169c0dc89ef05e216d459540cb8196031a066c0c706be028404d80ad06be00c41bc8ff109721c8c55e8d89131609243b88ad681970d7c05040c7801e030e09c80c182320a4a056c119015902ee09c8842815b026c0a38191015a16d408280cd0f3e183a056c09b027200c409481a510ce02b43fd409f813e08340f04097845a025c10484d316ed026e09c809a812b025411281df17d902960ba820903be2fc204dc00f00f7046401fc22b0525004e06f8466801f01ec00981e507a200fc00780a50242026a052c03f001e046440f88570176026e0f28119007e003c06884a7002605a405280c11c7e07540bc806c807f044c00f400f8026079401f8169094e052414881a91baa1e040e98e5f001e09641a4809b02a60a2c0e640c18f02074c007858b0afe10d425e8b0d044e2c3a052c4a70026079475882028027079405280110172004a052c01103ca004c2fa80a4817b004404740b7907603fc0818b70815f02bc05b81390252230a05bc37b015e04a43fd84b911ad02be09c80af070e02ac0c880b714de25e46ae8b510a661c840708ab4816f02bc0558191027208dc0f2829302e21b0c7ff815a815f0a9405580ad90ae210c1c381911af2207a055c46d0272054409481a5015602b41af80af0a9e02dc42b8ff11aea1c8439180ff01c236247468ab4816f153c1af848308f20ce41358829103e0c3c3c280b5827a20da057c7fb08f2235a056c86708f22af2055c13902a204a455d88651bde239a04fcb75047e2dda04ec08f024a01fa024c049013a044c1148d3a813b044c5e04049813202740ef8049175d0276089809900922f0204cc0990b02339204ccb430b2208345d0811904122ebc31a8bbf0f022dcc04d80df089e162c2c78cf117060264266816901b2149c0fe84d9089a2de204dc3d107aa003c8708435041502660ac8ea709a62de204bc209045a2eea04acbf3043e2fba045cced0bae33da043c4bd0c9501fe0578cc900922e3a03cc113001601de08c822b00b50186008877e804716041e890e1094e05a4758802280af0674149405580960004025805b0afe05dc0ce405384560562025c167044500a609c8292803705a416584db02690046008800102ee046401681f10036012c014827d110618ec6514035963a3a5c0608206803700040bb8119002200b40f8803507ae13340bd817700020464008802d03e209f4014804b08ba014c055813908420fdc04a863b194a312408d805500362c8c39c873b0ea208c418783110f5604bc34140538c76309a00dc0550035012e0bb811900220004016802903e209f40bf804b11063272025c17702320044000802d005205fc02588831931012e0bb811900220004016804b0842002c01481f102fe220c2108c471936327c02a85dd17f610dc130404b805200040bb8119002200b40f8827d02fe220c64c8227193900a60bb81190022000401681f104fa05fc01480530096089411381bd1a25012e029817702320044000802d03e202ac273817f08420fdc005842104fa2fec103809901822c740ee858501da301c65d875d009632f2029c02900ae05dc08c8011000200b40f8827d02f61334029824f0e760b5c31d806105ba390c6164061805a07c413e8c5080a700040bb8119002200b40f882788053))) (q (q (ReplayFast.packedGroup 6 0x149a004c009004500c608c8064801b00c4006406f823201ba05bc119021502d6090800c8167046407040b1845e0032057c04d038102a600480d2806700cc00640a381b6003202dc11900b5027e71e800c813b36b400640999d42003204bcd5d0019024e0268452811b3ffc006408b9f1a0032043cb7f0019020e3b8800c8103116c006407f809a0bba03ec04d09c90176058800c80af02cc006405182320342023c0fd0019010e00488fc8083002450a403b80122aea01cc04d022d003e0078bd8804f15c4006401b803e006c0898084804b12e4006c13902320034421401d809a129c0a0811c801b04a408c835f073a009c02b800d10ae00741d287210e4636246d5805d10ce04640048d671ada219431f80470049009e00481190282003442b88650672207c02c81bb0b5a069423681b706e606ac0c5835f074a1c843938d6d0d2a178c2df83c701ea1b54412400d801a04940d28050801b0144013800c805301540144027809a037c0d781a50282009c22a844f010d009e003806901390036028800d02820212006c03b1d4e05dc01c804d01be0f5c7a98511001a009c23580f28077004402680510076037c03e857f09b60104021407d80fa15f4027407d809a01440a086608077013406f858b0b0213642c38669069e004401d8527089e01fa02ac58b0b0e06b2014c029009d005e08c8055002d0146094811900a201f41ce80810ff6038408587211062427c87380828113013409283c9148a04cc09b905c810b01340e0800080a30204028811900fa217c73b883080a3046409487fb00120464040886500a2153c03e835f090620a47098af90c22181413188368107046440f40818232219a028c11910ce046403e812910c21fec42f80511f9604643fd88610f2a1e643cd8d890dae1a64772909f16ae20c405a881e80a3002408c805080bb04643fd404180ba0104235407d823202ea022c0450001009678f802480eb037c0984017884e005a039c00911cd01c60048ad480cf00244c440638012293a030c00913a1017e09c8a6e80b3038c83840578232015c1c38379108d015e08c87f506f62012026c1390099014e0048ae2809b04fc0a2804d11d2046402981690c2e0a4a029c11900a60d7c0a2813f009a05a414980f911d1014e09f804d118501460cf8062809b0464029814500120134028819f1e361e6c34c805680a30144029c119009a014c09f814501ba150c27c90d280a70514540404d828a014c0268379150101360a2805315020464029814510ce04641af8169028a014c14985431fe212e46ba87210e46035c55e8d6d1b122d5c0cc814300b2262c3b8804d15ad01660a28a5107fe005449f40538232014c390805100af3fc44214053823205a414980511b920e1c2a18d6d1ace37840cc8f1b15f2035c0a18053106d014608c8169052601447f881710e41014e2df861101d61dbc2c782f480a3014453c811902d213c41494051823205a41498dc9145a0e1c0a285431d1627d41b1807d01c21e6436186d71c7a06645378143009b01340758000809b04941244049830e028a014c11302ee0002011c119093a008a010c0570171000601080490002018402840018b02012408c8021000200a42bf804904ee133c0af40498232008462b8049002200a43bf84d100b234dc1048d3880930084008897b01ee014a010c04d00be00842c581c48043017c038811918ae019c269802902d2139c71f81a3217e043c024858f004218c45de4021841a32245ff8cb10aea090c0104067978608346a8405f80be046462b84d10af200a202fc1190b0215e409c829300b315fc0af40578b0207ca025c1cb168901160b481c0808301141138040808b2c0c1148b608083083457f4035834e0234016cf530879005600a8045024a00b4003803e806720ec05b8bc702022da2016c035008a00b40fb8b1d0da601040928129027200540258007008600cc02b81a50735015e092831f0722160c17f815702c219ea019c045024a00540fb802d000e010c369803305320c7c1c882fa806707dc0228125002a00b408c8139000e010c58e8035017e0f24020805705960a4c1c88179015200cc267806709e2304c13788388097011409280150096001c021404b806a011409280150846160c3b58282806b01141e4802d03ee04940948119027200540038043009600d46c880578722145c02b404b805a07dc2dd8b1c805b001c01640339716133c5ca402d802a0114016857f0b06046409c803300b2012c149405982f2145a025c17903390116016800903ee16a2016c015000e00b201ec00914fd00b60218125009d00562c08045002a05fc2c7875c802b00b400a803c805b07dc0168045007a105416a404583ee012c58e8581008a31a46ca404b807a04942c08083008b00f40928045082e032a022c58f192100f608c81f7007a3b44025403d807a16040228011009700f42c0807e808b163c3bf858b1d4e04e408c8293013e02bc269823f041a2e8a01ec581023207dc016803d08aa00ea01ec1f7005a163c2c38045032e01cc5c682c90b1e07dc0168c9101be010474a9065007a1b6c2c58ea7012e0562022c1f7005a0ef404c858f192200247498045034601040eb9065007a42ac4d082030db6146c03a8ea7010a068425d8113011501160fb802d05a900ee022803a805b) (ReplayFast.packedGroup 5 0x35c30886190ece28b2009c00500020024003835f1fe21c8400c87231b12013400940199ada04940508af70182050c109401395ae020c4c54011824a03c2007c0010012001c09280f10025002600280b500a202ac007400180120064000845702260072000c00900320014089801100ba0154033837900ca00047f8803713150046089801900f60044010806d02f20112010c58117ea08a45b5400980420014004802308ca01bc017803e8047014405a80950b020292004c023001200e2011c0df02920f42004c021001201ec2bf8581003e00d41e84009820e064c01080270012013c11580c1003e004c0168022804f004403d402180f2038c01c801908aa007600081770041004e0028067007a01c402e80d8800b001400e805f00ae14d409c87c7007a004c055805906e207242d68607004e26bc0d58a81006236243a08081013e022c2248447066627d428684310056184c6fd813d14f228b409583c11ef2028c38c403182722a0401e80ab0f2a1b443bd8af915ee3b7430886190286246c0628a2c803b0de40128379027200147f887231b1200ec01980311dca062c55a8a41003a274c060403b800a00ec7f887270d2a004c05580e300b200e42d680191dba24bc048832b0095004e0a0801306f204e400280310066010409e8025157a098c520404186be0de40128abd00761f9c4e14033804a281a018c37911d60c54391809d1b122af477280b71569004e09c800500be00f40a08a81010e26bc1198013145a04f41c789f5013e1dcc3614013827200f4002805f02822a0402b85350c32372457c805b0f2a1e5c6c486931ae2022c4fa812715d20b9453c8247123500160a781390026001401e81410b760dc45408089010e29e44d7801512362cd45ed81cb019100160a78005002600c4038835f0282014c2a782631cee02640318041027a0182018c5bb0111001609c8013024a3fc43908005079202cc01880911e8900c600a81d1127d00160188005002a24da002c0311fe21c846b38d6d06be00140268ad6800b153c781861909062bdc3088a49000a272a018c14f1fe21c8c6c48013024a3a3405384f100b6002c00bc181040e0f2c16580748027053c0c98013002201da009c5bb0282044c06f8017002610f4023804f0062008c2c5803300a6185c30c805b0006018a023c17d00ed005e0898069008e005a034cf53003601da032c029015a02c40b7405580ba25aa01fc047007d00a6089812501be00e40568028809b050404280af02ee01a402a804e808f160404740378e42153c3b24023811e00dc058802300fe024c018826d048a011c2c387ec809301340244023809a)) (q (ReplayFast.packedGroup 4 0x4e446181390002001c060801f11c200341bd80110016000402b88d6801704e4000800d06f6001c060801f11c2002c004800f0c220044053843d040e119403e83cb059500461af85331f35003609c80010012001c06088c90026007c005872311c2362474680a7002e0032003c0010272003c00486171192004c3918d89011a001c46f400f801e04e400088c2801f000400780a90002070c00080150086004c3918725004a0d7c6c4869311be004447b801b115a2ba447085331d1a020c0c680a70031006e0008013002223dc3918d891dca006c4704015a13604e400087211ace3c1406086590a061c9434987231b120054012835f012e06340c780a711ae00660008127110e0064092800303ea22d41878d8d0c7a1bfc47040198466002c1b8825e802b0004039400f801e004e13a800121420dcc1bd816d058a22141d383250ade0c54456829900d603945888e8b0246038c1b78049039d003e04d87211ace195c0074011800208ac003c00709e22382007c00111d1001e008817b000d0026007801f0011003e0008129046a2382004c22b0185001e09280af0792408c0c184c8800b1c8c6c4808c800304e400280010012001c00a800f0022004c4b5891b14f2020c361804d1ada359c540854f070e021c78d8af71d0219644d785bf0286) (ReplayFast.packedGroup 2 0x129000204e44618001000a235c001802506e606da002c003000a04940d24005800600a4004400382720004461800700060494002837b04ea001c00181250e463624046800111ad001609c80011192237c00280128007000447481390002003c30c86170182000c45a40078002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28928 : (runProg 6 (evenMask 217) (s28928,get4 s28928 0) p28928).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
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
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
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
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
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
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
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
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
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
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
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
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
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
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1481 := (m.upC 28 0 [20, 60] (by decide))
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
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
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
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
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
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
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
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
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
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2643 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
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
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4269 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4397 := (m.poolC true [22, 42] [16] 0 0 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4557 := (m.poolC true [35, 38] [16] 0 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4621 := (m.poolC true [38, 41] [16] 0 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4629 := (m.poolC true [38, 47] [16] 0 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6187 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6231 := (m.poolC false [9, 63] [60] 0 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6403 := (m.poolC false [18, 23] [60] 0 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6487 := (m.poolC false [23, 58] [60] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6527 := (m.poolC false [27, 58] [60] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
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
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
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
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  intro h14 h24 h39 h44 h60 h64 h76 h80 h88 h103 h108 h115 h126
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u78 := (R u14 Z671 14)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u114 := (R u115 (R u113 Z2506 113) 115)
  have u117 := (R u115 (R u113 Z2511 113) 115)
  have u121 := (R u115 (R u113 Z2512 113) 115)
  have u97 := (R u115 (R u113 Z2513 113) 115)
  have u81 := (R u115 (R u113 Z2514 113) 115)
  have u51 := (R u115 Z2575 115)
  have u124 := (R u60 Z3052 60)
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u62 := (R u126 Z3158 126)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s28928 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z4779,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z998,(R (R Z5609 u39 39) u103 103),Z998,Z998⟩,⟨(R u44 Z1829 44),(R (R Z7041 u24 24) u88 88),(R u44 Z1829 44),(R u44 Z1829 44)⟩,(R Z2892 u88 88)⟩,⟨⟨(R u76 Z176 76),Z5203,(R u76 Z176 76),(R u76 Z176 76)⟩,⟨(R Z1196 u88 88),(R (R Z5731 u39 39) u103 103),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2050,(R Z7521 u64 64),Z2050,Z2050⟩,Z3317⟩,⟨⟨Z360,Z5316,Z360,Z360⟩,⟨Z1411,Z5998,Z1411,Z1411⟩,⟨(R u44 (R Z2264 u12 12) 44),(R Z7696 u64 64),(R u44 (R Z2264 u12 12) 44),(R u44 (R Z2264 u12 12) 44)⟩,Z3540⟩,⟨⟨(R (R u76 Z615 76) u108 108),Z5480,(R (R u76 Z615 76) u108 108),(R (R u76 Z615 76) u108 108)⟩,⟨(R u29 Z1566 29),(R (R Z6806 u24 24) u88 88),(R u29 Z1566 29),(R u29 Z1566 29)⟩,(R u115 (R u113 Z2604 113) 115),Z3835⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4806,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1036 u88 88),Z5642,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1857,(R Z7151 u64 64),Z1857,Z1857⟩,(R u115 Z3042 115)⟩,⟨⟨(R u65 Z233 65),Z5236,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1307,(R (R Z5762 u39 39) u103 103),Z1307,Z1307⟩,⟨(R Z2081 u103 103),(R Z7587 u64 64),(R Z2081 u103 103),(R Z2081 u103 103)⟩,Z3357⟩,⟨⟨(R u65 Z446 65),Z5373,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1444,Z6242,Z1444,Z1444⟩,⟨(R u109 Z2322 109),Z7742,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3614⟩,⟨⟨Z776,Z5521,Z776,Z776⟩,⟨(R (R Z1628 u24 24) u64 64),Z6843,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,(R u115 Z2660 115),Z4203⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4849,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1113,(R (R Z5672 u39 39) u103 103),Z1113,Z1113⟩,⟨Z1943,(R (R Z7308 u24 24) u88 88),Z1943,Z1943⟩,(R u45 (R u29 Z3124 29) 45)⟩,⟨⟨Z283,Z5258,Z283,Z283⟩,⟨Z1342,Z5797,Z1342,Z1342⟩,⟨Z2182,(R (R Z7641 u24 24) u88 88),Z2182,Z2182⟩,Z3428⟩,⟨⟨(R Z510 u78 78),Z5397,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u29 (R Z1483 u13 13) 29),(R (R Z6470 u24 24) u88 88),(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u126 (R u109 Z2363 109) 126),Z7804,(R u126 (R u109 Z2363 109) 126),(R u126 (R u109 Z2363 109) 126)⟩,Z3672⟩,⟨⟨Z900,Z5550,Z900,Z900⟩,⟨Z1729,(R Z6877 u64 64),Z1729,Z1729⟩,Z2789,(R (R Z4483 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4877 u39 39) u103 103),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1146,Z5704,Z1146,Z1146⟩,⟨Z1971,(R Z7376 u64 64),Z1971,Z1971⟩,(R Z3258 u125 125)⟩,⟨⟨Z314,(R (R Z5285 u39 39) u103 103),Z314,Z314⟩,⟨Z1370,(R (R Z5831 u39 39) u103 103),Z1370,Z1370⟩,⟨(R Z2236 u108 108),(R (R Z7665 u24 24) u88 88),(R Z2236 u108 108),(R Z2236 u108 108)⟩,Z3495⟩,⟨⟨(R u76 Z546 76),Z5442,(R u76 Z546 76),(R u76 Z546 76)⟩,⟨(R u29 Z1505 29),Z6578,(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R u80 Z2471 80),Z3759⟩,⟨⟨Z957,Z5576,Z957,Z957⟩,⟨(R Z1789 u51 51),(R (R Z6980 u24 24) u88 88),(R Z1789 u51 51),(R Z1789 u51 51)⟩,(R (R Z2862 u24 24) u64 64),(R (R Z4627 u39 39) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4785,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1005,Z5619,Z1005,Z1005⟩,⟨Z1834,(R (R Z7108 u24 24) u88 88),Z1834,Z1834⟩,(R u60 Z2949 60)⟩,⟨⟨(R u76 Z182 76),Z5215,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z1200,Z5737,Z1200,Z1200⟩,⟨Z2068,(R Z7556 u64 64),Z2068,Z2068⟩,Z3323⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z5335,(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨Z1415,(R (R Z6055 u24 24) u88 88),Z1415,Z1415⟩,⟨(R u45 Z2303 45),Z7709,(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z3564⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),(R (R Z5484 u39 39) u103 103),(R (R u14 (R Z692 u13 13) 14) u16 16),(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,⟨(R u93 Z1580 93),(R (R Z6819 u24 24) u88 88),(R u93 Z1580 93),(R u93 Z1580 93)⟩,(R u115 (R u113 Z2614 113) 115),Z3861⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4818 u39 39) u103 103),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1041 u88 88),Z5653,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R Z1866 u108 108),(R (R Z7227 u24 24) u88 88),(R Z1866 u108 108),(R Z1866 u108 108)⟩,(R (R Z3048 u121 121) u124 124)⟩,⟨⟨(R u14 Z249 14),Z5242,(R u14 Z249 14),(R u14 Z249 14)⟩,⟨Z1316,Z5768,Z1316,Z1316⟩,⟨(R u109 Z2116 109),Z7610,(R u109 Z2116 109),(R u109 Z2116 109)⟩,Z3392⟩,⟨⟨(R u14 Z465 14),Z5377,(R u14 Z465 14),(R u14 Z465 14)⟩,⟨(R u76 Z1451 76),Z6278,(R u76 Z1451 76),(R u76 Z1451 76)⟩,⟨Z2329,(R Z7747 u64 64),Z2329,Z2329⟩,Z3618⟩,⟨⟨(R u80 (R u76 Z820 76) 80),Z5527,(R u80 (R u76 Z820 76) 80),(R u80 (R u76 Z820 76) 80)⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),Z6850,(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,(R (R Z2680 u114 114) u124 124),Z4231⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4859,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z1118 u24 24),(R (R Z5680 u39 39) u103 103),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1948,Z7326,Z1948,Z1948⟩,(R u126 Z3199 126)⟩,⟨⟨Z292,Z5267,Z292,Z292⟩,⟨Z1351,Z5806,Z1351,Z1351⟩,⟨(R Z2186 u108 108),(R (R Z7646 u24 24) u88 88),(R Z2186 u108 108),(R Z2186 u108 108)⟩,Z3455⟩,⟨⟨Z531,Z5407,Z531,Z531⟩,⟨(R u93 Z1487 93),(R (R Z6486 u24 24) u88 88),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2386 45),Z7813,(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3696⟩,⟨⟨Z908,Z5554,Z908,Z908⟩,⟨Z1749,(R (R Z6905 u24 24) u88 88),Z1749,Z1749⟩,(R (R Z2810 u39 39) u51 51),(R (R Z4523 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4885,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1161,Z5711,Z1161,Z1161⟩,⟨Z1975,(R Z7500 u64 64),Z1975,Z1975⟩,(R Z3263 u125 125)⟩,⟨⟨Z332,(R (R Z5291 u39 39) u103 103),Z332,Z332⟩,⟨Z1381,Z5842,Z1381,Z1381⟩,⟨(R Z2240 u108 108),(R (R Z7675 u24 24) u88 88),(R Z2240 u108 108),(R Z2240 u108 108)⟩,Z3503⟩,⟨⟨Z554,Z5453,Z554,Z554⟩,⟨(R u93 Z1528 93),Z6729,(R u93 Z1528 93),(R u93 Z1528 93)⟩,(R Z2482 u108 108),Z3764⟩,⟨⟨Z967,Z5588,Z967,Z967⟩,⟨(R (R Z1813 u97 97) u103 103),Z6990,(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,Z2868,(R (R Z4647 u39 39) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4790,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1014 u24 24),(R (R Z5626 u39 39) u103 103),(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨(R u44 Z1838 44),(R (R Z7114 u24 24) u88 88),(R u44 Z1838 44),(R u44 Z1838 44)⟩,Z2999⟩,⟨⟨(R u76 Z187 76),Z5221,(R u76 Z187 76),(R u76 Z187 76)⟩,⟨(R u29 Z1261 29),Z5743,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z2072,(R (R Z7572 u24 24) u88 88),Z2072,Z2072⟩,Z3331⟩,⟨⟨(R u80 Z388 80),Z5347,(R u80 Z388 80),(R u80 Z388 80)⟩,⟨(R u60 Z1422 60),Z6106,(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R u45 (R Z2312 u13 13) 45),Z7721,(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,Z3574⟩,⟨⟨(R u14 (R Z696 u13 13) 14),Z5494,(R u14 (R Z696 u13 13) 14),(R u14 (R Z696 u13 13) 14)⟩,⟨(R u93 Z1591 93),(R (R Z6825 u24 24) u88 88),(R u93 Z1591 93),(R u93 Z1591 93)⟩,Z2628,Z3880⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4830 u39 39) u103 103),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1065,Z5657,Z1065,Z1065⟩,⟨(R u45 Z1879 45),Z7238,(R u45 Z1879 45),(R u45 Z1879 45)⟩,(R u60 (R u44 Z3060 44) 60)⟩,⟨⟨(R u14 Z261 14),Z5248,(R u14 Z261 14),(R u14 Z261 14)⟩,⟨Z1328,Z5782,Z1328,Z1328⟩,⟨Z2145,(R Z7622 u64 64),Z2145,Z2145⟩,Z3399⟩,⟨⟨(R u14 Z478 14),Z5383,(R u14 Z478 14),(R u14 Z478 14)⟩,⟨(R u29 Z1468 29),(R (R Z6403 u24 24) u88 88),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2334 45),Z7770,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3633⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5535,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u80 Z1651 80),Z6859,(R u80 Z1651 80),(R u80 Z1651 80)⟩,(R Z2758 u62 62),Z4367⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4863,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1128,(R (R Z5686 u39 39) u103 103),Z1128,Z1128⟩,⟨Z1956,(R (R Z7337 u24 24) u88 88),Z1956,Z1956⟩,(R u126 (R Z3208 u125 125) 126)⟩,⟨⟨(R Z297 u78 78),Z5272,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1356,(R (R Z5817 u39 39) u103 103),Z1356,Z1356⟩,⟨(R u44 Z2198 44),(R (R Z7654 u24 24) u88 88),(R u44 Z2198 44),(R u44 Z2198 44)⟩,Z3462⟩,⟨⟨(R Z536 u12 12),(R (R Z5423 u39 39) u103 103),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u93 Z1493 93),Z6494,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2409 109),(R Z7842 u64 64),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3729⟩,⟨⟨Z926,(R (R Z5562 u39 39) u103 103),Z926,Z926⟩,⟨(R (R Z1759 u97 97) u114 114),(R (R Z6959 u24 24) u88 88),(R (R Z1759 u97 97) u114 114),(R (R Z1759 u97 97) u114 114)⟩,(R u115 Z2831 115),Z4587⟩⟩,⟨⟨⟨Z147,Z5194,Z147,Z147⟩,⟨(R Z1170 u24 24),Z5718,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z2042,(R (R Z7504 u24 24) u88 88),Z2042,Z2042⟩,Z3298⟩,⟨⟨(R Z348 u103 103),Z5297,(R Z348 u103 103),(R Z348 u103 103)⟩,⟨Z1385,Z5853,Z1385,Z1385⟩,⟨(R u60 (R u44 Z2245 44) 60),(R (R Z7680 u24 24) u88 88),(R u60 (R u44 Z2245 44) 60),(R u60 (R u44 Z2245 44) 60)⟩,Z3524⟩,⟨⟨Z564,Z5459,Z564,Z564⟩,⟨(R u126 (R u93 Z1535 93) 126),Z6746,(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,(R u49 Z2526 49),Z3799⟩,⟨⟨Z979,Z5593,Z979,Z979⟩,⟨Z1821,Z6995,Z1821,Z1821⟩,Z2878,Z4769⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z4795,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨Z1029,Z5632,Z1029,Z1029⟩,⟨Z1850,Z7125,Z1850,Z1850⟩,(R u60 Z3006 60)⟩,⟨⟨(R u65 Z221 65),Z5228,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u93 Z1281 93),Z5755,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2076,Z7579,Z2076,Z2076⟩,Z3339⟩,⟨⟨(R Z402 u88 88),Z5362,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R u60 Z1431 60),(R (R Z6186 u24 24) u88 88),(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u109 Z2317 109),Z7733,(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3594⟩,⟨⟨(R (R Z747 u13 13) u16 16),Z5502,(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨(R u93 Z1595 93),Z6837,(R u93 Z1595 93),(R u93 Z1595 93)⟩,(R u60 Z2645 60),Z3885⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4842,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z1091 u81 81) u117 117),(R (R Z5664 u39 39) u103 103),(R (R Z1091 u81 81) u117 117),(R (R Z1091 u81 81) u117 117)⟩,⟨Z1930,Z7266,Z1930,Z1930⟩,(R u60 (R u44 Z3068 44) 60)⟩,⟨⟨(R u14 Z265 14),Z5252,(R u14 Z265 14),(R u14 Z265 14)⟩,⟨Z1333,(R (R Z5791 u39 39) u103 103),Z1333,Z1333⟩,⟨Z2156,(R (R Z7637 u24 24) u88 88),Z2156,Z2156⟩,Z3422⟩,⟨⟨(R u76 Z499 76),(R (R Z5391 u39 39) u103 103),(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R u29 Z1474 29),(R (R Z6451 u24 24) u88 88),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2357 109),(R Z7786 u64 64),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3644⟩,⟨⟨Z883,Z5542,Z883,Z883⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6869,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,Z2776,Z4427⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4869,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1142 u88 88),Z5693,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1966,Z7343,Z1966,Z1966⟩,(R Z3234 u64 64)⟩,⟨⟨Z302,Z5278,Z302,Z302⟩,⟨Z1360,(R (R Z5823 u39 39) u103 103),Z1360,Z1360⟩,⟨Z2230,(R (R Z7661 u24 24) u88 88),Z2230,Z2230⟩,Z3467⟩,⟨⟨(R u76 Z542 76),Z5433,(R u76 Z542 76),(R u76 Z542 76)⟩,⟨Z1500,Z6527,Z1500,Z1500⟩,(R u109 Z2421 109),Z3739⟩,⟨⟨(R (R Z933 u81 81) u114 114),Z5568,(R (R Z933 u81 81) u114 114),(R (R Z933 u81 81) u114 114)⟩,⟨(R (R Z1763 u97 97) u114 114),(R (R Z6974 u24 24) u88 88),(R (R Z1763 u97 97) u114 114),(R (R Z1763 u97 97) u114 114)⟩,Z2843,Z4619⟩⟩,⟨⟨⟨Z164,Z5199,Z164,Z164⟩,⟨Z1186,(R (R Z5725 u39 39) u103 103),Z1186,Z1186⟩,⟨Z2046,(R (R Z7510 u24 24) u88 88),Z2046,Z2046⟩,(R u126 Z3305 126)⟩,⟨⟨(R Z352 u103 103),Z5303,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1407,Z5978,Z1407,Z1407⟩,⟨(R u44 Z2253 44),(R (R (R Z7687 u24 24) u64 64) u88 88),(R u44 Z2253 44),(R u44 Z2253 44)⟩,Z3533⟩,⟨⟨(R u80 (R u76 Z597 76) 80),(R (R Z5473 u39 39) u103 103),(R u80 (R u76 Z597 76) 80),(R u80 (R u76 Z597 76) 80)⟩,⟨(R u29 Z1556 29),Z6774,(R u29 Z1556 29),(R u29 Z1556 29)⟩,(R u49 Z2531 49),Z3826⟩,⟨⟨Z991,Z5602,Z991,Z991⟩,⟨Z1825,Z7013,Z1825,Z1825⟩,(R Z2888 u88 88),Z4775⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4780,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z999,Z5613,Z999,Z999⟩,⟨Z1830,(R (R Z7083 u24 24) u88 88),Z1830,Z1830⟩,(R u49 Z2908 49)⟩,⟨⟨(R u76 Z178 76),Z5204,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨(R Z1197 u88 88),Z5732,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R Z2051 u39 39),Z7533,(R Z2051 u39 39),(R Z2051 u39 39)⟩,Z3319⟩,⟨⟨Z366,Z5318,Z366,Z366⟩,⟨Z1412,Z6006,Z1412,Z1412⟩,⟨(R u45 Z2297 45),Z7697,(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3542⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z5481 u39 39) u103 103),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1567 29),Z6813,(R u29 Z1567 29),(R u29 Z1567 29)⟩,(R u115 (R u113 Z2605 113) 115),Z3854⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4812,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1037 u88 88),Z5643,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1860,(R (R Z7203 u24 24) u88 88),Z1860,Z1860⟩,(R u115 Z3043 115)⟩,⟨⟨(R u65 Z239 65),Z5237,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1309,(R (R Z5763 u39 39) u103 103),Z1309,Z1309⟩,⟨Z2082,Z7599,Z2082,Z2082⟩,Z3359⟩,⟨⟨(R u65 Z447 65),(R (R Z5374 u39 39) u103 103),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u76 Z1445 76),(R (R Z6246 u24 24) u88 88),(R u76 Z1445 76),(R u76 Z1445 76)⟩,⟨(R u109 Z2324 109),Z7743,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3615⟩,⟨⟨(R u80 (R u76 Z808 76) 80),(R (R Z5524 u39 39) u103 103),(R u80 (R u76 Z808 76) 80),(R u80 (R u76 Z808 76) 80)⟩,⟨(R (R Z1629 u16 16) u64 64),Z6846,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,(R u115 Z2661 115),Z4215⟩⟩,⟨⟨⟨Z87,(R (R Z4851 u39 39) u103 103),Z87,Z87⟩,⟨Z1114,Z5673,Z1114,Z1114⟩,⟨Z1945,Z7314,Z1945,Z1945⟩,(R u45 (R u29 Z3125 29) 45)⟩,⟨⟨Z285,(R (R Z5260 u39 39) u103 103),Z285,Z285⟩,⟨Z1343,Z5801,Z1343,Z1343⟩,⟨(R Z2183 u108 108),(R (R (R Z7642 u24 24) u64 64) u88 88),(R Z2183 u108 108),(R Z2183 u108 108)⟩,Z3451⟩,⟨⟨Z512,Z5398,Z512,Z512⟩,⟨(R u93 Z1484 93),(R (R Z6474 u24 24) u88 88),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2382,Z7805,Z2382,Z2382⟩,Z3675⟩,⟨⟨Z901,(R (R Z5551 u39 39) u103 103),Z901,Z901⟩,⟨Z1735,(R Z6883 u64 64),Z1735,Z1735⟩,Z2791,Z4491⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4878 u39 39) u103 103),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1147 u88 88),Z5708,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1972,Z7383,Z1972,Z1972⟩,(R Z3259 u125 125)⟩,⟨⟨Z317,(R (R Z5286 u39 39) u103 103),Z317,Z317⟩,⟨Z1374,(R (R Z5834 u39 39) u103 103),Z1374,Z1374⟩,⟨(R Z2237 u108 108),(R (R (R Z7666 u24 24) u64 64) u88 88),(R Z2237 u108 108),(R Z2237 u108 108)⟩,Z3496⟩,⟨⟨(R u76 Z547 76),Z5443,(R u76 Z547 76),(R u76 Z547 76)⟩,⟨(R u29 (R u14 Z1506 14) 29),Z6606,(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,(R u80 Z2476 80),Z3761⟩,⟨⟨(R Z959 u51 51),Z5577,(R Z959 u51 51),(R Z959 u51 51)⟩,⟨(R u115 Z1799 115),(R (R (R Z6981 u24 24) u64 64) u88 88),(R u115 Z1799 115),(R u115 Z1799 115)⟩,(R (R Z2864 u24 24) u64 64),(R (R Z4629 u39 39) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4786,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1009,Z5620,Z1009,Z1009⟩,⟨(R u44 Z1835 44),(R (R Z7110 u24 24) u88 88),(R u44 Z1835 44),(R u44 Z1835 44)⟩,(R u60 Z2962 60)⟩,⟨⟨(R u76 Z184 76),Z5216,(R u76 Z184 76),(R u76 Z184 76)⟩,⟨Z1254,Z5738,Z1254,Z1254⟩,⟨Z2069,(R (R Z7567 u24 24) u88 88),Z2069,Z2069⟩,Z3325⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z5339,(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨(R u60 Z1417 60),Z6058,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u45 Z2304 45),Z7710,(R u45 Z2304 45),(R u45 Z2304 45)⟩,Z3566⟩,⟨⟨(R (R u14 (R Z693 u13 13) 14) u16 16),(R (R Z5487 u39 39) u103 103),(R (R u14 (R Z693 u13 13) 14) u16 16),(R (R u14 (R Z693 u13 13) 14) u16 16)⟩,⟨(R u93 Z1581 93),(R (R Z6820 u24 24) u88 88),(R u93 Z1581 93),(R u93 Z1581 93)⟩,(R u115 (R u113 Z2615 113) 115),Z3866⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4819,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1042,Z5654,Z1042,Z1042⟩,⟨(R Z1868 u108 108),(R (R Z7230 u24 24) u88 88),(R Z1868 u108 108),(R Z1868 u108 108)⟩,(R u60 Z3054 60)⟩,⟨⟨(R u14 Z255 14),Z5243,(R u14 Z255 14),(R u14 Z255 14)⟩,⟨Z1321,Z5773,Z1321,Z1321⟩,⟨(R u109 Z2122 109),(R Z7611 u64 64),(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z3393⟩,⟨⟨(R u14 Z466 14),Z5378,(R u14 Z466 14),(R u14 Z466 14)⟩,⟨(R u76 Z1453 76),Z6286,(R u76 Z1453 76),(R u76 Z1453 76)⟩,⟨(R u45 Z2330 45),Z7756,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3619⟩,⟨⟨(R u80 (R u76 Z821 76) 80),Z5531,(R u80 (R u76 Z821 76) 80),(R u80 (R u76 Z821 76) 80)⟩,⟨(R u80 Z1638 80),(R Z6855 u64 64),(R u80 Z1638 80),(R u80 Z1638 80)⟩,(R u49 Z2682 49),Z4269⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4860 u39 39) u103 103),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1119 u24 24),(R (R Z5681 u39 39) u103 103),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1949,(R (R Z7332 u24 24) u88 88),Z1949,Z1949⟩,(R u126 (R Z3205 u125 125) 126)⟩,⟨⟨(R Z294 u78 78),Z5268,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1353,Z5807,Z1353,Z1353⟩,⟨(R Z2188 u108 108),(R (R Z7648 u24 24) u88 88),(R Z2188 u108 108),(R Z2188 u108 108)⟩,Z3456⟩,⟨⟨(R Z533 u12 12),Z5408,(R Z533 u12 12),(R Z533 u12 12)⟩,⟨(R u93 Z1489 93),(R (R Z6487 u24 24) u88 88),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2394 45),(R Z7814 u64 64),(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3713⟩,⟨⟨Z920,(R (R Z5559 u39 39) u103 103),Z920,Z920⟩,⟨Z1751,Z6924,Z1751,Z1751⟩,(R u115 Z2818 115),Z4551⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4888,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1164,Z5713,Z1164,Z1164⟩,⟨Z1976,(R (R Z7501 u24 24) u88 88),Z1976,Z1976⟩,(R u126 Z3292 126)⟩,⟨⟨Z340,Z5292,Z340,Z340⟩,⟨Z1382,Z5843,Z1382,Z1382⟩,⟨Z2241,(R (R Z7676 u24 24) u88 88),Z2241,Z2241⟩,Z3505⟩,⟨⟨Z556,(R (R Z5456 u39 39) u103 103),Z556,Z556⟩,⟨(R u126 (R u93 Z1530 93) 126),(R Z6730 u64 64),(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,(R u49 Z2491 49),Z3767⟩,⟨⟨(R u115 Z969 115),Z5589,(R u115 Z969 115),(R u115 Z969 115)⟩,⟨Z1818,(R Z6991 u64 64),Z1818,Z1818⟩,Z2871,Z4693⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4791 u39 39) u103 103),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1015 u24 24),(R (R Z5627 u39 39) u103 103),(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨Z1845,(R (R Z7116 u24 24) u88 88),Z1845,Z1845⟩,(R u60 Z3000 60)⟩,⟨⟨Z190,Z5224,Z190,Z190⟩,⟨(R u29 Z1266 29),Z5746,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z2073,(R (R Z7576 u24 24) u88 88),Z2073,Z2073⟩,Z3333⟩,⟨⟨(R u80 Z390 80),(R (R Z5355 u39 39) u103 103),(R u80 Z390 80),(R u80 Z390 80)⟩,⟨Z1424,Z6118,Z1424,Z1424⟩,⟨(R u109 Z2313 109),(R Z7722 u64 64),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3575⟩,⟨⟨Z724,Z5495,Z724,Z724⟩,⟨(R u93 Z1592 93),(R (R Z6826 u24 24) u88 88),(R u93 Z1592 93),(R u93 Z1592 93)⟩,(R u60 Z2639 60),Z3881⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4831,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u93 Z1070 93),Z5658,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u109 Z1906 109),(R Z7247 u64 64),(R u109 Z1906 109),(R u109 Z1906 109)⟩,(R u60 (R u44 Z3062 44) 60)⟩,⟨⟨(R u14 Z262 14),Z5249,(R u14 Z262 14),(R u14 Z262 14)⟩,⟨Z1329,Z5785,Z1329,Z1329⟩,⟨(R u44 Z2150 44),(R (R Z7633 u24 24) u88 88),(R u44 Z2150 44),(R u44 Z2150 44)⟩,Z3412⟩,⟨⟨(R Z483 u12 12),Z5385,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u29 Z1469 29),Z6406,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 (R u14 Z2336 14) 45),Z7771,(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,Z3639⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5536,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1654 u88 88),Z6860,(R Z1654 u88 88),(R Z1654 u88 88)⟩,(R Z2760 u62 62),Z4397⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4864,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1131,Z5688,Z1131,Z1131⟩,⟨Z1957,(R (R Z7339 u24 24) u88 88),Z1957,Z1957⟩,(R u126 (R Z3209 u125 125) 126)⟩,⟨⟨(R Z298 u78 78),Z5273,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1357,(R (R Z5818 u39 39) u103 103),Z1357,Z1357⟩,⟨(R u44 Z2199 44),(R (R Z7656 u24 24) u88 88),(R u44 Z2199 44),(R u44 Z2199 44)⟩,Z3463⟩,⟨⟨(R Z537 u12 12),Z5424,(R Z537 u12 12),(R Z537 u12 12)⟩,⟨(R u93 Z1494 93),Z6498,(R u93 Z1494 93),(R u93 Z1494 93)⟩,(R u109 Z2411 109),Z3732⟩,⟨⟨(R Z930 u81 81),(R (R Z5565 u39 39) u103 103),(R Z930 u81 81),(R Z930 u81 81)⟩,⟨(R Z1760 u97 97),Z6963,(R Z1760 u97 97),(R Z1760 u97 97)⟩,(R (R Z2837 u103 103) u117 117),(R (R Z4589 u39 39) u103 103)⟩⟩,⟨⟨⟨Z160,Z5196,Z160,Z160⟩,⟨(R Z1171 u24 24),Z5719,(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z2043,(R (R Z7506 u24 24) u88 88),Z2043,Z2043⟩,Z3299⟩,⟨⟨(R Z349 u103 103),Z5298,(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1388,Z5856,Z1388,Z1388⟩,⟨(R u44 Z2247 44),(R (R (R Z7681 u24 24) u64 64) u88 88),(R u44 Z2247 44),(R u44 Z2247 44)⟩,Z3527⟩,⟨⟨(R u80 (R u76 Z592 76) 80),Z5463,(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨Z1553,Z6759,Z1553,Z1553⟩,(R u49 Z2528 49),Z3810⟩,⟨⟨(R u115 Z980 115),Z5598,(R u115 Z980 115),(R u115 Z980 115)⟩,⟨Z1822,Z7001,Z1822,Z1822⟩,Z2880,Z4770⟩⟩⟩,⟨⟨⟨⟨Z35,Z4798,Z35,Z35⟩,⟨Z1030,Z5633,Z1030,Z1030⟩,⟨Z1851,Z7126,Z1851,Z1851⟩,(R u60 Z3009 60)⟩,⟨⟨(R u65 Z226 65),Z5229,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u93 Z1286 93),Z5757,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R Z2078 u103 103),Z7580,(R Z2078 u103 103),(R Z2078 u103 103)⟩,Z3341⟩,⟨⟨(R u1 Z408 1),(R (R Z5365 u39 39) u103 103),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1440,(R (R Z6187 u24 24) u88 88),Z1440,Z1440⟩,⟨(R u109 Z2318 109),Z7735,(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3595⟩,⟨⟨(R (R Z748 u13 13) u16 16),(R (R Z5513 u39 39) u103 103),(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨Z1604,Z6839,Z1604,Z1604⟩,(R u60 Z2646 60),Z3886⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4843,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1095,Z5667,Z1095,Z1095⟩,⟨Z1936,Z7269,Z1936,Z1936⟩,(R u60 (R u44 Z3072 44) 60)⟩,⟨⟨(R u14 Z267 14),Z5253,(R u14 Z267 14),(R u14 Z267 14)⟩,⟨Z1335,(R (R Z5792 u39 39) u103 103),Z1335,Z1335⟩,⟨Z2161,(R (R Z7638 u24 24) u88 88),Z2161,Z2161⟩,Z3424⟩,⟨⟨(R u76 Z500 76),(R (R Z5392 u39 39) u103 103),(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R u29 Z1476 29),(R (R Z6454 u24 24) u88 88),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u126 (R u109 Z2358 109) 126),(R Z7790 u64 64),(R u126 (R u109 Z2358 109) 126),(R u126 (R u109 Z2358 109) 126)⟩,Z3647⟩,⟨⟨Z894,(R (R Z5543 u39 39) u103 103),Z894,Z894⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6872,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u126 Z2780 126),(R (R Z4439 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4871,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1143 u88 88),Z5694,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1967,(R Z7352 u64 64),Z1967,Z1967⟩,(R Z3235 u64 64)⟩,⟨⟨Z305,Z5279,Z305,Z305⟩,⟨Z1362,(R (R Z5824 u39 39) u103 103),Z1362,Z1362⟩,⟨Z2231,(R (R Z7662 u24 24) u88 88),Z2231,Z2231⟩,Z3488⟩,⟨⟨(R u76 Z543 76),Z5434,(R u76 Z543 76),(R u76 Z543 76)⟩,⟨(R u29 Z1501 29),Z6534,(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R u109 Z2424 109),Z3741⟩,⟨⟨(R (R Z934 u81 81) u114 114),Z5571,(R (R Z934 u81 81) u114 114),(R (R Z934 u81 81) u114 114)⟩,⟨Z1765,(R (R Z6976 u24 24) u88 88),Z1765,Z1765⟩,Z2846,(R (R Z4621 u39 39) u103 103)⟩⟩,⟨⟨⟨(R Z165 u12 12),(R (R Z5200 u39 39) u103 103),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1192,(R (R Z5726 u39 39) u103 103),Z1192,Z1192⟩,⟨Z2047,(R (R (R Z7511 u24 24) u64 64) u88 88),Z2047,Z2047⟩,(R u126 Z3306 126)⟩,⟨⟨Z353,Z5306,Z353,Z353⟩,⟨Z1408,(R (R Z5982 u24 24) u88 88),Z1408,Z1408⟩,⟨(R u60 (R u44 Z2254 44) 60),Z7688,(R u60 (R u44 Z2254 44) 60),(R u60 (R u44 Z2254 44) 60)⟩,Z3534⟩,⟨⟨(R u80 (R u76 Z602 76) 80),Z5474,(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨(R u29 Z1557 29),(R (R Z6794 u24 24) u88 88),(R u29 Z1557 29),(R u29 Z1557 29)⟩,(R u49 Z2532 49),Z3827⟩,⟨⟨Z992,Z5603,Z992,Z992⟩,⟨(R u44 Z1826 44),Z7014,(R u44 Z1826 44),(R u44 Z1826 44)⟩,(R Z2889 u88 88),(R (R Z4776 u39 39) u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4783,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1003,Z5616,Z1003,Z1003⟩,⟨(R u44 Z1832 44),(R (R Z7095 u24 24) u88 88),(R u44 Z1832 44),(R u44 Z1832 44)⟩,Z2916⟩,⟨⟨Z180,Z5207,Z180,Z180⟩,⟨(R Z1198 u88 88),Z5733,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R Z2053 u39 39),Z7552,(R Z2053 u39 39),(R Z2053 u39 39)⟩,Z3320⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z5322,(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨Z1413,Z6046,Z1413,Z1413⟩,⟨(R u45 Z2299 45),(R Z7704 u64 64),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3559⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z5482 u39 39) u103 103),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1568 29),(R Z6817 u64 64),(R u29 Z1568 29),(R u29 Z1568 29)⟩,(R u115 (R u113 Z2612 113) 115),Z3855⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4814,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1038 u88 88),Z5646,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1863,(R (R Z7215 u24 24) u88 88),Z1863,Z1863⟩,Z3044⟩,⟨⟨Z244,(R (R Z5239 u39 39) u103 103),Z244,Z244⟩,⟨Z1310,(R (R Z5764 u39 39) u103 103),Z1310,Z1310⟩,⟨(R u45 Z2089 45),Z7606,(R u45 Z2089 45),(R u45 Z2089 45)⟩,Z3382⟩,⟨⟨Z455,Z5375,Z455,Z455⟩,⟨(R u76 Z1447 76),Z6250,(R u76 Z1447 76),(R u76 Z1447 76)⟩,⟨(R u109 Z2326 109),Z7745,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3616⟩,⟨⟨(R u80 (R u76 Z809 76) 80),Z5525,(R u80 (R u76 Z809 76) 80),(R u80 (R u76 Z809 76) 80)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),(R Z6847 u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,(R u115 Z2664 115),Z4219⟩⟩,⟨⟨⟨Z88,Z4852,Z88,Z88⟩,⟨(R Z1116 u24 24),Z5674,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1946,(R (R Z7320 u24 24) u88 88),Z1946,Z1946⟩,(R u126 Z3195 126)⟩,⟨⟨Z286,Z5261,Z286,Z286⟩,⟨Z1347,Z5802,Z1347,Z1347⟩,⟨(R Z2184 u108 108),(R (R Z7643 u24 24) u88 88),(R Z2184 u108 108),(R Z2184 u108 108)⟩,Z3452⟩,⟨⟨Z524,Z5402,Z524,Z524⟩,⟨(R u93 Z1485 93),(R (R Z6478 u24 24) u88 88),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2383 45),Z7806,(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3679⟩,⟨⟨Z906,Z5552,Z906,Z906⟩,⟨Z1736,(R (R Z6889 u24 24) u88 88),Z1736,Z1736⟩,Z2796,Z4493⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4879 u39 39) u103 103),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1148,(R (R Z5709 u39 39) u103 103),Z1148,Z1148⟩,⟨Z1973,(R (R Z7489 u24 24) u88 88),Z1973,Z1973⟩,(R Z3260 u125 125)⟩,⟨⟨(R Z323 u39 39),(R (R Z5287 u39 39) u103 103),(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1376,Z5838,Z1376,Z1376⟩,⟨(R Z2238 u108 108),(R (R Z7673 u24 24) u88 88),(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3498⟩,⟨⟨(R u76 Z548 76),Z5448,(R u76 Z548 76),(R u76 Z548 76)⟩,⟨(R u29 (R u14 Z1508 14) 29),(R (R Z6719 u24 24) u88 88),(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,(R u80 Z2477 80),Z3762⟩,⟨⟨(R Z960 u51 51),Z5580,(R Z960 u51 51),(R Z960 u51 51)⟩,⟨Z1800,Z6982,Z1800,Z1800⟩,(R (R Z2865 u24 24) u64 64),(R (R Z4631 u39 39) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4788,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1010 u24 24),Z5624,(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨(R u44 Z1836 44),(R (R Z7112 u24 24) u88 88),(R u44 Z1836 44),(R u44 Z1836 44)⟩,(R u126 Z2991 126)⟩,⟨⟨(R u76 Z185 76),Z5217,(R u76 Z185 76),(R u76 Z185 76)⟩,⟨(R u29 Z1255 29),Z5739,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2070,(R (R Z7569 u24 24) u88 88),Z2070,Z2070⟩,Z3327⟩,⟨⟨Z380,Z5340,Z380,Z380⟩,⟨Z1418,Z6066,Z1418,Z1418⟩,⟨(R u45 Z2306 45),(R Z7711 u64 64),(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3569⟩,⟨⟨(R (R u14 (R Z694 u13 13) 14) u16 16),Z5488,(R (R u14 (R Z694 u13 13) 14) u16 16),(R (R u14 (R Z694 u13 13) 14) u16 16)⟩,⟨(R u93 Z1583 93),(R (R Z6821 u24 24) u88 88),(R u93 Z1583 93),(R u93 Z1583 93)⟩,(R u115 (R u113 Z2616 113) 115),Z3868⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4820,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u29 Z1044 29),(R (R Z5655 u39 39) u103 103),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z1869 u108 108),(R (R Z7232 u24 24) u88 88),(R Z1869 u108 108),(R Z1869 u108 108)⟩,(R u60 (R u44 Z3055 44) 60)⟩,⟨⟨(R u14 Z256 14),Z5246,(R u14 Z256 14),(R u14 Z256 14)⟩,⟨Z1323,Z5775,Z1323,Z1323⟩,⟨(R (R Z2133 u97 97) u121 121),Z7618,(R (R Z2133 u97 97) u121 121),(R (R Z2133 u97 97) u121 121)⟩,Z3395⟩,⟨⟨(R u14 Z476 14),Z5381,(R u14 Z476 14),(R u14 Z476 14)⟩,⟨(R u76 Z1456 76),(R (R Z6354 u24 24) u88 88),(R u76 Z1456 76),(R u76 Z1456 76)⟩,⟨(R u45 Z2331 45),(R Z7758 u64 64),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3620⟩,⟨⟨(R u80 (R u76 Z822 76) 80),Z5532,(R u80 (R u76 Z822 76) 80),(R u80 (R u76 Z822 76) 80)⟩,⟨(R u80 Z1642 80),Z6857,(R u80 Z1642 80),(R u80 Z1642 80)⟩,Z2734,(R (R Z4339 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4861,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1121 u24 24),(R (R Z5682 u39 39) u103 103),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1950,(R (R Z7334 u24 24) u88 88),Z1950,Z1950⟩,(R u126 (R Z3206 u125 125) 126)⟩,⟨⟨(R Z295 u78 78),(R (R Z5269 u39 39) u103 103),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1354,Z5810,Z1354,Z1354⟩,⟨Z2189,(R (R (R Z7651 u24 24) u64 64) u88 88),Z2189,Z2189⟩,Z3458⟩,⟨⟨(R Z534 u12 12),Z5411,(R Z534 u12 12),(R Z534 u12 12)⟩,⟨(R u93 Z1490 93),(R (R (R Z6490 u24 24) u64 64) u88 88),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2395 45),(R Z7839 u64 64),(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3725⟩,⟨⟨Z921,(R (R Z5560 u39 39) u103 103),Z921,Z921⟩,⟨Z1753,(R (R Z6947 u24 24) u88 88),Z1753,Z1753⟩,(R u115 Z2820 115),(R (R Z4557 u39 39) u103 103)⟩⟩,⟨⟨⟨Z139,Z4889,Z139,Z139⟩,⟨Z1167,Z5716,Z1167,Z1167⟩,⟨Z2030,(R (R Z7502 u24 24) u88 88),Z2030,Z2030⟩,(R u126 Z3293 126)⟩,⟨⟨Z343,Z5293,Z343,Z343⟩,⟨Z1383,Z5846,Z1383,Z1383⟩,⟨(R u44 Z2243 44),(R (R (R Z7677 u24 24) u64 64) u88 88),(R u44 Z2243 44),(R u44 Z2243 44)⟩,Z3506⟩,⟨⟨Z557,Z5457,Z557,Z557⟩,⟨(R u93 Z1531 93),(R (R Z6736 u24 24) u88 88),(R u93 Z1531 93),(R u93 Z1531 93)⟩,(R (R u49 Z2505 49) u51 51),Z3773⟩,⟨⟨Z970,(R (R Z5590 u39 39) u103 103),Z970,Z970⟩,⟨Z1819,Z6992,Z1819,Z1819⟩,Z2874,Z4719⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4792,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1018,(R (R Z5628 u39 39) u103 103),Z1018,Z1018⟩,⟨Z1847,(R (R (R Z7117 u24 24) u64 64) u88 88),Z1847,Z1847⟩,(R u60 Z3003 60)⟩,⟨⟨Z194,Z5225,Z194,Z194⟩,⟨(R u29 Z1267 29),(R (R Z5753 u39 39) u103 103),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z2074,(R (R (R Z7577 u24 24) u64 64) u88 88),Z2074,Z2074⟩,Z3335⟩,⟨⟨(R u80 Z394 80),Z5356,(R u80 Z394 80),(R u80 Z394 80)⟩,⟨(R u60 Z1426 60),(R (R Z6122 u24 24) u88 88),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u109 Z2314 109),Z7730,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3589⟩,⟨⟨(R (R Z745 u13 13) u16 16),Z5498,(R (R Z745 u13 13) u16 16),(R (R Z745 u13 13) u16 16)⟩,⟨(R u93 Z1593 93),(R (R Z6827 u24 24) u88 88),(R u93 Z1593 93),(R u93 Z1593 93)⟩,(R u60 Z2643 60),Z3882⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4837,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u93 Z1076 93),Z5662,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R (R (R Z1920 u97 97) u103 103) u117 117),Z7249,(R (R (R Z1920 u97 97) u103 103) u117 117),(R (R (R Z1920 u97 97) u103 103) u117 117)⟩,(R u60 (R u44 Z3066 44) 60)⟩,⟨⟨Z263,(R (R Z5250 u39 39) u103 103),Z263,Z263⟩,⟨Z1330,(R (R Z5789 u39 39) u103 103),Z1330,Z1330⟩,⟨(R u44 Z2151 44),(R (R Z7634 u24 24) u88 88),(R u44 Z2151 44),(R u44 Z2151 44)⟩,Z3413⟩,⟨⟨(R u76 Z488 76),Z5389,(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R u29 Z1470 29),Z6426,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 (R u14 Z2338 14) 45),Z7774,(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,Z3641⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5537,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6861,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u126 Z2774 126),Z4401⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4867,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1139,Z5689,Z1139,Z1139⟩,⟨Z1962,(R (R Z7341 u24 24) u88 88),Z1962,Z1962⟩,Z3211⟩,⟨⟨(R Z299 u78 78),Z5276,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1358,(R (R Z5819 u39 39) u103 103),Z1358,Z1358⟩,⟨Z2209,(R (R Z7658 u24 24) u88 88),Z2209,Z2209⟩,Z3464⟩,⟨⟨(R u76 Z539 76),Z5425,(R u76 Z539 76),(R u76 Z539 76)⟩,⟨(R u93 Z1496 93),Z6502,(R u93 Z1496 93),(R u93 Z1496 93)⟩,(R u109 Z2412 109),Z3733⟩,⟨⟨(R (R Z931 u81 81) u114 114),Z5566,(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,⟨(R (R Z1761 u97 97) u114 114),(R (R Z6971 u24 24) u88 88),(R (R Z1761 u97 97) u114 114),(R (R Z1761 u97 97) u114 114)⟩,Z2840,(R (R Z4591 u39 39) u103 103)⟩⟩,⟨⟨⟨(R Z162 u12 12),Z5197,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R Z1172 u24 24),Z5720,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z2044,(R (R Z7507 u24 24) u88 88),Z2044,Z2044⟩,Z3300⟩,⟨⟨(R Z350 u103 103),Z5299,(R Z350 u103 103),(R Z350 u103 103)⟩,⟨Z1401,Z5859,Z1401,Z1401⟩,⟨(R u60 (R u44 Z2248 44) 60),(R (R Z7682 u24 24) u88 88),(R u60 (R u44 Z2248 44) 60),(R u60 (R u44 Z2248 44) 60)⟩,Z3528⟩,⟨⟨(R u76 Z594 76),(R (R Z5465 u39 39) u103 103),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u29 Z1554 29),Z6769,(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R u49 Z2529 49),Z3823⟩,⟨⟨(R Z983 u81 81),(R (R Z5600 u39 39) u103 103),(R Z983 u81 81),(R Z983 u81 81)⟩,⟨(R u44 Z1823 44),(R Z7008 u64 64),(R u44 Z1823 44),(R u44 Z1823 44)⟩,Z2883,Z4773⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4803,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1031,Z5638,Z1031,Z1031⟩,⟨Z1854,Z7146,Z1854,Z1854⟩,Z3018⟩,⟨⟨(R u65 Z227 65),Z5230,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u93 Z1292 93),Z5760,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R Z2079 u103 103),Z7582,(R Z2079 u103 103),(R Z2079 u103 103)⟩,Z3351⟩,⟨⟨(R u1 Z420 1),Z5366,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1441,Z6190,Z1441,Z1441⟩,⟨(R u109 Z2319 109),Z7736,(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3596⟩,⟨⟨(R Z750 u13 13),Z5515,(R Z750 u13 13),(R Z750 u13 13)⟩,⟨Z1606,Z6840,Z1606,Z1606⟩,(R u60 Z2648 60),Z3983⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4844,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1101,Z5668,Z1101,Z1101⟩,⟨Z1937,(R Z7271 u64 64),Z1937,Z1937⟩,(R (R u60 Z3074 60) u64 64)⟩,⟨⟨Z276,Z5254,Z276,Z276⟩,⟨Z1337,(R (R Z5795 u39 39) u103 103),Z1337,Z1337⟩,⟨Z2170,(R (R Z7639 u24 24) u88 88),Z2170,Z2170⟩,Z3425⟩,⟨⟨(R u76 Z501 76),(R (R Z5393 u39 39) u103 103),(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R u29 Z1477 29),(R (R Z6458 u24 24) u88 88),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2360 109),(R Z7796 u64 64),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3649⟩,⟨⟨Z896,Z5545,Z896,Z896⟩,⟨Z1712,(R Z6873 u64 64),Z1712,Z1712⟩,(R (R Z2783 u114 114) u117 117),Z4447⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4872,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1144 u88 88),Z5698,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1968,Z7364,Z1968,Z1968⟩,Z3237⟩,⟨⟨Z306,Z5280,Z306,Z306⟩,⟨Z1368,(R (R Z5827 u39 39) u103 103),Z1368,Z1368⟩,⟨Z2232,(R (R Z7663 u24 24) u88 88),Z2232,Z2232⟩,Z3489⟩,⟨⟨(R u76 Z544 76),(R (R Z5435 u39 39) u103 103),(R u76 Z544 76),(R u76 Z544 76)⟩,⟨(R u29 Z1502 29),Z6546,(R u29 Z1502 29),(R u29 Z1502 29)⟩,Z2435,Z3756⟩,⟨⟨Z936,Z5572,Z936,Z936⟩,⟨(R Z1787 u39 39),(R (R Z6977 u24 24) u88 88),(R Z1787 u39 39),(R Z1787 u39 39)⟩,Z2852,(R (R Z4623 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u76 Z172 76),Z5201,(R u76 Z172 76),(R u76 Z172 76)⟩,⟨Z1193,(R (R Z5727 u39 39) u103 103),Z1193,Z1193⟩,⟨Z2048,Z7512,Z2048,Z2048⟩,Z3310⟩,⟨⟨Z354,Z5309,Z354,Z354⟩,⟨Z1409,Z5986,Z1409,Z1409⟩,⟨(R u60 (R u44 Z2256 44) 60),Z7689,(R u60 (R u44 Z2256 44) 60),(R u60 (R u44 Z2256 44) 60)⟩,Z3536⟩,⟨⟨(R u80 (R u76 Z603 76) 80),Z5475,(R u80 (R u76 Z603 76) 80),(R u80 (R u76 Z603 76) 80)⟩,⟨(R u29 Z1564 29),Z6801,(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R u115 (R u113 Z2602 113) 115),Z3829⟩,⟨⟨Z993,Z5607,Z993,Z993⟩,⟨(R u44 Z1827 44),(R Z7015 u64 64),(R u44 Z1827 44),(R u44 Z1827 44)⟩,(R Z2890 u88 88),Z4777⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z4784,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1004,(R (R Z5617 u39 39) u103 103),Z1004,Z1004⟩,⟨(R u44 Z1833 44),(R (R Z7107 u24 24) u88 88),(R u44 Z1833 44),(R u44 Z1833 44)⟩,Z2946⟩,⟨⟨(R u76 Z181 76),(R (R Z5214 u39 39) u103 103),(R u76 Z181 76),(R u76 Z181 76)⟩,⟨(R Z1199 u88 88),Z5734,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2067,Z7555,Z2067,Z2067⟩,Z3321⟩,⟨⟨(R (R Z377 u16 16) u24 24),(R (R Z5332 u39 39) u103 103),(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨Z1414,(R (R Z6054 u24 24) u88 88),Z1414,Z1414⟩,⟨(R u45 Z2300 45),Z7706,(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3563⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z5483 u39 39) u103 103),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1569 29),(R (R Z6818 u24 24) u88 88),(R u29 Z1569 29),(R u29 Z1569 29)⟩,(R u115 (R u113 Z2613 113) 115),Z3860⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4816,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1040 u88 88),Z5649,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R Z1865 u108 108),Z7221,(R Z1865 u108 108),(R Z1865 u108 108)⟩,(R u115 Z3045 115)⟩,⟨⟨Z247,Z5241,Z247,Z247⟩,⟨Z1315,(R (R Z5767 u39 39) u103 103),Z1315,Z1315⟩,⟨(R u109 Z2110 109),Z7607,(R u109 Z2110 109),(R u109 Z2110 109)⟩,Z3385⟩,⟨⟨Z459,Z5376,Z459,Z459⟩,⟨Z1450,Z6258,Z1450,Z1450⟩,⟨(R (R u109 Z2328 109) u125 125),Z7746,(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩,Z3617⟩,⟨⟨(R u80 (R u76 Z810 76) 80),Z5526,(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),Z6848,(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,Z2673,(R (R Z4223 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4858,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1117 u24 24),Z5675,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1947,Z7321,Z1947,Z1947⟩,(R u126 Z3197 126)⟩,⟨⟨Z289,Z5263,Z289,Z289⟩,⟨Z1348,Z5803,Z1348,Z1348⟩,⟨(R Z2185 u108 108),(R (R Z7644 u24 24) u88 88),(R Z2185 u108 108),(R Z2185 u108 108)⟩,Z3454⟩,⟨⟨Z525,Z5403,Z525,Z525⟩,⟨(R u93 Z1486 93),(R (R Z6482 u24 24) u88 88),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2385 45),(R Z7807 u64 64),(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3689⟩,⟨⟨Z907,Z5553,Z907,Z907⟩,⟨Z1737,Z6899,Z1737,Z1737⟩,Z2802,(R (R Z4521 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4882 u39 39) u103 103),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1160,Z5710,Z1160,Z1160⟩,⟨Z1974,Z7496,Z1974,Z1974⟩,(R Z3261 u125 125)⟩,⟨⟨Z329,(R (R Z5288 u39 39) u103 103),Z329,Z329⟩,⟨Z1380,Z5839,Z1380,Z1380⟩,⟨(R Z2239 u108 108),(R (R Z7674 u24 24) u88 88),(R Z2239 u108 108),(R Z2239 u108 108)⟩,Z3500⟩,⟨⟨Z551,Z5449,Z551,Z551⟩,⟨(R u93 Z1527 93),Z6723,(R u93 Z1527 93),(R u93 Z1527 93)⟩,(R u80 Z2481 80),Z3763⟩,⟨⟨(R Z962 u51 51),Z5587,(R Z962 u51 51),(R Z962 u51 51)⟩,⟨(R u115 Z1801 115),Z6984,(R u115 Z1801 115),(R u115 Z1801 115)⟩,(R (R Z2866 u24 24) u64 64),(R (R Z4635 u39 39) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4789,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1011 u24 24),(R (R Z5625 u39 39) u103 103),(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨Z1837,(R (R Z7113 u24 24) u88 88),Z1837,Z1837⟩,(R (R (R Z2996 u114 114) u121 121) u124 124)⟩,⟨⟨Z186,Z5218,Z186,Z186⟩,⟨(R u29 Z1260 29),Z5742,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z2071,(R (R Z7570 u24 24) u88 88),Z2071,Z2071⟩,Z3328⟩,⟨⟨(R u80 Z381 80),(R (R Z5344 u39 39) u103 103),(R u80 Z381 80),(R u80 Z381 80)⟩,⟨(R u60 Z1420 60),Z6078,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u45 Z2307 45),Z7720,(R u45 Z2307 45),(R u45 Z2307 45)⟩,Z3572⟩,⟨⟨(R (R u14 (R Z695 u13 13) 14) u16 16),Z5489,(R (R u14 (R Z695 u13 13) 14) u16 16),(R (R u14 (R Z695 u13 13) 14) u16 16)⟩,⟨(R u93 Z1590 93),(R (R Z6823 u24 24) u88 88),(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R u115 (R u113 Z2617 113) 115),Z3875⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4828,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u29 Z1050 29),Z5656,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨(R Z1870 u108 108),(R (R (R Z7237 u24 24) u64 64) u88 88),(R Z1870 u108 108),(R Z1870 u108 108)⟩,(R u60 Z3056 60)⟩,⟨⟨(R u14 Z258 14),Z5247,(R u14 Z258 14),(R u14 Z258 14)⟩,⟨Z1327,Z5779,Z1327,Z1327⟩,⟨Z2136,Z7621,Z2136,Z2136⟩,Z3397⟩,⟨⟨(R u14 Z477 14),(R (R Z5382 u39 39) u103 103),(R u14 Z477 14),(R u14 Z477 14)⟩,⟨(R Z1461 u124 124),(R (R Z6402 u24 24) u88 88),(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨(R u45 (R u14 Z2333 14) 45),(R Z7768 u64 64),(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,Z3632⟩,⟨⟨(R u80 (R Z827 u78 78) 80),(R (R Z5534 u39 39) u103 103),(R u80 (R Z827 u78 78) 80),(R u80 (R Z827 u78 78) 80)⟩,⟨(R u80 Z1648 80),Z6858,(R u80 Z1648 80),(R u80 Z1648 80)⟩,Z2750,Z4349⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4862,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1127,(R (R Z5683 u39 39) u103 103),Z1127,Z1127⟩,⟨Z1951,(R (R Z7335 u24 24) u88 88),Z1951,Z1951⟩,(R u126 (R Z3207 u125 125) 126)⟩,⟨⟨Z296,Z5271,Z296,Z296⟩,⟨Z1355,Z5813,Z1355,Z1355⟩,⟨(R u44 Z2197 44),(R (R Z7652 u24 24) u88 88),(R u44 Z2197 44),(R u44 Z2197 44)⟩,Z3460⟩,⟨⟨(R Z535 u12 12),Z5414,(R Z535 u12 12),(R Z535 u12 12)⟩,⟨(R u93 Z1491 93),(R (R (R Z6491 u24 24) u64 64) u88 88),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2398 45),Z7840,(R u45 Z2398 45),(R u45 Z2398 45)⟩,Z3726⟩,⟨⟨Z923,(R (R Z5561 u39 39) u103 103),Z923,Z923⟩,⟨Z1756,(R Z6958 u64 64),Z1756,Z1756⟩,Z2822,(R (R Z4559 u39 39) u103 103)⟩⟩,⟨⟨⟨Z141,Z4897,Z141,Z141⟩,⟨(R Z1169 u24 24),(R (R Z5717 u39 39) u103 103),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z2041,(R (R Z7503 u24 24) u88 88),Z2041,Z2041⟩,(R u126 Z3294 126)⟩,⟨⟨Z347,Z5294,Z347,Z347⟩,⟨Z1384,Z5849,Z1384,Z1384⟩,⟨(R u44 Z2244 44),(R (R Z7678 u24 24) u88 88),(R u44 Z2244 44),(R u44 Z2244 44)⟩,Z3512⟩,⟨⟨Z558,Z5458,Z558,Z558⟩,⟨(R u126 (R u93 Z1533 93) 126),Z6740,(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,(R u49 Z2525 49),Z3774⟩,⟨⟨(R u115 Z971 115),Z5592,(R u115 Z971 115),(R u115 Z971 115)⟩,⟨(R u44 Z1820 44),Z6993,(R u44 Z1820 44),(R u44 Z1820 44)⟩,Z2877,Z4768⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4794,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1025,(R (R Z5631 u39 39) u103 103),Z1025,Z1025⟩,⟨Z1848,Z7118,Z1848,Z1848⟩,(R u60 Z3005 60)⟩,⟨⟨(R u1 Z195 1),(R (R Z5227 u39 39) u103 103),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1278,Z5754,Z1278,Z1278⟩,⟨Z2075,Z7578,Z2075,Z2075⟩,Z3337⟩,⟨⟨(R u80 Z397 80),Z5358,(R u80 Z397 80),(R u80 Z397 80)⟩,⟨(R u60 Z1428 60),Z6126,(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u109 Z2315 109),(R Z7732 u64 64),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3591⟩,⟨⟨(R (R Z746 u13 13) u16 16),Z5499,(R (R Z746 u13 13) u16 16),(R (R Z746 u13 13) u16 16)⟩,⟨(R u93 Z1594 93),(R (R (R Z6828 u24 24) u64 64) u88 88),(R u93 Z1594 93),(R u93 Z1594 93)⟩,Z2644,Z3883⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4841 u39 39) u103 103),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u93 Z1082 93),Z5663,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1924,Z7259,Z1924,Z1924⟩,(R u60 Z3067 60)⟩,⟨⟨(R u14 Z264 14),Z5251,(R u14 Z264 14),(R u14 Z264 14)⟩,⟨Z1332,(R (R Z5790 u39 39) u103 103),Z1332,Z1332⟩,⟨(R u44 Z2152 44),(R (R Z7635 u24 24) u88 88),(R u44 Z2152 44),(R u44 Z2152 44)⟩,Z3417⟩,⟨⟨(R u76 Z489 76),(R (R Z5390 u39 39) u103 103),(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R u29 Z1473 29),(R (R Z6450 u24 24) u88 88),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2356 109),(R Z7775 u64 64),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3642⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5541,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6862 u64 64),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u126 Z2775 126),Z4423⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4868 u39 39) u103 103),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1140,Z5692,Z1140,Z1140⟩,⟨Z1963,(R (R (R Z7342 u24 24) u64 64) u88 88),Z1963,Z1963⟩,(R Z3233 u64 64)⟩,⟨⟨Z300,(R (R Z5277 u39 39) u103 103),Z300,Z300⟩,⟨Z1359,(R (R Z5822 u39 39) u103 103),Z1359,Z1359⟩,⟨Z2229,(R (R (R Z7659 u24 24) u64 64) u88 88),Z2229,Z2229⟩,Z3465⟩,⟨⟨(R u76 Z541 76),Z5426,(R u76 Z541 76),(R u76 Z541 76)⟩,⟨(R (R u93 Z1499 93) u125 125),Z6510,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,(R u109 Z2420 109),Z3735⟩,⟨⟨(R (R Z932 u81 81) u114 114),Z5567,(R (R Z932 u81 81) u114 114),(R (R Z932 u81 81) u114 114)⟩,⟨(R (R Z1762 u97 97) u114 114),(R (R Z6972 u24 24) u88 88),(R (R Z1762 u97 97) u114 114),(R (R Z1762 u97 97) u114 114)⟩,Z2841,Z4603⟩⟩,⟨⟨⟨(R Z163 u12 12),Z5198,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R Z1173 u24 24),Z5724,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z2045,(R (R Z7509 u24 24) u88 88),Z2045,Z2045⟩,(R u126 Z3304 126)⟩,⟨⟨(R Z351 u103 103),Z5302,(R Z351 u103 103),(R Z351 u103 103)⟩,⟨Z1404,Z5865,Z1404,Z1404⟩,⟨(R u60 (R u44 Z2250 44) 60),(R (R (R Z7684 u24 24) u64 64) u88 88),(R u60 (R u44 Z2250 44) 60),(R u60 (R u44 Z2250 44) 60)⟩,Z3531⟩,⟨⟨(R u80 (R u76 Z596 76) 80),Z5468,(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨(R u29 Z1555 29),Z6773,(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R u49 Z2530 49),Z3825⟩,⟨⟨Z989,Z5601,Z989,Z989⟩,⟨Z1824,Z7010,Z1824,Z1824⟩,Z2887,Z4774⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R Z4805 u39 39) u103 103),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1035,Z5639,Z1035,Z1035⟩,⟨Z1856,Z7150,Z1856,Z1856⟩,(R Z3025 u51 51)⟩,⟨⟨(R u65 Z232 65),Z5234,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R (R Z1304 u81 81) u121 121),(R (R Z5761 u39 39) u103 103),(R (R Z1304 u81 81) u121 121),(R (R Z1304 u81 81) u121 121)⟩,⟨(R Z2080 u103 103),Z7583,(R Z2080 u103 103),(R Z2080 u103 103)⟩,Z3352⟩,⟨⟨(R u65 Z440 65),Z5368,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u76 Z1442 76),(R Z6231 u64 64),(R u76 Z1442 76),(R u76 Z1442 76)⟩,⟨(R u109 Z2321 109),(R Z7740 u64 64),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3613⟩,⟨⟨(R u80 Z755 80),Z5516,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R (R Z1627 u16 16) u24 24),Z6842,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,(R Z2651 u51 51),(R (R Z4019 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4848,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1102,Z5671,Z1102,Z1102⟩,⟨Z1940,(R Z7282 u64 64),Z1940,Z1940⟩,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨Z277,Z5257,Z277,Z277⟩,⟨Z1341,Z5796,Z1341,Z1341⟩,⟨Z2179,(R (R Z7640 u24 24) u88 88),Z2179,Z2179⟩,Z3427⟩,⟨⟨Z505,(R (R Z5396 u39 39) u103 103),Z505,Z505⟩,⟨(R u29 Z1481 29),(R (R Z6462 u24 24) u88 88),(R u29 Z1481 29),(R u29 Z1481 29)⟩,⟨(R u126 (R u109 Z2361 109) 126),Z7803,(R u126 (R u109 Z2361 109) 126),(R u126 (R u109 Z2361 109) 126)⟩,Z3651⟩,⟨⟨Z898,Z5546,Z898,Z898⟩,⟨Z1723,Z6875,Z1723,Z1723⟩,Z2787,Z4467⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4876 u39 39) u103 103),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1145 u88 88),Z5701,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1969,(R Z7369 u64 64),Z1969,Z1969⟩,Z3242⟩,⟨⟨Z308,Z5284,Z308,Z308⟩,⟨Z1369,(R (R Z5828 u39 39) u103 103),Z1369,Z1369⟩,⟨Z2233,(R (R Z7664 u24 24) u88 88),Z2233,Z2233⟩,Z3493⟩,⟨⟨(R u76 Z545 76),Z5438,(R u76 Z545 76),(R u76 Z545 76)⟩,⟨(R u29 (R u14 Z1503 14) 29),(R Z6567 u64 64),(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,(R (R Z2459 u16 16) u64 64),Z3758⟩,⟨⟨Z941,Z5573,Z941,Z941⟩,⟨(R (R Z1788 u39 39) u51 51),(R (R Z6979 u24 24) u88 88),(R (R Z1788 u39 39) u51 51),(R (R Z1788 u39 39) u51 51)⟩,(R Z2861 u64 64),(R (R Z4625 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u76 Z175 76),Z5202,(R u76 Z175 76),(R u76 Z175 76)⟩,⟨(R Z1195 u88 88),(R (R Z5728 u39 39) u103 103),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2049,Z7520,Z2049,Z2049⟩,(R Z3315 u124 124)⟩,⟨⟨Z357,Z5315,Z357,Z357⟩,⟨Z1410,Z5994,Z1410,Z1410⟩,⟨(R u60 (R u44 Z2259 44) 60),Z7695,(R u60 (R u44 Z2259 44) 60),(R u60 (R u44 Z2259 44) 60)⟩,Z3538⟩,⟨⟨(R u80 (R u76 Z608 76) 80),Z5476,(R u80 (R u76 Z608 76) 80),(R u80 (R u76 Z608 76) 80)⟩,⟨(R u29 Z1565 29),(R Z6805 u64 64),(R u29 Z1565 29),(R u29 Z1565 29)⟩,(R u115 (R u113 Z2603 113) 115),Z3830⟩,⟨⟨Z997,Z5608,Z997,Z997⟩,⟨Z1828,(R Z7026 u64 64),Z1828,Z1828⟩,(R Z2891 u88 88),Z4778⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28928 ok28928)
