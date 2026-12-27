import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1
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
private def s39437 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3473729) (lf 11811880980) (lf 57349)) (node (lf 130303739125901) (lf 139646432993344) (lf 130303739125901) (lf 130303739125901)) (node (lf 15101206673) (lf 9371765739143089799212) (lf 15101206673) (lf 15101206673)) (node (lf 140203773452463) (lf 129752774836246) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 5033271307) (lf 3244397) (lf 8560226090190170095654) (lf 5033271307)) (node (lf 12282405043) (lf 8855148803294062952464) (lf 12282405043) (lf 12282405043)) (node (lf 66526426865737) (lf 9150666020136072118318) (lf 66526426865737) (lf 66526426865737)) (node (lf 136905641074869) (lf 17181925552) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 3556941843) (lf 1008913528579162128) (lf 9076861042636729712710) (lf 3556941843)) (node (lf 12685050028) (lf 9371954874934276915216) (lf 12685050028) (lf 12685050028)) (node (lf 1990891) (lf 1117015860944044096) (lf 1990891) (lf 1990891)) (node (lf 2056435) (lf 1130534364192292972) (lf 2056435) (lf 2056435))) (node (node (lf 56628003282983) (lf 810743593928343587) (lf 56628003282983) (lf 56628003282983)) (node (lf 57729796874309) (lf 9371909846634584522782) (lf 57729796874309) (lf 57729796874309)) (node (lf 132506789404873) (lf 138005084798984) (lf 132506789404873) (lf 132506789404873)) (node (lf 3490065) (lf 1098992666072973320) (lf 3490065) (lf 3490065)))) (node (node (node (lf 1204363) (lf 3408201) (lf 17181310998) (lf 1204363)) (node (lf 1433647) (lf 1117002671837872200) (lf 1433647) (lf 1433647)) (node (lf 16309182611) (lf 8855392013067104190508) (lf 16309182611) (lf 16309182611)) (node (lf 132507192107185) (lf 1130531060825522212) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 95117487743109) (lf 3342709) (lf 1107993272284790852) (lf 95117487743109)) (node (lf 12685058213) (lf 9371720687753653223440) (lf 12685058213) (lf 12685058213)) (node (lf 2056403) (lf 7896161325630509187124) (lf 2056403) (lf 2056403)) (node (lf 69826975260727) (lf 140750642962500) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 1302683) (lf 954852741804097566) (lf 1108013059601662040) (lf 1302683)) (node (lf 680003) (lf 7895981169550786134046) (lf 680003) (lf 680003)) (node (lf 107598678076773038304034852) (lf 9372062992111659581512) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 9445881521099734106334) (lf 76971719622664) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 8486285992611741450374) (lf 954862087988478004) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 114362699792580) (lf 9150395800859894513704) (lf 114362699792580) (lf 114362699792580)) (node (lf 9150666052578913616040) (lf 1062934733606715404) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3359007) (lf 96766418665484) (lf 3359007) (lf 3359007)))) (node (node (node (lf 13221601413) (lf 3539287) (lf 1044931881579905060) (lf 13221601413)) (node (lf 96218744414351) (lf 1144030862041055267) (lf 96218744414351) (lf 96218744414351)) (node (lf 134154714497220) (lf 8855247898978539700270) (lf 134154714497220) (lf 134154714497220)) (node (lf 9445818464107210014896) (lf 91269867700262) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 96217938927759) (lf 3416479) (lf 127555160834136) (lf 96217938927759)) (node (lf 16577388711) (lf 9150395787665754980368) (lf 16577388711) (lf 16577388711)) (node (lf 1827031) (lf 1008906378532094006) (lf 1827031) (lf 1827031)) (node (lf 135805995245751) (lf 114359611883600) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 1335331) (lf 92369916002344) (lf 1335331) (lf 1335331)) (node (lf 15369674949) (lf 7822230222052832739358) (lf 15369674949) (lf 15369674949)) (node (lf 7047274535) (lf 9372062999808240975958) (lf 7047274535) (lf 7047274535)) (node (lf 3187075) (lf 1098968476816801800) (lf 3187075) (lf 3187075))) (node (node (lf 128104984289447) (lf 100066497396790) (lf 128104984289447) (lf 128104984289447)) (node (lf 129757137731724) (lf 9371846801737359360040) (lf 129757137731724) (lf 129757137731724)) (node (lf 13429734148749317144620) (lf 1130533258372415502) (lf 13429734148749317144620) (lf 13429734148749317144620)) (node (lf 3309863) (lf 9076861010750892507148) (lf 3309863) (lf 3309863)))) (node (node (node (lf 13355835527) (lf 3514795) (lf 140748494929956) (lf 13355835527)) (node (lf 132503030833321) (lf 1080987068958376032) (lf 132503030833321) (lf 132503030833321)) (node (lf 103367511432038389123694614) (lf 8265042160611307880494) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 66528306159701) (lf 138001998282822) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 9731956877) (lf 774708755769425936) (lf 891820484265033796) (lf 9731956877)) (node (lf 1548467) (lf 7822320286348798918672) (lf 1548467) (lf 1548467)) (node (lf 1153045214564942032) (lf 954873077803057216) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 1693419988264583272) (lf 134150821412952) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 88255274414891845003001860) (lf 810742501865848876) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 15503909063) (lf 1116979577060065310) (lf 15503909063) (lf 15503909063)) (node (lf 15503777959) (lf 11812429832) (lf 15503777959) (lf 15503777959)) (node (lf 3178761) (lf 129754184122376) (lf 3178761) (lf 3178761))) (node (node (lf 15772000427) (lf 116553870237760) (lf 15772000427) (lf 15772000427)) (node (lf 53331750363153) (lf 8264925065921484406828) (lf 53331750363153) (lf 53331750363153)) (node (lf 69826438291503) (lf 138004279394324) (lf 69826438291503) (lf 69826438291503)) (node (lf 3277107) (lf 1153012773601722382) (lf 3277107) (lf 3277107))))) (node (node (node (node (lf 548871) (lf 3178821) (lf 96768029392918) (lf 548871)) (node (lf 103915728511117) (lf 954873085252239432) (lf 103915728511117) (lf 103915728511117)) (node (lf 14027399313) (lf 1008900880973955116) (lf 14027399313) (lf 14027399313)) (node (lf 1974385) (lf 17181925398) (lf 1974385) (lf 1974385))) (node (node (lf 11476787339) (lf 3211631) (lf 9003056034351061729318) (lf 11476787339)) (node (lf 16308953267) (lf 756683906530738192) (lf 16308953267) (lf 16308953267)) (node (lf 12691900403601495457864) (lf 900818886352961588) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 1117027414004367540) (lf 1130517868833275972) (lf 1117027414004367540) (lf 1117027414004367540))) (node (node (lf 5704687637) (lf 1116971880478695440) (lf 1098992666073038928) (lf 5704687637)) (node (lf 12819226783) (lf 756691603112132638) (lf 12819226783) (lf 12819226783)) (node (lf 8929278100447367282850) (lf 1144050653250650176) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3113076) (lf 140753327317100) (lf 3113076) (lf 3113076))) (node (node (lf 56628540203047) (lf 954858784151683107) (lf 56628540203047) (lf 56628540203047)) (node (lf 57729259970569) (lf 9150666011339979096094) (lf 57729259970569) (lf 57729259970569)) (node (lf 132506789388457) (lf 17181925384) (lf 132506789388457) (lf 132506789388457)) (node (lf 3277077) (lf 134148203937800) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1089541) (lf 3195211) (lf 1108015258624950294) (lf 1089541)) (node (lf 1360112928808026126) (lf 963886879429279828) (lf 1360112928808026126) (lf 1360112928808026126)) (node (lf 64327135158293) (lf 8855401020266358947884) (lf 64327135158293) (lf 64327135158293)) (node (lf 141303419363505) (lf 1130534359360454692) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 774698310208405636) (lf 3309943) (lf 1044943977013116998) (lf 774698310208405636)) (node (lf 1499191) (lf 7895990169053459496976) (lf 1499191) (lf 1499191)) (node (lf 1843421) (lf 9371900851529957670964) (lf 1843421) (lf 1843421)) (node (lf 65427854778423) (lf 108862053744710) (lf 65427854778423) (lf 65427854778423))) (node (node (lf 2326540) (lf 1008895937332641822) (lf 140753863868504) (lf 2326540)) (node (lf 1613893) (lf 9371720695450234617886) (lf 1613893) (lf 1613893)) (node (lf 15638241445) (lf 9371909876321398472788) (lf 15638241445) (lf 15638241445)) (node (lf 9408965512754617893054) (lf 140747017928712) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 22542605918217) (lf 963869287243235380) (lf 22542605918217) (lf 22542605918217)) (node (lf 1486246156182241290) (lf 9150404808059149271080) (lf 1486246156182241290) (lf 1486246156182241290)) (node (lf 7315742763) (lf 85221680775182) (lf 7315742763) (lf 7315742763)) (node (lf 3490079) (lf 792724803277864972) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1006706695) (lf 3293529) (lf 1107982276363206692) (lf 1006706695)) (node (lf 8781505959783715651750) (lf 1008923970718318659) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 65426915254355) (lf 7822239238048180518958) (lf 65426915254355) (lf 65426915254355)) (node (lf 9445818463007429755056) (lf 1062940781927301158) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 11745222795) (lf 3539325) (lf 17181311064) (lf 11745222795)) (node (lf 16711606453) (lf 7822239221555506102288) (lf 16711606453) (lf 16711606453)) (node (lf 1826975) (lf 7896107283534492270646) (lf 1826975) (lf 1826975)) (node (lf 9372063017957968363734) (lf 1062963871671484496) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 417827) (lf 954870334661230632) (lf 417827) (lf 417827)) (node (lf 1630279) (lf 9150395795362336374814) (lf 1630279) (lf 1630279)) (node (lf 7986798663) (lf 9372063014101892137072) (lf 7986798663) (lf 7986798663)) (node (lf 3260675) (lf 891803990382395400) (lf 3260675) (lf 3260675))) (node (node (lf 15637749925) (lf 963870381587324982) (lf 15637749925) (lf 15637749925)) (node (lf 14027382927) (lf 8265105207707556298792) (lf 14027382927) (lf 14027382927)) (node (lf 16175177957) (lf 1130537656418992142) (lf 16175177957) (lf 16175177957)) (node (lf 3457321) (lf 747675606019391502) (lf 3457321) (lf 3457321)))) (node (node (node (lf 40134925950983) (lf 3228003) (lf 9076861023945032040484) (lf 40134925950983)) (node (lf 1080961229026328744) (lf 1144037459110920227) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 122060220809414) (lf 7896161322331974303790) (lf 122060220809414) (lf 122060220809414)) (node (lf 64329148440629) (lf 16845766744) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 14026940559) (lf 89619861864464) (lf 9076734940747651481668) (lf 14026940559)) (node (lf 1564851) (lf 9371846788543219826704) (lf 1564851) (lf 1564851)) (node (lf 827427) (lf 1117002666804314176) (lf 827427) (lf 827427)) (node (lf 141303956300021) (lf 17181925464) (lf 141303956300021) (lf 141303956300021))) (node (node (lf 125905692598437) (lf 94562496806956) (lf 125905692598437) (lf 125905692598437)) (node (lf 1646665) (lf 8265042151815214858270) (lf 1646665) (lf 1646665)) (node (lf 57731139051561) (lf 108862053597192) (lf 57731139051561) (lf 57731139051561)) (node (lf 3293449) (lf 17181310984) (lf 3293449) (lf 3293449))) (node (node (lf 8633859947400709554314) (lf 123151745286179) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1513262256791027728) (lf 810742495222071340) (lf 1513262256791027728) (lf 1513262256791027728)) (node (lf 13503584176538450182190) (lf 134150821412884) (lf 13503584176538450182190) (lf 13503584176538450182190)) (node (lf 3408183) (lf 1044931880103510030) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 1138821) (lf 3293509) (lf 936839987327189014) (lf 1138821)) (node (lf 130304812884133) (lf 1008916278633300040) (lf 130304812884133) (lf 130304812884133)) (node (lf 132505178546321) (lf 7822320301741961707564) (lf 132505178546321) (lf 132505178546321)) (node (lf 62129722695761) (lf 138000521789476) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 3020005387) (lf 3342703) (lf 1153051258119880742) (lf 3020005387)) (node (lf 29140480991253) (lf 9150341744470226436112) (lf 29140480991253) (lf 29140480991253)) (node (lf 190221820510282) (lf 1080962874132135988) (lf 190221820510282) (lf 190221820510282)) (node (lf 2023543) (lf 1130531062973005892) (lf 2023543) (lf 2023543))) (node (node (lf 30238650327047) (lf 810737553727979550) (lf 9076843033735778336848) (lf 30238650327047)) (node (lf 2621505) (lf 8855193846986918133790) (lf 2621505) (lf 2621505)) (node (lf 7047258181) (lf 9371900862525073948744) (lf 7047258181) (lf 7047258181)) (node (lf 69826975227999) (lf 1108016360619688046) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 88859811120685952352403462) (lf 98960341893155) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 57730333745161) (lf 8264916056523206393896) (lf 57730333745161) (lf 57730333745161)) (node (lf 136905372803241) (lf 738675560435449868) (lf 136905372803241) (lf 136905372803241)) (node (lf 3293463) (lf 1108013059601661960) (lf 3293463) (lf 3293463)))) (node (node (node (lf 4630585349) (lf 3211601) (lf 747687704002871332) (lf 4630585349)) (node (lf 11142328842320922066958) (lf 1008922871206674499) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 64327135043605) (lf 9150593961442522431532) (lf 64327135043605) (lf 64327135043605)) (node (lf 132507057856689) (lf 140748495478820) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 25839664226311) (lf 3424633) (lf 140750777352262) (lf 25839664226311)) (node (lf 65424633159703) (lf 9371729694952907980816) (lf 65424633159703) (lf 65424633159703)) (node (lf 8523620447) (lf 8855446060660679245876) (lf 8523620447) (lf 8523620447)) (node (lf 136905775538391) (lf 1062958374113345606) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 157236471259158) (lf 1116982328389730334) (lf 1153052362060709992) (lf 157236471259158)) (node (lf 11953940559313576148996) (lf 7822203200455068467230) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16443547845) (lf 9150666041026793046100) (lf 16443547845) (lf 16443547845)) (node (lf 141303956250849) (lf 11811340296) (lf 141303956250849) (lf 141303956250849))) (node (node (lf 1333088032240467976) (lf 1008905279020490804) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 14832771213) (lf 1008898681950699560) (lf 14832771213) (lf 14832771213)) (node (lf 16040943787) (lf 96767426281486) (lf 16040943787) (lf 16040943787)) (node (lf 3227941) (lf 96766419206156) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1543626759) (lf 3490139) (lf 936838888352776228) (lf 1543626759)) (node (lf 8781505959233624260750) (lf 1117010363385823267) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 48934106488855) (lf 954858784151830574) (lf 48934106488855) (lf 48934106488855)) (node (lf 16577896691) (lf 1098969578946330662) (lf 16577896691) (lf 16577896691))) (node (node (lf 6420178585566483398790) (lf 3473791) (lf 1071986465498316908) (lf 6420178585566483398790)) (node (lf 1482921) (lf 9371765723749927010320) (lf 1482921) (lf 1482921)) (node (lf 193520556818520) (lf 8855392018564662329398) (lf 193520556818520) (lf 193520556818520)) (node (lf 9372063017957162926262) (lf 140751448268880) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 1466531) (lf 1080956280485314600) (lf 1466531) (lf 1466531)) (node (lf 12027736542807803314182) (lf 7896026205547059920926) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 16577798375) (lf 10402037768) (lf 16577798375) (lf 16577798375)) (node (lf 3350935) (lf 1098969576328445960) (lf 3350935) (lf 3350935))) (node (node (lf 3154485291) (lf 1116992771199516707) (lf 3154485291) (lf 3154485291)) (node (lf 16040648847) (lf 9371954888128416448552) (lf 16040648847) (lf 16040648847)) (node (lf 1080994218402152620) (lf 91269867290644) (lf 1080994218402152620) (lf 1080994218402152620)) (node (lf 3309867) (lf 936826793187524622) (lf 3309867) (lf 3309867)))) (node (node (node (lf 9740205138888510980100) (lf 3539301) (lf 882802295128490022) (lf 9740205138888510980100)) (node (lf 1080961228892078224) (lf 1144050655733727352) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 53332287348821) (lf 9371900848231422787630) (lf 53332287348821) (lf 53332287348821)) (node (lf 66528306044981) (lf 138004548419692) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 14027202705) (lf 954842291477176336) (lf 1153049061109858372) (lf 14027202705)) (node (lf 1466539) (lf 9150539902853831098384) (lf 1466539) (lf 1466539)) (node (lf 1925349) (lf 1080980466318344256) (lf 1925349) (lf 1925349)) (node (lf 17249018103) (lf 1130534363923857512) (lf 17249018103) (lf 17249018103))) (node (node (lf 6641602578041397330052) (lf 954870334929666092) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 40136939708425) (lf 7896161313535881281566) (lf 40136939708425) (lf 40136939708425)) (node (lf 66527500509225) (lf 10402594824) (lf 66527500509225) (lf 66527500509225)) (node (lf 3244301) (lf 1044942872669356040) (lf 3244301) (lf 3244301))) (node (node (lf 59926403915789) (lf 131948912050211) (lf 59926403915789) (lf 59926403915789)) (node (lf 1712329) (lf 8264952087519248678956) (lf 1712329) (lf 1712329)) (node (lf 132507192058031) (lf 91269867290646) (lf 132507192058031) (lf 132507192058031)) (node (lf 3391803) (lf 8560226076996030562318) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1138823) (lf 3227975) (lf 114361021104150) (lf 1138823)) (node (lf 8707655931444491223180) (lf 1080973874818842696) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 16309199059) (lf 9150485875051465343020) (lf 16309199059) (lf 16309199059)) (node (lf 1657386792527921232) (lf 936838892849070116) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 9887652990688889487364) (lf 3482023) (lf 107763951403076) (lf 9887652990688889487364)) (node (lf 1387172460461703204) (lf 774698305040252944) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 1810587) (lf 8265042163909842763828) (lf 1810587) (lf 1810587)) (node (lf 69827109511255) (lf 1098986071620747332) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 10256777031044682629126) (lf 900809546275553310) (lf 1153051260938453072) (lf 10256777031044682629126)) (node (lf 2621505) (lf 6715389548831227346974) (lf 2621505) (lf 2621505)) (node (lf 7315693605) (lf 9150593976835685220424) (lf 7315693605) (lf 7315693605)) (node (lf 141304358953199) (lf 140754334679156) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 100617059360903) (lf 900818886352863267) (lf 100617059360903) (lf 100617059360903)) (node (lf 128106595147973) (lf 6715425583125804515368) (lf 128106595147973) (lf 128106595147973)) (node (lf 9150666052579048063144) (lf 1130512367516958732) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3440925) (lf 140753863868424) (lf 3440925) (lf 3440925)))) (node (node (node (lf 2483200005) (lf 3539285) (lf 882802294994272292) (lf 2483200005)) (node (lf 131403519221927) (lf 1117009263874179107) (lf 131403519221927) (lf 131403519221927)) (node (lf 134705007206597) (lf 9372062976718496792620) (lf 134705007206597) (lf 134705007206597)) (node (lf 141303419314353) (lf 882796796832153638) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 9961376916589078724614) (lf 3187075) (lf 1071971072335528016) (lf 9961376916589078724614)) (node (lf 12282388647) (lf 7822230214356251344912) (lf 12282388647) (lf 12282388647)) (node (lf 8523603999) (lf 9372062981116543303732) (lf 8523603999) (lf 8523603999)) (node (lf 136905775440087) (lf 1130537660177088582) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 1302673) (lf 774711505823563816) (lf 9076897092324469669996) (lf 1302673)) (node (lf 15369576645) (lf 9150368773764572102686) (lf 15369576645) (lf 15369576645)) (node (lf 1892455) (lf 9150593984532266614870) (lf 1892455) (lf 1892455)) (node (lf 141304291786976) (lf 882795691481792520) (lf 141304291786976) (lf 141304291786976))) (node (node (lf 1333122667058069512) (lf 1144013269854748707) (lf 1333122667058069512) (lf 1333122667058069512)) (node (lf 15906414733) (lf 7896107275837910876200) (lf 15906414733) (lf 15906414733)) (node (lf 7315742765) (lf 85221681332238) (lf 7315742765) (lf 7315742765)) (node (lf 3162407) (lf 1107982274752593932) (lf 3162407) (lf 3162407)))) (node (node (node (lf 4764917767) (lf 3408225) (lf 9002947946860493013028) (lf 4764917767)) (node (lf 97318524493969) (lf 1144031961552699427) (lf 97318524493969) (lf 97318524493969)) (node (lf 65426780905495) (lf 1116988373153087534) (lf 65426780905495) (lf 65426780905495)) (node (lf 16309182643) (lf 140754334040102) (lf 16309182643) (lf 16309182643))) (node (node (lf 44531361898505) (lf 116559171977283) (lf 140753461706862) (lf 44531361898505)) (node (lf 136351657132200) (lf 1008885487811166224) (lf 136351657132200) (lf 136351657132200)) (node (lf 17248821471) (lf 8855446061760190873654) (lf 17248821471) (lf 17248821471)) (node (lf 66528440393817) (lf 129752774836312) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 55528894341157) (lf 1144006675268616232) (lf 55528894341157) (lf 55528894341157)) (node (lf 15503794375) (lf 954849988058808350) (lf 15503794375) (lf 15503794375)) (node (lf 16040911047) (lf 90170355646472) (lf 16040911047) (lf 16040911047)) (node (lf 3514795) (lf 108863462883336) (lf 3514795) (lf 3514795))) (node (node (lf 7181033515) (lf 109962102112320) (lf 7181033515) (lf 7181033515)) (node (lf 130856783577230) (lf 783720897457799212) (lf 130856783577230) (lf 130856783577230)) (node (lf 69826572574823) (lf 107762541953044) (lf 69826572574823) (lf 69826572574823)) (node (lf 3457325) (lf 1107963581577740302) (lf 3457325) (lf 3457325)))) (node (node (node (lf 9740205152083120300036) (lf 3309929) (lf 1044931881714122790) (lf 9740205152083120300036)) (node (lf 7717953587) (lf 711647910256951312) (lf 7717953587) (lf 7717953587)) (node (lf 66526963769431) (lf 9371909855430677545006) (lf 66526963769431) (lf 66526963769431)) (node (lf 112434528969722038816768052) (lf 138005085290612) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 3422724115) (lf 963859940119330832) (lf 1153035867104346182) (lf 3422724115)) (node (lf 2056363) (lf 9150548910053085855760) (lf 2056363) (lf 2056363)) (node (lf 1925351) (lf 1080981565829988416) (lf 1925351) (lf 1925351)) (node (lf 16712114409) (lf 1130538761970434152) (lf 16712114409) (lf 16712114409))) (node (node (lf 8412526040113556504708) (lf 1008900885470511148) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 57730333745223) (lf 9371900839435329765406) (lf 57730333745223) (lf 57730333745223)) (node (lf 108807751456828358694338600) (lf 129752774836232) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3260687) (lf 1044943972181000200) (lf 3260687) (lf 3260687))) (node (node (lf 97318390292645) (lf 136350381572160) (lf 97318390292645) (lf 97318390292645)) (node (lf 15101206729) (lf 819749694476828716) (lf 15101206729) (lf 15101206729)) (node (lf 17114718443) (lf 138001863180310) (lf 17114718443) (lf 17114718443)) (node (lf 3350935) (lf 1153055654555844622) (lf 3350935) (lf 3350935)))))) (node (node (node (node (node (lf 90117) (lf 3506497) (lf 17181310996) (lf 90117)) (node (lf 103915728511141) (lf 954873077803057187) (lf 103915728511141) (lf 103915728511141)) (node (lf 16174948497) (lf 900814488306450476) (lf 16174948497) (lf 16174948497)) (node (lf 16040911023) (lf 138004547862550) (lf 16040911023) (lf 16040911023))) (node (node (lf 5033287691) (lf 3260781) (lf 9002947947960004640806) (lf 5033287691)) (node (lf 12148170899) (lf 9150296708473952649232) (lf 12148170899) (lf 12148170899)) (node (lf 66526963769417) (lf 9372026949020989390894) (lf 66526963769417) (lf 66526963769417)) (node (lf 134705544077493) (lf 891820488761327684) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 5704425491) (lf 1080943082922598416) (lf 1153055658313941062) (lf 5704425491)) (node (lf 12819292335) (lf 9150666003643397701648) (lf 12819292335) (lf 12819292335)) (node (lf 1925283) (lf 1144037459110920256) (lf 1925283) (lf 1925283)) (node (lf 2056427) (lf 1130537662727225452) (lf 2056427) (lf 2056427))) (node (node (lf 30239321546759) (lf 819750800632234030) (lf 30239321546759) (lf 30239321546759)) (node (lf 44535120437257) (lf 8855446048566051340318) (lf 44535120437257) (lf 44535120437257)) (node (lf 136904835915977) (lf 135250333057032) (lf 136904835915977) (lf 136904835915977)) (node (lf 3178773) (lf 1107999865461932040) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1335435) (lf 3424585) (lf 936857579513495574) (lf 1335435)) (node (lf 25841409253391) (lf 1144024264971190339) (lf 25841409253391) (lf 25841409253391)) (node (lf 8929188018558074372242) (lf 9150539918246993887276) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 141303419363561) (lf 1062939682415673380) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 9731940485) (lf 3211639) (lf 140750643134532) (lf 9731940485)) (node (lf 16443220149) (lf 6641611572038928285712) (lf 16443220149) (lf 16443220149)) (node (lf 1728667) (lf 8265096207105371308084) (lf 1728667) (lf 1728667)) (node (lf 69826975162455) (lf 140754334285892) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 1269907) (lf 954849988058832926) (lf 140753058463832) (lf 1269907)) (node (lf 1614019) (lf 8264916051025648255006) (lf 1614019) (lf 1614019)) (node (lf 15906709733) (lf 8265105231896812109908) (lf 15906709733) (lf 15906709733)) (node (lf 9445881521099734106302) (lf 1107962482066030600) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 8486322021408760414342) (lf 954862082686738484) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 127556839325892) (lf 819747495453573160) (lf 127556839325892) (lf 127556839325892)) (node (lf 1925227) (lf 1071941932861472780) (lf 1925227) (lf 1925227)) (node (lf 3408159) (lf 792723703766220812) (lf 3408159) (lf 3408159)))) (node (node (node (lf 13221798021) (lf 3178841) (lf 1062946280089419812) (lf 13221798021)) (node (lf 131403384971407) (lf 1144030862041055299) (lf 131403384971407) (lf 131403384971407)) (node (lf 1098999269653364932) (lf 9150395804158429397038) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 8892402629997261095088) (lf 137999850078246) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 10671497359) (lf 3441021) (lf 130853695766616) (lf 10671497359)) (node (lf 1107989974220161190) (lf 9371756716550672252944) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 17114587351) (lf 1080963973643763766) (lf 17114587351) (lf 17114587351)) (node (lf 140204310323415) (lf 138002668650576) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 303139) (lf 900812295390167080) (lf 303139) (lf 303139)) (node (lf 14295801989) (lf 7896017198347805163550) (lf 14295801989) (lf 14295801989)) (node (lf 7986864231) (lf 9150666047623862812768) (lf 7986864231) (lf 7986864231)) (node (lf 3195139) (lf 140748494503944) (lf 3195139) (lf 3195139))) (node (node (lf 15637749927) (lf 100060054945846) (lf 15637749927) (lf 15637749927)) (node (lf 129757137633420) (lf 8265096200508301541416) (lf 129757137633420) (lf 129757137633420)) (node (lf 16175177963) (lf 1071941932995690510) (lf 16175177963) (lf 16175177963)) (node (lf 3326247) (lf 1153051256375050252) (lf 3326247) (lf 3326247)))) (node (node (node (lf 13356032135) (lf 3539297) (lf 9003056033251550101540) (lf 13356032135)) (node (lf 132503030833297) (lf 1117015860944044067) (lf 132503030833297) (lf 132503030833297)) (node (lf 135804116164807) (lf 8855337970971087274030) (lf 135804116164807) (lf 135804116164807)) (node (lf 66528306159669) (lf 114361021718608) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 97316511015053) (lf 810727101253836816) (lf 1153030369411907652) (lf 97316511015053)) (node (lf 1548459) (lf 7896107262643771342864) (lf 1548459) (lf 1548459)) (node (lf 843877) (lf 963880277192015936) (lf 843877) (lf 843877)) (node (lf 1693419988264583256) (lf 138005084799064) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 88255274414894044026257412) (lf 819749701120606252) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 14430036103) (lf 1144001175226941470) (lf 14430036103) (lf 14430036103)) (node (lf 1908841) (lf 16845766664) (lf 1908841) (lf 1908841)) (node (lf 3211529) (lf 130853695766536) (lf 3211529) (lf 3211529))) (node (node (lf 11745452171) (lf 117653516058659) (lf 11745452171) (lf 11745452171)) (node (lf 62127843385361) (lf 8855220876281263800364) (lf 62127843385361) (lf 62127843385361)) (node (lf 13503584177088541573222) (lf 138004547862548) (lf 13503584177088541573222) (lf 13503584177088541573222)) (node (lf 3391797) (lf 882802293517877262) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 155659) (lf 3195205) (lf 936838887815544854) (lf 155659)) (node (lf 130304812916909) (lf 963880282359513160) (lf 130304812916909) (lf 130304812916909)) (node (lf 16174948497) (lf 1080958476085624876) (lf 16174948497) (lf 16174948497)) (node (lf 62129856946281) (lf 747687708499165220) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 765696608578928779) (lf 3244399) (lf 9076843010646034153510) (lf 765696608578928779)) (node (lf 16308920467) (lf 7379454313390888255504) (lf 16308920467) (lf 16308920467)) (node (lf 12691900407449987498056) (lf 954862082686713908) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 9150688575524852891828) (lf 107762542116932) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 10182981059645083369476) (lf 1144003925214478352) (lf 1107999865461997648) (lf 10182981059645083369476)) (node (lf 17114325167) (lf 7379454321087469649950) (lf 17114325167) (lf 17114325167)) (node (lf 1876069) (lf 8265096218100487585864) (lf 1876069) (lf 1876069)) (node (lf 3113068) (lf 140754334613612) (lf 3113068) (lf 3113068))) (node (node (lf 56628003266567) (lf 1080959575597105187) (lf 56628003266567) (lf 56628003266567)) (node (lf 57730333810761) (lf 9372026940224896368670) (lf 57730333810761) (lf 57730333810761)) (node (lf 136904835899561) (lf 698136016963354636) (lf 136904835899561) (lf 136904835899561)) (node (lf 3162391) (lf 135247849783304) (lf 3162391) (lf 3162391)))) (node (node (node (lf 872488965) (lf 3244363) (lf 140753998102550) (lf 872488965)) (node (lf 1360147563759878182) (lf 963886874261880899) (lf 1360147563759878182) (lf 1360147563759878182)) (node (lf 64327403610181) (lf 9150548925446248644652) (lf 64327403610181) (lf 64327403610181)) (node (lf 132507191877809) (lf 1130537657895387172) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1171471) (lf 3342711) (lf 1062958375522631750) (lf 1171471)) (node (lf 30239992635415) (lf 8264925050528321617936) (lf 30239992635415) (lf 30239992635415)) (node (lf 1810645) (lf 8265105214304626065460) (lf 1810645) (lf 1810645)) (node (lf 113039213253971786519593046) (lf 138001997561926) (lf 113039213253971786519593046) (lf 113039213253971786519593046))) (node (node (lf 1302559) (lf 1008893184392585246) (lf 140753998102616) (lf 1302559)) (node (lf 55531042021381) (lf 6641611579735509680158) (lf 55531042021381) (lf 55531042021381)) (node (lf 16443613413) (lf 8855446078252865290324) (lf 16443613413) (lf 16443613413)) (node (lf 141304358969585) (lf 91262015406088) (lf 141304358969585) (lf 141304358969585))) (node (node (lf 57727112241189) (lf 963869282075697204) (lf 57727112241189) (lf 57727112241189)) (node (lf 15906513093) (lf 900812289283194920) (lf 15906513093) (lf 15906513093)) (node (lf 7449960523) (lf 738675560569667598) (lf 7449960523) (lf 7449960523)) (node (lf 3522847) (lf 1153012773467504652) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1543577607) (lf 3342681) (lf 140749300858916) (lf 1543577607)) (node (lf 8781442908838841073806) (lf 1008923977362178134) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 48934106587159) (lf 8264961095818015064110) (lf 48934106587159) (lf 48934106587159)) (node (lf 1990771) (lf 1130533259983028262) (lf 1990771) (lf 1990771))) (node (node (lf 10671480967) (lf 3359103) (lf 1062977067220303976) (lf 10671480967)) (node (lf 1499305) (lf 8264961079325340647440) (lf 1499305) (lf 1499305)) (node (lf 17114587295) (lf 8265042165009354391606) (lf 17114587295) (lf 17114587295)) (node (lf 9372063017957968363702) (lf 1130533262801600592) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 1351843) (lf 963862690173468712) (lf 1351843) (lf 1351843)) (node (lf 56630687883271) (lf 9371756724247253647390) (lf 56630687883271) (lf 56630687883271)) (node (lf 7986798631) (lf 85221546491912) (lf 7986798631) (lf 7986798631)) (node (lf 3293443) (lf 936839987327189000) (lf 3293443) (lf 3293443))) (node (node (lf 15637815465) (lf 1008906378532012067) (lf 15637815465) (lf 15637815465)) (node (lf 16040730767) (lf 9150548923247225389096) (lf 16040730767) (lf 16040730767)) (node (lf 132507057823917) (lf 1130538755930636302) (lf 132507057823917) (lf 132507057823917)) (node (lf 3506473) (lf 96766552883214) (lf 3506473) (lf 3506473)))) (node (node (node (lf 22541129293829) (lf 3260771) (lf 1153051257985663012) (lf 22541129293829)) (node (lf 8855234388183685070992) (lf 1144037459110920259) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 135254830145746) (lf 8265096203806836424750) (lf 135254830145746) (lf 135254830145746)) (node (lf 8121131109) (lf 127555161251944) (lf 8121131109) (lf 8121131109))) (node (node (lf 114910844559503) (lf 79169334018064) (lf 1153035866970128452) (lf 114910844559503)) (node (lf 1564843) (lf 7896161305839299887120) (lf 1564843) (lf 1564843)) (node (lf 942147) (lf 1144024264971190336) (lf 942147) (lf 942147)) (node (lf 136905775554793) (lf 1062977065811017832) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 125905424130181) (lf 900814488306286627) (lf 125905424130181) (lf 125905424130181)) (node (lf 44535120453701) (lf 8855337962174994251806) (lf 44535120453701) (lf 44535120453701)) (node (lf 66528037642313) (lf 138001997414408) (lf 66528037642313) (lf 66528037642313)) (node (lf 3326217) (lf 891820483057057800) (lf 3326217) (lf 3326217))) (node (node (lf 1417261) (lf 123156241842240) (lf 1417261) (lf 1417261)) (node (lf 1513271052884049936) (lf 7379508371979579588652) (lf 1513271052884049936) (lf 1513271052884049936)) (node (lf 16175194347) (lf 135250333057044) (lf 16175194347) (lf 16175194347)) (node (lf 3424567) (lf 1098975075632054286) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1204357) (lf 3342661) (lf 1044926379994693654) (lf 1204357)) (node (lf 130303739076749) (lf 1008916280780783688) (lf 130303739076749) (lf 130303739076749)) (node (lf 1728595) (lf 7896107278036934131756) (lf 1728595) (lf 1728595)) (node (lf 1657386792662171752) (lf 882795697320525860) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 1140957189) (lf 3375473) (lf 1153056755678101542) (lf 1140957189)) (node (lf 64324987412517) (lf 9371702673355143708688) (lf 64324987412517) (lf 64324987412517)) (node (lf 1827037) (lf 1116991671687970868) (lf 1827037) (lf 1827037)) (node (lf 69827109511283) (lf 1130533261996294212) (lf 69827109511283) (lf 69827109511283))) (node (node (lf 47832447049751) (lf 810734798842003486) (lf 1153049061915164752) (lf 47832447049751)) (node (lf 2621505) (lf 9150341752166807830558) (lf 2621505) (lf 2621505)) (node (lf 7047258149) (lf 8855401035659521736776) (lf 7047258149) (lf 7047258149)) (node (lf 210015244697710) (lf 1130538762373087342) (lf 210015244697710) (lf 210015244697710))) (node (node (lf 100617059377319) (lf 98966985769012) (lf 100617059377319) (lf 100617059377319)) (node (lf 99135754527527676485877828) (lf 783718698434543656) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 132506789159081) (lf 96767426265100) (lf 132506789159081) (lf 132506789159081)) (node (lf 3326231) (lf 140753058463752) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1409392645) (lf 3244369) (lf 8560036937906308562980) (lf 1409392645)) (node (lf 97318524510375) (lf 1008922877850550356) (lf 97318524510375) (lf 97318524510375)) (node (lf 12544308436063486623812) (lf 9371954890327439704108) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 141303419347121) (lf 140754334023716) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 25840603766799) (lf 3449251) (lf 114361021169744) (lf 25840603766799)) (node (lf 1396146124410372118) (lf 6715425569931664982032) (lf 1396146124410372118) (lf 1396146124410372118)) (node (lf 6510338079) (lf 9150593965840568942644) (lf 6510338079) (lf 6510338079)) (node (lf 140204444672231) (lf 1130533262130511942) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 157236471259150) (lf 1116979577060089886) (lf 1153055660595642472) (lf 157236471259150)) (node (lf 97926681115941660810297348) (lf 7895990176750040891422) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16443547813) (lf 9372026969911710318676) (lf 16443547813) (lf 16443547813)) (node (lf 1157564758855909600) (lf 108856348950536) (lf 1157564758855909600) (lf 1157564758855909600))) (node (node (lf 1333122667058085924) (lf 1008913530995081268) (lf 1333122667058085924) (lf 1333122667058085924)) (node (lf 15906513037) (lf 1116985074618204200) (lf 15906513037) (lf 15906513037)) (node (lf 1126030764565946538) (lf 138000521609230) (lf 1126030764565946538) (lf 1126030764565946538)) (node (lf 3260709) (lf 1044931879969292300) (lf 3260709) (lf 3260709)))) (node (node (node (lf 2617368583) (lf 3539291) (lf 8560226089090658467876) (lf 2617368583)) (node (lf 97318524526761) (lf 1117010366271782998) (lf 97318524526761) (lf 97318524526761)) (node (lf 65426915254295) (lf 963865983540789294) (lf 65426915254295) (lf 65426915254295)) (node (lf 16443662547) (lf 1130537658029604902) (lf 16443662547) (lf 16443662547))) (node (node (lf 1187857) (lf 3506559) (lf 1108015262517346412) (lf 1187857)) (node (lf 16711590057) (lf 900799095143661584) (lf 16711590057) (lf 16711590057)) (node (lf 193520556818512) (lf 8265105215404137693238) (lf 193520556818512) (lf 193520556818512)) (node (lf 9372058511608756486326) (lf 140754334384208) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 1351717) (lf 1080956277062393896) (lf 1351717) (lf 1351717)) (node (lf 98531217821732469624815622) (lf 8264961087021922041886) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15638257863) (lf 16844488712) (lf 15638257863) (lf 15638257863)) (node (lf 3416479) (lf 1107976775717404680) (lf 3416479) (lf 3416479))) (node (node (lf 3020251147) (lf 1116992771199623222) (lf 3020251147) (lf 3020251147)) (node (lf 130856783577286) (lf 9150666016837537234984) (lf 130856783577286) (lf 130856783577286)) (node (lf 1957999) (lf 137999849668628) (lf 1957999) (lf 1957999)) (node (lf 3326251) (lf 78071231332366) (lf 3326251) (lf 3326251)))) (node (node (node (lf 79791760605864921497911300) (lf 3178857) (lf 891809494383247398) (lf 79791760605864921497911300)) (node (lf 1466419) (lf 1144050653250650179) (lf 1466419) (lf 1466419)) (node (lf 48934106603593) (lf 8265105211006091182126) (lf 48934106603593) (lf 48934106603593)) (node (lf 66528305913909) (lf 130853696135278) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 936845489248256140) (lf 954852740864573456) (lf 9076861041537218084932) (lf 936845489248256140)) (node (lf 1466523) (lf 9371900831738748370960) (lf 1466523) (lf 1466523)) (node (lf 1990885) (lf 1117009263874179136) (lf 1990885) (lf 1990885)) (node (lf 16712130793) (lf 1099005862830047336) (lf 16712130793) (lf 16712130793))) (node (node (lf 8412526040113757855906) (lf 963864884028997667) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 48933703852103) (lf 8265096195010743402526) (lf 48933703852103) (lf 48933703852103)) (node (lf 108807751488355205487820872) (lf 16845045768) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3162383) (lf 140750642249736) (lf 3162383) (lf 3162383))) (node (node (lf 1351104630041640972) (lf 131952334995520) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 1843409) (lf 8855247897879028072492) (lf 1843409) (lf 1843409)) (node (lf 17114734831) (lf 137999849668630) (lf 17114734831) (lf 17114734831)) (node (lf 3473723) (lf 1153035863346249742) (lf 3473723) (lf 3473723))))) (node (node (node (node (lf 1204359) (lf 3260743) (lf 11811880982) (lf 1204359)) (node (lf 8707709976289488486540) (lf 1117002666804314147) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14295916691) (lf 9371846803936382615596) (lf 14295916691) (lf 14295916691)) (node (lf 132507192107241) (lf 1130517866685792292) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 95117487743115) (lf 3228021) (lf 1062957276011003972) (lf 95117487743115)) (node (lf 1387172460461703188) (lf 7822194185559232315408) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 1827027) (lf 8855337974269622157364) (lf 1827027) (lf 1827027)) (node (lf 69827109511223) (lf 1130537660042870852) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 10256777044239291965458) (lf 900806791725080606) (lf 1153052360450097232) (lf 10256777044239291965458)) (node (lf 565315) (lf 774706001621647390) (lf 565315) (lf 565315)) (node (lf 7852564549) (lf 9371954905720602493000) (lf 7852564549) (lf 7852564549)) (node (lf 141304358953151) (lf 140754334695542) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 127005875364007) (lf 900818892459933748) (lf 127005875364007) (lf 127005875364007)) (node (lf 128107132035271) (lf 810740296198815784) (lf 128107132035271) (lf 128107132035271)) (node (lf 8855486620552901755048) (lf 936833944040112140) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3473693) (lf 792711609138135052) (lf 3473693) (lf 3473693)))) (node (node (node (lf 4630683653) (lf 3359063) (lf 891809494249029668) (lf 4630683653)) (node (lf 105015240155279) (lf 1117009266760155220) (lf 105015240155279) (lf 105015240155279)) (node (lf 1098999269653364932) (lf 810743594733699118) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 132506789224625) (lf 1130511269750145062) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 9961448974183116652550) (lf 3219847) (lf 1098992670099800144) (lf 9961448974183116652550)) (node (lf 16577388723) (lf 7896017190651223769104) (lf 16577388723) (lf 16577388723)) (node (lf 15101321431) (lf 900819985864589366) (lf 15101321431) (lf 15101321431)) (node (lf 136905775308983) (lf 1130538759688732742) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 1843359) (lf 783718705078321192) (lf 1153056760375722092) (lf 1843359)) (node (lf 13490495621) (lf 9371729702649489375262) (lf 13490495621) (lf 13490495621)) (node (lf 7449944167) (lf 9371954913417183887446) (lf 7449944167) (lf 7449944167)) (node (lf 1157564758855909600) (lf 891802890870751240) (lf 1157564758855909600) (lf 1157564758855909600))) (node (node (lf 97318121824421) (lf 1144013272338382900) (lf 97318121824421) (lf 97318121824421)) (node (lf 129757137731780) (lf 8265042157312772997160) (lf 129757137731780) (lf 129757137731780)) (node (lf 7584194661) (lf 1044920335231418382) (lf 7584194661) (lf 7584194661)) (node (lf 3211559) (lf 140749300662284) (lf 3211559) (lf 3211559)))) (node (node (node (lf 4765048839) (lf 3440993) (lf 9076734923155465437220) (lf 4765048839)) (node (lf 132503030849705) (lf 1144031961552699459) (lf 132503030849705) (lf 132503030849705)) (node (lf 103367511432038939215151174) (lf 1144009971319963694) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 9224480056519836713138) (lf 107763951951940) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 44531361882121) (lf 123156241842243) (lf 140753864360052) (lf 44531361882121)) (node (lf 417835) (lf 1080943082922835984) (lf 417835) (lf 417835)) (node (lf 15101305041) (lf 9150593966940080570422) (lf 15101305041) (lf 15101305041)) (node (lf 66528440295513) (lf 138004547862616) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 55528357404677) (lf 1144006672785104936) (lf 55528357404677) (lf 55528357404677)) (node (lf 13490512007) (lf 963857187447767070) (lf 13490512007) (lf 13490512007)) (node (lf 16040911015) (lf 137999715434504) (lf 16040911015) (lf 16040911015)) (node (lf 3547567) (lf 114361021104136) (lf 3547567) (lf 3547567))) (node (node (lf 90068884478223274941366282) (lf 109955995164736) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 130856783495310) (lf 7379481350381815316524) (lf 130856783495310) (lf 130856783495310)) (node (lf 62129856897071) (lf 138001997414420) (lf 62129856897071) (lf 62129856897071)) (node (lf 3359023) (lf 792723703900438542) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1138699) (lf 3342697) (lf 1098975077242667046) (lf 1138699)) (node (lf 3691405331) (lf 7379409277394614468624) (lf 3691405331) (lf 3691405331)) (node (lf 66526426882121) (lf 8855446057362144362542) (lf 66526426882121) (lf 66526426882121)) (node (lf 136905641320661) (lf 135251742646390) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 3422740499) (lf 963849490866397200) (lf 1044943972181147718) (lf 3422740499)) (node (lf 2056347) (lf 9371909838938003128336) (lf 2056347) (lf 2056347)) (node (lf 1990887) (lf 1117010363385823296) (lf 1990887) (lf 1990887)) (node (lf 17249018089) (lf 140753058881640) (lf 17249018089) (lf 17249018089))) (node (node (lf 1368103) (lf 1008913530458210348) (lf 1368103) (lf 1368103)) (node (lf 48933166964745) (lf 8265105202209998159902) (lf 48933166964745) (lf 48933166964745)) (node (lf 108807751488355205487591464) (lf 138004547862536) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3326223) (lf 140750776483848) (lf 3326223) (lf 3326223))) (node (node (lf 97318390292621) (lf 136347495456832) (lf 97318390292621) (lf 97318390292621)) (node (lf 16174948553) (lf 7822239236948668891180) (lf 16174948553) (lf 16174948553)) (node (lf 140203773485231) (lf 10402594838) (lf 140203773485231) (lf 140203773485231)) (node (lf 3375425) (lf 96768029392916) (lf 3375425) (lf 3375425)))))) (node (node (node (node (node (lf 155653) (lf 3522881) (lf 140751447654420) (lf 155653)) (node (lf 97318390243469) (lf 954873083104755784) (lf 97318390243469) (lf 97318390243469)) (node (lf 15101206729) (lf 954857684640202796) (lf 15101206729) (lf 15101206729)) (node (lf 17114718383) (lf 134150821412886) (lf 17114718383) (lf 17114718383))) (node (node (lf 9597722763) (lf 3309933) (lf 1153035864956862502) (lf 9597722763)) (node (lf 16308936883) (lf 9371657637358869921808) (lf 16308936883) (lf 16308936883)) (node (lf 12691792317210438565960) (lf 9372062977818008420398) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 1117027414004498644) (lf 1130512371275055172) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 3556941829) (lf 1080943082922860560) (lf 1153056757825585222) (lf 3556941829)) (node (lf 12819292319) (lf 9372026932528314974224) (lf 12819292319) (lf 12819292319)) (node (lf 1990851) (lf 1117024657037197376) (lf 1990851) (lf 1990851)) (node (lf 25502318700) (lf 1108015261108060268) (lf 25502318700) (lf 25502318700))) (node (node (lf 56628540153895) (lf 95668450885678) (lf 56628540153895) (lf 56628540153895)) (node (lf 57730333745221) (lf 9150593953745941037086) (lf 57730333745221) (lf 57730333745221)) (node (lf 136905372803301) (lf 138005219033096) (lf 136905372803301) (lf 136905372803301)) (node (lf 3195157) (lf 140751447654408) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1597579) (lf 3457353) (lf 140750776483862) (lf 1597579)) (node (lf 61026049810471) (lf 1144024269602144328) (lf 61026049810471) (lf 61026049810471)) (node (lf 1744981) (lf 9371900847131911159852) (lf 1744981) (lf 1744981)) (node (lf 132507192074449) (lf 1130533259848810532) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 11611021453) (lf 3252619) (lf 936857585956028486) (lf 11611021453)) (node (lf 16443154597) (lf 783705504295010320) (lf 16443154597) (lf 16443154597)) (node (lf 1126021967398977690) (lf 8855392017465150701620) (lf 1126021967398977690) (lf 1126021967398977690)) (node (lf 69826975162423) (lf 936857584546742342) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 1269899) (lf 963857187447791646) (lf 1099008059235991640) (lf 1269899)) (node (lf 1630403) (lf 8855211861385427648542) (lf 1630403) (lf 1630403)) (node (lf 16443580645) (lf 8855401042256591503444) (lf 16443580645) (lf 16443580645)) (node (lf 9445881521099733975230) (lf 140746883694600) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 8486322024707295297670) (lf 954870335466537012) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 127557309112518) (lf 8264961092519480180776) (lf 127557309112518) (lf 127557309112518)) (node (lf 7449976939) (lf 1098963530625744908) (lf 7449976939) (lf 7449976939)) (node (lf 3440927) (lf 7674584201973245181964) (lf 3440927) (lf 3440927)))) (node (node (node (lf 107763146522757) (lf 3211609) (lf 1071953479344177188) (lf 107763146522757)) (node (lf 131403384938639) (lf 1144030866671910996) (lf 131403384938639) (lf 131403384938639)) (node (lf 134155184283844) (lf 9371756733043346669614) (lf 134155184283844) (lf 134155184283844)) (node (lf 9445818464107209818288) (lf 1044926383417786406) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 11745239183) (lf 3473789) (lf 134152230699096) (lf 11745239183)) (node (lf 12282405033) (lf 819734301314039824) (lf 12282405033) (lf 12282405033)) (node (lf 14967038111) (lf 1116992771199598646) (lf 14967038111) (lf 14967038111)) (node (lf 140204310323383) (lf 1044949473161969744) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 319523) (lf 900812289283219496) (lf 319523) (lf 319523)) (node (lf 15369543813) (lf 8264952079822667284510) (lf 15369543813) (lf 15369543813)) (node (lf 7449927751) (lf 9372026976508780085344) (lf 7449927751) (lf 7449927751)) (node (lf 3219847) (lf 96768163627016) (lf 3219847) (lf 3219847))) (node (node (lf 11879653541) (lf 954863187500105782) (lf 11879653541) (lf 11879653541)) (node (lf 14966988999) (lf 8855392010868080934952) (lf 14966988999) (lf 14966988999)) (node (lf 132507057873069) (lf 1130534357884059662) (lf 132507057873069) (lf 132507057873069)) (node (lf 3375401) (lf 1153055654421626892) (lf 3375401) (lf 3375401)))) (node (node (node (lf 22541129293831) (lf 3162467) (lf 9076843009546522525732) (lf 22541129293831)) (node (lf 132503030800529) (lf 1117015863829921888) (lf 132503030800529) (lf 132503030800529)) (node (lf 135804653068487) (lf 9150485876150976970798) (lf 135804653068487) (lf 135804653068487)) (node (lf 7852679253) (lf 138002669371472) (lf 7852679253) (lf 7852679253))) (node (node (lf 114908697059469) (lf 810737552788455440) (lf 936856480538820676) (lf 114908697059469)) (node (lf 1548443) (lf 8265042144118633463824) (lf 1548443) (lf 1548443)) (node (lf 942181) (lf 1008916274136809536) (lf 942181) (lf 942181)) (node (lf 1693419988264484952) (lf 138005219033176) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 99517413531813) (lf 94562295316515) (lf 99517413531813) (lf 99517413531813)) (node (lf 15503777927) (lf 7822320294045380313118) (lf 15503777927) (lf 15503777927)) (node (lf 62129454227529) (lf 107762541953032) (lf 62129454227529) (lf 62129454227529)) (node (lf 3227913) (lf 134152230699016) (lf 3227913) (lf 3227913))) (node (node (lf 15772016811) (lf 117658683621440) (lf 15772016811) (lf 15772016811)) (node (lf 62128917192721) (lf 9150368781461153497132) (lf 62128917192721) (lf 62128917192721)) (node (lf 110621361578709332567834670) (lf 130852286480404) (lf 110621361578709332567834670) (lf 110621361578709332567834670)) (node (lf 3424565) (lf 936845489046421518) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3227973) (lf 1044925280483049494) (lf 77978150488493595035746308)) (node (lf 130304007577741) (lf 963880277192015939) (lf 130304007577741) (lf 130304007577741)) (node (lf 132506252353737) (lf 1116987273641459756) (lf 132506252353737) (lf 132506252353737)) (node (lf 62129856946257) (lf 1130494776941264932) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 1155085) (lf 3285391) (lf 1153049059096592422) (lf 1155085)) (node (lf 8929043885775664726162) (lf 7822176171160722800656) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 12691900407449987481672) (lf 963869282075672628) (lf 12691900407449987481672) (lf 12691900407449987481672)) (node (lf 1103514964915290292) (lf 138001863344196) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 30238650327059) (lf 756694358199435294) (lf 140751447720016) (lf 30238650327059)) (node (lf 17114325151) (lf 7822176178857304195102) (lf 17114325151) (lf 17114325151)) (node (lf 7315726437) (lf 8855392028460266979400) (lf 7315726437) (lf 7315726437)) (node (lf 25502318700) (lf 1099009161364930670) (lf 25502318700) (lf 25502318700))) (node (node (lf 88859811084653856798556166) (lf 1116988373152940067) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 48933703852041) (lf 9372062969021915398174) (lf 48933703852041) (lf 48933703852041)) (node (lf 128108474212521) (lf 85221546557452) (lf 128108474212521) (lf 128108474212521)) (node (lf 3211543) (lf 17180590088) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1409359877) (lf 3293515) (lf 792724804888477732) (lf 1409359877)) (node (lf 1360147563759878158) (lf 963886881576763476) (lf 1360147563759878158) (lf 1360147563759878158)) (node (lf 48933972254741) (lf 9371909854331165917228) (lf 48933972254741) (lf 48933972254741)) (node (lf 141303419347177) (lf 1107975678689460260) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 17043571204107) (lf 3375481) (lf 1071965574777389126) (lf 17043571204107)) (node (lf 65424633258023) (lf 8855220860888101011472) (lf 65424633258023) (lf 65424633258023)) (node (lf 1826911) (lf 8855401024664405458996) (lf 1826911) (lf 1826911)) (node (lf 113038991888536552793096246) (lf 1044943975603830854) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 52228882882575) (lf 1080950779504255006) (lf 9003074085033454960744) (lf 52228882882575)) (node (lf 11953940565910847266882) (lf 783713200876404766) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 15906676933) (lf 9150593983432754987092) (lf 15906676933) (lf 15906676933)) (node (lf 141304358969569) (lf 11811323912) (lf 141304358969569) (lf 141304358969569))) (node (node (lf 57727112241161) (lf 1008905279020367907) (lf 57727112241161) (lf 57727112241161)) (node (lf 14027366541) (lf 954855485616947240) (lf 14027366541) (lf 14027366541)) (node (lf 16040960235) (lf 747682759824424974) (lf 16040960235) (lf 16040960235)) (node (lf 3178789) (lf 891809492638416908) (lf 3178789) (lf 3178789)))) (node (node (node (lf 2617319431) (lf 3359067) (lf 7674728330355460833316) (lf 2617319431)) (node (lf 8781505959783715651726) (lf 1080981565829988387) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 52232775720983) (lf 8855256906177794457646) (lf 52232775720983) (lf 52232775720983)) (node (lf 7986913395) (lf 1071947981182058534) (lf 7986913395) (lf 7986913395))) (node (node (lf 11745222791) (lf 3383707) (lf 1071984266475061352) (lf 11745222791)) (node (lf 16711606441) (lf 8855256889685120040976) (lf 16711606441) (lf 16711606441)) (node (lf 1843297) (lf 7896161326730020814902) (lf 1843297) (lf 1843297)) (node (lf 9372063017957968232630) (lf 1130534362313244752) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 1368227) (lf 1008898681950502947) (lf 1368227) (lf 1368227)) (node (lf 12027736550504451858498) (lf 819741997895434270) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 6912794663) (lf 85221680726024) (lf 6912794663) (lf 6912794663)) (node (lf 3318163) (lf 91265370996744) (lf 3318163) (lf 3318163))) (node (node (lf 1044931881915957412) (lf 1008906383028650038) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 16040845511) (lf 8855446054063609479208) (lf 16040845511) (lf 16040845511)) (node (lf 16175177901) (lf 10402054164) (lf 16175177901) (lf 16175177901)) (node (lf 3162411) (lf 882783596853772302) (lf 3162411) (lf 3162411)))) (node (node (node (lf 40134926016521) (lf 3309923) (lf 1153052357497307172) (lf 40134926016521)) (node (lf 1080961229026328720) (lf 1117024659922944112) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 135254360342726) (lf 8855392014166615818286) (lf 135254360342726) (lf 135254360342726)) (node (lf 8121131093) (lf 138004279984232) (lf 8121131093) (lf 8121131093))) (node (node (lf 11879456909) (lf 900799095143686160) (lf 1044942872669519940) (lf 11879456909)) (node (lf 1564827) (lf 8265096187314162008080) (lf 1564827) (lf 1564827)) (node (lf 106994141370981130044981282) (lf 963886874261880896) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 16712130805) (lf 1130533264412213352) (lf 16712130805) (lf 16712130805))) (node (node (lf 99517413499013) (lf 954857684640038947) (lf 99517413499013) (lf 99517413499013)) (node (lf 48933166964805) (lf 9150485867354883948574) (lf 48933166964805) (lf 48933166964805)) (node (lf 66528037642281) (lf 114359611817992) (lf 66528037642281) (lf 66528037642281)) (node (lf 3178765) (lf 936856480001851400) (lf 3178765) (lf 3178765))) (node (node (lf 59926403964965) (lf 123151745310784) (lf 59926403964965) (lf 59926403964965)) (node (lf 1513271053890756624) (lf 7822230229749414133804) (lf 1513271053890756624) (lf 1513271053890756624)) (node (lf 132507192090799) (lf 17181925396) (lf 132507192090799) (lf 132507192090799)) (node (lf 3473719) (lf 140749300678670) (lf 3473719) (lf 3473719))))) (node (node (node (node (lf 1335429) (lf 3162439) (lf 107763951239190) (lf 1335429)) (node (lf 6936768500368374268044) (lf 1080973869248479267) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 5839167571) (lf 8265042159511796252716) (lf 5839167571) (lf 5839167571)) (node (lf 1657386792662171728) (lf 891802896575283236) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 3020038157) (lf 3408241) (lf 891820490170613828) (lf 3020038157)) (node (lf 64324987412501) (lf 6420241635954756255760) (lf 64324987412501) (lf 64324987412501)) (node (lf 1810643) (lf 1144013269854847028) (lf 1810643) (lf 1810643)) (node (lf 66528440377399) (lf 1071964473856475204) (lf 66528440377399) (lf 66528440377399))) (node (node (lf 47832446984199) (lf 89620801388574) (lf 9003074071839315427408) (lf 47832446984199)) (node (lf 2621505) (lf 6420241643651337650206) (lf 2621505) (lf 2621505)) (node (lf 7852630117) (lf 9371909869724328706120) (lf 7852630117) (lf 7852630117)) (node (lf 210015244697694) (lf 140754334629998) (lf 210015244697694) (lf 210015244697694))) (node (node (lf 127005338443943) (lf 98960543318068) (lf 127005338443943) (lf 127005338443943)) (node (lf 99135754527527676485877768) (lf 7379481348182792060968) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 136904835670185) (lf 138000521592844) (lf 136904835670185) (lf 136904835670185)) (node (lf 3375389) (lf 1108015258624950280) (lf 3375389) (lf 3375389)))) (node (node (node (lf 2483134469) (lf 3342673) (lf 9002758795676143108132) (lf 2483134469)) (node (lf 105015240155303) (lf 1080980466318344227) (lf 105015240155303) (lf 105015240155303)) (node (lf 12544308436063486623764) (lf 9150666019036560490540) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 132507057660081) (lf 96768164585510) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 25840603750411) (lf 3506553) (lf 1044949474571255888) (lf 25840603750411)) (node (lf 1396180759362289702) (lf 810727102059282448) (lf 1396180759362289702) (lf 1396180759362289702)) (node (lf 8523604055) (lf 9371954894725486215220) (lf 8523604055) (lf 8523604055)) (node (lf 140204444672215) (lf 1071965573368102982) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 12819095695) (lf 1144001175226966046) (lf 9076870070726705397868) (lf 12819095695)) (node (lf 11953940565910645915652) (lf 8264925058224903012382) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 15369543845) (lf 9372062998708729348180) (lf 15369543845) (lf 15369543845)) (node (lf 141304291852528) (lf 127550328324104) (lf 141304291852528) (lf 141304291852528))) (node (node (lf 10920940888539839889416) (lf 1116991674574110772) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 15906611397) (lf 1144006672785080360) (lf 15906611397) (lf 15906611397)) (node (lf 1941613) (lf 882790748645785614) (lf 1941613) (lf 1941613)) (node (lf 3309861) (lf 1071953477733564428) (lf 3309861) (lf 3309861)))) (node (node (node (lf 4764852231) (lf 3318163) (lf 8707800041680603316260) (lf 4764852231)) (node (lf 97318524526737) (lf 1117010363385823299) (lf 97318524526737) (lf 97318524526737)) (node (lf 65426781003799) (lf 1008901980485582894) (lf 65426781003799) (lf 65426781003799)) (node (lf 16577880275) (lf 1130538757541249062) (lf 16577880275) (lf 16577880275))) (node (node (lf 9346855575561) (lf 3539327) (lf 140753327489132) (lf 9346855575561)) (node (lf 2039989) (lf 954842291477413904) (lf 2039989) (lf 2039989)) (node (lf 193520556769360) (lf 9150548930943806783542) (lf 193520556769360) (lf 193520556769360)) (node (lf 2039929) (lf 127553751547992) (lf 2039929) (lf 2039929))) (node (node (lf 29140078370853) (lf 1116985074618007587) (lf 29140078370853) (lf 29140078370853)) (node (lf 12027736550504384708614) (lf 8855256897381701435422) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 15638257831) (lf 10402054152) (lf 15638257831) (lf 15638257831)) (node (lf 3449251) (lf 140748628738056) (lf 3449251) (lf 3449251))) (node (node (lf 7181017131) (lf 1144014371850010678) (lf 7181017131) (lf 7181017131)) (node (lf 122059750949006) (lf 9372026945722454507560) (lf 122059750949006) (lf 122059750949006)) (node (lf 69826572574827) (lf 11812429844) (lf 69826572574827) (lf 69826572574827)) (node (lf 3375405) (lf 1044913185855029262) (lf 3375405) (lf 3375405)))) (node (node (node (lf 9740205152082650513412) (lf 3211625) (lf 936845490657034278) (lf 9740205152082650513412)) (node (lf 3691421747) (lf 6198817656675055681552) (lf 3691421747) (lf 3691421747)) (node (lf 66526426882133) (lf 8855401021365870575662) (lf 66526426882133) (lf 66526426882133)) (node (lf 7852564533) (lf 138004682637422) (lf 7852564533) (lf 7852564533))) (node (node (lf 1204243) (lf 954870333050617872) (lf 936857580050448454) (lf 1204243)) (node (lf 2056371) (lf 8265105194513416765456) (lf 2056371) (lf 2056371)) (node (lf 1876163) (lf 1144030862041055296) (lf 1876163) (lf 1876163)) (node (lf 141303956283625) (lf 1130537662458789992) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 8412490009117514285188) (lf 963864889196724268) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 57729796874311) (lf 8855392005370522796062) (lf 57729796874311) (lf 57729796874311)) (node (lf 108807751488355205487820840) (lf 127553751547912) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3211535) (lf 936857579513495560) (lf 3211535) (lf 3211535))) (node (node (lf 1351139264859291684) (lf 131948912074816) (lf 1351139264859291684) (lf 1351139264859291684)) (node (lf 1974481) (lf 9150395803058917769260) (lf 1974481) (lf 1974481)) (node (lf 140203907735727) (lf 11812429846) (lf 140203907735727) (lf 140203907735727)) (node (lf 3506491) (lf 1153049057485979662) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 1335431) (lf 3293511) (lf 127555160834070) (lf 1335431)) (node (lf 8707709974640019669132) (lf 1117002669690388552) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 16309215443) (lf 7896161321232462676012) (lf 16309215443) (lf 16309215443)) (node (lf 141303419363565) (lf 90170356072484) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 9731940491) (lf 3277173) (lf 1071964475265761348) (lf 9731940491)) (node (lf 11363716796102272647188) (lf 7895981161854204739600) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 2056415) (lf 9150485879449511854132) (lf 2056415) (lf 2056415)) (node (lf 66528440148023) (lf 1107993270875504708) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 10256777044238822162438) (lf 900827138461597726) (lf 1153055658985029712) (lf 10256777044238822162438)) (node (lf 581699) (lf 7379472335485979164702) (lf 581699) (lf 581699)) (node (lf 7852564517) (lf 9150666034429723279432) (lf 7852564517) (lf 7852564517)) (node (lf 141304358887615) (lf 76967290437640) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 6715398561535624495238) (lf 900827139937992756) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 128107132035269) (lf 7822230227550390878248) (lf 128107132035269) (lf 128107132035269)) (node (lf 9150634525732254580904) (lf 85221547114508) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3490077) (lf 1152999579327774732) (lf 3490077) (lf 3490077)))) (node (node (node (lf 4630814725) (lf 3424599) (lf 936845490522816548) (lf 4630814725)) (node (lf 131404458762415) (lf 1117009263874179139) (lf 131404458762415) (lf 131404458762415)) (node (lf 120960574963908) (lf 7822230230848925761582) (lf 120960574963908) (lf 120960574963908)) (node (lf 141303419117745) (lf 1130512369261789222) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 9731956875) (lf 3375485) (lf 1107999869354557520) (lf 9731956875)) (node (lf 12819292327) (lf 8264952072126085890064) (lf 12819292327) (lf 12819292327)) (node (lf 1843423) (lf 954863182198341686) (lf 1843423) (lf 1843423)) (node (lf 140204310421719) (lf 140750777180230) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 1843345) (lf 810740302842593320) (lf 1153056760912593012) (lf 1843345)) (node (lf 117111478853765) (lf 810734798640676894) (lf 117111478853765) (lf 117111478853765)) (node (lf 7986815079) (lf 9150666042126304673878) (lf 7986815079) (lf 7986815079)) (node (lf 141303889133792) (lf 936838887815544840) (lf 141303889133792) (lf 141303889133792))) (node (node (lf 11342766245) (lf 1144013269854871604) (lf 11342766245) (lf 11342766245)) (node (lf 120960239304844) (lf 8855337967672552390696) (lf 120960239304844) (lf 120960239304844)) (node (lf 7584194605) (lf 1130531059349127182) (lf 7584194605) (lf 7584194605)) (node (lf 3227943) (lf 1153035863212032012) (lf 3227943) (lf 3227943)))) (node (node (node (lf 79187223900077411688054791) (lf 3473761) (lf 1153035864822644772) (lf 79187223900077411688054791)) (node (lf 132503030849681) (lf 1080987063388209187) (lf 132503030849681) (lf 132503030849681)) (node (lf 103366625961301253300994070) (lf 7822320302841473335342) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 2007157) (lf 138001864065092) (lf 2007157) (lf 2007157))) (node (node (lf 1225023080250851340) (lf 734173610343907344) (lf 140753998577782) (lf 1225023080250851340)) (node (lf 21072592938) (lf 1116971880478670864) (lf 21072592938) (lf 21072592938)) (node (lf 17248821469) (lf 9371954895824997842998) (lf 17248821469) (lf 17248821469)) (node (lf 66528306077785) (lf 130852286480472) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 88253503491431971867082756) (lf 783720904101576748) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 127008023060679) (lf 1008893184392560670) (lf 127008023060679) (lf 127008023060679)) (node (lf 16577781959) (lf 91269867290632) (lf 16577781959) (lf 16577781959)) (node (lf 3383707) (lf 11811880968) (lf 3383707) (lf 3383707))) (node (node (lf 11745468587) (lf 116553870213155) (lf 11745468587) (lf 11745468587)) (node (lf 1712209) (lf 7822203208151649861676) (lf 1712209) (lf 1712209)) (node (lf 69826572574767) (lf 10402594836) (lf 69826572574767) (lf 69826572574767)) (node (lf 3408175) (lf 7674584203072756809742) (lf 3408175) (lf 3408175)))) (node (node (node (lf 1006739467) (lf 3178861) (lf 1107982276497424422) (lf 1006739467)) (node (lf 7717969971) (lf 7822131135164449013776) (lf 7717969971) (lf 7717969971)) (node (lf 53332287332425) (lf 9150593962542034059310) (lf 53332287332425) (lf 53332287332425)) (node (lf 136905641320629) (lf 138005219508342) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 14161436819) (lf 1008895936393117712) (lf 140750776631366) (lf 14161436819)) (node (lf 9224227824150015983770) (lf 8855446040869469945872) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1892547) (lf 1144031961552699456) (lf 1892547) (lf 1892547)) (node (lf 1153058410315284712) (lf 140754334580840) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 30239724216359) (lf 1116987276527599660) (lf 30239724216359) (lf 30239724216359)) (node (lf 57729259986953) (lf 8855401012569777553438) (lf 57729259986953) (lf 57729259986953)) (node (lf 108807751488355205353373736) (lf 130852286480392) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3408145) (lf 114355115524104) (lf 3408145) (lf 3408145))) (node (node (lf 95119232770189) (lf 139646432968739) (lf 95119232770189) (lf 95119232770189)) (node (lf 14027399313) (lf 8264961094718503436332) (lf 14027399313) (lf 14027399313)) (node (lf 16040943791) (lf 127553751547926) (lf 16040943791) (lf 16040943791)) (node (lf 3408193) (lf 936838887815544852) (lf 3408193) (lf 3408193)))))) (node (node (node (node (node (lf 155655) (lf 3547567) (lf 1108015258624950292) (lf 155655)) (node (lf 130304007577765) (lf 954873077803057219) (lf 130304007577765) (lf 130304007577765)) (node (lf 16174948553) (lf 963864884029161516) (lf 16174948553) (lf 16174948553)) (node (lf 9372026984762366017710) (lf 135250333057046) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 11476770955) (lf 3162479) (lf 1044926379995103270) (lf 11476770955)) (node (lf 12282388627) (lf 6715371526736136437776) (lf 12282388627) (lf 12282388627)) (node (lf 12691900407449987498068) (lf 8264961099116549947444) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 1117027414004498612) (lf 936856485035114564) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 5704425477) (lf 1116982327450206224) (lf 1044949469739286608) (lf 5704425477)) (node (lf 17114325175) (lf 9372062961325334003728) (lf 17114325175) (lf 17114325175)) (node (lf 1990819) (lf 1144046255204073536) (lf 1990819) (lf 1990819)) (node (lf 25502318700) (lf 1130538762238869612) (lf 25502318700) (lf 25502318700))) (node (node (lf 30239724199943) (lf 95662008434734) (lf 30239724199943) (lf 30239724199943)) (node (lf 48933166948361) (lf 9371954882630858309662) (lf 48933166948361) (lf 48933166948361)) (node (lf 132506789388489) (lf 17181138952) (lf 132506789388489) (lf 132506789388489)) (node (lf 3227925) (lf 127550328864776) (lf 3227925) (lf 3227925)))) (node (node (node (lf 7158066364012550996100) (lf 3162443) (lf 140751447654422) (lf 7158066364012550996100)) (node (lf 61026049777679) (lf 963886874261880867) (lf 61026049777679) (lf 61026049777679)) (node (lf 64327403610195) (lf 8265105209906579554348) (lf 64327403610195) (lf 64327403610195)) (node (lf 132507192074417) (lf 1071946881670430756) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 11610988677) (lf 3277175) (lf 108863463030854) (lf 11610988677)) (node (lf 1098981675319574692) (lf 7822203192758487072784) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 15101305045) (lf 9150539922645040398388) (lf 15101305045) (lf 15101305045)) (node (lf 69826975031351) (lf 1130517868967493702) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 2326548) (lf 963877533244899358) (lf 1108015258624950360) (lf 2326548)) (node (lf 1728707) (lf 9150359766565317345310) (lf 1728707) (lf 1728707)) (node (lf 15638241477) (lf 9150548947436481200212) (lf 15638241477) (lf 15638241477)) (node (lf 9445881521099197104318) (lf 96766552817672) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 1384489) (lf 963869282075574307) (lf 1384489) (lf 1384489)) (node (lf 127557309112516) (lf 8855256902879259574312) (lf 127557309112516) (lf 127557309112516)) (node (lf 7315742795) (lf 1107970729880502284) (lf 7315742795) (lf 7315742795)) (node (lf 3473695) (lf 1153011673955860492) (lf 3473695) (lf 3473695)))) (node (node (node (lf 1105927) (lf 3277145) (lf 1098975077108449316) (lf 1105927)) (node (lf 7010555477762724118670) (lf 1008923975214694486) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1761367) (lf 819750793988456494) (lf 1761367) (lf 1761367)) (node (lf 9445818464106941382832) (lf 1130531060959739942) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 10671480971) (lf 3506557) (lf 135251742343256) (lf 10671480971)) (node (lf 1499317) (lf 7379517363785671557136) (lf 1499317) (lf 1499317)) (node (lf 2089183) (lf 1144014369366474806) (lf 2089183) (lf 2089183)) (node (lf 140204310192311) (lf 1130531063778312272) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 352291) (lf 954855490918711336) (lf 352291) (lf 352291)) (node (lf 8412670170696942895236) (lf 8855247890182446678046) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7449927719) (lf 9372063005305799114848) (lf 7449927719) (lf 7449927719)) (node (lf 3227907) (lf 882796790993436680) (lf 3227907) (lf 3227907))) (node (node (lf 128104984289445) (lf 963870386754863158) (lf 128104984289445) (lf 128104984289445)) (node (lf 16040730823) (lf 9150539916047970631720) (lf 16040730823) (lf 16040730823)) (node (lf 15906726061) (lf 1098963530759962638) (lf 15906726061) (lf 15906726061)) (node (lf 3408169) (lf 78066802130958) (lf 3408169) (lf 3408169)))) (node (node (node (lf 40133315338247) (lf 3195235) (lf 1153049058962374692) (lf 40133315338247)) (node (lf 797232803100295312) (lf 1117015860944044099) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 1108007568553951430) (lf 9371846805035894243374) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 7852679221) (lf 11812429912) (lf 7852679221) (lf 7852679221))) (node (node (lf 11879456911) (lf 819744752043212816) (lf 8560226106682844512324) (lf 11879456911)) (node (lf 2056381) (lf 9150485859658302554128) (lf 2056381) (lf 2056381)) (node (lf 827459) (lf 1080973869248479296) (lf 827459) (lf 827459)) (node (lf 1693419988130267224) (lf 17181139032) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 95119098552453) (lf 94568939257900) (lf 95119098552453) (lf 95119098552453)) (node (lf 8486466154191170060422) (lf 7896107270340352737310) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 66527500738633) (lf 138001863180296) (lf 66527500738633) (lf 66527500738633)) (node (lf 3260681) (lf 135251742343176) (lf 3260681) (lf 3260681))) (node (node (lf 15771984011) (lf 117653516083264) (lf 15771984011) (lf 15771984011)) (node (lf 1513271053890756680) (lf 9371729710346070769708) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 13503521126143666995246) (lf 138004682096660) (lf 13503521126143666995246) (lf 13503521126143666995246)) (node (lf 3359031) (lf 96766553423886) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1106053) (lf 3260741) (lf 891803990382395414) (lf 1106053)) (node (lf 103915460010125) (lf 963880284506996808) (lf 103915460010125) (lf 103915460010125)) (node (lf 123709085524113) (lf 1144008871808335916) (lf 123709085524113) (lf 123709085524113)) (node (lf 62129856913489) (lf 96768030367780) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1140957195) (lf 3309935) (lf 9076861025044543668262) (lf 1140957195)) (node (lf 1482805) (lf 8264898028930557345808) (lf 1482805) (lf 1482805)) (node (lf 778323) (lf 1008905279020466228) (lf 778323) (lf 778323)) (node (lf 1117027413064843444) (lf 1044942876092203076) (lf 1117027413064843444) (lf 1117027413064843444))) (node (node (lf 47830836371475) (lf 774708756708950046) (lf 9003056057440805912656) (lf 47830836371475)) (node (lf 1144019320927797406) (lf 8264898036627138740254) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 7852597349) (lf 9150539933640156676168) (lf 7852597349) (lf 7852597349)) (node (lf 2089087) (lf 1130537662861443182) (lf 2089087) (lf 2089087))) (node (node (lf 88859811120682653817520134) (lf 819754099167117364) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 57729796874249) (lf 7379472340983537303592) (lf 57729796874249) (lf 57729796874249)) (node (lf 136905372803273) (lf 137998104690700) (lf 136905372803273) (lf 136905372803273)) (node (lf 3277079) (lf 1099005860212703240) (lf 3277079) (lf 3277079)))) (node (node (node (lf 2483101701) (lf 3178833) (lf 7674593222366639472676) (lf 2483101701)) (node (lf 1360147563759845390) (lf 1008922875703066708) (lf 1360147563759845390) (lf 1360147563759845390)) (node (lf 64327403610133) (lf 8855446056262632734764) (lf 64327403610133) (lf 64327403610133)) (node (lf 132507057856721) (lf 1130538757407031332) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 17043571204103) (lf 3408249) (lf 1107994371796418630) (lf 17043571204103)) (node (lf 65424633258007) (lf 9150368766067990708240) (lf 65424633258007) (lf 65424633258007)) (node (lf 6510338135) (lf 9371909858729212428340) (lf 6510338135) (lf 6510338135)) (node (lf 140204444672243) (lf 1130531063107223622) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 157232243326990) (lf 1116979577059827742) (lf 9076861061328427384936) (lf 157232243326990)) (node (lf 11953868501719538221060) (lf 7379481342685233922078) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 15906676901) (lf 9371954912317672259668) (lf 15906676901) (lf 15906676901)) (node (lf 141304358904033) (lf 91262015422472) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 57727112224777) (lf 1008905283517022260) (lf 57727112224777) (lf 57727112224777)) (node (lf 15906611409) (lf 963862685005905960) (lf 15906611409) (lf 15906611409)) (node (lf 15906726059) (lf 1130494775464869902) (lf 15906726059) (lf 15906726059)) (node (lf 3195173) (lf 936845488912203788) (lf 3195173) (lf 3195173)))) (node (node (node (lf 4764803079) (lf 3391835) (lf 7674737337554715590692) (lf 4764803079)) (node (lf 8781505959783715618958) (lf 1080981565829988419) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 65426915254343) (lf 900815587818078254) (lf 65426915254343) (lf 65426915254343)) (node (lf 7986896947) (lf 1130534359494672422) (lf 7986896947) (lf 7986896947))) (node (node (lf 11745353871) (lf 3408255) (lf 140753059053672) (lf 11745353871)) (node (lf 2039991) (lf 9150404794865009737744) (lf 2039991) (lf 2039991)) (node (lf 1585320401457315920) (lf 8265096208204882935862) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 9150697582724241866934) (lf 1130537660848177232) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1400995) (lf 1008898686447255592) (lf 1400995) (lf 1400995)) (node (lf 12027664485213765386246) (lf 7822239229252087496734) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 16040927463) (lf 137998238859272) (lf 16040927463) (lf 16040927463)) (node (lf 3326211) (lf 1044926379994693640) (lf 3326211) (lf 3326211))) (node (node (lf 1400875) (lf 1080963977066709046) (lf 1400875) (lf 1400875)) (node (lf 14966907023) (lf 9150593959243499175976) (lf 14966907023) (lf 14966907023)) (node (lf 15906676909) (lf 90170355646484) (lf 15906676909) (lf 15906676909)) (node (lf 3244331) (lf 891790796242731022) (lf 3244331) (lf 3244331)))) (node (node (node (lf 9740061023700435124228) (lf 3342691) (lf 1153055656032239652) (lf 9740061023700435124228)) (node (lf 1080961229026295952) (lf 1117024657037197379) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 135254830145734) (lf 9150539919346505515054) (lf 135254830145734) (lf 135254830145734)) (node (lf 8121131061) (lf 129754184507500) (lf 8121131061) (lf 8121131061))) (node (node (lf 114910844559501) (lf 900827137522073616) (lf 140750642413636) (lf 114910844559501)) (node (lf 2056383) (lf 8855391997673941401616) (lf 2056383) (lf 2056383)) (node (lf 1892581) (lf 1008922871206674496) (lf 1892581) (lf 1892581)) (node (lf 141303956300009) (lf 1071984265065775208) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 125906229502117) (lf 954857689941966892) (lf 125906229502117) (lf 125906229502117)) (node (lf 57729259987013) (lf 9371846796239801221150) (lf 57729259987013) (lf 57729259987013)) (node (lf 62129453998121) (lf 138002668584968) (lf 62129453998121) (lf 62129453998121)) (node (lf 3195149) (lf 107758045659144) (lf 3195149) (lf 3195149))) (node (node (lf 59926403964941) (lf 123158389325888) (lf 59926403964941) (lf 59926403964941)) (node (lf 12396716473473078722576) (lf 7896017206044386557996) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 16175194343) (lf 90170355646486) (lf 16175194343) (lf 16175194343)) (node (lf 3359035) (lf 936826793724870670) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1597573) (lf 3211591) (lf 108863462883350) (lf 1597573)) (node (lf 8707709976289488486564) (lf 1080973869248479299) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14430150867) (lf 8855337969871575646252) (lf 14430150867) (lf 14430150867)) (node (lf 1657386792662138960) (lf 1130512369127571492) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 3020005381) (lf 3457393) (lf 936856486444400708) (lf 3020005381)) (node (lf 64324987297813) (lf 6641602564839673528336) (lf 64324987297813) (lf 64324987297813)) (node (lf 2056413) (lf 7822320306140008218676) (lf 2056413) (lf 2056413)) (node (lf 69827109511271) (lf 1130534361507938372) (lf 69827109511271) (lf 69827109511271))) (node (node (lf 10256632915856606773254) (lf 86865915412510) (lf 9076861048134287851600) (lf 10256632915856606773254)) (node (lf 2621505) (lf 6641602572536254922782) (lf 2621505) (lf 2621505)) (node (lf 7315693637) (lf 8855446071655795523656) (lf 7315693637) (lf 7315693637)) (node (lf 210015244632158) (lf 1130538762775740532) (lf 210015244632158) (lf 210015244632158))) (node (node (lf 100616656707719) (lf 107214463828020) (lf 100616656707719) (lf 100616656707719)) (node (lf 114912455614661) (lf 8264925063722461151272) (lf 114912455614661) (lf 114912455614661)) (node (lf 9150666052579048063176) (lf 882790748511567884) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3391773) (lf 140753326931976) (lf 3391773) (lf 3391773)))) (node (node (node (lf 4630618117) (lf 3424597) (lf 1153012775078117412) (lf 4630618117)) (node (lf 97318524477583) (lf 1080980466318344259) (lf 97318524477583) (lf 97318524477583)) (node (lf 134704470319301) (lf 9372026947921477763116) (lf 134704470319301) (lf 134704470319301)) (node (lf 141303419314385) (lf 138000521805862) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 25840603750407) (lf 3539321) (lf 1062963873080770640) (lf 25840603750407)) (node (lf 1396180759362289686) (lf 7379508356586416799760) (lf 1396180759362289686) (lf 1396180759362289686)) (node (lf 6376054815) (lf 9150666023434607001652) (lf 6376054815) (lf 6376054815)) (node (lf 140204444672183) (lf 1130534361642156102) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 999903581552459918) (lf 1144021518340046878) (lf 1153052362329145452) (lf 999903581552459918)) (node (lf 14295834821) (lf 8855220868584682405918) (lf 14295834821) (lf 14295834821)) (node (lf 9003074085041038983332) (lf 8855446079352376918102) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 141304291852512) (lf 96768029392904) (lf 141304291852512) (lf 141304291852512))) (node (node (lf 1333122667058085896) (lf 1116991671687995444) (lf 1333122667058085896) (lf 1333122667058085896)) (node (lf 14832672909) (lf 7822320299542938452008) (lf 14832672909) (lf 14832672909)) (node (lf 7584194667) (lf 936833944174329870) (lf 7584194667) (lf 7584194667)) (node (lf 3326245) (lf 1098975075497836556) (lf 3326245) (lf 3326245)))) (node (node (node (lf 2617434119) (lf 3375457) (lf 8781587017975575740452) (lf 2617434119)) (node (lf 132503030849709) (lf 1117010368419266646) (lf 132503030849709) (lf 132503030849709)) (node (lf 65427317907479) (lf 1080959575597252654) (lf 65427317907479) (lf 65427317907479)) (node (lf 16577880243) (lf 140748629696550) (lf 16577880243) (lf 16577880243))) (node (node (lf 44531361898509) (lf 92369916026920) (lf 1108016362028974190) (lf 44531361898509)) (node (lf 2039977) (lf 963849490866372624) (lf 2039977) (lf 2039977)) (node (lf 15101321425) (lf 9371909859828724056118) (lf 15101321425) (lf 15101321425)) (node (lf 66528440393833) (lf 138004279394392) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 29140078338053) (lf 1116985074618228776) (lf 29140078338053) (lf 29140078338053)) (node (lf 14430052551) (lf 900806791725056030) (lf 14430052551) (lf 14430052551)) (node (lf 16577847527) (lf 16844505096) (lf 16577847527) (lf 16577847527)) (node (lf 3482023) (lf 107763951239176) (lf 3482023) (lf 3482023))) (node (node (lf 3154468875) (lf 109955995140131) (lf 3154468875) (lf 3154468875)) (node (lf 130855843971214) (lf 6641611587432091074604) (lf 130855843971214) (lf 130855843971214)) (node (lf 62129856929839) (lf 16845766676) (lf 62129856929839) (lf 62129856929839)) (node (lf 3391789) (lf 1071934784021905422) (lf 3391789) (lf 3391789)))) (node (node (node (lf 9740205152083120300038) (lf 3228009) (lf 96768164036646) (lf 9740205152083120300038)) (node (lf 3557187603) (lf 6346391609265000529936) (lf 3557187603) (lf 3557187603)) (node (lf 53332287348809) (lf 9150548926545760272430) (lf 53332287348809) (lf 53332287348809)) (node (lf 7852433461) (lf 134152231018612) (lf 7852433461) (lf 7852433461))) (node (node (lf 1543675923) (lf 963849490866135056) (lf 8560226107782356140102) (lf 1543675923)) (node (lf 1400987) (lf 8855401004873196158992) (lf 1400987) (lf 1400987)) (node (lf 1876131) (lf 1008923970718318656) (lf 1876131) (lf 1876131)) (node (lf 17249018101) (lf 1108013062084804712) (lf 17249018101) (lf 17249018101))) (node (node (lf 8412526037914533249156) (lf 1008900880973791267) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 44535120453641) (lf 9150539910550412492830) (lf 44535120453641) (lf 44535120453641)) (node (lf 108807456308923179341512744) (lf 138004279394312) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3244303) (lf 108857557303304) (lf 3244303) (lf 3244303))) (node (node (lf 1351139264859291660) (lf 136347495432227) (lf 1351139264859291660) (lf 1351139264859291660)) (node (lf 1712273) (lf 9371756731943835041836) (lf 1712273) (lf 1712273)) (node (lf 16175194287) (lf 107762541953046) (lf 16175194287) (lf 16175194287)) (node (lf 3522875) (lf 9076861011850404134926) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 1597575) (lf 3342663) (lf 135251742343190) (lf 1597575)) (node (lf 8707709976289488437388) (lf 1117002666804314179) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14430134419) (lf 8265096202707324796972) (lf 14430134419) (lf 14430134419)) (node (lf 132507192107217) (lf 1044925283906158628) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 11610988683) (lf 3309941) (lf 1098986073030033476) (lf 11610988683)) (node (lf 12148170917) (lf 9150359758868735950864) (lf 12148170917) (lf 12148170917)) (node (lf 1826971) (lf 9371846808334429126708) (lf 1826971) (lf 1826971)) (node (lf 69826975260759) (lf 1130538759554515012) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 10256777044239291965446) (lf 954849988058570782) (lf 1099005860212703320) (lf 10256777044239291965446)) (node (lf 614467) (lf 7822194193255813709854) (lf 614467) (lf 614467)) (node (lf 6778560549) (lf 9372026963314640552008) (lf 6778560549) (lf 6778560549)) (node (lf 141304358756543) (lf 96766418583560) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 8486322024707362447522) (lf 954862082686615587) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1044949476249747652) (lf 8264952085320225423400) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 9150666052579047833768) (lf 1044920335097200652) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3522845) (lf 96766418649100) (lf 3522845) (lf 3522845)))) (node (node (node (lf 11074117765) (lf 3473751) (lf 96768029818916) (lf 11074117765)) (node (lf 131403519221903) (lf 1117009268907638868) (lf 131403519221903) (lf 131403519221903)) (node (lf 134155184283858) (lf 8264952088618760306734) (lf 134155184283858) (lf 134155184283858)) (node (lf 9445818464107210014928) (lf 1130517866820010022) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 9731956871) (lf 3391869) (lf 140751448440912) (lf 9731956871)) (node (lf 16577454263) (lf 8855247882485865283600) (lf 16577454263) (lf 16577454263)) (node (lf 17114603743) (lf 963870381587300406) (lf 17114603743) (lf 17114603743)) (node (lf 140204310421687) (lf 140754334302278) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 15033680016) (lf 819747502097350696) (lf 15033680016) (lf 15033680016)) (node (lf 125907571875973) (lf 7379508364282998194206) (lf 125907571875973) (lf 125907571875973)) (node (lf 7047274567) (lf 9372026971011221946454) (lf 7047274567) (lf 7047274567)) (node (lf 3162371) (lf 90165859352584) (lf 3162371) (lf 3162371))) (node (node (lf 11879653543) (lf 100059853537315) (lf 11879653543) (lf 11879653543)) (node (lf 129756332327052) (lf 9150485872852442087464) (lf 129756332327052) (lf 129756332327052)) (node (lf 7315693613) (lf 1062934733740933134) (lf 7315693613) (lf 7315693613)) (node (lf 3260711) (lf 1153049057351761932) (lf 3260711) (lf 3260711)))) (node (node (node (lf 11208351879) (lf 3490145) (lf 1044925280483475492) (lf 11208351879)) (node (lf 97318390276241) (lf 1080987066810892384) (lf 97318390276241) (lf 97318390276241)) (node (lf 103367511432038939215151126) (lf 7896107279136445759534) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 8121131123) (lf 108863463579718) (lf 8121131123) (lf 8121131123))) (node (node (lf 1225023080250851336) (lf 756694357259911184) (lf 7674737355146901635140) (lf 1225023080250851336)) (node (lf 1564861) (lf 1143993478645547024) (lf 1564861) (lf 1564861)) (node (lf 17248821457) (lf 9372026953419035902006) (lf 17248821457) (lf 17248821457)) (node (lf 13872496543863466164312) (lf 138004682096728) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 88255274378863047984037892) (lf 878297596391964716) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 118210990497927) (lf 1080950779504230430) (lf 118210990497927) (lf 118210990497927)) (node (lf 16577781927) (lf 137999849668616) (lf 16577781927) (lf 16577781927)) (node (lf 3490055) (lf 127555160834056) (lf 3490055) (lf 3490055))) (node (node (lf 11611234443) (lf 116559171977280) (lf 11611234443) (lf 11611234443)) (node (lf 62128917192777) (lf 7895990184446622285868) (lf 62128917192777) (lf 62128917192777)) (node (lf 69826438324271) (lf 127553751547924) (lf 69826438324271) (lf 69826438324271)) (node (lf 3457327) (lf 1153011674090078222) (lf 3457327) (lf 3457327)))) (node (node (node (lf 2885787659) (lf 3195245) (lf 140749300875302) (lf 2885787659)) (node (lf 92487031301390908245950482) (lf 7895918111459421437968) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 66526963769429) (lf 9371954891426951331886) (lf 66526963769429) (lf 66526963769429)) (node (lf 136905641205973) (lf 17181311131) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 115460667555987) (lf 1008885487811190800) (lf 1153049061244076102) (lf 115460667555987)) (node (lf 12685058221) (lf 9150593946049359642640) (lf 12685058221) (lf 12685058221)) (node (lf 1892515) (lf 1080987063388209216) (lf 1892515) (lf 1892515)) (node (lf 2089211) (lf 1071986464089030764) (lf 2089211) (lf 2089211))) (node (node (lf 25841275035655) (lf 1144008874291871788) (lf 25841275035655) (lf 25841275035655)) (node (lf 48933703852101) (lf 9150548917749667250206) (lf 48933703852101) (lf 48933703852101)) (node (lf 136905372803303) (lf 138004682096648) (lf 136905372803303) (lf 136905372803303)) (node (lf 3457297) (lf 1044949469739221000) (lf 3457297) (lf 3457297))) (node (node (lf 130303739125925) (lf 139648916504640) (lf 130303739125925) (lf 130303739125925)) (node (lf 16175079633) (lf 8855256905078282829868) (lf 16175079633) (lf 16175079633)) (node (lf 17114718439) (lf 138004279394326) (lf 17114718439) (lf 17114718439)) (node (lf 3440961) (lf 114361021104148) (lf 3440961) (lf 3440961)))))))
set_option maxRecDepth 524288 in
private def p39437 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4a463fc881f06a14a3e18e834ea51b0c7440d834e88df0a3c345446d88da126c237528b882e11aa944c6510a621422943c42d066545be191916ea50b012c08e800500e94a0e0188074a5030ac4937527f805e00ac7d2527d863a0d4c08c927ba4c6206a93cc54908b20d4a92bd257009e49de43c807524eb21543b452738a4a1be42ce527180a201f4006526f828a49a2936c7bd0eef22943bb526ba44a01d2934c54100ae063a933c6510dda1b3a932c7bf24c722343c75261a2ae04c292fc4c106ae119a8d4c0632351228e262846a8d5713b435588671176228a92ec4c70be61c828ddc30b2375496e1ce85270b2d496635b8fc89f6b052c01f81709f6712cc8fa468f9f663ebc3078fb48d131a3c27986888fb322643ec52578a7e15e292ac1d10459494e29a8178a4a30214054524f8ca21a1a926c6510a621a1a925c2bf05760bf2924c507004d491e27784f10c0d45a68b4822ca48b1fe443d52438a5a4652920c8b9102a0d420afc143006a07c40af523f810a034291ec6ff0e6d1b46328868a8d9b1b3427d86d0a47742dc85c860b216906960a6855f03491fde46a82dd100e1fda3f5c8b30fd548e62ab87190d9548de23486c8a46b106432d5233829e077c013521b809e486a918c01d0a1148be2a68351863a0d42916c23d0e3a181a915c31d00b60d4a914c7b3113b223444e5227829a156c2845225a2d61d82911c4bd07a94886337866d1571487e45d8762a43b45ac439521b863a0d4490cc073242f205445c8760a42b0e3c1ba8d6aa42710cc908c8c3106f22cc41b520f8a121c0432a84a4a41b153c2cc520b801a1eb445c873e917f0b743fd88cd0fdd1d4e45f87532413216426848b191861b8c3aac7551161481e18d8330a40b22e440a520389320ef2900c14302bd194e3808652a3ff0c6c2888381066147f63b887b08ca7194c25251fb8a220e142bc51f9898a04da8fbc4cb061a1c9a8fad02309a147ce25583370779479e37f84c30d8e1c928cfc4af204b134c811c31710be2184401501188be20f43d24fd789a210bc0934fd5883e0f242344745801a1d143a14fd38dfe1abc392849b0cb53f462698fcf8e2e3f368aa88569f970c2c39447b7908e1d9a21cc51302bd019e0258067009e0134807901700923f3c11b80db2046034c21c87b720493f2618387228f6f18f413744398096019c027804d201e06fc80b406781b6012c0268049008e019c80c90111fa205342b087b680cf012c02680491f92019c025804907920f1c7eb40678ac20534023843900ce1ede0df81a080cf10e40258049008e08dc03386d50f6e064c7e38fd505823f6436d8fd29f8f18ec1cd859e80cf10e411b806500ce012c02491e703263f4c16082cf1fb23f1c5df854307360e5c7ea8fcd085a467a21cc04b009e01247e54437886e10e425251f1899a04fa8f7c14d0aaa07040d044e58d5a13942bc51ed8a4a16628cfc0090002467a8f5c4ab078147a6216874510160cca394c6ff0e51479e025804f0092011c0a68561034606fc7e551df8646477a8f2c3230296010c01351e3882e12928f0c4fd09de477e1f88346a3bb18dc8584dc58956129244fc8bb0f09221e45c88868e9b1d3444f4dc39b8a370c25251db90aa20428b8c63b22e13f261e48fc8a3b3137c09f47af91761eba3dbc14d0ac206fc0d147518ea21eda8ebc0270117049404551d581a604fa11ac23504660bf28d9d1b30665467e2888579232e0cca423c88d108d1e868cf87a0a1af14ec29e90d69fa33f4411b9010a3a712a41f983bca3a305b401351cd879247328e1d1c30f41473e2e9824c8ebb1e843ae885709a53f2e80b83c91f9547361e3824ca3971bfc0d2855b0abe1ca28e4c14d0349471e30291c5819e09328e1c8cd10ad47060ee824ca37f12ac21e51bda346134a8ddc6ff098e181439351b9829a15840d251b7895210141de51b5882e110a406c80d0ee322943b851b3821646c640791af911a1e22440c8a5110146b63288684a35722ec40551a98ac2068a8d3c881114a203241dc8cd107546963cb88588faf23043eb51a3a2c221628d0c83b233f233445e483d8eaa20f28cec81110aa1ed28cdc80b117621128ccc7e511661e62391c6ff0e45465e40588bb10e945462e084ed22a221f28cac5ad0ba1464e3f288b3118546460ee8248a31f15442cb45a189de1b2a2cfc59f09de1682139c21505fa054c1398298a31b4514463518b811a16d48c248cb8aae1b2a449c617119623344494897868611123abc757112d46268aa88bca30f053c0a882fca30b077410d47b98f7222e440451838cde1c223e6c7fd0f2f23043cb4781a2ea0c4a3acc7590f011d063a087cd03b51f8e46087e2a3030c9c252517f88ea105421a5163a2c618628bec65d087d45ee2de870aa2f30a048bbc1dd05fe0bf28bad1610ff945ce13a82b6a2e3072c137516f8a620d1a8b6c7ad22d722e43dc480586261d6e3ad880490cb1d0443284eca2d31c5c46887df91321f7a8b3c30b0e691f6e46687daa2cb105c21f46158c2a1c2c8b1c89522c3230445f515f862e4576099915b8ff6456646687a0a2af234c3d4c8610f51455646688caa2a70bfc10b5151917221928a7c317229b232c46687faa2970c5c04a91499006451e09491458eb21e728a1c095228304a406e879711821df289fc4b30261) (ReplayFast.packedGroup 6 0x3ff480580f7085a042a98cc553247e09bc133813507a218e40fd91f705764c4e32b86caa5631524119806b00ca4ac482752f78a4e1662958d02f0a9a0c7481e8145034e41447fe900b01ee11449588353209a205c40e881b0a4e22ec42a888d10ce202c447878f023a0aa415892a320b641542a892bd0b324bb436552a981ee047294fc0f7021508ce2a481a701a605342aa81a103460c0c81e82331c36386415c82fd04124b84138505da54e415c2aa814d034e0684110904f25ee41742a2931320a94a5644785e68a9315240268049255240ba935c1cb25c2167a2a4d29520b61524817900b2566152c0a282b124d6063a2a4d2b30a924a7c82752b581aa4aa681e927f1fb94a7e81e807503824bd4826831b25521d8a93fc23723dd15262a492b500624a7c93f531789fa4c5627f80268a93013c94a905b20aa1524817900b257f0c74158927925924ab6956881ca56b4a5482d804f256a4afa2a4d29520b6152402783490aaa40f48f781c1254e088482e9057262720742d28855111e179c30492dd8b32167c29383a0a57f15241a85295a52a40bc95f904f25ba0c942a88e1b1c3200c493f904d07320d9c231846526230edc25252dda0a2013496e52e78a4e4b9a987c46309494b7696e8074a57f4a54817804d257e0134986d2b300e94c2e26084a4a51b1e3c446928ca61348bc95ad2b510294b0e2189058a52b4b0c8279051252a4bd4826900b063600c402580750ec622ec40592970666416421292fd8a4a46b2961c14d0aa2013c94a81a30552402c97e8075000a4144228811d0f1e223440d92c2a5fb013c3b587f9103e4b0e81e905da54e415c274c54506a10d3e45d880b252d01e6829834f25a64b0c0d3850b207a01e42a992f50b324134318851720a901e603c92c320ba40bc81e81a709d2413a948d2910f8513a682d804d0a1613a427192e90a9e415c82892bb103a21543e0930925c24bf2984d05b25ab0ac48054079a5864174817804d034e142c27384e30aa24bc42ce90550a2a145c82c904d07324144827807924ce111c96a8352a0bb4b0c2aa905d20a14b0e96992c2a60f1abc2845305809e4aea981c4c70e514b0e981807725854c0e82a8517209a4b0c97fd2db25e94b0e827804f20a2000427384e30ed61fe440f835308a2402a1a7d05325860d3a979c3990b354b0e96992c2a5bf012c97952c3a586148c0d392ff0aa64b7a980c7f911554bfe96192f120b6069c827804f207a18c42cf905107424aec40a88b90ec201c41dc927ea5fb064411082271fba4bee073826ea5f322ec43384eca5ef148c0d392dea5e3148c0d3855125bd4bae0a681a2a5874b4c961474d8e9a2042961d2c30aa6069c82892f5209a00c497b902f009a4bac2cc852525e2416297bd2c320a2154c82e52f58aa60e64293859ca0bb05340d381a1207a08dc7ee804920ba149c292904d20b24bce01892f1a52e4b2e90f8070a0bb4b2c82e52ef8b3e4bae970903ca5874b4c82792c30aa2416c027905125764b5640a88b90ec24bba961d05520a2069c81e804f25d64b54817854d00f2051402792c325df4acc03852ed8e1e182431390570b4a178a961c31d0ec61dac45d87f910ce207c95e92c306a501e6154807920154bae82d92bb102a22e43b080710062413429392e880f3013c18e845100f20d4a974c59925c318e482e52bd89e6192c2cc84ed0c4e4af296ac04f063a05342aa81a320160aa4160905b24f2116403cc815103622e444687610f1e01c4002811c80ef4b542a9852325c1000603b800100f14b9e1cc8596a5cb0b040d152e3863600c419952e1a5b6166296fc59925ab18b482e434fa0a60d3c82892d5205e013403b92d325bb4b743b188bb10164b7c96d8bbea5bb1d8c45d880b25ba4b7e1cc92d920994b762a986d525b24134293859d25b7072c81e52d9863600c496bc333085a3ff296ad0510aa605340e1900b0346012c15482c100ee416c3b0845311721e2c08e80f71ff94b4e37d905ca5a31e5c3d152cf83ca0bf290fd21f10154b360189296a59715540e086390b314b260a2854d031d4b1e2a4921aa58b0c740a2854d031e0d4c15492c3888e1b3a960c81d255a063295fc76b0ff2207c91752bd8b4a415a5e5c2cf17950d3e827804f20a201dc3b587f9103e0d3c80552bb863a15242278352869f0c74228834ea54f08e48f751e99e7a47a482a80d3254e069c0d6806d207a40bc95d8063209e14fc18e900b008e007400f8e1b20a211441a9881d10aa21e42b986d50db61b7482d905920ba19442af82c12472067c94482330b654aee304860b04de08e482b52a7a54e4ae61c89050a54f415402392b900c640bc80585411ffa00b403a876b0ed21fe442a887b0f8215e42bb86d50c12182c82b92a720b94ae6959904f0a7e011c95bd29300e94ad645c876100e94ace0168ffca3d3413479e8389008e4acc031902f035a00c418d807520a23ff48f4876283f708240fd82fca567413c29f904d1e7a0e24018804720164ac618d90511ffa1144216835306664abe8d58816a55b21543e052ab8f764aa645d880b06614a9e0a2818f25020634154905b0442155c38c9239254b140430352a3877241340188330a543143482a8511253f0ee4826529d8a1a15e294dc5792533481443952978636146c2158332a52b070481e52938ed6)) (q (ReplayFast.packedGroup 6 0x1ec0d6902f00be3f741be831d24f2116440b92b31176035440591e91f49139e79e80f7000a413c1be831d00f606b4817814d034e40f4272905b24f2116440d888d0f1e047415492d9034513960a6905280f73cf400292b91e7a1394817804d1ffa402c81e8f3d20a22f2c40a84e5205e1e14002854125ca4134961876b0ff221ec2bc8447253a41541dc8fa5028a1da442a87c1031a0884273876111721e2c3b188bb0e8600b407b800d023249c403d812b1fba018407380d08f0b001436a86db0dba416c82c900b0f0a3ff2272c8151796111c828903d1e7a06fc2724785800a00b496180f70ec622ec4058785250e4134976c531235a1094926828f02154a1e18d8511250d20565e584471e7a0014827831d0a7e013c1a9881511721d8498652e9825604fa5e5d00b179640bc9768f3d20a2012c974930c8f9b1f3418852e9800a15043b587690ff2215443d87c10af24a04287905b25d241625e5d051207a00142b181bf1796413c1d2845117714bb68288f3d2016001436d905b0dba4164973902f009a4c34974c00525ce40bc2a0876b0ed21fe442a881f0f8249bc15492670aba413c955c31d25554b9e2af82c124cd4b96018927723f54b860a2822703194b7e218833386360cca96ec145031d4b6e11c83d6a5b306742ad823707ad4b060a284e9044e4b0296bc53f25254a8e38c86c8a543035403951e99e7a001495092a323d14b5629591aca50b14fc1a844e5800a0e440a691a90552139480587f90ed61e4c94244e5915621ec00282a90582416c29e86db09c94b4e02592c300ee4aa25e5c005029a46a4160905b0db6114c5e552c3805a01d2064c0c9004d4aae2288352a4d7053416091a8a48b012c80550538abe4b927e8c76b248a15da445d2450ed522263028fca90ff487c03a4005a0a64b4c002446588ca4c3a002c00520a621fc1b492ee90ff4b6c82943cf879e1292433c5a50bce13b444488bb10cd2076255843e8017002c05d481189623f423f7c8bb10fd1efe28d84310cf11dce05d85e591721dca1afc8a511150afe2f387c30ff2224215dc8cd0fde0b7203bc78f111a1d9a002d05300ee011c40e806300c240bc8058f3d1fba051415d86d50de61be4828905b20b20ac42a584530c9a1ab445388ab111a1fe43df87670f26064408e811f000a02cc03842bb80c23f7479e900b00c640bc2a9804720a240f40e592f5209a49ac1af82bb20b60ac422992e90636142c1198ffc85770c6c0e582bb0c62415428b92d91022202c45d88550f76222443685e48577072c70d8e190b3213cc95586cf01a6035415d82bf1f4a07ec13852bd8aa64b9a95ac0f7085a00ec0855295885e122240ed053103a01da93ec2ff054d415e25e84e091531944364481da09e415c817854d1e7a49f436a86f30df2414482d9059260a113c326881d10aa22a496a86aca4fb415c817804720163cf4827854d063a41442288353102a22e43b09295103622343c7881711761e147fe802d01ee047415482b120b60b64147810b084a10bc93e91ad20b14a560d3930ca4fb149c29292c32099415e023805f20ad206640c84e8a0af402c79e904f20ae1b5437986f920a2416c82c8451260a205445c8843091210bc7fe50579fba402c0e18555209e414496e84510c124ad481e86270c62415c82a8ffd0a8a13a42d280f7103a49f442a80b325294ad68058f3d20a211447fe92b3805a4ac6038876b0ff2207c94752ab8a4e149482692df20b101de03b8f3c888b05348d444418882125422251a78e9a19e282ec0f7085a047424487930ff2212a1a3c323068d206605d87771031223e2a885988f130b8c1234233807610b407b8333023a202403cc8b90f1501de8298079111e154c119850b00ee1be482c85150a3641548268399207a072c3c44077911e08cc03b90550a2e4bfc826488fa5a6469c82e902f209e013c828888f20b64aec227881b1ffa402c44680f705621e3c08e488fa07a069c02782330a16139c271855125e2166482a851520b21944805845106a6207440d8855111a223c3c7900b0aa24bb47fe86cb01ee0aa408e51b38442179a82ed04f234e40f4027905ca34f413c959804f0466138c95b4233a5a608ca3c4c6310b351526405842d11762114246423381a615240d3806500d608cc7d280d5256a40f47ee902f028a1e2497a904d20a20c6c8d982a9257a416c2a591a704424aac0c851a7863609bc31890550662469c95852bd828a069c97892d920aa204442a88850f824ac4110823f0322151c82b52b184de099c304862703d6415c94fc5a50b811e261198fa50a924ad4817814500d60194827854d063a41447fe900b08a203dc1a9881711761d0c047800c846715240358065034e034c119903d25621e24828902f20b6152c97a904d063605148d982a9253e08840c887bb1176202c96b51b386360b6414790511ffa402c07b842d23654a7e970826e8f1315240d392b125ea413418d8553046640bc81e806b00ca034c70d8e1925e2415482892d91022203c42a888d10da1f04447878926323f742f2859904e2149482c842b257a0b641478ffd253e402a95ec2bb057e07ea2f2c1450c12189c82b8547044e169495e81910bca0aa498d531981a64c6298dc70f0d954c6682892f5209a051470d8e192632088411f90570a8e064415482d9051e) (q (ReplayFast.packedGroup 6 0x13bc9acc17702ea0a849abc1f905f94d560d38f951e0e3c1486980eb205e423c0d490690a5205dc0ba820303f20a7c17e823b22e14d4e01580d5268d4d462a2804f0056036c9a7d34506a108d60d391351f2a3c1c782823520d206bc0d4802f225e423c869902f0aaa3fdc9a781eb0412068c0319101265a015440b91ab0f5e4d1c06980d9222e18ec137819926a2166416c850b051e058a9a8d32d0df2449c89c929726554cb67ca837706e24cb29a3c049268d4d3e7ca823520d2434c0d7912f034e4d360768271269718e489d534981de18ec1384235834e3e5411a908f035a434c8978205266908d60d38f071e0a434c107c20f040a05d47da84ef09e20a7c0d182350032067c0f482bd05f94d1e02a9345a42e01c2107c2a1041d4d0e39f93418eda026299fc351255e481a99ec53302ed4cee249846aa6730bfc8c25337814a0efa99ac52902e94cce20b930aa663204c3a88160a65f10b4199420f841e05c2996d11726570eb487947778a9e1dda994c53502ed4c9e31d859aa64b14d40ba532388a2449a990c0f700fa00cc03dc31d00f6213298fc03b063603dc45292b4a63b1ebc0b047b3a35e1eca98cc03d0a2615dc43a91ab240d20364068098a61f15040d6818ca61b1d8c3b087af22d60584900818d25ba0a443f4c1d10f9e1fa415b5305809a06b4961530195f22bfc2388af0a5ff173432152f1877a4bbe24983d2a5db09142ad91c89167091445952ab8842195c07f484d80b24aaa356c64d252e1ab4426880e840308042d792bea5cb13443f98858a5b7183c82252d98512414296ac1e50a114b2624d83d8a58b127c1ea52c1899204da95fc08703d14ae642792b3a32e15ca956c54f0a46186c2cc52a38a46166294ec42d09114a6e246919b065d4a26313920ca50f46ac93fc03b085a0cba93dc5250aa21bac2cc5279860e0bf2938c62904dd49a695d844f24d149b63cb8126a4d3206c423848a8a9315244275265894e10f292ed2532089495e087874485470d4430782a2a4a71944374880aa48b4814826432da3360cb291bc4a9077548d601b91fea45f146c199522da07e114c82451f989920c1409b457b8af602ea454c5510de616723bbc6230b2d15f62a886eb115115ee3bb874689c715f4271857aa3ef01f43a251e990e615ca8f3c52d0781472e14580fea373132c09b51a99c2a385c25251798a46186c2cd505d8a2215da82dc55906cd38669569058917722ec82648cd89360f52460c0bb24da063245dc81f0f86063245cc2391167156c0d048a789260f52452d1af001922662b08366912f154c1b3488d8dd24bb2438c05b258921be2af9236834706fc0d1486d86fa495a198c31b066121ae2a292c090d305348e5486186464a2242fc05b257d215618e927890a718a49164439828610e2428c4ab112d058e0a1816282bb050c0ae416182860582196c31b06590cbe18d832e866b0c6c19a4191828a06421a9c31d06a506360a2818c86ab0c741aa484f870a3862403c6e925a91eae40387aa8f3f201c3cf47f590c21fd202ec86100b91fe6430885e8e931fe43a4474f8ff21d3a3bdc7f90ef51dae3fc876a8fa721543e9474b90aa1d2a424c85510911e4642a8790904b226441247c991321f223bfc8990efd208e45988228fcb22cc3f247f391821fca3e7c8c10f9d209e46688268fcf23343f3427f911a09fa426c88d114d0ea645283a88ebf22943af4833914a20ca3f8c8bb0fe11dbe45d876e8fc322e43f0473f91721cfa290c8710a4113b643784ec905b21b4276482b90d613b2414c86909d912464298490904f213424847f590a212423f9c84f09210ea641583a88fe320a41d447e1904e0ea23e9c82d07510b763fa82dc8fa31fcc16e47cf8fe20b7213fc7e104fd076e3e881da8ebf1f3c0ed47498fa6076a02ec75f00b900363a4800c8e8f1d1c006473f8e7e00323a5c74b00191d3e3a7800c89d314042e8405580aa13a282cc05b259141561bd9304a0a7052c92950518e0248d20afc51902bd413e37f925ca09b016c917503d824247e207fc12301fd196e380865a83d3053c0f447218dfe1c82392c6ff0e491c9e37f8726834305340d0419f829a067a0bcc14b02f105de0a5817682e7052c0b94175829605d20cec14d033916ce38185b286cf0c941b3428d82a20a32211c327084505c60a58170826f048409b4889898e2222817c05f24fd402e18391e69ffb1bfc8fb478f80c646e21a6c53f063a4a6c1a6421f870a1e3a0c7c541028a139c0c7421984320b8c10f4fdd8c1615ca7d2c057028a4aa493292689e7b0e149434e1b89820f6270cc03b250d2f2e29e84e7250122ae18191788f3b1e7416e88610fe91f0e3fc87c290f70ae417e4331806e0cc240ac12b06a249ec08b480b8aae4a8a3c9c4c31f951e3e01d91fb232e4a1a3c5c6ad26021e4a273d21d0af10a8e94c857680f71d1440b40059e7a49147fe807b034e3cf400281ad205e139c03184e520b6414436d900b08a60e4481e814d0ac214f48d482a91c32386c0d192a920ba1e4c82687f9109622ac94a84890d5a4164212864b0a620a8c3464785844202ea3b4c14d0582157c0cf44e7a016139c7fe474389920f4a0d1c14d0346068415c823489cf001479e904f00f606b4817814d034e40f4273805f0e86416c160855f25b6067a3a1c0051e7a) (ReplayFast.packedGroup 6 0x3f040349135256e3fdc02a807d01aa068c880908f23ae15840dd878503414ade3b092050ee644d40ae912f0a760f241a891008f673e540258773041e3f0489a815d225e14ec034851324fe445c3d99101252601a43b98f95041e3f04025802b00e949fe015853b01b6183c7e8cfd100e51ece7ca820f1f821ecc0ae912f0a263e540258773041e3f0401591350a7601a403987630ec249d43d785e510f210e42bb81eb21a618241e48ff700fa02ec11080f104d91dce7ca815d0ee644ba8ebc15d225e44d47ca806300c2423c9488ff68f6703548eb420f82ba44bc7ca820f0ee70e44893420984120582107cf95041e012c814420f82ba44bc10790690a2649fc89a853b00d23e5403a87630ec249d43d7916b10f210e42bb81eb0c12183c869911701de1dcc3d9908e8ee705748978f95261e0884136420fa4fe01a47ca87731fee012403a87731fee083c869477381c200fc3b9420f9f2a012401f815d225e44d43b0916b041e423c948c227261d49fe7ca9241805a401a3d9c1bf04e1083e7838f050376083a3b9d251040a434a151c53b054505760ae90d2846b149437a85968347151c01580d5046905760e5815d1f823e540d191170ee6449c1c683bf0a4e44d49a891010aa64d2c2cd41a38346449a135c37106a1068e7ca81a31f2a05747e0802b0f6601a413590f30a4e49fc29c8553256e4402135cf9502ba3f0401587b300d221fc13590690a3e05741988fc08ee709ac83492410ee6445a920c3691f2a05747e0802b0f6601a489a80db00e61d8c8d5877925be43ca3bcc51f240d1dce1b4826b20d205747e087b3226a0e741cd90f32202147c2a2924110120cc2135cf9502ba3f0401580690ee609ac29c855322021ecc95b8f9484d714a413591170c76166c13591170ee63e540ae8fc100561ecc0349135073644042a292b684d709ac0ae83dd077d09ae3b9826b0a5205747e08069226a3e543bc927f222e036c94892df873244047e3c5451f8d4a462cd8263151549fe31d91ef873a166a3bcc529008605dc3b9815d1f8201a47ca85390aa644047e39117073a1de27e3c02b01b6486a3bcc63b05aa167a3b9c5290ef109ae2948f9502ba3f040158175001e09ac84787790ee509ae2948175008644d42a390f302ba3f043d980691f8e1d848b5818d0442089c7fb83bf0c7603ac1354fc79f2a00ac03a806f07060dc406a911723ae44023d9cf95009a0124847902f1fed071e7ca81a38ef20e1c8b8415da00e068c0ae863b01de09c4814820520d207ac7ca802d224e01a40e380f70df244e428e842f052e4804104c7b30215071e7ca804b02ba068c31d8069226a3f1c2cf910106d2151403a92171099068e89a81c1211e151c7ca804d038e41a4017815d00d2068c0c682271fee0f24880932d2611068e7ca802f0f8249d403a9127070e4caa0aec1cb222e47bc89a8f951e0e3c149a68205041241a4017815d211e155481781a31fee440406c934682bb3e5488b91ef269a0814834802f03d601a489a804d0a8e01d47ca804d005e1d8c3b087af22d648040ae92dd0a3a0a3c15491390df20b620d1c063034547be7ca83830ef245c629390f2902b151c02680d9046b089c0398203a44a0632034d1351f2a3c1c78281a700d2003c0148235225e20541018fc1008200fc8799069200e06a428f908f21a6155481781a31fee08240249349222e0364038876323564cbc8934815a1a645c440a90f2a2e3069c2938778902b3e541c391268407434c11a912f0052003c7ca8773211e06a42a39069008643cc80388152202080c3b9908f102a44042a38f95009a4d3a101cf95035241a402190f30a5201340148013034e3c1c78280d301b6035488b8ff70c7645c41388221047607740b6820305fa47bc27d828d05524a440c851ef8b321be48939139252e2024902884d205120567ca881501b6035488b91d787923fda40acf95009a01c43b191ab24fe449a3b9cf95205e47bc7fb8221009201f406a80710ee61d8211ac029001e00440d38f95035a14ec0d7908f21a641a4021803f21e6401c7e08389046a44048148f95009e03dc9a89353222e3fdc11b80eb033a03441548814846b14447ca8389035e41a486981ad211e069c7838f0526be15847fb81a30092035410182a100e205cc3b1853323564b7c89c4069834e44d47ca8f071e0a08d47e0935500d241a48eb912f035a0df484790d326c644028ebc06920d214a40d390d30ef3449c1b48f9506f60e3488091170aa64c9a034cf9500d201b41b48fc1034e3c1c78281af035244bc84790d3029a15548178ff7205201f49ad9101064a018c22281a30342225c15482e30442111c05d877924c6047407a91d6a6b73e541bd9126a6ab3e5401581a71e0e3c149ad910126aa3fdc02480d500e21d8c3b0876f0bca4d8489781ad035e423c869906926c7018c2b081a302e3080c1508170a6c33e5406a807d00924d8483481a9211e434c031878523dd4d867ca802b034e14a40ba81eb01314d567ca802b034e4d7c897935521a6445c81780db211e06a4026906900e214a43b1817723560a9489c936122771bec89d5361a5ea43cc94b9126a6bf01840d38f95035a423c869823726bb15840d0535b834e3e547838f0526a2445c9a98ff726aa44bc0d681af211e434c834805f046e06740d082b9057a)))) (q (q (ReplayFast.packedGroup 6 0x4f262e185c90a114f1e193832508d14f1615993c3862a4f063f587fea77f1c0c25253bd8d0211029ddc40706760e9a9dcc33707754ede25887f2a76b105c21e41e383c609329d9c32307754ec625893611f9a13429d7c4af096233f28d2d39f234a13429d6d39f234a134a9d5c58106ba0e7a9d4c1332387470c26853a7a2aa45649ba81330ba602ac1ed53a5882e4e8e260835708d14e861fa83d8a73f0254094539d896212cc5b1539b87060e047c95399a1d63dcc1c790f0a72f02fc1b183d6a44b489496e424f8d6a130c392424b849e0bac1255395898211aa9c9c72b0d6a413a9c8c6b511114e3e0308366a71b1cbc9c5c5f5270d4e2634490daa70f0c2c39353858626453438a53838fb608a29c0c55f033d4dfe20f80fea6fb0d8c1ea419d80be06729bdc1d102fa08aa9bcc44507ad4d669ac88c2a6ef17749bac4b90e2d4dce2b690cea6e314bc0ba52a589f64a929b7c655084544f6337913ca39f02ac8e747d585761f540fa536da09643549b5c52f02e54da635b8724a6cf05f411453658bba1c4a9b1c27505314d86258900e83ef07440fb535f8cee44ba9adc4030bee03141ec5359906e10d29aac0bd01154d3e3a5882ca69b1afc362934b8b961714284522f896a48ba9a4c65d0e114d1e33b8708a65b054c2da821ca65712dc34c900721a54c36050930ca64f077412a80c50c0a0c2c12653238bba1c5a986c09b004d4c262968346a5e71fd446352ed8f021c2296fc4b9201d4a9e18991750e1544be8978708a5431fac3d252958ab6067a880c15322014a1620d80fea48306a483c48398f3e20e2917c6990e29458e10a852f02ed18662b686188e0b458c382521f8b6a1c2a90bc41708d1475e0be82b4a3270d8c23647ed8fbe1fb28b8c8c70ff2133a89dc5cd014a086a3e8c27502fa1f443ef822aa2731c548ab8132a25f464c14d5127919e445e8b09182a203023410c50d38cda1c22847c7f511a540be3538714a01f1a6c38a5007a3121c527a4c555033d3cce29481729e5f401c799805b00b23cba799d0071e92015c799500780960134027900e9f2b01341bd854d00ea485c1a946f58a4e4bca0e0c5250de904b616b859680d33e549208069025a0f448808f950796445c1bb90d3224e04b4817908f200e07040348f9507a24c24880500780d204b48038f94a24f04b40348f95224e401e0279006a24f04b403490071f2a49047ca912f06fa14fc9499126a26b017c9765127838201d47ca50f38a2600bc3b187610f5e45ac21c8161261e0744834406780ce01d2834c541009a4c3c96e8275205308b43ef87d08deb153c31186f50b31401e1e8910090ff21fc94b4f3d805a4b0c90f8f3c9fef1b7494a4fc1886248ba0e0c12d00d23e540d388b3211e06a40e090689167017c45941c1834e01a47ca81ad225e434c29481c09e0f144c017854100921d8c3b087af22d610e40b0930f25ba09d411182bb0faa07da782c3c70781071e0168387265d05c63fd8316825b3e54803802d02e2423c7fb8049038e44bc0d6854121a6449c1c893050ec61d8493a91ab0f5e45ac43c8f3d261e43cc1108f070aee18248149007038e44bc8698171211e449c7ca8391260a00b43b191ab1e7a43cc78381c7225e434c0768fc102e2423c7fb8f950092449c1c893050ec245ac9878223005a1d8c8d58f3d21e649d443c8541035a15e436e91390a6204b47829068825b01f42a087630f5e05140b0930d052203dc15d82dd0e8a1fec09c831f06420c4c48b812d0fe940a6137826d038a07ac21c90689e0f142c289850f20d244e4782c043256d203629a91d68f67189492d41c782e2423c7ca880d20d206a40168ff700921ecc03a90d30396071a3d9c7b30396434a3d9d0d30f66071e0e391268f6701a43138761240a1d8c8d58171211e1ecc82691008f67449c7ca802d1e0a142c29387b29e0b01a42a7920d0b361be41cc9139252e43ca406c0690a52072486981c18c4e07023d9d32f21e51e160d088ab25d50ae693a806e82e305c4869420f8ffa0c520ddc02b243505c6034855b1fee3e547838f05047206ec0d381a1033e0064007820f0c4e44bc0d79069057a0ae40b882fd03f216c62d881e8841f01a411c855b034e06840319101033e3e547838f05041e13c430384c7060e1c943d9912f0f0a14a4293906921e600bc15c927104d2034c0f581fb1f8201f440687788f6701a411c855b034e0684007819f1f2a3c1c78281af20d20ae40b8935704d1083e03482390ab6069c0d0800f033e3e547838f05041e44bc0d79069057a0ae49ac420f834e01a40e0d13b241906ee034855b1fee083c89792a70382189c031910120521e140dd8761240a44047ca8ff700924c8c94747859f2a0da41b891710b35083e0348ff71f2a083c0dd838f06fa445c1e3910083773e54024815d1f8206ec8348773805e01d20ddcf950376081401f81750a6a4a0c879420f9f2a3fdc0248f950ec2481403482390ab606fc0d0806322020df4942406980d240a20aec02b00924a82033c067000101a63b98f95041e3f040158069009601d43d9906902ba44bc3b191ab041e3f043c29117246a43cc0218f95226a01a43b9804b24fe143c89c850b054a05dc0e290d2a56f071415281768f0b1e1486951d780860d1a3c2c7610bca48148b587b320d23e540258773041e) (q (ReplayFast.packedGroup 6 0x35e402f8e4903523ac46bc94051c4600bc7008f951db1502624f81250242034411f83d2903350046d0804106460f7473780e3280e50147118123024a048403080d1004e206411f823704ae094c77f8e490dea3bac0d5860f12a1501e24c8125015201041dd5405a80236841ee9407280a08147375407838a39baa02c03f09324c941dd53ef846e017c45c93eea80706a4039540187ba12649ffc08d07814ff61c68ed89183089c2a388c0a7f70da403853f9897204ca937c1ad24dd4fd628681ad0aed4fbe24f927f07a5187e0d5800481d34fbc090861f01d24fd230fd3ef0c3e019c0308806a7ef456c18a53f19cd60df472f53efa7de04849f893f587fe04fa9f8c40327dd4d761c483911d1549fe031935c9ddf0e3c28981af24fd36de71381af1ddd366e6db8d9b01aa035c6b64d9b9a9603646cd4db79a9a362c06d8db6a7df187c9f751ef824204fa30fd1ef0c42187430f849f0932048427080f3027d47be310807b00ce186c30f806100be35849f983a523de4fc454553f39c6a06b473553f18c3e4fb403353ef893e0f629f6c0bf01e54fae6b483791ae14fa66c391d982424762452c8a502154d162ad9344a7cf148c2cd53e58d6a119a7cac4511f294f8e0168d8c80f7019c6c9807b1b6203546b0407b808e018402f8d611cbe38d46fa802b028a1534733837b011e01ec07b8dd4a7c30c941e953df8c5a16629eec2f705da049409080d107a209229edc0c501e54f662e983d2a7af3a546f28fc1279a3c329a2c14d03864d1289cc4b922714d1629182f3094616b495685090df21bcc32d4ddd9f824b346ee51fda3fa026298bc02f0056364294ec0170a114866027921920a922363b1806e900f127c1e946d187a203ca15cc04f06a506862d6922680cf019c15c8e6b0342399c36893171bea048c0928d611baa012c07b8807004e0c8c1928e5f0746114450748079b2635840158e6b05ee0b940a58141029a08547078e35039a06ac982893911ae201a033cd93057239ac0d08e670da24c5c6fa82f702460b9424f8125278e009c0a58141029a08547078e35006a06ac02b8d61039a3754033893911ae03dc403c76301221d12368ce67057239ac6c981a1093e128c4038e350da239ec6fa846b111a0da41bc88991cbd223622986db111a35849248123024a06bc70791e51cb637540e3919b253922369249345250d1b4692480290abe35841c886d11cb622346fa4807900e37d298bc38507162f2e72d83ab1cc5201e40383911ac1201e98b85412492364c24c84a3179639ec9a285790dba39dc73f880727ab0d0c21e5345805221e493a80671ac12f2e36d8bcaa62f06b46b046d189ca069c0de80671c1e1d8c8d587af252e0ccc0b08e77084a0a3c29586ed0da122360258391249200a400a849f05da010c7078dd5035e03dc961876324ea227c3d7887902c20a5c73b92871cf61bb432882c1111a218436585ad0e4d4a1e29e86db0af121569a28854a49314442898e5b0086383a5c7c04b1be9238609181250a0a492215cc1230932049415c88e1004e0c8c1de8d93024a048c15c88e1004e0c8c72d8037064a397c28288190342148c3178e6706da2e3c707851f240e20248b592051ac2415473d86f30b32069c0e188711c692e3e5c781c90b312e3e73383251cbe0c8c72d849f0932128c37c86f31cee10ec73d84670856113c51648e18342052c17282f7042a140c29188e10ba120660918125262d0ae60d08d9305724a1c0d38819171d4ea69a290549033358472d8e67070e20624aec3870ec61d848d59205259a415473b86eb1cf52066317852310320fc42cd481985ee0bb42a785550aa639cc71a82491cbe01349d4895d1b6201f41138818a7a7013c1c387630ec246ac90292cd257639dc3288e7aa50f0ae472d8e671ac20e1c0148d931baa019c9438762971f480c15cc1a10086383c6b08dd505722e3a9d4c1250242034c06a80d11b612e3e6b080291cce0cec5c785550aa6154471a8e5f1cf6113c7ca4b8f8a4639fc31686fb0b2d23863168e7e8573127c25181a7035238d4272855525d639ec6fa82a90096399c23584532552498c40d90551cbe0e6444b41a185ee0b9410d88e11cde364c9e98e5b1ac2010c707802905ee0bb47338b8f06f60e341c88e5f1cc639ac1e48553239a36c402480d50572069c0d481a11c692e3e6b08dd51cce010c70781f10052127c25193a9034e06bc0d48b8f1cd638d427285551cf611ac6fa92eb08a6307408482c717dd4ea69d4815e971f35840218e0f0932128c19e843f171e06bc0d48e6b1c6a155493953d389320ca41e153d1870e399a9e7c04b00dd1ed61b480008573057c15c87b4a7531ed493a8066a3df47bc752838d1d5147be1bb837b1d8135966b280431ab13c1625993a892bf012c95448e19e0a23824aec1250242257a470c8e105ca0bdc10d812305da126409281211cde364c7398e0f03e20f041e18323004e05341248e3512ba089c6d8895f87ee0342470c2e505ee086c0918499024a39bc6c98f051c1e07c41e083c30646009c0a68e3523de069c4af815f1cbe1eb42a6805b22d60634090890f07960fdc6d880b311c147be0a68e3509fe13dc49c81ab1cd618948f74f058246126409291e50785257e24c8f0492bb048c092895f12ba009a9e6c2a502e54f2e23e847f15cd) (ReplayFast.packedGroup 6 0x14449034d4d8b5a1c6430e86069a9739ac1c48e5a971f151c0c682271b6125ce033806100c6011c02a80e312e60f1c1d58e731cb638d46d88e6b1b260e240d149c980e605749f1497385da019c03082f700c6091c00e805501c638d46d88e6b1b2637d4731854100560e3c40a815d1ce61d8c3b092750b5a15648d5916b10f248d49408e5b1cf6218473b850f0aee182430387191cfd08368de870a80ab038c0d3805501d235849f989730e9a019c031820c92e739ac0d78e0e841b358407481a727e2397c7358b8f035e14fc70783510e9a207c03d8d930ed600ac038417387e20f52074c173034e148c106874d01d2223a0b9c17305da127c2a7872912e639fc316873492e71bec73f479181de39fa3a6c03f1c01083610680ea81df148c077420d8aaa05ce29181a71cfe03be37d93de81d738d470781a91ac1015607180550f2203bc0758e570f6e127c3a6855302e6174c1e986310df60bb424f87b702e6174c394820c8e9b1e4407780eb0c62148c0d385990df6395a075c2ed0f6e05cc2e980ef0c62069c17b8dbf040e00fc0e3827104d209440759202841b137c39d41738c62148c0d3849f05da12640b985ad0a9e4ab49f386fb0e4a181c2e8823f07e208341ea8399077905ce07787910a46069c7138edd1e2236fc10381c71bca00a40b98e95279a0a3c1c38f0d27ae193436c874c81df069c24f8dab1cde35343db897301dd1ede0d385230c62223a077c7b7034e353475a8e6f01de3b746d58499093e128c6e183690f22272498b8d4a9a9b22e400f93449a9701246d18f1101aa4ea24e4c5230c6215542cc8dbf040e003c0b982c925d51ede24f85d3034e39bc6d587b712e70e6c1ec47b7834e36ac4b940ef8f6e03bc1dc83a092e7127c2e983da8f6f388c02083b307411e463188523034e1e442aa87b70b311e4631885231aaa354407b8d711aba015c0a28563034e127c17682f30946223c23582c31b06152c1588453023a27243c687910f8232fc0c883110442200413787c901ce03b40dc8d4d1a9600e48fb47b78df6361a0e3c0431b7d015607181a700aa054c2978dbf040e4f34014804302e60a3c0e387b71aca35d46b88d510a220e14997880f235e4ad46aa47b792e61edc6fe81ad1be125ce76a81ad1c811ede3db8ddf1de63a3c28d8d688f6f06b49ae8dd11ca225cc71c41c781c6015429781a7040e05cc14793cd1b7e010c2208029001e00fc0a9849f094636ac272846b1ab2071c3db8dbb1b7236a46e38db526ba25ce4b992cc838f37f46fb8dcd1bf6381c70286db0a22071c216864d234d35f644e86788f6f01243db8ed51d163674770935d01aa4b2c6ee47b78f6e114c77b8e9d1bd614446b4c1c712e746c495a47b78f6e051c0a487d512e51ede6b48deb0f6e369a6b4c049088204846b48ddf1bd237646c6935d0a7a1b6c966842b0d5a0c6c03e881316e204343a74d698f6e367c6d28d9726ba1b6c966864d0e991ede02480d500fa4c7c7478e9926ba3fdc3db80709ab3127c251846b005235946b88d511a9635546a68d8306364ad421680f700fa01442298783144e1cfa02ac1a7093e391402a8d591aea050c6c88dab1ad235f445c80f107b135f672280551aea35640a18d911ad2069c6d5806301e24b126b4c1a71aaa36ac6a680511ae235a40d38d711aaa127c25184e51172360c2358d7d08a6361c31991d915ee183c6b64daba7de017c6f74d9181a636446a6805f1c91364606981a71b2208347268d869b2302ac06993e91b3535a600780631c4635a49f58d4b0a7e4c846a840559c8a3b2402a8d91001e017c7758dab01a603547118d9e9b57391476480551daa36440318ead08a20dec70f802f00964ac26c8c1a71c8a3b2402a8e1f005e3b54025849f0946139477b846b1b2236ac3b0807106d20dec44c8eac9b57114c02581a7240a179403c90551d5a49fc2228221046e0aa4775800b801604726c8ce451d9201540698e491dd6035406c8d9f07663b1202ac1af1c3a391402a8391034e127c2518dcf001e010427288b91b2211ac6db8dab1c2a49fc44c8237072e0f626d5d35126a600146d58def81d639226e7c04b035e387472280551b9e00b41918391029a048c24f84990946049476c80272352017c29f8eeb109a207c3b5807101a603547118d9080ab06bc70e8e451c26373c1c881af034e127c24c84a3109e10b4404880f240a211c6f78e2d09ca1da4031805f047246a477580551b6d37be1c886db0912114c6f74e4d8c6609c2711c1251c45389e72681a91c4d395e71881a91cad39167228eb11ae91efe36382c28e9b1d343df4eeb9b7606bc6d54ec99bfa06bc6f74e459d9239140d48e1e9d9306b40d78e0a9d6335740d58d589cdf18c42aa93e69c930494090823701a1388e10680a89c0314bc1098174911f1bcc4474dbf840e4dc26d0c533256d082628e82970411038e73780e31d9203c48ec8f089af345b49004819809e2024902826a81c735e49fe8e01064650046d080411d623b647248d79103239bc0718dbf00920364a028e23005e01cc40a8f071dfe3bac2ac862703961bd276cc123024a053403180269d63038c24f83dd07a938061ee8499077520660d380e3280a388c1ee849f035239bc724806311720f62071c3dd0932038c40c83ba81c750046d08e6f01c6501471183dd2812))) (q (ReplayFast.packedGroup 6 0x37de178821c9beb1f6c3fd4d938bd617bc28445f186ae11b22f6c5ed0be214221b7c4bd1b250ae61b782b892bb0e444ae42a386ea0a8a072c51d01c9230602988c09be318cc39a4def8a824fd22a4c3850a9123b629d88ec900f143c40347918a3a1e42135c04f04d537ae20f93949bd300b49e74de584c644ea6efc391260937761bb93509bb30134948403b80764cba13fc14904fd076e0a381da8e93051c3a44741828e1d023afc1470ebd0ea618f83a88fe30c7c3f847d3863e1f4a3f0c31f0fc1065612981949b7712e438a4d97897a36ea6c6c4bd1b191ace26386b28f6f12a46cb40e98f6e03a237ac5530de937561c392cc9ba300ec7e04dcf8f021c1a6dbc4c91b6d084e29782129b9b010c992489980c622626e3c04320a518068aa84b90e2a1a442354195861618040ca91909b8712d48174dbf897e0c1c3924dbb87e60f626dcc4a91ac936de18480cf026d36d61e984a51b63157423183669b5b12c42684daba3ce0ef26d4cda90a121c0414291769b5306542f891909b4f4e446d2c73d2375368e25784d09b1b12a46c64d9fa02204c26ced1550e260ab415d4d9387fe0f62452c07d006622926c8c4d11b173f3438a4d5d89960c34392477d8d0210fa38ec5f31ff91ace2ff86b30e4111866c88d9d061a2d5c1858c4f15a602cc3be8ce3096e04cc3d3877f1b1611846ae8ce5097e1c746c94d9d9b1611846ae8ce5011a365e1f983c08efb362c2308d5d19ca12fc185830d1b221cb438e871b19d21df46c9808d09be0f023bec77d22c211ac20b90d319c1364e6278b5715a602cc06e83dd107a0f026c8cd8b1aba339425f8d8d87e613826c5cd5d095233926c1c1291ad31e7c464870a9acb0ffc2704d4d8e5e1382230cd5d19ca12fc1858c4f061a2d5c56980b309520fcc6b48461077a359441ecd4d07b1118617684bf0dfe1294209830719760c345ab93092666338c27084b702261cb438e813319d20f4c3d2869d069220f42304d6987e612a425f830b061a004400780d107b2359638e84e09abb0c348f84d598bf214223aec75d026535561fa83c09a9b48fc03083d29a970c2c2fa872297971acc9834b8f861a46e2109c03f042605e24e4c3b5094921b629581a0857300c4288853f00ea21b43b18761235648141998475057125ce026930e92bb144496686dd256523b62868fdc917712ac8f14871807a147c199486b89564cca42fc123024a3552403c53d0dae15e23c8c29702c10a8e02d82a28ef3133439c44e7866e0e9a1d9c4e7031906ee0e5888e800300046b041a383463aa4752837f1d05068e0d18e8b06e63a1a0d1c36d06d63b020cbc05b100d03967e08297266101ee03093dc803f007c91840018376015407180011cbe068c03d8e6310be1de473980e500ce065c1d940e581c6217c07280011cbe068c03d849f0772396c3c880e107a91e4602a80e3024a02a40f582131c1e147c3c8477981c6217c03d8e6301ca000472f81a3009e015409285451f8e486c1a88d9301a6205c1dc80a92356396c10987791c1d217e01589731b251e46903919d24010ece73d83b301b236c402f8e3510be37d21d9d2c71cf5065e2a78e7f093e353406683d480f7038c0008e5f034606ec29180550c5e0eac72d83b31cce00c472f804f093e128c033807b00e648643b0895d27a639ec8b592050aa221c42cc8e35032e11a436741a386e20ddc5e5400181c60004733838d070e2f2a000ce670f2201846d8832501ca3b646fa8e35009a051402a812110d601ec6c98001005601f40d187631ce60f1c079836306b62b8c53d88ed24ad21ae3c882ed064a039476c82f700c2091c00e8e35009a06ec2a980e30a46015424f8973077201d472d87630ec246ac8b59297171e39dc73985ad0c36181c284835b0ca208d43924791864a039476c8e35009a01540718123024a019c01389730772052c72d8e0f27a201d43b191ab0ef1039600780670082396c9e881bb01c61e440728e5f001e019c01481bb00aa038c4e48e351cc621ac73988151ab236c2435c00f1a96019a072c00f00ce038c0dd8055009e1e446a58e35069239cc072886b1b611e462aa81c30f21201e2a688ba81cb0bdc176824900ce0494090880701ca03426acc0e127b9352e29185ad0c36029c2e849c98aa6148c317839b025a4f9a0ddc0e3037627241dc8d4a939327247354d55829600fc01349c9939206ec73183b301c527260dd89c91b06355402080551cb637546ac8db100923cf47334d5980aa038c1e88e730a76183c82e8d5d10e935566c189c9064a06ec02a80e31db235546ac8d6902460494023804d004e052c7054d598376360c6aa89c9064a3b6402a8153039a359403980491b153556071812501a602a46aa919d1ab1362e6c580729acb35940714d8b82460494023804d004e36b407088de9b0706ec4b980e2939306ec02a80e31cbe013c4e489731ad301cc6b2c7631abb46ac6acc3b30772398c8ff8e5a9aab015407181eb042610e470749c9809e038c4b980d300aa038c09289c9076602a41dc8e6303d6084c72d91ff1c1e204c3a884389393010472d92490a7e4cfa4b9c0310772396a0ddc0670376017c71a897327e239ac4e4854100f6015490d8e5e939300ac6c941bb92e6397c033804700f60154735837d0a7e06ec29f837d00aa362c94989c89aa3) (q (ReplayFast.packedGroup 6 0x20042b8806d0f2e1f240db92311b5205f425592350bea0fd4263888907a63bac6ba80e91d51037e97580d3051e223c16382d105aa0c4440087c901be31fc68d8cdd17a2351c036817d256d037e17f80d301be04fa6dac0d70251037e37f82c705a20c443fe916105aa048418691870e1219745c785f31cf61a4418887fd0ff602ac065932101be17cc73d8121098e1bfc8b08cdb07ea434c6da84ab199d037e2f98e7b0d22048426386ff06221ff48b087fb243646a406f8c7d07ba434c63584ab1b69486e2f991b107ea214490d5321999631848d48bbaa63f0d5c1eb5317888a11b2981c4c90bee4c0a987c495078549266db9248a60f452c61852198f9a4862982c0ab2741381e3e68e06a607033c9d04e2782a2389a6a5c25703ba0c2c2fa8d4b1dfe157c8c852eb8f9a095c094808d0b9a4ce28e7d375239e4fe296ac0d321054b2e8b0879702521c2c04685b526714b1e24983c0a56f15c40db4ff7a2b21f6c7fb82baa56713049d04d9d89723b723accd9d0455037e03683110eb2037a958c4c910d20f627e9c6b71fa54a4e2de81d103e937d61178df5062d4a462638726a4b31cac92c52578b22099a924d39f164548d69cf8be0a4634e7c5fe521b861a132c9f0921b250a21a409b521b85062e3c434c0cb10d148669cf8c14a40f044c25b915b8622456c09851a98fce1f6c0be91a8a3ff02348f551e7a742032c6da42db85b6089415a4e5b9cb636928f1cc091bf633fa064c0cd019145de091828322ed47668de8126a3a30f441e5839ea38302cc72451bda31a1c223cdc7d90f3546e60558b8ea3632f3c8698bc2a353475c16d8228a34f31f486987091cbe31aa8cec21d0c66085289dd3830ff5420e6db813ea0bb0cdc1df50538b0e190a817c5b30a1121a6063802680bf21a402f8b8ea0234e7c6174fdd860e4c0a7e9c4c70e493a2e6a18dfb18610b8e17882e305ee3a2a788c2850cb525ee4bc897b0a113c1e142867d1fa51e4e35a87929c4f0a0c0134e1385fe45dc8c382850a11223e7138e13111e0a7c7838c091fba3c4439584071a0230249cf879f1192434c7378cee9e2317cc7884ff784520aac0974fdd8b6a3f2e6b4939e9f8f22f47e0d15902653c1e74c8f069e233ff409f4e738d8a39ca3acc75910053c1e7098e27111e0a7c26383fb0be63c1c75483d31e22099c16282d306221ff43cb8fc1095636a27e0c4c707a60d641ab86ff1c72129441e830d0e523cf632a86ce9e23190c1cc8319077e1ff4786c08d1e131e5c0944f078be6131c9d080cf027d3bfe12485cb04993bde2ae86ce9b534e7c6d44eeb8dfe3f2c252855d0caa118c3674ea98932501c1e04e8ba30e4b5417e4e35807e4cd26d4cc31183e27be3c090d28b97017c97545c5a2962e4214fc2ff1c6a27ac14f85c50b96188410386350c6618c4263904f0e4e0ba41d283a7054e0d6443045cb8b9617142da89eb13de00041fd85f31dd63a2c3168da91dc20b446608c551a022ec40be8ea9074a0d5c93f8cf70d3a41f2770c5f3098e0c1c9a687289b5317cc263830b1dc23f2c6d48ef69d53330462a8d0113d62ec43b4817d20f241dc1d283a70dba0d64430907a9d1717cc1fd84c723761c9c3238c55060e164c2c08cc1033e3a745d8429f9d1604fc2f983fb098e0bfc37f8121061a1c7414f87290e563aa2745ce3513d627bc1fd85f30c86161c2c0813f098e0bfc37f8121061a3a2c39482f103be078428486510caa4b0406582a701fe474271ace991c693bde8c880cd09c93bae2c7872b0c8d3b8618591c09d630a1417e4e3585aa38d42f98eb1027d3b7605981329db3044c0974ec989e613bc3674eb187f6131c17f86ff02420c3438e829f0e523aa631c82c7074a0d5c1ac86cf24ce0a141534df79bee0a9a3d8c8810f6138d62f98ea91c6a161c2c08637098e4f84758813e9d6b0bf48c381e10a113ac626382ff0dfe048418691871d161ca417881df03c21424960865105fe032c95591d1054d3a2e17f8e8a9d5b31f45e7936719b53aa61fd86448c3f420c30f910e853f0bfc14f93569d4b19542844e9d82fa41fa74cc5b5254d3a5616d822a911f0b5439e888e83d302240f4488f85a204fc265830d1aba3ff409b83f107a20e941d08339111d3a3e0b682189cff0bfc73f8e8b842e3a0e14f82fc9cf7132c18687289cef0a7c10e4e738d7e1422737c4ab277139ae39591ba9ccf0fc41df4e5f8cba37f272dc6b71111389e7098e27191e32cc18c87fd22c2434c6518e57866e1c2432e84409ca317d42c9825b0c85393604681289c9312dc0994e35880e190a713ce350e56389a71acc8f06321ff48b0921f1c6939061f891f29c6b323c65883190ffa458471a917b17e138d66478cb106321ff48b088010f921e5c3fd87db1c6a30fc16b82cf173e09bc643817d02521c2c046821902a606c40d980d50c1608ba71cc3f1078138d671a86f1111138d61678c87237630fc16b8b9f04de05f4864907f0f1e1da4810846d21ba114c6554e2d8bf616ca713cc8f209e1adc64386b519560c443fd91590e3a38745a246418bea095c3204e139c2632d2711c1e10b65384e16a8e129c3f101c9dc4e1d8226385625b81309c27351c709865d0cda37f46974e13a5da340a705c797273d381e9cf8c329c0b37341d34e018ba608aa6fec337088137ee8bd918d273d) (ReplayFast.packedGroup 6 0x14229fec08d27fa04a299ec03f267951667ae837f1ead334ea2b8cd319b9515ea2b8d470d3a34eaa2bc69b0d4e34e2a2ac095181150d6a1a87faa38f0c248e35453897204c2a28c4ab0785513e2fb93a0a89b0d741d2544b83da1c1aa24c35725a94d4e3ca939ea5ab13049a940dfa5aa037aa23c5d30156092a9bcd379049513e628084f90d9d511619b91bea88714ac2e85441a29e1c5a9f8c14f029a09220f1c0c903c54f8e2618728a59f14bc2e851e78e064b3a301c5fd0c061422815c4f90ba1078e12581e30332009a758c4b91b760abc09845b18e023ac2044c0890b613e6e9f88f9b01aa03647d74fd98ba64e8214fce7b09961bfc8f340df81a604fc815830d0e1e0a7c14780df05a20b1c7ec8c551982099c5d893e327fd50fe32885a10d0940ae14f80d301be0b4416382d518aa33041338bb10e6e40ac74e543d883e1292a1dc3f1113150e68a68dc2a6d30c1c9b442dd8f520b72a1bc1ef0f9d50d68aa8dbaa86714bc8ca47598fb61d62a18c5b5285f0fd48f541898312061c9a742dba2aa1f9c16d82baa85b07440f9542ba6ba21ac61347cba28a1f2aa14c3bb284f01049285425a47e003c92852578c8a495c31f542389560eeaa10c4c92741507e2ae86ca88bf1a7420a84750226117a8ded1bd273d4ff63cf93fca83b07a417e541b8a56149431f54198942125c21e53ef8a9e4fbaa07c69d082a367e25b8d9ea483503c82092411ebd503ea0781ad035e40b2a0bc88110ed50567b4907f0352412aa07cf3703563d12882c55b0c0d0a7e14f910506124752882c29f220a0c348ea5105853e037ca0782bd05a240ae3c78cc10ed2340c16a846d1a021cdc67b869b220a40ac228912aa81f0b4406f829f01a650541828cc1026a503c62a826f176205f45d882d50e6e3d547f0806d01b233941fd9084a82b0b1c18754138c7a504631483d8a81f037c14f91d5060a33041688c55176205f416a873720fd50362e683f50c8919f620e86b10cfa3c42817d34b205d1d7e3af8746853f034c14f813ea8171a6c86e54098f26130c39e9386a80b181412854019ffa39ec378873c853f36dc14f5261897249849ba53f3819e09429f1c0d300da4fca669ccdb0d32334a849c3d108d90a7e06f829f05a24f8a14fc0df18aa424ca00829f20fe05f41638cc0853f037c8498c5528020b5406987370e7a0a7c672806d058e4ffc660540181be0b445d85147811a451a9ffc17d1e894ff6464870ca56f4adc7b453f590d24b029f9c88f19c93e6e7938f9b01b63f929f8cf271e3e035c7ad53ef8aa21ca20b9c35702e54fae1e98ef727cf0d5c9f4509381be424c0df93e3858e3f629e6c685054d3f6662a8769033a330416a8d0126a233dc34e93cd16ba02cc0898fd8a1270b1c8495345a68a3d52849c0df051e034c16893e318aa09bc660817d05aa34049f38f5500da3394447870f0d36424c36683fb06ae0e9431393e989820f4a9f3c0df01a618f431c8737053e33949abc06d26ad4f8e06f8bb0a7bf22cc5c753dd8b3248342a88722a7af15443654e7f8ba639fa9e9c56b0c2d4f4621788a49ab3131c3598d590e4d4f3e25b8dc3022649829e6c19d25814ee62ab92a50d95455e0ee8247232202ac2e9915727f14ea683f819d1fd94e561b48578a70717746ce9157a2ae4dd29b8c6b71ab94d962178708a6bb12d499151c584ae077418491c4a69b130418386c726414a561838394a3d34a549a646a58d421a9443291e8a6af4d247a75353919a11a29a8d3810f1e11b29a6c78f033a0f5a9a4cf4b07163d329a2cf4303563e4a99fc30d26731cac1ca533589564592914d2290cf14cbe265830d00bd4c963638728a64317cc39451c58bee4712983c6911b754c162e99304a5d70fd49ff52b79f7603547f652918d364d9216dc2db0e2549261fd83a6a46b155c36952318f9a049a90dc5cd043146c61ac83a0a34f07942d94ead86ae0f4a73fc6910e51381e2fc85b29b6b0d5c1d04da9896e457a388cc6b02fa333a2ebc1d90bae08b22e2c7cd025110a697a83be872b17cc94841b7898e4e82074c5d30d2239ea06fc0d32106037c18a87fb0ffa4584163934905aa0b440db87970e1e1cdc069826f01d2400c86d8da90252023c7b480d5234e37f421441b781be0b543878737036e0c543fe87970ff6455416380d3072a4c1c91892df24910e5612b81dd0b9a3a0473f8309027d06de16382d505a21c4418a87fd22c2487c1fa83150ffa1e5c8b085c5100220943fd915522b246c40db8d9d01563ab49d083d50ba64a541a487130e1236d466d8ccb02521b6436b806d01ae0e526dac17d1b6a42120dbc3f5062a1ff48b087970ff606dc66d812923fe381a8d8cc7d21a604a48ff8c6a836f0c5440087c90ff605f48d48df50d36174c68c863f00da158c0db45c58b8a46c490cc1290b9a0fd48ff471185a20c543fd87fd22c20b1c16a87970e213ab625684c916a6403c5c2471187f64d246d491a71bfa1c240948127011e10a406a80d71f0910a638585150fb6381c5318a6719b634b4756817d2352199421481d91bea1a943888827075220a2703d0d3199e1a6c8d44da99bfa46c206fc0d301be0b4416a828f111e1cf407492d504dd03a62cf90cf1ed243241c88d17177615b468c40df81a60a3c44782c705a20b5406f8e070b8a0c6498392190ffa))))) (q (q (q (ReplayFast.packedGroup 6 0x434c15b8ca282a7046c166811f02a6098439584390b9a0c543fe879728da45848c182b71a5910e608f82cd04c252b467785cd056f12ac15b4153a416046e08f815305be1c3c069811b0872223c38e80df1932132c3938cb107c652a485f4439823e054c08d82df09961c9c165932f0871046e0a982df023e132c39385d3059a1c3c06f80d304c2046c6478cb1111e0c5c64c880107c61d5c9964299868a0efa08dc2cb02a60b34130811f09960b7c392869105320b5c18b87fb0ffa1f9c3cb9161023609ea814c4ab29520f0208dd4730252049c38491830e1609d415a808f0126040433a86671a86299c531811a8533054c166811f09960b7c392869103d60b2c660827505ae340433794c9225e04a40808105011e0a62700c5310d150ade09083f50be6190c2c9829e82a7034c0a9813e84f7460c63e4153823e054c15b82cd2052037c1658c87187e26c44d681210dfe0c348c391b9062e1fec3fe87db0f2e458409481270e121c2c046808f012614542da821b0432073c17881df03c205a415d827d04f638043958cb30cda328c0859451250a1e0c8f280470e7d38064d889ad13661cf46588bcb0b6e39ec0c48e00a373037c069870f111e3264a3c94c2a053054c15b82cd1f2b0c5c3ccc7fd22c21e5c3fd8129024e1c24a31870a887341fc5c790c91ed2400c81081051f2a09ce1e890b082a7034c09f82b7023e0b348dc80df191e0b2c660827502a633bc21c8cc101be323c13a830d02421bfc905872b1a0219bc8c188bd1186231c15d87e5228a073c726827282a719dca3681090f2a1e643cf82bb0fca23240e7815288730b2c2558ffd0ba6315466080df191e09d4265830d02421bfc21c902885370a6ca3654cf8046007406854cd860e131ca5f85f90e511b8e34e84750dc5532e38c8e231ce5530635a928a856f034c09f82cd04c2047c38780df01a60adc658888f1932482ca3cc0df191e0c5c400875707c63ff42e9932d8c2e15ac16b8cb2856f0b341658261056e482e16b873c8873073ca6042b7823e0b340f58d5d0d220b5ca3c94c90252049c046808f01260404a39827505320c5c3fd87fd0fce0aec3f19161056a051c0e781d9265a460c33a866714ce062214cc27513d227b4680866f230622f446187e70fca1d5415a82b705321b8402b920b087151ce66d9473298d53263cb879f0ffa232418991831a01531e18b8cc0a32318148c854c58b6a0862a61c71d1961530617e8243094952fe26385091ce617fc39454bd8ba608baa5dc6c72515462e8c587fca973196420f828ca96f1ff4a50d16128fd5256188869b2869047e08f91d4a91b124c1ec519184a6064c1819190a8ef52b467754578842196a9e2c2752789047e6db811e853b45648aa91ce823f047c8ea41538e1a054c14e411f823e2e5c5d88bd101be2e7c8a794ad062e2f0c3fe879722c204a438584ab011a16d4a588d5517924d745e6517584ea528208fc2d701be047c681831122ea523208fc2d701be52cc08f9477187d047e16b94b30e6e0b2c16680df023e321c65983170d361fec8aa92910e2632c42e982612819047e16b82cb29660c5c3fd91550ffa45843cb873702420b34a36811f04c23a048c18cdb1a5a370ca4a411f85960b5ca5983170ffa45848c183170ffa1e5ca3691610ff61f9c66d8a6714c6350c69687090252049c385827528ae1454333808f0126040408dc5b70311001e08f8007023552d61ab83a4a967037c6478d01230652b445e8cef22aa48bc67b8417095610fc21e924d114552c67e98708a95f1e5ca3654ada8da46349a354ab8cce4be2a0bd4170b8152a61e592c08537042414d54a782ce029c10c54a58a824b72a51c8bd0f2a049c14a8708a9431a6c16d5457856a1a44a3d9456a92f45648aa93f926ea02aca4b549f83de0aeaa1cd439062d50ee11c83db28760f62a4ec4070b261922a4dc4b71a75525e2e98250a92b21ac69c546b8ca21b2a992c307264919c64678dba8cc7198c33884eca8d3154c284542b81be2fc418b87fb0ffa45543cb942b28da307a7e9c65d22c93a2e1838fd2859b4754a4a8e8b01be525c166946b181251a4107546ba73e1e5c3fe831928d50b3606f82cd292f323ca2ed14b17e10b3616694970ffa0c64a2e949b26063152a4dc1d106221e74a4cc2751981525e3cb9161273e04a4a36870b183e50c60469430a8bb0c5c6044e8b9d1652528f1c23f04d93a2ea2e82d71d16460c8ba831923c5090e20d84190519022612180888e9f0404082874ea92b2e449cf87970ffa0c645d854938a5205da828c67b20a1524604691f2a91f05547dd8fb52095523665a91831a8d522e8c19189245d522635d928aa90f183438554858b6a0efa82ec40720b9520e260928aa7874f0c8b9548186825142a3fc41728fb12ac8bed17d0e11172e2aa85caa8f71324945547998aa51de63e9475862251ce8ba9182a8e316a43af546f852e1c22a36c109024d51a63cb916128d14cb6383932d05314d7e084935ea8d73024a338d00a3171e5c8b0918a82a7054c2da8216a8d34e7c8c18c30a8cf19bc8de5465917a460a8c5c12923161c2aa31c295011a16d415d81cf0435518689392dea8bf3ff411f8b8ea8bb037c5f88dfb19614ca60219328a543044c25b82b7254204c23cec79d273d466604683be8537466414d545b8cfe) (q (ReplayFast.packedGroup 6 0x19c82982c70b9a17cc26383d327421bfc1d38e0527760ed43cc872905d20b7c153865302e9281679e848308fe281279eca1d08fa28ea741ccc51c3a33ea02fc05f0f1d2c2e87a910706fa3df246fc6ff00be1e661e7855d298e3cf232ac1ad16150a8617482df054d0a163fd87fd22b245840999478807f0fd42f984c7007e4e82141c4b3238604c201fc4cd007e04fa0fcc2a11d0505be37f828124f100fe26385f3007e0f4a072c0e502de06ac0d78f4c82df3cfc0d6903081cb417c7c381a9210d00fe01f82d10be639ec2ae80cf061a048431984c727c21bfc13382ff230e03940b783bf101a087417881e110c20a9a0b7c12105fe461c05393dd03f5039609086ff061a0bfc8c385f31cf618cc26393e10e564f9c07283390676532c43493eb298a0a0c32881f9054d039609082ff230e0efc3cc80a727b900fe01f91f080bf17cc263934d060e0d9c3628728807f17cc26383d30e5639ec2ae803f06ae017c97f85cd01ca0b442ce40e585fe05bc292821705e20a9a02fc2d1061a131c2f983d31cf600fc067934d00be1af42ae93e101ca190c9e4814b248207f649c88df22962502072c0cf061a131c2f983d31cf600fc9a6805f06ae1574395862d0b3a4bd42948525077e0234928802901ca1714a3940e5a966039201fc5f3098e0f4c73d855d061a048403093e10e561bfc1b39053007e0bfc2e6918729a2532c36794c5050a19440fe82a6807f17cc26383d300c239ec2ae8367019e0c34090872b0dfe0b1c02f86cf0caa194401f862d1392157403083a706cd00fe1b4864329a2164c97a808d24a200a401f80e50b8a4f369e68cfb08fe33b2072d077218a3d7484c9001207e06a407250538b92414aa68c643077e164c97a54cf86ce13ec21154c9850603faa63c463079d531639485b11ded530e3fc84d2a7974f2c578848315c151e6a3c847908e22ddaa59d0b31eba0e0c84c475d89661d72a47c4b322bd51cea398cf308fa33a2a3ccb7121a62dfaa39c48308fe33829f5c3fb27d551be25984af16ce2dc42408b7ea79b11e42388cf282eb05d49e653ff80da4ffaa2fc86928b70a0c94253df8ff213529eec28310d1473e8aa915903ba095418191cea75351b49688e1c8cf719eca2d5387814a4dc61fb91eaa5830f6425284190c054a768a7922ea53716f43ea51c79b9a4dac7dacfb5077d1e6e949879b024d43661fb83bca0231e5c8b081290e160234a62429b8ce60a6a7cac193018a091a752d1890e153a5613a912e9beb1b6486d4a618a464652388c5330d0d05e6337946e804b533c01285088237371c0bc852f07750196069813f0236069c38880651ffa0c346fa93df034e41fca0a8f6914c206b48674df580ca046c7fe8d5d26e21c445c786f30156174c03291bb07960f441d28e9519963394630817d1be93a5603691c694c314a49ee47118236069c03280d30e2209ba010c0210036034252fd1811d4a12923ccc3f107760efc24c81fa804b007c01280d08e23517c09f46579b4214cc94e443989864e1a139c6570519067613a92a0822f05545d8406b82fa3a548eb406580ca10e45e880df196a340c6a28319295a1ff44008d2f0f2e45843e481530e1219746fe8d1b0ade01b40dc406581be0194658806b01be2d1406f84b9136226b4647915f062e02bc05687fb0ffa45648aa879722c204c46dd93750252049c384870b01ee19342ea85d9012616ec9a7406b81be0194090843901a636dc64783170ffa45843848797024e1fec8aa8cb1187e09bc9ae8e81195621ac651842f21910196069813f1b6e10e4069826f0236037c7b4806b00da019417082df04e6045c16c86d521924b0405580cb018e06749d49415295a1c4494d928523ca428a139c06505be0b8408d80d3087209bc7b4806d00d633fc52f8a611a2e0c5ca5687fd1a564584864928523064a6c9fa833b2145019608d80d3087209bc7b4806d00ca404406f8f95022e0b6486486d504e641fc3b4927f21ba49a485842738f320c54a63817d18a9045e08d80d3087209bc7b4806d00ca0c149609021055204ac16794b320060c5c07b87fb0ffa045c8aa916124c6206c13d85dd26ba436494782729f2b3e5467f545d835a41faa2ac4ab1c7150ae0d58f7ea023037ca2a901128b94db69b58fb51b8e5142808d4550872034c138813f02360c5c3fe87971d0247bc06f901126da50ac6db8be0a6db05542de936ca8ab037ca2a8c8ea8df19b465154558872037c069811b04e23024a2a948ea8c73e7c7d182971f6d10e60d38438a65b1304300520f883a1292905c6b1083a119a8e3cf5d1ebe0de47ac51b98aba483a897c1d10f9d0b363eb87cf052607d208fc6530d19046e06f811f059a2e7c5d88439023640a63959475179d046e1668bb120522c3c08f811b062e1fec8ac8e5b1b4e2e9470e8bc8a05336dc08d42cd81a60b3409f488f84ea0c449e082b4859b0b3408f811b03ba094c8e34439823e46ec08dc0d3027e046c5d880df023e0b340698439062e1ff43cb9161173e51b45e181290e16460c04685b5179e51443958341068609bc0bb82188873046c08f8ffd061a037c5cf8bb1062e52b43fe8bc30f2e4584094870b011a16d481442b787960f0208dc0d3023604fa0a9d46f024d046e08d82cd023e037c0a98c8f062e1ff48b0870b0b6a482c130872b1966) (ReplayFast.packedGroup 6 0xb9c96b8d6f07560eb4aa8821b1af622042d288290c9a36846c05551aa4e15646bf81bd1b9a07acaa98d7705f20b9c1d583ad043635ecaa0929eaa7b5544a9e55558c7a36220c8c1450c9a0ac427687c3032154f6a9e9553829614a4967553daa7a35daaa8c389070a35ca6e4c3c91b9153163818701064a53120e2ce71075639920dec1bd0389072638086ff0abe1b220e2c1c51c6e07240e28d62a83f1c0437f941eaa9f1c04aa755479ade4b5e1c58d72a3f71b748fd52c3aa4e4b5c9614e9b9d361b7474652e38a220e2497155299d721b5c75d52d78a1e39e2961ce65071e54a42bb41c98392071496183911cd13b3e286850f1e060eac76752c3834e07140e492c30e2315040268e5d006214443888e792a8e15e436e8e688e23144438082a50a661a3438884250daa0ccc8cb9520a58707240e281a70e061c0417d849d092e052c19185352586377c8dc8e7d100e39e415287110dee3a026efc04d1cc24b5c6eb8ddf1cd149169228e60a58721e493a804d2586375aaa7c2a50e2107260e481c51cd955361688dc6aa971a6478d553589be3b0aa34d5351d7d386670c922aa59f1c0c380832528d118d631a92ceaa930c948dc4d8f805600b46c7554790f249d49414dc187923702aa2ce3f1c760eac72552cf8e064b3aa96c5592a4e54b2aa1c3791ae5550638186090c1635ec967c207259d54fe1e38d7ea5070e24941553d870e3b5aa9dc50d0c1615d2a9cc3911d5554de76b837d1ae554d675183711b1154cea998d731d560dc47465533aa66359c1bd8e84aa670db41c38d6aaa633994a97c38b1cd154b61e38e88aa5739d43078e64aa53183c73085591ce9549e381870102960c8c29a8508aa4b14fc2a08e3caa4714442878e9a8ab7153c2ad81cc8a3710ac28d8678aa4315042bc551f8dd6493aa8ec60d0b4a07c42e0551b8bba2042a8cc3e52a2f02cc3ae551588161734322551389664092a88c5bd0419543e3fe88032a1b1e5c8b087f92a173f5c38455098062145c199533d854a4cf2a83d5072a123dea881d1291f320dec88154ffa9fe542c87e83772219542e1bd838d21f153fe7c68f8506e63dea871d4ff21f2438c1bf90fcaa13438c1c390fcaa0f541c7c6837121dd541e1b6837b1ee553fea7f90ef06d64432a7fc34906e653faa01c02f280554161028dccaa0711442445501840a38d2915c54d245553fe875836d21f153f62a28864a9f748141aa4163807a058aa7cc47d221953de2388da2a9eb12d49c24fcd9eae0db47ac4f3b8966134c7e68dba9e733ce41b68f3aa9e7126c270432d865a1222a78c4b11b1553be255843aa9db03c407683be9b9f16f46e754eb894e45926fbc2ff02ca37da73bc2ff05e239da458c8b10e1153a62de92a6a8af4f7c40153598bfe131c1e947f783a21fdc9915299895e11e426851a7a68e19dc9ac4e2da5320f5a22fc4b708bd0ae602782b89be31bdc6f841e583ca38b23c8c0390f210a2e14594568bfb17f48d354e785ee00042da82e5043541a60d69068a1e706b487953a789724e9a356c6d90d5908ce18d82329f9f12c47e784d097472ed45d193cf161153967b783811f0d538e1a383baa9c3029407954df969a370c5b154dda9ba283c2388a08808b05b402254dd88ee11f451654dba7ee4fe2a6ccf5b035241d293cc52724f1535e25884b3095e2e02a6ac0b31e09534e25884b31509534624e83d8a997130423440198032003c05454c58ac21422a59cbf9279e301a94cce1b06cd42060d781a92101079e0f385b284d723b494c826aa05f14240f0902e9b17362c269526da4da1ff2a3cc4b10e2951be8a58c18a8bf12c481253eba04613528e1c14b238507e692081f91cda358c0d68e36a7c312741e953dd871243929ddc4cd05aa1cda98ac80d040a0efa93cc041068d49467268218a387053c10b505f99d232ec9d88ceaa0a720341df5031883e532279ec527068d3ad634d86a719f5381625891f49b2346946074a53a73e2ca2514ca2908f211fc5b84a2996ee11c45bf4a05940a11e423f8a28940b28ec2388a5291bf237c23c847f1a51237e6a084711a691a0e2588d908cab0b5401f8581899a1cda214d03f20ee06a47ae433d829605340e6403f85a200fa0dbc5f3036d0a16671848319f5017e70e89e4807f17cc263805f080600fc1ec40a38146009a01fc5f300be100c26383d300be039c02f80e100be100c2f9833d0c8600fc14280bf0dfe131c9f080bd0b6a0004255886b077a0f3c1b3834308364c5219ec2850be6017c20184c7007e1cac1e9855325ea16743418440850b17cc02f8403098e0f4c02f8403007e139c02f862d0e5618e42f9840301c210a202fc4cd00be04fa0bac011001e034202fc3f50be6131c1ec85f3098e1cac01f805f07a617cc0658e7b024212ac46f405f80be00fa061c2ff1d69017e26385f327c239ec39582c700be0e9c9f5833d0a0e517a02fc72b0be6131c2c083d306ae4bd49338440807f0b4401f84c70be64e8407080e7017e100c1e9817526b6030c39584290c5a17cc26383d300be4e8405593e10caa51cc502828506c24f243ccc41d0d7a11aa142d46f0509195678290c120ee42cc7ae838f0ca910a62148642850b0a1418a41758be600fc20184c707a64e8439580e701c2534431682d10be6100c26393a101ce0f4c07094d1017e))) (q (ReplayFast.packedGroup 6 0x87c29d80370c1616940e2856910ea21cc8d5916b110e15cc15c833100d2359c6c08dd11aa50cc60de91b324fd01a615c91ab038a01a46ec8e3b1ca637446e94069806e0ae429d85a5038a06f46e48069028a06b402692dd05520cc48d5853b0c16169432e8635283e1bc45de46358cba14342b186350c9a4be44ab89530c7a1bf231ac3c91b950cc68d580370a1a071436a83312a9e507c74f8f170636542433092f88ae707146b187791c6e06b43884569806e14340e285730daa553c01b81c5066215a436e8ee50abe390c6f78d728ad3360478b8def0abe394a198c6db0ad1087e29d80370c16143413581c51d0a35ac10f91ab10ea37bc2b98e3d0daa157caa79528843f07140de83311b324cf475c8dd11bb501a61e48dae806f09ac01b8eb30c6a398201bd5530fde0f1c01b86351d263c0429d8d7b006201a474981c51db614bc78188191bc61b5410f452fa52e465c8fd40698c6a06f46bd8031038a1c0c380814b035a392c2b084450cae0aa41608e031e0601a476d84530d5900de0de82f905de00dc36b8e37035a220a01bce5d006e144419281c50e060bec24e8497029639d4738853b0a5e15e48dc8e7d250e15a201bc1c5037a21d48d58e710e9a365401b8d508ef306f417c82ef0daf473493f426b84d61df22c1c54f27c114ce91393e084d709ac15cc5330e021b5a135c84d0a7e09ac71a81c52a460ae474d88170af10ae671a84a1092e10ec426826b0b060d240e281bd05721de42158d80909b160c748826b1c6a0d240e281bd28323784216877987462eda135c7010ef221342c1826b1d2235dc71a81c51dea10ac6ea880f108e540c6ff484d8b0609ac71a81c50daa206477a86d91d1a3be2135ce3506921c0424e86ff094209ac36a86dd0db620646c08f17035a21bc72948198a6635f2135c53f1c6a07141358d67035a38ec72e8ea70c6a3a5c74988ed102f21cc902884d1bf109ae380826b0ef314cc36bc2a528321a32135ce350a7e09ac2da863511061bfc73c8dd712ba18242a487791d0109ae71a84a1092e10ec2c18349074614fc18e81c504d639e4738842b1a1e280c6b1851112ba375474085b710121bc4432864d1cf909ae71a853f04d63c0c40c8d7a84d738d425084970876160c1a483a30a7e09ac40b86d71b01205e0e284970856205c2de8dc11821205e215895d102d09ae71a84a1092e10ec2c1834907460714753826b1afe3604aa0842b102f5554686426b8942125c21d853f038a205c1358f0e902f14fc0e2895d085618243058d0f12b63c5437888169d4f18ac4ad455f8e021bfc2af82c10d953a367488de11ba220249028e8d0abe41347234e8d8e021bfc36486cb088e0b049158e469c6b38d4734863d1dd138d67748de78dfe137c39c45698daa15a26e0c2050785256e38186ff04724412441c8831af51fbe77686351cd91b5e0d68e528b07256c29486d71b82160c6be84a1092e10ec24e83490d22119c72e8e690fde39e22c1c49d0692128434884670a5206f438187010296160c284801729264ef472e8e69089e28b42168dd69b831b5c6e086f31cf9370629486d70e061c0424e86ff029639f42a886c9278e14226d0c6d91a4d206640c8dd49afb1c04a0c8684902f071474b8edf1e023c4c28b9055102e46ac01d8de6977b3a8c77492cd1e31256e36b81bd12b6167c37d8e80972b2f045de85dd1729256e31b8e80910718d46b147ef88561b642278d268daf1df40de84970c6a54041e141c5838a0da436b880d2a651df60de8497077a1d341dd46d78dae0da40de877d0b3e1fbc71a820511060eb40e28e6112b635bc1b98d7292b70ddc1bd8ec291071b5c0de83690efa167c3f7874d038a125c1dd863728d11fbe0de84970fde37341de862f07851df60e281bd0efa4ca4a99477d892e12843be47ef85f20b9c24b85cd078218ec10d46d78dae07146bb8eaf06f654da36bc1c50dae0df4a9c46d7aa8635aa340d2151ade0df475345758c5e166a275c4eb0aea3aac1b58ec28aeb0dfc1b68ea689d73a1474483731d1907160e284ea8acf554c7364565837a125c0e39505078107160e295532a7a3a440de8369101a4ca41528ef50942197440e41c5aa7a0da41c783910aca159c0e2856f035a3a3419281bd0e060bec24e84970296010c6e685352652549c40681eb298a46e41478559084a38dcaa28e551c9e368494f8e53110619346be45678daa3a342b385698dae553c7714567893a0c940a584970e060bec29a91b91dc907160de814b1d1a373429a952703d6531429c85590ace3b7ca938539037a15a4a9d81c5038e3b6a2b4c1bd1b9a07ac43a88730fde45ac6ec85690b4a182c2e04569837a15a476581c71cc915a61d58dc08acf551472785a50c16505ca9d4565aa7a3a340de9329054a3b3a275d53d2aa60da40de8d771ace3734994880d09d615a4286850f0aca159c6bd8d810b9a1a045e944ebaaa635dcaa392d709d654f46b395270ab235fc24e83250296125c38182fb0a6a46e46c294c51abe0da440684250a7206f4994828f1b9a554c6bb82f905ce1bfc1d583ad2aa2086c43e88830fde55048b5889d10ea15d42b88679054a36022bac00925ba15d434d895aa5af052ca9e8d670a6a53146af81452a4e15646bf849d064a125c38182fb2372361429c81bd1b9a010caa98d7705f2) (q (ReplayFast.packedGroup 6 0x1dee0d58ff48ef3131c30383d68e9b19cc8bf46ada8da20e421a46618bea093232bc73b00c918d613a869d254118ae3c093468b2b131423445058c563ff227ed4af10b113d68c490d289d709d49af445988b2429a26dc4bb08d1135e855903b03e23eb221dc8910ef602ea193c4bb09c10c969ef88c6864742641b890a68347130c25240178876005c27a83250646135c19381a307ba137c356836d1d79135e27a8325064613ac1ee84df0cae0db475f4327864a0c8c193877d21c6136c26b84a489eb0c9419183270cc20f7487184dd09b213ac0d184a4802f005c27e843b09ea0c9419185048ae70aa436544fd89fa10ec2b9836b07060c947bb457389fa005c21d832521ea0dc47be44fd8646005c87283250646438421d837709f914162828f6b06e63db2282c37f06da3dd227ec3231edd13d61c3857282ef35a409340178a0a005c31a8a32802f14141ee832307ee165442c879722c204a4384870b011a19742da945111ea4e7c4b88017129237dc3a6401787ba14142ca88590f2e04a404691610e1616d4191945107ee23d421d81a700da13f451f801708761e5c8b08709024e13d4192832305aa26940bb82971e723cfa27ec1a708760da427e84f50daa167424185711f0d1d364d2918305ae28fa2cac43b09aa134c2418477095a12c431a8a3f145a16545224583828e05243e7450588760fd41ee850508fa1354431875b295a160c18b89968b070c9419182d50e7a541a282d4ad07ee1fba21dc583087618d43a68a33295a14143f7474d8e9a160a356cec109be3b9a32bd5351dd118d61918327237d1656192832727c914161928323102d10ee28286570b06165426a84d30d5a12b4257863507e210ea31ac325064e11a451645958b060c8c42c879722c204a4385808d0b6a399a282c58307e2141432b86610b060c94191832721d6437c2ca90e5073e1bbc874844f24be292a2cac657064614142c185950ef2134a2cac325064e12b425984af0962165449393e5126d165619283d5019e0c94191839f0b2a163c97d90968a0b195c33083230a0a206442681290f2e1e7c42c88c909aa134c38584ad095e16d4a11885521a64f1c31a4855a78e295a426c08d0cae2064330832321d60c941df92f10c3a1cf240cc3f10b05198640c84df09b6198240cc32321d63a24743877c8a0b160c19283230a0a205e1fe83a08a0b13d4282832312021fbc06f94ad0d0e1104519474d880a1d3232bc6570b051d36254874c8fdf240406f89b28efb136426e91808ef31fbc42c465787ba0c8c19283a08c6b28b423c8a3e8b070c9432b8a130efa23bc2c183dd07ca205c50c88cf10b210ec3a68a0925de53dc2e985f3141e289431a87168b07195c50983250ef213542698583095a12bc5049217141d1df632b8a130efa1de426984b3027224723bcc32310b24584384865d08822824869877914411df63be881787ba0c8c3f7c79722c204a4385808d29091df632b8a13064a0c9c42c877d141253dca658a0e8efb0f7421d465786460c9c254874d09be195c8df8a088caf12a43a686610d5a3b9c77486568ef352b416a899c8b0710942c194dd10b218d4269474d86464ecc1de87118b6a1b5e0468d828d5b10ac21691d88cc30c8c7508ea30caf135c8c0443b86460c9c255843b28460ef432e85b527f918d625693c68b0745843cb83230e12049c32e842f088228222b9c32506460e341bd90de8acf1be4343456588620cd222cd0c708b2406a29cc53d070a144436d92b8857b0af443d453586d2148c2a886f30b2d01be06a806e8a67012406c838f00e514be0df84e48a2f144c2bb43338096215215cc6e90a56493a0fcc1f9179e350c2b78d1883f307e45e6856b177507e62b685711a2d071601e8332837b15744304037838a06f401b85651cc906f60de803726520a940fc426b81be2a3a10fc4511c1107e601b8535092e128421f804323bd071e7308e7d089e39a20e2c21f006e06f428b81c503f2554c2b381c71dd907e601b81bd03f107160de80370a2e087c0e281f99d66071c73041c587ba00dc2b2814b006e14d4a628e37006e549c0de932904d6052c29a94c50ac607e429782a50a2e087c1ee8539038a013415c807324ea21e4961451787ba00dc2b2834907ba1c0c01b83230e0214d4299821f006e549c0de85170ae639c4736874d0a9e36546ee8e748ae70d241ee85831aed14be10f81bd01b639c43a68d948a2f358c71b8349038a377a15cc1bd005a363c3a68de284d7145c6b1421f8b6a0f7401b95270572145c2b3821f074a09aa28bc3dd0aca00da10fc54f043d0ae62da83dd006e549c2b1826b06b20e92135c037037a125c250880d07824cf440e41f985f20bec17781f8843f0f749f04037806e0f743be4069846e534201bc0690efa00dc13581c5037a087c7428eaf0636145c29482b91bb63ae46e888090a5e3afc31b85698df61662297c5390a9e15442aa8eb71d7638f42d2864d028a219210fc21f0efa554c0348efd066318f46f3421faaa639b4034c26b00d2087c742952d1d2d087e034877d043e54fc1358d6a843f01a43be826b043e3adc018826b1cc23a9c71e9525035a09ac0e282b91d7214bc755421f80d21df40de82b9078e3c3c10f86091bce3c5210fc3311c9e150410f4331888a0b04789853d043f257476f40698efa) (ReplayFast.packedGroup 6 0xec7368ec7003e01a40e38ef1006e388472381a9037e00bc40a8dbd01ce1bfc10f873505ae080a10fc03b1cda3b1c00f8069038e3bc401b8e211c8e06a40df802f102a36f407384970c66080c13083c1092e50a2101cbab15160c5c06d9148837f00ec0df41c7840639b4732952f040639b401b8e111c6e06ac380821f046608fc73082471c32111c40581c6848f080c736821f04661c0437f82a9119639f436d8e68847f00dc7088e370356150438182f90e020bbc37f83d10ab2091c6d9860700a6182428b8e6910e61b6c8b58e7d0ae64b72119c21f1cda00dc7088e37035607345df421f9cda00dc70885131c6e06ac2a086d50dee15e473c88750f5e1e446eb42038dfe18a439a86d50dee1bc4101823f05ae4bea10ac0370a26143c7154203893a0f5401b87030dfe15643038221037e080c10a8d851ab6353c6af853d0a26014c0d583b2842b0854289802f035e08cc439821f22d625cc71f4233aa4215e429e8e54843f21cc43c916b24ea25cc2998dae842b00dc7068e2b1c5e06b44b9921d100d080e01b8e211d8e391c77c8dbd0a96014c6bb81a901b2080a0dfc1bf1d8e3b5c1c68d76837f551c1c783911d8501a601d801f00d206fc314895a837f39b400b82150e021c0c913850b037e22cc1659134837f3994734849d1b66087c0df83d4843f0e2c01b8e11034e358c017853324ea21e427192870daa157c73e4215802e00dc7088e650e021c0c913849d0dfe182430891051ce20914436852d07aa36cc73c8e5d070200f40df8d63034e14cc734834f0ec501a601d821500d254ac736421580760854034c06927c108569f080371c22050c73a8e6d0a76144c10a814d298a06fc0d385171ac621d43d7821f005e058472e85310a5a39e473886430b4a285ca55421f806e4c6470841bf80c6226424e84a109ca11aa034c1bf00d1085610a81bf00d21a047638d7706ee3aba034c06924fd0856a988e6c838b1b443214197806e0be41738215077220e20b1c6f70d0d00ee00b801f0e061c0437d803b029a15540e1855f0a12167c07792730a16149c3118639006e384473a8e711cba39e473e8143007a169418d85430c9a20b48ed85651bad00ee00f86fb0dfe058c0cb803b0aa61bec24b81c525ea03bc1dd41c58df60712101c203280507160e581a7006e39a471b8e651c2239d46b18547071a00bc40a8db300c2225c01b8e11005e013424e84a108d6265c154922500e9058e00f86fb0dfe058c0cbc6230e69058e00f849d07a600ee31b8de6803f007c75f81631dfa065c7748ded006e38cc0e28ea30a3e0db401d8809240a362401b8e330352415472c8f1b0de6157a0e2c017003e3afc0b18efd032e069c29388a91e3600dc71987030e0212742508ee908ce113c0e28a0b0a1215544d28e58839353ec3d64197832e071600f8ebf1dd20dec6c4419782c63bf400f8ebf0dfe08cc22381c5032e39640e181c91782552c5df419782c63bf410f8196838b1bcc78d844f1dd1065e00b81631dfa065c78a854f0466111c00f8ebf006e38cc38187010dfe250c5e092730a123c6428585271d4607143dd905905521a9c3698f1a832f058c77e801f1d7e174c17a8e81069a065a17ac163043e3bf2119c01f05ea08ca1a6c221093a1bfc5ca863b07a5071601e91ab0f5e071433b81608467058c77e8bb9043f072c7404163803e3afc01b8e330a263ba41bc81631e36113c36d834d006e08cc7194163806e38cc119801f1d7e3ba41bc86ff02c6157c72c84310d9a0aa410f8e188863007c17ac49d094211a20b1c3790a7e00dc71985130daa1bb42bc8f1910ea1ebc3c88dec803f00dc719801f02c63bf4119c1af1b11058e00f8ded034e08cc78d80371c660b9c24b82f50942154c9398f19054e0a5c21f8ea3088610c44d092cf0a463c2c774864d0a3a1b6428d8ca7114216143a88ca50b7a058a21fc0171bda00dc7198f19052e0bd417382a70e061c0424b84a10a4e1424774843f085e268200fcee904663c6c24e82ef05ea128400f8ea31c1211ac22988991cb20b0c1588cc9070e362200fc233003e15842a98f1b1dfa3964704845305623e946f6401f84663c6c01b8e33093a128400f8efd0a2614bc943887322d63824235928111323962297c01f1dfa0e446c4401f84661c0c380849d0942149c00f846b06cd08ce38086ff0aba38242978efd0de6157c4cb86c91cb2111c02b899d04660b2c97a423385523ba401b8e331d46147c1198dec934b06a46c4499d8a5e3bf43798ee90aba36241c3838d1d463b4c1fa925a8a5f36247048ee9006e38cc01781af00960e4403a876122d614bc36a855f283e396415494a48a5f3ba470480371c6600bc1c881af009601d493a88790a26548472c80630a5e3a024cbc7010dfe4f5a4b8c4ef0d910a7e2f9829e92bb0f9481249578de6167a051c52d0779027600b809d0145217e00b885f00cd254e1fe83a692930f949f5493787ca515a493c3e509a909360ee825504992476258932292030f94a8d48918822224247ad345035206bc84648ef88f24692476c0c5049522462c78646910707c485b424184820af23a9c7530e1520e617c883890f75364002486f9d4a4dd2070c0e701c2019a42ac0ab109b02340794839806e085a40cd39b2731205e2e883be8fdf12bc8fa4661861619823bec03f0729)))) (q (q (ReplayFast.packedGroup 6 0x279434394ea923324648a5897c923305340a582cb039a069c5ca80d3002a008c05485631232111c4b78963139a02547dd8fb11e3e3e7c7d084df25a60e347d7496f86321ff43ff87970eaa28444b784171a2e25e425d94eb08d6197434886e09a2f05340a580951e3e3e8c7d48f9f1f4200bc15880f704121b824b7c4f70a0e052c345896f13420254a314a11a8da4e7c4b0491981a6005401180a909fe141c3678a11063224643fd87fd0ffe45643cb87551a2e4e7c4ba4d178d3a38743728475145e04ec4904a1192c6271c04a89739f623ee42298fa09233053418c87fb0ffe45643aa891912ea02547d48fb905623e8248cc69d1c3a1b84372865d08f624646fe8a10923304ec4b98918972b0b2c0698b952296258c4b0831904ea1fec401829b22aa1fe44b79361253225fc4ba86ff10d533268648df521b9319e26186ca97971c744bf48b78dca201445b4bc1a86a0c525dfc5bd07be08325dec47f0d052ee638b860d09a52ede7db81f1208d28ee0a6814b1f523c7c0d48fa2936b28ec4d0866d13692eae823907b03523d9251dc66f0cee28ea5cac015003a008c054806695170b5c4a04a578976295a510c4bd144129163018a4494af129c20b91650dda11aa525c7fd0bdb1e5c8b085ec948b04ec48a8a3f9b1a1cb431d867b13fd28ce3988db8945b1cc46c64a25897a3592510c7311ac9287e20284e080bf017c4e04a19a8da277a50bc4c32981284e377859884a30c0c1284a0f869a3f2241cc6c31071282e2fa872894132bfc580869b159526ce06f8ae4933b087c346854f073d05ce2608172932f11d4a074973866e46da4add3f71db925163968d8c917f0fdc1e048a588ee0f8426a48a1883e11aa43bc6c30d7a087a43ac2cd0e1921b62598edc887710ec2f34869a2c252c241cc4c30e4120561fc9056901745848be48078cde22c2356c1090d591e462ff85f9043d084601781a9009a35e496e41ff83fe084417e477380ca23f211ec23d04dd1d4e466925e8a23144402681ad2506222ca9047518d6e36fa368c54f22f11a362d68559043d10de32984370d1901be024802b00dd1b261df8dc700091a0609388a5025119ee25c85728c771e5445e85ec8c0717142bc92a68bdb04a43858579811a15d62da87b68ae745648aa93f90e2e159605585d31b2d157e32886e90d9d14ce26385f907b114be291857482df1bec31b859e81871b3c0b786c8802f005c061451b802e40ba28bc0171c4d143e00b92c08a13005c33d449d802e52fa233c0172999078e00b81e28887005c301443f802e4ac2218c0171b250f9e00b8d588767005c9fa40c9802e03221c0c01710d10d3e00b8e1285c7005c171434d802e39ca199c0171dc10cc600b8bca8343005c0d042a3802e4d2a123c0170bd908fe00b93c88467005c9864225802e48ca10fc0170a11009e00b8026842b0c74a7e420380620dc4199418f809a43cc0c741c7806a07c48fe815e80d312c43a9403b993e52b4688401f967e52b45b2400980d200ec00f8009066239b20dfc04f06f649a20c7c04d280501a6004803b003e06fc0e38e371ac6080c0c78069035e39f424e84a11cd20e449438873240a4154730846b1131080e378855e838f063c0a18069006e1bfc0bd85410356358c0e682030daa1bdc3788e791cfa39a43268391128a2f042bc887510e64be48b581c712e6177c73a420389be48f20e3c3c7248906fe00f83310011063e01b83311c2101a601b86ff00d1002600f80370dfe080c00480698a26143410a8e111be23892004c233003e01a401d81c7037e080c123818f001201341548037044a08fc4398879240a49d410f87731c5d087e02680370dfe1bc410f86cd088e48ac3b98e16847f150437f823e844b080c00f80690076071c0df8233048e063c00485410dfe089443a823f8aee08fca904225869a0894101801f00d200ec0e381bf0466091c0c780090a8205143d782a325f10d3603481bf040608cc123818f0dfe2514511869b05ae287a112c01f00d200ec0e381bf040608cc123818f00120ab42a086ff0c9a1a5435085791a4221cc37b916b1e1e33ac4b9822505eb22fc18942a3803e01a401d81c7037e080c1198247031e002415680370dfe0a8c5e081cd19d60c4c3fd82f51836094c63381d905750bd60ea82ba8547150401b869b0af221cc43c916b24ea25cc2ef81d91d9a38a401781610a6641a2004c2a9048e00dc37f8e0d1c7e393c71b81430a26183c17a853b0a2e0024027887510ee38f4419821f1caa0a8c97c85a51c9618cc39c84cd07cd0a8e37f864d0d2a1a8472986f71a41091e01b81ad035e38320c7c233040606fc00f803b00d2071c01b86ff048e38a472785130a8201340c792dd0daa45ac39a88730c12145a123c233040606fc00f80370dfe14ec1a6804d05464b74123916b1c22001471788730c1e1bc46f787350c6638921a6c203046606fc0348e3f05ea012c6f942f5806e3834017853b0c1e49dc28b42a38a7600dc37f804d25ba45ac4398807048e38440028e2b0c1e37c46f78e24848f14ec96e916b10e61bfc2898517031e08fe30486d50e6908ce10181bf003e00ec03481c7006e35bc6af8d7f1ab6183c28981ab054635ac11980571aad08ce01b8d5b0356150428b887322d64b74154821f1b0a4a046ab421f8de2507a101c03b1aee) (q (ReplayFast.packedGroup 6 0x279409d89eb059e1c744fc863908f203923bdc09504c223944a0898511d2126428184ff09ee141c0a58025122a02cc479817d13820c1c09f84bd0e5e1c9c7ef86270ef523ce0a68fe10e5e04fa24cc09511e627fc18b87fd0f2e458424c48f3812a23944c288e911e6245409f8a199b3a241e8ac863a91e7173447988cf0f2e45840948709011a19746ac8993285e2862479c8f3027627aa479c3f5099213dc0a6801502a212c438b87150ba61a449d08743026a0b0c4e08dc313ca51ec2358357092a538a472c3170ffa45843cb8095093304a4384870b011a19742da8d59285e060a24bc4970932461a04ac8e504da141c27b850309fe009400a8023027e02a4301891511d2259c4c280b3273e02547ce87950e5e45646ce89fe91cb23944748015004602a4133826d12ce46f47e585b5285e277c16b866d13f12396133826d11e623944838a1d0e3a242a50ec8f304ce09b4472890722962f2a483c3170ff6455425887170ba6241a4bcc5d32841241e18b87fb22aa51e43fe91610e123814953945f0db216d41ee863f0b22164c48383e1143923ce30188fd229625e2472c4cd002a008c054813f04da18a4319863d1c32099c6c288e5285e23ca6c2c26d0c5218cc31e8e19285e36140c14e19899247bc47493a1078204d424b91871b0a0c0270bc4b312b5384e1f295109c2345c49a34e0d84ea1f3a472c3170ffa45849a390d311ca0b4c4834e098b1e0022701ce0904ba380a704c2d70bee130470480c51c0538261259489088a485a701cdb7027e129c510407b898221ac03d83d29bff03dc028873e8af7014403e857a9bf30a1c9bf489b9102226a104c0f704111ece2a787b29beb10646e24d4d897e129c2ce8599081a353243fc031070e21fa3d8c51902be1ec4a8e4233824608cca734df3896251026f8c2191bdf4ca41df4ded898652ea6f3c6bb2905378e2e98dc09107220c7d741e38606078a14fc121053d07fe2558e1e806f00dc0ff474d82121d322b3c5250acd378613195149b970c0c6e54d9584c63652193c4a7064d377e25388149bbb186c53048a1898a2282505c30b1415376e25391b49bb31494a8f42e385d60b8a3a8c72d0ea1375e2e38e229ba700dc7194189828a0622352c69b0d49078e9f881e2853f0fd414f451b8862146a6e8c2072629372e12c8f94893b08dca1d42f9860e1272171c2f905c5254e19b89529b930fdc43592c5024a048c1b1809d004e0d0c9014dc187ee386a6dec4c310ee1c926d9c2890cb536be260944e9b334e945084bd3860e3a2c1ca8bd29b2b029490d4d938c164a9a01ac03523fa48022b4c4ff09ee15a2532c9e513824ea44ef419d8d2206724d7c4b32a260c5c06b915c925326bc49489cd14ca18d45234d8f80be24526c4c14d029650526c2c65501bd1d4e1ab87529b0345349484251829a053c1284d7b930a23a44f98915270627fa38fc0f10a0613fc42980e70272095438f83071af604f439d4d7f897235f68a793229af7095409c850309fe214c07382cf0e3d35e637a83bc9aef11c4141471f861e1c7c1ec4d738c061ce24cdc99b13252a2e257831725da47d4a87865d08ee251c2208337128526a60a5901110b2357c54589a89abf052c6a8d011041d26a64f2929913f113b633a866709d9266e0c18603135e4bb418b865d0ffa200c8b087f928fe266c4d449a188ee368a4cdcda308ee37f44cd491188f21fba0c1cd5f1ae6060c4d092310ebe24449768315085e543c70284af137626a44e2c30d12431ad481e88d9a12639ea3afc4b30447543c18b4183a95a1d7c0c18223059e2712111d4ad124205340a5831104ea354495385c50ff61ff4086879722c2049c0a98105044640da0c1c14b0ebe52b446c814d028204e447982cf138a0c4413a92a70b8a452c3fd87fd0126023c16b82bb0f2e45844a385a9024e054c0808183206d088e8ac88d9028224842598d5102660aec02b822300fa07bca38475fa95a23640a6814102961bec16b82cf128e27141888275254e4bb42e287fb0ffa200415d85150cce1e5c8b087c903de01fc2d4812702a600cc0808183111e4f140d89033009614f49a7418382fa060c3af4d738c0626bca568a2e9adf02348e94d6b8cba53aa6b4d4eb1acf19749764d6589764a2a6afc9b525d9356e25d8a32849f1cb41274d5982a2052c93e4a3b812a28ea4bfd39f12fd355e1ab80089a2f12fc68b4d53897e4e32458c66d08ea22c26a8c4b322b5345e3978db898cf468c94c497d824225f24cbc113132d25869fc944726e924c627f8507242e319c236491985a2246427b850705ae1a1a48cc9191262258409c813b11f9258616889611a2e24c448c82cb02722394473827506320a6c40188f30ff2207494c841711f11efe182814d02a21efa4b0c93105ae246409c89069263345c16b891905960b444b08907126204f44c78a649a9f11fc268498f89660c542e287fb100602348ac87f90266134c05583dd01e5258618a87fd22c2263c8c18960931f0c543fe91610f2e05340a592a70252460c0f781f1131e1f3c81682ab2011345e16b891913f223a409c8b95922a0b2c16889c1132609d431a829b13ca4cd44ef491985ae0b4448c4a11801221aa4bec6ff061a461a48cc91913f2259ca33899292df1e7c464918292c727044c989f909ee141c09d89150c6a) (ReplayFast.packedGroup 6 0xd64fc866f132500ae01581390069012601f871c806b250400b814b1aa207f2015c90d1282180c4a784b325da0c5c545865d2a1e252c99a8946803b0bb424f8726802f005c28184f702a203c4076802b04be205c00e80170056096407380ed01e202540dd815101a613dc00a814b01c607dc1e084ab291a0d1c2e98173073201247a18f251e523e5c0f6807d0a3200d2024c14b002e034c07880ed01ce071c0a680491fc23f7c0c78ff4809305340a5804902ba3eac7d38fc31f7e00bc28c85410c223f420aec04909ee141c03e815d0ec21d942f2883301720fa4095823d05a21a144da8a052251071e7de80051fe6446403e81c683ef054400b802b04be140c27b85d081c7140c27f877907a9007600b802b04b2039c07680f1012a054428184ff09ee005400e83690012038c1a384ab1c5a22fc30384c707aa0d9c43582ed1da2361c392838f0a6a3bea071c0170056097c0a8850309ee1744a764073a732206488983891f0900ae0dd815112a2005c07380ed01e2025427f84f7029a052c0718005206e3d0c7ef8fa7009a00ac1b4838f0b36419a015c07d0056235c00b80d30282250c03991f30ec61d844a3876f0e8a179404c81030f3602ea071c1bb02a2038c18b894081c725443fe91610f2e45ec0a98709127224f432e8d58812b06ec00b809504be250407185b5254e2502071c0a5029e052c9c3821d05fe060a04ac1bb02a2005c0718259018a02546b9894081c7054413481f701c627ca0fbc01709ee140c0a885d107ee03b40fb40e392ce16f4071870a83ef1edc1e0873d09560b4c0c140e391921d6c071831712cd038e27b850302a21744071826903ee1edc105873d05a60c020fbc8c90eb623143ec808d03ee0c5c4c2420b91921d6c45e9159002e0fdc0a8850309fe13dc00a87b707820efc39c84ab092e25f424c834710a64f9c18b8d8e83f703dc019857a8377005c078801701ce069c0a881bb002e07ec1348095027a1ce20fdc1bb002e05440fd823b0e3e094439c873d0dfe1bc48c381390416005c27b801529da0f049c38495068e497c11e4251827a005a11dc1a7029a052c2b48e448377005c11d80ed037508ee0d38151002e13fc27b814d02960ff42cd80248377005c073814b029a009427f8151034e13dc2cc859b23e606ec11d801704aa05cc11e850309fe13246ae860707b108f616782d51336060c5328914837713dc0a5814d0376009211dc01709ee05440d384ff02960534012859b0a06174407380ed07fa53b471c86f5114d05460a881fb81da005a0a8c23d047607ec00b8403029a052c0a88025117e189ca46423d802e100c0fd823c8477005c132894102e208ec00b826503f609448fc893e84a3005c132823b04a21c744ac84c904ba24ec131893903a207ec7ec875884a308ec26481fb282508ee00b840303f608ec11ec629291a18cc07688be8477005c132890d1282097449d8263127207ec201814d029603b418887fb22b2455411d81b712b24fe405b82271eaa40dc8428fab03e23bbc8488631211908ee9ba81b712b107ee073801683db3c940f88f9682a305340a586330c62009647a9345206e06b48334017829a053c00b802504ae05442fb823d03da2454474896713fe0fd40fd823b292e4d4a0fdc23d122a094470d89c1279e27920f6c151002e00940fd8257062e1ff43cb81ed12fd08f60a6814f06124fca0f6c3170ffa1e5c0fd8025002e095c98181ed273e243a0f6c02507ea0c5c3fd915522b207ec00b85f704ae096c0a6814f0972525c0988dbb0cf60c0c11d8e1b047a4f3c0f68974847b27344e384531c0907b618b87fb22aa36ec25c915902624fe440187f910021f249e78eb10562291c4a582bb09a64a9c0f680d9036107ee01280170bee05440a6814f12160c5c3fd930307ea2374a4b83030476239c70d93cf11f1054601280171aa604fc0678095829a053c1859404804b00946db8016804b47c4012405f899a420a012c0172106017c0128a450e69009600b850309fe13dc0a6814b0dfe0c2c396802504a6166430189f312820254722834e812b180c474801704a625044fc856d09be13dc0a6850702a2052c343899b295a19bc4ef8ef30c3e07ec1f191f313b1017e3b98017004a094c04a805f0ef608f40a58e310a0613fc27b8507069e180c5228687133627e4337906e847b005c11e823b1b2d017e00b825300bd1dee3b98025002e094c3b984ff09ee05340a588f5148a166204ac14d1ba639644d2805f8c062502012c60312ce27cc6fd88e8802f00943bd801700be27044ea8983139e0c5c30187fb139a455448e405f804a005c02f87390ee6025413781cb06321fec3fe915522c24a9c384865d0f7e0b5c1688a71230626ea3dfc4b128f24d84a2f87170d22183437e8a6c812b005c01289ff13e623a4480898480bf005c0128603027635ea012c0950c06261404a813b002e1dec04a860311d227cc28184ff09ee141c01289150166365c1f9863b22b2017c0b98d8d147e27643bb89f90ad60f8c7f84095812a04fc4be82ff002e09bc3bd84ff0a0e072c16b94010e7a2e3c6ae83d107961b3c49883a529fe060c4ec477b802e0b2c13744998dfe0c1c8c3401789321bfc04a826109fe13dc28381510ef6048418680170f7e4ce416c47bf812a239424c877b04c225040a6814b0f7e))) (q (ReplayFast.packedGroup 6 0x12ac42048f586ae0fc49f448f38e7a0192410c4c7104123a625a944091cf10248f948e587e239ba46cc8d9171d0e0619b838091bb1c5c2e993e691b7130c20f846891af0d8ca65489394b611c4521487790ee295423f8a2a90ef11e42388a3c8ae70c8418f908f0ae5216e4f3847113c10e7e905839f0672054241fc86b07ea1c0400481ff006a0cdc9d548238a0e1bfc4a483170ffa1ffc40191610eaa1fe438584d50b6a0f74412882310d61dca411c8230be600fc348863f0ac61b92412c86b1345208e2f9904f1cf600fc48948218e4a1ca42f9873c902f1354411885a8f230314128461f861a40f22c9cc67230515966e2841b0295126639c806488bb180c30f86030aca28042c989e70932276c22e847b10411176301813d11d6164c4f384b70aca280425f849913b60c8418e879113ea0f8c40b845b08ba1a4408988891386261c1838dbf01661ca426f8fef07a243d240bc6030932276c2b28a010b261e444fa83e3107e209440b8821928a27ea36fc56b0dbd205e18d831d0ad60e4a2c9c6030aca280468b89f50952164c24c89db09760c6c18e881713c20fcc27f89fb0bda15ac24088210725205e37f88408b27180c2b28a010932276c68b89f507c6164a3d5c41704a2205c6e245658c060c8418f813b122e12e43fa849111a61eac9ba856527f121c69f7859690c345846b5870890a71b149c74841a666105c092812310620d8c90b4831a7aa008a33dc67b0c7520664358251102f02fc07045738ae61efe2298dba8f37002425247918e5e12fc2f9904f07fe0f6427092ef0aba4e3a3bdc31b06424d1c33b92128ef3506c8d6477394de141c51b47598ad6224c948471f8ce61ab224cc49909520c5c95387fd0b6a3c3471c46d7926627bc491468d9cde16d436b91f28c630d5ca6593e925aa107420f862323a2054419f814a8c4f0d5c2ca451b8a361c2a24cc4990c3f04ec48b4593827a23aa2b9c321063e12443d581308a3716d473744998932180c28d4567a5da0c5c217926c8a6b114ca7a451b8a6a15cc50084bf0a3612a450f451b8ae6280426e84df0e5a27ec23a90d313ce231c8a28129011a36ac2b3851b27cd15ce190831f0972209c3ca88bd0ad34d94093453593c215a46ef8a010a6a12dc4f384170acd15a625c85348acf0fe44f393e70e32497a28dc41d0479143e363846c8933143c24c860313ce0d5c1fc831d21fa27ec3968a0106420c7c25c92d50fe602ac3d193f88a1f1264301850f0a3614d6190831f104e18ea28dc4ad09720fe46ef89e71402105c1ab925f0e320f4a287c50713c114261ab90fc8a0f0c6c190866d2426434a281c321063e13da27fc4bf0e5a138224cc499096e10c43d187fd1c3a0b3c18b89c2893312dc190831f093213fc4e984910f3e04a404682c7080a47cc4db946d147913fe25b8321063a044c22e88410f56387224cc32109321a740898d9e8933126425b8321063e270c27bc7f3041d126625b8321063e1fcc3fa87fd118e460c18b82c71329125e262921688cf131c99044438aa60f5a17ac1d105e910fe69794ad196910c618f83210fe50f9e25c83e687df0fcc91143e78ae605c21d9c4ab0e12231c8a383bc8703163c924434f80c2225a1a6c179196619dc696433d80b60db495d92af10e10cce4358346866318bc8c74017807a005a184c4b109662de217cc1ef0b890b9e4d98c9885a7200c3fc87fb22aa12c45dc92a68183030412542a3897a0fcc1e9425b852e48a40b04233892a0f0200ac0150465094e00a8dbc84a300546e44247802a283a11fc0150d1908f600a87908477005443b421f802a267204ec015013906f600a81bc841700549674209802a146a0fec01514bd07de00a850e83db005428441c7802a55220ddc01505f1063e00a846683070054221415d802a10fa0a8c0150861053e00a83e6829b00541d940c9802a03220a5c0150701050600a834c81d7005419940a9802a0cc204ac015054501ee00a8246806b005411f402b802a2182013c015043d008e00a8026802f21c428f9330802b00d40a58017029e13fc01581a700f603ac07791530282025400a80230c0623f2011c60301bd005600a8023015200ac00b8967147623a20a0c4ff09ee00d416a802b034e03ac2ce813d0296053400b807b0ad218dc43d80d306d2053c07791530c12140c0a08507012a27ac46d897b06261ff41f781ff0f2e20c45178129024e0234048809702060efc3a292f51e5d025601a807b0056069c07586550ad100d603d84f70a0e058c04a802b002e05340a580eb0df600d45d540eb8056005c0a6814b24810256301807b06321ff43cb84ff0056052c0a680172482069c37d82d901de03ac39b849924a20c0203dc02b002e3622015c0170a0e052c015818f00f60b442b390db2006412c81090c9007310bc01c820880f7005c015891902a202540ae873d031e188c2c986370e6e13dc28382ff0d0e0b9c27f814d059606ec36781c7027e2e3c03d89b5030642ec4f588e907c227620e3c017005624640a8815d09ee141c17f86870272357c5ca89f88377005c015891902a202540ae873d0e6e0b2c0c7862305fe0b7c73d8729098626a4494418f8056005c19e415d85ae00aa0a8c017029600ac48c91c3012a053416b81cd01c718b439e40958056291430182cb05a2258c4cd94ad13bd) (q (ReplayFast.packedGroup 6 0x2baa2b3caf510462b5c22e8a7f267e159c57c48238862117453f8afb096204ec57a44318862208a3fad0d32346353a218c43115ee2b5c18b90252a1e4bb41ef87f48fdf1e5c8b081290e16434c04685b528aa2baa218c8770861159e22e8a7f061a216a218c431099a1ce418d8afb08ba29fc3f78a9d238a2aa430488f70ace455438b871515ae17842ef92ed254e193428a91508fdf1fbc44b887788ba29fc18684310e562be456b885b8efa51d455d47ef8862133439c8431099a117453f856726062aa40e882bb15ae1cdc9769231052a0b5455d443195ae40941ee87ef15ee0c5c1ef950f08611fbe22e8a7f10ee117453f885b15ee1fbc5548ad70992033ca2f83dd07b2174ca2047ef923a233c8aa91610e1616d43f7489795ee45ec464875b062e2b5a43bc71d15f5216e22e8a7f0992159c1fa91550e2e174c3a183d915ae4a9c42d85b5069e18fa433c58f112d216e9769231254e381421785b503fe2baa412d04f0be61abc35980950412161431f445d88ba208e57a860315ad201e02880b50ef71e5c3bd47f58cba2b8c6fe8aea8fdf1e5442b88bd0252134c384808d07ba3f5c8f58aea8f57528c897477b8636049c09480f700664d0a3b9d15922aa3ac415d45678f2a215c45e863b02521c2c3848af5011a16d47eb942f15d514268a7900e85a70c6c25c83170ff6455438b87150a864bb495382d30cce19d4433450786360c5c3fe879725da4a9c09481270b4a01f43a784ec83f74fe40fd81288a070b4c18b445d899a4ba2218cae30d1a2baa0fdc31b03f6049a18fc31b0cde01448c191d9118e03dc0829145023a04a48fb878c863b0d0c1de431b8636140c18f848308f20c7450689e710b621dc2e28393811a390218ec393063a1bfc090886b0a060c6c18f847f07260c741868483140e0d5c46d814d06760fc46da431f8636216c4fd831f0ace28f218fc31f07260c7437f8321824221aa18fc85b0a060c6c52a84af123621da18dc85b0a060c6c4fd831f0fde295218fc31b10b60c7c53789fb0726140c09c8317126e242218fc85b06360e4c18e830d0dfe0484281877d136e1dec4358a3c86370e4c18e830d10b6140c22e88210d220c8418d877d100e265218dc503063e12bc19089e710b6117439e89f5063614244ed43218a060c7c257845d063a216c1c9830d10421a44403832113561df4527894911f50c8628193eb08ba0c7442d8393061a20842818691100e141c26586ff024210c4412877d254e208c45b8611120a1eac3b9431f8a060c8418f92e48ae702342e2431d90b615cc539831d127e141c5214627882e189a18ec45d10b61cdc1c98121063a1fd4435800906ae3afa42dc57310b6280448b8a432462042416a89bc922f15cc42d8a010a060c5c3fe88030f2e1fe4094808d2942250452d902513420f748f98a2290b70e4c4e28923122e140c190831f12424b94188885a924324842814923942e248a47dc393027223ea491c9170a06246c490c4af062e279a48dc50306420c7c413879510ae22f409484d30e1602341ee88ea922f245c3fe91610f2e1fec1c9830d0a060c8418f8709024e209c257933f12420e4c2818a2b13ce293c2178139129223ea48bc7fd22c20e4c265830d0dfe0484384865d0882371436bc343083605321c9c4310a060c8418f8393124a12bc4a188270ff50e4e218891706321ff42188797024e45841c98709085e528449143938862245c2b989350a060e4c49289430ffa200c3cb91610ff204a438584d5011a16d41ee83c123d6125436b86b52726497c49683df1235250e2188319122d205e18386c710410e4e21889170fde140a18dc50306360c742b583df102e0e4a284c31d0a11224e38c88f48feb15cc52d89410a060c8418f92e50fea224c23b88c71cae288a27bc3f10d1910c628184b306420c7c4a184910fea10c43cf88c710b21c247eb84f713c1252e1ab83fd1b6a0e9490583d3128f149c11e4943863e0c8428184b30fea231c90f850309660c7c19084910f3e04a4046843110b2134c1ee91ea89ef0c7c1908503096613da49fc5730a0624fc53948938ae6224c281493da6ea4fe42e9893c91d716d48f545738a060c8418f93b70ffa23ac18a850309620c8418f93b710b2134c1ee92e50f46233c48b93750ae64fe42e989e7127b02ac70d48eb8272140c2588321063e4edc42c84d307ba4b9449e879f119e250c47583e507c24e7c4fa89db12d217340ff88dd10b5250e2818321063e4edc10749418a0612bc2588a5a927f11fc521493d8a060c8418f84b1092124ee35c86b1004d24e6046892b8b6a22fa486c3f707b123fe20b932c8a0711744f6850308ba243453584b9096a24ac524813911fe11744f680df1362048418b87fd0f2e51b451884971aae21aa499c3c9171d24c618386bf0e5124a60be81b292331074788429b84ea0a6a48ac6ff1031243e3638a0a921b117448788ff01be26c448689ed061a132c09086ff062e4a9ca5687fd0b6a28c43cb84ab1b8a04a420d808d0786244e1a1814c921f04e4486c45d13da1bfc495890f14ce243425b8a4913de4bb4518866f1362037c40c88fe921f11744f68317254e1ff42da87970252023422e890f078212ac518946d05aa26c2487c45d07ee04fa486c31f0642209c3fd845d062e27b2485c6d90e1123f626186ff11f3) (ReplayFast.packedGroup 6 0x354c67c8cfb1bf6301c254830b0dfe181444483f30546365c030855d06ce101467690d3295a231c646914522ee04a40648951011a0cec90140b38186180c0598cfd18a6030c218813b14322d6a059c0c31a2e02cc18b87fd0bda030a059c0b3018610c467e8cf918a64e0c09d8b5a8167030c30180c3128a33ec67c80c3086202cc64694ad230619bc67688c7080a4514671812907c615ac04685750e0902ce0618c53086204ec5ad80b319f233ec2f6889505a22ebc137856d055e0f8c671840519da434c46391450252023406d87b723a616d430985d305464af47af42af8bda22548a085790c3103762a18506818704fc6db813f018610c406f8cab01ba0abc18b94ad254e1ff469185b50efd0abe061843101be32ac8f780dd09324bb4a56865d12d2348a0b6c3f51049030e06e80c3027e10c40b692a7062e16d43fe91610f2e452c094808d285e3074869950f185612c499f8c2c82db10c497692a7062e16d43fe87970252023415786d702da0c5c3fe87970252023495385b50daa50bc18b885d2462200c3fc87fb22aa4a9c97685150e4e31a46948a2719420f842588dad0e2e199c24485e10bbe2124416485da95a543c2588cae8e4f517c26a842f1a511b5e18685f3036e35541fa84670e86032c24a83bf0aba0d9c19d833902ba472c10442af862e1ff43cb8129011a4a9c2da92ed00920b540b6d42f10061fe43fd9155124a12c46d687152a1e368209bc937253d030e8f780dd0862030c09b83170ffa45840b68c751c2e2df20b6d17b0e4e2c8209bd2ed062e197440187f9229648c444d8c29124e10bc4b48c1c818704fc8f780dd08621b5c39e80c3026e140c0b68caf28ea35020b6cd5d1ffa0f942e986150b6a4bb491883171002200c3ab87f90c2e249c4ac86dd085e349a09bcd3d28ea32b2061c2ff01860c5c3fd87fd0f2e458409487090e16023432e85b51bee0b1c13786cd043643740e78cc920420aec1578cd481870bfc18684cb1aba3ff42ab80c305e20bfc976865d058e0a9c367816d2556052c09b46d781ba10c436a82d50dae0c3418292ed254e48c418b87fb0ffa20043f3879722c21d5c094885d011e024c2818c7912ce335a36bd1ef01ba10c44ba83170ffa200c3cb91610ff2049c384865d10ba140c493842f1a52207436b844090bb32b442e94ad07ba0f84692851b1a25259e28a83e50a0616dc52c8967195d25d621886d525da48c418b865d10061fe44bd8927085e25f44ba8969059e33324bec96918d125ee65694ad12d234924bac431062e1ff43cb81290126023c40187f910021d5c3fd87e724624a9c97685150cba1c3c1f285b7124e10bc4b48a271942259e33382950202259c15a49699226110215ac1890569259e35585db0a7a185a489c6ff0996371420d830d1225258e8c4934692a31bfc44484c726de129247bc7d3105921b63a5882c90b70c2c3be40dda10603723bfc7970b630fd472691ea81bb10c46298cf701ba2d6c43687a30f2e16c49cf8c068b6310c46298cf701ba2d6c436915910ae1e8c8b08797096616c42e681290e123f5c046942f19d903762d884310efe03746038cf719f60fd48de8fcb0cda16d4676885b1cde4ebc67183e1275903762e68cf719f6132442d8cfd275e1fd406e8cec90b70fd467b830d036e17cc3be882101961d0c646855d06ce52b47378cec8eff33dc99f93af11ee301c9cf93ad0f3e0f844648ce30efe216a47bccf709924cfc67e93af01ba33b4a56885b85aa323206ec5cd095607fc42d80dc90474b449cf45b1886233dc67c882307ca23dc5ad89510e7a35747fe85d30c2a16d42d889598956155c09084cb061a1bfc2fc81fd068252a41dd45b199f633b49e685b092a333e467b843110462d6c47b894f0862314c67b83e505ae2ebc1678cbf265e05f483a83f127fe338a4a7c2d704dd252611e8e7a92871d3c27645e78bce0d7c414494186720eea49fc5c1126f220441445678ace0d1a18dc31b1bfd15ee18d857a89db0c6c276468186361a020c8c31b0321198e18d86628e9f0c6c3a741898636062249ac31b27a11a9618d86a48e8f0c6c3a3400d8636003239fc31b0e7d20a618d8828905b0c6c416492d86364be2415c31b1055219618d88648e970c6c3a5474586361d12355c31b0d5524966a0866d1a51248ea568b4292431edc98491d28e1b19dc386491b8f6e246c8e94405880a1a3248dc1752611245e397839492134b2420d80c8920b1cb48dd48fb8b9a417243ad16110e90b3618887fd0b7a07441668dce90bb517c69f477f8e164d1c2da81ff19d90376269881110b221742e991610efe4e8438580ab0b6a4bac06e48f799fa314c4808cf891b709d48eb45b1864a434a061c5b1018522de1ee868c9137226c1f28c28913730b45ef951b1851225e94f889b0cf121de05581b690b70f8467148258e562092411cc532a3233e23f7c9af0b891c9e25995191c262f7a22ed155260d053e263814e8863117453f813b0861159e0098422886310c457a845d14fe208c1868ad7095a159c57b83170ffa20043ab885b15f21cf43f7872715c6174c1ef93d290b7117453f882308622b5c18b87fd0f2e04a404692a70b6a48c497687fb0dfe12b4090885b05aa2aeca56829515d60aec6fa81cf047a16cc0548e7a829f1c94357814e90b70b5455d94ad2902)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x45848698d490d7312c4a8743cb8f2e049c8b0936509a9001e266873b07960f9400343cb99a234cc9b08d30800f1354a2f8d35090634441f88006853319cc01484cd0197187c0658299014e40c44ce42998c3e40c40a5830d0e7a20847fe86c30d7a08f41e5884905311ab62a9846c8ce70b54014459587f60d5c2ca93e908da107416388ca8c4f17cc47a45eb9bae08ea192d0d308fe0c92282c4c3121d0cb65bb848316c90c8624994b083db51ec35c81ec85c30d0c05383be82cf33d4a368c9482bb18f4282407399c251b46444029899a04fc0148627099a01cc09f40c787ea0f4a039c321005100ee56e848315a500a68f8802907ea1734260812100760d5c47a85eb0bde16542368495094225040fe403b818e00ec03993cb0ffa2164268848f065a0c644ba86ad156900ee06380290d120fd42e684cd02ba1cdc01d89751082253a01dc4cd0e6e1a240b3803b05c244a43398e0510490b86a568e051a6900ee34482e10e863814336803b10830f8488e47439c0a32e2170ce051951059e0b3803b09620b8464b87f519390b86a5694751a1d057606380290d120fd438e85f3053e187c3a18e7b092a0d8435e899502ba0b844ba9473129e0f8488442e18f9a1734094808d077e03fc40682e105e24672003c35706d204ac22390f90b2a409c23693e9083a001c15488ca818f00a426080c709560e7c0048840818f133409f80c700524e4c49282b71276174c6f988d4924b00a4063839f07ea17349c9893b0ba62494402894f07c22042492cdf3124924ee1fa85cd09820f646eb863f0196161449d8986924b209401d83e129f1031e8f880c7005204843188a10818f1334063813e91ab2ad4a568ad4873f0fd412dc4c106ae163c1cf88f4818f00a49c98631018e0d8c4c3869111aa096c15b84b10d0611f49c28ad491ab00a40638363130e1a4431888d5096224944a783e11b15261e2e68deb12a226740538d54929f3384a568c88924b00a446a84b1018e0fd41b187930de251044518deb0ba610749648995133923569c988d5100b201467a48d5a72618c401d83e107ea1734412847d27d5031e1fa85cd09820f543a194cb0196031c314841f0ddb1bb4011482580760f84654923125da0a5c2e28005011a414a402d4ad19290ade15b8af28ddb029ca538df08a6f45648aa83cfa7f24c149ba43c38982002447c402980520ebe26683af0c4e04fa1d7c4cd027e0c86004832080531334014813f06ae1654236841d083e23d40b985570436052a039d161124900a60148073075e4f2c34491290763488457894ad15810ebe03984cd0e790cb618c8ad4856f52b4561425b95c252b455b42059ffa0c34a544029899a04fc260802908d2107425184a1092a11b4039825b079e086c102855711e9096e260861f07b647e44654205898200a4234841d08da1a44039898704361b0c2a8820507c2096a0b3c3e102cd096e0b390fd1f1a0df48914167a8e6120c23e945f1a6900a6266813f06c600a44ce88a125560d8c014899d1142107c1b0898700e6059c1e88ffd0d960a1c07f41678c3e47e436540299b6e04841ab800906c201cc4c384c1014e0f0c348846308ca0adc279864b0d7a1b0495285970f1e059c1e48029139208141f0910d104a43aa014c0290d120efc4068025040a0f848869119200a001488e848308fa146412d42058076081434188d5100a51ca0b3c0a702ce0ebca4642b7814e0d84424899502cd01ce4c384cd00e604fc26084690946128424a846d0d6a482c3c98db704360f3c0b983db25aa174c92383dd23be2044a83803a8437125442480a702ce4c3c15b821a80e7133409f84cd130e266c1ab800906c61e4c2608447133a22844c986b1129e0ec41db89a310921b541e88dd7004e1bcc3768072840b51e401d40738a1614dc10280732192428c86d842b0659268e20f89a2929f1e4c1b1899d11421ac4424841f1b6e0d5c4a783bf0792268e4d1903c929f20344a7821893470ba407f499d82961d624cdc793014e0f0c3588849132a04fc0b3cdb702ce40f24cac849014e0f241e883bf0437375c1a2802682cf0b7c175821b043a059c13743c3814e13044a8846b078610741a28849004e0f041e38dd6930f13344c3873c9327048ca1e4987930e04fa1e1c95108d60f0c20e8848930f271439c405987a636ac11e4007800e01649464985993e042468847598eb2027c0114925924a4884384494786ae4f9c6da89470749260e1fd8eac92ff316423f8c5092fb2cc48698b3892f70b4413790c892eb25a4649867719e525a6337866d1915259e53d847d14f9254624a933a926f2c1c8698af2924b2b049a38af0913716cc013489594fa434c541485d94fa11fc541428185020b0a424c5cf0b8e009a3acc759004510d63368434904b0e1488943cf8296107c1e794ca8f270d8435c846c8eff107423541ed882e07b449d834129dd1d66112808a8e4f107432d470596b211fc5b046d78bea1e4a320c48f234d18c61fd86308c3317743ac461386b24d622c8c01b06cd056623f8c1c82af055c0ac886c8af3120c5b34575823a141e931800c89d308f441e4195896235f204ac1950bea0c2c2c8872b0c821c8c357809489130d3c97744058a2a04da157c4f309d1030e2da930e8167030c05982af0c0633f409d867b16b50abe21889050c06) (ReplayFast.packedGroup 6 0x2e5c1318b91035a40a45d8947515c106b65d88a6f05e905e612e840b04ca098c0bc8c0918aa05540e881ad14fe091c39586390c523404575866f098e0c1c37f89310e520b047228ad70d12058c8f584f106024afc9254247a52a196a0d6c5b50c4218cc2e485c30faa091ca4c417984c63a64571872b0c522bac3918307081609941318a7f02aa09ec188862b0ffa1ffc3eb8755285a023496383bf0e52493434882c123d634b40bc86e1206a06b47a04aeb8e56099416c4ae3a52a2b8a13dc25d06261ff4167916104f52b8e74c865b8816099432d82d895c318245e941ab83562b5e7a09063035a40d24fac0cb13e92aee7fe8e7b0dde1cf20d7c30105f906ae55d81ab035e3d4255dd08903523e3a065cabb0196281255dc37f07160e347b84aa99efe2c2c1bc8f7493eb53947be489b98121c8ea3a8c308cb717cc32d46f9886e1bf232dc72b0c7e1be4379857f0b0a1c8c39082e905d6126c32d889a8143028474740b980a627d405c4a9d86364d02545c1d106221fec3b987fb0ffa45643cb93f928a604a40938051012e02442ba48ed84ba17dc4764a7f9b8e3ed2143c287250929ce83f938121b929c64c9809c8e4b4b1c1df802b0e4929be5cf8275174929b674a88ce94d70b3c6604a67881239ba532cdc726d653b249ccd7f164507ce0fa893903e5297e07b81070af5296e12c80f294b312e4a4d4a55a40e33722bac1030ae9293e0e88ff6921b131c062890c94930a54897418f87ee36ac0c7490d8c0a2432523cd2f1afe31aa522c1391689279609c8b8488bb11744f249ab9356167a521c1e11c0d28fe1a69388947b0ff4503c357140d22363a2888c94770b5c1344a3784ea040433386750f9e0acc0ec8188946308ec48c41df83be4d52373c6e708a61b820a4c14702920aea21ac415086928be20a92f321a528ae13f800c89eb13d49174a278bba21ba511c6b7031d287e1a783d8943b462c18b4a19a35205c2507c27505e928362838118940f26949f34a05a1ce441c1c38f7e8d0303dc34047ed8fda4dea500c4b10f2a1e5c3cf915510b223249ba948709a5078e2fb81e2812b1cac2fa809524b2352a4ffc0e7171d27ee13f882a93f307746e549f58e8a1dd24f9c5d3291927b675a8699198927ae34c868285f305c43c0877305f21c2a485ce05062e05c43fe915522c2242ca3c49e787be1352282d00b0a0a1cf24dec9bd06210c7e8c188bd22b2514c18f93f893cb45548ac931712c1278612e80c513c126ee06289ba93c3100c9bc49df89a60f7406285f726f10a7614e946493b702ac4ea49d986ae273a4eac3fd2891274e6fc814c939f13049d3419180ae06424dbd2a5136d26be13089ae9227048448943318a460cc24e6c7011be9271e00380b293871bac97e44378a6210da10fc5ad043d06462a58190938302ac96486008ea717bc1b093e88b2b4c7c2ca85570ea526f68a69360927b233c3d1893c93770ff498f49b7a48e08fa0b5c16b03991446378846c875f0e2428841a3875e068a176c2ed05de21aa3b4d27f0ed211b24dac5dd1f9d26ce1ef951a92770f7c3ae459586ae4b142ca48cd847611aa2cac35709824c7c49d88cd0b2926c67f380d91eb926be2e6949c8d971b2c23649ab844a1662057c5ad0a9e186c30340ad815e02b43a544978982125a1aed27f0a1e4d420d1c6ff034508961ae855108d903fe17880ff044926a62619324934b0e941d085272419260e31184c11305268e20e89c893370d5c26083a51b6a4fbc97b45a189e616824c3c3fb29691b2e20e86ca9283130499286c7212523e626088f892770d5c453455b839a156c8e4416982d20732492d0b3212e0e1c7ad490f85fa0ebc139846a91970fc44248e6e8f431e84385484189460eba41cc7a322b21e5c8b088572a1519ce3c98848834b1e3c0d2846c8b2b4efc3034581a32648fa1d7c4a129720bf210dd3e70011032e1c883851ed900a62ff8838800f0ebc266813f000e086c56a867315ba11fc065858100520b1c38e8ac527622b7a10dc4cd027e16040658673000e00a4163871d04360f842ca947320bd086e06585810e3a00a41fa8673000e1654a39910c819719cc0038029099a086c56a8add0fea12c42598adf019629e210dc4cd005204fc33980cb000e210446588110ba6086c47a9472843700a481886830d22086a465ccf5064a3422420c3dd07ca0f846788d0719ce12c446e8825919e5434469474389864e2a24bc993019106f60a88361018d001e266813f1b6e1d0c24b84cd005206f409f8007108219cc2c085950d224f2c41282c7287d160633984970b0121063a184cd005204fc818895108da17346aa8363014e26723a1c007092e1d0c34884cd005206f416386730e7650fc41293cb277223d2412c68322522bcc3368b068e87133409f80292062086e451846d083a0d8c1b0821b1339125e2668029027e0124266813f0052125c06545eb8aba15441d24497938a04fa003c4cd037a001a1e5c7190bd506f62558417027e048426293bf082e228c8df881d037a125a003c4cd000e04fa14cc48f1a9d001e18a8029058e1ff43cb8129011a0a64339800700520bfc2e683f51aaa0efc2ca880d1cee0a9ca1f89508533001c024802881d303a411740078ce60a64811831700521fec8aa83cb058e001a1e5c7fd0e860f941e547438ffa)) (q (ReplayFast.packedGroup 6 0x11e423b93011bfa2b9a44bc4cd062e4bb43fd87fd100619748b087f9112e27bc48592990166226c37f830d0c3e0b1c41080ab0d220b4447c8a8d23522b2244dd335126d225e18b87fd22c21e5c95385b5153e04a4a74808d160650bc02489370d722bc243ac911138d201e33c8807138e001c257895d03d647d423c87d5062e1ff43cb8471233e0f7495385b5025202348f588df009234c2418c47923e9201e18b88030ff219e440380b3095e4a644ae914b0faa30e40248c34900f4bb432e83170ffa1e5c3fd87db22aa13344039335106227bc43a861f009202ac39e826d1ffa08142e990bf24aa0f946104875a73e3092418c4cd1062187c02480ab0e7a09b47fe82050ba642fc92a83e5186920c69cf8c38900f12c438b945f1216174c1ee83e127ce51ba28dd1610a351ba637489488fc712bc9d646798cf20b5440389c7095e1f8c8fa902508ee11c41ee8ab70d1a2ae2403c67905aa201ca748a96900f19e416a88071bf62f5a403c3e506261fec8aa891d233e53a405989c517ed1f8e257895c8cf319e416a8c41100e1f8c5eb89c70daa1f5670284710fa9201e33c82d522962a8a3f1d33f188919e633c89c705aa201c55f87e3138e53d435382cf1565201e2578807233e4a9c8fa83dd07c216d42388c9b1cde3292403c6d5267e12bc0f5919f254e47d41ee83e10b6a11c43ea8ca91cde327a3fbc3dd0fd31a3457447d5895e0c5c97692a70ff6455428a94f50e2e1a7c44b46798daa1f5416a8abf152e19e43f1d33f158519e618887fb22aa4a9c2df85b925da238c258871728f21784326882b113a543c33c47dd95e6370c56447d585aa1f543ecd14b17e51f5618988030ff21ff43cb933f273e04a45fb808d25da4a9c2588fd70b6a50bc5f6472392264ef2383c0ab28411ade2d281368d4b102c05285cd1bde3652310c2750fd105e613a87fd02f21f8c9b145d78e5617d4323441188220e9a2d8c171254e527c2e243ed88220e9212cc4ab106108e6143809c82f31fec3fe82bb22c2512a076c40b238d037609c80e701ba03b412a8c5516ba05e467f82590b6a08e45138d0284b303b406e8c8f270e51da11cc0f101ba03b412f8bb1191e015426383d507b21564a3b8157a70e273442440ed81ce05e41f6873901ba323c604815704b22ec40aa8cff0b7a03b40788a65000a08e42e9860f07ae52346bc906687db24340ab4239a0da41ac11c8ddd0049055e0bc80dd07da323a097c1d10b7a45ec6c1809110ea22f446287a30fba0aec3ec812f24aa08a42eb827904ee4a4c02b85db02ad0fb66048c5519fe03b407880e707da0f6470d84ad098e33dc681935d0fee4554a5143eda8ee0a4e25591eb24860ef206ec13901b906b625b818f862e1fec3fe91590266201c09840dd81ba2d140bc8cb106261fec8aa818f17e2095461f9377196a097c5cf87fd22c21e5c384870b024e16d41fb84c7270e4cdc6519329085e0fdc07383d524fe1bd4072418f81ba05e4a748cb081bb04e40bc80dd04be09640d694e9031e30cc49c8be0831f0c643fe9161268e1e5c3fd80d30c4253a460f829309561c2409486b70cba023496c818e835b0c643fe9161268e1f5c3cb8c2f18f634ac0e884ab02a607ca06ec1ad01ba095418987fd0c5605e48b080a50d4a16c48b083ed148d03760bc81ad062e1fec8aa91590ffa160c3838d451706536ca298dbb26ea014406e4707862e1ff48b093470f2e0fdca74870b0252307c364c5b523fd06b60d68179062e1ff48b093470f2e1fec3ed80a503d6034c2c186a50e161c2409481270b6e16ec333803302020a5415d807f01321db439f88650e82062c2ed822f016e16c2352cd2b0cb7487c9c34621a9d2226a2d8cb7307db12ac17ac92b0e150a4e8b087970fb6160c38587090252049c2db85bb0cce04140808295057601fc04c876d0e82219439f85db031608bc05b8051278a2d4a0d6c179121a09a20bcc1ad02f204ac5224179835a323c0bc8cb5168a3a6420587cd02e204a4123d15922aa023496383ce83eb233c8aa87aa835b04e40bc81ad16ba09945d882631812055420580d313d2097462a8d0303ea29fc17a80050c12091c16785b90b7e0a4c66042f59a061cdc6808dd30cde522c8378cf711f21a22149c15502fa3a5446787c71b7606cc0d8838f0d49091e0e8906b0faa1cdc13a8a6a83eb074430485b50c4218cc9b581f520da1f642ef85e1118a091a0d6c25d04ca098c0d68b91172e0744315831317861fec3fe84ab05761f5c8b081f305261c220d6c26306261ff48b087970c5606b460f827ba43e16c2123c5b526d61c1c00286670cea09ea0d6c263062620043e487fd0fae1fec3ed840b0c12034c0aa81ad03a250b443a808d0b6a16e42df86c9048e160c897827904f70fb44198828848f0604115853b036506b613d81790c56098c18987fb22aa102c0d68c3316462ff460f943926ea309c2e9821b11f106b60bc862b04ba0c4c3fe87d70ff6102c0aa8e99035a05543ed81d1285a0234963824702fa4dec9828228848f50bc66741ad86261ff43f18c7f189631aca1c936309563f4c639417993fe05e4647825d187e098c5f88265168a21dc1238629035a0c4c4d487fb19564564724424782f2097461f887704c62fc41329295035b07446478b9f190e0c440be913a82f309940bc8bb104ba) (q (ReplayFast.packedGroup 6 0x458409490d318a250c43854049965a2ce42ba872312162cec811804909a117e600b85f9096618c44c68c59124f4fdc89f813304461f52318c0170bf212cc318898b18ae238e0b887f522b244fc09987d58f9a1a060288681024d18c600b91f10bf212cc3188479090611fc3e993f7026602ac3ea882d903a0b1462f481d882e359c40e47d598d2275462e47d392fe13dc62746318966134442c91611f66133439e90d30e1631442da82d114ce2e4c2cf856d224517e65968b390bf218c4391c48309ee2cba318c90b16761bfc8fa84af11f22cca2fccb2d0aeb1e044be428d8966456489f81330b8a48c4086828c873f04a40488127006615d2176c01723e10a36019857a823316d49c340b195622f9c7098c82809312bc59982ed0ef900ee0a888f4802f04e401d801718760b545528c590092316c25887f518a202c42fc8bd8816304846fd91bd275a315c32e83dd0992238a024cc59154a01245ec89c7095e4a643fa88590faa3142024cdfb0092315a01dc1390076005c55a81190076005c14689c7073e324425783e509a621648b0879710ae1f6c4c8820d024e04a438485b70b6a16ec019808d011e18c464584150fe6040c33287d3075220b43a385db016219660c5822e873f00ec08c828d138e005c1cf8c93253221643cb916102521c2c384808d0b6a18c44b4439fa67e0a3608c80070076005c1468c91192a4ebc1f2891d2986234a146c119000e00ec00b8c95191a182449b8471124e322a08cc03b002e2ad401d801702320a345f48c9107ca450c9d680ab095e187c646428d823200ec00b86ff17d24e7c99f8797192621648de929912d223e464642818cb20a3208cc03b002e32545f484b10e4632441cf8c9309920484140847f08f2046464547238962384a1cfc03b002e2fa425883f5273e4eb43cb83e110b23224346839f191653dc6464281a34a2fa208cc21b191900ee09c801700760a044bd82c702321c8c266873d1ffa0c3441084cb02423b244e6823c92f7046416a93cd099a1cf44bd4a6590b253da4ffd0d319790d566068e131a090a06024803a8233001c024826d138a0a04266861f088e0b44186812b10421cf43488ffd14e6400c81083d100ae03dc08c90b124c6153440d835493db0f9410684d30b6a2164786930e92930f948a140c382521c2c04680c28e0f2734465403b827200ea142c28508f211dc674403b802e0b5401d870715be2b742fc8adf15b62474467916122f62a62383c4cd00761c1c6848949000e271c23c82c71a121cec3668cc70d3a44aa4a4cd071bf6303a383c9011a0a201c4e389488bf3001c2fc403b8e0e2b7c56e85f915ba00ec9d882c7158900ee56e847f00764e9456a470793da34244ff89c72532215c1688bb50e0e0b1c66347078d3a1f9c3ed806b0e0e46a24ffc9ed1a12303c9cf879710b24a6405982d1058e331c1338bb526a205f432a907e93db27fc00389c714ca0b1c4f64a65900e1a0ca7893cd08ee0f743468ce893ff27fc16880b304ce0b1c26686cd13da1cdc86e49ff85a227fa523c4b1234a4ec460649ff8242133413382c70e6e4d4481089ff20fe291c0be8d991759291e6cc8cbc93ff12c49a8907f13fe05f41588bbd176527fe6628bf908fe46924f5c6a7174d2526258890118164e7c9d682c70f2a0f741f08cc322aa339c6e188dd016524de3418fcf0d3e1a8c2ef893691c717bc47183d8927f11c423b8ce092731594a1047078ba61c1a49bc4b1234a24c2203c4070d1924c625884d110b245847e780690e12160c202492b87ea17bc0ff93a1018e0d3c32149278b9a0fd42648121116317bc34682e111624e82471c4c902421a3442888b18012159210dc3f510d617bc10d48758a2a24fa00bc139002d210605285cd20a636522f7c5ef139a054401a834128451b1e04880888cf311f44f34615984653a469842c588121a32140c30d23f226a43638281058a22ca05cc00904a10226115822d028a02e200bc0890cf2005c621890b188a18545eb89c7095e4a643fa8859187a1f563cb91610e1616d4094808d0c63244ca2846158112005c33c8c431546242c62291bd1f9637ec33685b5188218c461e45f9900e02ca00bc0890cf21f5455788750faa022433c8aaf12162ac454a8aaf099a012439e8aad04da3ff42de90d50ba617e46ee94332886490c30a93732096436c85183df0cda005a3eac0890cf21f5443a84cd1082012439e8ffd0ba60c34410914b17c60f9430a83250b6a25645ee484190ea452c4858be68fab022433c84cd0faa012439e8c811ffa0f942e986150b7a2f948cf89c68fab19e40448c85096225748a58be50faa271a403c47913d51f6634e88b08113201c044867915821f6443a8a968fb3242c56194e925da4a9c55f92210b6a18c61fa84ab12260eea044c8070cf202244e384af106212bc18b92a7233e543c2da83dd07c2329c7378c9c8113201c18988030ff21ff43cb8679099a238c49586310e7a3ff404489270fb102261868301099a11e405988170c3e02241e88841299518c6495831310061fe431884d507c2452c6d18beb0c4e02ca318c92b061a0e5423c8483016618c48a58bea9257452c4858bf691c74e7c5fa48c59226110244dc48308fe344244bd14b1841201e33c8807112e271c003889a913b21644d0489b895e133497691f50cba) (ReplayFast.packedGroup 6 0x185630a805f04ba263c4c593cc8b0f39443218587115d185616a86148d27130449e83d506ae33aa30ac05f0c2a2b5c9e64615a062031457094e914d61854391869295c32754a394ad7896653a456b8d3108e234f256bc7f508f23492529c3a50a4e060a49bc0d300bd1c1625984d110b21fd42c18936864b2c7c59390d30fea0c9433688c709620f741f2914514a61c14592489b91362ca2561d4530af64fe2560cab918552afe3f793cc957311c423c8c22956f2d643fa8b60956b133405984792601291e5238d908efb1df49ce4ab382260a0a3bec30b099a1df46d3489b90b6226a551d0212192114c86e482989a2215c8ac88591f9e1a0c9fc94530b0616942a1869f08aa20a49728083075127862fb89e084373c1c10d4a978a864584384864d13f7458438587090b060aec28a85a513f5294e5298a84952b12bca6b890d01652a2e1ef84d294a333e49e78d06936346c41d385990a4639ba457c30b0e321af44574995818a05ca3dcc7b925c5125e24b8172924f0fc41d248fb883200d246fc37721f522d64d890b2915f0b8c77f48ad9ed2517486746cb8d9611a244dc4cd1b4901ae2b68479095e1a7437288ad115e22d43ed87e722c21fe40359487099d0c7625580bf017a027418e802290cf1bfc26384a490572dd48bd8b1e8f032d548bd8b188e432d8c4038b608d93029447d46978d2634c42418d0c8d2711fc23e8d1c8c8f1a04098415182a2086a13fca01024d086e32286470afe00d2050c4b3124d007616a801c80531cac20581b70be6131c82786b3017e0f4c35788671135007610d8029023225a400e80b30816028407fc7810f9a03ee38586c902510286059840b01f60bfc2e68de5014a098c0508d5527da125407f40fb9f6612cc9fb8133015606dc46f890b14a2349c5458c2a803b086c014811912d2278c67d80b3081612cc30487f519da007467e8a030d063f3c07d86970d26177c49840fb83a212cc268828327621a0c7e7806910ae1a5c34985df0b7e0aec41580fb04fd00762f9877d007e131c00e80c70e420c1c4e68ef6926b07449b3489b806a18fa10dc2d5005204644b4821b132a0cb41fa84b31f664fdc099913f015602dc0b9889b127a1f342c19161024e04a407b89350e11226e44d8d3508fa34824cac4b3036e02ac8af43cf953611fc54f421b80520464260821b132a130425983cf09a251cc0b988f50156174c09987a911a64dd46848d4f19e90f3e42b885922b245548b083cf1a12434c67a4a7f810a008a4cac03f036e17cc31380ab003a3664a398f048053046400b82d500511ae623e86b916dd123e58f847d163900a60148b5b091e263618b87798ffa09ee3cb916104f5123e5bf89ef16e100a6014832d8982086e4c6821a8053123c818899500521de4976914b10ba1c8c918842f065926561fa89c70e462102014c48f23e200a48fa84b1061227bc5c6402987ea00fc0db85f3209e00a435e803501ce19123bccb2708fe2c7a382c03f0be6413c3bc9128891f28f45b08b590e0a19b419290d30fea0f7446188c7091e4e7441b9145086600fc827802902520ca435e8035233126261ef951282330b5408c472387ee1c8a471c0a503be0fdc6e0939727d2008c1b089948f0f16f45134771814a086208cc2ed12d20464259898914fe1dc469e8a4d11c51dc64b482ed0232262453f84b301a60c5c3fd87fd22b21e5c3eb8133227e02d405b9231025203dc019950f02161e0c3c3873f0ee2050c949809894ff12cc0698cfb19f2278c3fa8ced07ee2604501c68d0509260625982831e0a134402880b510b245844c0498992d20464176898914063ecc51e84b314d6088c6984a6b896611fc2418d0d02e245644ed8132940712cc0699513062e0f7c3fd9159026602ac4ea80092a1e09445018a5fa9d2063a4c4c4b3131234143fa8cf114be120c9d28ce694bf27c449bc4b305063c14268893710b126264c4898b05f7366417d881893170fdca3990310e470d5c0b983a1017e02f43914989899a1cf44b484b305063c142688051015602d442c80d307ee05cc4c483df221926268b089d7130345ec3bd4119802e0bb44c08b7d16b62dfca7489ef254e2c8408c8b709303005c4b482ed130226245c489ef254e17145ba808d0b6a4dc24c4c98b131228f66cc898d85f623e24c4c3170ffa458491892ed085e2ddc24189889317133439e83170ffa200c8b087f909aa0f7c4c589891dce36624c5cb6d05a228f24c4c2d1147a434c5b2498196c226043828483082e51145ab498196be26d45b186ff11f20fdc5ac87f521a619b4192848f11860f7c41b8b5708660ca46da497f96f20c246be497d89820fdc9be49698faa25a461d497b8956202a4b4c7d5002e2cac2598981124d24de3cb8680905b120c90447d585aa0122088c4b309a20a0c782885902221e5c3bd807d02511f4e259806909a2215c42c87730f2e07bc09445f98966215c2fc88588e470cec01146318b1e0fb22fcd1590f2e48c489f813314be04a22bac3df22e1012600b85f9009215d462c87ef155e3ecc205875f18de1a340048c6508ee23e463b4575802e17e402485750c6211e424182ed09661fd40b89159227e04cc41689890fa918c6259817122b244fc09987f509a221643cb85830d0115d62ba84830fa515d600b85f9009212cc26888590f2e)))) (q (q (ReplayFast.packedGroup 6 0x16cc09c8ad48af316cc09c80b30af216fc8a59439253a308c1678bfa8b7f452c61245799b6e005c2d98139154e2a6c57988070af20b3c57845b3a95a161e6db80168af32b2453687dc891f45ec67c42e385c616ca22fc041258d116e8d0845e8657048c20d8866864b2d644bf832a80d301a42df882883cb0a0c0878f05016a161c341410b891e32f2044c2d50216022414781e5003a12bc00b832508b61b5c5b0445b864a0a3c0f280170216022400e929910b2218c8b0875b062245ec13d8b5e864b0a3c2bc810b851e079400e810b0faa0224192847708f2111c22d85eb06221fec0a480a08bd70b141424325851e079400e810b08ee11e40448425095e0c9433e870888b7109425785f915ce19f4385917b0b6a07fc58143259cbe3062085c28f01120b1c0f287d5084a007425784471e0a134405a885710b2218c8ac87970eb617ac18881270252025c0854089851e079400e8447002e17d45148da310c61d6c42c879710ae0c943ea874303a204a40938311012e02443908b6116b2040c04482c71699022620a883b0fb612bc34e845b0692034c04484c707ee4f623a1c28f03ca0074257801723ea2c6a2fac28f03ca007422385f508f211c451c80a1279917d614781e5003a368c141885910c6044c8b0875b06220b1c4ff8cc48b0f1a7c2c345eb858e0a3c0f2801d095e111c8fa85ea864b0a3c0f2801d095e111c00b85f514520c948d28a830fea29f2192c28f03ca0074223801714520c9453b45f5851e079400e87d5058e17d22fcc823238117d622385f5156a368c14188590226458456490d3159d17d62238abf29a915e60f2801d088e005c3a18b1a83cb0b54163877d0bea079402f85f91b6e1e0c2bc8b7f095e1b5ea748b890dae47d22bcc7810632200c2e287f9011a4a6454a840b23e615e426847818fa62d4463387808fa70c644de88030ff24a644868b808f0717d440e81e48efb17d42fc8db7164e242c44d4743964e244459045f58bf207946db805f16c22c6c3a18b5b08f24a642fa874584f621623a1c4ab082e1df49d2880b105a2d5a36bc47908ee101c5b645f985aa17e230ac31522b61fec3e686148bf30b1c2fc805f0dae12cc168825d2046277a36bc2c7051e12cc0f286d70f0617ac259842510ae21648ac87970e891b5e168805f0bf2097425981e5082e1b5c4ef467d917a231c8ac91450cf91b5e4bd88588bf317e4147874303c917e616386d703ca12cc2f585f90f07134c268877587ba280a3a2c129024e025c048810b826604c402880f702161e0c39f89bf0226278a3a1d3f7227e12cc21283170ff61ff43cb86148daf079420b842528fa22f44639145051e12cc8ac867d826218568ac813302921a022fcc85710b245648b0917b1986387467c45eb981a2fe460384791565148666f8e1315a1123e9e781131aee33d20accab902b22b02213d4b3181d0cae5ba847116f90a3623e8b7506120f7c812415b8fde2bcc12e898e821b086c0b840bba2aa36ec0288773021a1a840e980bb0eea1fc43a2892d09220cac0ad84270a41086e3f7828d028e1dca0f7c7ef09660c4491887fb0ffa45643cb913f026604a402880f7012e024408580bb0bca1e0a0f2cdb7126e07940f78b1f14ee2c6c10d860910b62ca4258890b104a2c9c38b87150a8617ac2388743091d17ae25888250e2e134403488590b4a458438486651261086e6db8b1b164a086c1e7c5031651086e6db890d14ed07be0f781e504360f3c612890b05aa308a1e7c1e50ebe086e2598c050fea0b5460641ef83ca24dc110828f03de086c48683ce8ad31e5c8b08568879f0b541e7421b89661344782828310b21e5c2c185f90d0107be0f28937121a2a620f2c1e5043636dc0f7805f0c2a17ac16a867d16ee1ae64858b788cfb19f442c84d1095a4d6a33ed16121a638145c645eb83ca36dc16a85ea8c2b216c0f7c1e5043624dc6db81ef0bea1854107916122f638145c546159b6e086c0f28937121a07ba2facb5f0b7a01a44868b628bd72adc3be8a9483df2a0453e917b0b7a231c03487f9150a368c33c8605086223d453d41e583de086c147805f05aa07922c3c4b309a2216442b82831e0a160c15d80511455079612e84b309a221643cb8fb30252023426681e50e6e43220f2c4b309a221648b0870b0b6a215c8ac87050bea097420581e5258e190c1df8a0b0a4e050411d8e8283df086c49b84b309a221648b0917b1f6633c425984d110b21e5c8b0870b1f66049c09481ef22f6215c14790d30206088c4868d070d063f3c3e98a9684470b54581421b8bd6185449b8db7044629f45ac821b16f2242c16a8b768437102c12e830b0bea161c395821a8b0f102c12e8a2916ee120c2c38b64844711fc238847d0cfa1b5c11186b90e87097445794d71702209438b85d327762242111c47f16c22e3425882228daf09742fa87430e561b5c4488b668e8709745148b6d0816161a33ec47f05aa2a0a2f5c6151b6e17ac41588c90eb60c445ac45eb9b6e24dc30a85eb08fe11c423e874310ba259c33e86b996ae1ae41884967a9ae088c5ad467d8cfa26ec1fe835714a636d242eca29132a2db23a1c4710bd62a044b38a850862534c412951107ba23722f5c2d5121a21722c3c2c70986282c35e85eb006a130c50587430bea161a30ac2d50c2922be2c7835707d9) (q (ReplayFast.packedGroup 6 0x45648aa8149020a0404048913f02661c5422980b70a0e4aa2005c00d0c563ecc0058171081612cc8ac9155227e1c5c38a84530ba6386c634410d941e0432005c40b01a609740058795109a04a2005c2210c1212cc8ac9155227e1c54229815b062e120c401800b2985056e2599159026644fc110860903a500367d9862b0966034c0ad81d506221fec3fe951324624564784913f0266024405b81b7020204143048a410e9e003441a926307d609cc23b92a883ab06dc638415b836e056a050c0890ebe267c050400ba2b2086c00541d3a2aa014438b87150a86074c15d82770ee609e43c541d383a6075421d400b896644fc005813284ef1dcc15d8277023908ae10084b301a63ecc115828d0c5625b41488c25121a063c5ee429182e212cc8ac9155227e51e438b84530ba6370460e428d840208ac7d984b301a618aca748a3506221fec3fe9513246245647848105020244fc099809106360144417800d07d6498c23b811d04e709d42d84243947603ca005c05107d620bc2f28079001508ae7d9808904562fb4238847d17de05cc5f5422b9f6612cc044902309a60f74139822b29d23292115c0d308fa11c4259831104861fec3fe81d122b21f6c3cb913f0266014426383d90ba608ac0a2839f05561f3a139c4b3011209cc6548ca51afa07ba139c4b31f66034c044847108fa09cc12192311afa26140b98cae84e711f42388089193605cc656424389660c443fd87fd246245643cb8103020e44fc09981290af626640b989a6840302c4044828d081608040db8521048612c43158b1f04e62cc418881d10ff61ff491882bb22aa1f5c148871713e607ca139c40b04ba513c47685f709820f5c51488990b1e104432183b901e5080605881b704e60802146c0d3016213e42c3828d07ee16fc26383d90ba618ac58f8b31062207443fd87fd24621f6c784810502021b1a2dfd23102122dd44bf8b30851b02c42c3890d0c562de418b828d0ff62d948aa817328f22dc451486a7059e2d3a2c3c0890a432d04238847d168605cc59f44f981620d548118da309aa18ac5ba8b7107be05cc5b2435581122d1ca748b1685fb2cf4a568b5883cb45548ac80d301122cf46458be913224dd49fc9453024e04a42e980f7020e15ec6e081d1191a1dcc0f2427381623814121c62b16f1081613280f2840302247028b4a82b3114c80c40b182b204846cc8159095602c418684cb0dfe04e40908089099a36dc4898867139a106c180814f1042090c39e82051ffa0f742ff8959077a1b3c100924a84871bfc0db83f504860eec3628034840b09b439e8205217d053e09084cb139a0c34462867f0dd2053a121c4f904e65072058c0b1027205640908d99016507b62558121098a105c234928b03da1c0c23240b18162056417e824306aa0f741f0868d131a300a1edc68d1835090e17e80b107b60f740ac8121237a1a3432e800904850f6e3f182fd816204e40ac82fd06aa0f741ed8521059e164c56e868d0b663812290c3dd0d1a1484563853584f62272290d4390b7e10de4d08ad287b74c0c00b4355816212bc0ac874509a50bf609c815915be0bf41ee87e9095e11dc8fa42fda33e2b7a121c851099217bc49c413589a626843fb40b1895e02c409a835504860bf468288ef1815090e6db824286ab0d54683914b186d0d561f28e1309a6408c6074135827204d41ed8355100e2c0a1edc80715b90d562578d7d100e36dc5574135895e04e456f8831160d02c605884af02720d54167813507b62ffc8a58cc287b7384c10f8bf886ab133439c84af02720d541ed8adb1b6e09b48fa853520410f6e09c81590a062a641d9c5bd2a222efc6c183dd29222b4a1aacadf160a53a455042fda2964a7461a42439c2624045ec821f87ca517a09ac521180102c62578139016204d410f8a4708f20d5210fc4af23ea452c4ae8479186904d62df9299160e50e456e40b18b0e048409c84c902b2273415484ab011213346db83010e7209b48648e8107b611dc6e2865d0cfe10dc12183b3016239041f888e5043e08041ec813505f902c625780b10d4e50e4a7883e519cd02c60588ceb141e306a1d9c4af0b7e134c1ee83b28b7f215c43191550eb6370c18c8ade8b6711e423b8ae687b73a0409084c9139a111c4288565154648d4369855d07b515e623b8d1c830f35f460d4159827216cc6db801702b2061c56a8c0528ce33ca0c3c5790272061c25789c50165061e2d98159180a04e42bc85b302b22b54709933f19e105666db80170b6615e409c85bf02b2061c8a5822da8ea308a0c3c61f0156111c00b812b153623c4553831103a2171491887fb012e024408087db045a08a42e98e7b13521a4456493c3030e28320acc5bf027202cc25785eb229605648fa45eb956a47d22dfc579138a16cc2bc8139016612bc2df8a9b12ba4cfc61045bfa2964cfca748aee853351b43cb885908fe0a6438f45798b6615e42f585bf096217d4602939f275a1e541ee83e122aa237467045f58962452c4ae889706260fd43fd902522aa0f8446e8c108b7f16fc67a45eb9b6e005c2bc85b302722a9c54d8af315aa0c4450784b10ff647d48128ac922aa0f7446e82cf279515e62d985790bea17ac00b8c51180a4ebc0e891a50f3a4f3413a85f9859e32f22fac5790b6617ac60293af1c264c0c67845eb8af2) (ReplayFast.packedGroup 6 0x2e00581b70019002e05880ed273a0034005840b00d20cb434682850e8a1342034c0b100160034076809102164e74069808907020cb40a3816700d207cc23b8c0682cf338c13d88cf0f4621646dd813108a61342034c381065a051c13d8069119e1e8c3e3885918a632349ba93f909a61344113838b071a0b5c5d781550369051e675853519f9042e5b1810b16c2201c1968b5a82170e045ab832d04f622745ad406988ee01a2076c00b131a0032050c40b066e46c40ff88fb28890246006800b0816513c47685f71b5e126c1eb944511310036050800d0016051c048816719f224540ce83c28123051c006800b01da051c0508091001a002c08583f7098e0f64149808d03aa04a2085c19d001223e408541ef989e1e1c675419d87ee07ba085c0d3033a338c67e89b3021506760ce828483e712cc26888590f2e25945ec8129024e00cc7828283017302d454e40a1801a002c0a380a102ce33e49d280b882cf11dc1628ce68143051c006800b014203b617d82c5180e11dc60140a1828e0244006800b121a088404482fb040211dc0f980ed066e102405040ed81a600240b38ceb04fe45ec50081290066040407688bc8403034c162810a83e70b140c3419d859e061a085c4b319fa338c0858a8a830f11dc67593cf1975059e644847704a23232085c85722b2514c42c8797024e04a404b810a828f002c04884b309a221648b08797095604a404682f4821703dc076d15902922b0a048c00d001602c458d8091017703b4596810b16c624545ad84770175042e5af891d2a36233c1ef879716ae0e4c09440ed921a2d7c9ce951107be02ee1628b56812302c40068b5f1636002c0488b2d136a2d8c48a8b5b1b4621648b0917a812324340588b1b01122cf45af84ab273a134442c8797025202341fb8e41077a2d5c6e383df000a055452d8b08801b002c00680bb01221f34094808d1c820672048c00b001a03b40a380bb011202441fb810a8123059c04893a502ce02e4048cc75195a024469f416788ee059c1fb818703df0cdc47283a1136e4b24a2241879a3e024463140bb828e03b4006800b29d2061c05d8989058a245460940bb830e12cc069847707ee131c1ec81ef066e02ea0f7cbdb12d6063a0c3c4b303de061c2048595185a35f45ef4187896626240c341ef896611dc162818683cb106ca224187830e2f6a0cec009182e11dc40c8c28828f051c076800d001624340ce41d383a634f42418d1283a711e42bc419d858a00240e9819d04421e4469f8a4d05a5074e0ce847703a610242b991f283a7088468f8a1505a506760448167147a32b20b3c477058a326a0a3c22101da00340058147121a0bec0b38c2d058a517c1ef8c1282cf0fdc0a3808908ee059c1ed82c512d60b4a0b3c2c517d502860508e40828f12ac259842501a607bc18892310ff61ff4082810122b21e5c3eb913f026604a42bd8147028607ca076c00d001602c404480ed02ce2d1c5928b37062e48c43fe8a4925d9059e05884ab29d20c5c16287fd163a21a423b8b208217131c1ec8573052503b6006800b016203b4162800916d611dc47c8b7c81db53a4058890d079d00367d9800c8177239453083a6801b002c058800d23ea38142578b8b11fa2df2006c00b204602c47028da309aa0f7c00686ff04a20b145b340a187420d6c11c400d81620b145b7400b8016003403980a1017630140448c8b01da31440858ced081606dc2608cf50a6e1eac49e410b8112111c23b93cd19c2163c20883ed1b8e0b5c5d6927f004a0b3c395810a81db03b46d78cec81db0974205844708ee4f34670858f0bae067205dc0a1001611f42388089295a02ec64440a18016003403984b30112134442c879722c202846458c05025202342058205175a03b40aa90610e1616d49639411207d0286005800d00e612cc26888590f2e215c8aa808928da2fa40938103014225a40e881b702ce4dd43418773152d0286044800b00e612cc26888590f2e215c05881e5121a3252039c0b101120bf2006c00d001602c4050807319e230140e981d58f3e23248bd41d3980a02c45ac84b303aa33b4094808d03a507566788173177e33820e9c3f7088e090c9e64073814211f4238807319f205cc6734073811201cc3cf88c903a605cc8bd8c0283a7123c603407380e651b405dc17319190286069808905fa02844ee8cf113023142050c4b309a221648b08797011251b4648917b17d1003600580b1001a02845ac8cf1121a33d405d8ce102e633b49e6819d859e042a0add15922aa04363df9452817711dc1ef8ced1bc62042050c00d0442002c06980b1011211f4238847f014212cc086890d07ee056c0b98c8d180e33f44f18cfb28da1e543cb879f22b2455442c93f928a64dd426985d90baa183c30680bb059e32fa0adc07319c61e5c349410d811252b464840a196ae26545ad400d8442002c06980b101120bf425984d110ae21648ac87970142322c4ee8c050252049c04b810100190286005808901620bf425984d110b21e5c42b91590442034ca368991024e04a40818107001b2b0c486816680170804115800b001a028431582911f6502863158c25045a1cac9c98e8b209e30740ce8bfa801b02245f68fb308fa11c423f840317d62fbc12d8bf4801702847d9800d0016024608684b306221f343fd92310252))) (q (ReplayFast.packedGroup 6 0x1cdc0cc819b043604620cdc4790e0906662668737002a002c14781188093066409c80490336242c5a54199802a0a3c14c813903324e9435c82fc833351d45b1880716b504664d786a480932d8c59e8807043500560058015264e012411480d3033212cc08c8c651436063c67441198556066402480d3045207cc4b481fb13ae339c644898108f204620fdc96909663ecc23c821b1332063a0f9c009053207cca3a88f919c107cea3a859319c50666024819902722db20ccc049033204e459f8b570337244410d4199809204e4a3a8b5680930054005932700920aac0cc819b051e046423b828302263ecc0e9c2c71989066e0cc84b30556012411480d30336316468289f707be1d7426980b7016a215c42c91590ef604c20cdc199055601240cd8989204652b44d08d3105f634f20cdc989196d0666155804903320a3c08c8139050a12bc8fa8b60833301240cc813916c106661558049002a04e45c48b4907be409491884af02122dfc48a8b76822304e45a4404989060aac088828f023201244d088630eb61c14035c139062a2d7c16882c7161201ac5a641118556120c069813902223ecc0cc8969192226444c04199890612cc18f41118906044426a83df16be51d45a3411190b2458481191831679005600581d302720954088801519d6263c5b740158556044400a8ce90a06347200ac11103a604e400482ad100e005416994952762338c3c89472802b002c09c82ad03ba0954004830313f2455c0cd8199002a1e1414e82c483a7044400481d319d6348418b923110061fe494c821b1a2a23e44c241d382220aac25881d318ca33a46be8d1c83a704440e988070436242c4eb82051911074e0888139055904460e98139055604446848d4913122e32088c2ab03a604e411480d3090607ec1ef828d09aa218c3ad81f305220c644fe811085230c6466341f389060aac0f9800b0272074c0fd83df09aa218c3ad885922c215ac266873b001227e42cf91831df60c644558c94851b04e49f58b6283f7341c7d98b8a83a712c400581f304420aac069828d03a60f7c269885710b2218c8ac87970eb60a4479d91cf03f60c548aa800b04aa45644b091cf1d6a273c47f844519e60b44a368c9283f7514c4e881fa852304e4a2f8b6083a712c40048d05204613440e987910d2d0a36258800b03e604e412a82ab09060a341ef84cf10b245848c187050522002a146c483096204e4268885922c2460c382890b16bd07ce15581f3051a34246a483df06390a360f982ab01a6120c09c828d18b6341c4fe898116c50a36a3a8fb3051907ce15582f5027207cc62c89b31a0907ce2588009060a07cc4b48d7d1f66074c47c869683e70024a8983df0c563ecc0f98d3085eb120c19581390e0a0bd2195c48309620c7e268911710b10c76a89813917190c165c48b611afa2ce217ac4b109a2218c3ad831716be26d459642d3921632ea162c90b19110ab64858b5685570a04005428d96960a34257821a8523242c9658b3c851b47d45b1428588ee120c10d8b48850317349c3827884ff107c9d1420f8992083a13cc40b108109de2798a3084b70c144e9425189560caa121c447003901261478048847302fc4be422d89662962115c969187d08a60f5800a84370a3c00e41df81fa0a0204dc09b03bd01662638058841f04842b24201866e04a404682011bfa14aca284205a8c20c7a100cdfd288a106434341ff88120cdc4d841f391f2074a0f7c883000907963208e1083ab163c20841b5895e12cc5ad419d811233c2097cf0508a644e2085c4c3129502ee22292408163205c16c408989fa53da039cb770b262d02034c5ef121220f2005c0b123e202ec034800b015601cc2598089026609ec3d14089896602ac044810b100a00a44ba8fc70e11042e055812e80e7002c05d8069016201cc25581670656042a097c08927f23c143d191590f2e4584094812f28da3014a5194370e1504be2b48c8a81f333d414c8d08817701a400580b1011202ec6058b5f192212cca568cf101f22b6c9d683dd07c21a3467340f9895602840b38009050e0cac47c8a51198502ee034800b015602c407c80bb096604bc0ce8949076502461ee8090825f02ec058800b00d203e425580ab018a02840b38009050e0cac47c8427127607ba05dc0b1001601a407c80ab163625248bd8a79118e028405d87f913ce2d5a07cc08905fa03e45f494ad180903e6055894901f2031446a40f9896606d407c89dd025e314207cc0f928d906d62598c8b107204ca0ceca9907ca1d720b3c3f7063903e67e0879481db25a4a368c5081430fdc0f2831c80d302c4266813f001602aca4780b1011203b40508069162e00a4a3a8b2680d301a4058808906221ff40148b4913de09ec5a040a181da03e40588089162e52b458f832d014209ec590889d163903e600580b10156059c07c806980d2083a07cc089169625a425881d1062248c48b487fb0ffa17848aa87db057651e411482ad0c9e03e44fd4167818a002a034c797024e4584034870881db002c0588089018a03b45928b17162a0c5c91887fb02120fdc8aa8b1f123a12ac18e832b165103b607683f701620c643fe879722c204a4a36808d22f62dd4475870a81db02c41aa4029a72600a2048c68d15a5002e05884cd001604fa034c2950b61003613a82dd1c39) (q (ReplayFast.packedGroup 6 0x53543ba9516825f239414f41198e7a402a085c9c7001503b64e683f10c26232a05cc3f50be6413c35992570d5e00d205acdc707ea0eec10983bc80e30a3c9948440803b1fb446d40158b0a1922001c00b0216000c00e84b3002a002c11480d30232007c0cc80b101da065405c84d309a204bc0a98071295a11c410d8c8c80e3131c05883f7014a33b40ad87a30f4e1e943cb91610fbe1fac09381290e121c2c019865d0b6a183445f93371486125419c80a900e232f40898187045e02ac05a83d9146e08f47888c8a830f05f416b8bac82b738742fc415392d252b4628412f99e211c467c40ed8966061c26984d102a61e543e288bd01da056c09387090e164c8c2ee8fd70b6e1844467926105ae33b44ee8bad025e060434041998016005400f811900060074259822901a602e426984d1127e066410d83df129d02e6259885710b245643cb80ed024e04a40198149026202e4099419999e211f4673418790ae21648ac915502921e5c8b093f928a636ec9ba80ed024e04a4384870b016a02dc07b864d0a86177c019851510d9046600580a50006007400a80d311ce002447c83f7003e01ac08c8ceb19fa316c4fe8d0708ee260208cc4b3059e046426984d1030e338c1ef8cf8832b0b54402415b99e253dca36821b1921054e8aa89d902b64dd467c85dd18a5046642b885922b2455409993750156174ca4692c91015042e12a811880070074259822901a64fdc89f813300a248c418b80f70ff61ff40a48797031e1dec09480030af502c613f872280e336cc0dd404992d252b4636401f814a098c2e6942f00e1007600a800b0092098c12a8139003a2d7c00f80b116b2054c223810b04362d5c59e83df08fa04240f24153803a04e40588b59002a2d6c04480f985aa2cf2058c00b002a01ac00fc13900160124131801d16be09545968b63273a4c8c00f882516b1007e09c801d273a002c024826316be09545968b632646233c8b0865a803b04e4005804904aa097c1318015003a065405883170ffa200440187c90ff203e4223810b059e086c00f8153295a19e45a34153a2c21e5c5a08b75161a2d3c0a9856f125103e618b88030ff2066c0d880f9002a53dc0cc41b181620c5c40087c90ffa48c40848b75123e2c3495392ed0c2216dc0c0419b862e200c3fc87fd204a1354257856916e10656005806b0029060614a82970f9e06cc0dc81d7009a06044a1406b898e02941fb84ab270e09446d585c702ce02a41ec85ff047a055c1799050803b04e4005804904aa098c18b88030ff201ac2df8969003a086c12194f7064a368a024c00b0092046606280a502230fdc079404982720054024811105aa0bf2088c00b0272012405294e71c824e1c6cc8b57050216d45ad81b516be1c2c23b857480930fdc0058139002a01ac0388111032a12bc10d80490232042c4914195802a065418b950f03330b545a04195801600541478317254e1ff42da9011266e0b5c994411180160054035807107ee04e408884af0436007c0248119295a11f45a383df216504661fb813901362dc411c86b5254e37ac2da86ec82234094088831707be543c5b2411196ea2dac23e91f4816325a4a568b3080e30fdc05282790b9a163c0e2863080d7002c74c9386809312bc10d801d295a0c2200ec19512d10056005801d04aa00541fe80c529c100fe21c85fb04a50076058806b009200fc00a800b01a601c44fb8d05130202947208cf3295a11c400e8c9280e30124035801507fa12cc01f8369001608a4069831724621fec3fe880122b21e5c3e4913f026604a405580b7016a023401980f30132097c3b6876f06361d8c0a2814312aa01c40d840b18016012401f80b10222324c10d8655023234242f98de082334f3c0e941118162002c00a803f295a1b2467940b18016098c4c7804880d7005401f800b12d2029472094ad18dd012601f800b002a04e45b08049051e086c12184af23ea28a40528e40809300fc00a813916c2044418c92310ffa04243cb8b7702520234473403f816200fc024819b0435012600a83fd007e02c44b48049001601ac131825f03360464646899b060e0b6208cc19b0966005411480d3062e1fec8ac81330156275408c406b802a01ac4c78c8d274a322c23f89db1e0904664d3818e80d700541fe800b08f23c1405594e0807f00541fe80b112d2002c09c803f04c6097c035821b140e2d0a035c13925322444431806b167900fe00a80b112d204e401f8119167a086c94c886300d71d6c03541198272244410d8b43274a27bc5a0403f802a002c0588139009217cc08c8b3d007e503208cc31510061fe494c821b0c4e2d0a058c11900920a64147800b099a0664131825f03e651d42c980b119d907ce0ff8014833300541fe84b32306047645e88c722b2451409988550251046609c8299023251d45ac4119802a04e42c993a528ea2d6a07cc21b1685012608c80150452034c02480f912d2066c10d811d192a324464689b5274a11fc645411d8966242c4dc818e81f3012400a8593023a066407c93a519f9066608c80490b26047414c8015033207cc893937683e733c49d28cf88333314c9d28c50823b0a3c259800b0452034ca47898f22b6171403e825f00a248c4082810105b20aa408e878d0ede02620cac139168e2cf40ca8b4a8233012400a800b099a) (ReplayFast.packedGroup 6 0x1e5c0938101020a0a5415d807f01321db439f874110ca02dc2ed865880e3000ca568b731aa24bb432e82d700e106c6167818a835b000ca748b23184e2f844bb81ac8153000c09e818b033a04e406e82cf229e53a40da80c5015208b40d893750e2a174c0e2824d05be28720e2c00317fa1a9c61340a9800602a45bd41b5800606d411681b11afa1c5463986a7189506d60018b7b170e4d7459a41b18006295469d419d800604f40c58139036234dc5c19207033906c60cc802903150666001813d031604e40d88cb5059e06620d8c003027a06c421f81b1000604f40c594ad229e348c6e182cf199d06ce00194ad1a1506c6001813d0272062c4c68b831a6e35149e7819d859e336205ac4ab07020a0405a4199800632ac5a293cf190d062e001818b033204f40ce80031966000ca5683110ef234b20ced4e91a85066e34e81130c41062e0018199033a000c0cc818b01a604f46188a631a8e066c09c8b85096e481c0c78cdb1cb631f20cdc00313ca000c06e920719b6100c18388210be603ac35f86c50c8608242948d50833351d400181990006066c001813d148a12dc4f78614833704f4655418b8006062ca3a819b033b04f469c419b831651d409c8003096a034c09e8b851862298c903818f19b631f48e781708317062c0018199827a32ca0c5c003027a32ac4d6818a832b3a64322418b8d3212d491784f5119e234c3cb87a9148a191c89c4187a18a427c1c38f648303186c9f3415b82b606047c7838b1f0106061c8838d221d05b60018bf10c56307a0adcf89223e0e3c88440cb93ea032c0ad8a05070643b20adc38f27b9045e0018c09022e323a0a3c66d0cde2e7209bc9631b7501ce0018073157904d60018a3e825f000c479410b897a129206fc4b7145d02a60548b8681af1cf400340a9a8722d4a048c0031982340431a8b5c811311d4908843480eb000c06f4073a68e2bb202fc36900e9017613a82dd1db101260018cd2802f12dc4ad40078006019456c40038006017c003400ba79e2b12003c00700ba06542648121026a002a003c0a9012201240058195000e005c0448c512872061c1678c488093001c0ca801700920224638405d80ba035c00380d3025e02cc0859439253a087c0398c4c8217065400380170962315c2c983e518b2134c42b91551b8606c206bc05d000e000c5568503154902a6001810a8123001c0ca801700060224553405d800e01246418049000e002c00189c7156212bc4ae8c5a808f0eec47283430151001e02380d3000e002c4e3816d008e002c0ca84c9000e005c0908091026a2404069800b138e08a425889f100ba229426988b719cd024602380071202065400b80d30016271c2c98089045212c40cc89dd00ba134c04888cf11a245543cb91610fbe528c09481270e121c2c3e78093011e035c08086670cea07642e0887d10ca1cfc2f086588123370c2fc405d90ae21648aa91610e2e1c54384870b0bc2177c34f8675026d011e0ca84c9000e005c090800b008e0174048813587ea173445840a98012083a048c003032a005c00589c702b6001ca1c84b11afa0b3c566405d8006002c4e38007032a005ca1c815b011202a2023c0030016271c0cd804715b60fd413d868d10b210da023c0030016271c4da951b08ee0242003c0030016271c1148195002e001c02e80030016271c257828f00920adc8118134800f065400b80030016271c0448007009233d402385cd009223940a340478092065400b80030016271c0448cf5095627f456f84af1a0e0f94269820d10b216dc3cb880b0252049c20989ed0836024c04781010fe60d0c4ce83a9008e1d1a0b6c4af062e53d48fa87fd0d3e1a8c2248df3276e177c0a9d1610f2e04a4384870b0b06023c28a88f681530b3c5644073859e3202024c0491b6e0652024c00305da0654039933f032a054c039814f02da000c00589c7011236dc257822900e62bbc0248a35062e1fec3fe9023204a4bb495392310fb61e5c45283dd0cea199c14a85b5020a04040948d0d0f9e290c046808f01ae07641df85c1067221f4054873f10ca39ec0c594bc82db36dc039814f0006002c4e384af12ba02240398aa711e20c5c81292ed254e48c43fe88010b6e18443e4818105ae2a320a9c1950006002c4e384af00e636dc044814f033a066c0a989dd07ca134c106885710b216ec2db87e70f2e458409381290e1204140808295011e199c1678cbd056a28dc354811510d902e60b680b883630b3c62340b98e5639ac05c419b81122b520ccccf3001651b44e3879714c9065600191f0825f001c00540738336066409780030016001c0598089051e1fbc0ca8db700e50656005812f099a06520cdc1990006002c003815b0165066609780030016001c05980890b261334679819583ba09448dd873d04ae173433083f505c20322097c12f0006002c00380b303d6056c02e81878112164c63784af12ba408c64088a50b9a2394632405d895e0c5c4ae87fb0ffa200c95392ed233e47d43cb86750cce48c40948149020a040414a808f01b6035c3e781d90b8221f43f088650e7e209c1a5818b089601720adc0890b2612bc578902309a2134c45b85b2825f000c00580070166164c62c80030016001c059859315ba022467984af0dfe12ac0ad8b610242132c4898dc513da34142e6812e82b7))))) (q (q (q (ReplayFast.packedGroup 6 0x19c42f82f705ca00042da8217280d0286091849f09460494011806108d1026ea3382c4813309440b381b680ff075c18f830900fe081203bcde900ee257a040c20d02fa10da024c0490d9a4372022c34d03f21cf489940438366047201bc043006e02a405283f701e6031400684c1008a02043c9809881030294a7383f702ae2124040409985021cf417d81348103029404c83be808b00dc1fb80a5015203cc062800d0982010c14094e7139a011439e8134808b00dc1fb80a5015203cc062800d0e02539c20e930b0d622542021c037015202941fb80b101e601c40404037814a0fdc1688043006e0efc26785cf074e46c416a8598806f026c05280a902220fdc02180a1017e031417f94e702720cec19c85170046011416394c9092a10841e08849006e0d649ac830e808b0a9c16a868508425322021c0a50152044406283f701020b44140804501c2010c1a182d5058e05fc2cf91e92481038604d80a5022202fc06294e70a2e008c070821928b64c22070c139101a4e1c1438251061e00da022c09b014a02a408883f7017e0ef424a804502c902a609c80a901ce0382054c0a507ee03d40548207117e039ca46417f84a627bc11440a981ea0954131825f014a04e40f5927f07ee034c07383d9291a12b426390d90e721bd405440f584aa037417f8263014a0fdc2ac80f502fe087417882eb03c2181c16a82a70e7a1c920bfc09b01ba0fdc05280f5117e12541df93871ba2010c1ad8165a992008a07ac3cd0ab2095412f927f04c603742da85cf01ea4a9c141805502ae0b5415283ea81eb0b5494440e184aa098c12f80a507ee034c0f583d5114e0f5c25684c7258e36ac39c92a5015e081c0d080a9804a0a0c146829d031e0a4a04cc80d0ee10206052813901ce0204255816721b2065c1438251103210dc05481d6810302fc07080e7018a083409c832d014a02f405580f5010202646ca821903ae0c6c2da8a2681eb04e419680a507ee0efc1de85b50b9e171c24a84930f4202ac9fc8e4903ae23341d9409982720cb448680a5098e1bfc04082190a5a27241da90110f4639241d98993083a08f4471408187d6083406981eb063e20348f280b101ea0ecc00684b7082a39240b287a30f4e0a0c3cb87f30fbe049c0948081020e02643b687e10e7e16ac0ec817f04610a9618d873d06120094336856d054a44ca269c9ef075113461d98e1d086d133e05285cd08160efa266c8991c0649fa265c385109e466c23c44058b4a10120a9c153104d000e0018a6e81bb000c06e4499800612621a6c00306990b9e00182e684d7000c13544b3800628220dfc003037d12c6001865683f3000c0fc406580060192257c0030a91126e00189ca891f000c4bb448d80062b2a245c0031555121e0018be087d3000c1f44485800629a2241c00314b911fe0018afc88fb000c56c44798006121223bc003090d11c6001848a8897000c24644498006348a21fc003189510ee0018c868873000c66544378006330221ac00319b5109e0018cdc8827000c685441180062bb21fec00316e50fb60018cce87d7000c67743e5800631aa1f0c0031a590f7e0018d2e87b7000c61343cf80062dea1d9c00319ed0ea60018d38873f000c69b439380062da21aac00316a50d2e0018b44865b000c5ae432b80062e12192c00317050c7e00189e8863b000c672431b800633fa184c0031a010c160018bf085fb000c55e42f58006328a179c003191d0bb60018cb285c3000c65a42dd80062ff2169c00316450b160018c08856f000c61742ad8006307a155c00318610a76001894c8533000c5e4429580062e7a149c003172d0a460018b90851b000c587428580062e92141c003176109e60018bd084a7000c5e1424d80062f32121c003151d08b60018bba8453000c5e7421f80062bfa10dc00318e5084e0018c7a841b000c62a41fb800631f20fac0031a5507ce0018cd883cb000c6a141d78006340a0e9c003170d07160018d44836b000c6a341b180062c020d6c003186506760018d1a8337000c68c418b80062b9208ec003193104360018c6081d7000c60a40b79922000c3018cb0816b1a2439340a980062d749e78cf680d71c043818026803f000c66e8cb509d634ba006c00300e204e45ae8c8f19ee315400f806b1812074405482cf001a3302054c00300e204e400f806b181231545ae8cf7191e3404054819b198102a600180711a0204e400f806b19ee323c26391831186231c41b914507ee1d34677828702ce06dc1ec8e4d052501ae0018b5d191e33dc0358091000633dc0018307191e340433784b701ba2084348918311861d540548cff016a339423d86de816b0ff408e40a980060c1c410869101ba03ac2f984030c86158c370406b8006323c00194ad00d633ba00fc00300e204e45ae8c5519ee12dc6478d03003e1774991878710de233c60485b522c24d1c9c38cee803f000c0388cf719fe02a40018c8f003e01fa054c00300e204e45ae8c550006302467f8c8f19ee01fc68180dd295a07d467780b504f60b5c3d18117021a40fa03fc0031a06522c6804071800604e409e81b100e232ac5a29207190d01c609e8139015206740698071264e000ca74807f164501c609c813d033a062c06981ad000607ac06e80d300e201fe18a85c525da4a9c3fd87fd0cce19d42db87db0292) (q (ReplayFast.packedGroup 6 0x25c20c3d2db208104de5888bd5026e2f120b5c2ab0b7a07920b4d0cb0c1a43320b2c8ad1e6650520a3c147178e19dc5d0410b8952042a0aec05104d1056e00380b282af151c970414d89be4fa20a5c5c9037a00d2022c22b28da0f92003c13b000d00ee21684ca800f05340ab80450076000c09c800702b60bf4258815d0295056e0ab803b0006056ca3a81b482b7055c8fc80031b6e05740ad81fb087e0a6c1f2415b862a056c3fe94af07d9056e18a87fb0ffa45d43cb815a82bb47e401d8003000e1314945921706c251ac2204157a07a0bbc8fc8003008a131409088bb0445053609c8003008a00ec00384c502ae11f41798309096205341f5896f28d9056ea3683e082af011401d80030272001c26283150ffa45840ab821f23060bf20abc4b1029a052e2b983150ffa382c0a5414da516485c220924f07920f4439b941a82970fd41df85cd02d9011609c807508fa0b1c6db803b000604e424684b3008a02ac04540458272000c01d81b1043e36dc0a5848a807704e46db8b8f1282236410380ab0d22022c1038003027200ec0978db711b21af43618b8f12824cbc001814d02ae0114003871d02ca0c040ad81e909e2058c220834d0086061c0ae80ca82b7055c18684c5008a081c5c789410dfe001c0018121121e3f54065815a82cb0824130816882af05340e584c5008a23641038b8f12821bfc0038003027204840ab8165298d055e90b81570336047421c829b0825059601d84952996056c1e489250b8a036ca2c415b833651d408e414d971e250400182d8808b04e4001820700762364313889300c9001e00181391b6e001c5c7894111b204ec0558691040e022c01d80450c4e04ba045c07505a2122c2468a1904d5011602283430272000c0038b8f128204ec1038db700760b6402288d9265e1b0c35e834d0d1204bc38e8043011608248a5816c8117149c0b5863d02b5011600384c5061a04ec5c78003029a40c47ea804522de098c1a34045971e1bfc107403b843e51d417e40078276000c09c8db7098a022c003804523f200ec23e848b043e123425981b102970c443fd915525221c4c4bc8032807713146db81390006022c0038045008201d41a18737069a1a247fc8f9901aa3f12003d3a3274a0cfc20e8007058e052c01d84b0829708c423e400786ae11b43658551289a0fec258873b000e00cc245821f091a06c46c08314808b13146db8139000601140a583d10792022c1a2816484470bcc21b83eb05360c220b2c4c51b6e04e4001814b06c2022c020806b02ca254445183c1083a212401a826d09621cec25990dc82cb000c09c8db7098a048423189c90e6e059431f864503964bd20b2c4b1257a122c01981b10bba05920a5c46d0d96155c9f480c707ba12c4245821f006612340d88619031501160458003098a0b1c02294cb242e10741a2868b0e6e0d348818042808b0b2c163808b0082000c1b083c925ea0d0c0a5841d068a08cc34580350089052e262846b0d820b2c1e88361058e022c1a28db70272000c0138dd70e6e099c09a408b8006022c0a5841f04fe532c1b0825b11424c4c12a408b800613148fc903d05d20b7c17582ef26fe097c11183630046022c47c916f068e20341d682a704c7149c1a6815b0085088e90b822308d9097e1ab93a528924784365425591424a14111c5a1068d087617994ad07d5000e001813b098a4a2c16a82d7043a0a0c14a862b04a50876001813b0be2131494582d71b6e1da416a82cf02720874111823185fa18ac2084223859e000c09d8db702720b5416b8769098a4a2c2f8821d04620954111822b0c560f9212ac2e70c56104a118c43b0c560fb2111c06d0006228c20e84a112a20b5c6db876905aa1e4c09c84c5024205f49ff8f2b1e9a3d4c133826f041218242c28f4f0a724d247a3863d0df10876106847d05e610dc18e83eb02fa01b40848f2a80070b5c6db876905aa0b3c4e281390d221bc4379813b0462000c10e94b50446083421b831d02fa4d5a111d4b505ae1da416a82cf044604340659329004908766db8139059e0b5c16a8691027608741184223a96a002411140038d220a0c1498285000609e418b82db0ff5088e111843b0c5623e41f6422382fa088c9ab82e6846311f417e848b091a090c111c3132782236a10ec6f107ea019210bc2f3086e13ac1f54207840e04e423e420780ea0bcc4e2812f024252b441f83ea83c306841ba8f8683670014840942b1e9506860c7819707160dcc7bc4197871e0e3446f418f95522c2c1c8837b21ed05fe3ec835482cb44dc89886112235014609e8036806700cc540813b08fd00ce56d8903062e4bb495387fb0ffa14548ac91550f2e04a4093803302ca2c1425c871526ea514c9fc85430c9a169402880f700fa21b20b2c165062e1ff43cb87fb22b202dc23f890302fe10c425b8e1d1b5204c456686810ea227bc581417f862e1ff423f886115de27bc111416582fe11fca56947515de2c0c0b28b05097e4da45668319240e1ff443080b282ff11fc0b28b050e5a2c0c56d9475120627bc18b8aef0ff61ff443091590f2e10c47248167896e191a0b2cadb07ce11fa0abc1571f9a3d720abc323070e0dec84a4111a2f602da07ac3f3097a0fbc4db83d881cf0fcc25494290f6d038600c905b07dd0316277902a81532e6ca568bac814b) (ReplayFast.packedGroup 6 0x96e1c1804284ab0e34021424f88f6010a126c4730085090e1be804284670dec021423186f2010a116c377008508ae1b98042843f0dc4021421386da010a107c36b008508261c88042840f0e3c02142058716010a100c571008507f62b58042808f12ac02340ed898e03b20fac0e90a09055e0748816829713040a540b9805202e2029c05302ad07ce280827682fb014c0ab87bd06be089c2a385a50bd105b6147820082bb01ac0fe411186fe010a074c945000e04fc9c8803705ae03a40888487254e16f40ae411185aa03a4167835d01ba130c35a83130ffa45840b681f308760a540be907f0e5604420b6d28b02d907ce166815da7260072074c2cf06ba0b5406e84370506083416282f3010209d483f80e902b9079e134805104dd079626083d306c617f40f380d083c31ac43bf41df88b21144227901e83b31544509419ba02e116422990ae830710840c14169a476066c0b4419d9eb63d7c3078f62833748ec307861121a1063e7f48f5f01b242d2065c0cb074e010a0c5c7770886165a0c2c037000505ee0908007099224aa0bcc5c9006a01ac9074141934600d208ec3a5031e010a086c2d301f700dc03940e18f2e458407d404380860434021814119c628f402180e119ce0c7408e8ceb0282338c0698461049e066c1f984a91bf6300c25f8ce1295a434c64488c7027645146c68129011a36ac49083cb0022003c444872901a208f46cd86531231038602180d3023a33ac070831c8283010c18e890700860c7409d8b570282338408e8ceb1c3a05ec3a8819b02cf11d40b3414180860c741f984a9023a33ac27f819b0bda1e8c0a0879f1192460c3858c890b6a0eec4898b571c3a077a0a0c043063a047467584a907e617b43d18129011a474c1e08dab12262d5c70e817b03b24e7c8e08c03189e171c0a0888882cf19b486984151186231c41b9145086604a41948d6e823b010c18e811d02762d5a08ec0430cf60c72086c1d9063903ae1f984bd0c0a222415183d9019a36c2070c0430309030e18b87fb029251d43fe879722b2059c6d4409587e6039c1e080e11b2d010e18a87fd0bda010c08e914b0315010e021811d05ce51d40cd80eb003a0254167817a812b047417394750336062c06180b302f20254395810d002e0c441c987fb1aba1f9c16b869111b608b20bcd4390339030e08e82e709d620742094043823a0b9ca3a819b031601d4304849900860c5c50b84ab0ff61ff440580b322b21e5c8b0841901860d040a78a2302f205ea08ec11d003a00dca7480ea823b04740cd831113de1ff413d8412823b0b5409c811d072601c418a87fb0ffa45849a384132726105c0ce83210c01066e67486030335077e163817a83b304f456941cf868e117c6dc41c5892a53ca0d8ca2509120dba0d7cf2308a63c72084c2e102120f7a0ccc1df035d0616230891682f732ec18a8a4b087105e670e839281d307440aa929a811703243ac407380ea000e001813e80bb522c1024003800605e402e800302f201cc16c8243091a11f40bd87fb0fb62e3c05580cf0916022c0be80e8819f033c5c7417b862a11f2039c2d100e505e6163807385fa11f40019475043d000e09f82cf00e606c4246800308f901ce23e83150ffa45840a782d500e5000e8a78dc3000602ca0a8d46d231a1c3200ac01507ea05420aec72b003902d63608289251602d2060c43703ae1a6c184405d88fa06c42599385096a001c218401d803a00cc1078498803b06640f98179016e09d406e801d02f60614060824b02ba0c94055830b0492073c15d805d117a0e7c8c1939103c9061610981e1033207cc0bc80b704ea44bc3fe8311063505e60bd819903e60b54168873d049a05e4118821282f306640f9831b05aa05ec00e82d1254e16d40f292ed0cd6197c0bc81f5049a1cf4241822100a20adc2dc8a6703f2167c898908d030a179a0bcc31b05aa27bc0f2401d803a18140aec207045500760bd819903e6084c00e815d01ba05e416b87391d3a09320bcc0b7248e4a940e2819903e6079439993b90d0e1a6c89e415d803a00dc0e2819903e60b5416881e50e664ee4134940a803b084c0cc81f303b21a4438c801d02f202dc168824d02fa0574539417983ca06640f9866f063607840bc8310803b076434882130ba606640f982d505ae02dc126801d03c10766387819903e6084c2e9817b0906082411981e505aa0b5c37d86f7063602dc06e824d04ea05f418b907b20fa41dc83c87fb0cce19d43e8853d0fce076415984530d5508ce10486d50e790826109817b033207cc10480b705a20934118c17d02ba41fa103c1c5063604e419284b9033207cc284831503ca1fec16a82d701ba11720bdc19903e604e418d8325045605ec1188207038905ee18d817b033207cc3c7935108da0b44348888f016d08c66d3822b82720c9418d819903e6481c1cf420f825e01d41078325033207cc05b827526be053c0fa420f81a606640f9831b00ea02dc13a935f240e07d450b80b284130c6c0cc81f304e60782103c2f903c3014415b41998332078416784b1027200ca0ccc31b03c207142418325040e00cc16382cf016e07940cc84470409081e0f082cf0961078618d81e1006607a603282cf0e79078616382cf0e7a402c03841a180ea088a0cbc0750439063e0c781a1032e07847bb41bd89e6))) (q (ReplayFast.packedGroup 6 0x10941448843109648143b5905520760e6481c803127f6359406980b280ef00b4820903f005600ec82486d9208e1494129903b073240e4804903f0056412436c9047209606fc36a8e0f1ff6074426e84d9108a227c95a865308dd00ee79b825d007600b4820802b037e3cdc81f8399207200c443f805f208e1d9c42382648077069c79b825d005a410401581bf1e6e40fc1cc90390076411c6ea842b101e211c144403b805a41041cc802b0daa00ec4e185250aa2353425393b50af900ee01690410a4a3cdc1cc9039006200ac0df86d5207e46b4212828910961dac9fd80d300e63762016c02b207e158c36d904900ee08a481f802b00ee06fc0168397207200ec7fd402da07e00ac36e90470db641243288563037e1b5479b80cb0a623fec016805f041a1d9a03bc25d1e6d00ae79b9009009640fc129903b1ff600b407b802b041209540219041000a40e41d683c90a4e3e8c7ed807d01aa01dc45481a7038622340a2902c80ef3cdc81f802b04124104021903904aa00141d68fa304a640ec1e48fdb01aa3fec8049049245a01e40d381c300ee0ac481640799e6e40fc015820920820954002816f209500ae7fd8f37005a094c81d903f00560e640e0903880573cdc7fd802d04a640ec804804b207e41042579039072e001403c922d0452017c3b39275108e21e413f826b085e18440c390470056410a03ccf371ff600b4129903b2012012c81f82871086212c03c876b12be02ec02f4229834e08a205dc2a9034e02ea0e0c42d038109ce3da876510660a4a137c39904bb013c81d4253809e3cda0e8c42d0511070613f919b050106fe36a81bf245a40220dfd03f049e070479b8447037d070681f824f20821b6c82481c1088e40fc79b9041009e402481d855d03a21b748258475208e157c97382a9058e40b4926926f0f7240e20e8cf37009e40ec2239041207e08240e881cd05961e3c36683f90c0a354c00281870565074679b804f207641040e88229a4d649020e8d03f20121134027903b041208a4160902d075e074481c8397000908a65d4811302762c4a0e8c2a9027649bc5d98b130f8249d43da80d922bd070681f900908a240ec2ae9041088e070436e904b208e494c2af92e7208a0aa4163902d0a760ae402b924120864b74286860b22d621cc14a41c1a07e4024228903b03820b043c784351b6e044c19541c1839a490411441bfa012013c81d83992072154c81f8ffb085a06fc8238dd5101e46bc42392b50cde09fa0dfd267058e3762027d03f046640fc129804e820f071426d404fa096013c0df903903a2041c823903f038210bc7fd41c1a07e0a24421920504dd041e3788349207e14c48d684250512210c90282770a7e15142a69041208a40b41ce8107038107460278349207e41242279055103e1dac12e80d327f600b47fd41bf869240fc19483a1037e103c0e89049089e097623680b283a30d2419483a3074206fc2068031009e40fc0e881a710fe017c8238767108e0974132c289084a270a12ec253207d07461a48329074640fc93d904708563754407884704c906fe1a48329074600c4027903f037e20244078813240a211c3b5905500be4fec82481a70aa2074412e91ed208e10ac132c253051109761a48329074640fc90283a1009e1894822854504ee094e228900883a3163c3778064837f0d2419483a3207e375482381d10daa1bac0df904883a30d2419483a3207e375482383a103a2069c0ba8525207e166493d84fb2092113c82a881b041b211c14484250d09074681f8dd5208e00c4027805f0ec2481482a9049209609cc1378545088e4972015c5ad005505de1fb800282eb18dc82541078386047206fc1751c350376a12891a81132d6430183fc810712dc869808901be22f4463810722b205248a28e15026604a40418a9c818305dc00e825d018203740e8820d13de0b540fd40898112434a0e8c0dd018210940e882c7086e0b5414d41d184a605dc00e840b04ca030406e81d105060b9c184866d21a622f446187db0eaa4dec49a86e30ba602ac70d83b283a304e40e882d5062227bc19587fb0ee63fdc43b81b484a7037402880c1058a27bc16a82aa82ef05dc110860901ba0b440f3417780a205dc09c82d30b7a4a9c196417780a2182406080dd02ee27bc95382d502d505de0608051058a45ec45e91590b7a05dc6c18103020e07fe106831f01a6243456181d68183030416880dc8183014406081ff05d200720ffc0c102720ff402882ad04a60b9c1f080dd04ba0fac1f283110ff645543ed82c707da4b7c49a887707bd030609c80c083770b1416e83db240e0b4a078c5330375030617380f101ba102c16380ff065a026407080c10ce2075a078c0dd00a2007439e8291058e03c40ff859f03f2444c012cf9304b608b487890ff1b9a11140124291852253a414142e987d653a415642e785aa0372172c3fd07da481c22442cd83fa441a15dc5270eed0ade25e80028057155c01542b39a0a180c00e41478cba53ac0a342a7a6562b52152ca8917822a4a14ec3570a1d0a6e21a89ef07d90a561b4857685270da41f4428986d211e2143c36908e10a061b4832e84ff0da4225427786d20d4a139c36906a109be1b4928e84d70da42714043870e010a134c3890085099e1c2804280db01b402142638902010a12fc3e30085) (q (ReplayFast.packedGroup 6 0x46617689ef05e9035e167811901ae046403982f300060b3c1849183043a04c601d88c7228a4862067c0cf027d046608c82c7059e04c49a6800c82630c241799183118e45144618755106e22f48ac866f02720cb40fa82cb07660a0c25b874d07d605b409882010dcd046616782c702321cf48dd800c829707f412786e4823303a408c412d8272000a00ac14b0029016e08e84df00b604b4119824322450516384870b273e21d2096cf7b21fe082487e40f785be1e2205dc1550009017e445805e813712ec8ac89c127f10246064810b03060a8a03bc36102f101be1dc862d0195016e7c68f9304623dea029c09105e500f62e6817a8077026c1844031887652b41f6402d805a00c42a9803b00b60f2401e8899078a0f1c12580531e4e3d8c7a28f31044e01bc03b81fb04361bcc03cc4531ecd01de6b18d6107fe129c20084a5016610642298f670de61b3c165895680df3c9c7b18f45044e092c03b824d1b2e086a029c04300a60f1c2a98899079205bc37d8637046a069c2cb92bd213e142c7f1909d213641c480a85a5044e05f40c8870f037a4282029c04301761bcc02980e308062a8c0594053878e0f246cb403d8062016c1e4803b0aa600b4002836309820f1c01e804300a601e403783f51b2e038e032817681770fd405d406f8792092c2a986fb0c6e08d495e8ddb1fc64274838822703f5014e01783c70792154c0a1806f02de1bec31b8235034e070c2cb92bd213e092c838850b1fc6427484d8547044e014c2d28c6f0f761ebc496866902c101be1e383c900dd02ee95e90a280df365c85183ad256e05da01ec03d1eae149c1fa806f0b2d01e60e184e5251500f6223803d1e5901de7b180771e4d00f601e8f6080ef092c7a2822700de31ba01ec42d007a146423b884523560cd202dc03b0062001403e805b04aa3d8403b804b1ac2149c2a986fb0b3a0aec0d38f630f623c7c0208a11068d01de03e852700ee00c202dc07d0a4e00c402d8077869e01dc02586fb031606dc39b40779b2e363437d82ba80b7001401d90b70a323d6c03e85270062154c016814300b6220c10c8faf00961bec15d85970b3a0aac85c872f034e070c2d28c0d1872057c83a87ad009a151c108831322d6219413e87fb031a1a8416d405b9cc601f4293820b00820cca01dc0310aa600b42da85230002082c02d80770b2e18b430d803b00f201f4260814080fb01f412a81111ead01f67ad8043212d01e60d883a88077154c29185970c3618b4223824d069e06c4a4692c900760f841dc843c80ef00c402d86fb0095016e29185530c5e04b42974031809e00c411982131eae0eac0188233009e084c7ab83ad005a00147b0821900b601be37d8f6880b708cc1098f57075a3c7c0f885270f663d8c2a2806f231e165c2cf8f670aaa069c2278f4502be016c0e44031809e00c47ac406f87fe0aaa018c043212a00b41d58043212a0eb410c84d721621bec26f82aa805b00140a186d5005a00c40d381c3009e01bc03b8233008642bc83990950a960eb43d98fad215a0eac85584d70a32057c2d282110f5a1a544324077809e098c36a8f451eb23d9c19e8f57075a1ecc78f8f6300ee0eac7b040778a9a016c0a1851902be16943d6916b042a1a5496e406f809e093c36a8005066201bc7a28f591ec2016c2a682131eae0eb478f81c902bd01be36a85510466010c84a91dd24b5013e0278f5b04664292027c22b04aa3d62025cf6904aa42fa01dcf9b01e6000a018c03104aa08cc852816f216100c67ac822b006100b636a802d25ea00ec12a8043212e05bc851403b9eae0444018cf5b02de3da2016c5530daa00140d381c3005a3d140188f57022200f428f8f5b07923c9c01d85970a4614947b08f6500960f1c7b1404b8286151c02985a50f761f0c331931c807718dc7b440319ac6358436a92bd0a4e182401d83b900820edc7b0834700963c9c0188f6305763da201dc6d500763d6c95e824f1e3e013c1e88f630f623d843168f68809f3c7c2938f271f3603cc03e8003086223047b182bb0c360c9c0e7403ba57a0eb41e487b30c5e3c7c7938f631ec2057c8b68052805b070c0d386d504aa010c016803b20e241d431b92bc8077069c0e1802d0086095400281430076425c2a98637046a427c36c90a10daa165c291909b09e60f240e18263009e3f8c0d386d505a20b2c91c909d0496151c02982270b4a1f0c3318c3c809f154c31b859709e608d416586cf1bb61cf201dc009000a00bc2a986d502864af429382bb0c1218dc31690b91cc642dc2a385a50a3200ec02083b7068e012c7f280530f761ebc49681610c96197c14781632175012e999834e8077001485b8519217216942a386d502863ebc0f7815f04221eb4154888710ca192c34a85e3263642f2016c04304aa1b5400290a3217e41fc95e83ad07921ecc3178fbb005a3fb2018c5a500a6151c11382be805b01bc3b187610f5e45ac0af805321a1001681f8f3700561b54016820904aa08cc0219041000a40ec81c855302ea496a016c02d1e6e012c804402d9e6e00b4820803104de40e2018c32900ee00ac01d904b005a41040df86d51e6e013c018903b01660e6c4a880e3077500c601690411e6e013c81d8399207200c481f802b037e034c9fd8767108e07447fd4077805640fc01d9049005a41040df8f3700ee) (ReplayFast.packedGroup 6 0x1143548144820302e4018860906221ff48b0879701a60404059943929ea23a4351869f09364e7c38584050e110406018831101a652dc00f40d5817200c403a83110ff6455403280d3003e0b8421d8dc3016623fc0f6834a8173011c8ea4065817200c202bc03101a6263400f40458f2e049c0808e0d111e45cc2d480570b8222043a3403181a604fc24c80650e7a00c40a781968063019400e80d30e721cf409f804700ea00c421d831725da4a9c3fd87fd0b7616dc3ed8797024e04a4049808f029e0bd42b48665020636dc99780450312042411780d51e99042600e85d31b262aec843403180ca034c39e873900ea04fc0238109029e00c2084c06502be034c18887fd0f2e45843fd87e7003a09d405987090e1637ec093812902921f3c2db81050202023c08481db0e921d2c27681150d5245ca084c7970252023c0938101020a458438486750cce1f9c13a82b5146e115c354845502a503667f580d92175026e1f584bd07fe13843978cf5144233cc0a6810918a217dc31d83eb22aa026c9178cec829b04f41f5410987d62b546ce87a90212234c67883ff029a33cc25c922f25be33b465e88dd00e5053651683ea82131ea4469937681471edc43383f323a6248415780a301d6490c06f856681a30b3c39a4085853a01ce08c83f300230b3c08c8d8d02321374004801100e604c498540738232004400484dd010a003c0ad81610c72029498540118232056c003841d0022035c0b086390c5a053470d81e506c2009c29380ce80230464042800f0022058c0ad8007023a032c1638463008201cc4d48e1b01a21cd426e810904ae4bfa084c30309460024180824105860bc41248633078101ce20e80cb1c020104406811d07a205b4314861d1f3608641d88073176e04220b6c0cb083a1cd41a2823c810b04640b681c5010a464c1b186bb27d2035c08e4085858e02120a3c8b5023708241028f5a810f3d7c85a825521810216167816d023207140b1808502c23cf40b5408582c605b424a84a1083e008c08c81c50946248404f8085010e046c6cb816f02b6046418082cb057a051c920862904e105be1808921011a1a2416582bd03561714054416d91ae05bc0b68171824a048c011416f9b1a04620b6c11909ba0024985416b8c72033a0b1d4830232105c6f382c729d64934932415b827a046616783c302b60b1c08c80c10269056e167815b1bda1cda0b0c2cb0b3d056e08c873d00521cda088c255045604447b5414b854a29d209cc59f00a2463a098c13102723b141048d6c827309541028d748263052c6b841198006007c00b84b0812f2a4434c8a9280e7000c0398431012e2a6c6b48a98812f2a7c4f78a98810721c4028859e80e72a6454f807314ee020c06140738276000a023c017012e04e400182cf061212c4023807305e604c48c1409782720b3c00184b1131a011e023813903d2000a023c12d01a6007e0238073027e025c00f82e105e6046421d401f8006065c0238073027e025c00f94ad07da0466a1c815a808f01cc001816102320bcc8a58047060905861f5914b008e0ab208cd46d0f2e1ff418b81970005025e0148161027d00a60148163012e058400b811905360b9490384d282c7025c1d983eb02c20cb4184801721a6116c21b4155802e0b6208cc089065605fc1e7409782c604640748161012e0cb40aa92ec812f01cc074816d012e1e8c8b090d302d60c220b6c017086e27bc21a409780e605ac03985f3006e03a418482c521a622f446387db228a04a4093809702064acc0ff80ab126a0b44141416b806e27bc0b885f301d20aac48692b303f602ac5274163823201cc06083eb0b8a4a9c04685b5006e100c15681f1000a0efc313880c82ab0224336832a8233005c074811904460554a3a84eb0869046608c82f282c304e40398017267e000c1a692ed0341057e39e80e90931035e06b80510eed00b6920802d1eb9055e0ef819a81774db405d40e3876e29c203ec64302d20072021c04321ca3db411990de808701f4021821f21e901f67ba82131ef901460e580510a4e1634071807d2165038e2c4858b02ae1cf40714157880214a40e585270b1216342c580cf005a3d7484c821f214e055c00184b1126604fa0abc4df21910146291852707ba16240289237003901462c683dd0a4e148c29285890b16055c1df8051011a057c6c180c107ba16f40b583bb09560ab4336909f04b63d920afc13d02af163412f800307ba149c291923682973b041038ed4825f137c06540c1827a0302090d00d1e6a06a48094109a22a44b4102912481f703ec877910d04b63e3207dc0fb21d609547b940fb8222010c7c240eda03a4064102901a81af188c2cf40cf80fa4264859825b1eb9012e02590c8808f033c023813900e5011e00b8139000612641fa85cd23f2011c97682cf0699033e0c2801701f6033c24c85cd07ea0c5c91887fb0ffa1e5c13d8129048e0422067c34b295a00dc0448003131a1262063d4750555005e06b801702ae0b1c0384017859e035c001815f1bda02cc0678017060e031c1f888e51c8204bc0378394818f131c18380c7003a097c0fe831910021ffc3ab87550c2e39fc0a540c7898e0c1c23385f3018e214c9d0401783f6005c188832b0ffa048470582ab01da12ac14f812e82bf0b3c03980d7023218ac0aad47507c1)))) (q (q (ReplayFast.packedGroup 6 0x2d438d83cb04760c042d781a2816b11b42a983570079028e0478798806f032c296811d011e01240298735047e52d498481311dd6037a008c08f05b2004428780b513524ab411f8339019500ae047804900a601c403f86d501aa0b5416b81e10de21bdc37d8511019614b41dc9329047e02ec3c983571092009c01b827101ba168c015813d007e021c05182210286147432690d70bcd04fe112944c807342cc7ff8039203104f67db90bb01b63d9209cc03d02721ab209dc2a127c504d60608270814742e486682052185000e0518002825f180c0014107820e000a06ec0dd00050246048800281d703ac001412d82ce000a04ac0950005049e6ad80028233488c001410b8216000a073c0e7000503d607a8002822f289400141158cf6000a086c905000504264908002820b13fc00141038546000a080c3ef000503e6519800281d3345c00140e39442000a06aca570005034e3a88002819f18ec00140c7a46e000a05dcd97000502e66dc80028163363400140998f6e000a047c4bb0005020625e800280ff04f4001407d8e5e000a03ac731000501c609d800280db1004001406587fe000a02dc3f30005015e396800280a71384001405189be000a027c4dd0005012e26c8002809312a40014047808e42641348f5c808f08241338f56808b069c012403f810e06741038209216500ee00184bd09520d040fb403780060fcc01b8f831f2208147c5403780060fcc01b911104aa448201bc00307e60824103910a8017002c56f4031800618243878a3d1b1a022439a94ad01f100b62f6800280530fe4001401f800604bc37e401d902a000a00bd1d3000500560ee91632309003602d8003802a005c00e804700060c24a7482aa8007005c00f80030e7a003400e80c1219e15b40fe829112a600ea00ac2cf002a0b5c018801f0006030416a807105e60a0c10b8047017606ea00ac0e9002900360068555002e00a4016803d006e064c95182c7002e007c001873d0182299c09a403d8b3e01442cb4037801a070c00b802d003e000c39e800d00521554060927f0b3240842938f692162428c10182c121b900b61678029801a070c0238015001a005c00f80031e92111401480e92812167c20489a4801b00b4167800c805b007c0018037001a005c00f80030e7a00b40d380c11ed20fdc85f8273009500b600b801d003e000c0608291058e0592006c02d001a005c00f80030e7a00f4058859e805b011c014c04500590036014801f00060054074800d0062005c00e8045021a011c24382c5091e0f6c25b8a5e80530054018801f000600fc0249327005201140dd4029803e000c99380170e7a0074060802905a214a4a0a82908093005c01f873d002a0124014805102a90126018801f000601c4029403f802a03a401f8045802e0074018917b117a456402284d10659011600b94e9003900fe00a801f00064c9c074802d806206ea014c30b007d005e0148017008a0b2400a4029802e00b4074801f000600a4006402d805a0052014c029003e000c4f0802d859e005a014c2d7002f007c0018029002a00b400b8031065a01fc16382f2808f007c0c2402d805a011400a81b528ea0b1c1704045803e000c014c099005100b60168031008a0cac94e83ce808b12e4387801f0e6e000c20180c12882174c0ca402d8e1e0054163801f0e6e005400180c1026a4e9408c4025819637349204015802a1cdc0168025007b007c00182fb0077007c00180c10075009601e801d005a007c00a8737000600dc06083f7016242fc148859f03f2009201ec02d003e005439b80030182100c058804a80770b4409a402d803e005439b80030182012200ac01f005a1ce400e8015000600dc060803b05ae11141fb8f69217e42c48f4803d045a4f6c2de83a10772435201ec03105a60b740d693cf07b500ee16b801f005a1ce400a8003006e030402282d502c900b616b801f0006100c00a80c113c247a401d804510f649042c7803d00590116018828d050a09e49e782988077007c0018403006e03046e681d5019d005601d8015003e000c2018753047222bc26080c1019e011470480e300ce050437d8644808b007c0018403018204c403e83b502f1005601d801f0006100c11c88af0982030400a83d1019e03cc00480e2802b100c26080c124160054311811c807b0954214403b8e72007c00183f7016203040254031825a007e03a80d3027e007c1798045061200c4023866f086e015c384803b1186231c13085cd0fca45149b191010251007e02b80d3008a00c400f91d506321ff43cb804f04c200f202ec2092151015e02b804500ba0b62029c05307650176179804506120c7c0238017065a01740eb404fa73e031c182404580620fd4047806d006201d416b804500ca0cb402380b90ac615fc06a8081033e172c2228257009e22d2040c2830102033c994802c810318e412b80811ea90356036804505ae01d414182c5022e4e7c3e581b88173023c036803101a6007c03a804500ca0cb402382d70506047406584cd265206cc07282051e9e4c0c040408f8062034c1c0801e80db011416b80310506034c00f838100d9019606992e8808b034c97480d5017200c430483110ffa45843cb87fb0fce0194069801f020212140e98427024e04a49cf870b0e1207b47068105011e145433380b30b52) (q (ReplayFast.packedGroup 6 0xac03286f5001200bc02080392482049c406809f0146008a01cc035008200ac004805b034e019437a8131021636c403f802f2a0a09c407281b3013e0814011806d1bd602ca01ac05b0196069c06a802b806a040c08080b100b601240d3802b078236ac00b811d255a1b442a78105067601ac04880ae8057016c015805b023a01fc080805b284e0104024807100ca040c04085270a9e0764906859b00d61c1c082810b01224a940108581084500d608080b100b601240d38125024601542da83c101de010401180c900d2019405081e7023a02cc29381d902ad00be02d80810092069c01780630072010c01a80528087048c033809d014900d60d3802f0ac2010c01a804780d60ce400440358086069c01c802f24fe11142b0810b008e0ce419d804b006a10840f1404b834e00bc93f806309ca22240688444808f069c017927f088a01cc0374043834e00bc02d80d5019500e6017927f00c6016c040849d117208dc70d402f820222cc081402b8742010a00fc11b1eba081c8594005807200ac36a856305aa0b3c2229329000a4904289801f21923da483f8209005e1504026805f272900e62b180470052032a00fc6f70de200ac167844505aa158c028801f265200149208039023637f419d8001015100e683b90c7218a400480d82b1052e2e62015c563124e017200ac45301d900060278001002200aa000c04f009601c402b80cb023a0004032844507a20054015c5730781005629683b9136e465407b8014800301fc05980cb26520474222807b0b6a000403f802a800316d400080cb0a5a047c1dc9329023a1114032813d24820014049868f033a036c01c4093816e05445e2407b80ca05a405b9241026e27ac5ea401b9b62006c9b7406f91320404122810280db039409084531f22422c0d49064807b154c01e406980da02fc08c4035806a01ea032c06f01d201a4049806507f6025c03880ad00921a34096809a815b04b43468b5880d3024c04b8069015a4e7c0948c0d011a0442056c07116c2025c034879522b247047248c59015617dc05d4093812e01a405c80ad29ea0c5c3fd91591c2a11540878da9096e182404940ad8172025c034806507f6182434680ac818727bc06140b980e2019404b806907f6182405c8b8d06321ff48b090d30d1a022205cc4b5253a24bc05c831729ea07ac95392ed0ff61a8c34f851522aa1adc38b40b9a2962c9a056c3170ff6456470a810f1b5212dc0498415018634d2049c3170ffa45843cb875b0ff64bb49cf81290e1605242488515012602b42d388850b81025e05c807d80fe02ca034c07f00d101de0388a7880d301941fd80e900e201a456f82b714f203e456e868d054d01a6032804901d20fec03480e3160e1a344f78af280d301a4032807107f612d408a82d5150648bc34c88cf0a3604ea034c065080e01c4074806915be0adc56a8a79265603e456e40698092038c1d892ec80cb019403780b1017201a406380fb01962264038807f00fa01dc0888117024e07340228096824f55346e641118b9a026203bc0b900d201fc06380fb0096013c0598127022204c406580770a5a170c0e381410272095410390c08283036c04382051eb9049e05c806900fe031c07d804b009e04c406580b3022e01dc859852d0b86071c0ac80dc822f01a4088c633013103ee058862d0131031e03480491aaa040c30e80b080d302e4034811d00de02c406b811080df01d405840698172012403780e300d101be024807f012a01bc058406980e201fc05c80490b9a027c0538081022e002403481230046018409880d707b101a6063808101be01a46e24097812e052a05cc08f028203ec0248009147a02e40938041013e3cf44c9800d027f0d8c011412780ca00440248d54817303ec0a08065024e28f40248071002201cc6aa880d011e02e4074806500fe509c02080191e7a513c1ec81a50c52156c9208087028e04fa03bc0770c8503ee032814101f6013c0328141022e05ac0654141811e261c4c180b8806f022401b8a78827f2a4453a8a871512525454940d981b23d9209dd007112904e60d78f208223020450f810281e703040794097812e10c2077c04900b60eea06fc099021601041a384f309de164421140dd81ba44441048f8281bb081412a8f9081ab154c02d80b10df603bc97a80c68147048c20d931080bb017405140b58a9e00f202ec0b50466017205acf5904623d7a051d0c11eba090c85340438086044402180a31ede083c7bb40a3808608b412d90e080f7009c03d82e280ef0f447cd403f80920494252403793de2a0a018c03116bd00ae38588c90eb60c5453c811515bd0046008802b030252d4015c0110056032c098811d011e0ed403b402b8022023c31680b88023023c02480530056004437d8138802301fc0158009011e01240298071019604c41dc89c910d6107400880371092000c39a403786c20472008c0cb0a5a0474047807f002200ac00481311392107411f803305ae00fc3398270805752d409f808f0092014c2da86fb0a4626ac0e5806b05960b440008357299611b4365871b079608ec2d78198802328f4015808f0092014c39a80a30dfe0044168803701960474a5a852d047e203409884650d0a04ea01bc52313550046015808f0092014c39a80a300e201fc2da8011059600dc29181cb0002) (ReplayFast.packedGroup 5 0x1fc032805b0dfe03bc04c9279008204c4006802501be03ac20f8363005e1d64136801e8057020403f805b004a273407584e8800f04bc03f8007008a2b7a003c007010a01fc0328081000e034c56e83070dfe00cc218805b00862b5402381fd0106093c76a89cd021600ac025806101960d04078404ba0b636c47ee404780fe010c27b8ad4808701fc00380d315ba04b4218400b80ae02c2003c07f00ee016c03f8ac5000e2b7c024810515ba002c21889970226385456a80e10f45002e03f800715be01240828add002228f456a90d3118e4514094808d0131001e03f800b0166001c021400b80fe1c3c0058076808b01fc0388043822a29e201dc029128d00e60248496806b016c02c40138676004a013c06501a1006e231801a804b0124433402380b636aa004c05b078100163468bac800301fc08e80cb004602cc16a82cf05ae0024032835906b60014058801509ce0cec19c80710de21bdc5d1800104e2079c0138024800b015c08681e7000a433a011c00906ae1444083400980460024015c05b0239002602d802b0046032c098806505ae020401c804900121e6c1e88013006a242401d4009810201241e08dab020a1e6c07a800903ee00d201cc08100ca04c406580490f36002401a80a3068200e403081f70077079c00f40398102416c01783d8806b004c250930901bd004e009800f0686533a015c2d701620144015402f808229fa015c08f0092008c06580b1001201d437882cf05aa4a2c00880150782264c0548041000204d404f813e80471bec058401d8092007200ac1a70102016c015803500720054007806106b602ec011803700fe00bc00f40378a5a08fa017c035016200ac00a8365008e018405d835b06c6069c0408039005e016c02483c12a0a391406f803b24e1008e02d808109e60d1c09889cc802b069c040802b006a012400a835906720cec03280230182079c13880250a0223840ae8653004f0a2c0454025804e21242fe4023806a069c040802b0072005419c83590162011c02d80430216008c2108027005e019492080452652212452182d50e69008e02d8081005600d40d38039002a00bc19d8023006e027c01240378102016c02180350056069c01c801506b2011c085833706ae0cec011936f005e012c0598045133a1d64055924126520b5401b804d12e6036c7ae80791e6101368598159217900de01b8e49005b00b43d1404b817a03ca01cd2f501f21bd200fc01f010d005600481a7005600d402d804900ca01fc37a8131021636c401c83c11b5600441b3905b016613ec05d85670686242497d804b002a0372025c01f218100e60408035034e))) (q (ReplayFast.packedGroup 4 0x26000805b0076035c09880cb068200aa002c00100b60194024812b00260054002801111ea05cc01c80090e320142002c0010016004c03e80c300090056053833b002d001600584b7002a016c06784f7025a456400280471c3a31448c88cbc807b00f40338102801701c400540698162000400940658dfe004a000c0b10df6016c000403d80ca00f201fc081007d019e03280b4800f0364003406380fe025202fc25f000d01660c7800680af01fc073405580ca0312029c8b5000d014603f8580809f0194157404d81022732025c07f00ca478a023cedd000d01160329242803301fc00c402180fe0082021c0811dd5010603f8ea8807701fc040883c8067366c003403180ca4af2017c0810ca5009e03285d0803f01945af401b80ca01fc136401380ca1cd2006c06522cd002e097800d16c2004c0058b628027004c03f80b30e1e00540678b0922aa0b2ca6f401380ca00c2006c115001a012400a805b147a004404c808d02521e7c4648709002604145da82d11009004e32e8d0912ea000c0f9803a801b01fc02480b3002a016c05880cf22b23874006802700ae0b2c5d9400d998a04146634003801a0194024805b020a000c08180b50239000e03f806500b60124082803d019604c41dc9309004a004c00d841d06c223644248002801b) (q (ReplayFast.packedGroup 3 0x124031806100aa0d9a007c04900c6016c08080bb20b6003c00c8017021200cc0268036801b00040588a3d0006004a003c0050002002c01480490162004c0068057008203bc08080bb067200c4302823d003600bc02980590dba001a006c711005200340088098801b390409580990002013c02480b1002e008c00980450676009c01a80bb06b605c4012842301fa0084006804323ce0b1c1804005800a02c2004c00b00be0b32002c00100260014032800304a2002430280eb017600fc0668258801300040028013000628f403e84b70256002400a80bb015600b409940158002000c024802300b6035c11e81310099) (ReplayFast.packedGroup 2 0x71000601f4005800500b6000427b812d0111000e0348003003a224c2f840018002002c0028071000e0224131800913de007a003c00b000a01c451e807d049e002407f801e8003000401e4003947a000a002c005000e0004058800d001e004408180d700960172008c00d001e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39437 : (runProg 6 (evenMask 217) (s39437,get4 s39437 0) p39437).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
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
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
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
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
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
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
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
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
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
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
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
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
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
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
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
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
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
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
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
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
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
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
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
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3347 := (m.bitC 2 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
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
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3911 := (m.poolC true [19] [16, 32] 1 0 (by decide))
  have Z3947 := (m.poolC true [41] [16, 32] 1 0 (by decide))
  have Z3955 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3997 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4021 := (m.poolC true [7, 41] [16] 0 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4225 := (m.poolC true [14, 41] [16] 0 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4241 := (m.poolC true [14, 59] [16] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4301 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4329 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4341 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4393 := (m.poolC true [22, 41] [16] 0 0 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4409 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4425 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4429 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4441 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4445 := (m.poolC true [25, 42] [16] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4465 := (m.poolC true [25, 62] [16] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4501 := (m.poolC true [26, 59] [16] 0 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4541 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4549 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4661 := (m.poolC true [41, 59] [16] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4669 := (m.poolC true [41, 62] [16] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4677 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4681 := (m.poolC true [42, 59] [16] 0 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4689 := (m.poolC true [42, 62] [16] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4697 := (m.poolC true [47, 59] [16] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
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
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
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
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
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
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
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
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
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
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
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
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h14 h24 h31 h62 h64 h76 h80 h92 h96 h102 h103 h108 h126
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u75 := (R u92 (R u80 (R u76 Z597 76) 80) 92)
  have u74 := (R u92 (R u80 (R u76 Z603 76) 80) 92)
  have u68 := (R u92 (R u80 (R u76 Z608 76) 80) 92)
  have u78 := (R u14 Z671 14)
  have u16 := (R u80 Z777 80)
  have u28 := (R u92 Z1413 92)
  have u29 := Z1466
  have u93 := Z1467
  have u30 := (R u62 (R u29 (R u14 Z1510 14) 29) 62)
  have u38 := (R u102 Z1924 102)
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u46 := (R u62 (R u45 (R u14 Z2339 14) 45) 62)
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have u101 := (R u109 (R u103 (R u102 Z1899 102) 103) 109)
  have good : Claims4 f s39437 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3617,(R (R (R Z7231 u24 24) u74 74) u108 108),(R u1 Z3 1)⟩,⟨Z1131,(R Z4551 u96 96),Z1131,Z1131⟩,⟨(R u103 Z2065 103),Z5453,(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨Z2831,(R Z6274 u75 75),Z2831,Z2831⟩⟩,⟨⟨(R u1 Z201 1),Z3813,Z7606,(R u1 Z201 1)⟩,⟨(R u93 Z1281 93),Z4780,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2256,Z5581,Z2256,Z2256⟩,⟨Z2988,(R (R Z6492 u24 24) u64 64),Z2988,Z2988⟩⟩,⟨⟨(R u14 Z465 14),Z4032,Z7789,(R u14 Z465 14)⟩,⟨(R (R (R Z1552 u78 78) u96 96) u126 126),Z4897,(R (R (R Z1552 u78 78) u96 96) u126 126),(R (R (R Z1552 u78 78) u96 96) u126 126)⟩,⟨(R u113 Z2515 113),(R Z5744 u96 96),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6676,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z943,Z4369,Z943,Z943⟩,⟨Z1830,Z5302,Z1830,Z1830⟩,⟨Z2660,(R Z6020 u68 68),Z2660,Z2660⟩,⟨Z3397,(R Z6860 u68 68),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3653,(R (R (R Z7342 u24 24) u64 64) u75 75),(R u65 Z28 65)⟩,⟨Z1148,Z4580,Z1148,Z1148⟩,⟨(R u109 Z2128 109),Z5490,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2870,Z6380,Z2870,Z2870⟩⟩,⟨⟨Z285,Z3849,(R Z7650 u24 24),Z285⟩,⟨(R u92 Z1344 92),Z4812,(R u92 Z1344 92),(R u92 Z1344 92)⟩,⟨(R u109 Z2323 109),Z5632,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3012,(R Z6566 u64 64),Z3012,Z3012⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4226,(R Z7821 u108 108),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5216,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2548,Z5787,Z2548,Z2548⟩,⟨Z3258,(R (R Z6724 u68 68) u108 108),Z3258,Z3258⟩⟩,⟨⟨Z985,Z4442,Z985,Z985⟩,⟨(R (R Z1866 u68 68) u108 108),Z5349,(R (R Z1866 u68 68) u108 108),(R (R Z1866 u68 68) u108 108)⟩,⟨Z2680,Z6082,Z2680,Z2680⟩,⟨Z3460,(R (R Z6920 u24 24) u75 75),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3724,(R Z7506 u24 24),(R u65 Z68 65)⟩,⟨Z1186,Z4669,Z1186,Z1186⟩,⟨(R (R Z2186 u74 74) u108 108),Z5517,(R (R Z2186 u74 74) u108 108),(R (R Z2186 u74 74) u108 108)⟩,⟨Z2888,(R Z6422 u108 108),Z2888,Z2888⟩⟩,⟨⟨Z334,Z3875,(R (R Z7667 u24 24) u108 108),Z334⟩,⟨(R u92 Z1395 92),Z4835,(R u92 Z1395 92),(R u92 Z1395 92)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R Z5658 u96 96),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3041,(R Z6602 u108 108),Z3041,Z3041⟩⟩,⟨⟨Z830,(R Z4270 u96 96),Z830,Z830⟩,⟨(R u102 Z1755 102),Z5240,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u49 Z2579 49),Z5861,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3318,(R Z6803 u68 68),Z3318,Z3318⟩⟩,⟨⟨Z1022,(R Z4470 u96 96),Z1022,Z1022⟩,⟨(R u102 (R Z1974 u101 101) 102),Z5381,(R u102 (R Z1974 u101 101) 102),(R u102 (R Z1974 u101 101) 102)⟩,⟨(R Z2757 u38 38),Z6152,(R Z2757 u38 38),(R Z2757 u38 38)⟩,⟨Z3505,Z7029,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3763,(R (R Z7551 u64 64) u108 108),(R u65 Z127 65)⟩,⟨Z1240,Z4696,Z1240,Z1240⟩,⟨Z2215,Z5546,Z2215,Z2215⟩,⟨Z2949,(R Z6460 u24 24),Z2949,Z2949⟩⟩,⟨⟨(R u80 Z381 80),Z3990,(R Z7734 u108 108),(R u80 Z381 80)⟩,⟨(R u93 Z1485 93),Z4861,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R Z2482 u108 108),(R Z5710 u96 96),(R Z2482 u108 108),(R Z2482 u108 108)⟩,⟨(R (R Z3074 u28 28) u64 64),(R Z6642 u108 108),(R (R Z3074 u28 28) u64 64),(R (R Z3074 u28 28) u64 64)⟩⟩,⟨⟨Z907,Z4318,Z907,Z907⟩,⟨(R u103 Z1808 103),(R Z5265 u96 96),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u113 Z2617 113),(R (R Z5982 u24 24) u68 68),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3351,(R (R Z6824 u24 24) u68 68),Z3351,Z3351⟩⟩,⟨⟨(R u93 Z1077 93),(R Z4527 u96 96),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z2048,Z5426,Z2048,Z2048⟩,⟨Z2805,(R Z6212 u74 74),Z2805,Z2805⟩,⟨Z3559,(R Z7106 u64 64),Z3559,Z3559⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3632,(R (R Z7308 u24 24) u75 75),(R u1 Z11 1)⟩,⟨Z1135,Z4564,Z1135,Z1135⟩,⟨(R u102 Z2069 102),(R Z5459 u96 96),(R u102 Z2069 102),(R u102 Z2069 102)⟩,⟨Z2840,(R (R Z6292 u64 64) u75 75),Z2840,Z2840⟩⟩,⟨⟨(R u65 Z232 65),Z3820,Z7620,(R u65 Z232 65)⟩,⟨(R u93 Z1293 93),(R Z4788 u96 96),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R Z2266 u12 12),(R Z5598 u96 96),(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨(R Z2995 u126 126),Z6540,(R Z2995 u126 126),(R Z2995 u126 126)⟩⟩,⟨⟨(R u14 Z478 14),Z4039,(R Z7800 u108 108),(R u14 Z478 14)⟩,⟨(R u93 Z1593 93),(R Z5197 u96 96),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2521 113),(R Z5751 u96 96),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨(R (R u62 (R (R (R Z3181 u30 30) u46 46) u61 61) 62) u64 64),(R Z6686 u64 64),(R (R u62 (R (R (R Z3181 u30 30) u46 46) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3181 u30 30) u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨Z954,Z4393,Z954,Z954⟩,⟨Z1834,Z5307,Z1834,Z1834⟩,⟨Z2667,(R (R Z6028 u64 64) u68 68),Z2667,Z2667⟩,⟨Z3417,(R (R Z6866 u68 68) u108 108),Z3417,Z3417⟩⟩⟩,⟨⟨⟨Z35,Z3663,(R Z7390 u75 75),Z35⟩,⟨(R (R Z1169 u24 24) u31 31),Z4650,(R (R Z1169 u24 24) u31 31),(R (R Z1169 u24 24) u31 31)⟩,⟨Z2146,Z5495,Z2146,Z2146⟩,⟨Z2875,Z6388,Z2875,Z2875⟩⟩,⟨⟨(R Z294 u78 78),Z3856,(R Z7654 u24 24),(R Z294 u78 78)⟩,⟨Z1360,Z4820,Z1360,Z1360⟩,⟨(R u109 (R u102 Z2357 102) 109),Z5637,(R u109 (R u102 Z2357 102) 109),(R u109 (R u102 Z2357 102) 109)⟩,⟨Z3019,(R Z6574 u108 108),Z3019,Z3019⟩⟩,⟨⟨(R (R (R (R u14 (R Z695 u13 13) 14) u16 16) u30 30) u46 46),Z4234,(R (R Z7831 u64 64) u108 108),(R (R (R (R u14 (R Z695 u13 13) 14) u16 16) u30 30) u46 46)⟩,⟨Z1712,Z5221,Z1712,Z1712⟩,⟨(R u113 Z2552 113),Z5842,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3263,(R (R Z6747 u64 64) u68 68),Z3263,Z3263⟩⟩,⟨⟨Z992,Z4446,Z992,Z992⟩,⟨(R (R Z1894 u38 38) u39 39),Z5360,(R (R Z1894 u38 38) u39 39),(R (R Z1894 u38 38) u39 39)⟩,⟨(R u49 Z2688 49),(R Z6102 u74 74),(R u49 Z2688 49),(R u49 Z2688 49)⟩,⟨Z3465,(R Z6959 u24 24),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3730,(R Z7510 u24 24),(R u1 Z89 1)⟩,⟨Z1196,Z4675,Z1196,Z1196⟩,⟨Z2192,Z5525,Z2192,Z2192⟩,⟨Z2892,Z6430,Z2892,Z2892⟩⟩,⟨⟨(R u103 Z342 103),Z3879,(R (R (R Z7672 u24 24) u64 64) u108 108),(R u103 Z342 103)⟩,⟨(R u92 Z1443 92),Z4842,(R u92 Z1443 92),(R u92 Z1443 92)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z5666,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨Z3046,Z6610,Z3046,Z3046⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4288,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1765,Z5244,Z1765,Z1765⟩,⟨(R u49 Z2589 49),Z5870,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3323,(R Z6809 u68 68),Z3323,Z3323⟩⟩,⟨⟨(R u92 Z1030 92),Z4491,(R u92 Z1030 92),(R u92 Z1030 92)⟩,⟨(R u103 Z2010 103),Z5403,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u102 Z2772 102),Z6160,(R u102 Z2772 102),(R u102 Z2772 102)⟩,⟨Z3512,(R Z7055 u75 75),Z3512,Z3512⟩⟩⟩,⟨⟨⟨Z151,Z3769,Z7559,Z151⟩,⟨(R Z1249 u96 96),Z4705,(R Z1249 u96 96),(R Z1249 u96 96)⟩,⟨(R (R Z2237 u75 75) u108 108),Z5566,(R (R Z2237 u75 75) u108 108),(R (R Z2237 u75 75) u108 108)⟩,⟨Z2956,(R (R Z6468 u24 24) u108 108),Z2956,Z2956⟩⟩,⟨⟨(R u80 Z388 80),(R Z4006 u96 96),Z7746,(R u80 Z388 80)⟩,⟨(R u93 Z1489 93),Z4867,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u49 Z2494 49),(R Z5714 u96 96),(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3079,(R (R Z6652 u64 64) u108 108),Z3079,Z3079⟩⟩,⟨⟨Z922,(R Z4327 u96 96),Z922,Z922⟩,⟨Z1818,Z5272,Z1818,Z1818⟩,⟨Z2644,(R Z5994 u68 68),Z2644,Z2644⟩,⟨Z3357,(R (R (R Z6828 u24 24) u64 64) u68 68),Z3357,Z3357⟩⟩,⟨⟨Z1091,(R Z4533 u96 96),Z1091,Z1091⟩,⟨(R (R Z2052 u38 38) u39 39),(R Z5432 u96 96),(R (R Z2052 u38 38) u39 39),(R (R Z2052 u38 38) u39 39)⟩,⟨(R Z2813 u39 39),(R Z6222 u74 74),(R Z2813 u39 39),(R Z2813 u39 39)⟩,⟨Z3574,(R Z7112 u24 24),Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3639,(R Z7324 u75 75),(R u65 Z20 65)⟩,⟨Z1139,Z4570,Z1139,Z1139⟩,⟨Z2075,Z5466,Z2075,Z2075⟩,⟨Z2852,(R Z6356 u24 24),Z2852,Z2852⟩⟩,⟨⟨(R u14 Z255 14),Z3825,(R Z7626 u64 64),(R u14 Z255 14)⟩,⟨Z1315,Z4796,Z1315,Z1315⟩,⟨(R (R (R u45 (R Z2312 u13 13) 45) u46 46) u61 61),(R Z5604 u96 96),(R (R (R u45 (R Z2312 u13 13) 45) u46 46) u61 61),(R (R (R u45 (R Z2312 u13 13) 45) u46 46) u61 61)⟩,⟨Z2999,Z6548,Z2999,Z2999⟩⟩,⟨⟨Z529,Z4202,Z7806,Z529⟩,⟨(R (R (R (R (R Z1627 u16 16) u24 24) u28 28) u30 30) u31 31),Z5204,(R (R (R (R (R Z1627 u16 16) u24 24) u28 28) u30 30) u31 31),(R (R (R (R (R Z1627 u16 16) u24 24) u28 28) u30 30) u31 31)⟩,⟨(R u49 Z2525 49),Z5773,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3228,Z6694,Z3228,Z3228⟩⟩,⟨⟨Z962,(R Z4425 u96 96),Z962,Z962⟩,⟨Z1838,Z5322,Z1838,Z1838⟩,⟨Z2672,Z6046,Z2672,Z2672⟩,⟨Z3428,(R Z6872 u68 68),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3690,(R Z7494 u108 108),(R u1 Z39 1)⟩,⟨(R Z1174 u31 31),Z4655,(R Z1174 u31 31),(R Z1174 u31 31)⟩,⟨Z2156,Z5500,Z2156,Z2156⟩,⟨Z2879,(R Z6398 u64 64),Z2879,Z2879⟩⟩,⟨⟨Z306,Z3860,(R (R Z7659 u24 24) u64 64),Z306⟩,⟨Z1380,Z4825,Z1380,Z1380⟩,⟨(R u45 Z2385 45),Z5643,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3028,Z6582,Z3028,Z3028⟩⟩,⟨⟨(R (R (R Z747 u13 13) u16 16) u31 31),Z4242,(R Z7839 u64 64),(R (R (R Z747 u13 13) u16 16) u31 31)⟩,⟨(R Z1735 u38 38),Z5228,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u113 Z2556 113),Z5847,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3307,(R (R (R Z6767 u24 24) u68 68) u75 75),Z3307,Z3307⟩⟩,⟨⟨(R (R Z1010 u24 24) u28 28),Z4451,(R (R Z1010 u24 24) u28 28),(R (R Z1010 u24 24) u28 28)⟩,⟨(R u102 Z1965 102),(R Z5368 u96 96),(R u102 Z1965 102),(R u102 Z1965 102)⟩,⟨(R u113 Z2720 113),(R Z6122 u24 24),(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3491,(R (R Z6975 u24 24) u108 108),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3739,(R Z7539 u108 108),(R u1 Z99 1)⟩,⟨Z1200,Z4681,Z1200,Z1200⟩,⟨Z2198,(R Z5535 u96 96),Z2198,Z2198⟩,⟨(R u113 Z2921 113),Z6438,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z347,Z3884,(R Z7678 u24 24),Z347⟩,⟨(R u92 (R u76 Z1453 76) 92),Z4848,(R u92 (R u76 Z1453 76) 92),(R u92 (R u76 Z1453 76) 92)⟩,⟨(R (R (R Z2458 u16 16) u46 46) u64 64),Z5689,(R (R (R Z2458 u16 16) u46 46) u64 64),(R (R (R Z2458 u16 16) u46 46) u64 64)⟩,⟨Z3050,(R Z6626 u64 64),Z3050,Z3050⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4298,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1788 u39 39),Z5252,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2603 113),(R (R Z5962 u68 68) u74 74),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3328,(R Z6815 u68 68),Z3328,Z3328⟩⟩,⟨⟨(R u29 Z1044 29),Z4501,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u103 Z2022 103),Z5411,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R Z2782 u126 126),(R Z6182 u74 74),(R Z2782 u126 126),(R Z2782 u126 126)⟩,⟨Z3524,(R Z7060 u75 75),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3783,(R Z7568 u24 24),(R Z163 u12 12)⟩,⟨(R Z1253 u96 96),Z4726,(R Z1253 u96 96),(R Z1253 u96 96)⟩,⟨Z2243,Z5571,Z2243,Z2243⟩,⟨Z2961,(R Z6476 u24 24),Z2961,Z2961⟩⟩,⟨⟨(R u80 Z399 80),Z4021,(R Z7758 u64 64),(R u80 Z399 80)⟩,⟨(R u93 Z1493 93),Z4886,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2507 113),(R Z5734 u96 96),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R u92 Z3085 92),Z6660,(R u92 Z3085 92),(R u92 Z3085 92)⟩⟩,⟨⟨Z930,Z4344,Z930,Z930⟩,⟨Z1822,Z5292,Z1822,Z1822⟩,⟨Z2648,(R (R Z6002 u68 68) u108 108),Z2648,Z2648⟩,⟨Z3375,(R Z6842 u68 68),Z3375,Z3375⟩⟩,⟨⟨Z1114,(R Z4537 u96 96),Z1114,Z1114⟩,⟨(R u103 (R u102 Z2057 102) 103),Z5438,(R u103 (R u102 Z2057 102) 103),(R u103 (R u102 Z2057 102) 103)⟩,⟨Z2820,(R Z6242 u75 75),Z2820,Z2820⟩,⟨Z3591,Z7146,Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3645,(R (R Z7335 u24 24) u75 75),(R u65 Z24 65)⟩,⟨Z1144,Z4576,Z1144,Z1144⟩,⟨(R u109 Z2115 109),Z5470,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R (R Z2866 u24 24) u64 64),Z6370,(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨(R Z270 u38 38),Z3830,(R (R Z7645 u24 24) u108 108),(R Z270 u38 38)⟩,⟨(R (R Z1329 u28 28) u30 30),(R Z4802 u96 96),(R (R Z1329 u28 28) u30 30),(R (R Z1329 u28 28) u30 30)⟩,⟨(R u109 Z2317 109),Z5612,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3005,Z6558,Z3005,Z3005⟩⟩,⟨⟨(R Z534 u12 12),Z4214,(R Z7811 u64 64),(R Z534 u12 12)⟩,⟨(R (R (R (R (R Z1631 u16 16) u24 24) u28 28) u31 31) u64 64),Z5210,(R (R (R (R (R Z1631 u16 16) u24 24) u28 28) u31 31) u64 64),(R (R (R (R (R Z1631 u16 16) u24 24) u28 28) u31 31) u64 64)⟩,⟨(R u49 Z2529 49),Z5780,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3242,(R Z6708 u64 64),Z3242,Z3242⟩⟩,⟨⟨Z979,Z4429,Z979,Z979⟩,⟨Z1847,Z5340,Z1847,Z1847⟩,⟨Z2676,Z6068,Z2676,Z2676⟩,⟨Z3454,(R (R Z6882 u64 64) u68 68),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3715,(R Z7502 u24 24),(R u1 Z43 1)⟩,⟨Z1181,Z4661,Z1181,Z1181⟩,⟨Z2179,Z5507,Z2179,Z2179⟩,⟨Z2884,Z6410,Z2884,Z2884⟩⟩,⟨⟨(R Z322 u39 39),Z3866,(R Z7663 u24 24),(R Z322 u39 39)⟩,⟨(R u92 Z1388 92),Z4831,(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨(R u45 Z2398 45),Z5651,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3033,Z6592,Z3033,Z3033⟩⟩,⟨⟨(R u80 (R u76 Z808 76) 80),Z4254,Z7846,(R u80 (R u76 Z808 76) 80)⟩,⟨(R u102 Z1750 102),Z5232,(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨Z2575,Z5854,Z2575,Z2575⟩,⟨(R (R Z3314 u96 96) u126 126),(R Z6796 u68 68),(R (R Z3314 u96 96) u126 126),(R (R Z3314 u96 96) u126 126)⟩⟩,⟨⟨(R (R Z1015 u24 24) u28 28),Z4465,(R (R Z1015 u24 24) u28 28),(R (R Z1015 u24 24) u28 28)⟩,⟨(R u102 Z1969 102),Z5376,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u62 Z2743 62),(R Z6142 u108 108),(R u62 Z2743 62),(R u62 Z2743 62)⟩,⟨Z3498,(R Z6980 u24 24),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3759,Z7543,(R u1 Z103 1)⟩,⟨Z1233,Z4689,Z1233,Z1233⟩,⟨Z2209,(R Z5539 u96 96),Z2209,Z2209⟩,⟨(R u113 Z2939 113),(R Z6448 u64 64),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z360,Z3947,(R (R Z7684 u24 24) u64 64),Z360⟩,⟨(R (R u92 Z1461 92) u96 96),(R Z4854 u96 96),(R (R u92 Z1461 92) u96 96),(R (R u92 Z1461 92) u96 96)⟩,⟨(R u80 Z2471 80),Z5698,(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨Z3055,(R Z6634 u108 108),Z3055,Z3055⟩⟩,⟨⟨Z901,Z4310,Z901,Z901⟩,⟨(R u103 Z1797 103),(R Z5261 u96 96),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u113 Z2613 113),(R Z5974 u68 68),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3337,(R (R Z6820 u24 24) u68 68),Z3337,Z3337⟩⟩,⟨⟨(R u29 Z1057 29),(R Z4514 u96 96),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R u103 (R Z2027 u101 101) 103),(R Z5420 u96 96),(R u103 (R Z2027 u101 101) 103),(R u103 (R Z2027 u101 101) 103)⟩,⟨Z2792,(R Z6194 u74 74),Z2792,Z2792⟩,⟨Z3531,(R Z7066 u75 75),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R Z167 u12 12),Z3799,(R Z7572 u24 24),(R Z167 u12 12)⟩,⟨(R u29 Z1261 29),(R Z4773 u96 96),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z2248,Z5576,Z2248,Z2248⟩,⟨Z2970,(R Z6484 u24 24),Z2970,Z2970⟩⟩,⟨⟨(R u1 Z414 1),Z4026,(R Z7775 u64 64),(R u1 Z414 1)⟩,⟨(R u93 Z1497 93),Z4891,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2511 113),(R Z5739 u96 96),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨(R u92 Z3093 92),Z6668,(R u92 Z3093 92),(R u92 Z3093 92)⟩⟩,⟨⟨Z934,Z4350,Z934,Z934⟩,⟨Z1826,Z5297,Z1826,Z1826⟩,⟨Z2652,(R Z6010 u68 68),Z2652,Z2652⟩,⟨Z3386,(R Z6850 u68 68),Z3386,Z3386⟩⟩,⟨⟨Z1122,(R Z4542 u96 96),Z1122,Z1122⟩,⟨(R u103 Z2061 103),(R Z5443 u96 96),(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨(R u103 Z2827 103),(R Z6256 u75 75),(R u103 Z2827 103),(R u103 Z2827 103)⟩,⟨Z3613,(R Z7171 u64 64),Z3613,Z3613⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3618,(R (R (R Z7237 u24 24) u64 64) u74 74),(R u1 Z4 1)⟩,⟨Z1132,Z4561,Z1132,Z1132⟩,⟨(R u103 Z2066 103),(R Z5454 u96 96),(R u103 Z2066 103),(R u103 Z2066 103)⟩,⟨(R u103 Z2832 103),(R Z6276 u75 75),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R u1 Z207 1),Z3814,Z7609,(R u1 Z207 1)⟩,⟨(R u93 Z1286 93),Z4781,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2259,Z5583,Z2259,Z2259⟩,⟨Z2992,Z6534,Z2992,Z2992⟩⟩,⟨⟨(R u14 Z466 14),Z4033,(R Z7795 u64 64),(R u14 Z466 14)⟩,⟨(R u93 Z1590 93),Z4898,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2517 113),(R Z5746 u96 96),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6680,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z944,Z4374,Z944,Z944⟩,⟨Z1831,Z5303,Z1831,Z1831⟩,⟨Z2662,(R Z6022 u68 68),Z2662,Z2662⟩,⟨Z3412,(R Z6861 u68 68),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3654,(R Z7362 u75 75),(R u65 Z29 65)⟩,⟨Z1160,Z4587,Z1160,Z1160⟩,⟨Z2133,Z5491,Z2133,Z2133⟩,⟨Z2871,Z6382,Z2871,Z2871⟩⟩,⟨⟨(R u102 Z286 102),Z3852,(R (R Z7651 u24 24) u64 64),(R u102 Z286 102)⟩,⟨(R u92 Z1346 92),Z4813,(R u92 Z1346 92),(R u92 Z1346 92)⟩,⟨(R u109 Z2324 109),Z5633,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3016,(R Z6568 u64 64),Z3016,Z3016⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4227,(R (R Z7822 u64 64) u108 108),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5217,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2549 113),Z5838,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3259,(R Z6729 u68 68),Z3259,Z3259⟩⟩,⟨⟨Z986,Z4443,Z986,Z986⟩,⟨(R (R Z1868 u68 68) u108 108),(R Z5352 u96 96),(R (R Z1868 u68 68) u108 108),(R (R Z1868 u68 68) u108 108)⟩,⟨Z2681,Z6086,Z2681,Z2681⟩,⟨Z3462,(R Z6947 u24 24),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3725,(R Z7507 u24 24),(R u65 Z71 65)⟩,⟨Z1190,Z4671,Z1190,Z1190⟩,⟨(R Z2187 u74 74),Z5518,(R Z2187 u74 74),(R Z2187 u74 74)⟩,⟨Z2889,(R Z6424 u108 108),Z2889,Z2889⟩⟩,⟨⟨(R u103 Z335 103),Z3876,(R (R Z7669 u24 24) u108 108),(R u103 Z335 103)⟩,⟨(R Z1412 u75 75),Z4837,(R Z1412 u75 75),(R Z1412 u75 75)⟩,⟨(R u109 Z2420 109),(R Z5659 u96 96),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3042,(R Z6604 u108 108),Z3042,Z3042⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4274,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u102 Z1756 102),Z5241,(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u49 Z2586 49),Z5863,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3319,(R (R Z6805 u64 64) u68 68),Z3319,Z3319⟩⟩,⟨⟨(R u92 Z1024 92),(R Z4471 u96 96),(R u92 Z1024 92),(R u92 Z1024 92)⟩,⟨(R u102 (R Z1975 u101 101) 102),Z5398,(R u102 (R Z1975 u101 101) 102),(R u102 (R Z1975 u101 101) 102)⟩,⟨(R u102 Z2763 102),Z6154,(R u102 Z2763 102),(R u102 Z2763 102)⟩,⟨Z3506,(R Z7030 u64 64),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3764,Z7554,(R u65 Z130 65)⟩,⟨Z1243,Z4697,Z1243,Z1243⟩,⟨Z2229,Z5547,Z2229,Z2229⟩,⟨Z2950,(R Z6462 u24 24),Z2950,Z2950⟩⟩,⟨⟨Z382,Z3997,(R Z7740 u64 64),Z382⟩,⟨(R u93 Z1486 93),Z4862,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u49 Z2490 49),(R Z5711 u96 96),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R (R Z3075 u28 28) u64 64),(R Z6644 u108 108),(R (R Z3075 u28 28) u64 64),(R (R Z3075 u28 28) u64 64)⟩⟩,⟨⟨Z908,Z4322,Z908,Z908⟩,⟨(R u103 Z1809 103),(R Z5267 u96 96),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨Z2628,(R (R Z5984 u24 24) u68 68),Z2628,Z2628⟩,⟨Z3352,(R (R Z6825 u24 24) u68 68),Z3352,Z3352⟩⟩,⟨⟨(R u93 Z1082 93),(R Z4529 u96 96),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z2049,Z5427,Z2049,Z2049⟩,⟨(R Z2808 u39 39),(R Z6216 u74 74),(R Z2808 u39 39),(R Z2808 u39 39)⟩,⟨Z3564,(R Z7108 u24 24),Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3633,(R Z7312 u75 75),(R u1 Z12 1)⟩,⟨Z1136,Z4566,Z1136,Z1136⟩,⟨(R u102 Z2072 102),(R Z5460 u96 96),(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨Z2841,Z6350,Z2841,Z2841⟩⟩,⟨⟨(R Z244 u101 101),Z3821,Z7621,(R Z244 u101 101)⟩,⟨(R u93 Z1299 93),Z4789,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R Z2267 u12 12),(R Z5601 u96 96),(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨Z2996,(R Z6542 u108 108),Z2996,Z2996⟩⟩,⟨⟨(R Z483 u12 12),Z4046,(R Z7801 u108 108),(R Z483 u12 12)⟩,⟨(R u93 Z1594 93),Z5198,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨Z2522,Z5769,Z2522,Z2522⟩,⟨(R (R u62 (R (R (R Z3182 u30 30) u46 46) u61 61) 62) u64 64),(R Z6688 u64 64),(R (R u62 (R (R (R Z3182 u30 30) u46 46) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3182 u30 30) u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨Z955,Z4405,Z955,Z955⟩,⟨Z1835,Z5309,Z1835,Z1835⟩,⟨Z2669,Z6030,Z2669,Z2669⟩,⟨Z3422,(R (R Z6867 u68 68) u108 108),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3665,(R (R Z7397 u64 64) u75 75),(R u1 Z36 1)⟩,⟨(R (R Z1170 u24 24) u31 31),Z4651,(R (R Z1170 u24 24) u31 31),(R (R Z1170 u24 24) u31 31)⟩,⟨Z2150,Z5496,Z2150,Z2150⟩,⟨Z2876,Z6392,Z2876,Z2876⟩⟩,⟨⟨Z300,Z3857,(R Z7655 u24 24),Z300⟩,⟨Z1374,Z4821,Z1374,Z1374⟩,⟨(R u109 (R u102 Z2360 102) 109),Z5638,(R u109 (R u102 Z2360 102) 109),(R u109 (R u102 Z2360 102) 109)⟩,⟨Z3020,(R Z6576 u108 108),Z3020,Z3020⟩⟩,⟨⟨Z724,Z4235,(R (R Z7832 u64 64) u108 108),Z724⟩,⟨Z1732,Z5222,Z1732,Z1732⟩,⟨(R u113 Z2553 113),Z5843,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3295,(R (R Z6751 u68 68) u74 74),Z3295,Z3295⟩⟩,⟨⟨Z993,Z4447,Z993,Z993⟩,⟨(R u102 Z1962 102),(R Z5363 u96 96),(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨(R u49 Z2693 49),Z6114,(R u49 Z2693 49),(R u49 Z2693 49)⟩,⟨Z3467,(R Z6970 u64 64),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3732,(R (R Z7511 u24 24) u64 64),(R u1 Z90 1)⟩,⟨Z1197,Z4676,Z1197,Z1197⟩,⟨Z2193,Z5527,Z2193,Z2193⟩,⟨Z2893,Z6432,Z2893,Z2893⟩⟩,⟨⟨(R u103 Z344 103),Z3880,(R Z7673 u24 24),(R u103 Z344 103)⟩,⟨(R u92 (R u76 Z1447 76) 92),Z4844,(R u92 (R u76 Z1447 76) 92),(R u92 (R u76 Z1447 76) 92)⟩,⟨(R u109 Z2424 109),Z5667,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3047,Z6612,Z3047,Z3047⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4290,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1785,Z5246,Z1785,Z1785⟩,⟨(R u49 Z2590 49),(R Z5954 u68 68),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3325,(R Z6810 u68 68),Z3325,Z3325⟩⟩,⟨⟨(R u92 Z1033 92),Z4493,(R u92 Z1033 92),(R u92 Z1033 92)⟩,⟨(R u103 Z2013 103),Z5405,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨Z2773,Z6164,Z2773,Z2773⟩,⟨Z3514,(R (R Z7056 u24 24) u75 75),Z3514,Z3514⟩⟩⟩,⟨⟨⟨Z153,Z3771,(R Z7560 u64 64),Z153⟩,⟨Z1250,Z4707,Z1250,Z1250⟩,⟨(R (R Z2238 u75 75) u108 108),Z5567,(R (R Z2238 u75 75) u108 108),(R (R Z2238 u75 75) u108 108)⟩,⟨(R u62 Z2957 62),(R Z6470 u24 24),(R u62 Z2957 62),(R u62 Z2957 62)⟩⟩,⟨⟨Z389,(R Z4007 u96 96),(R Z7747 u64 64),Z389⟩,⟨(R u93 Z1490 93),Z4883,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u49 Z2502 49),(R Z5716 u96 96),(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3080,Z6654,Z3080,Z3080⟩⟩,⟨⟨Z925,Z4329,Z925,Z925⟩,⟨Z1819,Z5273,Z1819,Z1819⟩,⟨Z2645,(R Z5996 u68 68),Z2645,Z2645⟩,⟨Z3359,(R Z6839 u68 68),Z3359,Z3359⟩⟩,⟨⟨Z1095,(R Z4534 u96 96),Z1095,Z1095⟩,⟨(R (R Z2053 u38 38) u39 39),Z5433,(R (R Z2053 u38 38) u39 39),(R (R Z2053 u38 38) u39 39)⟩,⟨(R u103 Z2816 103),(R Z6226 u74 74),(R u103 Z2816 103),(R u103 Z2816 103)⟩,⟨Z3575,(R Z7115 u24 24),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3641,(R Z7326 u75 75),(R u65 Z21 65)⟩,⟨Z1140,Z4572,Z1140,Z1140⟩,⟨Z2083,Z5467,Z2083,Z2083⟩,⟨(R (R Z2862 u24 24) u64 64),Z6362,(R (R Z2862 u24 24) u64 64),(R (R Z2862 u24 24) u64 64)⟩⟩,⟨⟨(R u14 Z258 14),Z3826,(R Z7632 u64 64),(R u14 Z258 14)⟩,⟨Z1316,Z4798,Z1316,Z1316⟩,⟨(R u109 Z2313 109),(R Z5605 u96 96),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3000,Z6552,Z3000,Z3000⟩⟩,⟨⟨Z531,Z4203,(R Z7807 u64 64),Z531⟩,⟨(R (R (R (R (R Z1628 u24 24) u28 28) u30 30) u31 31) u64 64),Z5205,(R (R (R (R (R Z1628 u24 24) u28 28) u30 30) u31 31) u64 64),(R (R (R (R (R Z1628 u24 24) u28 28) u30 30) u31 31) u64 64)⟩,⟨(R u49 Z2526 49),Z5775,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨(R (R (R Z3233 u31 31) u61 61) u64 64),Z6696,(R (R (R Z3233 u31 31) u61 61) u64 64),(R (R (R Z3233 u31 31) u61 61) u64 64)⟩⟩,⟨⟨Z967,(R Z4426 u96 96),Z967,Z967⟩,⟨Z1839,(R Z5329 u96 96),Z1839,Z1839⟩,⟨Z2673,(R Z6054 u24 24),Z2673,Z2673⟩,⟨Z3430,(R (R Z6873 u64 64) u68 68),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3691,Z7495,(R u1 Z40 1)⟩,⟨Z1175,Z4656,Z1175,Z1175⟩,⟨(R Z2157 u46 46),Z5502,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨Z2881,(R Z6400 u64 64),Z2881,Z2881⟩⟩,⟨⟨Z308,Z3861,(R (R Z7660 u24 24) u108 108),Z308⟩,⟨(R (R Z1381 u28 28) u31 31),Z4826,(R (R Z1381 u28 28) u31 31),(R (R Z1381 u28 28) u31 31)⟩,⟨(R u45 Z2386 45),Z5644,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3030,Z6584,Z3030,Z3030⟩⟩,⟨⟨(R (R (R Z748 u13 13) u16 16) u31 31),Z4243,(R Z7841 u64 64),(R (R (R Z748 u13 13) u16 16) u31 31)⟩,⟨Z1736,Z5229,Z1736,Z1736⟩,⟨(R u113 Z2557 113),Z5849,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨(R Z3311 u126 126),(R (R Z6770 u68 68) u75 75),(R Z3311 u126 126),(R Z3311 u126 126)⟩⟩,⟨⟨(R (R Z1011 u24 24) u28 28),Z4452,(R (R Z1011 u24 24) u28 28),(R (R Z1011 u24 24) u28 28)⟩,⟨(R u102 Z1966 102),(R Z5370 u96 96),(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨(R Z2731 u101 101),(R Z6124 u24 24),(R Z2731 u101 101),(R Z2731 u101 101)⟩,⟨Z3493,(R Z6976 u24 24),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3741,Z7540,(R u1 Z100 1)⟩,⟨Z1228,Z4682,Z1228,Z1228⟩,⟨Z2199,(R Z5536 u96 96),Z2199,Z2199⟩,⟨(R u113 Z2927 113),Z6440,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z353,Z3885,(R Z7680 u24 24),Z353⟩,⟨(R u92 Z1454 92),(R Z4849 u96 96),(R u92 Z1454 92),(R u92 Z1454 92)⟩,⟨(R (R (R Z2459 u16 16) u46 46) u64 64),Z5693,(R (R (R Z2459 u16 16) u46 46) u64 64),(R (R (R Z2459 u16 16) u46 46) u64 64)⟩,⟨Z3051,(R Z6628 u64 64),Z3051,Z3051⟩⟩,⟨⟨Z883,Z4299,Z883,Z883⟩,⟨Z1789,Z5253,Z1789,Z1789⟩,⟨(R u113 Z2604 113),(R (R Z5964 u68 68) u74 74),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3331,(R Z6816 u68 68),Z3331,Z3331⟩⟩,⟨⟨(R u29 Z1050 29),Z4503,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨(R u103 (R Z2024 u101 101) 103),Z5412,(R u103 (R Z2024 u101 101) 103),(R u103 (R Z2024 u101 101) 103)⟩,⟨Z2787,(R Z6184 u74 74),Z2787,Z2787⟩,⟨Z3525,(R (R Z7061 u75 75) u108 108),Z3525,Z3525⟩⟩⟩,⟨⟨⟨Z164,Z3793,(R Z7569 u24 24),Z164⟩,⟨Z1254,Z4727,Z1254,Z1254⟩,⟨Z2244,Z5572,Z2244,Z2244⟩,⟨Z2962,(R Z6478 u24 24),Z2962,Z2962⟩⟩,⟨⟨(R Z402 u68 68),Z4022,Z7761,(R Z402 u68 68)⟩,⟨(R u93 Z1494 93),Z4888,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u113 Z2508 113),(R Z5735 u96 96),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R u92 Z3087 92),Z6662,(R u92 Z3087 92),(R u92 Z3087 92)⟩⟩,⟨⟨Z931,Z4345,Z931,Z931⟩,⟨Z1823,Z5293,Z1823,Z1823⟩,⟨Z2649,(R (R Z6004 u68 68) u108 108),Z2649,Z2649⟩,⟨Z3382,(R (R Z6847 u64 64) u68 68),Z3382,Z3382⟩⟩,⟨⟨(R (R Z1116 u24 24) u30 30),(R Z4538 u96 96),(R (R Z1116 u24 24) u30 30),(R (R Z1116 u24 24) u30 30)⟩,⟨(R u103 (R u102 Z2058 102) 103),Z5439,(R u103 (R u102 Z2058 102) 103),(R u103 (R u102 Z2058 102) 103)⟩,⟨(R u103 Z2821 103),(R Z6244 u75 75),(R u103 Z2821 103),(R u103 Z2821 103)⟩,⟨Z3594,(R Z7151 u64 64),Z3594,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3647,(R (R (R Z7336 u24 24) u75 75) u108 108),(R u65 Z25 65)⟩,⟨Z1145,Z4577,Z1145,Z1145⟩,⟨(R u109 Z2116 109),Z5472,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2867,Z6372,Z2867,Z2867⟩⟩,⟨⟨Z276,Z3845,(R Z7647 u24 24),Z276⟩,⟨(R (R Z1330 u28 28) u30 30),Z4806,(R (R Z1330 u28 28) u30 30),(R (R Z1330 u28 28) u30 30)⟩,⟨(R u109 Z2318 109),Z5613,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3006,Z6560,Z3006,Z3006⟩⟩,⟨⟨(R Z535 u12 12),Z4215,(R Z7814 u64 64),(R Z535 u12 12)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5211 u96 96),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2530 49),Z5782,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3244,(R Z6712 u64 64),Z3244,Z3244⟩⟩,⟨⟨Z980,Z4430,Z980,Z980⟩,⟨Z1850,(R Z5341 u96 96),Z1850,Z1850⟩,⟨Z2677,Z6070,Z2677,Z2677⟩,⟨Z3455,(R Z6889 u24 24),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3716,(R Z7503 u24 24),(R u1 Z44 1)⟩,⟨Z1182,Z4662,Z1182,Z1182⟩,⟨(R Z2183 u108 108),(R Z5510 u96 96),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z2885,Z6412,Z2885,Z2885⟩⟩,⟨⟨(R Z323 u39 39),Z3868,(R Z7664 u24 24),(R Z323 u39 39)⟩,⟨(R u92 Z1390 92),Z4832,(R u92 Z1390 92),(R u92 Z1390 92)⟩,⟨(R u109 Z2409 109),(R Z5653 u96 96),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3035,Z6596,Z3035,Z3035⟩⟩,⟨⟨(R u80 (R u76 Z810 76) 80),Z4258,(R Z7848 u64 64),(R u80 (R u76 Z810 76) 80)⟩,⟨(R u102 Z1751 102),Z5234,(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R u49 Z2576 49),Z5856,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨(R Z3315 u96 96),(R Z6797 u68 68),(R Z3315 u96 96),(R Z3315 u96 96)⟩⟩,⟨⟨Z1016,Z4466,Z1016,Z1016⟩,⟨(R u102 (R Z1971 u101 101) 102),Z5377,(R u102 (R Z1971 u101 101) 102),(R u102 (R Z1971 u101 101) 102)⟩,⟨(R u62 Z2745 62),Z6146,(R u62 Z2745 62),(R u62 Z2745 62)⟩,⟨Z3500,(R (R Z6981 u24 24) u64 64),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3760,Z7544,(R u1 Z104 1)⟩,⟨Z1234,Z4691,Z1234,Z1234⟩,⟨Z2210,(R Z5541 u96 96),Z2210,Z2210⟩,⟨Z2942,(R Z6454 u24 24),Z2942,Z2942⟩⟩,⟨⟨Z366,Z3955,(R (R Z7686 u24 24) u64 64),Z366⟩,⟨(R u29 Z1477 29),(R Z4855 u96 96),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u80 Z2476 80),Z5699,(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3060,(R Z6636 u108 108),Z3060,Z3060⟩⟩,⟨⟨Z902,Z4311,Z902,Z902⟩,⟨(R u103 Z1798 103),(R Z5262 u96 96),(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u113 Z2614 113),(R Z5976 u68 68),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3339,(R (R Z6821 u24 24) u68 68),Z3339,Z3339⟩⟩,⟨⟨Z1065,(R Z4515 u96 96),Z1065,Z1065⟩,⟨(R u103 (R Z2029 u101 101) 103),Z5421,(R u103 (R Z2029 u101 101) 103),(R u103 (R Z2029 u101 101) 103)⟩,⟨Z2794,(R Z6200 u74 74),Z2794,Z2794⟩,⟨Z3536,(R Z7083 u24 24),Z3536,Z3536⟩⟩⟩,⟨⟨⟨Z194,Z3800,(R Z7575 u24 24),Z194⟩,⟨(R u29 Z1266 29),Z4774,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z2250,Z5577,Z2250,Z2250⟩,⟨Z2975,(R Z6486 u24 24),Z2975,Z2975⟩⟩,⟨⟨(R u1 Z420 1),Z4027,(R Z7776 u108 108),(R u1 Z420 1)⟩,⟨(R u93 Z1498 93),Z4893,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u113 Z2512 113),(R Z5740 u96 96),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨(R u92 Z3096 92),(R Z6670 u64 64),(R u92 Z3096 92),(R u92 Z3096 92)⟩⟩,⟨⟨Z936,Z4352,Z936,Z936⟩,⟨Z1827,Z5298,Z1827,Z1827⟩,⟨Z2653,(R Z6012 u68 68),Z2653,Z2653⟩,⟨Z3390,(R (R Z6855 u64 64) u68 68),Z3390,Z3390⟩⟩,⟨⟨Z1124,(R Z4543 u96 96),Z1124,Z1124⟩,⟨(R u103 Z2062 103),Z5447,(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨Z2828,(R (R Z6266 u75 75) u108 108),Z2828,Z2828⟩,⟨Z3614,(R (R Z7203 u24 24) u74 74),Z3614,Z3614⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3619,(R (R Z7271 u64 64) u74 74),(R u1 Z5 1)⟩,⟨Z1133,Z4562,Z1133,Z1133⟩,⟨(R u102 Z2067 102),(R Z5457 u96 96),(R u102 Z2067 102),(R u102 Z2067 102)⟩,⟨(R u103 Z2833 103),(R Z6282 u75 75),(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨(R u65 Z221 65),Z3816,(R Z7611 u64 64),(R u65 Z221 65)⟩,⟨(R u93 Z1287 93),Z4783,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R Z2264 u12 12),Z5585,(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨(R Z2993 u126 126),Z6536,(R Z2993 u126 126),(R Z2993 u126 126)⟩⟩,⟨⟨(R u14 Z476 14),Z4035,(R Z7796 u64 64),(R u14 Z476 14)⟩,⟨(R u93 Z1591 93),Z4900,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2518 113),(R Z5747 u96 96),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨(R (R u62 (R (R Z3179 u46 46) u61 61) 62) u64 64),Z6682,(R (R u62 (R (R Z3179 u46 46) u61 61) 62) u64 64),(R (R u62 (R (R Z3179 u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨Z945,(R Z4378 u96 96),Z945,Z945⟩,⟨Z1832,Z5304,Z1832,Z1832⟩,⟨Z2665,(R Z6024 u68 68),Z2665,Z2665⟩,⟨Z3413,(R (R Z6862 u64 64) u68 68),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3656,(R (R Z7369 u64 64) u75 75),(R u65 Z30 65)⟩,⟨Z1161,Z4588,Z1161,Z1161⟩,⟨Z2136,Z5493,Z2136,Z2136⟩,⟨Z2872,Z6384,Z2872,Z2872⟩⟩,⟨⟨(R u102 Z289 102),Z3854,(R Z7652 u24 24),(R u102 Z289 102)⟩,⟨(R u92 Z1348 92),(R Z4815 u96 96),(R u92 Z1348 92),(R u92 Z1348 92)⟩,⟨(R u109 (R Z2328 u101 101) 109),Z5634,(R u109 (R Z2328 u101 101) 109),(R u109 (R Z2328 u101 101) 109)⟩,⟨Z3017,Z6570,Z3017,Z3017⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4231,(R Z7824 u108 108),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5218,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2550 113),Z5839,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3260,(R (R Z6730 u64 64) u68 68),Z3260,Z3260⟩⟩,⟨⟨Z988,Z4444,Z988,Z988⟩,⟨(R (R Z1869 u68 68) u108 108),Z5358,(R (R Z1869 u68 68) u108 108),(R (R Z1869 u68 68) u108 108)⟩,⟨(R u49 Z2682 49),Z6090,(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3463,Z6951,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u74 74),Z3726,(R Z7508 u24 24),(R (R Z87 u68 68) u74 74)⟩,⟨Z1193,Z4672,Z1193,Z1193⟩,⟨(R (R Z2188 u74 74) u108 108),Z5520,(R (R Z2188 u74 74) u108 108),(R (R Z2188 u74 74) u108 108)⟩,⟨Z2890,Z6426,Z2890,Z2890⟩⟩,⟨⟨(R u103 Z336 103),Z3877,(R (R Z7670 u24 24) u108 108),(R u103 Z336 103)⟩,⟨(R u92 Z1441 92),(R Z4838 u96 96),(R u92 Z1441 92),(R u92 Z1441 92)⟩,⟨(R u109 Z2421 109),(R Z5660 u96 96),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3043,Z6606,Z3043,Z3043⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4275,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u102 Z1757 102),Z5242,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R u49 Z2587 49),Z5865,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3320,(R (R Z6806 u24 24) u68 68),Z3320,Z3320⟩⟩,⟨⟨(R u92 Z1026 92),Z4486,(R u92 Z1026 92),(R u92 Z1026 92)⟩,⟨(R u103 Z2008 103),Z5399,(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨Z2764,Z6156,Z2764,Z2764⟩,⟨Z3508,(R Z7035 u64 64),Z3508,Z3508⟩⟩⟩,⟨⟨⟨Z147,Z3765,Z7555,Z147⟩,⟨Z1246,Z4698,Z1246,Z1246⟩,⟨Z2232,Z5548,Z2232,Z2232⟩,⟨(R u62 Z2952 62),(R Z6464 u24 24),(R u62 Z2952 62),(R u62 Z2952 62)⟩⟩,⟨⟨Z383,Z3998,(R Z7741 u108 108),Z383⟩,⟨(R u93 Z1487 93),Z4863,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u49 Z2492 49),(R Z5712 u96 96),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨(R (R Z3077 u28 28) u64 64),(R Z6648 u108 108),(R (R Z3077 u28 28) u64 64),(R (R Z3077 u28 28) u64 64)⟩⟩,⟨⟨Z920,(R Z4325 u96 96),Z920,Z920⟩,⟨(R u103 Z1810 103),Z5270,(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨Z2640,(R Z5990 u68 68),Z2640,Z2640⟩,⟨Z3353,(R (R Z6826 u24 24) u68 68),Z3353,Z3353⟩⟩,⟨⟨(R u93 Z1083 93),(R Z4530 u96 96),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z2050,Z5428,Z2050,Z2050⟩,⟨Z2809,(R Z6218 u74 74),Z2809,Z2809⟩,⟨Z3566,(R Z7110 u24 24),Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3635,(R Z7314 u75 75),(R u1 Z18 1)⟩,⟨Z1137,Z4567,Z1137,Z1137⟩,⟨Z2073,(R Z5461 u96 96),Z2073,Z2073⟩,⟨Z2843,Z6352,Z2843,Z2843⟩⟩,⟨⟨Z247,Z3823,(R Z7622 u64 64),Z247⟩,⟨Z1304,Z4792,Z1304,Z1304⟩,⟨(R Z2268 u12 12),(R Z5602 u96 96),(R Z2268 u12 12),(R Z2268 u12 12)⟩,⟨(R Z2997 u126 126),(R Z6544 u108 108),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨Z524,Z4190,(R (R Z7802 u64 64) u108 108),Z524⟩,⟨(R u93 Z1595 93),Z5201,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u49 Z2523 49),Z5770,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨(R u62 (R (R (R Z3183 u30 30) u46 46) u61 61) 62),Z6690,(R u62 (R (R (R Z3183 u30 30) u46 46) u61 61) 62),(R u62 (R (R (R Z3183 u30 30) u46 46) u61 61) 62)⟩⟩,⟨⟨Z959,Z4409,Z959,Z959⟩,⟨Z1836,Z5311,Z1836,Z1836⟩,⟨Z2670,(R Z6034 u74 74),Z2670,Z2670⟩,⟨Z3424,(R (R (R Z6868 u64 64) u68 68) u108 108),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3668,(R Z7489 u24 24),(R u1 Z37 1)⟩,⟨(R (R Z1172 u24 24) u31 31),Z4652,(R (R Z1172 u24 24) u31 31),(R (R Z1172 u24 24) u31 31)⟩,⟨Z2151,Z5498,Z2151,Z2151⟩,⟨Z2877,Z6394,Z2877,Z2877⟩⟩,⟨⟨Z302,Z3858,(R Z7656 u24 24),Z302⟩,⟨Z1375,Z4822,Z1375,Z1375⟩,⟨Z2382,Z5639,Z2382,Z2382⟩,⟨Z3023,Z6578,Z3023,Z3023⟩⟩,⟨⟨Z742,Z4239,Z7834,Z742⟩,⟨(R Z1733 u38 38),(R Z5224 u96 96),(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R u113 Z2554 113),Z5844,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3296,(R (R (R Z6752 u24 24) u68 68) u74 74),Z3296,Z3296⟩⟩,⟨⟨Z999,Z4449,Z999,Z999⟩,⟨(R u102 Z1963 102),(R Z5366 u96 96),(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R u113 Z2708 113),Z6118,(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3488,(R Z6973 u24 24),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3733,Z7523,(R u1 Z91 1)⟩,⟨Z1198,Z4677,Z1198,Z1198⟩,⟨Z2196,Z5528,Z2196,Z2196⟩,⟨(R u49 Z2895 49),Z6434,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u103 Z345 103),Z3881,(R Z7674 u24 24),(R u103 Z345 103)⟩,⟨(R u92 Z1448 92),Z4845,(R u92 Z1448 92),(R u92 Z1448 92)⟩,⟨Z2435,Z5687,Z2435,Z2435⟩,⟨Z3048,Z6616,Z3048,Z3048⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4293,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1786 u39 39),(R Z5247 u96 96),(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u49 Z2591 49),(R Z5958 u68 68),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3326,(R (R Z6811 u68 68) u108 108),Z3326,Z3326⟩⟩,⟨⟨(R Z1038 u68 68),Z4494,(R Z1038 u68 68),(R Z1038 u68 68)⟩,⟨(R u103 Z2020 103),Z5408,(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨(R u102 Z2776 102),(R (R Z6170 u74 74) u75 75),(R u102 Z2776 102),(R u102 Z2776 102)⟩,⟨Z3517,(R Z7058 u75 75),Z3517,Z3517⟩⟩⟩,⟨⟨⟨Z160,Z3773,(R Z7563 u64 64),Z160⟩,⟨(R Z1251 u96 96),Z4710,(R Z1251 u96 96),(R Z1251 u96 96)⟩,⟨(R (R Z2239 u75 75) u108 108),Z5568,(R (R Z2239 u75 75) u108 108),(R (R Z2239 u75 75) u108 108)⟩,⟨(R u62 Z2958 62),(R Z6472 u24 24),(R u62 Z2958 62),(R u62 Z2958 62)⟩⟩,⟨⟨(R u80 Z393 80),Z4011,(R Z7748 u108 108),(R u80 Z393 80)⟩,⟨(R u93 Z1491 93),Z4884,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u49 Z2505 49),(R Z5732 u96 96),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R u92 Z3082 92),Z6656,(R u92 Z3082 92),(R u92 Z3082 92)⟩⟩,⟨⟨Z926,Z4341,Z926,Z926⟩,⟨Z1820,Z5274,Z1820,Z1820⟩,⟨Z2646,(R Z5998 u68 68),Z2646,Z2646⟩,⟨Z3372,(R Z6840 u68 68),Z3372,Z3372⟩⟩,⟨⟨Z1102,(R Z4535 u96 96),Z1102,Z1102⟩,⟨(R (R Z2054 u38 38) u39 39),Z5436,(R (R Z2054 u38 38) u39 39),(R (R Z2054 u38 38) u39 39)⟩,⟨Z2817,(R (R Z6232 u64 64) u74 74),Z2817,Z2817⟩,⟨Z3577,(R (R Z7117 u24 24) u64 64),Z3577,Z3577⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3642,(R (R Z7333 u24 24) u75 75),(R u65 Z22 65)⟩,⟨Z1142,Z4573,Z1142,Z1142⟩,⟨(R u45 Z2084 45),Z5468,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R (R Z2864 u24 24) u64 64),Z6366,(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨(R u14 Z261 14),Z3827,(R Z7643 u24 24),(R u14 Z261 14)⟩,⟨Z1317,Z4799,Z1317,Z1317⟩,⟨(R u109 Z2314 109),(R Z5607 u96 96),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3003,Z6554,Z3003,Z3003⟩⟩,⟨⟨Z532,(R Z4210 u96 96),Z7809,Z532⟩,⟨(R (R (R (R (R Z1629 u16 16) u28 28) u30 30) u31 31) u64 64),Z5208,(R (R (R (R (R Z1629 u16 16) u28 28) u30 30) u31 31) u64 64),(R (R (R (R (R Z1629 u16 16) u28 28) u30 30) u31 31) u64 64)⟩,⟨(R u49 Z2527 49),Z5778,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨(R (R (R Z3234 u31 31) u61 61) u64 64),(R Z6700 u64 64),(R (R (R Z3234 u31 31) u61 61) u64 64),(R (R (R Z3234 u31 31) u61 61) u64 64)⟩⟩,⟨⟨Z969,(R Z4427 u96 96),Z969,Z969⟩,⟨Z1843,Z5330,Z1843,Z1843⟩,⟨Z2674,(R Z6056 u24 24),Z2674,Z2674⟩,⟨Z3451,(R Z6876 u68 68),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3696,Z7498,(R u1 Z41 1)⟩,⟨Z1179,Z4657,Z1179,Z1179⟩,⟨(R Z2159 u46 46),Z5503,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨Z2882,(R Z6402 u24 24),Z2882,Z2882⟩⟩,⟨⟨Z314,Z3863,(R Z7661 u24 24),Z314⟩,⟨(R (R Z1382 u28 28) u31 31),(R Z4827 u96 96),(R (R Z1382 u28 28) u31 31),(R (R Z1382 u28 28) u31 31)⟩,⟨(R u45 Z2394 45),Z5646,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3031,Z6586,Z3031,Z3031⟩⟩,⟨⟨(R u80 Z758 80),Z4251,Z7844,(R u80 Z758 80)⟩,⟨(R Z1737 u38 38),Z5230,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u113 Z2558 113),Z5851,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨(R (R Z3312 u96 96) u126 126),(R (R Z6773 u68 68) u75 75),(R (R Z3312 u96 96) u126 126),(R (R Z3312 u96 96) u126 126)⟩⟩,⟨⟨(R Z1012 u24 24),Z4458,(R Z1012 u24 24),(R Z1012 u24 24)⟩,⟨(R u102 Z1967 102),(R Z5372 u96 96),(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨Z2734,Z6130,Z2734,Z2734⟩,⟨Z3495,(R Z6978 u24 24),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3756,Z7541,(R u1 Z101 1)⟩,⟨Z1230,Z4683,Z1230,Z1230⟩,⟨Z2205,(R Z5537 u96 96),Z2205,Z2205⟩,⟨(R u113 Z2933 113),Z6444,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z354,Z3886,(R (R Z7681 u24 24) u64 64),Z354⟩,⟨(R u92 (R u76 Z1455 76) 92),(R Z4852 u96 96),(R u92 (R u76 Z1455 76) 92),(R u92 (R u76 Z1455 76) 92)⟩,⟨(R (R (R Z2461 u16 16) u46 46) u64 64),Z5695,(R (R (R Z2461 u16 16) u46 46) u64 64),(R (R (R Z2461 u16 16) u46 46) u64 64)⟩,⟨Z3052,(R Z6630 u108 108),Z3052,Z3052⟩⟩,⟨⟨Z894,Z4301,Z894,Z894⟩,⟨(R Z1791 u39 39),Z5254,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u113 Z2605 113),(R (R Z5966 u68 68) u75 75),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3333,(R (R Z6817 u64 64) u68 68),Z3333,Z3333⟩⟩,⟨⟨(R u29 Z1051 29),Z4510,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨(R u103 (R Z2025 u101 101) 103),Z5414,(R u103 (R Z2025 u101 101) 103),(R u103 (R Z2025 u101 101) 103)⟩,⟨Z2789,(R (R Z6186 u24 24) u74 74),Z2789,Z2789⟩,⟨Z3527,(R Z7062 u75 75),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3794,(R Z7570 u24 24),(R Z165 u12 12)⟩,⟨(R u29 Z1255 29),Z4768,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2245,Z5573,Z2245,Z2245⟩,⟨(R u62 Z2964 62),(R Z6480 u24 24),(R u62 Z2964 62),(R u62 Z2964 62)⟩⟩,⟨⟨Z406,Z4024,(R Z7769 u108 108),Z406⟩,⟨(R u93 Z1495 93),Z4889,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2509 113),(R Z5737 u96 96),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3089,Z6664,Z3089,Z3089⟩⟩,⟨⟨Z932,Z4346,Z932,Z932⟩,⟨Z1824,Z5294,Z1824,Z1824⟩,⟨Z2650,(R Z6006 u68 68),Z2650,Z2650⟩,⟨Z3384,(R Z6848 u68 68),Z3384,Z3384⟩⟩,⟨⟨(R (R Z1117 u24 24) u30 30),(R Z4539 u96 96),(R (R Z1117 u24 24) u30 30),(R (R Z1117 u24 24) u30 30)⟩,⟨(R u103 (R u102 Z2059 102) 103),Z5440,(R u103 (R u102 Z2059 102) 103),(R u103 (R u102 Z2059 102) 103)⟩,⟨Z2822,(R (R Z6246 u24 24) u75 75),Z2822,Z2822⟩,⟨Z3595,(R Z7162 u64 64),Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3649,(R (R Z7337 u24 24) u75 75),(R u65 Z26 65)⟩,⟨Z1146,Z4578,Z1146,Z1146⟩,⟨(R u109 Z2121 109),Z5488,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2868,(R Z6374 u108 108),Z2868,Z2868⟩⟩,⟨⟨(R u102 Z277 102),Z3847,(R Z7648 u24 24),(R u102 Z277 102)⟩,⟨(R Z1332 u30 30),Z4807,(R Z1332 u30 30),(R Z1332 u30 30)⟩,⟨(R u109 Z2320 109),Z5614,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3009,Z6562,Z3009,Z3009⟩⟩,⟨⟨(R Z536 u12 12),Z4216,(R Z7816 u64 64),(R Z536 u12 12)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5212,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2531 49),Z5783,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3246,(R (R Z6715 u68 68) u75 75),Z3246,Z3246⟩⟩,⟨⟨Z983,Z4432,Z983,Z983⟩,⟨Z1856,Z5345,Z1856,Z1856⟩,⟨Z2678,(R Z6074 u108 108),Z2678,Z2678⟩,⟨Z3456,(R Z6900 u64 64),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3719,(R Z7504 u24 24),(R u1 Z45 1)⟩,⟨Z1183,Z4663,Z1183,Z1183⟩,⟨(R (R Z2184 u74 74) u108 108),Z5514,(R (R Z2184 u74 74) u108 108),(R (R Z2184 u74 74) u108 108)⟩,⟨Z2886,Z6416,Z2886,Z2886⟩⟩,⟨⟨(R u103 Z330 103),Z3873,(R Z7665 u24 24),(R u103 Z330 103)⟩,⟨(R u92 Z1391 92),Z4833,(R u92 Z1391 92),(R u92 Z1391 92)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R Z5656 u96 96),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3037,(R Z6598 u64 64),Z3037,Z3037⟩⟩,⟨⟨(R u80 (R u76 Z821 76) 80),Z4262,(R Z7852 u64 64),(R u80 (R u76 Z821 76) 80)⟩,⟨Z1753,(R Z5236 u96 96),Z1753,Z1753⟩,⟨(R u49 Z2577 49),Z5857,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨(R (R Z3316 u96 96) u126 126),(R Z6798 u68 68),(R (R Z3316 u96 96) u126 126),(R (R Z3316 u96 96) u126 126)⟩⟩,⟨⟨(R u92 Z1017 92),Z4467,(R u92 Z1017 92),(R u92 Z1017 92)⟩,⟨(R u102 (R Z1972 u101 101) 102),Z5378,(R u102 (R Z1972 u101 101) 102),(R u102 (R Z1972 u101 101) 102)⟩,⟨(R u62 Z2749 62),Z6148,(R u62 Z2749 62),(R u62 Z2749 62)⟩,⟨Z3501,(R Z7015 u64 64),Z3501,Z3501⟩⟩⟩,⟨⟨⟨Z113,Z3761,(R Z7545 u64 64),Z113⟩,⟨Z1237,Z4693,Z1237,Z1237⟩,⟨Z2211,Z5544,Z2211,Z2211⟩,⟨Z2946,(R Z6456 u24 24),Z2946,Z2946⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z3982,(R (R Z7687 u24 24) u64 64),(R (R Z377 u16 16) u24 24)⟩,⟨(R (R (R (R u29 (R Z1483 u13 13) 29) u30 30) u31 31) u61 61),(R Z4856 u96 96),(R (R (R (R u29 (R Z1483 u13 13) 29) u30 30) u31 31) u61 61),(R (R (R (R u29 (R Z1483 u13 13) 29) u30 30) u31 31) u61 61)⟩,⟨(R u80 Z2477 80),Z5701,(R u80 Z2477 80),(R u80 Z2477 80)⟩,⟨Z3066,(R Z6638 u108 108),Z3066,Z3066⟩⟩,⟨⟨Z904,Z4314,Z904,Z904⟩,⟨Z1799,(R Z5263 u96 96),Z1799,Z1799⟩,⟨(R u113 Z2615 113),(R Z5978 u68 68),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3341,(R (R (R Z6822 u24 24) u68 68) u108 108),Z3341,Z3341⟩⟩,⟨⟨(R u93 Z1070 93),(R Z4525 u96 96),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z2030,Z5424,Z2030,Z2030⟩,⟨Z2796,(R (R Z6206 u74 74) u108 108),Z2796,Z2796⟩,⟨Z3538,Z7087,Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3810,(R Z7576 u24 24),(R u1 Z195 1)⟩,⟨(R u29 Z1267 29),Z4777,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z2253,Z5578,Z2253,Z2253⟩,⟨Z2976,(R Z6488 u24 24),Z2976,Z2976⟩⟩,⟨⟨(R u65 Z452 65),Z4030,(R (R Z7781 u64 64) u108 108),(R u65 Z452 65)⟩,⟨(R u93 Z1499 93),Z4894,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u113 Z2513 113),(R Z5742 u96 96),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨(R Z3099 u108 108),(R Z6672 u64 64),(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨Z941,Z4358,Z941,Z941⟩,⟨Z1828,Z5299,Z1828,Z1828⟩,⟨Z2654,(R Z6014 u68 68),Z2654,Z2654⟩,⟨Z3393,(R (R Z6856 u68 68) u108 108),Z3393,Z3393⟩⟩,⟨⟨Z1127,(R Z4549 u96 96),Z1127,Z1127⟩,⟨(R u103 Z2063 103),Z5449,(R u103 Z2063 103),(R u103 Z2063 103)⟩,⟨(R u103 Z2829 103),(R Z6270 u75 75),(R u103 Z2829 103),(R u103 Z2829 103)⟩,⟨Z3615,(R Z7207 u74 74),Z3615,Z3615⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3620,(R Z7285 u74 74),(R u1 Z9 1)⟩,⟨Z1134,Z4563,Z1134,Z1134⟩,⟨(R u102 Z2068 102),(R Z5458 u96 96),(R u102 Z2068 102),(R u102 Z2068 102)⟩,⟨Z2835,(R Z6286 u75 75),Z2835,Z2835⟩⟩,⟨⟨(R u65 Z226 65),Z3818,(R Z7612 u108 108),(R u65 Z226 65)⟩,⟨(R u93 Z1292 93),Z4787,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R Z2265 u12 12),Z5593,(R Z2265 u12 12),(R Z2265 u12 12)⟩,⟨(R Z2994 u126 126),Z6538,(R Z2994 u126 126),(R Z2994 u126 126)⟩⟩,⟨⟨(R u14 Z477 14),Z4038,(R Z7797 u108 108),(R u14 Z477 14)⟩,⟨(R u93 Z1592 93),Z4902,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2519 113),(R Z5749 u96 96),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨(R (R u62 (R (R Z3180 u30 30) u61 61) 62) u64 64),Z6684,(R (R u62 (R (R Z3180 u30 30) u61 61) 62) u64 64),(R (R u62 (R (R Z3180 u30 30) u61 61) 62) u64 64)⟩⟩,⟨⟨Z953,(R Z4379 u96 96),Z953,Z953⟩,⟨Z1833,Z5306,Z1833,Z1833⟩,⟨Z2666,(R (R Z6026 u64 64) u68 68),Z2666,Z2666⟩,⟨Z3415,(R (R Z6863 u68 68) u108 108),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3661,(R (R Z7376 u64 64) u75 75),(R u65 Z34 65)⟩,⟨Z1167,Z4649,Z1167,Z1167⟩,⟨Z2139,Z5494,Z2139,Z2139⟩,⟨Z2873,Z6386,Z2873,Z2873⟩⟩,⟨⟨(R u102 Z292 102),Z3855,(R (R Z7653 u24 24) u108 108),(R u102 Z292 102)⟩,⟨(R Z1358 u74 74),Z4819,(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨(R u109 Z2356 109),Z5635,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3018,Z6572,Z3018,Z3018⟩⟩,⟨⟨(R (R (R (R u14 (R Z694 u13 13) 14) u16 16) u30 30) u46 46),Z4232,(R Z7825 u108 108),(R (R (R (R u14 (R Z694 u13 13) 14) u16 16) u30 30) u46 46)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5219,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2551 113),Z5840,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3261,(R (R Z6736 u24 24) u68 68),Z3261,Z3261⟩⟩,⟨⟨Z989,Z4445,Z989,Z989⟩,⟨(R (R Z1870 u68 68) u108 108),Z5359,(R (R Z1870 u68 68) u108 108),(R (R Z1870 u68 68) u108 108)⟩,⟨(R u49 Z2687 49),Z6094,(R u49 Z2687 49),(R u49 Z2687 49)⟩,⟨Z3464,(R Z6958 u64 64),Z3464,Z3464⟩⟩⟩,⟨⟨⟨Z88,Z3729,(R Z7509 u24 24),Z88⟩,⟨Z1195,Z4674,Z1195,Z1195⟩,⟨Z2189,(R Z5521 u96 96),Z2189,Z2189⟩,⟨Z2891,Z6428,Z2891,Z2891⟩⟩,⟨⟨(R u103 Z341 103),Z3878,(R (R Z7671 u24 24) u108 108),(R u103 Z341 103)⟩,⟨(R u92 (R u76 Z1442 76) 92),Z4839,(R u92 (R u76 Z1442 76) 92),(R u92 (R u76 Z1442 76) 92)⟩,⟨(R u109 (R u103 Z2422 103) 109),(R Z5662 u96 96),(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨Z3044,Z6608,Z3044,Z3044⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4286,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1762,Z5243,Z1762,Z1762⟩,⟨(R u49 Z2588 49),Z5867,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3321,(R Z6808 u68 68),Z3321,Z3321⟩⟩,⟨⟨Z1028,Z4490,Z1028,Z1028⟩,⟨(R u103 Z2009 103),Z5400,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R u102 Z2770 102),Z6158,(R u102 Z2770 102),(R u102 Z2770 102)⟩,⟨Z3509,(R (R Z7037 u74 74) u75 75),Z3509,Z3509⟩⟩⟩,⟨⟨⟨Z148,Z3767,(R Z7556 u64 64),Z148⟩,⟨(R Z1248 u96 96),Z4699,(R Z1248 u96 96),(R Z1248 u96 96)⟩,⟨(R Z2236 u108 108),Z5550,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u62 Z2953 62),(R (R Z6466 u24 24) u108 108),(R u62 Z2953 62),(R u62 Z2953 62)⟩⟩,⟨⟨(R u80 Z387 80),Z4002,Z7742,(R u80 Z387 80)⟩,⟨(R u93 Z1488 93),Z4865,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u49 Z2493 49),(R Z5713 u96 96),(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨(R (R Z3078 u28 28) u64 64),(R (R Z6650 u64 64) u108 108),(R (R Z3078 u28 28) u64 64),(R (R Z3078 u28 28) u64 64)⟩⟩,⟨⟨Z921,(R Z4326 u96 96),Z921,Z921⟩,⟨Z1815,Z5271,Z1815,Z1815⟩,⟨Z2642,(R Z5992 u68 68),Z2642,Z2642⟩,⟨Z3355,(R (R Z6827 u24 24) u68 68),Z3355,Z3355⟩⟩,⟨⟨(R u93 Z1088 93),(R Z4531 u96 96),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R (R Z2051 u38 38) u39 39),Z5430,(R (R Z2051 u38 38) u39 39),(R (R Z2051 u38 38) u39 39)⟩,⟨(R Z2810 u39 39),(R Z6220 u74 74),(R Z2810 u39 39),(R Z2810 u39 39)⟩,⟨Z3572,(R (R Z7111 u24 24) u108 108),Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3637,(R Z7323 u75 75),(R u65 Z19 65)⟩,⟨Z1138,Z4568,Z1138,Z1138⟩,⟨Z2074,(R Z5463 u96 96),Z2074,Z2074⟩,⟨Z2846,(R Z6354 u24 24),Z2846,Z2846⟩⟩,⟨⟨(R u14 Z249 14),Z3824,Z7625,(R u14 Z249 14)⟩,⟨Z1307,Z4794,Z1307,Z1307⟩,⟨(R u45 Z2302 45),(R Z5603 u96 96),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R Z2998 u126 126),Z6546,(R Z2998 u126 126),(R Z2998 u126 126)⟩⟩,⟨⟨Z525,Z4194,Z7805,Z525⟩,⟨(R Z1604 u96 96),Z5203,(R Z1604 u96 96),(R Z1604 u96 96)⟩,⟨(R u49 Z2524 49),Z5771,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3211,Z6692,Z3211,Z3211⟩⟩,⟨⟨Z960,Z4422,Z960,Z960⟩,⟨Z1837,Z5317,Z1837,Z1837⟩,⟨Z2671,(R Z6036 u74 74),Z2671,Z2671⟩,⟨Z3427,(R Z6871 u68 68),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3689,Z7493,(R u1 Z38 1)⟩,⟨(R (R Z1173 u24 24) u31 31),Z4654,(R (R Z1173 u24 24) u31 31),(R (R Z1173 u24 24) u31 31)⟩,⟨Z2152,Z5499,Z2152,Z2152⟩,⟨Z2878,Z6396,Z2878,Z2878⟩⟩,⟨⟨Z305,Z3859,(R Z7658 u24 24),Z305⟩,⟨Z1376,Z4823,Z1376,Z1376⟩,⟨(R u45 Z2383 45),Z5642,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3026,Z6580,Z3026,Z3026⟩⟩,⟨⟨(R (R (R Z745 u13 13) u16 16) u31 31),Z4241,Z7835,(R (R (R Z745 u13 13) u16 16) u31 31)⟩,⟨(R Z1734 u38 38),Z5225,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u113 Z2555 113),Z5846,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3298,(R (R Z6766 u68 68) u75 75),Z3298,Z3298⟩⟩,⟨⟨Z1005,Z4450,Z1005,Z1005⟩,⟨(R u102 Z1964 102),(R Z5367 u96 96),(R u102 Z1964 102),(R u102 Z1964 102)⟩,⟨(R u113 Z2714 113),Z6120,(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3489,(R Z6974 u24 24),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3735,Z7531,(R u1 Z92 1)⟩,⟨Z1199,Z4679,Z1199,Z1199⟩,⟨Z2197,(R Z5532 u96 96),Z2197,Z2197⟩,⟨(R u49 Z2908 49),Z6436,(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨(R u103 Z346 103),Z3882,(R (R Z7677 u24 24) u64 64),(R u103 Z346 103)⟩,⟨(R u92 (R u76 Z1449 76) 92),Z4846,(R u92 (R u76 Z1449 76) 92),(R u92 (R u76 Z1449 76) 92)⟩,⟨(R (R Z2456 u46 46) u64 64),Z5688,(R (R Z2456 u46 46) u64 64),(R (R Z2456 u46 46) u64 64)⟩,⟨Z3049,Z6620,Z3049,Z3049⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4294,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1787 u39 39),Z5251,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u113 Z2602 113),(R Z5960 u68 68),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3327,(R Z6812 u68 68),Z3327,Z3327⟩⟩,⟨⟨Z1042,Z4498,Z1042,Z1042⟩,⟨(R u103 Z2021 103),Z5409,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u102 Z2779 102),(R Z6178 u74 74),(R u102 Z2779 102),(R u102 Z2779 102)⟩,⟨Z3521,(R Z7059 u75 75),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3774,(R Z7565 u64 64),(R Z162 u12 12)⟩,⟨(R Z1252 u96 96),Z4711,(R Z1252 u96 96),(R Z1252 u96 96)⟩,⟨(R (R Z2240 u75 75) u108 108),Z5569,(R (R Z2240 u75 75) u108 108),(R (R Z2240 u75 75) u108 108)⟩,⟨(R u62 Z2959 62),(R Z6474 u24 24),(R u62 Z2959 62),(R u62 Z2959 62)⟩⟩,⟨⟨Z395,Z4012,(R (R Z7753 u64 64) u108 108),Z395⟩,⟨(R u93 Z1492 93),Z4885,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u113 Z2506 113),(R Z5733 u96 96),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3083,Z6658,Z3083,Z3083⟩⟩,⟨⟨Z927,Z4342,Z927,Z927⟩,⟨Z1821,Z5276,Z1821,Z1821⟩,⟨Z2647,(R Z6000 u68 68),Z2647,Z2647⟩,⟨Z3373,(R (R Z6841 u68 68) u108 108),Z3373,Z3373⟩⟩,⟨⟨Z1105,(R Z4536 u96 96),Z1105,Z1105⟩,⟨(R Z2056 u38 38),Z5437,(R Z2056 u38 38),(R Z2056 u38 38)⟩,⟨(R u103 Z2819 103),(R Z6238 u75 75),(R u103 Z2819 103),(R u103 Z2819 103)⟩,⟨Z3589,(R Z7145 u108 108),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3644,(R (R Z7334 u24 24) u75 75),(R u65 Z23 65)⟩,⟨Z1143,Z4575,Z1143,Z1143⟩,⟨(R u109 Z2110 109),Z5469,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R (R Z2865 u24 24) u64 64),Z6368,(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨(R u14 Z264 14),Z3829,(R Z7644 u24 24),(R u14 Z264 14)⟩,⟨Z1327,Z4800,Z1327,Z1327⟩,⟨(R u109 Z2316 109),Z5610,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3004,Z6556,Z3004,Z3004⟩⟩,⟨⟨(R Z533 u12 12),(R Z4211 u96 96),Z7810,(R Z533 u12 12)⟩,⟨(R (R (R (R (R Z1630 u16 16) u24 24) u30 30) u31 31) u64 64),Z5209,(R (R (R (R (R Z1630 u16 16) u24 24) u30 30) u31 31) u64 64),(R (R (R (R (R Z1630 u16 16) u24 24) u30 30) u31 31) u64 64)⟩,⟨(R u49 Z2528 49),Z5779,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨(R (R (R Z3235 u31 31) u61 61) u64 64),Z6704,(R (R (R Z3235 u31 31) u61 61) u64 64),(R (R (R Z3235 u31 31) u61 61) u64 64)⟩⟩,⟨⟨Z970,(R Z4428 u96 96),Z970,Z970⟩,⟨Z1845,Z5335,Z1845,Z1845⟩,⟨Z2675,Z6062,Z2675,Z2675⟩,⟨Z3452,(R (R Z6877 u64 64) u68 68),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3710,(R Z7500 u64 64),(R u1 Z42 1)⟩,⟨Z1180,Z4659,Z1180,Z1180⟩,⟨Z2170,Z5505,Z2170,Z2170⟩,⟨Z2883,(R Z6404 u24 24),Z2883,Z2883⟩⟩,⟨⟨Z317,Z3864,(R Z7662 u24 24),Z317⟩,⟨(R (R Z1383 u28 28) u31 31),Z4828,(R (R Z1383 u28 28) u31 31),(R (R Z1383 u28 28) u31 31)⟩,⟨(R u45 Z2395 45),Z5647,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3032,Z6588,Z3032,Z3032⟩⟩,⟨⟨(R Z776 u75 75),Z4252,(R Z7845 u64 64),(R Z776 u75 75)⟩,⟨(R u102 Z1749 102),Z5231,(R u102 Z1749 102),(R u102 Z1749 102)⟩,⟨Z2574,Z5853,Z2574,Z2574⟩,⟨(R (R Z3313 u96 96) u126 126),(R (R Z6794 u24 24) u68 68),(R (R Z3313 u96 96) u126 126),(R (R Z3313 u96 96) u126 126)⟩⟩,⟨⟨(R (R Z1014 u24 24) u28 28),Z4459,(R (R Z1014 u24 24) u28 28),(R (R Z1014 u24 24) u28 28)⟩,⟨(R u102 Z1968 102),Z5375,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u62 Z2736 62),Z6138,(R u62 Z2736 62),(R u62 Z2736 62)⟩,⟨Z3496,(R Z6979 u24 24),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3758,Z7542,(R u1 Z102 1)⟩,⟨Z1231,Z4684,Z1231,Z1231⟩,⟨Z2208,(R Z5538 u96 96),Z2208,Z2208⟩,⟨(R u113 Z2934 113),(R Z6446 u64 64),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z357,Z3911,(R Z7683 u24 24),Z357⟩,⟨(R u92 (R u76 Z1459 76) 92),(R Z4853 u96 96),(R u92 (R u76 Z1459 76) 92),(R u92 (R u76 Z1459 76) 92)⟩,⟨(R u80 Z2470 80),Z5697,(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3054,(R Z6632 u108 108),Z3054,Z3054⟩⟩,⟨⟨Z900,Z4303,Z900,Z900⟩,⟨(R u103 Z1796 103),(R Z5258 u96 96),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u113 Z2612 113),(R (R Z5968 u68 68) u75 75),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3335,(R (R Z6819 u24 24) u68 68),Z3335,Z3335⟩⟩,⟨⟨(R u29 Z1056 29),(R Z4513 u96 96),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨(R u103 (R Z2026 u101 101) 103),Z5418,(R u103 (R Z2026 u101 101) 103),(R u103 (R Z2026 u101 101) 103)⟩,⟨Z2791,(R (R Z6188 u24 24) u74 74),Z2791,Z2791⟩,⟨Z3528,(R Z7064 u75 75),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),Z3795,(R (R Z7571 u24 24) u108 108),(R Z166 u12 12)⟩,⟨(R u29 Z1260 29),Z4769,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z2247,Z5574,Z2247,Z2247⟩,⟨(R u62 Z2965 62),(R Z6482 u24 24),(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨(R u1 Z408 1),Z4025,Z7770,(R u1 Z408 1)⟩,⟨(R u93 Z1496 93),Z4890,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u113 Z2510 113),(R Z5738 u96 96),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨(R u92 Z3091 92),Z6666,(R u92 Z3091 92),(R u92 Z3091 92)⟩⟩,⟨⟨Z933,Z4349,Z933,Z933⟩,⟨Z1825,Z5295,Z1825,Z1825⟩,⟨Z2651,(R Z6008 u68 68),Z2651,Z2651⟩,⟨Z3385,(R (R Z6849 u68 68) u108 108),Z3385,Z3385⟩⟩,⟨⟨(R (R Z1119 u24 24) u30 30),(R Z4541 u96 96),(R (R Z1119 u24 24) u30 30),(R (R Z1119 u24 24) u30 30)⟩,⟨(R u103 (R u102 Z2060 102) 103),Z5442,(R u103 (R u102 Z2060 102) 103),(R u103 (R u102 Z2060 102) 103)⟩,⟨(R u103 Z2823 103),(R Z6254 u75 75),(R u103 Z2823 103),(R u103 Z2823 103)⟩,⟨Z3596,Z7165,Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3651,(R (R Z7341 u24 24) u75 75),(R u65 Z27 65)⟩,⟨Z1147,Z4579,Z1147,Z1147⟩,⟨(R u109 Z2122 109),Z5489,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2869,Z6378,Z2869,Z2869⟩⟩,⟨⟨(R u102 Z283 102),Z3848,(R Z7649 u24 24),(R u102 Z283 102)⟩,⟨(R u92 Z1335 92),Z4810,(R u92 Z1335 92),(R u92 Z1335 92)⟩,⟨(R u109 Z2321 109),Z5616,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3011,Z6564,Z3011,Z3011⟩⟩,⟨⟨(R Z537 u12 12),Z4225,(R Z7820 u108 108),(R Z537 u12 12)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5215,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2532 49),Z5785,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3247,(R (R Z6719 u24 24) u68 68),Z3247,Z3247⟩⟩,⟨⟨Z984,Z4441,Z984,Z984⟩,⟨(R Z1865 u108 108),Z5347,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨Z2679,Z6078,Z2679,Z2679⟩,⟨Z3458,(R (R Z6905 u24 24) u74 74),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3721,(R (R Z7505 u24 24) u108 108),(R u65 Z67 65)⟩,⟨Z1184,Z4664,Z1184,Z1184⟩,⟨(R (R Z2185 u74 74) u108 108),Z5516,(R (R Z2185 u74 74) u108 108),(R (R Z2185 u74 74) u108 108)⟩,⟨Z2887,Z6420,Z2887,Z2887⟩⟩,⟨⟨(R u103 Z333 103),Z3874,(R (R Z7666 u24 24) u64 64),(R u103 Z333 103)⟩,⟨(R u92 Z1393 92),Z4834,(R u92 Z1393 92),(R u92 Z1393 92)⟩,⟨(R u109 Z2411 109),(R Z5657 u96 96),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3038,(R Z6600 u64 64),Z3038,Z3038⟩⟩,⟨⟨(R (R u80 (R Z827 u78 78) 80) u96 96),Z4266,(R (R u80 (R Z827 u78 78) 80) u96 96),(R (R u80 (R Z827 u78 78) 80) u96 96)⟩,⟨Z1754,Z5237,Z1754,Z1754⟩,⟨(R u49 Z2578 49),Z5859,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3317,(R (R Z6799 u68 68) u108 108),Z3317,Z3317⟩⟩,⟨⟨(R u92 Z1020 92),(R Z4469 u96 96),(R u92 Z1020 92),(R u92 Z1020 92)⟩,⟨(R u102 (R Z1973 u101 101) 102),Z5379,(R u102 (R Z1973 u101 101) 102),(R u102 (R Z1973 u101 101) 102)⟩,⟨(R u62 Z2752 62),Z6150,(R u62 Z2752 62),(R u62 Z2752 62)⟩,⟨Z3503,(R Z7026 u64 64),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3762,(R Z7546 u108 108),(R u65 Z126 65)⟩,⟨Z1239,Z4694,Z1239,Z1239⟩,⟨Z2212,Z5545,Z2212,Z2212⟩,⟨(R u62 Z2947 62),(R Z6458 u24 24),(R u62 Z2947 62),(R u62 Z2947 62)⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z3986,Z7733,(R (R Z378 u16 16) u24 24)⟩,⟨(R u93 Z1484 93),(R Z4858 u96 96),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u80 Z2481 80),Z5704,(R u80 Z2481 80),(R u80 Z2481 80)⟩,⟨(R Z3073 u64 64),(R Z6640 u108 108),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z906,Z4316,Z906,Z906⟩,⟨Z1800,(R Z5264 u96 96),Z1800,Z1800⟩,⟨(R u113 Z2616 113),(R Z5980 u68 68),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3347,(R (R Z6823 u24 24) u68 68),Z3347,Z3347⟩⟩,⟨⟨(R u93 Z1076 93),(R Z4526 u96 96),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z2047,Z5425,Z2047,Z2047⟩,⟨Z2802,(R Z6210 u74 74),Z2802,Z2802⟩,⟨Z3540,(R Z7094 u64 64),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3811,(R (R Z7577 u24 24) u64 64),(R u1 Z200 1)⟩,⟨Z1278,Z4778,Z1278,Z1278⟩,⟨Z2254,Z5580,Z2254,Z2254⟩,⟨Z2986,(R (R Z6490 u24 24) u64 64),Z2986,Z2986⟩⟩,⟨⟨(R (R Z455 u74 74) u75 75),Z4031,(R Z7786 u64 64),(R (R Z455 u74 74) u75 75)⟩,⟨(R u93 Z1531 93),Z4895,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2514 113),(R Z5743 u96 96),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6674,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z942,Z4366,Z942,Z942⟩,⟨Z1829,Z5300,Z1829,Z1829⟩,⟨Z2659,(R Z6016 u68 68),Z2659,Z2659⟩,⟨Z3395,(R Z6857 u68 68),Z3395,Z3395⟩⟩,⟨⟨Z1128,(R Z4550 u96 96),Z1128,Z1128⟩,⟨(R u103 Z2064 103),Z5450,(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨(R u103 Z2830 103),(R Z6272 u75 75),(R u103 Z2830 103),(R u103 Z2830 103)⟩,⟨Z3616,(R (R Z7230 u24 24) u74 74),Z3616,Z3616⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39437 ok39437)
