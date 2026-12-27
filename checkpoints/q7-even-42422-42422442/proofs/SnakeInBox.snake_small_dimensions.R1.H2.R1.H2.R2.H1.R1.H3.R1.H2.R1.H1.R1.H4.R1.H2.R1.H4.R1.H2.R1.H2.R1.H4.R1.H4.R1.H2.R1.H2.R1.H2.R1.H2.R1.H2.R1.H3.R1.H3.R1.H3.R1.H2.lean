import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1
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
private def s38420 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 2072827) (lf 8560226073697495678984) (lf 57349)) (node (lf 15369347237) (lf 117653516083230) (lf 8781478938181588418608) (lf 15369347237)) (node (lf 12685058205) (lf 9371954881531346681884) (lf 12685058205) (lf 12685058205)) (node (lf 6241755165) (lf 698139315632504846) (lf 6241755165) (lf 6241755165))) (node (node (lf 110511187370119) (lf 3522833) (lf 9002677718788222386190) (lf 110511187370119)) (node (lf 90673421238059478307651596) (lf 918841539252813888) (lf 9002902928456405270596) (lf 90673421238059478307651596)) (node (lf 13490512007) (lf 6715398563727063498796) (lf 13490512007) (lf 13490512007)) (node (lf 16443580645) (lf 1098968479434702884) (lf 16443580645) (lf 16443580645))) (node (node (lf 12013723795) (lf 3440973) (lf 7674584206371291693076) (lf 12013723795)) (node (lf 1080969475564880044) (lf 6420241640352802766872) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 114912724082829) (lf 7527136372163099492404) (lf 114912724082829) (lf 114912724082829)) (node (lf 132507057823949) (lf 1130531062973005892) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 466969) (lf 83567380250648) (lf 8560118002699601379364) (lf 466969)) (node (lf 9076626847213796245654) (lf 810733698323562524) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 16443400389) (lf 9298240000213807661152) (lf 16443400389) (lf 16443400389)) (node (lf 141303419347177) (lf 6051171642093026263048) (lf 141303419347177) (lf 141303419347177)))) (node (node (node (lf 7158066364012550996100) (lf 9445872513899808129212) (lf 8559928838321111941132) (lf 7158066364012550996100)) (node (lf 8486322024707295297670) (lf 878307491996762156) (lf 9076689893756261417008) (lf 8486322024707295297670)) (node (lf 12953575607) (lf 1008901980485435422) (lf 12953575607) (lf 12953575607)) (node (lf 6376054815) (lf 1071941932995690510) (lf 6376054815) (lf 6376054815))) (node (node (lf 5167751181) (lf 3309861) (lf 1153011674090078222) (lf 5167751181)) (node (lf 8707655931444491223180) (lf 1144024267454660680) (lf 8707800060372300988486) (lf 8707655931444491223180)) (node (lf 4899528713) (lf 9297978762848117375020) (lf 4899528713) (lf 4899528713)) (node (lf 7449927719) (lf 1071947981182058534) (lf 7449927719) (lf 7449927719))) (node (node (lf 10268876933) (lf 3309923) (lf 6493992586751244533782) (lf 10268876933)) (node (lf 64324987412517) (lf 8264925054926368129048) (lf 64324987412517) (lf 64324987412517)) (node (lf 8707854109071898083468) (lf 7896071254737473241142) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 69826572574823) (lf 1130533262130511942) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 1286299) (lf 1008889885857701912) (lf 9076689887159191650340) (lf 1286299)) (node (lf 12953526455) (lf 7895981168451274506268) (lf 12953526455) (lf 12953526455)) (node (lf 7986667543) (lf 828747552714588168) (lf 7986667543) (lf 7986667543)) (node (lf 16577880275) (lf 6124994647185017716744) (lf 16577880275) (lf 16577880275)))) (node (node (node (lf 11074117765) (lf 9408965512754617893054) (lf 7674638245168773726220) (lf 11074117765)) (node (lf 15637717129) (lf 900827139535339566) (lf 9076897059339120836656) (lf 15637717129)) (node (lf 9445602264933595545776) (lf 1008906378532012062) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 140752589668560) (lf 1062934734143586324) (lf 140752589668560) (lf 140752589668560))) (node (node (lf 3154239499) (lf 3211569) (lf 7231952417295469838350) (lf 3154239499)) (node (lf 105015240155279) (lf 1135030262339436640) (lf 1153049061915164752) (lf 105015240155279)) (node (lf 128107132035271) (lf 9298122878036193493036) (lf 128107132035271) (lf 128107132035271)) (node (lf 7584161895) (lf 1130531061630828592) (lf 7584161895) (lf 7584161895))) (node (node (lf 100615582834835) (lf 3342703) (lf 7305793441184017317910) (lf 100615582834835)) (node (lf 134702322458773) (lf 8855256894083166552088) (lf 134702322458773) (lf 134702322458773)) (node (lf 999913480043151502) (lf 7896107289032050409536) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 140203907735727) (lf 1107999867945271376) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 4362330141) (lf 819744752848519196) (lf 9076897052742051069988) (lf 4362330141)) (node (lf 1564861) (lf 7527082315773431414812) (lf 1564861) (lf 1564861)) (node (lf 5839069209) (lf 1107970729612066824) (lf 5839069209) (lf 5839069209)) (node (lf 8523800691) (lf 7231916385199915925512) (lf 8523800691) (lf 8523800691)))) (node (node (node (lf 4765048839) (lf 3162371) (lf 8560181039900245147660) (lf 4765048839)) (node (lf 11611234443) (lf 1135006073083625524) (lf 8560226100085774745656) (lf 11611234443)) (node (lf 97926681079912863791333380) (lf 1144024264971190302) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1925315) (lf 140754333909014) (lf 1925315) (lf 1925315))) (node (node (lf 106505) (lf 3408193) (lf 9002947934765865107470) (lf 106505)) (node (lf 7583703087) (lf 8264843990133075312664) (lf 1153056760375722092) (lf 7583703087)) (node (lf 13758980235) (lf 8265006131814288850990) (lf 13758980235) (lf 13758980235)) (node (lf 9224444023324234301610) (lf 1130517868027969592) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 31337759301653) (lf 3375485) (lf 8781397866791225835556) (lf 31337759301653)) (node (lf 93696104730989123407757334) (lf 7896125281440327368728) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 15101206733) (lf 9298239982621621616704) (lf 15101206733) (lf 15101206733)) (node (lf 62129856716849) (lf 140754334613612) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 10625756967207314882584) (lf 1134992876326379548) (lf 1153030367398641702) (lf 10625756967207314882584)) (node (lf 1548349) (lf 7896107269240841109532) (lf 1548349) (lf 1548349)) (node (lf 2056413) (lf 891797947766325260) (lf 2056413) (lf 2056413)) (node (lf 1144050110474928310) (lf 1153022668803866632) (lf 1144050110474928310) (lf 1144050110474928310))))) (node (node (node (node (lf 1138821) (lf 2072701) (lf 8707908112678497615880) (lf 1138821)) (node (lf 1368103) (lf 123158389325854) (lf 7305793455477668479024) (lf 1368103)) (node (lf 16980091037) (lf 864785690750451742) (lf 16980091037) (lf 16980091037)) (node (lf 16980386013) (lf 1130494775464869902) (lf 16980386013) (lf 16980386013))) (node (node (lf 13490004101) (lf 3375389) (lf 6789077437138304417806) (lf 13490004101)) (node (lf 130303739125925) (lf 1008913531800387648) (lf 8707800059272789360708) (lf 130303739125925)) (node (lf 14430036103) (lf 7895990184446622285868) (lf 14430036103) (lf 14430036103)) (node (lf 15906676933) (lf 792724804284579878) (lf 15906676933) (lf 15906676933))) (node (node (lf 29139004465171) (lf 3178833) (lf 1153018271562596372) (lf 29139004465171)) (node (lf 7717953587) (lf 7527046284777389129752) (lf 7717953587) (lf 7717953587)) (node (lf 130306155323589) (lf 9298023803242437673012) (lf 130306155323589) (lf 130306155323589)) (node (lf 132507057627309) (lf 1130534361507938372) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 101715094462601) (lf 810737553325326360) (lf 9076626836764408348708) (lf 101715094462601)) (node (lf 35737953558581) (lf 918820090991067164) (lf 35737953558581) (lf 35737953558581)) (node (lf 14832672917) (lf 698134917183275016) (lf 14832672917) (lf 14832672917)) (node (lf 132507057660081) (lf 7231763262812585050120) (lf 132507057660081) (lf 132507057660081)))) (node (node (node (lf 2483101701) (lf 14093884496544902529086) (lf 9002677717688710758412) (lf 2483101701)) (node (lf 15637733541) (lf 918828887084392492) (lf 8781587024572645507120) (lf 15637733541)) (node (lf 17114325175) (lf 819754091852234782) (lf 17114325175) (lf 17114325175)) (node (lf 17114603743) (lf 140747891392526) (lf 17114603743) (lf 17114603743))) (node (node (lf 112711552835723) (lf 3227943) (lf 9076545759876487626766) (lf 112711552835723)) (node (lf 1433647) (lf 1008918479804039244) (lf 9003056051943247773766) (lf 1433647)) (node (lf 44535120437257) (lf 8265006130714777223212) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040927463) (lf 1130538757541249062) (lf 16040927463) (lf 16040927463))) (node (node (lf 12147990677) (lf 3228009) (lf 7674584207470803320854) (lf 12147990677)) (node (lf 93091568025198314593337380) (lf 6715425574329711493144) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14966988999) (lf 7896107283534492270646) (lf 14966988999) (lf 14966988999)) (node (lf 13503584177088541573222) (lf 1107994370387132486) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 1946329101) (lf 1134996726496591896) (lf 8781587017975575740452) (lf 1946329101)) (node (lf 106115288703129) (lf 9371720694350722990108) (lf 106115288703129) (lf 106115288703129)) (node (lf 135804116164759) (lf 891797947497889800) (lf 135804116164759) (lf 135804116164759)) (node (lf 2007157) (lf 1153003977105915912) (lf 2007157) (lf 2007157)))) (node (node (node (lf 13221798021) (lf 141304358904033) (lf 9076590794773249785868) (lf 13221798021)) (node (lf 15637880969) (lf 1080971124630487086) (lf 7674728341350577111096) (lf 15637880969)) (node (lf 1153027620096901296) (lf 900825483422728222) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 827427) (lf 792718756635082774) (lf 827427) (lf 827427))) (node (node (lf 11745222791) (lf 3424565) (lf 8781478919489890746382) (lf 11745222791)) (node (lf 7010555477762724118670) (lf 1135039055815114819) (lf 9003083079038570184784) (lf 7010555477762724118670)) (node (lf 114912455598217) (lf 9372080991117006307372) (lf 114912455598217) (lf 114912455598217)) (node (lf 132506789404873) (lf 1130534360165761072) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 118209782161559) (lf 3482023) (lf 9002902903167637831702) (lf 118209782161559)) (node (lf 9002839869819446395028) (lf 7527136356769936703512) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1071978770662473870) (lf 9371846814931498893376) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 16040943791) (lf 1130533264412213352) (lf 16040943791) (lf 16040943791))) (node (node (lf 6509813785) (lf 900809546141335580) (lf 7305703377987562766374) (lf 6509813785)) (node (lf 2056381) (lf 7084369465202851627036) (lf 2056381) (lf 2056381)) (node (lf 598041) (lf 698136016963354636) (lf 598041) (lf 598041)) (node (lf 8523800631) (lf 8781442887394336833544) (lf 8523800631) (lf 8523800631)))) (node (node (node (lf 13355786375) (lf 3293443) (lf 8781587004781436207116) (lf 13355786375)) (node (lf 15771984011) (lf 900827140072210486) (lf 1153035866164822072) (lf 15771984011)) (node (lf 15369609413) (lf 1135019264605519902) (lf 15369609413) (lf 15369609413)) (node (lf 8929278100447367282850) (lf 1130500274499485732) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 663565) (lf 3195205) (lf 9003056021156922195982) (lf 663565)) (node (lf 7583834161) (lf 774702701744472088) (lf 7583834161) (lf 7583834161)) (node (lf 1679437) (lf 8265042160611307880494) (lf 1679437) (lf 1679437)) (node (lf 68727060930605) (lf 1130534360702631992) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 204823) (lf 3473789) (lf 6789194542823244169252) (lf 204823)) (node (lf 105015777091735) (lf 8265105198911463276568) (lf 105015777091735) (lf 105015777091735)) (node (lf 16175079633) (lf 8855446071655795523656) (lf 16175079633) (lf 16175079633)) (node (lf 62129454063665) (lf 1130538762775740532) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1351843) (lf 107213926793246) (lf 8707908129171172032550) (lf 1351843)) (node (lf 8389140541) (lf 9371846795140289593372) (lf 8389140541) (lf 8389140541)) (node (lf 2056415) (lf 1044920335097200652) (lf 2056415) (lf 2056415)) (node (lf 7986913337) (lf 8707745983091911983112) (lf 7986913337) (lf 7986913337))))) (node (node (node (node (lf 1138823) (lf 14020088513050138345532) (lf 1153051256106614792) (lf 1138823)) (node (lf 10847144907794593103878) (lf 138546787147806) (lf 9002893910262034235440) (lf 10847144907794593103878)) (node (lf 4362592287) (lf 1008900880973791262) (lf 4362592287) (lf 4362592287)) (node (lf 1810589) (lf 882790748645785614) (lf 1810589) (lf 1810589))) (node (node (lf 11476770955) (lf 3359007) (lf 6789140487533087719438) (lf 11476770955)) (node (lf 103915728511117) (lf 1135012667535679552) (lf 8707908145663846449220) (lf 103915728511117)) (node (lf 44535120453701) (lf 7084360466799689891884) (lf 44535120453701) (lf 44535120453701)) (node (lf 15369543845) (lf 1130511269750145062) (lf 15369543845) (lf 15369543845))) (node (node (lf 99516071190675) (lf 3277145) (lf 9002893894868871446548) (lf 99516071190675)) (node (lf 12282388627) (lf 9297933715856727310360) (lf 12282388627) (lf 12282388627)) (node (lf 130306960629957) (lf 8855337974269622157364) (lf 130306960629957) (lf 130306960629957)) (node (lf 139104127393965) (lf 1130538759554515012) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 828746454143238280) (lf 900809545872900120) (lf 8707745998485074772004) (lf 828746454143238280)) (node (lf 3825655833) (lf 1134992876326076444) (lf 3825655833) (lf 3825655833)) (node (lf 120960373522580) (lf 698139315229851656) (lf 120960373522580) (lf 120960373522580)) (node (lf 8892402629997261095088) (lf 8781289765007005958152) (lf 8892402629997261095088) (lf 8892402629997261095088)))) (node (node (node (lf 2483200005) (lf 141304358953199) (lf 7305649320498383061004) (lf 2483200005)) (node (lf 12416508041) (lf 1080958476085649452) (lf 8707908134668730171440) (lf 12416508041)) (node (lf 4362543153) (lf 963869282075574302) (lf 4362543153) (lf 4362543153)) (node (lf 1843297) (lf 1130494775867523092) (lf 1843297) (lf 1843297))) (node (node (lf 112711552966797) (lf 3375405) (lf 7305703364793423233038) (lf 112711552966797)) (node (lf 61026049810471) (lf 1135019267223158860) (lf 9076861042636729712710) (lf 61026049810471)) (node (lf 7047094345) (lf 7896107278036934131756) (lf 7047094345) (lf 7047094345)) (node (lf 16577847527) (lf 1130504673351368752) (lf 16577847527) (lf 16577847527))) (node (node (lf 30238650343447) (lf 3195245) (lf 6789194535126662774806) (lf 30238650343447)) (node (lf 134702591025331) (lf 8264952076524132401176) (lf 134702591025331) (lf 134702591025331)) (node (lf 16040730767) (lf 9298077847537477845046) (lf 16040730767) (lf 16040730767)) (node (lf 13503584176538450182190) (lf 1044949473161969744) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 990878240020267148) (lf 89620666892316) (lf 8707908128071660404772) (lf 990878240020267148)) (node (lf 516157) (lf 7527055294175667142684) (lf 516157) (lf 516157)) (node (lf 1108007568553951430) (lf 1044920334828765192) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 7852564533) (lf 7674584199774221926408) (lf 7852564533) (lf 7852564533)))) (node (node (node (lf 1543577607) (lf 141304224686273) (lf 8707691942095406694412) (lf 1543577607)) (node (lf 1044936279761125512) (lf 864790095440904244) (lf 9002893914660080746552) (lf 1044936279761125512)) (node (lf 680003) (lf 1080969471201902622) (lf 680003) (lf 680003)) (node (lf 1990885) (lf 1130512368188047382) (lf 1990885) (lf 1990885))) (node (node (lf 3288457229) (lf 3277113) (lf 7305793436785970806798) (lf 3288457229)) (node (lf 8781505959783715618958) (lf 702645106767003672) (lf 9003074085033454960744) (lf 8781505959783715618958)) (node (lf 936859236700815496) (lf 9371756733043346669614) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 15638241481) (lf 1107982275759226928) (lf 15638241481) (lf 15638241481))) (node (node (lf 963853893275631750) (lf 3375481) (lf 9076843001849941131286) (lf 963853893275631750)) (node (lf 65424767508519) (lf 9298023787849274884120) (lf 65424767508519) (lf 65424767508519)) (node (lf 62128917192781) (lf 9298077853035035983936) (lf 62128917192781) (lf 62128917192781)) (node (lf 17114718383) (lf 1130538761970434152) (lf 17114718383) (lf 17114718383))) (node (node (lf 237593) (lf 918841536836894748) (lf 9076590809066900946982) (lf 237593)) (node (lf 2056383) (lf 7379562406379015110684) (lf 2056383) (lf 2056383)) (node (lf 761883) (lf 747682759690207244) (lf 761883) (lf 761883)) (node (lf 135805995245751) (lf 7231952413996934955016) (lf 135805995245751) (lf 135805995245751)))) (node (node (node (lf 11208417415) (lf 3514795) (lf 9076842996352382992396) (lf 11208417415)) (node (lf 59926403964965) (lf 1135007172595253302) (lf 9076861034940148318264) (lf 59926403964965)) (node (lf 1630279) (lf 1135024762163740702) (lf 1630279) (lf 1630279)) (node (lf 7047258149) (lf 936838892849070116) (lf 7047258149) (lf 7047258149))) (node (node (lf 5436219401) (lf 3162439) (lf 1153051256509267982) (lf 5436219401)) (node (lf 132503030849709) (lf 864774695634059288) (lf 132503030849709) (lf 132503030849709)) (node (lf 59928551661581) (lf 9298122879135705120814) (lf 59928551661581) (lf 59928551661581)) (node (lf 110016382146554406048989228) (lf 1107986673805738040) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 1677893641) (lf 3383707) (lf 8560081973902582349860) (lf 1677893641)) (node (lf 135802102669463) (lf 8855446045267516456984) (lf 135802102669463) (lf 135802102669463)) (node (lf 132506252353737) (lf 8855446073854818779212) (lf 132506252353737) (lf 132506252353737)) (node (lf 13577312604388730732592) (lf 5239505895649074839560) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 1351717) (lf 105564055535646) (lf 1153052357631524902) (lf 1351717)) (node (lf 4094009373) (lf 9298077833243826683932) (lf 4094009373) (lf 4094009373)) (node (lf 1728667) (lf 1130533258238197772) (lf 1728667) (lf 1728667)) (node (lf 958569) (lf 1153029265873731592) (lf 958569) (lf 958569))))) (node (node (node (node (lf 1204363) (lf 141304224653501) (lf 6493893502061884063756) (lf 1204363)) (node (lf 15503581351) (lf 810742501865848876) (lf 8560181059691454447664) (lf 15503581351)) (node (lf 8523341879) (lf 864786790262095902) (lf 8523341879) (lf 8523341879)) (node (lf 1826911) (lf 1130517865209397262) (lf 1826911) (lf 1826911))) (node (node (lf 7453250302387237781643) (lf 3211553) (lf 8560027918612425900046) (lf 7453250302387237781643)) (node (lf 130303739076749) (lf 1008916278633300040) (lf 1153051260133146692) (lf 130303739076749)) (node (lf 5436416071) (lf 8855247897879028072492) (lf 5436416071) (lf 5436416071)) (node (lf 7047274567) (lf 1130517866820010022) (lf 7047274567) (lf 7047274567))) (node (node (lf 86321931657349) (lf 3318163) (lf 9003074038853966594068) (lf 86321931657349)) (node (lf 1482805) (lf 7084333434206809341976) (lf 1482805) (lf 1482805)) (node (lf 8707854109071898132676) (lf 8855401024664405458996) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 9298240007368015970476) (lf 1130517868967493702) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 237595) (lf 918841536568459288) (lf 7674737337554715590692) (lf 237595)) (node (lf 11511056563710617616408) (lf 6715389547731715719196) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 134155184144532) (lf 747682759421771784) (lf 134155184144532) (lf 134155184144532)) (node (lf 111830139851395719213236274) (lf 5534689829625983565832) (lf 111830139851395719213236274) (lf 111830139851395719213236274)))) (node (node (node (lf 10000343173) (lf 9445881521099734106334) (lf 8707610877302113878028) (lf 10000343173)) (node (lf 11879620745) (lf 1144008874291871788) (lf 9076861030542101807152) (lf 11879620745)) (node (lf 141300197728441) (lf 1144013269854748702) (lf 141300197728441) (lf 141300197728441)) (node (lf 1153045214564942032) (lf 1130511268542185492) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 918828892453707914) (lf 3359023) (lf 8781442890692871716878) (lf 918828892453707914)) (node (lf 91277957880799342247591950) (lf 1135024762163740739) (lf 1153055658313941062) (lf 91277957880799342247591950)) (node (lf 99135754491495030974873608) (lf 7896125292435443646508) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (node (lf 16577781927) (lf 1130512369932877872) (lf 16577781927) (lf 16577781927))) (node (node (lf 47832447049751) (lf 3211631) (lf 7305739397988488773654) (lf 47832447049751)) (node (lf 103916265447573) (lf 7084369463003828371480) (lf 103916265447573) (lf 103916265447573)) (node (lf 14966907023) (lf 9298167919530025418806) (lf 14966907023) (lf 14966907023)) (node (lf 140203907735783) (lf 1071971070926241872) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 2080563215) (lf 878296495806578716) (lf 1153049058962374692) (lf 2080563215)) (node (lf 516139) (lf 9297942725255005323292) (lf 516139) (lf 516139)) (node (lf 1108007568553853078) (lf 1071941932593037320) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16980549813) (lf 6789149491433807593480) (lf 16980549813) (lf 16980549813)))) (node (node (node (lf 2617368583) (lf 1157564759124345024) (lf 7674728317161321299980) (lf 2617368583)) (node (lf 3154485291) (lf 1008905283517022260) (lf 8560181064089500958776) (lf 3154485291)) (node (lf 1728707) (lf 963880277192015902) (lf 1728707) (lf 1728707)) (node (lf 1990887) (lf 1130533258909286422) (lf 1990887) (lf 1990887))) (node (node (lf 5435940873) (lf 3506491) (lf 1153029266276384782) (lf 5435940873)) (node (lf 3288719405) (lf 7084252369413516525592) (lf 9076870070726705397868) (lf 3288719405)) (node (lf 1044949476249731208) (lf 8264961095818015064110) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 16040960235) (lf 882806692436803640) (lf 16040960235) (lf 16040960235))) (node (node (lf 963870385950048390) (lf 3473785) (lf 6789149506826970382372) (lf 963870385950048390)) (node (lf 65424633159703) (lf 8265042148516679974936) (lf 65424633159703) (lf 65424633159703)) (node (lf 7583965257) (lf 9371909865326282195008) (lf 7583965257) (lf 7583965257)) (node (lf 62129856946257) (lf 1099008061853302892) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 6510092317) (lf 1008913529384468508) (lf 7674728331454972461094) (lf 6510092317)) (node (lf 1400987) (lf 8855301932278463594524) (lf 1400987) (lf 1400987)) (node (lf 104576584825608356753915930) (lf 828747552983023628) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 1144050111280365782) (lf 8707691939896383438856) (lf 1144050111280365782) (lf 1144050111280365782)))) (node (node (node (lf 4899020805) (lf 3260681) (lf 1153051256375050252) (lf 4899020805)) (node (lf 59926403915789) (lf 900825489529700416) (lf 1153055657374416952) (lf 59926403915789)) (node (lf 98531217821732469624815622) (lf 1144037459110920222) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7852564549) (lf 1062939682415673380) (lf 7852564549) (lf 7852564549))) (node (node (lf 1543675923) (lf 3342663) (lf 6125057704176870785044) (lf 1543675923)) (node (lf 12953460909) (lf 1008889885857398808) (lf 12953460909) (lf 12953460909)) (node (lf 100344827939109294114947084) (lf 7084369478396991160372) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 139104127639757) (lf 1130512371275055172) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 1677893641) (lf 3506559) (lf 9076590807967389319204) (lf 1677893641)) (node (lf 135801968320663) (lf 9372026936926361485336) (lf 135801968320663) (lf 135801968320663)) (node (lf 1728659) (lf 9298167937122211463254) (lf 1728659) (lf 1728659)) (node (lf 141303419363561) (lf 8707493781512778776584) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 10773348923200854310916) (lf 109962102112286) (lf 7305739412282139934768) (lf 10773348923200854310916)) (node (lf 12953559213) (lf 9298122869240100470812) (lf 12953559213) (lf 12953559213)) (node (lf 1810525) (lf 1107970729880502284) (lf 1810525) (lf 1810525)) (node (lf 1693418338862825528) (lf 8781541966586139164680) (lf 1693418338862825528) (lf 1693418338862825528)))))) (node (node (node (node (node (lf 155653) (lf 2089211) (lf 8707800026287440527368) (lf 155653)) (node (lf 12148056197) (lf 123151745048606) (lf 9002839867066505691184) (lf 12148056197)) (node (lf 16980091061) (lf 9298239962830412316700) (lf 16980091061) (lf 16980091061)) (node (lf 8389369885) (lf 1130485979371716622) (lf 8389369885) (lf 8389369885))) (node (node (lf 13490004103) (lf 3195157) (lf 6051207674188580175886) (lf 13490004103)) (node (lf 90673421238059478307602444) (lf 963875879145463872) (lf 9076689904751377694788) (lf 90673421238059478307602444)) (node (lf 127008023060679) (lf 7084333445201925619756) (lf 127008023060679) (lf 127008023060679)) (node (lf 15638241477) (lf 1130537657895387172) (lf 15638241477) (lf 15638241477))) (node (node (lf 14161207443) (lf 3457357) (lf 1153011674492731412) (lf 14161207443)) (node (lf 1466419) (lf 6641602569237720039448) (lf 1466419) (lf 1466419)) (node (lf 130305886871749) (lf 7896071253637961613364) (lf 130305886871749) (lf 130305886871749)) (node (lf 132507057823917) (lf 1062957274601717828) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 3825410057) (lf 107212584501272) (lf 8707691955289546227748) (lf 3825410057)) (node (lf 9076653869361651826838) (lf 819740897712521244) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14161584277) (lf 9372081019704308629600) (lf 14161584277) (lf 14161584277)) (node (lf 132507057856721) (lf 6124958618387998687240) (lf 132507057856721) (lf 132507057856721)))) (node (node (node (lf 1089541) (lf 9335178535360133824700) (lf 8707502790911056789516) (lf 1089541)) (node (lf 11879637157) (lf 900814494413422636) (lf 1153030368069730352) (lf 11879637157)) (node (lf 12953575599) (lf 1080959575597105182) (lf 12953575599) (lf 12953575599)) (node (lf 8523603999) (lf 1130534357884059662) (lf 8523603999) (lf 8523603999))) (node (node (lf 42334217805837) (lf 3326245) (lf 6494001589552452780046) (lf 42334217805837)) (node (lf 8707709976289488486540) (lf 1144024264971190339) (lf 8781587036667273412678) (lf 8707709976289488486540)) (node (lf 57729259986953) (lf 7379562415175108132908) (lf 57729259986953) (lf 57729259986953)) (node (lf 7986798663) (lf 1130534359494672422) (lf 7986798663) (lf 7986798663))) (node (node (lf 12147957909) (lf 3342691) (lf 6789140491931134230550) (lf 12147957909)) (node (lf 31339638464533) (lf 8855220865286147522584) (lf 31339638464533) (lf 31339638464533)) (node (lf 14027415751) (lf 8265006136212335362102) (lf 14027415751) (lf 14027415751)) (node (lf 62129856897071) (lf 1071965573368102982) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 1269907) (lf 1008913529116033048) (lf 1153030367264423972) (lf 1269907)) (node (lf 106115288719513) (lf 8264916049926136627228) (lf 106115288719513) (lf 106115288719513)) (node (lf 65426780905495) (lf 1130504670667014152) (lf 65426780905495) (lf 65426780905495)) (node (lf 16577880243) (lf 6789077433839769534472) (lf 16577880243) (lf 16577880243)))) (node (node (node (lf 13221601413) (lf 141304359002353) (lf 8560081960708442816524) (lf 13221601413)) (node (lf 12416589961) (lf 918841538044854318) (lf 1153055656837546032) (lf 12416589961)) (node (lf 1153027620231151800) (lf 1080963973643681822) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 140752589652176) (lf 1071941933398343700) (lf 140752589652176) (lf 140752589652176))) (node (node (lf 3154239495) (lf 3244337) (lf 7305739393590442262542) (lf 3154239495)) (node (lf 131404458762415) (lf 1135030264486920288) (lf 9003074071839315427408) (lf 131404458762415)) (node (lf 114912455614601) (lf 8855446056262632734764) (lf 114912455614601) (lf 114912455614601)) (node (lf 7584161893) (lf 1062946279485440048) (lf 7584161893) (lf 7584161893))) (node (node (lf 118207768879251) (lf 3375473) (lf 8560172038198548529174) (lf 118207768879251)) (node (lf 6936804533563976614036) (lf 9297978751853001097240) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1071971074081079438) (lf 8265042170506912530496) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 16175194287) (lf 1130538760359821392) (lf 16175194287) (lf 16175194287))) (node (node (lf 6509813789) (lf 864780749122306076) (lf 1153055656032239652) (lf 6509813789)) (node (lf 1548467) (lf 7896017197248293535772) (lf 1548467) (lf 1548467)) (node (lf 712729) (lf 1130538755527983112) (lf 712729) (lf 712729)) (node (lf 7986896951) (lf 7305703361494888349704) (lf 7986896951) (lf 7986896951)))) (node (node (node (lf 9597689991) (lf 3187075) (lf 8707754992490189996044) (lf 9597689991)) (node (lf 15772000427) (lf 1144013272338382900) (lf 8707800052675719594040) (lf 15772000427)) (node (lf 11953940559313576148996) (lf 963882476215304222) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1925283) (lf 747687708499165220) (lf 1925283) (lf 1925283))) (node (node (lf 3288440841) (lf 3522881) (lf 9076734911060837531662) (lf 3288440841)) (node (lf 4362477613) (lf 8855139800492854706200) (lf 9076897093423981297774) (lf 4362477613)) (node (lf 1925323) (lf 8855301942174068244526) (lf 1925323) (lf 1925323)) (node (lf 1941613) (lf 1130531062167699512) (lf 1941613) (lf 1941613))) (node (node (lf 1677910037) (lf 3391869) (lf 9002758795676143108132) (lf 1677910037)) (node (lf 101717107957927) (lf 8265060162915189489688) (lf 101717107957927) (lf 101717107957927)) (node (lf 16174948557) (lf 7896125307828606435400) (lf 16174948557) (lf 16174948557)) (node (lf 62129722695761) (lf 1130538762373087342) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 303139) (lf 1144003926019784732) (lf 8781587019075087368230) (lf 303139)) (node (lf 4362575925) (lf 8265042150715703230492) (lf 4362575925) (lf 4362575925)) (node (lf 1810587) (lf 1130512367516958732) (lf 1810587) (lf 1810587)) (node (lf 9372058511608756486326) (lf 7305793433487435923464) (lf 9372058511608756486326) (lf 9372058511608756486326))))) (node (node (node (node (lf 1204357) (lf 14020088513050675347548) (lf 1153049057083326472) (lf 1204357)) (node (lf 30239724199943) (lf 131952334995486) (lf 7674728336952530599984) (lf 30239724199943)) (node (lf 1564735) (lf 900814488306286622) (lf 1564735) (lf 1564735)) (node (lf 15101304989) (lf 792718756098211854) (lf 15101304989) (lf 15101304989))) (node (node (lf 13490135177) (lf 3391773) (lf 9076473702282449567758) (lf 13490135177)) (node (lf 130303739125901) (lf 1080969474624847936) (lf 8781587035567761784900) (lf 130303739125901)) (node (lf 15503777927) (lf 8264925065921484406828) (lf 15503777927) (lf 15503777927)) (node (lf 15906676901) (lf 1130500274633703462) (lf 15906676901) (lf 15906676901))) (node (node (lf 29139004497941) (lf 3244369) (lf 8707691946493453205524) (lf 29139004497941)) (node (lf 12282405043) (lf 7895981166252251250712) (lf 12282405043) (lf 12282405043)) (node (lf 114912724033677) (lf 9371810779537410097204) (lf 114912724033677) (lf 114912724033677)) (node (lf 139104127590605) (lf 1098986071620747332) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 101715094446217) (lf 819744752580083736) (lf 1153022670682914852) (lf 101715094446217)) (node (lf 31339772813337) (lf 963856087935860764) (lf 31339772813337) (lf 31339772813337)) (node (lf 16443482261) (lf 1130480481410842632) (lf 16443482261) (lf 16443482261)) (node (lf 141303419314385) (lf 7305550239107557474312) (lf 141303419314385) (lf 141303419314385)))) (node (node (node (lf 4630585349) (lf 14093884496544902398014) (lf 7674521151578461880332) (lf 4630585349)) (node (lf 12416589991) (lf 918841537910636588) (lf 9002947953457562779696) (lf 12416589991)) (node (lf 17114325167) (lf 864790088797028382) (lf 17114325167) (lf 17114325167)) (node (lf 1827031) (lf 140754333843470) (lf 1827031) (lf 1827031))) (node (node (lf 95118293049477) (lf 3260711) (lf 1153012773601722382) (lf 95118293049477)) (node (lf 26941189316623) (lf 1080976071694614604) (lf 9076843028238220197958) (lf 26941189316623)) (node (lf 7047028805) (lf 8855301941074556616748) (lf 7047028805) (lf 7047028805)) (node (lf 16577798375) (lf 140754334040102) (lf 16577798375) (lf 16577798375))) (node (node (lf 12147925125) (lf 3309929) (lf 8560027923010472411158) (lf 12147925125)) (node (lf 93091568025198314593337364) (lf 7084360455804573614104) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 16040730823) (lf 8265042165009354391606) (lf 16040730823) (lf 16040730823)) (node (lf 110621361578709332567834670) (lf 1130538759688732742) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 85837127663780156267462668) (lf 1134990677303123992) (lf 9002947946860493013028) (lf 85837127663780156267462668)) (node (lf 12416622745) (lf 6641611578635998052380) (lf 12416622745) (lf 12416622745)) (node (lf 135804653068487) (lf 1130512367248523272) (lf 135804653068487) (lf 135804653068487)) (node (lf 8389566579) (lf 6493992579054663139336) (lf 8389566579) (lf 8389566579)))) (node (node (node (lf 7231862348606289805445) (lf 141304358904001) (lf 1153018271025725452) (lf 7231862348606289805445)) (node (lf 828759099600830600) (lf 1135002774548742190) (lf 8560172056890246201400) (lf 828759099600830600)) (node (lf 565315) (lf 918839882200645662) (lf 565315) (lf 565315)) (node (lf 106994141370981130044981282) (lf 1130500273559961622) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 95667109314694) (lf 3359031) (lf 9002839848374808018958) (lf 95667109314694)) (node (lf 8781505959783715651750) (lf 1144046257687216240) (lf 9076897076931306881104) (lf 8781505959783715651750)) (node (lf 128106595131529) (lf 7084360467899201519662) (lf 128106595131529) (lf 128106595131529)) (node (lf 16175145191) (lf 1098975076504469552) (lf 16175145191) (lf 16175145191))) (node (node (lf 118209782145171) (lf 3359091) (lf 8781587010278994346006) (lf 118209782145171)) (node (lf 9002857885867424645268) (lf 7896071238244798824472) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1712209) (lf 7896125303430559924288) (lf 1712209) (lf 1712209)) (node (lf 17114718439) (lf 1130534363923857512) (lf 17114718439) (lf 17114718439))) (node (node (lf 532511) (lf 900805692213452828) (lf 7674638259462424887334) (lf 532511)) (node (lf 1564851) (lf 7379517370382741323804) (lf 1564851) (lf 1564851)) (node (lf 1549291054145536024) (lf 698139315498287116) (lf 1549291054145536024) (lf 1549291054145536024)) (node (lf 7986667575) (lf 9002803816279254106120) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 10134610055) (lf 3350935) (lf 9002947933666353479692) (lf 10134610055)) (node (lf 8633859947400709554314) (lf 963877534855512118) (lf 9003056044246666379320) (lf 8633859947400709554314)) (node (lf 13758931077) (lf 1144026463994478622) (lf 13758931077) (lf 13758931077)) (node (lf 1876069) (lf 882795697320525860) (lf 1876069) (lf 1876069))) (node (node (lf 5436219405) (lf 3227973) (lf 9076842997451894620174) (lf 5436219405)) (node (lf 11216124835161333678124) (lf 783709901133430808) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 59928820162629) (lf 9371846805035894243374) (lf 59928820162629) (lf 59928820162629)) (node (lf 62129722466349) (lf 1098979474550980664) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 31337759301641) (lf 3506557) (lf 7231916400593078714404) (lf 31337759301641)) (node (lf 135802505339063) (lf 8855401009271242670104) (lf 135802505339063) (lf 135802505339063)) (node (lf 123709085556937) (lf 9298167929425630068808) (lf 123709085556937) (lf 123709085556937)) (node (lf 13577312605488510992432) (lf 140754334679156) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 1368227) (lf 95668450738206) (lf 9003074048749571244070) (lf 1368227)) (node (lf 4094074925) (lf 7896125283639350624284) (lf 4094074925) (lf 4094074925)) (node (lf 1826971) (lf 1130531059214909452) (lf 1826971) (lf 1826971)) (node (lf 974953) (lf 8781532959386884407304) (lf 974953) (lf 974953))))) (node (node (node (node (lf 1204359) (lf 114852565098911132447113276) (lf 1153055654153191432) (lf 1204359)) (node (lf 10847144912192639614982) (lf 139648916504606) (lf 9076680886557006659632) (lf 10847144912192639614982)) (node (lf 8523358271) (lf 1080958476085461022) (lf 8523358271) (lf 8523358271)) (node (lf 16980353229) (lf 1130511268139532302) (lf 16980353229) (lf 16980353229))) (node (node (lf 13624254603) (lf 3408159) (lf 7231862345302922264590) (lf 13624254603)) (node (lf 130304812916909) (lf 918844280247222339) (lf 1153049061109858372) (lf 130304812916909)) (node (lf 4899528773) (lf 7379508371979579588652) (lf 4899528773) (lf 4899528773)) (node (lf 1892455) (lf 891803996086911014) (lf 1892455) (lf 1892455))) (node (node (lf 10268876947) (lf 3359067) (lf 7674737328758622568468) (lf 10268876947)) (node (lf 16308953267) (lf 9371720692151699734552) (lf 16308953267) (lf 16308953267)) (node (lf 121509793800333) (lf 7896125296833490157620) (lf 121509793800333) (lf 121509793800333)) (node (lf 9298240007368016167116) (lf 140750642962500) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 101165338640520) (lf 900803493190197272) (lf 9002893903664964468772) (lf 101165338640520)) (node (lf 4362543157) (lf 1144000075715035164) (lf 4362543157) (lf 4362543157)) (node (lf 134155184259220) (lf 698140414741495816) (lf 134155184259220) (lf 134155184259220)) (node (lf 9445818464106941382832) (lf 9002650693891923230728) (lf 9445818464106941382832) (lf 9445818464106941382832)))) (node (node (node (lf 4630683653) (lf 141304358953183) (lf 7674584201973245181964) (lf 4630683653)) (node (lf 15637880999) (lf 1080971124496269356) (lf 9003056039848619868208) (lf 15637880999)) (node (lf 11806208975238779568176) (lf 1008905279020367902) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 794705) (lf 792718756500865044) (lf 794705) (lf 794705))) (node (node (lf 774704907278172292) (lf 3391789) (lf 7674638246268285353998) (lf 774704907278172292)) (node (lf 61026049777679) (lf 1135019264605519939) (lf 1153051260267364422) (lf 61026049777679)) (node (lf 5436416009) (lf 8265042159511796252716) (lf 5436416009) (lf 5436416009)) (node (lf 16040911047) (lf 882802294390292528) (lf 16040911047) (lf 16040911047))) (node (node (lf 47830836387863) (lf 3244397) (lf 7231916392896497319958) (lf 47830836387863)) (node (lf 99517816152213) (lf 8855247886883911794712) (lf 99517816152213) (lf 99517816152213)) (node (lf 16040681671) (lf 8265105215404137693238) (lf 16040681671) (lf 16040681671)) (node (lf 140203907735787) (lf 1130531063778312272) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 990895282651873428) (lf 85766403506204) (lf 8781695104366632828964) (lf 990895282651873428)) (node (lf 499763) (lf 7895990175650529263644) (lf 499763) (lf 499763)) (node (lf 999917328870719638) (lf 1130531058946473992) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 16980549875) (lf 9002749773083725561864) (lf 16980549875) (lf 16980549875)))) (node (node (node (lf 2617319431) (lf 141304224555201) (lf 9076626823570268815372) (lf 2617319431)) (node (lf 1044936280432230536) (lf 864790088998453300) (lf 9076680890955053170744) (lf 1044936280432230536)) (node (lf 1614019) (lf 1135012667535654942) (lf 1614019) (lf 1614019)) (node (lf 1876163) (lf 1130517865746268182) (lf 1876163) (lf 1876163))) (node (node (lf 5435940877) (lf 3359035) (lf 7674728318260832927758) (lf 5435940877)) (node (lf 8781505959233624260750) (lf 6346382606463792283672) (lf 9076861061328427384936) (lf 8781505959233624260750)) (node (lf 8560226109437932765320) (lf 7084369475098456277038) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16175145161) (lf 1130538758212337712) (lf 16175145161) (lf 16175145161))) (node (node (lf 963870386017198226) (lf 3408249) (lf 9076861016248450646038) (lf 963870386017198226)) (node (lf 65424767508503) (lf 9371810764144247308312) (lf 65424767508503) (lf 65424767508503)) (node (lf 6510223437) (lf 8265105220901695832128) (lf 6510223437) (lf 6510223437)) (node (lf 9372026984762366017710) (lf 140754334580840) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 6509797401) (lf 963856087936163868) (lf 1153018272770555942) (lf 6509797401)) (node (lf 1466539) (lf 7527136358968959959068) (lf 1466539) (lf 1466539)) (node (lf 778315) (lf 1130494775330652172) (lf 778315) (lf 778315)) (node (lf 140204310323383) (lf 7305739390291907379208) (lf 140204310323383) (lf 140204310323383)))) (node (node (node (lf 13355901063) (lf 3547567) (lf 8781713105571002810380) (lf 13355901063)) (node (lf 26941055082509) (lf 1144014371850010678) (lf 1153051259327840312) (lf 26941055082509)) (node (lf 12027736550504451858498) (lf 1144031961552699422) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 7852630117) (lf 1130517866685792292) (lf 7852630117) (lf 7852630117))) (node (node (lf 663601) (lf 3211591) (lf 1153052356020912142) (lf 663601)) (node (lf 12953460911) (lf 900803493189894168) (lf 12953460911) (lf 12953460911)) (node (lf 100344827939109294114947140) (lf 8855446057362144362542) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 139104396091627) (lf 1130538758749208632) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 3825410069) (lf 3408255) (lf 8707655926492527198244) (lf 3825410069)) (node (lf 135801968418983) (lf 9298167903037351002136) (lf 135801968418983) (lf 135801968418983)) (node (lf 1080987069898653896) (lf 9298167931624653324364) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 132507192107241) (lf 6493884492663606050824) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 29140078338053) (lf 105557613084702) (lf 9076897053841562697766) (lf 29140078338053)) (node (lf 8389107757) (lf 9371864809538799108124) (lf 8389107757) (lf 8389107757)) (node (lf 2056395) (lf 1071941932861472780) (lf 2056395) (lf 2056395)) (node (lf 7852597305) (lf 7674737322161552801800) (lf 7852597305) (lf 7852597305))))) (node (node (node (node (lf 1335435) (lf 9445872513900345131228) (lf 6789041407241773760524) (lf 1335435)) (node (lf 12282290311) (lf 810742495423397932) (lf 8707755012281399296048) (lf 12282290311)) (node (lf 4228243487) (lf 900815587817930782) (lf 4228243487) (lf 4228243487)) (node (lf 8523620447) (lf 1044920335231418382) (lf 8523620447) (lf 8523620447))) (node (node (lf 1155085) (lf 3178789) (lf 8781388847497343172622) (lf 1155085)) (node (lf 130304812884109) (lf 1080973872671359048) (lf 1153052359644790852) (lf 130304812884109)) (node (lf 57729796874311) (lf 9297969755648862617644) (lf 57729796874311) (lf 57729796874311)) (node (lf 7047274535) (lf 1130531060959739942) (lf 7047274535) (lf 7047274535))) (node (node (lf 99516339658901) (lf 3514795) (lf 9076861015148939018260) (lf 99516339658901)) (node (lf 31339638579237) (lf 7379481339386699038744) (lf 31339638579237) (lf 31339638579237)) (node (lf 8117504253868195217548) (lf 8855446060660679245876) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 9298226494919463764140) (lf 1044943975603830854) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 253979) (lf 963853888912908312) (lf 8560181053094384680996) (lf 253979)) (node (lf 106115288719541) (lf 7084324429206577840156) (lf 106115288719541) (lf 106115288719541)) (node (lf 1761367) (lf 1130494775062216712) (lf 1761367) (lf 1761367)) (node (lf 16577896691) (lf 6789068426640514777096) (lf 16577896691) (lf 16577896691)))) (node (node (node (lf 11074084997) (lf 9445881521099734106302) (lf 6789194529629104635916) (lf 11074084997)) (node (lf 15637815461) (lf 810743601377476654) (lf 1153051258790969392) (lf 15637815461)) (node (lf 141300197728433) (lf 864791188308672542) (lf 141300197728433) (lf 141300197728433)) (node (lf 123709958095056) (lf 891797948303196180) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 7527046286980775231620) (lf 3408175) (lf 9002803819577788989454) (lf 7527046286980775231620)) (node (lf 91277957943850287122169870) (lf 1144031961552699459) (lf 8707908152260916215888) (lf 91277957943850287122169870)) (node (lf 114912455614661) (lf 8265060173910305767468) (lf 114912455614661) (lf 114912455614661)) (node (lf 15503777959) (lf 936845489918836784) (lf 15503777959) (lf 15503777959))) (node (node (lf 84023517438318590189256710) (lf 3244399) (lf 8560117995003019984918) (lf 84023517438318590189256710)) (node (lf 101716973625493) (lf 7379517368183718068248) (lf 101716973625493) (lf 101716973625493)) (node (lf 16040648847) (lf 9371954895824997842998) (lf 16040648847) (lf 16040648847)) (node (lf 16175194343) (lf 1130534362313244752) (lf 16175194343) (lf 16175194343))) (node (node (lf 86441664369572064459407374) (lf 783715955829489692) (lf 9003074047650059616292) (lf 86441664369572064459407374)) (node (lf 417835) (lf 9371729701549977747484) (lf 417835) (lf 417835)) (node (lf 9076798001593970114710) (lf 1130534357481406472) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16443547829) (lf 7231871349203642138632) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 4764852231) (lf 1157564759124213952) (lf 8560172032700990390284) (lf 4764852231)) (node (lf 7181017131) (lf 1008913530995081268) (lf 8707755016679445807160) (lf 7181017131)) (node (lf 1613893) (lf 1008916274136809502) (lf 1613893) (lf 1613893)) (node (lf 1892547) (lf 1130534358420930582) (lf 1892547) (lf 1892547))) (node (node (lf 401423) (lf 3522875) (lf 8560181040999756775438) (lf 401423)) (node (lf 62125695688749) (lf 7379400274593406222360) (lf 1153052362329145452) (lf 62125695688749)) (node (lf 1663051) (lf 9371765740242601426990) (lf 1663051) (lf 1663051)) (node (lf 15906726091) (lf 1130511270958104632) (lf 15906726091) (lf 15906726091))) (node (node (lf 1253401) (lf 3539321) (lf 7231871364596804927524) (lf 1253401)) (node (lf 93696104730989123407855654) (lf 8855337958876459368472) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 7584096337) (lf 8855446067257749012544) (lf 7584096337) (lf 7584096337)) (node (lf 62129856946225) (lf 1130537662727225452) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 532505) (lf 1080953531236483100) (lf 1153029267886997542) (lf 532505)) (node (lf 2056363) (lf 9298023790048298139676) (lf 2056363) (lf 2056363)) (node (lf 1827037) (lf 1130504670935449612) (lf 1827037) (lf 1827037)) (node (lf 1144050111280365750) (lf 8781478916191355863048) (lf 1144050111280365750) (lf 1144050111280365750)))) (node (node (node (lf 4899151881) (lf 3293449) (lf 9076897039547911536652) (lf 4899151881)) (node (lf 90671650296583557193433100) (lf 900825483422752832) (lf 7674737355146901635140) (lf 90671650296583557193433100)) (node (lf 12027736550504384708614) (lf 1135039055815114782) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7852564517) (lf 1130533259848810532) (lf 7852564517) (lf 7852564517))) (node (node (lf 10134659219) (lf 3424585) (lf 6493992585651732906004) (lf 10134659219)) (node (lf 16174686381) (lf 1080947480969068568) (lf 16174686381) (lf 16174686381)) (node (lf 100344827939109294114897932) (lf 7896026217641687826484) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 139104127639725) (lf 936856485035114564) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 3825410069) (lf 3539327) (lf 1153018272636338212) (lf 3825410069)) (node (lf 7010591510958326464662) (lf 9372080980121890029592) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 16309215443) (lf 9371954913417183887446) (lf 16309215443) (lf 16309215443)) (node (lf 132507192074449) (lf 9002641686692668473352) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 10773348927598900822020) (lf 109955995164702) (lf 7674674293757002055728) (lf 10773348927598900822020)) (node (lf 12953559197) (lf 9371909845535072895004) (lf 12953559197) (lf 12953559197)) (node (lf 6510321741) (lf 1130538755796418572) (lf 6510321741) (lf 6510321741)) (node (lf 1024123) (lf 9002902895471056437256) (lf 1024123) (lf 1024123)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 2056435) (lf 8781587002582412951560) (lf 77978150488493595035746308)) (node (lf 15369412773) (lf 123156241842206) (lf 9076626843361478115376) (lf 15369412773)) (node (lf 12684992669) (lf 783720896249823262) (lf 12684992669) (lf 12684992669)) (node (lf 1843421) (lf 738675560569667598) (lf 1843421) (lf 1843421))) (node (node (lf 10268778629) (lf 3162391) (lf 6124994650483552600078) (lf 10268778629)) (node (lf 97318390292621) (lf 1008911880586788928) (lf 1153030369411907652) (lf 97318390292621)) (node (lf 118210990497927) (lf 7379481350381815316524) (lf 118210990497927) (lf 118210990497927)) (node (lf 15638241445) (lf 1130538757407031332) (lf 15638241445) (lf 15638241445))) (node (node (lf 7748434236364146507923) (lf 3490125) (lf 8707655917696434176020) (lf 7748434236364146507923)) (node (lf 3691421747) (lf 7084324427007554584600) (lf 3691421747) (lf 3691421747)) (node (lf 112713566560397) (lf 8265006135112823734324) (lf 112713566560397) (lf 112713566560397)) (node (lf 139104396091597) (lf 1130533261996294212) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 84122774184073) (lf 774708756306296856) (lf 8781478931584518651940) (lf 84122774184073)) (node (lf 9076653868811560468630) (lf 864776894657314844) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 16443400341) (lf 9372081028500401651824) (lf 16443400341) (lf 16443400341)) (node (lf 141303419347153) (lf 6493893499862860808200) (lf 141303419347153) (lf 141303419347153)))) (node (node (node (lf 872488965) (lf 2089087) (lf 9076437672385918910476) (lf 872488965)) (node (lf 12416508069) (lf 900827139401121836) (lf 8560226095687728234544) (lf 12416508069)) (node (lf 17114341567) (lf 1135002771930857502) (lf 17114341567) (lf 17114341567)) (node (lf 15101321431) (lf 1130537656418992142) (lf 15101321431) (lf 15101321431))) (node (node (lf 95118293049483) (lf 3162407) (lf 6789149494732342476814) (lf 95118293049483)) (node (lf 8707709974640019669132) (lf 1144024269602144328) (lf 1153035867104346182) (lf 8707709974640019669132)) (node (lf 5436416069) (lf 7527136367765052981292) (lf 5436416069) (lf 5436416069)) (node (lf 7986798631) (lf 1098969578946330662) (lf 7986798631) (lf 7986798631))) (node (node (lf 99516339626117) (lf 3178857) (lf 7231862349700968775702) (lf 99516339626117)) (node (lf 64325255864357) (lf 9297942723055982067736) (lf 64325255864357) (lf 64325255864357)) (node (lf 16040730827) (lf 8855301946572114755638) (lf 16040730827) (lf 16040730827)) (node (lf 69826572574767) (lf 1130534361642156102) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 1269899) (lf 1080953530968047640) (lf 8560226089090658467876) (lf 1269899)) (node (lf 12416639129) (lf 8855211860285916020764) (lf 12416639129) (lf 12416639129)) (node (lf 135804116164807) (lf 882790748243132424) (lf 135804116164807) (lf 135804116164807)) (node (lf 16309182643) (lf 7305586267904576503816) (lf 16309182643) (lf 16309182643)))) (node (node (node (lf 11074183301) (lf 141304359002337) (lf 8707655913298387664908) (lf 11074183301)) (node (lf 15637881009) (lf 1008901984982138926) (lf 1153056756349190192) (lf 15637881009)) (node (lf 1153027620231151792) (lf 1135007169977434142) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 843877) (lf 1130538756333289492) (lf 843877) (lf 843877))) (node (node (lf 3154370575) (lf 3375413) (lf 7674674275065304383502) (lf 3154370575)) (node (lf 131403519221903) (lf 1144037461594194016) (lf 9076861048134287851600) (lf 131403519221903)) (node (lf 128106595147913) (lf 9298167914032467279916) (lf 128106595147913) (lf 128106595147913)) (node (lf 7584161865) (lf 1130533260654116912) (lf 7584161865) (lf 7584161865))) (node (node (lf 100615582834823) (lf 3408241) (lf 9076680872263355498518) (lf 100615582834823)) (node (lf 9002857885867424759972) (lf 9371765728147973521432) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1071978771065159822) (lf 8855337980866691924032) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 17114718443) (lf 140754334384208) (lf 17114718443) (lf 17114718443))) (node (node (lf 253977) (lf 864776894858919964) (lf 6789194543922755797030) (lf 253977)) (node (lf 1548459) (lf 8264952078723155656732) (lf 1548459) (lf 1548459)) (node (lf 794697) (lf 140747891343368) (lf 794697) (lf 794697)) (node (lf 8523800679) (lf 7674638242969750470664) (lf 8523800679) (lf 8523800679)))) (node (node (node (lf 10134560903) (lf 3195139) (lf 8560226075896518934540) (lf 10134560903)) (node (lf 11745452171) (lf 900819991971561526) (lf 9002947957855609290808) (lf 11745452171)) (node (lf 11953940561512599404548) (lf 1008918473160097822) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1990851) (lf 1130494776941264932) (lf 1990851) (lf 1990851))) (node (node (lf 5435924489) (lf 3547567) (lf 1153035863346249742) (lf 5435924489)) (node (lf 62126769446957) (lf 9297861658262689251352) (lf 1153056760509939822) (lf 62126769446957)) (node (lf 1663115) (lf 9298023799943902789678) (lf 1663115) (lf 1663115)) (node (lf 62129722712109) (lf 1062950677531951160) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 1677910025) (lf 3416479) (lf 9076545771971115532324) (lf 1677910025)) (node (lf 135802102669491) (lf 8855355973274968883224) (lf 135802102669491) (lf 135802102669491)) (node (lf 15101206729) (lf 8265105225299742343240) (lf 15101206729) (lf 15101206729)) (node (lf 62129722695729) (lf 140754334629998) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 319523) (lf 94568939094046) (lf 9002947947960004640806) (lf 319523)) (node (lf 4362575917) (lf 8855337961075482624028) (lf 4362575917) (lf 4362575917)) (node (lf 1827027) (lf 936833944040112140) (lf 1827027) (lf 1827027)) (node (lf 7986913385) (lf 7674728314962298044424) (lf 7986913385) (lf 7986913385))))) (node (node (node (node (lf 1335429) (lf 14020088513050675347516) (lf 9003074032256896827400) (lf 1335429)) (node (lf 10846928735012479320070) (lf 131948912074782) (lf 8560172052492199690288) (lf 10846928735012479320070)) (node (lf 4362592311) (lf 918828887084204062) (lf 4362592311) (lf 4362592311)) (node (lf 1810637) (lf 1130500273023090702) (lf 1810637) (lf 1810637))) (node (node (lf 900803497552822404) (lf 3473693) (lf 6125057700878335901710) (lf 900803497552822404)) (node (lf 97318390243469) (lf 1080969471201927232) (lf 9002947964452679057476) (lf 97318390243469)) (node (lf 8486466154191170060422) (lf 8855220876281263800364) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16443547845) (lf 1130504672680280102) (lf 16443547845) (lf 16443547845))) (node (node (lf 10182836929063844724740) (lf 3178841) (lf 7305793440084505690132) (lf 10182836929063844724740)) (node (lf 12148170899) (lf 8264916047727113371672) (lf 12148170899) (lf 12148170899)) (node (lf 121510062301325) (lf 7527172400960118521908) (lf 121510062301325) (lf 121510062301325)) (node (lf 139104127590573) (lf 1130537660042870852) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 84122707067016) (lf 864780748853870616) (lf 7305793448880598712356) (lf 84122707067016)) (node (lf 3825655861) (lf 1008892084880654364) (lf 3825655861) (lf 3825655861)) (node (lf 16443285653) (lf 698136016694919176) (lf 16443285653) (lf 16443285653)) (node (lf 141303419314353) (lf 7674485120582419595272) (lf 141303419314353) (lf 141303419314353)))) (node (node (node (lf 2483134469) (lf 14093884496544365527102) (lf 6493992581253686394892) (lf 2483134469)) (node (lf 11879637129) (lf 1008900885470511148) (lf 9076734929752535203888) (lf 11879637129)) (node (lf 1144019871287656622) (lf 900818886352863262) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 17114587351) (lf 698140415546802196) (lf 17114587351) (lf 17114587351))) (node (node (lf 112710479093893) (lf 3309863) (lf 6789194530728616263694) (lf 112710479093893)) (node (lf 61026184060967) (lf 1080976068271767619) (lf 1153049061244076102) (lf 61026184060967)) (node (lf 4899512329) (lf 9298023798844391161900) (lf 4899512329) (lf 4899512329)) (node (lf 15638257863) (lf 828759098861748272) (lf 15638257863) (lf 15638257863))) (node (node (lf 6641530511650192507012) (lf 3342697) (lf 6494001593950499291158) (lf 6641530511650192507012)) (node (lf 93091568025198314593222676) (lf 7379508360984463310872) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 14027382927) (lf 9371846809433940754486) (lf 14027382927) (lf 14027382927)) (node (lf 13503521126143666995246) (lf 140750777180230) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 103914386137229) (lf 1144003925751349272) (lf 9076734923155465437220) (lf 103914386137229)) (node (lf 12953526425) (lf 7084333436405832597532) (lf 12953526425) (lf 12953526425)) (node (lf 135804653068439) (lf 936833943771676680) (lf 135804653068439) (lf 135804653068439)) (node (lf 7852679221) (lf 6789140484234552836104) (lf 7852679221) (lf 7852679221)))) (node (node (node (lf 1105927) (lf 141304358772929) (lf 7231952416195958210572) (lf 1105927)) (node (lf 1044936280432230564) (lf 1144009973803499566) (lf 8707746009480191049784) (lf 1044936280432230564)) (node (lf 581699) (lf 963875879145439262) (lf 581699) (lf 581699)) (node (lf 1892581) (lf 1130504671606538262) (lf 1892581) (lf 1892581))) (node (node (lf 1006739465) (lf 3408183) (lf 9076626824669780443150) (lf 1006739465)) (node (lf 8781442908838841073806) (lf 1144046255204073539) (lf 1153055658985029712) (lf 8781442908838841073806)) (node (lf 128107132035209) (lf 7527082325669036064814) (lf 128107132035209) (lf 128107132035209)) (node (lf 15638257865) (lf 1130537658700693552) (lf 15638257865) (lf 15638257865))) (node (node (lf 118209782145159) (lf 3424627) (lf 9002947939163911618582) (lf 118209782145159)) (node (lf 1499191) (lf 8265006119719660945432) (lf 1499191) (lf 1499191)) (node (lf 62127843418185) (lf 8265060184905422045248) (lf 62127843418185) (lf 62127843418185)) (node (lf 140203773452463) (lf 1130537662458789992) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 794655) (lf 918823944650850332) (lf 8707655927592038826022) (lf 794655)) (node (lf 1564843) (lf 7896026204447548293148) (lf 1564843) (lf 1564843)) (node (lf 778333) (lf 738675560435449868) (lf 778333) (lf 778333)) (node (lf 69826975031351) (lf 9076590792574226530312) (lf 69826975031351) (lf 69826975031351)))) (node (node (node (lf 11208351879) (lf 3449251) (lf 8707908114877520871436) (lf 11208351879)) (node (lf 1417261) (lf 1008906383028650038) (lf 9076843020541638803512) (lf 1417261)) (node (lf 15369543813) (lf 1008923970718318622) (lf 15369543813) (lf 15369543813)) (node (lf 7315726437) (lf 891802896575283236) (lf 7315726437) (lf 7315726437))) (node (node (lf 401417) (lf 3293509) (lf 9003074035555431710734) (lf 401417)) (node (lf 11879702701) (lf 810731499300306968) (lf 11879702701) (lf 11879702701)) (node (lf 44535388872717) (lf 8265060175009817395246) (lf 44535388872717) (lf 44535388872717)) (node (lf 68726792233005) (lf 1130537659237564472) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 1677910025) (lf 3539325) (lf 7305703376888051138596) (lf 1677910025)) (node (lf 101717107859607) (lf 9298122867041077215256) (lf 101717107859607) (lf 101717107859607)) (node (lf 132505178579145) (lf 9371954905720602493000) (lf 132505178579145) (lf 132505178579145)) (node (lf 13577312605488510795824) (lf 140753998405750) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 1400995) (lf 98966985670686) (lf 9076861025044543668262) (lf 1400995)) (node (lf 4094074909) (lf 8265060165114212745244) (lf 4094074909) (lf 4094074909)) (node (lf 1728715) (lf 1062926485121359884) (lf 1728715) (lf 1728715)) (node (lf 7986815033) (lf 9002893888271801679880) (lf 7986815033) (lf 7986815033))))) (node (node (node (node (lf 1335431) (lf 141304224719085) (lf 1153056753664835592) (lf 1335431)) (node (lf 12282355879) (lf 783720904101576748) (lf 1153029268558086192) (lf 12282355879)) (node (lf 4228309039) (lf 1135001672419213342) (lf 4228309039) (lf 4228309039)) (node (lf 14832738461) (lf 1130512367651176462) (lf 14832738461) (lf 14832738461))) (node (node (lf 11476787339) (lf 3440927) (lf 7305649321597894688782) (lf 11476787339)) (node (lf 130304007577741) (lf 963880277192015939) (lf 9003074065242245660740) (lf 130304007577741)) (node (lf 57729259987013) (lf 7527082324569524437036) (lf 57729259987013) (lf 57729259987013)) (node (lf 7449944167) (lf 1130512369261789222) (lf 7449944167) (lf 7449944167))) (node (node (lf 99516339626131) (lf 3391835) (lf 8560181044298291658772) (lf 99516339626131)) (node (lf 16308920467) (lf 6641611576436974796824) (lf 16308920467) (lf 16308920467)) (node (lf 130305886822541) (lf 8855355988668131672116) (lf 130305886822541) (lf 130305886822541)) (node (lf 9298240007368016167084) (lf 140754334285892) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 101165338624136) (lf 900827138058944536) (lf 9076680879959936892964) (lf 101165338624136)) (node (lf 3825639449) (lf 6420241642551826022428) (lf 3825639449) (lf 3825639449)) (node (lf 134154513055892) (lf 738675560167014408) (lf 134154513055892) (lf 134154513055892)) (node (lf 9445818463007429755056) (lf 9076437670186895654920) (lf 9445818463007429755056) (lf 9445818463007429755056)))) (node (node (node (lf 4630814725) (lf 141304358887647) (lf 9002749775282748817420) (lf 4630814725)) (node (lf 15637733513) (lf 1135001675037114412) (lf 9076843016143592292400) (lf 15637733513)) (node (lf 141300197744825) (lf 1080962874132037662) (lf 141300197744825) (lf 141300197744825)) (node (lf 141302345490641) (lf 1130504671472320532) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 918820095354028164) (lf 3440941) (lf 8560081961807954444302) (lf 918820095354028164)) (node (lf 91276186993368266130636814) (lf 1008923977362178134) (lf 1153052359779008582) (lf 91276186993368266130636814)) (node (lf 57729796874249) (lf 8855337969871575646252) (lf 57729796874249) (lf 57729796874249)) (node (lf 16040911015) (lf 1130511270421233712) (lf 16040911015) (lf 16040911015))) (node (node (lf 47832447000599) (lf 3309933) (lf 9002803823975835500566) (lf 47832447000599)) (node (lf 134702322573477) (lf 9297969744653746339864) (lf 134702322573477) (lf 134702322573477)) (node (lf 13624729743) (lf 8855401025763917086774) (lf 13624729743) (lf 13624729743)) (node (lf 16175194347) (lf 1062963871671484496) (lf 16175194347) (lf 16175194347))) (node (node (lf 990895282651873420) (lf 107212852936732) (lf 9003056033251550101540) (lf 990895282651873420)) (node (lf 499755) (lf 8264925057125391384604) (lf 499755) (lf 499755)) (node (lf 1108007568553951382) (lf 1062934733338279944) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16443662517) (lf 1153011673687425032) (lf 16443662517) (lf 16443662517)))) (node (node (node (lf 4764803079) (lf 141303419248833) (lf 1153022669072302092) (lf 4764803079)) (node (lf 1044936280432214152) (lf 918833290969448500) (lf 1153029269094957112) (lf 1044936280432214152)) (node (lf 1630403) (lf 1144019866924613662) (lf 1630403) (lf 1630403)) (node (lf 1876131) (lf 1130531059885998102) (lf 1876131) (lf 1876131))) (node (node (lf 122889) (lf 3391803) (lf 8560172033800502018062) (lf 122889)) (node (lf 1450033) (lf 6420169582758764707864) (lf 9076897090125446414440) (lf 1450033)) (node (lf 1044945627757707400) (lf 7379517380278345973806) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 1080992019110461640) (lf 140749300785200) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 7896026202252887867526) (lf 3424633) (lf 9076897045045469675542) (lf 7896026202252887867526)) (node (lf 30239992635415) (lf 7527172385566955733016) (lf 30239992635415) (lf 30239992635415)) (node (lf 7583965261) (lf 8855401031261475225664) (lf 7583965261) (lf 7583965261)) (node (lf 1974385) (lf 1071986464089030764) (lf 1974385) (lf 1974385))) (node (node (lf 532509) (lf 1008895937198424092) (lf 1153022670817132582) (lf 532509)) (node (lf 1466523) (lf 7896071240443822080028) (lf 1466523) (lf 1466523)) (node (lf 778267) (lf 792718755963994124) (lf 778267) (lf 778267)) (node (lf 140204310192311) (lf 7674674271766769500168) (lf 140204310192311) (lf 140204310192311)))) (node (node (node (lf 13356032135) (lf 3178761) (lf 9003074034455920082956) (lf 13356032135)) (node (lf 59926672416805) (lf 1144021519950659638) (lf 1153052358839484472) (lf 59926672416805)) (node (lf 12027664485213765386246) (lf 1080987063388209182) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 7315693637) (lf 1044925283906158628) (lf 7315693637) (lf 7315693637))) (node (node (lf 10035389090457404407816) (lf 3260743) (lf 9076897040647423164430) (lf 10035389090457404407816)) (node (lf 16174686383) (lf 918817891967811608) (lf 16174686383) (lf 16174686383)) (node (lf 100344237589254090412032012) (lf 9298167915131978907694) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 132507057873101) (lf 140754334187576) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 204821) (lf 3441023) (lf 8781442902787499622436) (lf 204821)) (node (lf 135801968418967) (lf 9371954879332323426328) (lf 135801968418967) (lf 135801968418967)) (node (lf 1761491) (lf 9372026965513663807564) (lf 1761491) (lf 1761491)) (node (lf 141303419363565) (lf 6789032397843495747592) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 55528894341157) (lf 107215269134366) (lf 1153055656166457382) (lf 55528894341157)) (node (lf 8389107741) (lf 8265105201110486532124) (lf 8389107741) (lf 8389107741)) (node (lf 1663131) (lf 1098963530625744908) (lf 1663131) (lf 1663131)) (node (lf 958521) (lf 8560181037701221892104) (lf 958521) (lf 958521))))) (node (node (node (node (lf 1597579) (lf 9445872513900345131196) (lf 7231763265011608305676) (lf 1597579)) (node (lf 100617059360903) (lf 819749701120606252) (lf 8781541988576371720240) (lf 100617059360903)) (node (lf 8523341871) (lf 918829986595848222) (lf 8523341871) (lf 8523341871)) (node (lf 6510338079) (lf 1130531059349127182) (lf 6510338079) (lf 6510338079))) (node (node (lf 3020136461) (lf 3195173) (lf 9002749776382260445198) (lf 3020136461)) (node (lf 6936768500368374268044) (lf 1080973869248479299) (lf 1153055658179723332) (lf 6936768500368374268044)) (node (lf 44535120453641) (lf 9371756731943835041836) (lf 44535120453641) (lf 44535120453641)) (node (lf 7986864231) (lf 1062940781927301158) (lf 7986864231) (lf 7986864231))) (node (node (lf 10537345173) (lf 3162467) (lf 1153055654958497812) (lf 10537345173)) (node (lf 31339638579221) (lf 7527055291976643887128) (lf 31339638579221) (lf 31339638579221)) (node (lf 8707854109071898132620) (lf 9298167918430513791028) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 9298240007367613317292) (lf 1130531063107223622) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 221203) (lf 1008889885857439768) (lf 8707755005684329529380) (lf 221203)) (node (lf 12416639157) (lf 7379472334386467536924) (lf 12416639157) (lf 12416639157)) (node (lf 7986667591) (lf 792718755695558664) (lf 7986667591) (lf 7986667591)) (node (lf 16443662547) (lf 8707529810309797806088) (lf 16443662547) (lf 16443662547)))) (node (node (node (lf 13221568645) (lf 9445881521099733975230) (lf 7231916387398939181068) (lf 13221568645)) (node (lf 12416491657) (lf 819750800632234030) (lf 9076870037741356564528) (lf 12416491657)) (node (lf 141300197695665) (lf 900819985864507422) (lf 141300197695665) (lf 141300197695665)) (node (lf 140752589668572) (lf 936833944576983060) (lf 140752589668572) (lf 140752589668572))) (node (node (lf 918828892453707908) (lf 3457327) (lf 9076590795872761413646) (lf 918828892453707908)) (node (lf 91277957943850287122137102) (lf 1080987066810892384) (lf 9003056057440805912656) (lf 91277957943850287122137102)) (node (lf 128106595147973) (lf 9371864818334892130348) (lf 128106595147973) (lf 128106595147973)) (node (lf 9076870068535266164902) (lf 1130517867491098672) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 84023517546404981246148614) (lf 3285391) (lf 9076626829067826954262) (lf 84023517546404981246148614)) (node (lf 134702591025317) (lf 7896026202248525037592) (lf 134702591025317) (lf 134702591025317)) (node (lf 16040845455) (lf 9372026953419035902006) (lf 16040845455) (lf 16040845455)) (node (lf 132507192058031) (lf 1098992668690514000) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 2080612377) (lf 878297595318222876) (lf 9076861023945032040484) (lf 2080612377)) (node (lf 417819) (lf 7084360458003596869660) (lf 417819) (lf 417819)) (node (lf 794711) (lf 1098963530357309448) (lf 794711) (lf 794711)) (node (lf 1135041812513980596) (lf 7305658325498614562824) (lf 1135041812513980596) (lf 1135041812513980596)))) (node (node (node (lf 2617434119) (lf 1157564758318907584) (lf 9002893890470824935436) (lf 2617434119)) (node (lf 3154468875) (lf 1080962877555081268) (lf 9076689898154307928120) (lf 3154468875)) (node (lf 42336097181701) (lf 1080973869248479262) (lf 42336097181701) (lf 42336097181701)) (node (lf 1892515) (lf 1130537656955863062) (lf 1892515) (lf 1892515))) (node (node (lf 663567) (lf 3350935) (lf 8560226076996030562318) (lf 663567)) (node (lf 4362477615) (lf 7526974227183351070744) (lf 9076897092324469669996) (lf 4362477615)) (node (lf 1679563) (lf 7379562416274619760686) (lf 1679563) (lf 1679563)) (node (lf 15906726059) (lf 1130512370469748792) (lf 15906726059) (lf 15906726059))) (node (node (lf 1677910037) (lf 3187075) (lf 7674593222366639472676) (lf 1677910037)) (node (lf 93696104730989123407855638) (lf 9298059816646293913624) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 12396716473473078755400) (lf 9298167925027583557696) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 62129856913489) (lf 1108015261108060268) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 794649) (lf 1080949679992627228) (lf 7674737338654227218470) (lf 794649)) (node (lf 2056347) (lf 9371810766343270563868) (lf 2056347) (lf 2056347)) (node (lf 1810643) (lf 882790748511567884) (lf 1810643) (lf 1810643)) (node (lf 1144050111280234678) (lf 9002839845076273135624) (lf 1144050111280234678) (lf 1144050111280234678)))) (node (node (node (lf 9740205143286557491204) (lf 3326217) (lf 6051198666989325418510) (lf 9740205143286557491204)) (node (lf 90673421238059478307651620) (lf 918839888039215168) (lf 8560181070686570725444) (lf 90673421238059478307651620)) (node (lf 14430052551) (lf 1144052852273938462) (lf 14430052551) (lf 14430052551)) (node (lf 6778560549) (lf 1071946881670430756) (lf 6778560549) (lf 6778560549))) (node (node (lf 12013707411) (lf 3375437) (lf 6789140490831622602772) (lf 12013707411)) (node (lf 132504104607917) (lf 1134990677302820888) (lf 132504104607917) (lf 132504104607917)) (node (lf 114912724082885) (lf 8264961099116549947444) (lf 114912724082885) (lf 114912724082885)) (node (lf 130307900154029) (lf 1130517868833275972) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 3825410057) (lf 734172511369134104) (lf 7305739405685070168100) (lf 3825410057)) (node (lf 9076653869361651925158) (lf 774704900767727644) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14430134419) (lf 9298239994716249522262) (lf 14430134419) (lf 14430134419)) (node (lf 141303419363537) (lf 9076428662987640897544) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 12148121765) (lf 112155286855710) (lf 8560118009296671146032) (lf 12148121765)) (node (lf 16980123837) (lf 8855446047466539712540) (lf 16980123837) (lf 16980123837)) (node (lf 8389402717) (lf 140747891376140) (lf 8389402717) (lf 8389402717)) (node (lf 1040507) (lf 9076689871766028861448) (lf 1040507) (lf 1040507)))))) (node (node (node (node (node (lf 1106053) (lf 2056427) (lf 9076734907762302648328) (lf 1106053)) (node (lf 8412526040113556504708) (lf 123151745310750) (lf 1153022671488221232) (lf 8412526040113556504708)) (node (lf 16980091053) (lf 810742494416699422) (lf 16980091053) (lf 16980091053)) (node (lf 15101305037) (lf 747682759824424974) (lf 15101305037) (lf 15101305037))) (node (node (lf 110511187370117) (lf 3277079) (lf 6493929531958414721038) (lf 110511187370117)) (node (lf 130304007577771) (lf 1008911876090257472) (lf 8560226106682844512324) (lf 130304007577771)) (node (lf 15503909063) (lf 7527055302971760164908) (lf 15503909063) (lf 15503909063)) (node (lf 16443613413) (lf 140754334023716) (lf 16443613413) (lf 16443613413))) (node (node (lf 1220629) (lf 3539277) (lf 9002803822876323872788) (lf 1220629)) (node (lf 3557187603) (lf 7379472332187444281368) (lf 3557187603) (lf 3557187603)) (node (lf 130305886871693) (lf 8855301945472603127860) (lf 130305886871693) (lf 130305886871693)) (node (lf 139104396091565) (lf 1071964473856475204) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 101715094462613) (lf 783715955561054232) (lf 9002839860469435924516) (lf 101715094462613)) (node (lf 1515577) (lf 900805692213149724) (lf 1515577) (lf 1515577)) (node (lf 16443482309) (lf 129752774959212) (lf 16443482309) (lf 16443482309)) (node (lf 141303419347121) (lf 6789041405042750504968) (lf 141303419347121) (lf 141303419347121)))) (node (node (node (lf 1409359877) (lf 14093884496544902529118) (lf 6493920523659648335884) (lf 1409359877)) (node (lf 11208532105) (lf 918828892922937388) (lf 8707800048277673082928) (lf 11208532105)) (node (lf 12819292335) (lf 1144009971319816222) (lf 12819292335) (lf 12819292335)) (node (lf 1843423) (lf 1130538755930636302) (lf 1843423) (lf 1843423))) (node (node (lf 112710479093899) (lf 3211559) (lf 7674593210272011567118) (lf 112710479093899)) (node (lf 8707709976289488437388) (lf 963882476215304259) (lf 8707908146763358076998) (lf 8707709976289488437388)) (node (lf 57729796874309) (lf 7896071249239915102252) (lf 57729796874309) (lf 57729796874309)) (node (lf 6912794663) (lf 1130537658029604902) (lf 6912794663) (lf 6912794663))) (node (node (lf 10537312389) (lf 3211625) (lf 7305649325995941199894) (lf 10537312389)) (node (lf 64324987297813) (lf 9371729699350954491928) (lf 64324987297813) (lf 64324987297813)) (node (lf 14027415695) (lf 9371810780636921724982) (lf 14027415695) (lf 14027415695)) (node (lf 69826438291503) (lf 1098987171132375110) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1286173) (lf 1080947480969371672) (lf 8707800041680603316260) (lf 1286173)) (node (lf 12953526453) (lf 9297933718055750565916) (lf 12953526453) (lf 12953526453)) (node (lf 118211661586583) (lf 1130511267736879112) (lf 118211661586583) (lf 118211661586583)) (node (lf 9224480056519836713138) (lf 8781325793804024987656) (lf 9224480056519836713138) (lf 9224480056519836713138)))) (node (node (node (lf 13221666949) (lf 141304359002305) (lf 9002803818478277361676) (lf 13221666949)) (node (lf 15637815433) (lf 1080959579020197934) (lf 7305793459875714990136) (lf 15637815433)) (node (lf 1153027620231119024) (lf 1144014369366392862) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 876645) (lf 1130494776001740822) (lf 876645) (lf 876645))) (node (node (lf 11745222795) (lf 3391797) (lf 8560117990604973473806) (lf 11745222795)) (node (lf 131403384938639) (lf 1135039058432458864) (lf 1153051260938453072) (lf 131403384938639)) (node (lf 128107132035269) (lf 9372026947921477763116) (lf 128107132035269) (lf 128107132035269)) (node (lf 13282160193960349040712) (lf 1071953478740197424) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 118207768879239) (lf 3457393) (lf 8560181045397803286550) (lf 118207768879239)) (node (lf 9002857885867424759956) (lf 7379562404179991855128) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1071978771065127054) (lf 9298059838636526469184) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 140203773485231) (lf 1062977065811017832) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 4362330137) (lf 878307490923020316) (lf 7231916401692590342182) (lf 4362330137)) (node (lf 1548443) (lf 8855247889082935050268) (lf 1548443) (lf 1548443)) (node (lf 794649) (lf 140754333794312) (lf 794649) (lf 794649)) (node (lf 8523800663) (lf 8707655911099364409352) (lf 8523800663) (lf 8523800663)))) (node (node (node (lf 11208302727) (lf 3219847) (lf 8707800028486463782924) (lf 11208302727)) (node (lf 15772016811) (lf 900819985864613942) (lf 9076734934150581715000) (lf 15772016811)) (node (lf 13758963909) (lf 1080976068271767582) (lf 13758963909) (lf 13758963909)) (node (lf 1990819) (lf 792723704772952100) (lf 1990819) (lf 1990819))) (node (node (lf 401421) (lf 3178821) (lf 8707908115977032499214) (lf 401421)) (node (lf 7583703085) (lf 9371648634557661675544) (lf 1153056760912593012) (lf 7583703085)) (node (lf 15772246155) (lf 7527172397661583638574) (lf 15772246155) (lf 15772246155)) (node (lf 68727060930637) (lf 1130533261190987832) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 3825410071) (lf 3441021) (lf 1153012775078117412) (lf 3825410071)) (node (lf 105015777091751) (lf 9371864807339775852568) (lf 105015777091751) (lf 105015777091751)) (node (lf 16174948553) (lf 8855401035659521736776) (lf 16174948553) (lf 16174948553)) (node (lf 62129722499121) (lf 1108019659154571380) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 352291) (lf 94562496643102) (lf 1153035864956862502) (lf 352291)) (node (lf 4362575901) (lf 9298059818845317169180) (lf 4362575901) (lf 4362575901)) (node (lf 1827019) (lf 1130517865075179532) (lf 1827019) (lf 1827019)) (node (lf 974965) (lf 8560172030501967134728) (lf 974965) (lf 974965))))) (node (node (node (node (lf 1597573) (lf 14020088513050675216444) (lf 9076861008551869251592) (lf 1597573)) (node (lf 10847144912193109418018) (lf 138549404860446) (lf 8707746005082144538672) (lf 10847144912193109418018)) (node (lf 4362592303) (lf 963864884028997662) (lf 4362592303) (lf 4362592303)) (node (lf 2072797) (lf 1130504671069667342) (lf 2072797) (lf 2072797))) (node (node (lf 9597722763) (lf 3490077) (lf 6493992582353198022670) (lf 9597722763)) (node (lf 130304007577765) (lf 1135012670153392192) (lf 1153035866970128452) (lf 130304007577765)) (node (lf 1646665) (lf 9371729710346070769708) (lf 1646665) (lf 1646665)) (node (lf 16443547813) (lf 882796796832153638) (lf 16443547813) (lf 16443547813))) (node (node (lf 86321931657363) (lf 3211609) (lf 8560172037099036901396) (lf 86321931657363)) (node (lf 16308936883) (lf 8855211858086892765208) (lf 16308936883) (lf 16308936883)) (node (lf 130306155323533) (lf 8265042163909842763828) (lf 130306155323533) (lf 130306155323533)) (node (lf 130307497500845) (lf 1107993270875504708) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 101165338640532) (lf 864774695835664408) (lf 7674728330355460833316) (lf 101165338640532)) (node (lf 4362543159) (lf 1080949679992324124) (lf 4362543159) (lf 4362543159)) (node (lf 134155184259268) (lf 1130481580922486792) (lf 134155184259268) (lf 134155184259268)) (node (lf 141303419117745) (lf 8707502788712033533960) (lf 141303419117745) (lf 141303419117745)))) (node (node (node (lf 4630618117) (lf 115457101795695841518534718) (lf 6789140486433576091660) (lf 4630618117)) (node (lf 15637815463) (lf 1080958479508570156) (lf 1153035865627951152) (lf 15637815463)) (node (lf 1581121) (lf 918833285130780702) (lf 1581121) (lf 1581121)) (node (lf 2089183) (lf 738675560972320788) (lf 2089183) (lf 2089183))) (node (node (lf 112711552835717) (lf 3326247) (lf 7231916388498450808846) (lf 112711552835717)) (node (lf 61026184060943) (lf 1080976073842098252) (lf 9003074066341757288518) (lf 61026184060943)) (node (lf 57729259970569) (lf 7527172396562072010796) (lf 57729259970569) (lf 57729259970569)) (node (lf 15638257831) (lf 828759096714264624) (lf 15638257831) (lf 15638257831))) (node (node (lf 1237015) (lf 3178861) (lf 7305658333195195957270) (lf 1237015)) (node (lf 101716973740181) (lf 7896017195049270280216) (lf 101716973740181) (lf 101716973740181)) (node (lf 14966988943) (lf 8265060179407863906358) (lf 14966988943) (lf 14966988943)) (node (lf 13503584177088541540398) (lf 140754334302278) (lf 13503584177088541540398) (lf 13503584177088541540398))) (node (node (lf 846763051944411276) (lf 1144021517937393688) (lf 1153035864822644772) (lf 846763051944411276)) (node (lf 864792845495992472) (lf 7379481341585722294300) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 135804116066455) (lf 1130517864806744072) (lf 135804116066455) (lf 135804116066455)) (node (lf 8389566517) (lf 7305649318299359805448) (lf 8389566517) (lf 8389566517)))) (node (node (node (lf 1006706695) (lf 141304224686305) (lf 7305739392490930634764) (lf 1006706695)) (node (lf 1044931881714614408) (lf 819754099167117364) (lf 8781532985775163473976) (lf 1044931881714614408)) (node (lf 614467) (lf 1008911876090232862) (lf 614467) (lf 614467)) (node (lf 1925349) (lf 1130511268676403222) (lf 1925349) (lf 1925349))) (node (node (lf 122893) (lf 3424567) (lf 1153022669206519822) (lf 122893)) (node (lf 8781505959783715651726) (lf 1144052854756982908) (lf 8781713156148537688168) (lf 8781505959783715651726)) (node (lf 1044949476249747652) (lf 8264952088618760306734) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 16175145189) (lf 1107982273275625499) (lf 16175145189) (lf 16175145189))) (node (node (lf 819738705199775878) (lf 3252619) (lf 1153035863883120662) (lf 819738705199775878)) (node (lf 31339772698647) (lf 8855301930079440338968) (lf 31339772698647) (lf 31339772698647)) (node (lf 5436448841) (lf 8855355995265201438784) (lf 5436448841) (lf 5436448841)) (node (lf 16040911023) (lf 1108013062084804712) (lf 16040911023) (lf 16040911023))) (node (node (lf 6510092319) (lf 918820090991370268) (lf 9002803832771928522790) (lf 6510092319)) (node (lf 1564827) (lf 8264961085922410414108) (lf 1564827) (lf 1564827)) (node (lf 761931) (lf 1130493675819008012) (lf 761931) (lf 761931)) (node (lf 140204310421687) (lf 1153018270757289992) (lf 140204310421687) (lf 140204310421687)))) (node (node (node (lf 13355835527) (lf 3482023) (lf 9003056020057410568204) (lf 13355835527)) (node (lf 26941055131685) (lf 1080963977066709046) (lf 9003074058645175894072) (lf 26941055131685)) (node (lf 8412634141899923931268) (lf 1080981565829988382) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7047258181) (lf 1130512369127571492) (lf 7047258181) (lf 7047258181))) (node (node (lf 663561) (lf 3342661) (lf 9076861011850404134926) (lf 663561)) (node (lf 106114751783085) (lf 819738698689265688) (lf 106114751783085) (lf 106114751783085)) (node (lf 59928820162573) (lf 8855401021365870575662) (lf 59928820162573) (lf 59928820162573)) (node (lf 110016824881924623630630988) (lf 1107986671322202139) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 3825410071) (lf 3359103) (lf 7674638258362913259556) (lf 3825410071)) (node (lf 135802102669479) (lf 9371909843336049639448) (lf 135802102669479) (lf 135802102669479)) (node (lf 132506252353741) (lf 8855401037858544992332) (lf 132506252353741) (lf 132506252353741)) (node (lf 13577312605488242360368) (lf 140754334695542) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 1466531) (lf 100066497314846) (lf 1153051258119880742) (lf 1466531)) (node (lf 8389107765) (lf 8855355975473992138780) (lf 8389107765) (lf 8389107765)) (node (lf 2056403) (lf 1062934733606715404) (lf 2056403) (lf 2056403)) (node (lf 974905) (lf 9076680864566774104072) (lf 974905) (lf 974905))))) (node (node (node (node (lf 1597575) (lf 141304224653533) (lf 6051171644292049518604) (lf 1597575)) (node (lf 11745419399) (lf 878297596391964716) (lf 7674737344151785357360) (lf 11745419399)) (node (lf 4228309023) (lf 810743593928343582) (lf 4228309023) (lf 4228309023)) (node (lf 16980353181) (lf 936833944174329870) (lf 16980353181) (lf 16980353181))) (node (node (lf 13624270987) (lf 3490079) (lf 7674584203072756809742) (lf 13624270987)) (node (lf 130304812884133) (lf 963880284506996808) (lf 9076861041537218084932) (lf 130304812884133)) (node (lf 40136939708425) (lf 8264952087519248678956) (lf 40136939708425) (lf 40136939708425)) (node (lf 7986815079) (lf 936839992360697894) (lf 7986815079) (lf 7986815079))) (node (node (lf 10537312403) (lf 3473755) (lf 8707908119275567382548) (lf 10537312403)) (node (lf 8929043885775664726162) (lf 6715398552731947221016) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 130306960629901) (lf 9298077846437966217268) (lf 130306960629901) (lf 130306960629901)) (node (lf 8855504637150434525356) (lf 936857584546742342) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 1269787) (lf 918817891968114712) (lf 1153029267752779812) (lf 1269787)) (node (lf 4362543129) (lf 6641602571436743295004) (lf 4362543129) (lf 4362543129)) (node (lf 1098999269451923604) (lf 1130493675550572552) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 1990771) (lf 1152999579059339272) (lf 1990771) (lf 1990771)))) (node (node (node (lf 9463472261) (lf 141304358887615) (lf 7674593209172499939340) (lf 9463472261)) (node (lf 12416589989) (lf 1135014320024813612) (lf 9003074054247129382960) (lf 12416589989)) (node (lf 141300197744817) (lf 1135006070465789982) (lf 141300197744817) (lf 141300197744817)) (node (lf 141302345474257) (lf 882790749048438804) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 918828891447050372) (lf 3457325) (lf 8707655914397899292686) (lf 918828891447050372)) (node (lf 91277957943850287122169894) (lf 1080981565829988419) (lf 9076897071433748742214) (lf 91277957943850287122169894)) (node (lf 7047028745) (lf 9371846803936382615596) (lf 7047028745) (lf 7047028745)) (node (lf 16577781959) (lf 891809493645049904) (lf 16577781959) (lf 16577781959))) (node (node (lf 47830836371475) (lf 3162479) (lf 9076590800270807924758) (lf 47830836371475)) (node (lf 134702322573461) (lf 9371756720948718764056) (lf 134702322573461) (lf 134702322573461)) (node (lf 16040681615) (lf 9371909859828724056118) (lf 16040681615) (lf 16040681615)) (node (lf 132507192090799) (lf 1130533262801600592) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 8117414155484147122316) (lf 774708756574732316) (lf 9076843009546522525732) (lf 8117414155484147122316)) (node (lf 516147) (lf 8855220867485170778140) (lf 516147) (lf 516147)) (node (lf 1108003719927611542) (lf 1130533257969762312) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 16980549861) (lf 6494001586253917896712) (lf 16980549861) (lf 16980549861)))) (node (node (node (lf 1543626759) (lf 1157564759124345056) (lf 7305793435686459179020) (lf 1543626759)) (node (lf 1400875) (lf 918833285130903604) (lf 7674737348549831868472) (lf 1400875)) (node (lf 1663171) (lf 918844280247222302) (lf 1663171) (lf 1663171)) (node (lf 1925351) (lf 1062934734277804054) (lf 1925351) (lf 1925351))) (node (node (lf 3288457225) (lf 3473723) (lf 9002893891570336563214) (lf 3288457225)) (node (lf 35737416622125) (lf 6641530511643681980440) (lf 9003083094431732973676) (lf 35737416622125)) (node (lf 1044949476249747592) (lf 7896026214343152943150) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 7449976939) (lf 140754334122032) (lf 7449976939) (lf 7449976939))) (node (node (lf 963870386017198214) (lf 3449251) (lf 6494001601647080685604) (lf 963870386017198214)) (node (lf 65424633258023) (lf 7896107267041817853976) (lf 65424633258023) (lf 65424633258023)) (node (lf 62128917192777) (lf 9298122889031309770816) (lf 62128917192777) (lf 62128917192777)) (node (lf 62129856946281) (lf 1130534364192292972) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 794653) (lf 1008892084880957468) (lf 7305793449980110340134) (lf 794653)) (node (lf 2056371) (lf 8265006121918684200988) (lf 2056371) (lf 2056371)) (node (lf 680011) (lf 1130500272888872972) (lf 680011) (lf 680011)) (node (lf 135805189939383) (lf 8560117987306438590472) (lf 135805189939383) (lf 135805189939383)))) (node (node (node (lf 1122313) (lf 3211529) (lf 9076861010750892507148) (lf 1122313)) (node (lf 59926672416781) (lf 900825483422728227) (lf 9076897063737167347768) (lf 59926672416781)) (node (lf 12027736542807803314182) (lf 1135030259721961502) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 7315693605) (lf 1130531060825522212) (lf 7315693605) (lf 7315693605))) (node (node (lf 1204243) (lf 3293511) (lf 1153055654555844622) (lf 1204243)) (node (lf 132504104607919) (lf 963853888912605208) (lf 132504104607919) (lf 132504104607919)) (node (lf 100344827885064449117683724) (lf 9371954891426951331886) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 132507057873069) (lf 891820488761327684) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 31337759285257) (lf 3473791) (lf 9002803831672416895012) (lf 31337759285257)) (node (lf 135802505322663) (lf 9298239960631389061144) (lf 135802505322663) (lf 135802505322663)) (node (lf 1990867) (lf 9372081008709192351820) (lf 1990867) (lf 1990867)) (node (lf 132507192107217) (lf 7674476113383164837896) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 10773132750418740527108) (lf 109955994902558) (lf 7231952435987167510576) (lf 10773132750418740527108)) (node (lf 12953559221) (lf 8855401011470265925660) (lf 12953559221) (lf 12953559221)) (node (lf 9224371956932425629850) (lf 1130537656284774412) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 860217) (lf 8707754990291166740488) (lf 860217) (lf 860217))))) (node (node (node (node (lf 1335443) (lf 9445872513900345000124) (lf 7674485122781442850828) (lf 1335443)) (node (lf 127005875364007) (lf 864785697394393132) (lf 9002902917461288992816) (lf 127005875364007)) (node (lf 8523341855) (lf 963865983540641822) (lf 8523341855) (lf 8523341855)) (node (lf 8523604055) (lf 1062934733740933134) (lf 8523604055) (lf 8523604055))) (node (node (lf 5167620109) (lf 3227941) (lf 9076536752677232869390) (lf 5167620109)) (node (lf 8707709976289488486564) (lf 1135017065582231619) (lf 8560226107782356140102) (lf 8707709976289488486564)) (node (lf 7047028807) (lf 7527091331768779194412) (lf 7047028807) (lf 7047028807)) (node (lf 7449927751) (lf 1130533259983028262) (lf 7449927751) (lf 7449927751))) (node (node (lf 99516071190661) (lf 3195235) (lf 6125057705276382412822) (lf 99516071190661)) (node (lf 29140480991253) (lf 7895990173451506008088) (lf 29140480991253) (lf 29140480991253)) (node (lf 8707854107422429315212) (lf 9298239976024551850036) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1957999) (lf 1062958374113345606) (lf 1957999) (lf 1957999))) (node (node (lf 221195) (lf 1008895936929988632) (lf 9002902910864219226148) (lf 221195)) (node (lf 101717107974297) (lf 7527046286976412385308) (lf 101717107974297) (lf 101717107974297)) (node (lf 5839052823) (lf 1130500272620437512) (lf 5839052823) (lf 5839052823)) (node (lf 16443662515) (lf 1153002877594271752) (lf 16443662515) (lf 16443662515)))) (node (node (node (lf 10000375941) (lf 9445881521099197104318) (lf 7305703363693911605260) (lf 10000375941)) (node (lf 15637880997) (lf 864786796906020910) (lf 1153052358302613552) (lf 15637880997)) (node (lf 869299194305118384) (lf 963870381587218462) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1153045214564942032) (lf 1130531059751780372) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 1171471) (lf 3178801) (lf 1153018271159943182) (lf 1171471)) (node (lf 97318524477583) (lf 1080987068958376032) (lf 9076843033735778336848) (lf 97318524477583)) (node (lf 110514274869385) (lf 8855401020266358947884) (lf 110514274869385) (lf 110514274869385)) (node (lf 1908841) (lf 1044931880975925296) (lf 1908841) (lf 1908841))) (node (node (lf 84023517546408279848181766) (lf 3309935) (lf 1153022669743390742) (lf 84023517546408279848181766)) (node (lf 134702591025301) (lf 8264961083723387158552) (lf 134702591025301) (lf 134702591025301)) (node (lf 1071978771065159878) (lf 7527172407557188288576) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 17114734831) (lf 1130537660848177232) (lf 17114734831) (lf 17114734831))) (node (node (lf 253981) (lf 810737553593761820) (lf 1153051257985663012) (lf 253981)) (node (lf 94905178124558540946620442) (lf 7379508363183486566428) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 712777) (lf 1130537656016338952) (lf 712777) (lf 712777)) (node (lf 2023543) (lf 6789194527430081380360) (lf 2023543) (lf 2023543)))) (node (node (node (lf 4764917767) (lf 1157563658807279808) (lf 7674737324360576057356) (lf 4764917767)) (node (lf 11745468587) (lf 1080962874132160564) (lf 1153030368606601272) (lf 11745468587)) (node (lf 11953940561512800755778) (lf 1135017065582231582) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 1990891) (lf 1130538756467507222) (lf 1990891) (lf 1990891))) (node (node (lf 5436219407) (lf 3375425) (lf 8781587005880947834894) (lf 5436219407)) (node (lf 62126769446959) (lf 7895909108658213191704) (lf 1153055660864077932) (lf 62126769446959)) (node (lf 15772262603) (lf 7896071250339426730030) (lf 15772262603) (lf 15772262603)) (node (lf 16040943787) (lf 936849887965347896) (lf 16040943787) (lf 16040943787))) (node (node (lf 13745439023113) (lf 3219847) (lf 8560036937906308562980) (lf 13745439023113)) (node (lf 93696104703966975552176150) (lf 9371846792941266337816) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 14027432137) (lf 9371954901322555981888) (lf 14027432137) (lf 14027432137)) (node (lf 62129856913457) (lf 1130538762238869612) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 794689) (lf 1134996726765027356) (lf 8560181054193896308774) (lf 794689)) (node (lf 9224227824150015983770) (lf 7527172387765978988572) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1810635) (lf 1130511268005314572) (lf 1810635) (lf 1810635)) (node (lf 1112522164304265398) (lf 9076626821371245559816) (lf 1112522164304265398) (lf 1112522164304265398)))) (node (node (node (lf 10268778631) (lf 3457297) (lf 6493920524759159963662) (lf 10268778631)) (node (lf 90673421184014633310388236) (lf 918839882200670272) (lf 8707755023276515573828) (lf 90673421184014633310388236)) (node (lf 15503794375) (lf 6641611587432091074604) (lf 15503794375) (lf 15503794375)) (node (lf 15906709733) (lf 1130534359360454692) (lf 15906709733) (lf 15906709733))) (node (node (lf 14161191059) (lf 3391821) (lf 7305649324896429572116) (lf 14161191059)) (node (lf 16174817457) (lf 1143997876691779608) (lf 16174817457) (lf 16174817457)) (node (lf 130306155323595) (lf 7379562419573154644020) (lf 130306155323595) (lf 130306155323595)) (node (lf 139104396091621) (lf 1044942876092203076) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 204809) (lf 89620398456856) (lf 7674674287159932289060) (lf 204809)) (node (lf 9076653869361651925142) (lf 783712100156686364) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 16309182611) (lf 9372026971011221946454) (lf 16309182611) (lf 16309182611)) (node (lf 141303419363505) (lf 1152998479547695112) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 11611185285) (lf 112163272884254) (lf 8707691961886615994416) (lf 11611185285)) (node (lf 12685058221) (lf 9298167905236374257692) (lf 12685058221) (lf 12685058221)) (node (lf 8389369933) (lf 140754333827084) (lf 8389369933) (lf 8389369933)) (node (lf 1007731) (lf 1153030365385375752) (lf 1007731) (lf 1007731)))))))
set_option maxRecDepth 524288 in
private def p38420 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4dc29ecc80510ae1d4c985862726e30f7c3d285f69e8320c4358885910ae1d4c1fc82ef04be189c14e81e91dd719a440287a10bed3a9628185150d12114c14d8775034606941e383cf07b217ac752829d03d2012477588310d623bc69ec86689dd74dc47a080e71d953a9628a871104da0a6c3ba828f1dd61a4c35886b50d664dc47528ef1087a3cf63a588589d4b3cf47b38e811d4a3c9c0f1802d0ce2113424d806103f2226c43188a511e2084c3e584789dd74f7c21e82ef0ea620c47788eeb0fda3d9a778c7f30fca3bc29efc85910624dc49ef8f418fca03a47a053df81d23cf29b8cdf50fca37e214dc7750d0e2054389829b0a224f7441a863b280a1a1c3ba88150e261c5414d85150a224f7441a8831106e200c9ef937110be1b1497984670b1a0be4a0687eb1bf150361e3843f075a50340d48e330ed238f2a06d3c717c54dc62888515102a1dd49b884672692502e6f480e91e61501e31d82f910bd4dc640a877526e2500631d885ea6e30ffc1ec940126e150163438775102a1c4c14d85110e2a5014a03940990b220d431d5407909a4f72a02d2f3102a1dd442f8857084a0fe417c843f075a4f1ca01cbfd037e31d2a00c3f9067a10f414e53ff881e10ca4aac6c5246921b6436895488c3112c2304473889a11ca9fec89b27f7257447853f98bc617d428d53f783c607e2406c7fb10194fd607380f320c94fce032808ca7e3038407780ed20814fbe03180690a81202e3fd880aa7db03bc0768ebaa7d34fa46d64e2d9c5a364c0ae8d909c5b05c40b28e2ca7d71fec1f7880ca7d303cc0778d9ca7cf1aa436a53d98cb2199433387530042032416480750a810cc640293d885371dd434388150e260a6c42b860727b90a6e3438775102a1c4c38a92f3106a20dc14d81a3078e178c2f885f50c76146c42f8295015e10fc19885910f3b0eb40964331878e10fc2f885e3067e164214dc837106a200c3ba8687102a1c5438993e7052a141c28b828b053618ec2fb83df10be1e7421f83310f794f9e3438775102a1c4c30693e2a7cb112c33784a708c14f8e26e851aa7c3097c1ef53df902a1dd4281851127ba20d42c085f6a7bb215c9edc6270c754f663ce85f6812b097c04a80ca817b1ee440f40b98172002405e53d78c1a119c28d53d58f6e1ecc33453d38ffa1f1c41353d187e61bb440853cd8c524f322e7c25f05de0b3a27bc4f70b9e13ea9e7c5ff0dce4c0a9e6c803109a4f2e212883ea7932b8c0e28b8ea78f07740eb81cd15a14f169e28ae103aa2d329e2c1d103b62f5a410c6131041219e400881f10421e6c224c6870cd1111e22483c1088d2196002886710c94f0e0498501016d4cfe177933ea76316bc9d853c1a3fa1fbc91a53bf8fee1fac90253bd885621029ddc67103f14ee6214883aa76f15d42da53b58b024ece2c385f6a7630de49c853af8d6e4eb63cd83710fbd4eae18983dea753183428e53a786160df29d2d3a524c21fac93353a58fee1fbc95f53a381f60552875d3a321d61fdc86653a38fde1fac863484190062102468c93d11a14e8622981e9009200829cfc5750bed4e7630685f6a737097c14e5399924a24de4ae8936a72f148c29485a70bed4e567118e210bed4e4e348804908dd23b648c88ec913b257c44e53918f361f7a451c0fd07bd21ae43588a28133069404c4911927a24429c7c1ff00414e36296852b059d4e2e0f58220a71304040a753878f4619a29c2c0fb029d223e305888ea70710140d95381824e4dfe08b8020a6fb044c0908020a6f7197c3de537984be0b3a0d9c61103654dde3068590a6eb0eb49b85373875a0fe49b8c2f9087d4d960d09364a6df200c3178751107d4db60f586bb04414dae1fe8444a6c706849b14933929e24ca9b4c80110414d9e4af88e891672594459535983424d629b2c61526c70fec0da536191da2464450535f8c26147a9aec3f9266d243e474895f121d4bce30a92f2a6b3185c9ac483b900620ea9adc8e912be249a9acc40903694d5e3d783ef101d4d5636c8714a67b0bcc99e5353928e1db29a8c8c912ae259a4b7c96f12e223129a7c25f05954d3635586d4a697097c3878201053d4d2634087bd0cb21b529a3c64d0fb54d1635887da928f25bc4b8894290df21bc4a3532587e24c929a1d2fb12c14d060df8c60a67f0fe421f533187da4cc299ec3ad087d4bde1d492f6a67702b40da533983da07bc1ef533784be0a8a99ac14903194cce40084070e22208a98bc7fb262d4cc63fd86030f5e203a445c96511154c869908432a65f07f41ff829c918f2594463532d88ae11642fb532b860a0caa994c46b00414c069808770a64f1ba414053258c061ba440853238ff60e4c3d78433101a4c8697f88e0a63f2e1c5798c2d263b100408d92eea6370c141ae5319874a064a98bc603101d4c560918194a627226c988c95d1149238e4bd843310e721cc471491d90c62474325530da61a20b2987c2bb261b25dc45ec94911794c2e215842310b14c2615d8943117325c445c530781f60082982c5750b254c0e3b688112603251497fc96512c522464b88890a5fb25e444bc91b112d4bee4b8896ea5f30e9c97bc3f7087d4bd61dc8280a5e70684058888f880a06d2438c871111d4bc620486170367068408e81b2a5df06840d952ed81160652975c6e107b217da974c4e30a7d) (ReplayFast.packedGroup 6 0x22c04184c9097e267c2ed828726ff177c29f499f902e10140d0899f08a64dfa143c4c908a6020c044808b050e198c9e293e1102e0684202861126ff4dfc0da53e188a6181431d853d0bd61014447937f814a4dfc97753c5850e1b6436f84c90106022c17c83f9053e0a8c3219387278318149ed4643814a4f02143c4c908a6020c044808b050e0b0c9e286b127c20be41fc84470c86111411e83a1084a0a743ed9387014a199c3cd857f00414f8616193bea78b132414382c301164f849e2499f933e077c0ee898c933f2a140ed899ea7c3190c9df53c589920b0c04593bf09920b0c265808301160be41fc8447088a08f4211829d270e02949f49406a70f4f1c9f04643878a0f34320c2f908890b0e32185db0c810a1e26584c908a6020c044828705860be41fc93c5079a09848e0825f087e08f41d0938727d215fc9f69406a817182c9ed497b92f6236e1df88e511b550261ae8975119f255c4675407819641baa00c7cb0f8e2d129f6c6b110621f6a2bfc57f0c22045c2c953e98c221634977538787f2119c9c353c585860fe417c8287097e1324041808901160a7c15193c5014a023c04993c70a82189c9f0d3d915c206fc57c53d9838a07445c653c587f24f0423380b4a7834f1483dc61125dd0b0e143845301060224045907b0a7a068420292ef036a02949e093c5053e0bb417d937f0cba0b0c3a9880326714f1608b93a0a78314f420292ef08a6045c8e053bfa74a4efc0ef81cd15e14efe9d28af903962d329d2c1c503ba076c627507b811641ea9c3c29f054e098405a52cb8fb61f641bc85b2a1c30dc42d9506fa0de037407990bb216a1f9485e507b8c22181440b4fdf834206d241bc83715b3108c3a94817a78a077c0ee81d715b114f629e81db03960754568453d8a7a2b640df8af08a7b07140e88b848537036c06790408527023c05a42878eea1a2425f84cb0992114c041808901160a6c149828720f61c4c40b88191fbe08f4965865d0d624f6c29e506fa74a036c86e87f121c114f640c881710021dd4837938723820a2c2bc93bf0a7a14dc2fb53bfa7364e9407380db203d4e969ec9224a737037407480f320314e1e400829d07be4e1c05a8019011e024c9cd85930bca15029cdc32f02594e1e05292ef01fa0082965c80127b641bc99c86690aee164c96587a707a603f4197829d0042029409652cb90621e8c9f087529fbf4afc35888311fbd4afe9d280f324cf4efc9e051c183da0984010507b850e1a2414984530342068c0d2907b007a11bc04180b52742501a83dc28727da4fa2838c1a1034a02d23ced2f90f3941be41b843510b9414e1a882129fbf1d4c9ed885d1fbb108c21f486390c623c423b45118aee1e9a143c77505360a5414386a9048a091c1768753106214427b3c0150cd1144628887e71ece1fbc7ee4f6781c203bc83545118a223d9c07087f520a53d9e3fa8fde906b1a9c23b4511a59603a483d4287850e0a54344877505261c4c40b84071002114c14d85110bea20d435882c326724e1c1ef4835906a1fac7b34477889a11da7b3c7e70fde3d9c9354835a0e23d9c41a42c3858620dc3a94f678bda114c121853309ae11bc79ec0470b2520d679e88349e9f1fc43fb92769e7b41bc3f980e9259520d682987f320f514461438295051e1a243ba82930e26205c203880108a60a6c2888f3d238220d47b38f4ea3831ac4838d2bf01d241c279ec4530fe23cf2837c0e924cd3d9e22988350bd620c43a982ef0c76217279ecf3d0d6620d47b3883105da1d4a79ec26d20de3d9c83d92b7106a1ad434c8f3d23e541be41886b10ea620d41628f418bd6150279ec1e525964adc8e0844d0936018401693bb1e82226a288c29505361fac2884ea5889a018423c4835a8221d4c17782c310ba4ce41ef8627281d14463f3906f01d24af2281c30b07bd0a4e34487750e22145428185111d4a20d4149828727360be42298f3d2816504a9cdc4530d52504c17c85eb280120d641a85150d120a6c3ba939b28121aa436a84cb0fce4fc47e55409a73620d4752829b0fce48caa03c3c707b20a729cdc5151d4a4e6c9fa53dda62221d29cdc7750d521a2423386d49de3132c36a48359d4a144428185150e221a243ba93dd05aa3bc441a86a901e64afa9b8c8751e83218c4788476906b0a6c22986890a2a3a949ee82d50eea1c4428185111de23d049b8939b100620d441b85f7281a4ce42bb86689e830f1c1ea83d907ba17c47a7829d0f4e1aa40f486689de3114c41886b11e824e6c0d181a5079e0f642f581e900923bc29eec5110e221dd49ee85eb280e20c431d8856a80f17aca038ed0a7bb1444388877527ba0be4a04885ea83b257c43b53dd8eea114c34487110a2a140c2888f41209203a49164ea5a7ba3a92461c94f1185506e363821128334c4449248bf92ba22fa9eec5110e221dd43a593dc92134fec484541791e2257443a5415896a126c6d5540584be0b22752cea50a22140c28a87110d12114c3ba9371280a0a4c1439413a82221641778752a823200c41a883726720f7ca07c5f70f4a19a2a02d39b100620d441b9405267250361fc9400a73721643a983f9273550162298669100a20d42bb85f6a7bf018c2a053038ff64c0a9ecd22b0fca48b29b8c5110a061c4434484530eea07a414b82890cd220149ec8835106e)) (q (ReplayFast.packedGroup 6 0x192aa52c78d235d528e4798834a94321ec48c88ad042209148b782ad055646a429d9096a93f079402990538d4a414aa4ec7ef2359526e36c8716a93312f436a53a3830e4e8aa4bc87b123222b443b895f11d2525c25e9495231d525e356805303ca52548c786830daa09148b791af0ef246a43509464a92b112ca43548b90ee257c474887b123222b402987ef0fea46bc8d691ab0f361a04a48834d069e522ca49c5af225152460f286ad04261a848d4877910621b54a47c47d0fb1523613383dea9171ab422a848d0fbe12f43cd918f291246aaa0ed41d11d152260159462a90f00ac231548583ca1a9c10954838ef246baa40c2ab042151fe22681e50d4e084c23c834d0b361f7aa3ec8310d4e079422693ed0f26197c2cd875308f20aa4a3dc8f728e60842a3cc87d28df237447c88348d471134351859d08f10a4634d816d00fa46bc43e887b11ba246449688ad0d8e1d543ab946f23510a16148828507bd51de9b388f2a8eb090c8bf5473923222b2a38c5e70a3151be0f2821328b608441a691ad05521ac441893ed0cbe1d4aa36c2950a2a02daa35c0651f6201aca34c0d5212d519e4a0872c8583009c88080fb0056463c2299457004639cc73880ed01aa45bc84b808f004207bc0f6946707be0b0485a5467852206b495f5465855a0842a31c44b0cf2118aa30c7f5235516e622688f508e916de2db85e50b71517e3cd868d0cd15176028813d000601f2a2dc359289551663fb87f122fe0cfc8d5545780520094819413b889a11e409d834b11e9515635185a308f1514e03e9451923221ea1c1c6b700d212321c0c38107960e0aa27c037133d513602b81b90275512e0f29440a893002c003814ea88f001c0a8544583ca0844a21d3dd00f9510634d805d042505860f280f902c20d3c109943f827a50f6455834b927a221a1a4c34b07860d22a1dc62b08fa16c2a1cc605286f189431d5435823a18442c954338ad250c6313863ea85f15ac9cd542d8c5e1cfc41c536f88564dba0abc4c70d061b520a9c1570026054a38ec4dd0a811c6638e864f0e3150863fd85ff01424f44376828123cf25a445bc949116d13ee2a3853f012e032a143c08b099213ec1439421058610ec8f349638f5e20344b1896912ca25244a288b70eda03a4140542b84b20aea143c4fb01160a1ca10d421277d50a63488206a84f0de41b8824ca84b18440d854238b0617daa10c3fb270d4fd636c8752a57f023c05948818f361ef2143c4fb050e132c264808905864fd4429843907ee4afc44093c98f36410e34687bc910322049e49042a7eb132404591e6a793023ca0380b6a737181431d514fa29e2d3c0e58afa89f713249e084faa3cf502c29e498da3ce26340e5897ea3cf07140ed89f0a29f07140ed8c50a1d3109c1bd4881a0d603743ee8880920f03ec0a848e58c9a193c3a94881a18e1fc486547dd8fee1fd487444fb850e12fc26480830112022c03b87dd048608b49c3939b05aa116c9df82f305fe42d4a088881086e13ec9df842107a2504428285150a262084977938511ca07140ee864318ee1ba40c0927291cb507c9fa91e7229e49a4872834f018a2bba440d411216a116c27d851327924bba27dd41f013602dc049942327ea13ec0e680c50c862d8c07a86eb110213dc472890689f7508c57a8af915d217ec375942109f5508e0e281dd18ca190c2aa86eb09ee508647f8965128a1db438f8542a83f504c0e281dd1841504e590940d839a2baa9e4c1a108a614140538543279217a42a053c9a6724f2401053f581ba156c3218af916421504317854304b2106c30c8b750e3e4c3615d87fd26194f2607e83df0dbe09aa9cdd387036b06840da526590c62492835d06b257a1fd493041f983c600b413c81f8a0d71fdc3f892648fbb132c264808b0fba41aa0dac611036941be3cd93eca0d74e1c9f49043a0d603a407990430fe2411a835d3e101ce4fd43f8906a85374e6c14d901f01ce42ca3eec28709961324041808901161f749df8423270e42d4308906ea16b023c065506fa0de119c05b506fa70e109421083d1079e024c9f4906f0f2642d49e2c62b0bed42d62ba87928fbb0a1c25f84cb0992020c044808b0fb9267e04780b68fbb1f749df47e19006200442d47dda5f210fc1d087dd0fc24e1c0d08467016e4fa400c801b011e41bc3c9880327891f869c387e1133e42d29e2c3df0f460c5a85ac575029e16ca4cfc1a10bca176c2f492ef26720f7c9c283170f4616da3f0c1a1003215f405b851325de03ec07e85b30bd20f7a3eec45303da0244010811701651e4e3ee86590fc1190e58681c51821045e08b907a850f50344cf83f905f20a1c26584c908a6020c044808b270e4fa49e28643014a42d49e494110f26212c837861125de045c010866703d619743ed83a104995046a088b71039a2beaa08c1c503ba31d29e2c1a1035e16240da50b5933e0fe4045940d270e4fa417c82870996132405293c9216a4f129e4c2f9010602549e480caa16b0be485a540f83d6088635c8220a81b13249e054078c0e4f6a9e4c423267e08c41654ae3a792074457181bf15f5173e21185cea16b42d49f080db0ebe43729f0d22b0fe2489285ac76101ba1d7485a53c5a78a037407990b8a78b48a406d90dea6ff176c9bf499f8992267c14384bf0c4e4dfc31d499f8112) (q (ReplayFast.packedGroup 6 0xdbc9c845898b12508aa6cc1e505660842231c44b08c552fe22594878cde521a109c1e5042552b60f2869b297d51ee0f294ad056651eaa6bc8310fb153564128792844301c40f583790441534e34c8476a95352a4001549980a25344a4c8992a9a3009c0bc807ca99b031c01054b38b3e11e2a54c7f722fd51960f29464a93b112c3378462a9271a6ca3554918cde1a543af86c6914b2574452944aa9071b6c2fb546f902a1c4aa30c751277950763b286c6a34b507403e499381f2058c09e4003a34a000c4c99482a87f16aca594993a34a264c00153b38a7217da48fc45500e616bc24645998c9624e44af891e8a0b18342c94003a2fe51848bf949d234a1a043cd91af2766457428291a50d5a000c247845528de01a424685af22520174123916f0daa1d548bf949329221de4a1f8598a94b079435082b30dae084ca628730a8df4ecc7d891a50a0a000c256918f28ae529412553b3a34a08d48bf8fb1293a141422a91a5000612b48c7848f1ce239cc3568075091a18ac2d293b328c150fe3bc878128dd24c64af89308a8f13742fb45438a86179c2a34505a87e1412a41c2491f6150fea1f8245234924ee4a7893aa87f4694124943ea8d309dc33a84f1292d50fea548fb0a0670d642d1943f290914168cc8003234a12847d8824722fe4694a418003091e4694249918f0d061b543aa946922ba45bc07390332916469c28286a700c2079415686d70422532639694c5915e23744a054c381a2023401b9032a9472124314863ea8d34694117946891a725c446983bea933221c49e8878a8d345bc8d28235058114863068520858303b47d8400380060b040348fb100de51a2a2bc6ad29310b0600191a505820924a2b5481884a212c2225457a34a515c001546fa3521b5c8d3546b83ca5202a33c79b0fb1515e7d882c113270914a5442c1858201fc033917f00ca44a4031816f010645748bf9129069e425c59d824722de0aaca2b8b1a858345fc8cc804d05824574a61946b22510b061608fb08c8b19fc36c87730e2d11d62268474858301b4117909701ae45ba0b0c34f2909000e8d280031f6251bc12486ad08aa1314246917f28ce45fc3568455098a12342cd912902de08d4a51915d011a264ca49805d007a00e48c79101058219140b054a3a2fe44a40b786ad08aa1314246859b046a091c042915d22de524c894915d00ba079422a80e701b640cc84b808f0a7646a415686a1042222ac49e8887027a03dc01090b503de43a4532547d80720232a37c0031f6246941249199299245fca629129089a08d4123915d22de079403086a7299a023426586cd0da652f48d6946f294611e447b8919115a5214108834d055a46a4a3e91aea8df45fc8ae94bd235a463c353806103ca45bc226910102f600cca37847911e623dc4af891911d222b4a319485042246ac1a6838d071e0b843cd8b4f16661f6ca67c42525f151be8bf915d297a46b4030859b0fea46ac3cd87df069a51baa66c03701ce40caa64d19901165322a65c7df069a531aa64d17f089a08d4123915d22de018435394bd01ce036c8d69033212e1aac04794c7069a5324340879b0daa1f7c3ed87550b36209423c80cb11ee1d0c1548919235224fc39754c9a8c245faa63c06128df51bca4254c580be08d48ae94c383ca1a9c1a7946f0425519e2d7949c8b3322bc8d488dd0d420ab4a3345958b2a17742cc54bd80c252f2a37d46f115d53061fc829ca947166c48354a18bda179c2d854838d565272a2bd0e9084e0f4c164413f927a06e4443813ea88723a44af8061294522fe45f88a4910b0f14164464988420dec1e1843e8a0b520c8d442c1806603e4231813d11ce25744424003a34a05fca2180030582141432486450466457402994a100f9510e8bf82c100061414076916f28ae08bc03e915d10f6246445694c120a644a48d685050d5a115432486450b5e123425e918f0cf246ac3cd87df069a0de48ae80532886084aa60c6490c8a52fe1a78212a97717b42d8548b88a6010ca45400382fe466400194a886730ce419783de800708bc122915d22fe000ca5d54bd8d4651cc82954bb80aa51e6a3c807ca95713742a2545780a608bc8ae505383ca414a282c50528ad524e1a8834f292646b2a4bc6d70de10dae1b2836b050916e641287da8b07166c3c942c18582014ca55915c85830b04070903285830b048cc85050b7246b4a55915d0d4a07940bf807d10f62464456821306a2525c8bf45058d5a11547398e71004600ac013918f22021a0c25e846f0a2614142468583278952e632d865d00410b0602a85b9235a52ac8ae945522520b0402a94ab22ba03b48b7947900fa05f4122917ea8ab11341ac9455290a51cea3988f6a96f115433f8043097a522e28a846e8b7352ac8ae80530b724664a5b948b22fe05fca4b807ca96f11543558e731ce2008c0159457231e1a0c25e848d08de16942d594b58a2614142fb548b80a6060ca45807ca9331a0ca4c54b38b4a17da2dcd4ab22ba014c076916f048a45fca3c818300fa000e00185b9058244a22dcc18300a60d3c2cf813d110e24f42dc54b18d4e11341a68371290a44a4457859f11ba23e423c54af8d3e1cb2a56c69f08ed52ae11794a981da45baa2fc05508ed0dde02a86a286e70dcc1bb83dea767114c0f5945f09c64ecaa53c95f123e) (ReplayFast.packedGroup 6 0x249c999d36708c524f6032893d267e4ccc0018247046a09248ac909122d245f402c849927b151a61a693a2a8c30164a4953cb8d3608429ddd15f2796531a9b6c66f0d8d43fe359848ca1fb426424d9094927b4ccca30947500060194a34815101f6000c87f893d04624eec87e50ff80064eec87f493d80064db449e93bb8c6605d49dd5469831251a2a3ad3330006090ca34c0dd212151869998065123e51040c4808ca8ab12c484c54458ed21d848d95441a3121fac8c0543da8e645faa16c4ed27c950a602d93d8a84b4f4441a51b78d1211ba87cc7ef0fee46da83ec5e50bda150249ec93d21f641f49ec90f8a8432154223541d8c1606c280bc0dd01d2405aa0dc6070c7d4f6641a86a727a70aac9e8c8f9293208428c6c4a5093246329e7c6270e394f2e1a68152a777000c99d936d16b14e4e0df8be2a667000c999934aa6db12c424c919aa6af1aec246534b81ba03cc847533f8d5a1232999c24700061fdc999533ba7b6189ca58533381ba4262993c06128fd1cae030872aa5971ae49654587897e161a992c059294904ee02f813aa5d7014ca2251af8ff64f3a457c061115d257e34d895ea35b19b4a0e51ab8d3e51ea819c061206546a61f9942092e3201c975496587e64c9a496c453125925763ad946892af014ca35494f80c251520b0c06102c125360f193ba929707749ec49498ff64f4205ec8010179248e30f93d29243185499d48138ff6204a0fbc1e303ed07ee0f181fa835706640d5445f8896117a232c44b08c906ee0cd81ba841b07941064479889a11e2108c1e50421083e0f2820e90531ff4414482f8ffa20ba415c7fd1055209e3fe882692370bb49a549198ff64c9248bc7fb26ad203e3fd880e88f7113423d48118ff62042416c7fd1059241625594da91bb246c482487d91ba21f2434c91910d123de48c88f692072524481487f929221fa48ac957122923ee4ab88fa9193255c46448d792ca235a430c96510c123fe4b288fe8f3325c43cc48d992e22362465c9711195242e4a7890a800b2574002479992961e6248ac94d0f31192e491864a9227248432545d9922e176246cc9130bb1235e48a85d8877f23641df48d591ae0efa430c8d5077d0016430800490d321a400251998cbe1c528c7c1a1284945fe0309484870711541c1437789420dda8b7c1e928511446402851083f319dc0fc515d900650b241ac061106920864008820a253108c99f510190064f2a447c1a1111d04160d181048f4f20143d3426b83da09aa41cc803107120f6401883c907f200c41f41af834206ba0d8c1a1036106de0d081b6840f07a410346e1900e1b8240fc801103d2076400881c9037200440d448d88aa123218bc1ef062d208e4008822a12f0fd498b446f88a611ba739c62f28c1247e35b891e9ce301d49b6499388a64e4a4a0c613266522be22686a7290a22bc46e88f9106a16fc23d493d80b60184846492d8a1611ba443c3d3079a0df2001c0032332506c030948722b90a462ba85b080070a4400187f70fd61fc48bf91ad235616ae2d793ae854f13942fb42a185420f141534291852252a22c3c03d08aa1a3423785870b02151a148c291046244a40b4912922ba52a402e941b00061a6c14885ab091e12fc8c7866f28ea45bc4af91a90d661fac3f891ad235646bc3cd8831291d16ae148805d28361154001869b03ca39c473994dd110e062c88080f929be45bc49e909712820d648d683830b561694496494180ba07944c9943d288124f602e81e505565134a1e8210910f0a4402e941b08aa000c34d81e51ce239cc4438359235a0e0c2d585a529be45bc49e9097125b14d429d85f723521d7c1568211115e237449689410e5a191c36384ab0fe2463c2c391aa927b0a4402e941b00d2530a443c05d2836537414880690006512c455893d110e264ca3e9100a9bf090c14854dd88aa0a442cd85a1070646b2a6dc0332939535e09680190165535636c8712a8eb0a4400187f728e9521e14894870fee000aa58c5df0a81522e344948aa83746641488003093e1fdc3f587f122fe46b48d591af04621e6c8ae94b12835526646e88aea90f08c48bf5459869a166c0aa436386c60f7aa0dc29100064fb48d494590e57079434c844d0ebe0ab44af82110c8e22bc46e88f9128211e4a0d872aa8b3090c8b7541b8b3653529b8c0630119469e26e851c9f631ac4a6b495f83ca0ab43af941a91e3506436348e98d32499243dc36d02a50b0626e853e85233ec400184b7021b3ec4160915d00a60b048ae88f110f63ec42cd80030fd61fc48d691ab235e16bc3cd9129021a4404a2c858d231e19bc0158291234e1a1c441c8150f790b06a5482c1045645ba086c16d0f36000c01394d1293203e443b887d069a257c46e93ed11d2220c49691a90d2a52748c7810d234e19b43ab86c6821b20549e48319021923c643d859b1f62000c8cc844d0d32015423c88f311e2257c4ae88e910ea1fc48d594d12202000c2c69487231d21eea548fb100061fac3f891ad235646bc3cd942322ba1a6c029887b22520dc49c893ed0d6e46a48cc947b089a425c03593a322024dc4a68487b80061fac8d687f12356508c8ae805302da21eca68807d220200ac2c6918e90f7000ca11915d0d3621f443d88dd123223e4456944b069a4e4435b919929671134a5954238d72)))) (q (q (ReplayFast.packedGroup 6 0x449494b893d031616347a75125920a46e22c3c48f224914e68a980f721de538c83b85870a72167c02b8037289a48e415586a723424b4c9e991b4927b24f488d51b58b3e11e4a77849323674b1494b868312594686353849f27a211e22c3d1530b3e43bc02b944d2472123c2c392d30d3211e447c9499234251ac8f651a18b0e4b4c7afc2312329161e87784cd01ba4b1209dc579020903dea71907722a603dc09d8539a3da08c411a94268277022c24794e9237a04ec95884bf098a4a5c96991b50d364c9209dc05d041253a48de944d24721a9ca34912304922494969867112be1b1c96c91a10a624b1207bd15329c641dca7491bd00c600dca269239011a056c07b9271046209241d6818b23da4b4c88d805d0d3619c407c8539256216dc24f859f1a82072c09d45398a72257c8d94539896204f629692c481ef018c01b808d02b6023c8a9944d24723d7c7ae83870fee1fd496992dd25c208d434091ed070201741a794eb115622b41a588f728aa4b6435094ed0daa1e2c96294ef2562115499f859b0a7204f42c380f7252e008499d8a64a9df167c24c8478a9db196c32e86ad00424ac407b859f027951563549454a9d708348bf82ad23664ac2a74c23d0482509aa73c67d27ee4d8423154e3a89a039c91c54cb849249c2a62c3f9087e52ce1e682a2a24b12fc2619124a95b24b483b546d913a07eaa34c12f08e216dc2cf91ed24e20e040b7834f167951361238243284f465496951b9a372446a99dc4a509264cec9625419a8ea4db29d7c11b08024e6630a92eea67714b49585325806a19c4363892726ce227423093f709d209b4a2751b98fee062c93851a18ed248e403191a0a36b130c962875d236714ec96c51a18eba4b6416290b4a24b4b1494b90ef224a48e412191958fee49c28c8c03508c5449634d9124a30b1fc496e431f90ee21d444e931103f64fdc108821307d60c7c12c841510c223341ae517d80a653428b3c6a700c20ab4a125165a8fe50b2224c4492676000a8b1c05f296545861d1843e85170f7c14586dd8dba427a46ac8b711a9457e3b4875d22e9456e1858342a2b3099c3345127820a008288fc18910f543e6157872ca143195c38946df8dbe427e048826aa137050401050998fee45a284ad12b26d942362128444a1071fc48bb50178c2a43f249ec0f92899229627593e49037182440d488380ba52b2395c33f0b1d112649e848f0892131412386cd04921cac8ac87f50fde458c8b2888322cd1cae3959091212a1fd43f7909d213e1e6ca65472b8e5650a48be87f50fde467c452915e8e5745b48b494bd0fea46148af444980061124395909901be45c2397c6050b211cae224893d091e1cac397908d211e017480b9095129e427c3f8909d1106428280bc48f097e424c3f587f10cde427c84e90a112be538484d472f800624f4224824d0e561cbc8d0893d091e1fac3f8915f230a518445688f7106a467c452d1a3110753842a1472f891e12fc441915722b61da43f587f122ca458c8b386b70f3653843ec9161104a1a54157872f27324db2441c69b0fd61fc487c88a528c24c44492936d0d8e46548c991970cd619b435b93910f3646441ce8882914b1a6c8b5917922ee4db435b9391124a0d34452472b8892093449e848f0006405c88f9083211a423c84a87eb0fe2427c84e90a106e25384395909aa23f000c49e8449049a405c2479127223e468606f9156a23f123c04587eb223e054a8c2c05922da45dc8bd91ab230353848ba515f80b246849ec9178a23f0d34a1394c72341405e041848f097e447c80b90830fd61fc484f93af2139447e88f87eb0fe245949d79162a24b51843b49418a02f1a6c02c87eb0fe2405c33790f90d8e249c492936726222414a30821321f651a489050f98eba1da48ba917922ee53848bd5017a24a46549d79192889324f42478243202e04bc8c2909922be46041a794db2336115487c87f50d6e46d48dc879b29c21f7c3ec91b3104a10a4317932506f615148d881ef09c611228c2c24328da405c49e8003230a090c3fb9158a30f05bc1a994e2a30b015c121848f0fee461c8be894f2356531c8c49185069a1e4c418918aa30f1a6c87c87f10d6e461c8c5879b0fbe3ec43ec834d230a2094a2582b30eba531439754e38b422cf2a36c7f7212144ae4929123a7f620d280bc243202e44ac3fb9122a7771e843ef5017927a538c26794e3202e24f4045848f2776090c041808b0112123c00187f722fa456434c8835298e4fec1a6892502aa0064a36918329cb19b43b186c6a9c7405c49e80830116022425f8151003203ec08185910c1a184405a53bba776466aa16c02f285953863cd8fb0a9bf084ca398478a9bb16848bc54c3807a523e341846ea69701a4046533b845a4d2a87ec3fb25dd24f6a4794c3212a24f4841859f21fa4cea893d11f00b2449c9ec9120a9b70d3ca63548fa986523aa2ac7790da943f600194c328aa43f4123934aa8ab01a499f9454a8cf1aaca3354c381ba000aa58c615036152a6a3b8478a91f01a499f948f213152962c885ed0a35524e2f3863aa677000c319933b1ac9523e1c187eb213d5106237868d0b2543e687c9440a90f01a499f548589c20262736ce6d1cde17da80bd017000524f6001893d006e405aa3fd35b26d95066a0c936ca8f74db4337803328eb) (q (ReplayFast.packedGroup 6 0x31417082bb04ae0be421f82a307961b8caa1480b85f2026c4b992ff07f210fc1e5880b1116501e2b09406aa87204440686030f521ebcaa1553d876a54f2405c5ff0dce245c40588110f520fd4aa1cbbf1a1b048c1a3488ba5fe222c5ef909726620fd430181ab0f5234340838346aa832b6c1fc81b2aa7f01b4010553d85c2031415d553b8e4a5492a9cc07f04a953b632894ecaa63189c31e552f8aaa46ba56dc3f9038a54b45ad952f05de2c6c0df81cd0836031456d8b5903424bcca71860b25de2d5414a836b16be188c392953910a620b45ae89730bfe4bfca98553996b62d542aa936916ba1b9c96392db0a6243c21b5c3f910061094314884d050a20f422187a301fa0cbc1b58316aa5f0714a979537839a2d62a97c1c52a5a54bca9ac1bf15b554ce302863eaa5f0fe4a898b5f0c46107c5ad92f30c162d542aa952f10a62d742ff953112c24bec41695010e4a2cec58d83a1225154c648b8b2daa222cb2a97d51316be11142118b1b0e4a031417090bf247e14c4917552d838a06fc0e68adb16b254ae3059520aa531c1c9b455278f920d72a92d3531059548e47f84f8aa432154a19551f8396076c579551d98ba1b9c62b551b883a107c60d5351a6a20caaa8cc97325fe245aa8bc43f2a2b0f3414f5513884a2134222551182524bba601c6ed1805543e9a1880eaa1b21b44ba550ba6865402a84c4230889541e21182ceaa0b182c87e55038f9a20aaa80c4190f9220aaa7fc5e50b1d53f618288d2a9f7189431e54f98c0a18f246ec8dd12d553de14e82630e2553d62c9858f29e7011c8db54f18d0e1ef4a76c65f0e2553ae20f81bb105604bc3df837ea9d3085416454e38c164d8aa6fc1bd17c944be3058fde9f4b10841d184429f4344bc7d2806100be3e827d2d12f1f7a01747d2512f80a2014c02a912ea82f014c25086a700fa505c23c54878cfa4652983c4c5290d4a5634086832529446e45e82baa1df01ac983500f8d4e084209ec0fd062d015e02b900f21de04f4298911aa9971a6c33887690d8d46968d29462a95b166c1a694dea8ef2314195546991a622c414054278a561472289c0430a2611ba9d9c027284d43be9d990eea8cb1dec0ab5459891e118a8c8c67d2321513624786d4a84f12b423153d387be4b4e3cf8316a58b19bc97052b18ce2465294bc02b00f941de33886950ebe22a48ca413da0ee4b4c02b900f096e04f288dc0ef258904f688d92b1276643bc94b813ca767015c06a900ea5b30acc9e5529780ae03bc8075239897624b20afc15f00f9446e96c8057201e015483b92d30d2a11dc02b900f00aa23e443e911b230b05fc03e511ba0ee4b4c02b900f0056009c94b911b0b1a461283bc057201e41dc0769238a6b71a0c263892d808624b299dc9030bb149c629a93b2a3db1a84a3251b3864a46ca8a9c6810da941de02b900f22a6038483b51bd8cfa11828d9c67b03f5137e26f86e0a2a70914938935b25b208bc8f686a100ae403c029823b237a00a48a9933b04220acc877852d256246cca3c53c5a24621d299dc057201e00a4456945100fa46cc99d92b0a367015c80791b3092e010c94b533b80ae403c29680d521dd454e02b900f258a12cc96c822f23da1a8402b900f00a608ec8de8029048a49c496280d921de023c99d935b00fa21d498890ff22a601ac065535b80ae05f4807533b80ae403c154817d25d54c9603e92e1a66621da8d9c057201e123c24e849723654b763b4849b0d8d46e621092f8a36b13a423b947708c14686230935b0d8d4656016827327ed00ce019832303f544962cd847aa1ff01741a78212a1f3176c2da4f5f82464c1249dc143020922a644e89270d8d191e2ba93c48b0f18142c885398bca18ea0fbc0350cfa118c191813f91de21ac0fd40f7806a19f49994057a89a48e407b92b129d246f402b8023007a00dc94b9077092609cca73405780ae03dc95894e90a724b4ca269239027e123c24c8493258a4a5c341892d01ce41da09fc05701ee4ac4a74853925a646f4a2692390b0e19ac33e867b252e4b7426586470b1a08d488d91ed006204fc45481f6827f09cc83b892d027d161e29c92d3237a24ec2c3929701f600d488d846311de21ac0fd8323299524f603086a728c922a6891889a8b0f019445488a711e624ec94b8035232223bc43581fb0b0e08d48f680610d4e45fca2c84788b0f06140c485869277513491c84cb0d0603cc07394ad258922a60329367113a464494b84cb0c8e02340fd81850062446a323c0650996023412481850b0f49c4191911a8a7346f429c8587232914e6a269239004600f401b929720ee09cc29c4587831219c424f869900ca513491c808d046247b40308587252e1324962876922561b1a2c3c0350ce214e423188e726ce4c44493821105b61b1a29cc4ab29cd03de07b90ef289a48e4296813f81e64b1207bd44d01b648e202bd44d2472454ca719077006e03dc87780570a724ac4034858725a6131411a933f011a47b42cd815b04920aac938834f041a04fc45545878b0e1a6c32345878a724ac48a980f721de015c49e85870c8f3d7c8f645878b3601a4877944d24720aac2c3821121fe22a496c893b0ebe43e432385bf12bd24f629c92b100d2454c07b90ef00ae538c83b8037289a48e47af91ed0556084445388ab26ce0d2c2c3808d02b6) (ReplayFast.packedGroup 6 0x4beca808c3d08420bfc21f83fb2a4525266868c5d101631240848c0b2b42317c5c394a318b617f448b8949263e315aa8dc80b18922e1c5798d0d18ba0eb4ad854a395e60eb442a8c0b28420b5417b8c1b04b250cc30391a918ad2e1e6868c5d101631240ee8c5b10aa07445c3941b8c1650ca995c56f0c0e528a84bc85520f71814a7d4d0d8212302cad08c5f10163124686907b212d4bd62e68810a0f70e1c37483f30f5e20344b388c9075a0e845798c3d2656041c0858b8707f641ea88dc3bb065134360848c0b10163124a0d8d0d2b5e10fc2118425223534366868c6110163124a0d81091816568462f83fb170e24644b488b712c222e497d83c507820f0c37483f32b6e30f4ad1837d0f7e546c165871f10520b9c04e92f4aa37306ca8d95bb8e4a20a2ad1c209042a306ca8d825905b6568aadcc215059556de6868c6110163124a0d81091816568462f83fb170e24644b3886d1192258446583f7185a0fcc18284190f5e0e343e483290ff20d6c0f886bf04120932686c80b1892506c22383fb170e213468655b5878a0f041e18215059620c41be541b85aa202c62482f31836506c61695b52237446c63055b590163124212810918160964ad08c5f0dd20fccada844307f62e1c48c809d12d222dcacd55b5ab42317c0848c0b2352315c1f9880b1892213462d85fd03ae245c5c3896926ca22dc04d8280a83704246058c1b04b2568462f880b18920c641fb941b2352315c88d8c61109a316c0ee931f83ae2e1c30a931ea23704246058c1b04b2568462f86e907e61c94a8d911b0b9a2044981896101ba22e415d541b8212302c12c95a118be1ba41f9880b1892110c205842518c21c948d48c57223618642e6861b2606316c2a5941aa2371c94416952512ee037488d55b390a256c617f8446ab5f0b5416d843f0846306aad6c68f0d16208aad5c42305e61112ad0c80b2b42316c62495a990a6569e3049530ab4b108c17b8444ab471c9415b55a1901631241fe81d7170e06ccacfc1dd15e556762388548ab37096416d8280aa3f183c40f480b8212547c0ea815b03be2e1c62d860b263e0e4c40555998dda17fc409559788124da28b0c5ff1291202e60582e32b36182c40586e32b32315c8b08c5f08124bbc411858d0ac2137428c516187ca1ba462e856f29463184209843311be238497d92ff122e1734a1c91609017565c04d93591015566e3d7959aab2f182cacb810725de1024405cc5f10164faaaccd5992b374bc462f559787ca565aaccc5ff122e1bb44055597aac6238421983b9076e5656140832b119222d2ab1c8b3118e558aac9c3bb04de0ca2ac8c3e505ca25941dc9322aac70a041dd832aa25f213ca19480b87ca259c4b4896d119222dc439843307720edc140809b225e50742008107185a1ebc19541098212547c405810903aa4e0c5c346f78e061bdc3345547882654a630f9546a2c320ac3e38c5886d715a4161410990160dac5c381091a1b075c62d49f788424582084c80b2ac631841b58b8718920fe46868c5f10a654a43048c5d103e1ea40848c3d1f4a07445794109aa12306c392951b0ffa27ec4fb826d0f9220a44b98975119e21b40848c2d074e54f2084c8c703320fb4182838d10c20ca4195835b0ff20974018810904161b0c002889b27ed425e1d38c2c9a1b202cab18c6106d62e1c62481d115e65644686954318b934361fc83ad225210fc60d951b079610843928c3d0f9220a44b992ff212e4cc43d48d0d1859564640582f91891558e4058c4907f25644ab18c5aab23202c1b5952383ae2e1a1b5c80b18921844405938315e6077462d836b2a615476a92876d0ba6548c4a2436b86d631841fc8fdf01364bcc62b885310aa317c62e951d0bfe564448b9511185956462aa85ff07f225844b492fb120613e42e99501187a108417c958f874210faac6c305071a5592ac5c725235d562630d9500ab0f0bf4a40556d8c12101c314884508524da441e883f0df655b2ac2c4072a51560e392882cab030b0c31d862910b14c86990880eaaff18245f3557d8c465402abdc8dd09e555de3059576aaf318a4422863caaef223c977803f014a043c0105575860a55961f79564912b105c31081390f9606ec1ae88cf112954a63049528aadf1a34237550d8f9220aca8687f89017202c0e281cb168e06fcab755738c4e55c62b4863aaadf4e0c5e8556d8d62219aab5c743059555a6314863aaacf0c4409d5529909e54a2aa3c7c710552b6e4b0891690172b6caa383f91016558e17c951286d70fe4a8981a129c6182c1b592ee90172b6c40583f92ac5559619588c912ce203aab1d34103662fa2ab0c3ad00fe064aaafc42507f2211caae8444a72707349c9555da6b2185c14a9368aab707f4aab9559902a0a7aaabc1fd068954261fc82ef2a1155562ba85b29017202caa38adaaaa7188ca80897325fe554c5f193311a1d554e0e185fd122e2efaaa8cd2b03862f2aaa7c4870cd1553684b954b82461ea41a35549824607f41a1554787f206fc0e681b317c5551617e9543875a5082405cadb101655061d6953d85f2111a405d54115b60eb442a880b037e2f92405d1290c46107c405882d0e4a54f2405d5430e4a202aaa1d1292a7b06fc5d7480b90a6202ca49c1bf17cd222ea49851c9017202c4bb88bd12e64bfc20f83f92a7a))) (q (ReplayFast.packedGroup 6 0x68c2f181a503d60084229851f146e37bcab48e792b2f089cabcc0e31b6955a60d082732ad128de2f185f508a6147c22a8a2504ea19dc51595791bba378401a8a371bd21d9434c8495115322a44a64a378bc617d4229851f04ea28acabc8ddd09d6379401a84551bc219dc35a83c70ef628cc3738a37104608cc8a98dd9046a123c9fb8d89114201540c19452aaf3114c27884ef1df655e477f82352aff038c6d2557984ea114c3b28a330efa3c4a512c45508a6068451282772ad328aca0cc09f137128966ee8de11b9a19d411382291b1237a401584af0eca1a64a0c4791878e0f641518def0d7e37546f98791144a554e6f98def0cda0f1c1ec82a31baa068c1e781a51ba20b2c156945f04ea37340f493a10042377422a8de100c212544af545f8346069450b8a150041289634a866d0eaa068c0d281eb0042114c22a8ddd1bc21254363892527f6517c512955184ea3732a2fc1a503464e846ee869503d6553401084551bc21254113945f1b1155360d281a32742377401d80451b12372c257947aaa9714b46f04a2588aa378424a8567144902f6307840301792d1e0ef8b468e0308541d282528deb1bd43808668aa6b1a24343858ea95707b40f582c8a9470f247ef549ba6b200fc5f254938aea16429eec3411a194e4e13282cea6831b2424184ce850702b40db427f85060ed413f4d6d8ac652aa5a3c1d7039a2e12405d2872002125c94f432f8eee526a084cd6d065e042440581c5168d4cf69ee82129a57102440f4c57883e315a084c32f101604240e58d2aa5fb185cacb4be58c2e2f926a3c4291a8b18bc41e4d2b839a350a686c68f040d33fe30b8d0c99470e9410d824a85a318ac2448548859b0b441e682cc8b33026c1b2c11d231d06be20081ae82130cbc405810906ca35b46518d1119fe0fac30585991a92107c31192f11a8e1ebca058d2b12c24bec41587c71a82189431e8d3f8ad22162695c80d2b321ba469f856f1a8916669788ca31a56344430585991ad534ae31482e705b2351466e8a7790921e663a08d2a8b33152c67f8d470f5e1fec314882519460fac53b8a7b0c7a21242b08d451a7e1ba48d780a10bfe56648d4896112d20eec12c825b116e240c4378cdd050613e43b88e7303ea175c34a87bf0e621e642cc512f8f7e0df26b6c1cb101535ae30595689ad304742c84d67842a221c1654d658d0a081a6b1c4290fbd34ae215883e9a23182c98e4d0d82362f925f4ccb11ace1bac6b14be78c1218a4422863e97cb10249774be38c1244ba5e8c09b020e50724a4c56f27b50d960df81cb17a10cbe084880b065e0d944a44bcb919623125d7c85506d52e1e3048d0c96b71c7c104842305952256182838d018a22524a4c3ad16b632d44a495af170d2d6e1d68baf17d22f9417f95b3088e212c5ad83fb07ee528a5adc3ad13ee10fc1e5840b17c606cc5e58b5b2aa2070c31187c91ad620ac4b992ff2a992f8e0d994a2979706cc5f192fd17ce2d6c5e5861d0bfa54044b992ff2a96203a674c25905b246a25f4c3ad12922f9668883f717c92ebe5d78ce910aa2fa25f2c1bf03662f92674c3ad088e0bfc5f4c1bf2b5e2f925d7c1cd175d04162be8104975f0c641d6819b1ad20bfcad984471ad6212c6b6841f0c462ebc1e183c107f62f8caa993312aa2258497d882b0f7e1f1c1bf81491ac92ebe1f58bbf13ee33a4695825916bd0d96197880b06ca2eba5dfc42326792ebead7939286cb0cbc40581092b620d94212884d279a568ca9b871f17be524c97e81bf0dd22efc17387af27d625a445b886f075a1db422380e905e6566c5d74bdf8c1255e21b2c32f06ca4d04ad78be886cb0cbcad7880b065e0424ad883652afe0fcc37483a30c46107c0df862717be258497d882b2b8654d25efc8110bf217fcae08bdeab871efc3e38be1029256fe10a8380aaff56fca85c3fd10a63e921b2c80b065e0d940df95af17950d96405862302120cbcad883652afe542c48c557f8212202c19795b10dd255fc1f9880b0c460cbca80897325fe20442ff95af17be189cae0c5610c7555fe1f986230bf2542c408436590160d940df957e86cb202c19783652b7f06fcad78be6aaff182cabf55bd87fa4da2adbc5dd0b6956c60df8b9d2b5f0fec0d94c5d8c46107c3e68c5cab47182cad0c84d2a3554de1fb83a9088554d65f48baf2a5b1c94a90c41f0c4620b2a8dc6290c79537e21288470885528e5df81c31a1d4c7e2728098a5fb0fcc1f88be6835f046c0d74cb38aa254925c3ccb303862e725adcbe9038635b2197c80b02122d6c5c381c5065d3436429936898c317fc4084c5f867e1ef25afc7fd0f920c144bd882a96771ebcab2432f865e54da596c8030c8d2c6e16d953a865f2c1c305832f16ba0d964299530865f538c04d83fb0c164bbc0d083f30dd20b9c5968969116e566c4b28b1b04ae108c59d8b5f1006213431483df088620f419783650f4604f2596c80d0f5e2cb259dc4230c46258497d950116760bccac74b87970e202a624c3f708852d6e4058c4918be537c5ad4c5faa5a202a62ec139105e315e97e81ba9893202c624860b18ae54845ad4c57838a202a624c1cd038a2d6261ec4212b1d302e3179100970f0714a9a494985fe5082405cd0d18ba0424ad08c5f101631245c38af32946316c1d6951b1096318430d894912c2) (q (ReplayFast.packedGroup 6 0x17d41e385e307aa362401e803b0072147c6ee94271b9a27a46f4892f145656c40428249161237641a18395192928ae35484cd0ef6454a4f4c6750eca2534450889d11da249c4528de50a56378424a86990d8d25c60788de48e4f038c34e872701e214c46f2495d89e212bc230493f8d52519249ac5e30be21642497c5e30be2165a34ec69d0f22008c49a892f127e09d433b93f71136227c49b893312ba36e401e8f0692bb24fc33b827505520f641e786d70eb61cb4378869f12ba00f4ad8938d1ded25761ec83cf1b1236a4075938d1b5924be1ec82a9079e0b3c4b889e90dae1d6c5158d8901d625746d6892f271a24dca578da8945700ec0738dcc93d336e401d8e7c92e319d4011827527ee226c44f88a1126e24cc476897113d237ca4b8c67508b61b5c3ad872d12ba1bc434f954b2b61230644e88c0927f24fc024803d1b2924fe6d2803b1cd524d634e8791004624fca1389350cee4fdc44d893707b20f3c15480f101c637946f9938d0dae1d6c396869f1bc124fe1ec83cf0d3a0b3c15481a3034a4e8407880e31bca37cc4b8938d0dae1d6c6f0869f00aa1cb423b88f7127d25c66ee849712e128962968f3892e337746f084a90a5a379249ac0e31b991a7634e8a2b034a034449a80cb1b1924d6071869d94560f1c1ec82a30f2224d451294270bc617ac2fa85f112e2008c6e68d890cee4fdc44d93110d3a374451bc05323d91a7636b875b1b9a19dc01193f7113e24cc378889d124e226c0f1800d001e0f1c1ea8a371bd21abc119938b1bb21a746ee95b10896290448e87970cd21a043678df5068a0c9464c4a418d3e286e6f0852d0e4f035c6e4469d9bb237340f1800d001e0f1c1ea80470d06372c1a1866906461e5c50d8c7f123a1a743938df90f9e327251bc695096e1b1a515c3c707b20a8c3c88935144a509c51581a1155e37241578a33972a06fc6024a2b8bc617d43c8803d0a3e0f1c1ec82a3126a2894a1381a5145607e444f893312ba03440658e10945700f40d28e6b09e2321c15780cb1c09289673e86771be607e445088ed144a00f40718db8937306844dc4a259be6008c78389e989e2119249ac791078e0f6415185f5034606842f181a52742011428f89351e0e37cc72184f104ee26e60d48b9e926b1e4401d81a503464e8401189b92afe13c433a895d126a26f6476846493731d6c36b803b1b1226e46e882291bd21a54aa649b9855a1a840298863a99208423c8c3c707b20a8c2fa81a3079e178c0d288630f2207a40f893a11456008428f8455137226f413b8a251be637746f08dd12aa60b2c3ad82ad1bd2292412086d31b12125c52049bd8bc617d428f83d903420f3c6f78f552b2e0b2c74e82ad1486028c4de49b9878e0f641518791034a068c0f480210ca6081c0d083cf13d226e497c81c114411e4643183c707b20a8c0d183cf034a28dcab494272b8a3a8416581eb0042114caa895b1283237cc3ad8a330f2237a43c58dfca8330684a0c5551a84e06844dc809f1bdd3a86a13945f155e17d40d185eb034a3a840f5802108aa1522a13d4272aa237baab4ca3710c60f1c1ec82a30bea068c1e785e3034a147c229802103d60b2c5578ea128be509cae38deea84f09cc13b8e789d43509c15782ab1d41509e2fa85eb0bc617c470382ad27292abe0d280ca946f218c1e383d9054617d40d183cf0bc606947618dd51d8e399c51b82790a3e114c01081eb05963a24a2f82b30196382a431c3c707b20a8c2fa81a30bc606944318ec31baa28ac7338279146e147428f8453004207ac32a8e89284e07e475b889b0d4e0184988821113ca14c40628e0a946f399c13c81a3034a571427784f11d763acc229802103d6195423784c9098e093a515cdd51d860f1c1ec82a30bea068c0d085e3034a07a49d080210a3e3acc2788a2b013a2742431c3c707b20a8c2fa81a3079e178c0d28a372ad2218c1648aaf03d24e84010851f08aa57246e88dc91bba378402c93d9092a125c6f482411b11572613b95c928bd2abe1e783c707b20a8c51b8863059255a42fa81a30bc60694ae38277155e517c01084530a3e5726ae284f11d1e0aac70855c79ba237246e682ab04ea517a557c3cf078e0f641518a3710c60b24ab4827728be2abcae485632b8d57260d08277136e027cae255c785c228ba557c3c707b20a8cab48863146e19542fa85eb0bc614742a095c5284e56c2431d569078e0f641518a370bea178c298851d0a7614c40d181a5155e09dcae295b109de114c9d08e971e2e008400186a700c219540fc846f1136123c4314aaf8a62068c0d28de50ece2abc6e682752b8a56c422980212b8e28ba557c531034606940f493a1004256c455795c78e86032aae2c1a3034a289c5158020ab6356c427784eb1bb956c66f284f11df555a61e383d90546068c0d29569004237bc0f48e7904e606844db95b12b87027c51355b19bde17d42f1851d0a62034470f54278bea178cad8942708dd56c625f84bd049d55e6abc852b1e3d55e635380612af155a61e383d9054628dc74e8def0bea178c22984550a3e3c0c78f802f0d4e0184ab48e7904e619f451593f709da226c79a93112af351ac2988e1eaad355a47a382412af155a674e84551e3e018435384531e061254ab488f708ed55a603086a7034a22b4a3082111c3e0aa40654a378bea) (ReplayFast.packedGroup 6 0x17d42f58dd11b9a27449fc89ff1bd2132c4f4853e93ff126c89594ca93a3068c0d289d11bba1a2401e846f0042123c33191670e2e37cc3ba8dfc93a31a9c24891671be619146f48769212926664cc8661078e0f64276829d0d3a194c2fa85e308a6146c38b83cf2ad62aba4ccc5f508e23d02276c02f0bea068c2f581a503d200ec01084550a823ca40d281a3274217d42f1851b03d200bc01d802109da1e440758ddd1ba212443538061034a032c154942489db115401783c703420f3c6f08ef709da27444ff81a9037a070471d89991502062c21f52c587b20f3c0d280cb0a760b2a794cde501ce1e42791c1a113ca26dc0de89849e1f12540844e1b88e23b2a4f4c67f0ee64f9a393c29d0e3100be017872692e314b470d402f92e23c3c79183d913d20f1c017829d125e07a40d181a508aa4e3a791c3c707b200bc14e89e9079e2abc11482ca9b4300940158ddc937b0f1c1e7843e925f17d42f5854882574dec38a402f8d3a04ac01780ed0f2104ae3c1867f0a121c5c32b8156805f27a46c4879107b20f3c01782cb155e24ba017c79113d21a7433f87831b12368438c8715034a068c3318661004200bc0d281a30d3a19fc38a86630cc2008432f8229009604ac3de402f9b4a3c8c27482291b7a19e40178d95232a26f44504f239b4a36f433c8db907b20f3c2f185f11b320b2c5578d8d00b23ca46cc8d95232a4c4c8f64da19b4a36e41ec83cf1b4208a416582291b320ab46e2881503d2178c2f88f231e5301142cb4f238f06068c0d2802128be0b9c5244da19b721e0c33f8d951e523c8c96282331b8a368440a87f51b794b166ca82731b720f640d083cf1b320b2c156809f17293ca66ca86930d5e1ab46cc8da9055a0184a438f27a6260842791d4870cfa00bc45088ed289a1182789c029004a3732787c7911bd2038c6d84ed9808a4f7262fc4d5021127a64f487910a623b624f4c79113d2362250dca1b095e12d477d4a1b9b5a129c6d2497194361c9e3c889710e4d286e62f87911e1e128c0718a1a9e1f317c3c88d8901a23634296849f1b513c2e1638e629db3035c0718dc88e4f1c9c6c44ecb8bea17ac29f4e9380c2257a62fc7910d3a0f640d183c7034a3a4c62f8d891b4a1a249d0829d1b2a41dc6dc86d90fe236f46e288150eea1c5262fc7910d3a0f640d183c7034a1fdc3f887eb18be4e8414e8ecb01c637d2765cecb01c237f2765c8151d961e144b8c0e112e13b2e34484530346069438a87190cc64ca262fc5e30be23b647858f1318be3c3a749c69d08b61fdc3f887eb1d26178c2f88da11b7a37146e08c5f8d0e1e6c40a8c5f0b213a4e3c887eb0fe200ac96294bf11ce4d9c98893fb124e5244791936d0ed23ca47658e9300aa4c9c2e1807c9d273a4c7934f2980a60b841084f238f2252fc9b3892729221fac22d85e30be21a6434d858f295e3a4e2f585f11e463ca47968e9310621e6c96554af81e23b2a962c02b25894c9e02a84789d973b2c6f28f39019a14ec70b4ecb8a5614b46f980cd1c412c262958da88f231e4475f8b090fee3ab2584c7911d7e1a747658b09264e0424045869d0f223afc58493270212068c0d29419004207a40f5824ea833114c22a84d49d971e4475f81a31d96053c1b894189d972c2476585e30be2509e2c8872b834606842f185f10e5604b2765ce490f223afc5848dd507b2068c1e381a1034a114c9d08021053a509c0b18e330b1a1fc47655427930a02744be5327891e12ac2588ed59d663aec768c68914552c263c88ebf1baa1a74a138e89161212dc2558d9d007a3aca584c69b1cfa37541ec83c70bc617c43f58ed116121b1c3aa87f11d963b54343879b102a1ef4095833d0b220a7423587189613249c9b393271611509e1188b08a8331fac7685327807a00e475989051c6539f633786711d6601247334a2b8a1211ba3c8c69d0bea068c2f181a514561e4401084531cfa146c22986610cfe178c2f88ed50f021c4c40a858e9cfb37540d281a314561e4401084531d6600bc22a8eb70cc21994721869d0cfe0f641e38783092639f414e8e670e2e19f4274846111ce23bc98893fb10fa50646ce83771e0e3b447568233264e3a22a0cc4cd02113c1e02a8c9c9cfb115475b84531d66124c01786650daa13346ce8055047e08a47568e89193a52f443a8ed126224fec9934c9d830601f23c8cdd503d2399c01683c707b20a743318a2b1c861a7433f87910da61c5c2748e7d1d764fe42658c9c9cfb123c0f48e67098e13047598eb70cfa39f447384609d431e0c36a47918cfe1e4273ec1eb1d12018435381a326224fec8b184791c92166c0ac834d22fd390e0d181a5297137e62fa85eb0d521ab429f4c7f89220422515ca2b1b3a03846ea4a2b98fe178c2f88a2a993b03946ce4c7f8d3a31fc6ea47918f221b5263fc0471c6600f46ce802302f2327463f86af0d5a1aac7448eb71da21674a0b4c9d807a36742638c9c98ff00f46ce8c7f0f06055a63fcebb126b12cc08447918f023b5234ec7910d3a375449a8c7f1d6532760728eba98ff00f4584c0e11b3924d63c88b09008a116c49a4b098d3a375476187910046399c278867508ca23bc43581f8948714b470f469d8d3a039c6f74a41807a28ae01c859093d314c4497c0d11b191c9e0758dac8d3b0f1c1ec82a30f221a7439380e70046))))) (q (q (q (ReplayFast.packedGroup 6 0x65c73c81a503464e8401284bb1e3e01542638f470d32123c03e887526224fec99391630b36395c03580711c3e3a74a30917f1d860d3411b819502a527261628f350a82131c7a387f10b1a3d620cbc2c51e6a15042648db5004a131c7a381970fe23d620cbc1971ba10c7e3fb8ee4832f0b1479a8541099236d42638f470ce212ec78f80550d32123c6c3819729a221d43f887f70fd64fec7ac8ee51eba4c9c8b1859b063e508c74e45418a8204244e48e1f00de018c78f84a11b6927264e48f03058a3cd46f480cf1bdd272608489c9095a36d24e4c541000e018c0348e1f1e3e12547a3824107b20f1c0d081a5019e37bc0598247053d15062a08f471be637bc34e89c91e060afc0678e1e857f0b1479a81a50a5a032c78f82bf0d32125474e80611e4d27266f98def0a823d1c1628f3507b2068c1e381a1034a114c9d082a51de200847948f2d0a563c7c24f89c9013a288a796ce1f03d63a741ec81a1079e3d5416982b31376027450a4f299be61a7477885411e8e06940d18453004207ac74e869b058a3cd42968f1f00c2127c793c1a51e4d3bc60d285411e8e00f46da8df30d3a37bc7788f1f0d32128c02a80cd1c3e3c9e06582a9057e11dc9e88e9c9de300f46da8df31bde0b1479a852d019a387a6f9c5411e8e0b1479a8de91e0637cc01b8db51c7712bc0844df38a823d1c1628f351c763c7c2958f550d2a11546f48f030cde068c0d081a5016637f4010852d04da3a740f48e1f1cf2016415980351be53b7e98993f69c7715047a38e3b021137a60218de89c770b1479a84a3092a36d478180371bd3142c8384de587b20f1c0d081a5016a02e4020829e8a8337942a08db49bcb0b1479a8de526b63c0c6f48ec31c76390476f8e790cfa3c9c74e82331dca00cc44d93fb01ae387c29685311e3e3d5402a869f1de13c9e1ec8de51bd20f1c71d8e411dbe0a7c73c8ec3058a3cd40298f2711ce4c448f695791ea93c9e1628f3526b63c0c01581a11e4e3c7c24b91bd09d202e2793c2c51e6a14b406b8e1e9de3125c23b4edf858a3cd49ad8f030056068c0d281e9008208a411f80211d3a3b9422a805302ee3b7a71dcde9058a3cd49ad8f0300560f640d183c70342069401f8e3b053e07a411481fd00423a74096845500a6056c76fcf1f092e51e271dc1a1034a02ca6f4c2c51e6a4d6c781802b0476091473c8ee51bd222844768e3b05da42d406a8e1e9c770b1479a935b1e0619f40d081a5016600fc9d98e409bd319f40d081a527ee00cc1368e41007e02ca6f2cdef0a8203846da4ddda88646f26e4c497021115061ec83c7034206941208247005e0a7c01b80b2858b17d42f5854b058a15046e48def1bba152c1ec83c71bd2379471d824709623d1a6f2cde51c7612fc0844dfd834606940f58075004137962a585e30bea14641628e1f1b9237bc83880371bc90b166fe82c49be73c9c9fb42c58a9637cc76182c500c638ee0778db4858b17d42f581a501960b1429f4dfd9b9237bc2a58df31d8637840d2806f05da032a6f9cddd1b9237bc2a583d9078e0b546f4c29f1bc317d40d085e3034a02e405980430a3137766e48def0a9617d40d185e3034a01046f08ddc9bcb03646da4de19bc2152c2fa85eb0a8237246f78041034206946f28ec3051a02ca6f2c06301e236d26f0c06900de36d406c8e1e9bbb4e8428c90709b9337240728db49b93034c70f854b0bea178c04d851d0bd6018c6e4869d058a0afc7aa8e9d0a7e37747818de10d421d7425391649bc3091c7a34ddd80d200f46fc84bf0caa11ba6e8c58d1c8137260d280630195362633686c68f23180c1fa881089db05b42cf9416811300bc0448dd501c2033c6ce80631c15022607680e701b636240318dc8805f00bc3c8808b078e06841e78089087e14f2044c69d09da00bc4dc85f10bc61e440458089284d1e463c880e70f2204246e88aaf1bb9374634e802f09da26e41ec83cf1bc20b3c165852d1ba1378634e802f09da26e41ec83cf0a6214ac1648dd1846a37426eec0db1b9137466ee8de9092a37826e6c4ab021128ae6e684ab1455373677b849f1dfd28ae2498f1a93a3194c32a802093731a2401e84c9145526664e381bf13e913b601784ed1b9a266411a8f30933300bc27681eb1bf2373477d866f1bca1a744e886d90bea178c28d879107b2068c1e381a50462089c14e89990006465444e89271372008422a86531e2e1c5c24a86990eaa4db24dcc0031dbe0f1c0d083d5007238f41a189b90646027c5cb4dcd8f2203ac01784ed03d637e46ee8791046a089c6f48dcd094e374401a866f094e068c0d2802108aa378434c947525b9274601784ed03d637e43c889d1044e37f471d8dcd1bd237cc6ee80350ce2129ca3a94909c771e4401784ed03d637e44e8822701d637f66f28efb1e723cc400184ab20ed27fe22a853e93a300bc11a84ec93333794139800289db0f641e781a513a213b416580ca89db274434e8791005e3ca427683c707b20a744cc89ff0bea17ac2f185f10a7637847368f1b04e64ac43b488a111da50b477b8f2d1bf21dd451749d19e521e4407589d09bf3068c0d28453007a00824e8cf290f22037c6e4499993320f1c1ec84ed053a3ca401787910d3a03ac4e84dd1811204224ffc69d078e0f64276829d005e19fc6fc86450ee63bc49fc49d188e2) (ReplayFast.packedGroup 6 0x39b4001869925ba249424090b522463c2c29f42c78bea17ac77b8efb1cd61a643b486710d8e24944359123216a3a3c163853e9bbb3bdc6e58e8e9bb317d42f585e30be239b47318dcb80c2395a3aec0350eb936867338eb3006a38ba4f4c061235521ae77d80df1c21120600180df1c090cee01a867d27ed07de0d081a5016605de38480b4821b05e419d810d091e27a40bb8e0b1d9505de19d81790bea17ac0bb802f00de1204435417782ee07dc0bc84551bfa03c406b869d1c2e289603792c490d71514086848f02f221ac19d410d82ee04347038088821b07dc0868e9d02ee11546fe8da1258a28940fb4da183ee01bc51244818d5a19fc3b984810da9043619d8ddd021a00940138dcb1b423c4c11f8dd90b1a1fd46fa4ddd82f20cec0bb810d1bba00a40fb8e3301e2000a719c17902ee386e0d081a5053202ca6eec029005606840d28dd51b4239ac2878e80821b05dc0bc80890d3a386c044847103ee05e419d867f0bd61b643b98e330e261c54274850f0532043438e8e3d01e23a5c6ee8ec29c7b0694163806d019528960788a24821b01dc078810c9c6705dc04481790342069405a871101651cae00b8f6683ef05e40fb872a9c5f05e40d081a5016a02cc274826d0532399c33e875d88c24d849fb41f79c1607dc03b84d1011205e40bb875c9c1705e40bb869d01111cae0bb81f71d6e1cac0844dd5898e3b42395c48f092e127476a41f783ee01bc705817702f203346ea80d90d3a3aea0fbc45502ee37f4744805306761ab40bc81a30342069401780211cfa52dc0f48eb31cce19f40fb872b1c9205b403e887726ce22748de93f709d23b92395c1e900ee092c2f185f10e56061c2c8472b8346178c0a8872b292507de33f848f09523a8475d4177800e00bc02180ed1d6612b4003802f007e03b471980411cce010c759833b02ee08cc0fb8eac82ef03b40bb8eb7000e0cec0bc8a1b1c5e3aea0bbc007005e00fc0768e330082399c0218eb3004605e419d805502ee3ab41198e891c7a1aa471b82a91cad38f67448ec71c7a46ac7054177806605dca2988a09d3b03c478b4e578d4e509271ec3d9079e0b2c5574e37801a003c33f83c70bc61b643b986690ea6395c38980af0e2900ce33e80329bdf010c6c3c03f0b21286e356867f0f06130436a486b8d5a19fc750433b80ee05e4044833b091e522c6f7886b094612bc50d8e3d1ded21ae19d808902f2123ca458def1dfe125c4358f1a92e307a4020802086770cec0768ebe90d703c406b89711e611d7628a907086770cec4358e37011221ac19d875d08aa361c6fe80431df63acc71ec0d70a5a38426c3c08910d60cec3ae8d8702f2068c0d28e9d274238040018f391d763a5c3388e3c9d3b4b1475980d71c21380634492389b0f05e4761800720e11d7619d886b011205e43ae800700de1a746c3475d867621ac71b8e010cde0cec435808900ee1d7475d8e070082093a703c69d02f11d7696280d71c0e1d7471ec05312bd380619d886b08aa02246fe803f1de2035c74e8e3d0a5a3802778cebb0a5a03547054e9d9c6e035c3ae86950ebe51ea71bc53b0a56361e75d8a2581ae385a3aec5f50bd6178c2f88a2527290cee43580890676361c0218179034203c406c8eb31c1614ec76386950eba4db44939367113a3bc474e80b89c5f03649628e0a9b0f0cec0448d8702f206840d280f101663a749b08ef09b0f21ac22a8dfd011201dc0bc81a1034a02ec14c824e867721ac22a808900ee05e40d081a5004600ac01480271bfa0cec28a80bb0532361c717433b9cd638dc3458299040e0cec129486b811203b44358eb69de313a428785151d764f947594e9d82f209b414c894d1ccd39f60d081a51d3921ae02a81790342069474e81790342069473e80b50d3a02cc27485151d7609b414c8eb327ca399c477886b129939f634c81a10082399c77880431d6639f434c91b49de302e4136894d27fa11da772c26d01753b0e28785151df53a76011802b00523acc73385151d030a6405d4e7989ae042272bce571c3e219a72bc5eb079e0f542f887a7102a20f2720c66f08c1255e35389569c3f1b6441887750ea537ce326832e9bdf3afc2578eb29ba310f442c4db580e616c26c3c58d0fe23a02521c149031d27d64fa81c1039e27624fac9c703862a224e8c1a113a127564fa89b503b228224e8c9d113ea07544da49d1837e072c4e349c983422d1a34ec50f20e115060d0831f93aa06fc50242c583424e1a15fc1a3034a27420cbc5f50bd64fba0bcc541058a3cd415f8db509863c7c2668f470d32123c0d1817911ce4fec8b187eb1cae3d743fb80651dca0dc40c4814e82f315040bc8f03032e39e433e803528b10afe15f8f1f00aa05e478181971cf200d42a0848f063d0afe0bc8f03032e39e401a8541091e0afc18fd185032e39e42a081791e0619f401a848f25c10afe1628f35009e290a0cbc541058a3cd418f8f1f09823d1c0cb803b1b6a001c020869d1bde05e478180cd057e387a18fc197000e010434e8541007611c40bc823b09a9065e0bc8f030a82123c1628f35032e3d1c26684c11b6a3c7c0158055047e3b94114818300fa4f1474e4197832e36d411e831e832f03842a082c51e6a06840d28def0abe02d20bcc2c51e6a05e46f48dee82f30b1479a8541099236d44e48e4102f2)) (q (ReplayFast.packedGroup 6 0x20a28dac56709b13ca631580749b83099c794439f873e0c2c6e051aba65a219a8d3c1f1068945f6307840322f9465639f911a9adb18bc6b6411f823e0d0a8c2c705104145f63dc8822a2df1d042b185e286ab0d5415a51658c5635b21abc357056d4566374825904f93d661c7920699e73d646794de181623782895c1f104a133b667680c518c9446e317883ea12b15d4a1a42b187760ac41ad507781925332838c1230685049685a8007133d045608a81250041178e0d0862f09ba18542f1853ea01f18347784ed18da60bd47684f67881e10446104f5d82460d227acc0c518e93d5616e82e919e53d3e1e983c507b23c7a7a3cb6902722be27a0c3d3078a0d1279cc21705a53cd659f8d330266310255ecabd157e19a2798c6e919753cb62ff860317d93ca627186e09e4f31d46308c649dab0c340104de18c2a06da3d0c7d31da917d630685188bc7200c9de85f70d6e1e842d287de8a3b178c2fa8de10a393c5e9778f171fbd3c7e99c915907bd3c6e208840d18813c5e01f80b69e273f7c977803f133d3c2e21593789e0f194432687de9e0724cc44f49ff88ae27fa77dd31303f53bc623385189dcb0ba41718cc28e9b1d343344ed58f9e19a26f4c6111bd13b4610a808b04a53b2e2bb858e9d8f022c26c4e9d8dda3a72131c26309bd3b0e2af93d69d7f157c8d34eb7880a02c41514e1b8802386a750c6e70aaa4c04630c6e718c13a7605082808e6b1cd439d86688e7b18ac2a247378e6e1cf43344b1b883a2c6a74bc4192a193a3e374959086c312541b04d898d36362264ec05319393a262508f069d030facac94e7d8d324b7233dc41d2b050c9e33d8326994701fc6514e758aea35a2736c4072ab939ae1ff95569cc712dc8be4e5780be53ba724c05325b1245602c946a8fff1ffc48a4dc58c4637126d6c4191b5936a63138da89b2b189c6ca4e3d806a46f271bc67f252938ce1fe94de9c5f12b4a444e1f87e6566270dc6112a21385e1f4932292e31fac7a7492183422482231c68b08c50cde19b89709bfb11546fe4b8787fa2e1a695c6171a55384626594c280eb01d49ab4e0b809245ba702c219269d380688d827a9beb264ca45829c9bdf3f7ca4d80b69bd34bbc7ef808f2701377610d8063049d376609381b69b8b107c4154dc18806048c3dc83469b7308548744dad8c3e540a6d4c4dd0ac215126d0c6b70b4a12326ccc4052aed365630385610c710d5e97d882d105217541ab88d29b2710040d94d9185be4ffa6c6c85126d5361e21394e898bf0b2c167808f2a7d2c261e683c105f61c2415149c99392151250dc7111041272685a806f0a7d20ee21587411075118e0208299040d0d86015866f264a1a64015866f0b8652a4231435f86c20edc1af497181fa4b4a497c053279523c6983862b098a530c30685750a8d1ad6306869d89ba191a322c06501f606140aa45eb834606944b84327864e07ea240c03526650cbe4788210858f157c38e419780d60562086c52b05a5008e0868197058e36b46ce802301be3632163c023021a065c1ec83cf065e0b3c584810d032e12046d88023079e0cbca5582c7011211c424f85eb0086317a2f5c1a3034a0084a0c8108890305e401183d9079e0cbc16782c9021a065c044850f04524d6c29586451b2a36946d4826d006a1202197c023011205e4497832f0d5e17ac71b869c8bd702242fa85eb0a924d6c2f185f108aa361c6fe432f925e04340cb80231b3a02240bc8db1065e36e43af86950d6a36a422a8dfd1c0200fc6d28d9112bf12aca3d46b58bea17acace432f821a065c6d8892f058e02240bc850f0bd60f3c36c86b50eee1d4c9c587f11b7a1a1c19787130532205412a836f107924be0868197004636346ce81791b3201644978da912be36c424f93d892bf04340cb8179004636346cc8059125e36a46ce808926b6369424993d8925f36640448d9d1c0214ac6d28db910d6286c6d8486b8cde12ac4af42c7811205e4003869c804702240bc8023000e1a740868197004601bc6d4806b1b2601b46cc86a7009a36740bc8dad0932459ca77894f1b7223e46e094990d62403c1548e1f1b89008e0868197011242d415480231b5a0b1c6cc92c51b5212646e542c7804638f41634023821a065c04481790342143c34e852d1bd202e401180411b5236941368d950903124ca7342c7811217d42f585e30be214fc22a8def1bf907de1d6824a832f38140bc81a3034a07dc017869d20e214540cb81eb0042115411a82c6832f38140d281a103ee00bc059826d02f241c428a84e91c36065c2478481216a4b141548dd90eba3772240c1f7005e38140bc8e1b032e123c83885151b4206940d080b304da13a434e886b0eba12020fbc083032f022470281790bd617c434e8e1b2916065c721806900ce018c03285b3089207dc51586a9125d07de0d281a1016609b483884e902f2386c6d0875d1be9065e0bc8e05034a522c70d869d034617ac2f181f7032e023416384551bfa008412683ad0c762722163d07102f206940d080b304da13a470d8a2b1b420b1c73a8eff0ebb19f43ae41979c0a05e434e819683ef38148388179034a0684059870f03ed27264e485409c0f129c08441f783ee1b52702c007006e00ba6facef71d1e50a470842c78342069405a84e9016609b42fa85eb0bc617c4163866f0eba) (q (ReplayFast.packedGroup 6 0xaf418d8973128a20a43f6876aacc330840df8bb499b31ba467b87fd179e336404e860304b20c7415e565b9112190cb2d9658acbf386c59855e9827257a2b2ecc33038a2cc2b2dc2e72cb60fcc9c383fb074259541ab95ab2cad596e1f9938707f6110c223842108460b54b2a83572cad59665b981c518ed595e61081c51641595662081c5167d31261d38c4886af1c943fe86e904b20d5c45889432b3603a43b642bd857a36049394889a80656bca08431d8332222418e81aaaca710146f04dd98c2210140558dd8ac6f1ba4b1b56518566474ab27c6e91c2d593605681b0ac970a54180564987d254bab23c3e9102159169ac949b1bde267c9c9564387de46f697d91bd0baa5402b20c6110c8d58feae293789dd71adc775563d87a21ad2b1dc3ad2b6558e612c83eb10c158de3d7880cac6b1c2475b52d3860a0e2c96955cb8c9a1a2ca7353538e4a0b8463292390aaa4d4a39ec62b2b961cf2b19c38b06550c8697f880d04fb22cc430832104f90c6e37483f325fe0c6c798c5d1102136069aa86d92c110c6e12c83f30ff622cc430831b22b135ce6548d5d1ab6357c670830129d135c66b88d73198a1bac6c04d719ae21b9c7984d719ae2330a50dc407143558c63a8961c815f07fc057560d880e0f7a7aacf552c1a3382b17c29d0db21a2c389562d803600540654723885218bcb12874510811b0639186c10edd54561dd83032a2a0ad2320c3f90c8158ae1c5835ca9fb1054a7e56298f3e1ef2b13d5f30bed589631786690f421d2c42040af815e0a723d2c7a50afa0c5ab11d3432af957eeb1195fb1a09588e1c9838d1a455886189837cac3f313c1748c7486530c14194561d85da0854213934eac37130c0464d338f9234ca18ac805062a0f7ab0cc019001602d28dec3052379585e23e84d6ac2b2004307857524e216cab09c3ef18c158460ff808504a9583e0f481eb049958367aa82e11ab557be1dd83032bdd582e01b80b4ac1319343a95607826a57a2b02c69b042546f63fe87c9237934e66c18cf51a7248e46c04d0d849a343412956038726313ab00c68f0082081aaffc2f30846563a962c79b0fb51ec621492c48f5b10841d084408c971eb43d8864aabfb1ab433455fb871e33f246ad2fb0cf50c76191831d11aa09ea444c3eb1111522637186eb10422fb267bd48919b2106467b55f9ab6a10faadfc12f0f7e56faafbcc3307123102a6bc03f29ad57d61888db8abe715e42bb8316911b0e8422348899112223446988b72bd557c6901812b23fd343601d8d0cabdf0df4af6c209056d57ae1dd831b04f557a620c87cd281236b2095c6870255579e38f8922857b1c9493a42b9857a0ee415c55e5a662578e9a19528abc31a1415055df8292577631593b6abb7231c19455d9860a25cc4ba88c7119e0cac0b1835cabaf19343de53d384ae4f4aaeac6032a3255f2ae9c6810f79574667a80c518ed573e00d800d016935ee6bd8d331a7535ee3e487cb1af55736423936e8e9b108c17b8d8c8e8f1d1c3a655cb8a9211f42b955c987ca0a02ae3c6db0a9157160088007016d56ee00e800f0165047e101811eab6313dc46e91608bc71d442f14d718dda35c2acec265014e5212accc2711019565e2878718a0fb18ac83e55938e3e0b32772cee519520b9c6ad5591826a04c4636537788ce4ddaac1c6870e2955fe35c87deaaf3099498f557783da07ac165553fa0ee54faab4c86f0ed555762718646aaaf0fcc17386e912ca479c4065553a3fe45a413c903aaaa31a2c38a554f84320b32a46c80729191d3e3a4874f0cd1553630684670b1d552e32b8714aa7f0b349c9821d0041514e01f804106914e7e306939e9d8713747615019a8a634aa069c0d32032033406c9040aa3b15f42fb551584120deaa88c6e90e4a3d5aa86c5450a86138caa74aa983424cb430a8aa8a34f1ea48d3550386861a3c1a354ef8c5e1cfc26e8563139153a639294e911ca48faa74c6e90e4a48ec9aa923e90270fcc14091e7102509fe05086ed04fd539e126825500ce4e2a36ec6dd07bd37ce36c8df30ea5537e300809f2885534640086b486af107445c8356a99b01ac0a751bd882a4bec46591bd11a551662129458a9971abc9c554c3a16a001c95f530f8e4a1074987867aa97f1074a5cc725057552de26e85f4a95f1b143b84e9d87e6387c8f38e9ca9531adc3ed5489882a107469d54798836107463c547587ee0f2c838546b8bb61642a2fc5ef0bc21642a2cc84b23294ece35493b2a8a70cfc5f2544d84be0bb414f54438aaa0b8420e87252a3950d685a80070525509e30b9359052a208aa12c28d06850cd61e98335053d5066a8a8440a473105491c54178c5e20fc41e87450f414ff64288446a7f3214405e5085a14a0d4c84253e7849a1e042234d338f8e34ca9f2c4951fe54f76185837aa7b3155427c53d182ee0a7280ccf852032039485940d39f0a3dcc0698fc4a79713742a453c580ca053a9d9c6ab1081025604a90b505454e8623e93958c5614fa9bdc79321154de601b808ca6c31aac3ed53578ab24cce362876ea65301940aa5325806e0a72991c42508854c063548752a5c30be497c52dd84aa0934033940ea5b302ac14e52d382620d7283ed07d0b654b163ea8840a1371cfc4204145828a426a958c5d510554a563078822a4731f24add51bd8562) (ReplayFast.packedGroup 6 0x86e1ab864104364bc49df421b84360514317936f06ae0c6c32093bf10720f04200883d107e258c85f85310a7648bc91184990db92aa6045857292c757449df8d390f5e39d4921483986ae4efc0d986408dbb03bc084808b1f9d086e0a2862f0c8206844018429107a20fc3e987450436102430b93392355086e0a2862f085220fc38f936f06ae0c6c320880315524efc1d29207043642fc7a38963282e34e4200830b0236540a10dc31b028a18bc214883f069a4dbc298853b245e488c24c94c723a6086c85a80e9209514be5618f3486af0c6c32083fb211a051218dc3570c820c6c0a28e6d26de0c021abc641063634ac97e8409028a200c212844305e60be420481a107422f949ac83370db90c6e32081450a5e0d5c2008839277e0eac98e85db107a0f2c215831b060120e62128c4886af05149b7852f1a8a0d5c18088392706190241cc1451a8e0eba1abc6411a8a0c04202852f028a4efc1ab8cf32ba234e431783ef10721c7ca97811d1bc233b21abcd45277e14bc0a2862f107220f421495fb219e14c41ab4d458a5e05142128d449ceb39d480c452f8a5e4dbc0a246df8d8a0422321c68f0f7914be32186df075a14bc32050198f361ef43269390a02b0fa47504e75a792302e3088e7492c7580c1c980c519c11b7e32081450c864054297d38306010d5e0a28641202a49a429783568c874efc0a282f920320e841d386df0c5a440438f96570c865044b2e89632cb11b7e0a284250c820fec4018c0b03421ac43ef87a307be1b7c0da4c0b9816051280cc1450c8240561fd93229f3f13742af85189ab758b46ad86689f2f1a2c1034f7f9c16081c34585189e8f28140628a44832f35cc0cb4ac3ab223d1a55fc1ff25b12aa65548ac3157e5924544437586e20eba080c375020119063208bd68ed74fc47bb80e71f8919063b58145084a1902793cc6d037e2fd26b9c0190026032a6adc72b003a032a69ccc33018a333a67bc53b0a62133a662c62f0a5644023b5c76b17ad2ff6126824b01161b5245ac3250646441a3b5c76b028a4e1c1d68e328203040418b476b8ed62f5a444cd5b03aa2ff218bc7a3062d1dae9c38145084a54dc3b5888917fe06fc63b4889916a4e1c1d6844705e6051421294032cc20964444871f2235258e12c88898dd20b9c1f98962828b05144448d5f039631e2444c8892b5e05145ba81c518f122260a28821980206fc63c42bd81da405215dc0c9059905160a282bd081206cc15d93be857b2f5c15dc2bd2a820af4ad7814507fa0af44448bbf07fa22d44108fa52cc6598412c82e10e4a106415d4c758332066c5c64a1b87d651a2410c6e329121bac41081bf18c922d65d181bf18210af6444814507fa0af450d9509270e4bf473686e3088a595c20584212caa33142aa82e10e4a4d4c3119524857b222415e82e70c850af60a2888907fa4e1cad5935901362f9408392fd0dc634ac3d488b520321ff4b2b86432cba107415e83a12ca922d61fe844708860b5420584210846595c9c396550e4a4bf473686e30c86096415dd23912ee22f443782bb01ba1db215ec259060a0faca34959b033622d457c88c92c65051615e8cd9028a0e1c15e93bf17ae33dc0e5841307d231d4b0f843311c24bfc79392f31efd33de15e814517ae4efc62793831ab632a41d28d2307e60eac6828d732af92b6eb218ada99eb0f040d94145857a051466ccd5d0363072c63b4145857a051467a938317ad051667a8cd9057a33dc0a281b10396304462086e91a721c641c792729a73072c5048a0517ae4ebcafb8d3883630af466c8cf519ee05146548d23189e06c46a68ee5ac4645820d8cbd7275e32a43748145150a2a24afd8d38828b2f5c77281450396104c1f48c110dd23dfc38c8c651e4e15540d84f7f98224ebcb278c328e43185408c964c85a70504afa41459dca32a41f986e9028a1c646a6855522c206c675092c712d21afc10a8573116e022c895827e828b3b94627841f1952188c5428a8917ae4ebc68293af0dd234e40a2855901ba03a4077810901163dfc8088f97015a029c23180c900423ed408783231f3d051610a86e9084e0d34a92871f0e4206c4ace82d307a60f146dc8921028906c69d782a920aa06c43d7812b259906c630a850f294606c282ac6e907e647bc963820f0a5a22b495988f700c211eca948d73a68658da69ccef524e614bc934850f0362415406790ce8a5f1564077810901163f820d8c4dd0c2a0684297850f0bee06c407f811920ed2f5e5eb81d503962e325ebcbd7037e313a67bc2bd1dca35cc18081cb182253a46104cf5857a4efa66cc2bd06af356c0e58c74857b0d5c15e83ad2cb10af61ab82bd2a1222241d08cf719b24bcc1d69657198a1c9417085550bfe1b9ca21952f0eda033c1da930899b30eb49c34cc598ca07145b14357aa7a0af218dc11b284a06ba15ed65b075a596c444844705aa0af46628c77037e107c5ff83fb1f4a110c2118cf50e4a096406282bb117a25dc69c42bdacb60af460881bf2b5e2e8a15ed65b11120af466c8357084654dc2218c3307f60c6a1abc44705aa56bc1f9966106ae598e5e781bf1881336615e8889088e0b54b2d82f32b5e0fcc66c83572cc10af6b2d84211f4a54dc1fd82bd0ed730cc18dc1bf17890af6b2d8fa507f62224374844705aa0bccb308725083a)))) (q (q (ReplayFast.packedGroup 6 0x8e4b419429124e4d9c452967a99ef115440388050bc217bc0f48cd5162e19a2452c455100e17cc1ee85e90bc207a435b891f1dd63354261868b0d1e3a4474c8e9f0ce63a9a02dc241044e08e411e817b2d0650a449393672622201c2f9880507ba17a42f0880303d20004b43805b08aa1adc2d7891f1dd633543f184c30d1e0d344528e9128c63a9a452d461041e0ab44528e1328c63892452ccf701e63cea02dd6870002089c11c823d02f65a0ca14892726ce4c4402d80611c2a3824a4e82ad1e4a1ac466a8ef90a623904b4484e9114a50b47908de30532513aa4ed68b07920f4421f843103025a3a704c3db07a20b2c3588cd5293a3be202dc227047a5a2cb438001047205ecb4194291252230c493936727f60f6c1e88e9500b63824b4682a905961ac466a8e911c8213a421896930ed25a02b49c2eb01ce09b4a278dd2ad1b3a54b48805b1c1201946b9968d02a15a460458108ad1f33740458b189c2b51840308e14ad1b166c239568b9dba018474656899d32018478c5687847a59e2b42c63b0fc105ee11e8239048205ec76096838fee3ac20bdc925047a08e4113824128523b8c74d817b1e3a52f41208227047208f4492942902f63c74b418dcb1d355a0e1208f5102f63c741138e9b100a200c1568f4b298e0d349a24cd5900e20140f484530d2219a2339c67309d6117a0bdc241044e08f411c88070be60f742f485e10bde07a422a967302f63d447758b178d1e163a0bdc241044e08e411e84551dc6201c40283d107ae07a43df837d02f619a434787e91e99120e155853b1c3905ee74d835107b60f4435982cb1e960ab466a84830116335c58b85a102f639543228e3eace7115474d8ee3100e0f6c2f9880507ba17a41e885e107ae07a434884bf1dd619a47a8837d0d660d441658f4b055a3352a14c8070be60f742f485e103d250a422a96730d223bacb3c5673900e0f6c1e888032ce63a3476d869b29224db477487550ed21acc3a9938d1dc159ce22a88070be620141ee85e90bc207a4b398eeb0cd21accb4187ed1e215a0ea4887ed1ec559ce345868f2ce61a6cb3ec7f31d4d59ce8d687f31eb550a6b39967d28515a062988e98a8531fdc76e8e8d1db619bc73e8ee10a6250a4707567f8d321a6c74a567d900e20140f484530d2219a43589678acf71fb475456798fee59de3f58ef2ace759ccb3ac7f71db959ceb3987f71dd159ce8b387f71d1959c678e8f01092e36cab37c6a7122a4c4c19d564387fa590a197c061065d230646082ea8eb309d49fb447b8d1a58f2199c3330279017e02f85a308f51bc63ac86d704f21bc2197c69b065d59b603a85230c8d59ae3039432accf0fe417e8444a73b13749ce5665acca599c7ff52a587aa0f3c1bd528fa51e4a942529284acd3488c2499214accf12b49425665892612847f848bf80c20ab48f688bf05d54a3e2388499251d3a963538ea4acc7497c2499254acbb495c2499248a51f4a3c24992a4acb74a6424992b2acb31a7c48e51e1a7f611ea7d1c1691f45476e8f0849323b5595e1fd81b4acab17b42ef858eac9b075c5c752cd8c4a5552934c003259a0c94934541987f25062b24c3f72912110a8d1d1a30926465a40ec3fd1039590e429881eac7b18149825483aa6a1c4c4039482ac0f0c14b03561f8aca4f6ab01c2f907f227daafbc3fd10a246121c4c389086557d63a5862f0a7d57461c988e289bf1be426f559b8e161edc4115579883e54a24bdc7fd04b225ec33d5427883e06ea796c407284d35a63088d689da30e94768436180aa0d82744c0291d11312620b8c4885a70e941694dc18bfa3cb2193c031064d031e06395788e931d246e043d987b2008c37183c70545558e0148002a9d7188ca754c5faaee317a700c3eb1c01556e1f5956296bf10645af51d387fe556a18ac1a30629438e22a81eb23a50c361e7963c822304441864f9581de03747ca5007a00e03548714f7781a6035c06880df1eed10b621683deab2317a42f98544a82f18ac2d940eb81e203ac7b853f1a7e2505a676c5e519d955a6039848caa7b004400380b2aa071aec33454e9808611ba134c2690dc152ee7e884951fa5528e925849724b1100e2018822a9130f2c1e08344a8d352ec2a4532383d24c8aa29c617104550962f485f30a7d3f761fb8fdca82f386c98a93c6a7e3386c80c83a9278d1ed62bc8158861f0c3c3da4115822a4bba9a9c29f008202d2991c1ed053d4b66a29899ea58f1b8c01151d38d761bd28d5c27504e6419a895c61726b2023c6f751278d021a141a24bcd8f922f3219ac3ff0669446e7bb900309e23f923b5c76b27e203a40798f72a20f184c28c508d8b22164c3dd846e861b15e41864f3583d23cd282ac09f16f9406670d8b469eab11bc006866892771954331871a861b0c3449d47b58f6a14427a3c009000e032a79ac1eb04951f3e21487cf2c413b560c58189224d39d6050809d171116962d292709bc30b6466f4d478aea191c29185b29a8b10040d093391daa0f7a69cc2e305ba3012679c631277d33b62f685489893188409c81ba97971534a5748e38826238ca9446418c82566a561cbcb0655258eab4897691ab06ec0979514907330440de8b0c8dbb183c9ea881e8c8323544584357a686204218dc1cb1821086e0e58c32828b086c16a8641028a4dbc7aa83fb2119) (q (ReplayFast.packedGroup 6 0x1a4c77344ed80b6368c11d8ee3100a20043f88eed09da07f432144ed8bd207a422985e1100e17cc1ee86911dd63b7476c8e35004e13b20afc4af09463b6c76e86b719a9009602d816b1b463a340298e4d00be08ec771945b115a514401284b70fca3bb476c8e35004e057a012c05f047605ac7718e8d1c9a516c98889250d36016c6d1828f004a3b9c25a94e48907201440087e50c863bb2012c05f047605ac7718e8d1c9a516c453936700b6368c147828d1dce376c01284b70cda3a34726945b262224943df869b129e1b1c24186938eae3ba2012c0250cda25720b5c7ef02d5160e2968e1c8697201c400834a89071acc66a848286970a3caa8416b80be08ec1eb83d106f6016c4028803069605aca548dc282d7115440385f307ba17a42f081e90b063a6c7238ea900a205ac35b8eeb19aa1a3c7488ea70d261af22c1c0530b061adc7a88e5f110605ac4569451096e1f3235ec4af252d160e0298455100e201440181e919aa19a4347858319ee1f8c40285e9100617bc3ed85b48b07160c72a8f011e9a05ac01591a48d2721dc9b38e2e8b0712dc2568f008697017c11d83d707a20dec02d858319aa38247d0880510060d2c3ed8dc286971af41a586928d7b201440187db1cbd0d2e1a7816b069605844418f1c8697201440188ab115a0d2ca28945d00fa166c01587e31e211a4e40288031069160e02d8fa100be08ec1eb83d106f6200c34986bd1d36366c7238e951d52128c58b887527f6160c23c4b1782d6128c070807d1ba6009c1468e311db259f235ec05b1f42017c11d86bd0d623d446e18e5f1e56128c441816b115a51443e6c0e100fa1fcc6fd80271ed20a3476c8e448d7b017c11d83d707a20dec70186bc80bf0f5c1e8837b00b617a42f7825302f61f3434986cb0d521ab42dd805f1c2a3dba02fcfa107a20f5c1bd8b1700be34de1ed83d10596200c75c8e951e4a0d441568cda80bf0f6c1e882cb1006017c7238ea306a6168c66d8d370e4a34d202fc80320a60d4445688f700be396c66d82ad1c95336e66b87c719b52c5e1ed83d105960f5c1bd8eb11d1a393476e8ee906b2168c58b4a6b9e2a125c6e347cd83d20f5c1e8837b00b6094c342817b100e201466a866904a617a42f784550b760f5c1e8837b1c4a1f347138a6b1b863cac24b8f1094d7200c535835106b23932713cd9b1d2a125c7484e2588aa0f5c1e8837b091e1b4c4a78e151d5617a42f784550b76200c7b7835114d729d43e38a6a9c2b0f241e8880110062a5e21f8858929f3a347268edd129e3bca3e6c5e90bde11542dd83d707a20dec4018a69152e2a943e68ef31d520d3c72f4e099c12369c2508ef89c13124c2568daa82f72014401936080b720141e8880307ae089c11e805b06f605eca5483d707a20dec701c5e9100617bc2d9879282f75a1c0bd4cf78fe63da25ebc4ab09623bf258bc2ad19ad22965a38bd68fdb3bd43f68f6e890714ac77e405b8906016c247823d123e59e40bd4483847a016c241817a8efb1df424d84a71df11df678c84951df919ce24f84ab1df1120e24f967482f7016c11e8239044e09044018ee31d363b040bd8f1d00c21a9c339834d06a23d4424186b11e9647b445688f7224a1e4a339c3c90bd20f442f088011006229421f8f5310b2216c339877d0c7519ce7608e9b07b60f441658f4b055a19ca452ce9b1e3a0f6c1e883d706fa120c3eb86b105963d2c76082ad1dc60f241e8843f086216fc66f448399aa124c780417b8472090476082271d3608f4241817b1d363b8c72a834f07ae0f441bd83db114a14ec1658672914b3a6c7718e55069e0f5c1e8837b07b62c5a241c241044e3a6c11e8ee300b6123c11c83db07a20f5c48f8f5106fa0d4424188a5162f0b24339cec11dc60f241e88672914b120c12082271d3608f4771805b091e247c7a8835107ae0f441be82391d820f6c1e4853b059619ce21f843119a5120e11c82411d82089c74d817b855a120a02dc24100b605ec3398f1c82f7016c120817b044e448c74d467380b609040bd9311047a3b8c1138e9b04723b043398e55100a200c4528e1d0556016448a820d20a61a4c1a68e151ea122961208227047208f402d8ec12ce611540bd93111dc63a6c40385f307ba17a42f081e90a763d2c35082ad041e22941a88eeb1ea122962f085ef162d19ce02e8161069e47b478e820d0907120c7a5405b82f64fec988823d0472089c1e883d72d0650a4493936700b60dec452869b28c219cc02e90ff23da383c77491630a763b72339c8050bd2200c2f78e4d1c0633dc72f86731ca216cc03087e323da1ac472d4673900e17cc1ee85e90bc207a422a86b71dd63354345868f1c9e396472e86730a5a394a67bc351297a083c72882ad0a76396a452c22700b605ec9fd8e47114a59fc8b18e94914b016c1138e47047a3a341eb83d106f617a42f788a50d6e3aa42da85a106a6461c0458d28914b1154403880503d219a4347967c906b1f6c754405b844e016c3498cf72cfd016e11c823d02f65a0c988805b114a518470488349c2b16bc3f14e09a7f64c448f68213069a1fdc40288031dd21ac43f1859b0b5e11e476e483582f64c448f6823d106a383c774853b22463b7241ac17b262247b49fd90531c4e3d8c29d88351e55229602d822702f64fec45284771d292296113823d1d1a) (ReplayFast.packedGroup 6 0x3f8c6edc4ab1fe9374e25586d51fe9370e33086531b8537462878295016d370ea9886090e2527fe3bc862713fd369e22b84590c6a18dc2fb4d898f161b526a4c48f0cb6194c36a4cf788aa114c93d84ab253e4a3c247865328a90d9e1b3845508a633da69bc4af27c933de67b8fe309323f9267bc4a509263fca1b3c4ad06cd336e301957b0f213356401862926590d9e22a84530966128493d436386ce0d8a64ec64d0cae1c5a107c351055a083a62bc4cf02112d7633886c6962f15d4a359554960f0fecad24aa587e61ba42fe8810952f0fec6f44a758d0e20544404a69864600c40fd80330cee49f44dc92a693eb143c95349e9a88216424eac447087e0ff442b49af93ea27524cac6711cf9257636c96090e25253e304964291d3167c73048d19dea22ae3fb8f52910717a42f785b11b36370c6d583510b3a34a241acf250b3a3d8a3f4ceb90b3a3b4a3f1c5e90bc25a123c3c5f30bd24f7a365c80110061ae63c78dd0833f201440186b906de1f6a002c19d033e0012336c7e71d99120e7ad87e700ad0e6640388010f061c4a1b0c3611b5612cc78c4361894212646d74225a5e64e1a111c8011006215a101d4151b5e128c78c405b915623440e58398809312c424c8f1c804b0124101802504463ae4076805a8093016c0128225044608a40f4805f0d1e01240768eb10fe63b321a5c7f70fe23bb21a0cb5d16aa1bb4583405f900e201422a950280b7080c01282250452016c403880503d236cc6d18dab08aa1aec02f866884070094112822900b6080c6d987f71b45017e347805e8407080c012822304520122101c7f7004a080c66a86b9044a59da101c4a30d320094112822309060d047588edb1dda19b410181fd06c20d2c9b643618056249c9b38e4109d2038c06b8ddb133e383a1a0c36106810cf635e887726ce0cf2336c8051002190a1a0c18309063c3401282231d6a128c34c805508ee23e447b887d125601f407091ad004e377c7828e390682118a241c025044a120c3f98eda8907009411284a30d3201541119265090505ae402880302d5120e34c936d0fe60d2e3aa848282d71ae43ec415f900a200ca544115896236ba012c05b02d6045401287f11b7d00960af8024867b19bc2579494851b3af4a3091ed046f3cec78c853b1c3105ae0128237022a03b40af87f11d99057e4028801067a190a08ac025047e016c6d98237009303b4760402582be05ac0248025100e201440181e9022a0a3422a86690d1e3d341a585af0fb10d2e3f48f50851b057c0b5811519aa3a6c02d8f1d2ce213b43364115869605ac0af8e9b00b6094c012865b0c9a19b435b86b1022a03846f541159e963c7402d8041051a081c08a8e1d13d2123c24e9671125a3cca08ac28d00820f242f081e900d6023c08a92be8cdb05ac0af804904771fbc7a8415f869601242f483d107ae17bc0f4823b0d0a08140af86cb0d561b34354837d0cda16c41e483d11006385422087871a5a34a43e6c7c71edd1e1e401838f1a921f247b7466d87ae0f441be81e90d0a08142f485ef09423cac2d88d3682bf07a4342820504760d2c024802500b6201c4028cd50cd2057c77c802b0cda123c2548f190daa1e2c797466d9d7204bc40288030cda1efc3ec87db0292060c06b89af13063714349c62318ad19b674a8f2b293e22b4a288c9c82bf0f441eb866d0056125c349837d02be0f5c1e8837d10061e1c3e686d3154a1f2453447cd9c2a3aaa3c3c35114ea1f1c348415f9da63aa435387870da6057c8b38f628f0f1b54534839125d63dbc15687791ec51a4e3368497100a0f241e8880110061f643ed859b02920d343488183132a1b4c54b8eaa8d2350f4752466d900a200c74886a70cda3c443ec87db0b360d34704917f28e64c9a336ce910d4e0f441eb87bf293e0d441be88ad11ee200c53a80550f8e3c5423c8e15093a1e2c77e434b82d6012402d81e91b6608ec34282051b5619b466a834b1b4d19b66cd86a700c2367c1ed83d110060f5c35586a906fa370c1658dbb20a60d4415688ad19b623dc892434b88b608146d58d9b0696370c70484ed8d4e018440288030fb252b43ed434b9b56366c1a894c71b56123c2488daf0daa1e2c6e34205900e201422a95fc82d71fdc024405f8fe636fa024c02500b6368c746805f1db633540b58edd0d5a1acc1298ee31dd2081466a86b31dd21ab477180730092114c0f4834b124a24ac98894511c92383c7318e3501f6008404780e11bb50d2e66a86ad1dc612dc1a5416b80be3b6c66a816b1dc608ec36584839c2a3bd20b5c05f1db6335402d8da31d1a014c35f84a304a605ac474834b9b123b9c1a587871de905ae3aa834b1dce1d5c77486b12ced017e02f8edd02d63b8c02d83611b4505ae02d8da300be3b7424b8e8d04763ac40b586a9090505ae7588e8d02d6120e8b38ee882d7057c3bc8ef482bf201c40187530552372a02fc807100a07a422a805f1dc61a14afe405f9d1a009402d8da300be3bcc35284550d7e12bc129815f0d663ba40b5936d040b1d543ab834b1dcd05ae49293111c92383c077852d1dc1057e403880503d219a4102848280bf201440185af0d6e1f62012c05b07a20f5c1bd805f047605ac6d18e8d1dc63934029869b004a3bcc0af84ed1db619b4495945102da1af2336c80510064db43aa834b268a))) (q (ReplayFast.packedGroup 6 0x116646182312251114e01283db07920bbc14f400f801e165c4da898308b2114c6b44a0985de230a4dac00f0b2e075c0e689b493ff0fec21f49d987d231824c1c1cd03ba260a4d1c4a31fc91c1638292fc8f9b031485f45978b2e2a243e689d92b5e268c0e28a08935f0fecac746658f92015a329c7bd0f5e4b7a2cbc59714b610bc70d89ae8b2f27fc50b83190ca61994229845903b6268c08e8596942f27fc20481b31346071c50449ff885e26ba383c61708124bf48c287071bdd230646094a31fad27d642889d18e0e56f24e3d3432a41165e3de8596836f10240db45978c22165a4cccc610dce25a448184f6918352ec25184af248d22fe42e81448f9b06fc504478987d24c8232dc30b073610841bd45718fb21f32068c2491ea5003e068865b0ae2003c4ff82c28cb7003c32d86530daa19862b293c088af115c07080ed2089115e7e380e71ef1115606780d51ef10d9e7c780e120450bee177935c85d703b4750400f801e11542298c570aca0346084800f85f603441b3848f0cb6194c00782471c9a2ad2007c00f0926114c24f82eb05f63c0422a8a2b1b4e392217dc2fb0b8a17244d142fb8b8a034450495af037e2762068c9d10cc20bac2b48605091e1154313865b0ca6114c31e80d10daa28aa068c45708b233542fb880110b1007690d916d04f240fa00bc3f92a2d003e1b3800f091e194c32d823504820bac36a877b0f061e2c3aa8017048e274422a8453234659a4b2d92b523b609d471282ad1181005e175800f091e196c329845508a61b543c59284801f2744175845308aa28ac00e8ef9001e17145448da72509003e00e845508a6003c247801706ce023493e83ad0fee391200ec367091e005c007808d08aa12ac17d919b09560bac4e883670ca61154007822704721e2410380d1144200749d795bb138e0274830401d94421154007801d150202dc050906081a3115490c91df07ee2efc22a8017001e007406590db0556285c17380d11492383c830478988aa12ac90c82eb0f1222fc06d90da9187108ca0248bf802e0074065853108464d3a3c4c45509561e2407390608f1327443c480b113311e26007845308b200746b480b485f71154255878924b20bac4e88367001e007433e803505f6477c1169219118622fc83089f504da0cec45088ed162e4e0c05a49f588aa003c00e89f51441230e22a84ab06ce1e2492c82fb23be003c175822d243200744618a6904da27d613a89f5016d29a600780350cfa007419d88a111da29a405b8b1789d21192534c65b002e44a4b01938a918711541b39061117f115411680e724311e261b3818b13a20eb458b86618b8a2a2217dc209006a19f40f883870cc222844768465049a13a422a84ab1e3a114c51582eb091e003c00e8789254e13c483080b705f637a23c4c2eb091e1e246e14661870e082401a845509560bac1b38661067629a48d9826d222a4aa445f92191c6a41840fc92a70f12560c40a8e48917f07c416a824c85d711541758e41092612ac252929e85d70d9c2478455002e003c229801d117e124c25282410492091c701965d242e0234175833b0066521c136911320be047405942eb891e0d9c4e888bf092612941208e0308aa091c90b8453046a477432d8653113e230c36a928f19ee1d543c092a325420ab413a82ea917f115422988bf24f60d9c12380f324112ad6a1086d4917f1154229928f08a612646a4878125121de4945875506ce091c90589d1048208d470191d904ea22fa4e8ce4f0932274455a8e4108a611541b382492cba091c218920a956b393c24f89d11c8e11542298e2714563c046d38ab51c8a38c43c78e509c63391c22984551c4e28ac4e88e4f093e3c047184e27891e389c7234e5188624832727c45313a211547238ef71df2393c6d38e51248e2ad61b3848f002e003c046818903162ad2728c45313a211547278e471ca21e3c21892089ca3393c4e8845308aa3bdc77c8e471c6310bc2478e309c9f114c4e8845506ce39041239209049210c492349d193a2129425584931c8e10bc1b3848f08aa114c1238a2b1e3a4a7c3c78e319b4e15cc22b845910ba217c31786130bed274624984ab094a10bc1b3845513a23944727800f091e005c1b3808d0956124c72384551c62391478e81890316369c55ac5bf0b8a2ad2728ce47092612ac252848f0cb6194c22a8e510862362490c4e518862485a727d29f0492495a726c24906cd391e1b38e47049239262298e489c8f0d9c22a84531c8e10c4b3482471c933924249849f2525392622a8453250a12ac9564e4788aa114cb314b1788a611643974ab588aa114c58b8ab48eb319dc3ac4e4588a63914249849f2495391622a845324b212ac9234e4188aa114c720927d096249ea720c49f09324a1a71cc249088d38d608e95ba9c63123c713c65b0ca63622712c2750675385613a966e9c1f158c05b4dc38cc2194c38988011b8537a62b98da71bd1370e2b98da71b85380e22a8453231a000a6e9c3f92b0d0d9e22984551ba6377c247865b0ca61b5422984551ba60d9c6ef878b2cc9377e25084b7095a49f26e9c3671ba6380c3c58dde9c07114c22a96649bbf11542298ddf1bf7124c24f8fe69ba7194c32d848f08aa37ec2498dd29bf7114c22a848f0cb6194c7f1849f0daa3f9a6f4c00f003a54c430580b49bbf) (q (ReplayFast.packedGroup 6 0x366012880707b60f242f483d10bc220044018249048a15c4165829f01b205ec6dd8f3b1eae168c259876714460d0465a417b83ca00940018e991e6e09d4156875b02f50796012876101e2366c6cb8db7055a09d40bdcc8d142a0d0206cc245049200944018e8b1d7a39a47648d9f1d8a1a8402984b30dae19dc06c8e0d00de4cfc0bd891f1da6120c0f287e70f923b345508681040907960f2821314ce34b445387c1294d120e122880510020e74ae9866c82f70094734802900a617a42f785b51c9605ec0b6834d267a01f21a0c6cf04090846068880707b617a41e885e11002200c12282110ef21aa442b8753059214c431d4211804a0f6c06884ed042209141e48803100217842f488070ae20a7c12485ef0b6217cc40285c70a7e1e2c42b8859280e0e9c1d695d30d22382424183410ef62fa48b387e88ef705fc6cd46918bc217bc3418f3d08dd171e01283db07920a7c2f785e90b623b246dd88350b46128465845a3804a39fc13a8f56842313b474a8f2b0d4a0094737880707b60f242f485e11002200c12482451b563ae401480530ae23c8433b827527ee226c988821123da0aa47928779260115c633f878110ae1c54389829d0a1e18ea276c5e90bde05ec87085a2841f478444d40d18ae213b47a980d11e5e083c12484a11b8d168e40288030d561f622b8c4ed1ea6083c2e3800f041e034479784ed1ea6168c403880510061a447b286a9048a3b5c3bd86691542166c40288030ae11dee0128e870d0619fc78a8a171ec11a462768f5301a23cbc107824522ce3b5a2d1c4ed1ea60344797820f0b463d9434888f9293208cc755806123da091476b46919d4a171e1198eaa8b4713b47a980d11e5e083c3548807100608cc12482451d56371c76b86a700c23a9447c949904220aa407887530ef63d12276c7ed01a23cbc24f820f1006067c75584ed0c9a168c3c9834d06e223a434845a381a23cbc2e38f65093e009474386711d263b5c34c820f0b363a9412185a30052371a2e3c0d11e5e20142f488030bde171c75592cb0fd9171e3f6849f1cb5168e0128e87100e200447988f7113a24ac4a68b5d04da1d543ab87151ec10e66251810886ff126c08440d181a23dbc2f483d107ae17bc2d18f1506fe39842da85a100ea3aac1c283591a5212ac2568f53260e371a1bfc5a31e2a03447b7820f0fd63d4c1bf84ad0492371a1bfc00f00e603447b787eb1ea64cfc356820f100e20142f485e10b8e19a41bf82450c72365476b852b0ad20e647b28a9b0eb63d822e3c6810fce3daa2d1c0d10b461ab42e347ed8fd63dba2e3c5c71edd168e0688f6f0b46171e3f58f528b47003c0688f6f041e201c40285e90bde1a0c39586691eaa12346ca85b506fe515c2b182491e8a12cc6e3437f90062a8454c87c90b8e29940a4899081a30424007837f1ea61adc403880501a2371c25684b31e2a3d1434181570ac63d52068c20f01a20dfe48f8e61041e0dfc6e382311d561a6c02e8109096212ac7a28f150a5626e42968f651ec238ac36b87570566218a1bfc91f1cc2083c0128e87005201440b684b700fa21d4988819f02be3aac1a69604841f083c77a88d102f639f2107c8d10b4607ac1bf8f2f00be3bd40128e87041e371c01486810d063dac78a91b3114223b4717437f801e168c0f5820f1dea0094743880707b620141e483d706fe3d4c35786690d021a0c33f9127045e3dac5358f611dae0a7c192827519250dfe23885a3100a17a41e8880307ae17bc3f692cb06fd1fb62d183790fd9168e1a68ef5004a3a1c1078dc707a20f5c755837d06f6247c797917f115a5144744420f9dea0f6c2f483d107ae17bc4558ed7041e018c033806900ca38ac1648eab1e5e39841bd82ab069e3a8c7b785bb0b46335a107c20f1d5608d4468420f9dea22ac1078e611cc63cbc0b094db114e22746ff4e6387a20f5c104837b02be082401285e90bde16d499f824c841f3bd4107891f1cf9083e77a88ab1dae083c453889d04120f241e8844107b63cbc7468e631eca0b2c1568dff086233726ffc0251d0e126424f84931e8a3d4c78a935b137237fc0fc8f609d470094402880326c24b72746cef51cfb1fbc7b74e638d6213b43588499093e124c7a28f5328ca3c52107c20f1e5e1a9c030891523da38ac7b2853101e63d12107c91f1ede1a9410789151eca14ec71548ab9dea091c4554e5f807201940c2808c9cbb19343ec4e5b8d6213b272cc4a90211178e2b084dd0c4e1d449de85e31b5214fc3e987d501921232729c5750b1d39462c493e29c9f003c151829f011e4e3a726c3d3078a0d0a2f5c00f0bd600ba724c00b288d391e3cd96208e8f003c3e7874683a7391c5be81d315d1391e0e181c915a53916174877083570fd40d54e4185c21074a9d4e3587364e9a718c61b0cf5389e85f9651247d383e21182ef269d380e97191f3055a49026f7d1d1056648f26f4c3f9177d370e2b393a09b4f0bfc3d64d49908e44024bdc41d12f533de1fd89f699ab37248014c5784f209cc9134b1b8dd62c6a58bc025000609d475e459787b6165a55ac49b096a3f8a544d34322c128867f88a211ffd2a063378035234129a6a3f845e94b7031416c908686af0d5ca904a49908e4daa515c60f10bd288624a900a942f448c44d8e24936b0fe4a89498385ce1db22cbc025053d) (ReplayFast.packedGroup 6 0x3b8c1e483d107ae395402d8319068a0d0c2c68f01045a19f401a837b1d3601740fd889b2622414c0b08f5102be3c7202dce550092009473b80011dc6016c19283231e9a38fc2c680391e0208b474d808d00d23c7424994da80b70124000822d1caa3b8c1e883d706f63a6c1a7816716510126068800100b63ccc0128e771dc60f242f483d10bc20f5c02f8185068638fc31d83230c66343c024891f1ea208b474d837d06a233f202fc0d10002016c02f877f2b223ccc03182f5216a03a46f5405f8bd20424068800100b63ccc0128e771dc60f242f083d700be3c0431d818f0c6616341a28f4d064a156468d405f894a3cca02dc0251cee3b8c1e483d70f1e03642958f4b00be016c1a283430b1a06141168f011caa3a6c33e80350d423bec87f405f8a563d2c0128e771dc6201c1e8880107ae0c941918f4d1c7e16340c28f01045a39541bd8e9b069e1a8487f88a7113a0cec13695831e92017c0dc858280bf310c3748c4480b70f242f085ef00b60614977805e80b7056c77183d107ae3954116837b1d360d3c35090ff00b630a206cc0251cee3b8c1e485e107ae17bc06c8185068638fc977832300bf164471f80251cee0f6c1e4803d1372017c7a4850b1bd60a940d48279172d036678e80251cee3b8c1e485e907a20f5c2f78e550b66063c084859f092608b4780837b1d3616341a783451e9a0c9467d400181a2200440180d90002045410186b91e3a074c6d985e9100617bc760828d09da056c0c4818b1caa16cc71f80f904623a6c1d290330f263d42276c063004a39dc9bc808d046237ac01e8e9b04e63c04030833b11364c448f685311e950a3676080db1c39080e08a80d901a200040e98db30a5a387412180db1d81074e400880301da1ae4760419f81aa160a08ac0d9004a045416a819f03a601dc12741d38406036408a819f051a042406880010a56045440285e9100217bc034851b09da074c0c485b5091a0794326851907521ef228cc0d10002146408a451b81a200040af83a103c9146629585e10bde13b40e9818b0b25074e03483c90bc24de47ef81d30a7a215457141d387b60b541e48025053a2004401885703a61e140bd41d383a620e45d144ed8ebe1d947ab84ab13723c22101c0d10002045416a81090406067c3f5849f100a17a440185ef1b563cac276934521c23ec2276c4ed1d2a0b541ed85e907a2200c2f782cb1e4a0ab428c87930b922c040c485b28a330e841d28c831602071c60244ed804a39bc400827504e63c846f184958f0a565a101c4830ce5067e08a82d5000208c40cf82370212127c6d5419f833e0f6c2f483d10bde01d49c68e7106da16d208ac00101a204541014237896e0422101c10903ca200424f84ab0fd61fc475c8eb51da63b340af839b2791079640088031a7e1f8208ac0d10d96000608480d9000204547608f33048603bc6d941158002034408a84b11d79045621e87e281cb12dc08a4001800217cc2f493ef01a20794000803d011a17a42f083ad2d09017e2f085ef2881000616a81e509060364068802500be039424a8001000603c46cb400185aa00944018237040632dc12784ed124e249444e93fb129a000401494d31b5513b62768f371e321d9434c8b5c89db1da44ca8b5d0f8a067c795449585aa120c40388010d121c543ba942481cb009424a948b09da000c6cb80e51b9d13b61398de701e2362a24ac2d5092a03c428d405f83ca036401284ed00be146c28c8e7704ea3d2228dc0251b2e09d46db451985aa03640f284ed00be12d424acb171e6d017e23882d5004a08dc07980031b5e00a402f894c851b0b54012824e846f08dc799417b804a0a340bd8e7a851b09d41398df080bf226c988828d1d3207ac02f868d09290a36029828c89db0b542418025100e201440086890e2a1c6c871824e890700941ed83c9053a522c2cb423781e236ca0f2c0d903ca3c047998211894a04220f2c21105aa034401280f300063bf433e82371e762f5c0f242379dfa009400188071002200c3ba82371b5e12bc276826d0e323604ac184e905523cfc71e88e7262224bc24144ed895e1dd40128003006a201c40088030eba2534274889b12ba1c4c98882a90d0e24bc24acf3f09071f94241423789da201c1e88801092a08dc32a94ab26aa1c4c29d826d09d21df43ae44ed804a0f6c2f983c90bc2200428d8726846f13b41ed83d1092a08dc007803707ae17bc0478ed5011913b6034878683cb0794a4844b5896a042224ac8070bd22004401875312ba1acc38e834180c642d211bc2310591084610880f31df9084606c82110bc217cc28c802507b60b541e4829f068208dc34b869b17ae120c2758caf04ea3a140cf8e6489073d0c0cf8e98868300941ed82d507920a7c06c8e771e6609d427584a5195d08de33a85e10be6146401283db05aa0f2414f87650682125425384af00062c5c6d78035129a226c44f9311126608dc2788de7289e386448a82311d3108de16a8b17292e08c411b89151d310d063b28675004a0d0400184eb14d10d063b28675006a09d44544211804a3cdc73d8f490ed219f425382110d2e1a6c02b819f1d3d08469b681e58902249a06cc23301b105ee13b8dce81b3034440383db07a2178440088030bde0844356817b01b21e2c0ab91530b1d05ee356853b0ef21d4c42c82f30591)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xcbc22383fb07ee0a1a22bd24304ea470a143c655001a007c33381e900921e743de82870e6a1c9c22b910304ea442222bc45704ea05c47da445782e23f3a143c1e92486470c143911c865f07dc222428784ea1c8a0fbc02d03da07bc0fb83df03ee10fc0d0800d002a007c97c804907421e74791814f1c5a25f44d4871d131626244bf884b2baa26b20fbc4391e69019e8c191ff04e64142024c1eb03d207da016c02326720fec006801b01660fdc0f58015003e019c0168457208a473407492270092483c14392310d36583c1d6879d011a441441e848f28f50a1e32e8655099a09246c48446809319740068015099202341d684472c1e1e2c0ab402da6720fec006801b0166198c32a80150e2a24ec43180e90ac61dac016920b0092583c143832e8093198c32a8048805b24ec27486630caa1c543aa802d0093012471c402d83d2000c33e802d03d6472c0068015244a1a6c8d086712c1d218e2b186630cba19540f581ed0cce0a6c43182cb1ab5218e3ba904a80cf008c99c83f707f6218c006801b0166198c32a801501ce03cc445871512761d54274856305361dac44187750ee6111c832962d0552019c338c48f065f0eb4046406783d640dc34d81e9000619c432e865515020cbc82c806720bd220e07981eb01ce40dc0f682cb110641a2445c0db01e6039c83390230a6207ac073903903da0b2c8398883855a29140eb89ba90c7003400d80b30caa199c3de883d1106218c07380f320ea419c2b4882e9107198c32a87151276219e42a966a90c720f432a86670f7a003400d80b3208a48dc074882f0e6a489c050809d0ade273241ec6550cce1ef4006801b0166198c3aa8715107a411491b8735013a26fc41fc7af13bd20f633186550eaa1c5433387bd01ce0b9c39a90749073003400a801b034202cc017483583da07bc1fc9323258e0f7a417ca5d0f5e2b1a3f6ca590f5e2b023f4c17502fe06047cd47e5838a282a3f1c17502fe05a47cc47e187f200340f681e900360bf49e893228f8b25a44b688b710e657241dc84328f83182cb0f477b880a02da3afc75f0ef627c23d0c40526451e3e303888a8f0f198c32a92f3080a1c4c991477f85c60ba4517477da72e51a23bdc1d513611d963b281bf141e1da637489e48ecb277c37489b688ab282c0df89da86cf11541b34761936e02844e6475f839606fc4e1474f8c4e159431c474b855a20ba3a2c1a11002102499c4737801a006c0599399016d1cd650c87af14691c9e4c487af13511c8e50c8985021626da38ec9a50dd226a2379c3fb26711b86182962a854b1bcc152883f0bb6179c9b483c50dc10a961e083cd26d2177c37040eb854a4ee2071c7b91ebd034e0698f7701d63e34071901e8e37028404f8ba88def1fbc3f3926e8deb1c4442b46dd9bf63f8a365d1332426461c8fb46b9804a0f6c2cb829d0eea0a32359c011000e02d2163c62b08fa0b1a34bc139071a1f2c20b931a8d23048cb1e44df8e223ada133c26709bd19a63348d250396310a33ac3e32ba119a6ad786688ce71d442e7466d88460bcc97c466996820714621416182c220f2141c4090c2e049c14145c788fa505a2dac6290c1220f40b0883e8b671d2c3a2815e852f00a40298edf04250a26144829707bd0d4e1a9834f23a1021e89b83512259020604380810041126e24d855d1212534a2d1c08f007e003a0b0c6b126d21b640b045839f2a401a2b8c6250521003e00790ee8a7f003c6a2451b801e1b7228cc00f2c4913b60078722892b003ca9f4483801e1d3a218c00f2a190f5e007873486c3003c83b434b801e3c7a19dc00f1e9d0a9600787a0851b003c62f423b801e3662101c00f0ded0796007873683a7003c9be41b9801e1bd20d4c00f2701067e007956c82f7003c8e04167801e4f520b0c00f10cd057e00786688043003c0104115889a596207cc295133d034642b814480cf00f403484bf091a1ad42374033801e2a5a000c0330002019c1eb8025100a0f2440087f701a20d0c821945e81a316346e68eda80cf00041a580338066019c12380d081b3036407c8c950dce326207cc6ed0dd2345206ccd1719361bac68f40d180660344033800101b2368c3c68025100a0f241e8880107ae08bc07c8dbf2ba6454c1a186ab0d5a16341be8e09110503e63fa8da281b3042401980d91c120d849ad84a101c2378a06cc03300ce03443c685e90bc22004401885728ae18ec29684ad01aa384a033c03301a200041e883c9087e17a42f08801100621643f0878b0c75017e33f804880b700940bd8e691bae09e476240498f021c52019c00101a200cc02d8049004a0f5c1e483431d823b8c1e885e1087e4bbc2188bbd037e30aa024c05b009200941268e771dc63b041e483d1100200e421f80670212036402f826d04ea3d24a458f01094a1254799405f9d8210c406c80f90906017c78040f98bc2324406d931d257e387206ccec101ce37aa033c03900ce023202dcee300b63c0408483c907a210fc02fc4a503ca3cca02dc0251cee0c941918f4d0b1a38fa024c02504a900ce01981091b6601240cf84b31e65012678e84a11b6500ce000804900b608b40128e771dc63a6c9f9800b007200f471f8f010066226c98893fb00be4ca411d859b123e3c742498ea480bf3a6c1e883d7069a0df48bf891f1e39016e0128e770002) (ReplayFast.packedGroup 6 0x16c01684230842109432e86550cce1f6c3de815d04de28ec1c687c924ee10d4973426f82ba19543338049101209bc3de805b005a199c21284210cba1f6c0f587c925ce380c21a87792c1d05760ae802d0846109451c82d9149909be0ae80491012016c016842308421094331865d0caa199c3a987db0f7a09bc51c8a4d05b62b2a137c6630caa202438a826f142a291c374866484df07ac3e48e0282bb0124404805b005a1084212865d0caa199c3ed87bd248207ac8e78015003e0d641a8913524060eb40a740bb8092202402d802d0846108421289e513d60b644f78a130cba195433387db0f7a1f24920404980b600b42118421084a102c00a801f0092279450789ed142627bc4f58259060a0fac13e814f12fe0e2c05d87c902ba2314195810702162f944d8415d8ffa4bec46588d306b617543a540bb884227bc1c5842514261ff4182840b0cba199c3ed87c91d9e44dc469815d28ed01260168423084210940f5801503d2006c05d8a63147229cc526826f00920eb406580c505b2423c85190ad069e421c191818520fd09be0168425084628e42108a73002a007c0a789ad0262293400a801b0196296a05dc05b005a108c05d83bf142a09bc52543bf81760a1e00f802d084200540a784230036032c212865d0cce1f6c14381c513150a1e0f580c5050e0b640e28984850f428c85e8359210d02ee0168421050e06fc05d42878cce00b421284210cba1f6c1438423002a006c065805b018a0efc28282e105b258ec51745058f9242f21dfc6550cce28d43de87c905b24902143c02d0846292c13ec65d0caa07ac0f483ad2b662ff2137c421084628f451d83050816261c098838b04de2334a93426f8842108c51e838b060a0fac463832b020e042c5f289ba817756bc4e0405f8e3e389c15782ad2155016e3d4802d0842109420583c10cba19540f581e900be253c02d8a391432279450e8a2d0f9256244ba860f119e207c9698851086a2ff44c2405b8f52017c01683c1252a017c333802d084a108432e87db0dc61ea41e0951f084a108421187a9129e016c20586630cba07ac4288435106e02ec5318a731596284c52683eb060a0e3416d819b0c3a096490291c524023abc1df82b306b2225c0dd40bb8ffa186c05d8a6f149e27bc51e82db0cf60fac0cd825904fa25ca05dc61b03d21f24ac48977117a09bc1c68eef017509be0f58a3b14ba096416d8def297102ee3e483eb071a2d7c902826f2311016e5628a0514da291402d8a5880bf00b42118421084a1cd402f80bb0dc61094210832f0a0a1ebc53186232a0225cc97f8791137e56bc0e287268177199c21284210cba1f6c21180bb105e0724374828683932b3c5308a0f14e2292c31183eb060a066c4bd40bb884a108421180bb00be0cbc43381c90fd914163d78a4e865f1ebc4f641c98f5e07240e187272b5e26fa05dc6670cba1f6c02f80bb0dda0a1e02b87af14c61f2452740bb8f5e295202fcacf14c2283c5388a4b00b70fac0cd862304b22d7a016c00d003600b440188010bc20f242f992f9050e0cbc21f844510ae0004282805f0a42016c39180bb2b5e26a40e48a0e8a434be401688011006195433387bd079211141978857000217cc2f085ef0a41017e01692f90caa199c40087bd050e0f242228803065e215c3aa805f0f5e298c01692f90caa199c40087bd050e0f242228803065e215c3aa805f087e14142fe80010be617842f7861b0e3a148649d87850a424f5a38ec7af07e600042f985e10e3a1bb452a87238ada3bc238ec7af1022258497d95010742293a290c93b0a2a163a02fc001091e200433181eb03d23a0c7538ecd04e609d46fb8f5b1276017c27485151e9a3c3434d8a808a0b195433388010f7a200c32e87ed158a0e843ed8a6d0f923da2197c02d0792111414392f90caa00b440085f30bc2198c42a80010e2a0cbc33885611de10cbe32a866710021ef47ad8ec505ce20ba143d2f90caa199c01688010f7a198c51a87351d9a3dac14388550e2a28bc7ad86e70ece289c2b08f3e850f4be432a8667005a20043de8735146a200c51c8f6b0002286451688570bfa186c36989172c1e25841d092fb2a0228720fbc3a72c1d00be3388a35145e1b9c513402d805a07b40f783fd0e4500b632a8667005a07dc197871d005e0fdc1fd84390a0a1ef400681e900360a1c29086e3001a0054393879d0dd220bc1248795011a13242ca479d93be06f45074505875a0cba017c32f03ee195400681ed002a199c0f7801b07be17c40d0802f01760e9c29087bd0a091c7619781ed03de1c74391c83907bd1c761fd89b7075a07444c24521801a007c0c5812c865f07dc01686e30cba1954006801b087e0fec2908a352c1e1c7451786e7065e289a38ec3f7143228d41fd89b72c1e07ac0f681ef088e50844258779145a4cc451c82cb12c2186c50a92fb083a5624415912f14391486290843e8ce319c456386eb156119c637686e9155514860fb802d07ee0fec29086e90cce583cae98671001a07a400d882f050d19c6333960f2ba600340f4801b284219c44df883f050f02cc1434671801a07a400d80b3050e075c3f6452193be583c290942103ae2b02290c6e30cba1954006801b158e1bac558832f8daa132c26680b30a410a1e143827904ee45da143d03504ea411a0fbc02d03ee)) (q (ReplayFast.packedGroup 6 0x1ba4331871505aa026c0d6876503da006c00a800d100614fc0e5832e8ecb0fa40f491bb101a44640e587c5064627b2268c401035e0c0429086550cc61c5442c8a1f0dd206842908655001a07b400a866703d2006c401842b0a7e4ce43de8a510f5e46ec2689075035a02dc88c832324de090c80680ef0ac24b0a268c0e901424b0c2b08a7c88031d7c0d7c521035e0fe41fd843b05e619543318715001a006c059865d0cce356c3b290f1019e41e20d7c5210cc6197432a81af09a20bcc200881f26721d4c17c871513d6284ca8889e4880314843318655080205e417c871488031004268c2f309a11cde2b2939a8a8306843b2817889a306bc331865d0caa199c6ad8737018a07342a084d1109a38a440f44d18cc619743a980c5037e24ac99c81a109a23882495c5e10ed3587c0004541818a199c32a86630cba356c2a0881f26721d4c56287251c451cde39b81cd14891cde39b86630cba21343a981bf1376068499c87678bd217cc00085650a891cde0df81cd038a26ec0a28987023a54120d7c437084a108c0d78145039a156c50989eb0e6a100617c8768835f199c32a86630cba108c6ad84250ece10dc29082f90e2a06bc50989eb13ca1c9437492da835f003400d81af142a1ba487880cf1b2a02dc83c41af818a43cc87887250dd228e208dc40102361cdc0d7479588021e52493c3930f112426100944c88db162423682be8577085c15d48f78c26208a01dc2530076093207bc0f711e523a632f871691cf189c9ce48d18aee4e72466c6ed2b61230e178933691571024a2948a9805612b48d246f18016001c0aa44ef89de19dc0fc8f030de1227e62b9040892b109c24a47238c1a1c8a3c3c5210f0d0a260128288911712846fd44a7894e34da421c38b2c0d0f6e16d83da8e9f18143a742a590860a92441c4211c6921b63028e5290c7184cacd483f8d02220241ec623284d0cee1e6833a8b2f0f242cb42638dfa098a41cc0251cd10c761f8831c906f0e34aec4835876e5452417c3b72bdd1f963159614892b55dc24a44318c5610c23d0c3eb2c6d0b96172964e8a3310a428c477f8cfe572a3bbc3b32bd50f6e1f9915885631054158411f8756047a19dc3db06751d862108d8c8e3b18b40b0c3fd084a05822dac5750b8d058642381611a9109f62bc859083ef097cb1a4177908a16d202fc52100be1dfc0f581ed05aa09f40bb83c107f21014ab581f682ef003400f82d502ee1d84ad787770e3a54223bbc987038a27aa3b0c98d05aa4e0c0bb474b8bfe56320bbc1ed03d20a74006801b02ee4c8a38ec4230d721d8213ec05f0efe0b543c3875f04fa26ec0df89ea84fb1e1c3f241f783ee28fa02fc77f0e96036c079871d04fa0aa40f582d52c5a1d7c02f87a08e3b0aa416e871d151509f63a582d504fa14843c3875e84fb1d2c28282d52b0a1d7c20292f326461e1416e875f0a0a182c97782a92c5a0b544f88a7d018a03cc076898d04fa062c7c6474b85aa0fe4991882f055207ac16a80f301b61d2cb16805f0f0210d4b07405f80be1ddc872474b83d60b543a584450eea1e1479d82ad1d3120be16a85210f0e0b8422a405f85aa017c87982ab23e1207e0f681ef100610941ef48119002583213ec6550cce07a479a960f04fa022c3c1878114a21ef453c854f24d11f9615481eb001a07b40f48e0f0ec20fe4461845300020a74149848f09d2145429d81eb03d21f946e58e650eba3a423f2ce6f0eba3be23cec42b07bd1e561d5827c8eff0b544f2802d0396287a3b3c6630cba109456c474b906a00b23a2c38f11c514863a285210a0906de0f581ed036d1d16290801b0e8a0c7c42895f707fa185c4e88f168e8b14843a587450ece0ff40e681dd036625fa3b3c4232c5a198c32e84250ea619543338a45140a051455e8ac5018a10dc170872521711d8621182ef10691d2e290831f863e075c0e689b08e6b186c720471d85d20b8451f45218a4210240d995a710a62632332c33f075d18763f289a48a874e0c4c643bf877e1d82290d5a710a61d7a282c50513e2077c5024505839a072c54244d19376276c39289e2836f10ac0db4457ab6e18e21dfc09d2b850d4e42c907a850f1974333915d1ac6465213ec1ef03d241c20fbc1d503ed09be3148a7683ef072c4d841bda7361814a7f41b78e820b2a0aec2b3055e472a094c8451a5502ee2688249099d021e87d902704f2441202dc617036d01263bf8a8b05ce287a016c05b009200b42118421084a0f0432e8015003e199c0f781e90fb602ec51c8a4d05b2021c0a783a920e1021e0f583a7010d02ee02483a70175021e094815d010e44c20aec35906a64712094d20506a644da05dc1e9005a0f0402481ef06860d143d4805b081607dc35f815d0252048c05d86d3037a25fc2e489f8837b188c3e4882b12e625d497f886d0ff20e444d4898512fa0fcc98b40bb805a012432a8f3503ee108c21286630cba005400d80ba82bb3cd402481f7005a108c21286630cba195400a801b2b6602ee3a986d5098a1334065854280b701240168421078207bc0f489ef074e0d0c0948123138206f44c54049805a1084211815d147a10945398a1d01760124404805b0cba19540f5866703d21ef4137843504fa2ff4143427d84de21540e68a6c84df0fcc0f581e9248647d422b82ad138e20320aec0491012) (q (ReplayFast.packedGroup 6 0x2ab23f6c1c1280e15341cb8393132e344452b41c1a80e15344fe94070a9a07023f0d3b30da91e5630395c08ee318949db475f89ba191c2ba81a5034611ac0a384892aa911ae09f802108d616422ecc0010bed15362a685d90ee21d7c6b5854b0896113c5ef8ac90bfe076c4d38d1114be245c4b4890309e613d4376809b111e28c23afc54d0ee21d7a333c46f10d917662a686610f2a176454e85bf28722ada2ecc7950cce17623cac5690a9a17640ea89dd25e21c9a2ecc54d0bb21e4639387718ad24f022ecc6050a9a1764ab98acc8bb318142a6877106ca4e0c04d85d9159215a43308a9f0f0f50e43bdc5bf1571176622585d913ce1dec46645d98bfe1ff42258451089e066c31185d9120613d43bdc54b27b51dc60ea81cb13651d962df85c913351d7e0ea89dc8ebb182cab947478f5e0e4c2ff87888e7f2124a0d472783b6269a38ec19b0c462362364c661021115360e586610896113c4fd854d0e3a1b24508471d83aa26cc33089fb081217240d98980838307044e74177885605da2d1c44b089e27ec4fe89b30a9a168a38ad43705861bce30488588d930fa42ff86c88d97112c22785550d931b9cabd8c608d470b749ff467190aa599a333c84f0585198e4c792f11389197699d84f48cab029c05680690041194e2b286292735187608e89dc8bcb4e84418943a8bc7180c2ff89ce8b671b9c3c845a38dce336a281c3f70a0512be317909a8947097c1e18311053e230c24bc04100410a0e1419293092e4ab2141c4af09464a12133c4dd0812218c14181a10c1e20042fb88d10372099c2bc802d035256749e5848b0041150e2b093ce8a83109c6b3401b88ce183408e8d69003652942bc85770236029c04086c909b114fe20486172c8914863d980b703720aea28dc76f128e548228cc38f07220e34595451780de4cfa282c609104513b68d5889e81ef018424980f70d451346307823a89070bb46c344558f064d32218c5fd2a32562200fc035003d100621382f30742359a1ebc40922550efe2d0859d227106d6010812d014a06d21b0c4051fbd0b06313856105810c7e89c859d22790a1e36c95c6841b00dc031829300924de20b0c2ab00b20832006c00d02c108ee006871c840b00342d140eb801a03aa040c00d0101080e00685b282ef00340bb41ef801a393a0f6c00d0e8d003e006800e8067003401941eb801a08120f4c00d0a350796006851883a7003427641b9801a120a0dbc00d086106be00683d6835300341b0419f801a080a0b3c00d03c9057e0068df8827f00340e9411b801a06e205bc00d0351017e006819e8093003411d402f801a059a016c00d02bd00860068020803f464433e813e80371c8c2f69376802b1074986400d83da012401781ed002a007c1b29383023606dc006801b2c5a06bc05b401f805a046c32e865503d6199c0f4852117fa217c3ca83a5003d005697886550cce1e543de9095050e195433387950f7a00b408d865d03d607a45fe83a5002a1412017c1ed005a00bc02f941b0a09017e01781ed005a017c4c6811b03d607a4126878b005a4bc4a05885a80bf07b401686550cce012497883ab074a216c00fc7bd002b182c32a8015003e0d9408e90950b2616540ac85e5031a18ec045892c809300b44c6402f83da00b429088590caa198c08d81ed0f0e148438a802d009248ec0178d950a09012608d81ed0f0e0124016c655023600b429086670f0e0c7c1d387bd075a09b402f81ef24861c9c1b583be83df195433387bd023600b442a843503de3b3439383bf83ba1fb218fc11b005a0fe499181eb03d24f9a0f6c5210236195400681ed003e199c0f4875f005a0efc1fc829f2b9e145418f83ad074e04b43de8594863f1d7c08d802d07f207a40f6829f0dc6008c40f83bf2b9e145428784e90a2e09b43f086630cba19540f58015003e199c126824b225210fc210805f1ab60c7c5fe86d50fb6053c24794370d961d7422443bf823607b40f494c100590d2e3d0834b17a21f121dbc259297d0cbe374930283df06842029338835f1cfc6b6411b82360bfc28281af13190726a879578835f1d7ca03811d0c16003400d92ef0ef6507208dc11b035e2a2c0e58a0a835f046c22a811b2b5e187208dc11b0a4206bc54781cb141d06be290811b035e2b040eb81dd13be56bc4d441af82361484331865505e60be438a8a350a8206bc2108425141e07140df89a913be34440e441af8a42046c17982f9146a19543318715001a006c0d78acf109a207c1fd8d9501660efc3389078835f292c331865d0caa199c41287250ea6356c50780c5037e388c37989de823706bc3af81af0a8606bc290840103de0cbc50f86e90caa198c38a86670236194c528411b82362632197c32f0dd2072c4f2432f8caa198c38a86670396076c1db87bd065e4b7a1dbc11b12fd07be0d7852110be10040d783010a4213440f7800d003621641db941d016e18a4a1785e2876f04740ed898486970e4c1f48e1727d60edc9a841ef89a20fa420081af0602148432a86630e2a0b5400681ed002a199c00d86e910b24c2c401853f0f7a07bca0e87650696203407480e112d2403443782430ee21fdc93747658caa199c3de90750697076c08e872683df19540d7840109a2199c29081ed00360c049858015001a2164401853f0f7a07bc32e81a10696) (ReplayFast.packedGroup 6 0x10443a341c192ba0ee420881c118c646a4b0e8c0e92bb257437381cb1c2e30c24aecd131c2e4e0c489492b9a22340c1f7860b13190b9649581d512560b944c488498eba1cda1b5c98910920daa495c98905ca0a34495894997aa06fc626492b99be182c4ae89491a950b964c482e5125626841f481d517662fdc5fd87252a5e266c5f549a192560b944c48cdf1aaa35645ea872507ea54bc6a5899b90b23652495c2e51256265e0ea8736932b0e3c6c8492b93120a346aa82e517aa24ac6a586290f2924ae1fa809f1d4215544cc86bf0d8a116c6a0808b12550d2ea03898885cb0a344c48d11270626540e5834b18de30c41728c0e932b501c688860b1aaa340c6a583ef131b3a84362961f1a8126264c689888d971b3c17a86cb0e0126264c48995039631b24cac1df131126364c6897d1e4d264648c898fa3ce25924c6c1cd03ae25f45c5498b815a4d924c4cd53039a31324c3d3830519261605c896f20951e66425879893031564a5748fb90ca23ea4bfcbcd17f51e3e3c78c7292fb56bc146496f92de028404f8ba092df32e404e8bea92bb33a49c18ca6929b307c6318ce9181d24760e68b8a92271b9c3748cb891fb4e0c5ea428d851a2db40e28c70851b23f414681cb15ed23f60ed828c91af20149d541c18822235a002c1c10009192e0e0864a91f7070448948698382529a433c1c1123921960e08868905b0704432473783962e2a1a5c411081e307a146c89f0e6e2d2c47d828d10ce2dac4a68af72b464bcc5b78b0b083e188c1a5896125f655f46e2882d167a0e9e3df871f08010d2e3d088fc851b23ec39b8b4b113e0a341a5894c851b1cdc4a6873716d6227c5a588fb16c2155437385ff0c160feca71950515ee568c01f8b6f0c4e0a345858f171e260fcc173809326063a8438f86c50a8a15945ab428d8c46107c1fd8b610bfe108c177825f22520e9c97d882d0e3e045c14643a792c2245c1d38b2e91f71cdc44f8b4b163e23ec4a6cadf037e2bda47dcaf72b4603145b7862311f654ac5b548fb85c21c941d8801516c2096447d49478dce4f624a2c25905b20a0249dc2e7174124ce4268d94925f1c941d8c6e70aaa0b848d7876d076a0ec4984492b8aca136239bc1c5113e189c39b85c918b1249e17c875e920319fc3f048fd9c362cba0fbc2f103ed23ee9798b0a91b30be4a0c48d7881a30fa461c2e31bc1227e3f6884f96d20714636481f922e2f0a3f6c1cd0f23077457b478f8f9230fa3c3c7af124d179e4b78dc488970e94688860b0e4215bc22582c30bce3dfc1268ca30f0202b43c7477b97ca08149ac4765884a2922251c19f09451d7e21089ae8e67185c4fa45578aae4cca393c84d26dd1c8e30b87111282137405896530b1a147a26fc25f05da137a1a5c855160d07061a581d703810a9639982a483830d2c0e081bf140d1c76306875e8e0b217c0a246cb810a0b4c03f80208d93168494146638abe403a32ec575058e13749bb820527ad02b605380ad00411876340867f115515b62449416803715b400d44f38c220d8225cc25900290d2e279834b03ba12e40e6898089eb1844982434b838213d427981c10696187231fc09b2cad1876ad789a08bc71ad426e8563100a0004391811b08ce4d022d1c617260913d654381c103be072c50344f38382275c0e689b2801b18bc00644b9839a56bc25c81df13e512e60e08a07038256bc0e58a8686a7183c006434b8382071450341c183820d4c1a584b888a321149b7435386a613cc1a58abb0cc21142279c6052b4111462df8aa2889f182ca984353869619842798353089e2a54ad78764889f1984226435386a60d2c33089cb0b7e274a1a9c4f30b4616fc33085a3089e0d4c54985e3153d113e30f81990ffa1144227860309e9178e4298d948b470d2c1a99407154d0d4e0cc860106a61ff43308451089e187c27ac8d70b7e25ccabc89fa89e70d2c0e084b98cc229ec2df8a82889b16fc08443538ffa0d2c3308a951402153c311860106a5112e303856f0c750d4e2258451089e066404f865c8697189433094070696182c31e863b06a61534084844d2b5e17244cb444da9c6026c42a854b0896114422784b90ff617fc27a88fd089a178c38e8a0c889b17fc33081090dce113225cca112b5e07144d5435383820d4c0e289f286a7501c0e08a7f0c4a0d2c4c78d1114a60d4c54684f3152217fc25c44f383820d2c0d3866289730fbc36543538c1655c21a5c1c10c3a1894a0386610a9a0d4c0df8baf0696168c50843538c4a501c1a986611396273c5d789dd089a1b8c3738b8713c11136362854f0896113422784f3120223fc47d8945097203b45e5461d938a06fc4f945e390aa2134566454d8c12214c31e43538bf218f40e0835310a627143008a7e86a7178c4f0860115650d2e0df8a0c838307041a586c90a9a10bc30e8755280e16fc55383530a9a501c978889e8c3b1e44364861d1012153433085bf281618fc2b78aa7212a302c1b2868d125918fe1a5842f10b241ec55b461d834e1fb431f8ac917ca1874393463f8d9215bc31f884f0f0d18fe2b7860b0d9218fc31287050ef51fb62a68aad1566213ca0d434b8a9a501c1a58bdf15650d2e0e094070a9a207ca03854d118628a40e08e1b14ae1ebc1f487ed05d21ba41a548c38382501c2a69383113f076c4cb481f8e7e)))) (q (q (ReplayFast.packedGroup 6 0x42e182810b2c65261625b84ab1fc9038e30780e292ff25340d440738aea16c403993b68e6b156c39a47d58faa0e024bec6850da91a3e347829e92df00f48db495d8c1e138c272802f027e164a4a6c1a32a391f463e880a900411e76401825f0f3902c60589652929301ac9c240b18342185405884dd1ca124ee738825092670b741748b228a33146448e492b85d20b7461145198a3224aa0a5c14d02960082495c39707262ca248ec51916720e5467c4361851a0d823ebc7d7181523ee2ee90f889eb524c9e484f48faf55bc84a470f8aea505a37ec70f0dfa00b23e8c8fb00411cae3eb87d10e55202e40584a7134649ea489d13f02da3f82141c283144123ee0bd9484913f097c176889e8f4f00e402d457b8af61e9a44fc405157d1ae60a3889e851b029414645678e865872268c3111021114e034961a84430bf49fe4083828e5582040c631010622941fc9387177e075c04181cd0c6222949c38453172202042688b928103075c0e68b7f01022e3c170855b1c621c944bb886f0ede1afc362810901160be41d6819304a60884933445383ae020c0e68b7f0c6222949c38081171e114c5c08567084a0be497b4567901218c442b954088a717f41fc891712c24bec7188b93084a4dd2040c1cd03ae02045c8811190a25502040c1d7039a374c5c983f905fa27dc5c1958912e64bfc2fe891717020ea497b8447079604442e293f10aea048c0848081068e50ec2b384e520de4e821b1c2170352282219cc363043e067c229408381064e0c6799129070e5424211825f25e610140d081dd039a2bd435c88e915fa20045f2949b102203f419c81b5042e032450448e98bf60684318880910ae200c1ef83030c22386c87e8aed020e2cea35cd2f303ba073457a85fb22520e1ca8482ef0846097c20281a10e662bf43088e1b022e376487e8aed0d72041c3d783df06065592461c4890b6d227e0a18020821f050c087818e8107386c0e681dd113e4bcc202863111862bac57a85530bf623a457e8be526b21cccaaf809b014a504457f82e128861c9471886e312ee22ac43793e90ede1afc3628109016e020c23e84d491d34bcc0e681dd15ea17ec5768405034218c448b8969120615d430881171bb243f41b081b5013623a457f88031ba618b4a0885f709b6251a474c5fb122e258497d861b083a10c44158aef09121efc0a685b6918756bc44f48ad82f60f7a44fc405036633ca432c7c928125622427c44b103d21260e0834b10a6112c40f8f2686933934aac834888970d2cad7844a8fdb3c5c04883df0f1f0cdc09e88ab0ca223a2225c1c10c2e0d2c22588510fda50cc427456f8aaa390223fc65f0cae1f62225c1c10696112cad487ed0289112e429889e86970d2c4cb89488697070422581cb03b60d2a225c1c1189a07149788b4a86d711fcafa434ba5e22bda172c86511590a36055802083eb07cc0fa88fa84df0284375828083830a340e082d504de0d2c2b78cc105ce35f41d6836b05aa0b646788423075a27fc172436ba84235e21a5c34b04df070416a828d131215bc1379543051a07044c4856f04de0b541b58423075a27fc42481bf18de0b9c607436b975e244a137c26f12920b8c0ea8ba084df0dac3c782d501b6230c48e8215074a0b4c1378d59189a112c4b0889125f620f4adf8dc48897329c8b0844b1a95230e461891d85c6072c60748c39a221e3c1b5826f194e35646818d2107e61ebc1c68c4d0336188cabe8b5f12e6231c74047a39ab21f246904737884e56e21b5c73706d51e3e461878e8adf0a342b783f9177e26240e0828d0ade55143d195af037e2fdc1708bb291fb35fc3e48d348adf15bc4cb89490adf24744c488fd0ade0a3247ec1c1051a23f417481cb18dd23f662681bf11f924760e08987123a06fc0ea8c4c923b2f5416e8bb29227244c67782e71911244e17082d9197d212649d8bf6903f075c48e47a3983e0b84637437386e61e8cabf478f99120b74653473785c60b9c6aa436b994e0ba465f41c183821cdc14695af06d51cde5fc81bf18e115be3a1873686d707041a5cd57039631c2172c1d717f107064c481c105ca069c1b5842306960bdc42a9667058615bc4c247478ca24662393c6070c6a15ac2ec43b180ca05621a5c34b06d60b940d381c1076202e438c8727034e25bc48982f320890ec60e0836b1bd20a321b5c34b05ca262414681c1076221541b5874707f20bf47d28793037e1e3c9224747837e25321b5c36b07630b940e08989103e1c9c1d885550e8d207e9e6871f07ea1d1ca9787268e8f06fc6314727837e31ba1d8c3f5076206fc60f958b18c50ec60df8c7285cb2624a03898903820b94211884917162fac1d88bf705ee2154b338984876317fc37385550e4e2fec20f86232a4a1c7c336881f12c24bec41587bf080225fa172c98903820b94499897d17662e2c5fd86071b2a587c42a8be10e8e2fda172c98903820b944248bb317f62fac5c580c50761212614695af03811d1e39286c50ab2146a338c6c51d410ec64978baf17ed0b9621293cd2b461c7c5d98beb171603141d88ce917ee19c45d041c18e8e07543a3828d13120b94a03884903811d1e1a589491a960a344c4860b125655cc6aa473780920bb415d41c18e6e34440e0871f0e8e0fa44ae952f0822318a0e0cd1103821d1e6378d6f1a32) (q (ReplayFast.packedGroup 6 0x26b4297937a8147214497e86e30e662c3440083fb084203ac28183df16ea2cc418187fd143500ce1f986ed0bfe1fec0cd80a316621ebc0198e1f12c2259c4b6889125f6232412d8b3f082e0e341828e8111b5096e1f9842104b630f41d08b7507860f14a758357017e0abc38f82cf1641096e425888c81470fdc8dc948113ea2cfa019c3f30ff6066c3d78e1f12c225b497d88cb00662cfc20b957d060a1a5c5ba88db16d209643168b2080671ebc70f896125f60fcc37685ff0066096459080a316ea0d5c1d38dc484171efc20040a38842212c3a0836f107500ce37685ff1026028c3af8ae0800b2d8c9df825b028a0b145b8800516424e1c07e80d1006619ca07ec25f084620449ac949b17ca03f4018c363051900162aa83f904da2674170832d16e61fec2ff83b516ea109431782f9187a4be421f8b3f16620e1c20a83ef2c261ebc182952f1d4225844b395750e3e1b0c46588c910820ca43df803127ee0ac41ad889b11a6082c00243b58bfe1b9c49780cf28850cb617082f9108e2dd420e872507f230f459f92390f9225cc4ba8977118e233c437876d0ede1b8c3628b590a7e0f2c1e68435053e2be49c391d303e203143118be511562cc400a81070f520e341da832c8a7f0fe461e8b3f087e4be41c38b31060a0d7409785b50a5d096e5b18b71277e2c34502814504b603445b88b63161a1bac9df8a05028a096c5ba8af90c461554173841f2a4a1c7c9c3842305e614fa240d2fb2af1096e17380a10aaa0aa44ce8825108e2dcc1f991a918c226648d78ea10776096c4b389690d8a1a543618e73116e240c39887bf04fe1e9c49c85d709021ffc4344a0596e22d8c58686eb277e2c840a28555014233a45b9884713e22dd2500c5170a8927f6ad18afe93f718142c949f9878a099478b49f59dca2dd24f7c0a10dd627bc32049f395a2537c57549f19c8227be2e6944293db101c3868681104527ae94384ad2001251e20386d522a61c3428244d184be109c26846dd9bbe1b72499c2e112662c62474c0a1013e2b4a417d6131c362c5239cc217016d1bfe241889f03510a966ec80b72ace0082075d2fd0dfe0a9420480ea83d31efc41740eb81d61ce40f44777826a04cc61d436fab4a111c1e2836f05950e761ce93dc86a718bc1a945fb8eee58e22a9c13502661f1c62345518476275a155c6eb1ac108ee67981cd03ba154431882ab0c5a0204574855304762bf22a9cafb05ce108c0eb83f323523a84568825707f64dbc3fb88e8855715440e681dd15fe020457481d715a206841fd82ab15f6154c4a38afc8aa707340ee808115d21bac17385530c36075c56880a10bf62a941f988cd23523a844b09303077212ac97d871f10562bcc3df847d287633b42ee8f1285570aac3a68afc8557154c05085fb0dda45844b48743120613e415584db1b8508ee11d938693c3304c3768c7a8f330bcc3af421d804a087231fcb8f0dce2e421f3c3e907ce2e42316c62d0f3115464eb8cf30aa24f1c11d808113c607744f089db04b20fcc376945913ca0b6c5528969116e18fc14049e7979604222a8c55113af07340ee8af48aa3278c0ee89dd0c3607744eb808113c215444f2c631282115462a88b1a93af275c4f1c1dd281927860e68ae893af33cc4eb88510c624f1c1628707137e4d624efc85107fa369a4ebc1dd0102275c4ed49dd839a2bfa4edc1cd15f9275e0e68ce915d1274e2da810893a31bac60149cf8dda36124e6c101294108ee30b823a93970bfc3af49c781424152155c5c52b3d0576155815d21660ab485349c38dce1bac58849c18dce1bac60a49b78dce1bac65049a3900226c4272860f0342201c2438489005e270a4a3c61713810aae91491e30556437a468c04713451bf626e86fc90cb1064432426f85ce09ba3d3c5ff128d0836106944e89cf1e9c273486b85fe26da1f6c40510d5042e1f6810a876f0b6c1db45038842140a22ac67f08a9201640288d08907097c241477d8c561df23e2c62b1a8d116617784588cf30f943e244818cf21202208c40f0826104461349c58dce591a4e1c0b70b4527069ac8f17137f024c4d642d785ae2c3a4ddccc70dce3322273c4e719c60b9c64144e785c20b64655426989ce09a23d3c2e905ba0b8c646405b8f4e4d2a020c207008a010402d47a7806e1e9a4dcd35917ca57149c249b18342590210ec25f04390f6601189b107b126de04586d3062922b635685b0862f0c5c4564807900e55724d9c2f907f230f248dc9931bea0a7a3b9c61d0da917ae36c86a90ee61d4a220c42107461102251c42111ad012e0c4818700961ae218ac3ad04a502be12f891b015e086418a81a8843b087425185eb07bd1bd638486f48113008c04489b18dc63792019c0c90065128e189821f094526be09f8194935b20043078646935719fcaf045db8bb651c23d8c62d0f6126a63289346934f43148fd80d71fa921ae08b828c80bb017443549a583fe4c9238ec7bd0cb2539a130c57514821c74046409984c202624d1d1b70b1a208a38ec06500d255521a4c62b0e3907f60fe834892fb094c4be824a9343094c125868528a91bf62af86fd201d0c5618a802c9337193485045ef8be217ba4cbc6b90325228e0d188a2931b53dc15049898a4a17da461d0b500d6230a3d2c57320f917be2f787a507bd261e2f993a10001) (ReplayFast.packedGroup 6 0x2a9224ac4a50aa10f7670d88a4823718ac08d83dd0691076639284b8839f200c1a441c393c6076460b81cf0386332cad78baa83b3278c0ec95af0a3507664f18495039e07646c98b7e892b30640e184948a37073427bc1d716fd12960d08400892b386c5d644818cb2575a234c09f013a32521ffc4dd0cc507f61238446817b02f409183ff075611a40fe447d8b0a4e72235c7c70f4506be16d81ae88d31ee48be828f1eb9100635a83ed80020f962af865d0b69046e2b186b50236261a0d7c61b0e4a1bac659411b8e76137440281af023611a42fa43a78b7a0d2a01bc037257d0dbe195810703290ca618283eb11c20dbc463832886eb1834235436f8ff6237c47088d325fe5662190c3ef0ff60c82005c00b000e05620b8cfd902e2442a1b1c363130a27aa1b1c4a5096212cc7f34357a002127c7f94339808e11ba19ac6b100590bae003812c85bf056c40b42d78e1a1edc45542cf83260cfc0c6413b8622044c09d42b18f92179c19542af906e20aa0f4c7fd25f622e446981e910510a46315894c84c320041a440418812185cad6804084b70eac976412984ae57b44434127825e064a018c3931b21007e2438290800b0014018801e8157159412d40318062425c09380ab0062049c57182af0c4a181483d961f10a604240008261059e1b1437383b505620b5c05c88e90e3204a41758f7885af108c2ba86050c4a0fe4177825f07b2246c1ef948310da0cd4347962885630b5c4f942af824e0aba0a6c2e10029049ead1812716ce2bd45b2950529c600fc30580312c3e04242ac943900021b144d880a30a4e4f0c29285cf1639049e01894390a9641ec4298e1b2a0a041ca71803f0136568c30581a12c3e042400089b10f8a136c27285272786149405b85cf029a0ac409385ff05be2c8c5998b41065b0e3456d42df876a1e9c46e882e85632cdc5bd8b450f5e1d2a093cb7715fa2c9436280a38e4a0b8428d4031975e56a40e08031014502ae56e81bf15e9028e30285bf2c3e2d52018d5a9038200c45bb80a316f22b8c2ff8e1b15f60bf459940a3ab462b8a018d5a903820b7c01882cf0382187c3e383b501462b4457583f50b6625844b492fb116e36b4415882715de0ee438f826f2c3a2ba2051c3b5037e55e456a897325fe318433680aa806356a40e082df0562538c04d86e7038200cca828127014600c44b092fb1b5a55e4577403187f6045c70d91612c262c0c0188b148147538c04d86e70382386c0199505024e0fec08b80a315d62bb4b09896125f6248c38f82f30929028ea71809b0dce070470d80332a0a049c1fd8117083e0cb458a803101450cb60e096130902258217ec7af07de0722158ce1b166a2bf40e0861f2af225d4467869716860ac449389c285631e6415842df85be0abe30295a1055d0b7ead189fd1c362dec59b85ff122e25844658697168a249c3af8b1305e633a459342d7837e2b52167cafd037e2b92158c56f16490abe57381bf15fd09fe429844e84b711f49bf943682530fd41f98ad281570fbc1fa8ad68147578c051405f951254a200fc01f00be0012051c5ff22c2245c581405f8eba14f200fc005003e028c29e860b0c4e017c42c863c80bf189c02f853d0c161014977888f03422004330810911a2386c1f6940b0b7e0d2c83d89a30ae209843e2837504b6053448e88c08147017c5a4853d080a223c055914f17be2d4432981090d8a386c08b8b2b07de3a8416a89330ea209fa02fc05f014501ce3d388dd18c1017e8a781cb05d214f4305805f00e62bf442c83e928623a842b286de80e7072c8a7805f15fe189c174853d0c161014977888f03422004330810911a2386c1f68aed07c60e4c471834b287241ec13087c5134601cc12d83751181017e174853d0cc20424362805f202a2bf202fc60b080a4bbc02f884502522bbc3328e6d1eb109fe0d48f0a84b7189c30e8947269a515424385b10b6e1dec67640eba86e17742ef85e5058500ce2aa89f0803f0014019914f04b6007c58282e707e614f43058ea10d8a587c084401f8bfe27144b4886f120622dc17488091386072c574827f0aaa02845e584f71d1e007a019c25b000a00cc075914f055e14f49ac860b08123c5c049880107ae0b3c5828af105ce1bac20f86230aaa549438f862705621512167c2af05d2104c29e93590c16102478b80931002072c57486eb28160ac62b281091796250c97d952913620d2a157c53d08120abc5a9817716310abe157817703962bfa157c1cb15d500ce019825b9692028e0e58af4806714f407583d7014600cc57d8af115d20f944f74033904a0aa4180803303962d3c58287250dd6155406290b9216637cc85b40eb96a2072c57e40a38a7a028c5ef8afe81470f5c15483010066072c5a988450f9900ce01982d7169d00ce16f82db160900169df800516c62be4162938701462dcc0198b0d1ba62dd42ff80eb167e55f44b992ff122e597a075c3fb00662c346e98b7505fa17fc21091b9087e2cc41f787af122e07244b08b6911224bec2ba8dc52a421efc38f80eb1642097c70784a3067103ae062883d025e18ac2dd848907da595a019c03305ee33a459040a3a77e4e1c1fd82c515f2066c00288010e9a214439983d726b22f9459087071a562c3404d841b04b20314048809305b2028c59f89b9066e0f7c2128b750f92))) (q (ReplayFast.packedGroup 6 0x5046af81c90bfe06c66a6801b0b7e350a0a0c081016e1ebc6708125270632a416c82591d3a3534a778364824b049429f95af024a050405b8ce30c1620249c184e719061ba43d0896112d2232c437869719a60e9408e92ed2b0233742a594ae824b56bc09280b718a24e0c60482590f5e1664aab4125ab5e04920b5c7c1021104960628141016e20249c1836509ce0c04a038719024a05ac85b8cab0dda353a0b5c30109ce202438c8125216e1ba43738ca4828b03a4077904706823f2a0a0c081016e20240a295af10bd02de05b814102d607340a080b70102072c6104141828202dc0d881d705ba19d40e5873f18f9075e0d881cd97c605020d8c081016e4bc40d8414182824bc405b816b839630920a0c0b707c64bc409e814118f600c447088b32706305412c826f280e31a20a0c1cb016d04f604081b0816f56bc05b411b818a076205bc0b7280e046a09bc8b30bf502de04080b725e21d746ae40f5827a10b203cc7c1018a1c9462e80c5083e187ca96872505c225dc4bc814d021221fc45e886f112e079c12e855901ea0ae43b781bb00f2512c09b82e4823702049788d5c822302040a240b7a706139c18092f118a6339438c8d51195a0d9406282ab024a42da040c1df010102be9c188a48103075c05b93c7016e02040b5811103ba046c23580af05ee05040e684310ebe1982057c80907f602bc31888572b5505ae0888081016e05ac10f81a10b7a15420b5c16b1012171210fc1dd13ca2024a06851b25e6275c1da8141815e2772088ccf3016f02040a088090c65020604080b70bae020405b93c701020504088855a816f02dc0e6835309ee57dc2f240818102175c05bc35303ba276a040c0b7278e07340a080810b7a2e2a05bc55b043e56bc2c084a50b02155c9ac80a717ca02dc1fe8863022e108ca4d80af03520bccaff821705920fb415d879307a614440dc45818aae108c2f1811b0c2e2f940d083fd100227e41ef95ff0f1d155e2c081cd03ba27945758e310e4a1cd417089770dc621bc2ab83ff021116060b585808bc702042c0c5bd0895156e5a384f786a633ca10fc1cd015e2e4c10f81cd03ba02bcad78afe843f07340578c54843b0ff44fb416784be109c46b816705e2097c21388d709ee087c10e819f053d15462f1844a8a7f56bc60c43d99362112a1a9d38302810cbe17182e918250bbe17482e3161d05ae2a88081028102be0578cf302d64e0c0578b4682d7050467980af865e0d4c04082ef07f239cc3a880af1c1e0f640b5879c865f0cbc0ee8141023611ae0e68aec865f0d4cae681dd06a60cbc23585510b890cbe1a99459084a200c057814113ca4f1c4ed83fb0c2a4d9449085fd25de026c0e6855b0a7e1ebc1739557065e095c38f88a30d51098e17983a12b6a30f2057c3f9084a19cc3a88e0f04c602ba1a9c3530b010dae26e88050abe0dac37e458183ba1604319c0810b8b16f40e04581828251642c0940d0a3705044ed81cd15d22bec28d8ce901364d944eb458182824f1a290c6af0701049e045812686fb0e9410a8db906fa34340a4946689ef0bc49a744f58ac6000a276c25910c113463e387cb1a4d11ae6f4814086eb1a3c1ba436f904a11aa0b5c16b06dd1256319940287130f8c1c440eb8aca03aa018c3e3006108e630682388347068c26841c38386333a0afc03d097e1604034815f0d1a4e7423740af85da02ba1f6c7b70a410dce30884f486df0f4c1b9414186de0504ad7865c86930fb41a443a789da000a1b7c1cd074e0dbc0a0811b075a0bfc369808b04aa382c8da43a7828256bc2e2952286df0504ad783a707d618cc24a8663075a022c71985d7154a259c464836f09ee146c04d8ec31ce90dbe1d68e330bae1ebc5df82f3088e56d41b786c28cc717140844495828256bc1d38631075a125433184f708460bcc4ea46638c6638c4392897710de0b6c2ab81090116064c09786630d8605242de881e8d87075c5c146b18dee015a1d3c1412b5e046c1d345d7839a175a319c1cd2c990e9e0e681d717010816102819486df0e34182836e8283077c36181df0d622d1c38381410df218cc08e918f0136233422d8c0b074d1c1e0e68c4a8df3073462942ab8dda0aaa36ec5751346505a206c14926310e2620683888d9b1ba46bb46c3839a3022358c1cd0d611aa635480ac8d63077c5a381a1080216f462646a983523ce20a0d2f1168d04ee0a0813a8d2b051c2b6468f834a138630685f709c20dd2332c57512ba26b20ecc2e703b1198e1c6830510c9046e70d811b168d19860ee8aee865f0fcc197411b863219b42de811a8cbb07340eb8b7c8ca7224445c88d511a508e60d18579047118f64dd8cbc8c37271c73a8c0c8bcf010cab745e58aa216f43c845478df208ea221c62b09ba25fa186c6dd1bbe222c6ed42cd859a0b24354833a84771b34368802c8473200c3178546835f08e48ad411b909e40640e1811b035e07340e1808127f2110c18641af839a13a411d83a90102110c0d78e33061b075c18641af83ae06ba24ac1d71725110e27495af04750c365be8ce9172106be5be8b93171e10740d7411b839a046a0e7c2d92855046e80c84950236075cad78b888237046c1d483f70c62073c0718857061a110a2ebc1d71721081610281928adf386c9c34495892a4f1a29fc1dd15d1146e12c82db131e) (q (ReplayFast.packedGroup 6 0x552402e40a98102208202ec05d270612546f482b905c24dcc1e883cd084a5504b0182f907f2215c0cf80dd01522694045807f021242d42ac86c502ba15cc280850d05221f420aed225048208d414f85eb02b902a61fc82f92c064dcc2128de9079a0174aa08857033e03749c1849505720b841e883cf075a02a4a1a8195032600fc35c85750c1e024c2fb81d90b5a1fbc0d841d9a15a03547df40a9875a02a404189ae83630fe417c960326e610946f483cd00ba550442b819f01ba4e0c24a82b905c23f3406a8083216a42f206ed383092a0ae417081c90f2603743888613053e06c47e680ef01aa48b485e852d0a1648849098f9f1b9106c6045824112aa042206ec49505720b84a1a90bd01aa03747e68aa92459067e9c1954126e6109402e8857092a37a415c82e1079e0f34b0183ad05f20fe4a62829d102a1bd40ff819f03921e4c920920520921fcc070923504823f320cfc3ad0106067c14d857301164c7c4cb419f8196025c4d6405daa824dcc20583cd079637a42129603075a0be41fc938304420aec13282b903b2584404181f7298a0a7458487850eea1dac14d808b044e46dc31584fb090e067c2bd85af20d6017407981b083ef4e0c17c960326e610946f4840b075a088415d82b903b2020c13290b503ee022c08481451352087c0d880f301b641ac3ee892d218e12ac860421f8452036c06e93e1125a087a114c7dd219507de1d68315281e05120eec1dd03ed07669b983cd1bd255041d682f907f21e2c3bc8781298a0a7c1148241010642d40ec815c84cb4e0cb019373084a37a4205954105f20eb411082bb079e0f341fc82650c86020c14694c50f0a0a6c065862b012e0aac198428da706580c9b984251bd2102c1d68221051a0aee04081c105720aec5e78b8d112a2f1215dc081037e30cc63c95e518ed0ae60409660851b0eb411082f907f2580caa08de926e60f3413286430aee196410081ff084a4e0c041938b10d60a340c786b9015211bc2c882ab8bf20aac0df8081184231046198c79065a31da155c081176a2f3c6008bff065a2f12146c3d1079e162c09f80930c8d099614f877f0f021c72033c2d500ce09d413b902e84bb0d8c084421fa46612ac908421b88561d440d4939283ef3f2c06a90ba8367480c3f79240828b05144b8926b0fde4b520a2c7a90fce25c43fa926c821f1bac62540f18036112c97880f1021e05140c4818b0c2242542ba81b306ca302c52083c30d1a4f2423781050caa16da0a2c10f0036112c08e909506ca302c2f38721031a52c405386b8821f4bc400d844b023a15d41b9943a81e3006c22580f1028a184408e857506ca29043eb810f031e051c0564145811603c608e819481bf269c06f80f11f0d017602e80f3028901768f292c9257a4534946805d2455079e202817b051a0a720efd0bb01ba48aa0a2c1452455077607680db1f25076606e80ef01e63e120ebd0ad01ba47ea0d8c7f10fea47f200dce1b003505ae17887430575050631a85f6816f0c141c68ac30d2d006e00d85bf02d5006e00d95af03ad006ead7801a809b088c42b80b717c9006e04081b1009a0fbc00d814103b257ec0ef81f71e360774171843311be4bec10d87af07de10cc0f3878884370204aa3916f1a75077e02687af010201340d881d92bf64e0c04083ef1e36077417181df0f1210cc69781e78ba20ca20ecc04d0f5e05040d8804d1012006c9c181dd05c607620efc2e30dda028433c916083b3109c17a8215074a076442d92431a1a0df43cf86cf0f790776040831a82830134040814083630204026880900f207746af81b1010217fc17e8c4e83bb0204026880900f2006c0ee8d23270632a40ef916f1a99077e04087af1c3e25844658697189d0776026880900f2006c0ecc74108560bd410a83a50a821f3c16587d304ca1b2c19d407990be0442026c08125e2336200dd5af0036076468880491996072c60b4049ab5e0764688801b009201340ef81e707d20b740e58c390e8a30a2026c04903b2344400d92f10c5207740269383043e4caca17830119ea0972026cd1125e207746158cf9018a312444988b327060d94648809b0e7e0b6412c89651a0d01260ec8d1100360aac024804d2706501c10f404d9a2230ac685841b2706324402f821a80930aac0ec801b00920764688801b03964bc461b40499a2230ac6858d090c4203140248c9105b209645f1930f1a0d01269ac809b1a2230ac0249585009a01e468342ab83b2344400d86290852077c0f39383043e4caca17830104bb0b7431481cb180e30d461686e90d8a15642b092271202489210fc1cb185e33a460341e783be0764688801b03ce086ea038d0083cf34449c18ce91921077e0ec8d1125e2006c0eecd09039630da0ecd5af0036386c0ebc0811a0a020410d41cdaae62162092c38d237901f6247807c816f4d64204861703421fb200dc1d7003604940e68411016e4e0c69c86750f0e17fca038c6a839b006c39f801b06ca026c09280b72706075c49583ef0f82501c0e68c23183619c460e41cd87260fbc20786a30f0e23842ff88b318ce3a3c606401b8102049405b8f67039a075c61082dd0f0e17fc632801b0b7e316a0ebc1cb02490736040842f0283202438241258282182cab98124828356bc0a041c9810235ea0a0c081189e049405b83ef0f5e) (ReplayFast.packedGroup 6 0x18140e28ad327b61894336808305e62efc5cb83c3078e0f242fb84db020a13845cf87190a920cec07380cf0a4e42da082c143022604120e6c55d104a07322aec29b076a214c2ab455b85361814b0f85bf1739073614d8605076a10bc0e643b5876a155e0e58b9a876b0a6c1da862929f20a6a1dac1c515a6156c2a88ba90aba2e945cf8ba70bfe155ca9b8423076a2e522abcba705362e5c17e85568abb2ea45d2829b10020ff44a78b870c12542c3438717193a2e6432f86d90db61f6c3e48f6d25ca1c945ca8423291a189ca9b96268ab7365414d4557a0f62e822a8cbaf0535152627b81bf174e1b9c5cf44959c3612522a0c3e3037e07ba29fd5af092914be11f851b837e0d02288c3d1037e0d4a286c15b0add0ee6a048dc487270ff447b40ab853606fc15d409186ca06fc141405f85e6017c15c807387d256bc0e2941280bf56a4039805f05e63092039c05f05e656a40df81c5177256bc592405f85f20bcc02f8a3307720bcc17c805f2b46323ca719505007e301430582d52c3e4f6ca038c8500024f0c1c9898112864becabc83d880bf01cc1dc82f305aa02ac3a78091101241ec0e0850d00be3654673450d901241ec2df81c08a17258c49140ab8c0a546a048c6e9012225a443789810e9e33aa039c3b90dd20bcc16a884d0c0a01cc048896910de2604b0f8cea812324643d08bbb1c363342039c2d505e60ee41f986e900e61c7ca9794070a1a3074a7195052b5e386ca90809b020e001466689730f5e0e54aad407385aa0bcc17f83b9086e10f421d82f900e620240e086270c0a02446b98511298602aca17856109ba0b049d4806f0a161232288cf13131601bc16040919012070431386050dd236a43b3871902f202aca7195051e2e56bc70d95c50126024448385450bee15241ef85652be601d46d083808157017c28640738c4e0bcc17f83b9087618141f986e910120be42ba80ab280e000438c81790bee136c2728f170a1a0284039450d983a06fc5d844a38cbe427c251450b8c9a552a1dcc2ff05e6142a02fd1a90772017a285cc23037e07145db95af16450e4e37486e7190d0bee38d809d17e5036617d8393170e213406c84d98c7a136437586cc89b3273c6ba40d98e3e0e4ca71842309b213dca9081c5037e25cc00292ff25ee036427d96130dd62e9a27dcb9f0dd22fc227bc9c1181a1ba463444d987ba06fc23fc9e118cd0f765d289d117dd0e4e214839307ae12521c9c42907260d940df83d705050e4e21486eb057606fc1eb829a826704cc09a8c42870b0f1c5df425d89b2097214ec2e105b20a72135cf7901d2400a0b9c3df070a11fc1354165a00a05948a5417182e205f40b98f9c86771e9c46e961285bf0cec16f83dd07260bdc70d881687bb0cec1ee80f103aa0e4c11f433b85be0cec255c8a5072f386c07842df872e0e5417a8e1b05bd126e1868108890712ac482890f07a50a2e455840905164d620d4c1a9186902060408d32800b020400240d181020342236c081093511ae04088be88630204297442d810231d2214c0811ae1109e04094788823020457c440f81022c32205c08119150fa60408c2087c702045ff43d38102172a1e8c081179d0f3e0408c6c873b02045fa41e1810207821bec08114050dce0408b8c86cb02046324353810231021a0c08118650cee0408b4c865302046ae431b8102325a17bc08116610bd60408d0485e3020468e42e581022da2171c081167d0b760408b7485a7020457042bd81022dca15dc08118210aae0408cba85430204654429d8102330a14dc08117450a360408c00850702045f6423f81022f12114c0810ab908860408bb48403020467041ef810231da0f6c08118f106c60408d82835307145998c350352341cad781bf178d06a60e58c3482a326a49a6408d82a258741768567044210141fc825f265e120c04689ab03620a840ff823f042a0f0c87481ed0a6207bc0d482d3040107be38a8149102d0236b0e84830a620544b0e82ed0ace088420283f904be4cbc04681ef102e50e4100c71f03821d4414641efad221c02046c08103de07fc0a8961d05da159c11083f90906123c4c9808d000a0b4c0d4408d891e14ec0ad87510192023442c828283df0544b0e82ed0ace088420283f9042a09341d28751102e216416141679726075462a415185da120c04781ef034210140a882291212059a0a8d631084e07bc202825f0342235c9c1848305da587410a834d04021d7c42c829b00d6054418885310a7606e41ef89090d123d147978f151d561244a63429b85da07bc3af820103824e0cb0e871f042a109c1ce828d810200140ed81c5229e314c6158c4b18aa584c9a18922840307bc44f8483011e052c176828d04023774152420183de109c202825f0342235cb0e820103710a360f78405084e097c0d088d72c3a06c448481b883df120cb0e81ef07f2159c14642918102076c002428d8ea201e442c86270a6254ca132c08f2c1507be241808f05da097c0f7935304531b8c381802302cd07be176961d0906085412f808f0d665864149960b03de07fca6a867f049d088612f962f266d087e62980811aba07140df8b5117b607de305931d01e1004600884e508d906c633f94d4833f0f04a59415d90b60af492240af80d2123202ec05d015d0376040888880bb0fe41d693730796))))) (q (q (q (ReplayFast.packedGroup 6 0x13869068431243112b624e9208891f123c36343d3891e0f4a22fc48f08bd1186247846088f3123c23c4477891e11da239c48f08e511d624784748453123c1144109895a0422269c54f021112ce2e4810889631564084445d88ba0422250c5c10211127e2508108893b127c0844499893a0422249c499021110c62498108883b12c4084440389c2134a17dc71b05f50dae317836a86b351142bd421b8012086a19cc60f0965016602c855a80930aa4024427784ee100a0f4c41d03d107d60f181f481fb068407e42eb8d060ce2009c01305d50d469798004869f10c41a8908b069e43321a8c35106b110c684290a8873f21241a595bd03810e165ec81bf18a10d6e62581bf17a50c560ea81cb0c7e2e22137c6932a41095e97b938684570d041a981ed04ae017415d83eb0a9208aa12bc85d10b61d541cf422b8682258411583150ba210b448b92f103dd08ae4b088b103da0d042e6861f122e0f3c09e805d057608ac137834906c908ae1a081ed12c2173448b813d0eaa217402e82bb03de0ff4400861f079e0d4c3e48419071a0c1412b822b04b208241f4805f06b6108c46785ef12ea20a438f9507070a0f7c400860f0fca26b493889cc862b25841a98341071a0c140f684190f922d7c4158975119e0d6c1048431082208ac404933110b656bc1b9422b84ae25444a1835306820e340f687c9027a07bc3aa880110ba0ff402e82bb05ce09641f4805f08460b2c1c2871f07be08ac9ab95f306ca04242a687f90d7e022c18a454d8f525532218c35303da1f2420c838d060a20ac4ba88cf06ba04bc0ad84310b92274a2a4c4190f924bec95883288a8b0abc2e685d5101e0ca44b04501a56e45242db85a10696253c0e044d784be0fe421183de89a7451c2d092aa80f701ec084447fa80e001222bc501273d0d8e27b847e868f386c1b1434387e60d1c1a187a903e2203c8f3827a86c702ac0408457114a15040488ce906c51346084853f01721c6421485730a9a419a234d1f701b643020b6d13b02da3f5a149c005133e4e0c14941d785de2d3a06fc0df03ad0bee17d8cbc829f11a40a7430d832a1fa40024103821216c49a6830c81ff03fc08180e5831a03920b4c17f02d23e9a259c7b31d9512468db84d108dd09de304808084eb17b42be8099004109ce03485230aa2123200ec01d04e640c413a906284e709cc13b919c873f202409e42d78de24fca0a6c4d309220422040c56f05ae33fc40488a50b320ea41b18e3305b20964054839f0a2204f43aa8725022221246d680810f26187c4bb814d10de02fc9ab822b02120244045855f0b050b5e67f82d708ae0ae44528e330152109c23d81492372196c116840c88f7166416c88090a2204f4392923912ee22f443781cf26ae08ac05f8109058e024222bc3a911490b5e15488a507520d8a152c0f1277d052e16b8dd90c22068422583d90aea268c403862b09ca052c2dd872b05490db604d936501410d8e02f8fdd05710abe20c82ae819313742b086270ea239cc1608545019236821abc575290508ae3758555130505763128456829f15245e040e58fc6001200cc15d2872053c0728018829f00641d580f081cb0eb4452401984620574119961704560db4038823102ba08cc084835706c63ca42d39449270a053c6fe801901ca11ec237868d0b26184405a876a88f752d43b540e581ca3ccc2598db288d711ec23741c986ae39e20aec36d09ae39c40ae936f10f60eb49e08849003622920aed3c104620db4115846b027a20240a983ad0f2607240ae446b86da1d540a983ad08d5135e119911f09ae16f408441898312054a2dec23304620d5a100d45901b9071e1d685ac80e70ae403983e9040216f40e394128b7b0c6407845ad84da1ba417395f08b3302ac2c8c05d270d125609e875502210ca63e484190ffa0e3418292fb11960494469882906b60fa402f825716b504f606e8495027a0ca400295f7277d159e1e887c905190ca609e8567075a0ca22b3c13d01ba56cc194435986b24222194d2f1114904f609e81ef092a0af40df95af07c504f609e8328892b12549d2453f8a92159c1554495838a037424a885103dd12560e2849503dd02860508364892b03740e293f902b612541fe95a52bee074415d837306820d4c1b283e904b20b6405083eb25fa34ac5f2830507161b8c3d481072b291256399938681bb504424a853f01e203722c5c3fd2529154e2a994008b03194472e457ba2be45c218dc57b0635019e03395528af70bc437481a88acf028404e828285f709b417d402f805e011a2aec0470ccd156e35094d8808f21b4023963c8aaf159400045518c0a191a2a6c54f0ab20dba2a4c09f0142033a0d8c7fd0ff606c229cc9931eb912de3d7923686af0d5c25984b109323fd21abc357096e128494f450b8bba14e21dfc3bf24b913862ce859f22a1129e30489ec8923124440584a715691346346850489531c9428544919016134425484911fe913467f3849d24f90ed647d93da86df0dbc00281c518cd0dbe63381cb1a9e319cad781bf17dd0b36312854c858708d4166429b86de13446ac41cd85861bcc31d40cf96fa0a6c1da80cf175221342ab40cf85361814311855b174218949ed854b0aba07345cd8551174a033c5ca8e410f2a1522067c1cd173615445d2855b174215745d385750536) (ReplayFast.packedGroup 6 0x1e2c36a865122a60004b2a8055000a0eb41d287df287e21b451540558002115c42440518002006401486ad03c6515c341857d0eaa1e2c3c092291d76489c35086d70cee0144021851308de13a402990b300b2229c498889d10d21bbc0fd879710121eac18c87bd2455014e34e851680a30064913867724521b5c35081e320820e9c0fc829711360d3449b88670f2e1f0c39485b92459013e0848935242a48bc9ad852d2096033485f402b8dae009e02c86a10566532200cc0bb1f56006411b8935093e04248b8800322da45ac356831f02ad006600c80bb1f5605fc013401981763eac027805100a60154847912122ae45b401591690a5a0062015c0bb1f56014c8ab805522da1aec02891210fea1fbc8bb93b122f1009e05d8fab004e45c401584c701dd00ae05d8fab00ee45ac015807c804f03a405d8fab004e12ec19e916a804f1fc48bb86bf00ee02ec7d5825d0b1a43ec013807d80fa153443c40e98fee45a435f8077017645b42e084d48177057c0e980e90176132c8b887f10b1a45da0afc0e90176132c8b8909902be448407480bb097e45b42659171026a000c0458019000a455c274806108da1fc48bd91770fd645e41b8906e82bf03a405d84bf22da132c8b8869900ee04d400185591cad02ee03b8135000603a48b580bb098a45c48bd87f70cde1fc43f5916922ee45e42d582312242455c34d815f21f60cfc53a917309d61d8c247857b1251057e0b18482817745b40748135099e057c03b847311ea244405d916903020f4a0afc6a7046a455a09ac0e9099a45c484c80e9011606442b580050462455c09a817521f603a4266917102be1fc43f5917b22ee45e4837833f22ea29d43ab917282eb03a404581910ad605d400241d382ea43ea0afc0e9098645b40af834d099a45c434c823122ae0184a1e8478832303a404584cd22e213248b584c322da1a640c880050462455c03087eb22f204d43aa811108ee1fc445788f322ee0d349b3906f120a45d487d8757067e29d48b9413581d2130c8b68061099a45c4264916b0cde1a64247895f124a43ec98893fb22fe11e41a681350b361914890419181d213a42669171099245ac261916d0462455c03b866f00c21a6423c88f326ce117a0afc59d0b3e17148bc40e981d245b424e9171086245ac70884930006158c074916d093a45c40af824922d1057e074916d093a45c4218916b0d064d343f7917882ab18949cf40e981d2000c2918e6702be20e42b0815522d637348b88551260d055601e815482bf03a4001852b00d20644246852d02be45c40e9916522a609248bb87f522d1074e0af917101d2000c18f857282bf01a40c8848d0c5620e46e6916b02be420a0c8c6ad0d6e45c43f5917882ab11bc326827281d320e47338211083a45ac478917080ef166c03b917b22e21fac8bc87f122ee53843fb916906ee170c22682eb000a119c274860d22d619bc22f88eb121603a4890859f22da130c0018359045103a6032837102aa4e8c13e40778b8611342cd807703a6131426584cd089245b4001859d0b3e45e489086ab01d20014306836922d21fd48bb917b0f36519c34094e1005a20cc97440e9803603a4816805d006d01de226859b06d60de41df91210b3e45b426284c11f5601dc0c891690fea45dca338be7024620fa1dfc5cb1f56061426584cd0b0d0de61b5844d22f253742ce87ef224245b48b48187097a13042c3436b8b8611fa0e9c3770b8611342cd83bf000a119c30681d30d560dac890836922d21fd48bb939106f2092a1b5c377089a3eac2cf847486d34eb41b893bb0b1d074e2e18005089a399c8bc94dd0f961f1c3f787e722420b8c16e916922f645dc1b4868107fe0dac0e984af102a1d1a1dfc3771f56172422643779f56170c226859b22e21fac3f887f722f245dc8b4942322ae014c1758005077e119c8b542eb85d644842cf916d0d6e45c42cd87f10fee45dc8b483a527210bae8b884f505d61adc8b6837701163eaa27ac91f093a45b2175c59b22e21fc43fb9177275a45a20c8c37722da06448b584bd28ae24d427a82ea8323172c890805106ee45b435685d080ef172c890805106ee45b425e916b0d5a01dc0c885d182b60e94454939122ed172e1bb916d0b92247a1bbc377093d17261bb8475a2da1304077437786ee45ac07784c708e903be077800288eb01548b8869908ee11d42cf912100aa056c47c887d0b9245a40c390fb004e01f22e4c7f722e111d602a815b0ab211d22e0c47107a624349fd84790d321a9c8b89157098e17021bbc02b00aa056c1bb88ef10fa01f22e2c3712241156647a854d92220f4a1bbce2f22ee00ac02a815b00fa21d49fd837722f245ec23b84750d3e166c8c043bf805619bc35e800510ee13a41df446da2be11b2230c3a110b90efe9b38460863f1e2c8bd42eb846e04248b882eb22d50a462ac81f705210aae15581db03aa00140fb80ce83cf0c7c2cf83be825b00e407d8065030a079c09645018a9a14022e0c231046607222dfd459051916f6ad780aa8b770b740e281ec8b630d241ce45a1838a0d92024c60b009253ec22545938dd6279a24dc4d50935160e1fa83f3019d15f63419454866b1e6c19a457b921608a204fcb85013e312a2b7d05f0b3e40aa2afc1d506b5156e1ad855983962e222a7c60513d115362cf859d22a9)) (q (ReplayFast.packedGroup 6 0x21441fe84408107075c17782e71609011606d80f31f1900ee01d90d11b9a436a01dc431093a4352007c093007602ec16a83ad088e214c4268baf001e01fc045824102a2057c9a480451cbe03ba022c0250b6e14b41da4025889a0702007c08301260b5405d83ad137a111c07380ed03260654125820500d6011407d80250ed63dd400781590c6a18dc04b85f70b521fbc7be4083812600ec05d82d5075a26f407380ed046a01b40c98195040a532c07d8d8b0105024e01d80bb05aa0eb44de80db01da024c11a8193032a363c03880fb2996020e0ac8de90105024e01d80bb05aa0eb4223884d175e036c04983fb2a0a344408c9383177e3594125808b030a05441a7866905ce0b84640409381760b5407680db01ce0eb4223803b01b226f45d780f301d2022c97681931f1a03ec2b584c101721acc0ac80930ae103a601d80bb01b60b541d68447175e21340a88853089a070407481050fde1f9c8654105a1ea1fd486640e9875a111c5d7884d02a226f408240d9909a0eb45d78f712036022c0a887ef204900ee05d803b05aa0eb422389bd02260454129807f01160fe49c19373079a039c07980d9280e009407980db05aa246c07490dd1b9a434a074c0db01ce03a4b0586350c6e13942fb812b21aa10c486d8da121d504ae16a8dcd0fee11a2074d01d1b9a408206cc3f901d2501c48d80d90a5a048609090610862416a090c49d1b9a415a06cd0591b9a419201dc3ad05aa0454129803b022602ec2238baf01e6039c09084230cda2efc4ff8f97078a0b2c16480e9280e14c406c906682430eb416a811504a6022c03f803b0226009405d8447109a26f406d8121031e04ac87587930b5218940a183750a9d04ae0cb80cb012e1542090c3ad05aa045401d81130176111c42689bd175e3b640a287931352048208ac3ad0176044c113819300e2065407d8159004a0b544de812b1bd2503c08a412b875a02ec0898227032601c40ca804505aa111c4268ed9028a26a4a07866d040d044e05d82d5075a111c4268255049a022c00081570432044c3c992c50255044e05d8157075a0b5412a9539049a03cc0738113028903be077818e825737a41d689bd010658f2089c3ad011600044de8605022615c4b36943882270eb422388530cda18145d78de90256108c4ff808b137a070403a81750f7a1a34089818f04fa0562089c6050002061409f85850226061c05c84e5028215ba0bac3ad088e214c0e0866d0c0a2ebc6f4812b084627fc0458001010a26f42bb8175030a163409f8113030e02e4272856f0c6a0cc20c3c3750c6a176a0bac577280e153a0abc0bb05aa0eb4223885325ba539c0ab848102bf51d497b4157875a0512090c0930d22081a08ac6050ae21dc49cb9438820b1a0430285710ee250e40f59396812726d43c982cd0c4a181483d94390aea024c2f985970e4e520a049c9b50f2615d4a1c907b2706181416686250bee04541e583cd086a0414049845709fe067a049c3f92906531414f80930d66125a08ac9b50f2615d431286050bee50e416689a907f24bdc21f88812c7a011c4368187022613f4aaa8317090a1572041c1210c0a189404193db0aea17dc09f93c3018d03beb1e87b513f502ee255805d017656bc07740bb822a03dc05d810709560b5421192f70eaa04f41d68bbf13fe111c1f0852f0a22212c182838d0f5e02a4158822a822b03dc05d84ab00ba0b541d18cf701de2efc22382151da20f143248737030a268207bc4ab00ba0b5406e806105ce108c1d689ff0b3102ee07b84ab05aa02ec1f484230e9a0eb45df866d03de111c4ff83c50a5e212c1b99331015208ac4b08a430e6e4becaf381c081770b5425581bf01760e8c67b8a43032a0e74045844c817706fc16a84ab00ba02ec07783d1075a19b420b8447031e14bc425812f060a0e340548567077103de255805d05b216f2077c0ab05b20ae200dc01b089503a603180371bd242d2028c38503960142066c2e705d20a8205dd38301e201f69d7834680ef157c148835a80e701cc0e1406181ba0a74173840a80ab1f2c3e38d3c80a307545c7404f9b5215f46ca402b805624d41088fc080573f14084920a803b00640f1802b049208cc028805500c2127c0849221009e472490486810d4a4d6c49f9223207e48743c591530cae01dc90d801d0cee07e436b829711361f0c433406180a23edc7e18fcd01ee1f9c7e08fcf1f961a0c9ad893f0f16454c7b98fc90cae01847e380778a1251ba030c6a700c2078c33b81f90dae226c98881150f86084a02ac051089a006422a80551f6e3f0c7e380610d4e10c47e0935b1ee6083c0fc40558d56127c084920902ae1e2c911405180a23f1424f921680a3124c49a8fc2809f487c3f3922080571ab400c82490466013c7db802b1f82084401a867d1f8a14b47c280510daa19fc3408fc71f96014c2958fc880a7078c35080590dae229ca4c864b28d90146124878b1f9d00ae6cf8d9d28ae1a0c3aa80512916010c2898fc708de014c7c2802b1f9215f47e7405180a23f14a2b8f7301a614ec7e484ef1f8e1e047e74051a8ae4d6c296893f0f063dcc7c28fc91f8e07e49898058809f08cc49a8109009e01448e391cb0f16515a028c04f021224d4028920b0a5a42bc02a80cd20790156356878b22a648443f392131d6612cc22685290d5a) (q (ReplayFast.packedGroup 6 0x4c4169805d019e160c27640f186e602dc1e8866d047e046c08580f112c2232c40482a900be4e1c2cc8125051a0e343d78697073a18b41d685ad01b9049608580b707a2046c078962306e5042e08d82a900be108c1f7810a82370f8c1fe8bbf270d03c60788591019d03c6154805f084603c406e87a1021708fc97b8373038a0b4a078c3730552017c21180b707a2066c0e282d325ee08fc182838d0f5e0eb4223884b122e4fac14685cd2afa2d7c4b982712bb502de1b980b713be0444423828d0c4603741fe85992bfe046c11040b792960b4c1f180b7022203c4110826301a103c6210810b04ae03c411f410b817602dc088805d0b06033c1d180dd0ff60dcc216842100be10ec20d80c504b203c411f830b022a22e4469810b106a18840a4839c822b1ba4458896107b6469c406410b8836194a078c05d019e09641b980c5083602ec05b80dd0dd20e8c216832112e6224c45d952d039e0a3438f87b1073a18840dd8127089902de2c885bf06e60bfc06780f10ac602dc08a8401073903c6141916101e225843a192fb04163712078cce9044102dea2c828d06e6107c21082ff04ae1d8411f83e307de1ebc17e95291b8225cc97f80b6814f03c4085805f014e102461e41178576071420740a791564bf4211884701024d645f2804d014e0fb2078c08101e2507a085c10b27064efa085d383283e22ac20481a10e92200402f842309ae1e7c48481b91c0a00b2061c7c90f5e0fbc2a240c187f6028415d82d904b2030406e89cb29020d4c09e81ed07e6030c8d4901706c9030e08380c31c360d02061c305024a1ebc1c6947681830aec12c82d9010e0fec05087551c3604441a083eb006e1b8c14088b1116e25a40ab81ef108e07b40928c3d06a5028615d842f06fa0b5417f805f022e03740888259010e1b8c37486eb0dca10dc21d843d021607bc1b28081108e184c47b834103da109c3d483eb0e4a02840d381a117ca041c09b84b90cf6030c06089731166231c094827b077a06740f9832b105a0e5444c81e0825307b433d8977117a1c9415d808106820fac213880104b20aa44bd8b5f06060d4c1ef84a3213e04a432b94d10fb104de5f281a111ee200430c847c81430aec39287fd07d60964154842d298604dc30f839f058e1b7c258876f128653f40504137885a1c943fe83eb097225ec33d80c301820c1c184897312ee22cc463813710de38041ff81f509621b0208bc2ff022210f421b82bb010e017c06e82d502be10b408b415f8576096470d834107d60a0445888b712d2055c0f7884703da1c9432081250baa02820abce1b06821e8415d410b810e017c0858ded022e4d949ac836519d207ba08bc2ff022210f421b808700be096406e82d506e64e1c08c83f103de0a040408847116207b4115872503d1042e17f8111087a10dc02f825901ba0b5437486eb03de0d9404088470c264d641a081ed085a0fac3928ebf0dbe12c43b78943065202860f48352806f0aec1738037022e021c82286eb02160d92043c09d06da0dca01bc2bb05ce021c0f786e9096e0aec04381ef0dd20fac3d4880d12d222dc050809b128a00da050c2bb05ce021c0f786e90142411404e8156810f028415d82e707fa23dc0af831909ba4d7c2c68e0b010e019c191801882bf1d54088884703da02841fe88f705760fac18c82e7013600dc12c84270e4a13740af867b12e625dc45988bd10de09ec15b81f10412343412586bf0ede152c25884cb220d057e26e81ed0ffa184c2e6861f073e26b40d08ead063a0dca050c2bb05ce1d54088836501421bac8228037006633a40f6884703dd045e18c82bb05ce026c3aa8111086a0e84085836501721bac026884703de045c25b410b875a10441d083530eaa044421c83eb06320b9c0af87a9022e211c0f684190a921f2446282af106e042c30c923906e6099c1f441178f521d540888223075a10e41d0843503de4e1caab811703424f4a0afc8f703de1ba425b403785760b9c1f4842300be0c640af91ff071a0d4c4ff80b9006e48dc3d7839303dd057e1f4842300be0aec37481ef07fa10fa01bd601084608547238d0d04961a0416189ff006d055e9b2837280e3056c1a681530f9204bc41287a90eaa0204695834110ba1b8446785a312ea25249c29239105201c402f959307d10546040834107160c140d083eb05ce1524462894306561ea445586e3080216d44f3836482630f4409883728287050c2088629000a50bc2084143801a0506226834a801b11fc0068015844a0012006c47f081e0b94002800d28b20bfcafb82dd057a0fcc208957912e64bfc00a9413084602dc3d782f70257386c12b40b7901a1b8c1ff844c802b11fc006945905ba0014afb82bd05ca0bfc208957912f2225c4bb88bd12e6107c0cd840f07e6187c2b181150362183426e82a904b20b640df80c5002a218415a82d3189220f438f830304120fec171812f26c6108405389c90bd205ca006c47f05ca10449c3811102260014306840f1c360bdc1f5901726c6041c04d800d057a03443d780b72aae0b8c12c82632825003617b8113081e003416e957912ea25dc46788bd0d2e0b8c3af805f018a0eda08cc09d01e50456963851c822711fc06e410589fa1622079c25905b62642077c47f05b903a600292f30a7903662708dcd0959025e1e088848127) (ReplayFast.packedGroup 6 0x4247ba416189e209e40c3412782123eb2033cfd124a205fc24f8005248e11343f38193073e16bc9294045878a0f042b08247046a019c0c3804523ee1d6c273924f012f14c404b404589e2058481d82c909cd00e617c8016804f00e436786d1000605cc34286830d02009c123823501ba189c9cd80dd280e0dbc09384f108ba05840d3866b026a011490191c5215a14ac0299200834f036c852909108623894861889b0a5624dc01590c882c314b41068431209d049e23491f7041a039c826402781e2009c7e8807b01c20354089904d040a4302013c10908623f4c296852b1f0e3f6c06d86d71f7e08bc0138fb881e349240848fd480731b3c00186850d061a04368864d00720b5412380f101ba00040d8863702c201ec09381130a5a0814076832501c2127c818416181ba189c0b0832501da36f429181810bee044c0c985a72ad105863fa8fb2824f049c19280d50212424a093c0d502c103c63678039045e1b4400186850cfe1a040d4827729122164970805f01e226a40d483f7068a0374a0381a725b202e4ae281271a220d8c9c480c5069d069e0d480dd29c63d7457140398d9e000c342867f0d02069c36886cf0d021a0c0d880390fea03b429681dc80731fd436786d10d021a0c34281b1007200648c980db08624274296919e80731b3c06e86d10d021a0c0d89407064606e4908911101b6039c0c0803921ae0a4c82e41b981ba501c1b784f106460374a0386810372397c45a902901b6083484041b981ba1a0c340864d0ca206e443688490fb214020dcc0dd280e0224000827283634f0406e41a7835209dca4492f910b1067e92f91d523163854867419da41e10c490d41978cfe1a049578e371b92403208ac1152025058685d90d7048e04247c94115a53a372495c40ed81da3fb42188ffa81db127c0849280808b47dc21891f8805342bc21890b0803b30640df8bac8007007406d8045000600a4296801d04660924342867f01da3e0c7c08f8f1c4a226c49b852b00563e42022c01d01da000c014852d003a092434180db1f1100a61248161008a1a0c08a86811fda21b401483a51e0e065a014c6810d0600a408a886d02c20114124801d0cfe3fa47f686510d9e19343f38fef1f621f7c7f583a10eb6453a08ac01d0cfe1a0c124804502c23fa43408fed0052194436780dd0eb63fac08a81978fce3fba0b0c0ed003900a602282490d063fc4942867f0d06011494c80450d0a1a0c8cb86d10d060074001804502c200a43ac889b262228dc4ab90d90a624a6a0b0c23323ae092424f8fba822b4fb44188460808b1b440848003003a08cc12486850cfe194408a8faf1f7a3fdc0228e24822b1b44218404591364c4449b802b1ff214c47c58161122a0d343528ffd27da3ffa015c75b0dae0ab4350872c80071a140b982490d060454001801d0466091433f86cf0da219ac0cb819d033e400c3ac88a111da1194274802b01ba1d6c07b9005000a14ec022419f821206760cb92891fca47643ac889b262228dc945853b01ae434a0cbc1971fca127c93d417582ea4a220cdc1c506c5057642f861d1149007634282450da20072015c6d1049205cc01584e90d0619fc30e84a70172042488d402b8c0a1b440cd819d0466091412486cf02ba2894015415d8336502c274824504921a0c34086d1033e034a015c0010c4e1a0c29d851724e216942d3815d005621649de84e7118626aa0cec62709d2091412481730d0619fc34086cf0da2193c32683ad074200140ce89ab07f224240d395a30ea6272429a804580f601147e241a789d2067e359886d267d067627480050d0619fc0ce80b900f6446a0ced4e32b465414ae289a9270a1dc499f419b8da205cc1248197821210c47f941958c6e17620baccd5254105ce36786d102ea05cc269836e832321b49834187855632920bac6d1096105ce2a586830cfe52da0afc15f18fe12647f4415fa4fe39647fb4157878a1cda09cc157027239647038fd682af49247ea8e3b24c104e67e884b5249504de40a94f4826304c424e82371fed04c6804849f254d04a680892b31b924a62093c669136e34c43748c9e824b04947f48dcd2011049608482372521043e604810f18a1046e08d8ff708623fa208dc109093e49fa08ac0032ac600d47f24103935216a42d7810280ab015447e410b87ba033c37584fa81e30e6c1fb830b224e0bfc9a6822f110502de45280b707a203c4110841502360bfc06e8111087a04940858e3307c610b41b98599018a09641f986e9022a1fec09388db112625b497a81ba822b046c17f8111087a042c71983e301e208842cc8ce9050603741b983f3018a4e1c21d80b707a20c0c182823f022a224462485b0824f1fec97f8f3110c10496085811b05fe044421e80b707a203c41108e3307c60dcc9c38599027233a41ce83490505046e0858201270e042c3aa811b047e1d941f187af016e0f441c6805d075a16b4067411ba99e042e05b83d101e2088420a828d0ffa042c1c68391047e0b4c040805d07c6033c2c1842d06e60964311957d12e6046c430410b86e602dc1e8810b051a188c07882212a02046e4bc889712ee22f41dd8415018a166416c83550375042e14680b707a203c4110841502160f8caf4847b0739042e146862303361ff405b83d101e2088420a85672a0225cc4ba88cf06ba)))) (q (q (ReplayFast.packedGroup 6 0x28401b404d85c216ec0e286230e4a12e420740338342013423e81c5012500aead786e310a6214406e884700e209b4391802b0b7607149ac80fd06ca026c019941e80e3214c42880dd00e20b9c08b40718c2e20040d08071001a1a74002407197ca041c9ac8853108e16ec40a885101ba02040e282bb06820284060941f0ebe108c02683530a1e106442181df00e202b60a883ce81574e0c00293830449027605081c510020bfc088843726b2017c15481a1102a0a2c423861701020134af985070bee024e315801b001901ce176954e80a7014c0a4813b0aea577c96694390c0a15b42918001287e0694010813f14824cd2033c55f0ab5014e01f809300a633dc02e8067074a05244de86490a8202ac10a807319d21004048409380ce10341d28149007e0bfc04e811080cf00fc0338801081a0e940a4842100ba0bfc050808500fe08b41c092a506f60c4401084e5037e02dc9ac8617015a0f5ca1f87a480cf098401f8cf701260374258857300cd027617f8857045a1f5204bc0770a421b5203bc0032699014e8dc803e8093000c3f04045813602749b280b6807f229470d82a48073272c1a940358c16587c0fb84b3000900ae002840f0e221c24068402780065152009c15f02e9003e17c80a0800719fc3428003001e009c46c867f005600fc01a80390d9e003c34086850006009c08885610d061b44327864d088e5924123805f05e61d4c024800502e2113c009804510da3f64926933f1b92496a022c0b9008a0bec0be8f788093044402480b9008a0bec83c4045817201140d4814f0e4a41ca022d273064a46fa015c0390d9e003c3408003004e04442b0867f103a111c17c805f03360014024802a807f003c0018027088e003c34086830da2091c08a86cf004e1a04007867f103a00e40888561007e0be402f852d06c6031487b403f806a1b3c0078681000600e4013867f0da2193c3268447048e08bc02f82f3032e47ac3a9852d25ae0acc8764035801e009c01c8cc50d9e1a0400186830cfe1b4401a81fd025100d640e81110ac2568c015c44705f2049a013c02b0da200e400786850d0619fc340802725324b7c8df80352366226c988803f21e214b4298812925664b6c1238235247624f48f7403f807e48ec0228129256608d48f786a71229011629592db00b247bc11a80d7202100fe123822f025247bc295805925b5009e01c800f0d9e04442b0867f0d02206c013402b8da200e400780030d0a1a0c33f86810cd649e48c5925524e600d40159207048e08bc7f091d51b92497c296852b219e014c93a402ba316389444d8937005608d40848fe08057475401592750a5614c40cf4039830e003c3678110801f003c34086d10d061134436884880534e5cab44027803207dc002914f038a076c62986e71895006618a807700a21b9c10f400f801e1b44000800302e61a0c33f86810d9e037400c80270052211cb2a85f509a211341ec402985be0334078824723f5009e00186850cfe1b3c013860f13d9006600186850cfe1a0436786d10ae600644a08027807201e200cc6cf0da215cc30686cf0da215cc00780030d0619fc340815d09ba147c423858f0b2a08e42ba8019014206fc0e280b7023a003200cc03f084a037497c89ff2a7a4afc05994d7267e086c07b819d005201cc18d80c5006d005e0df80a0801f011433f8173001e005c00192630d021fd49614017804e1a04313867f001e05e436880030d0a1a0c2b080192a0a538c1fd803f002e4f0cae28195012e30f40764097848e046c2ba933e8033009c33f800f02f21b4400080030d0a1a0400c816101d90066013800f000619fc3408019084203b200cc561004e003c00186850d0619fc3688019002e10fc05c8247023614b41b340198d0219fc00786d100061a0c1e18097018e0064076c9a90d61031e001867f0d02193432887d90d61025e2ca801310da51f499f811a804f003c00186830cfe1a04367885d004e1ac200cc40d029208d41bd401785f2545a007c67f0d021b3c00780450322158400b82770c3a14142538853017200640a780c7048e025c27387f5208d031e2b08019029e02e434186810da21fd482e81091ef5025e1238235012d00661e283c10d061a0436786d10032091c11783010fea03b4296810c804f21b42c040198d9e1a0434280030ac2009c05c86830da21934085897d0032139c10a8217018e04fc28c401980320c947e581092421042e36786810d0a000c01383c107861b4411a8e5f06f626a404b84e7026a0c940d94097878a0f0404b4027878a0f041868247046a009c2738097812e0b2a013c8b50269005e3678859008a06442b08027000605cc34286830cfe1a042ca86bf034e005c1b181bf038a042c08e8004834f0be426c83630146017a0c8c045030f1a0c34081bc82c33d0428140458cfe1a04367804480cf017407b80b90a7e4102007c67f0d021b3c007804590ae162c42e400f800605cc34186810da2003c92480f10862064492b400f804e000c342867f0d9e18dc0228859007201142b0800302e61b3c35f84d9001e019c093c10b037e0d8a033c6d129c656bcb1f400f8ac20c34033810b29c606b478983630146071402f800503b21d7c00740678ac206fc27b40458ac2000c34286830cfe1a0436786d10c3a1414ad484a701720114033812702c2) (q (ReplayFast.packedGroup 6 0x2e6a7d800e816f03ac00740b3aae6003a056c451001d02ae106800e81531c5400740a78582003a052c571001d0286436800e813b58f40074097ac3e003a04acd95001d024ea98800e81232f7c007408fab02003a043d439001d02069ed800e80fb1894007407b8c4e003a03cc605001d01c642a800e80df214c007406d909a003a035c565001d01862b0800e80bf18e4007405d8c6e003a02ac635001d0136305800e8093182400740398c0e003a01bd407001d00d62ab800e806715a4007402ba7060d440079383006e00ac1d780350066012483d815280674e0c01b802b075e146401a803900661fa401b938302d64e1201cc00f270600dc01583af0a3200d401c840503422164314879d006657cc0a981011b6a4e22024c913030605bc7d4404598961b9c62840418f82003a01fd10f02c6450a01ac00f113e4e0c305803508a64f6a01ac00f113e4e0c01a87c126e100d60078543006900e601b9383007200fc9e280fb17c900fe36e800f270600ac1d7851909be001420281772b0a0d2c176879302a600fc89e92050eee0ba4099403f82a60a6c02a855305d244c201cc00f007e4e0c01b802b075e146426f840502ee010401c889f05da1c3c2b886ab0fb64b1419c857f0a0a3754a6680de80830d2c0a9879303cd00e6007849b0392159401c403f801e1f040079383006e00ac1d7851909be0014ac288010c16068401c803f0ee604e4014816d00f637347e8403f80724e0c1d78519000a200435681390916003c9c184050c1606849778033272e241a01cc00f080a376424840378082068c37f403382fe3e8a015c00f29c60294a828739001e4e0c23f8a091c1e14dc01585c3089500ae007860b034218942ba87690bed000e00186d4802f18bc0244015a67e001ca47400f807e003ca2c82ff002a02dc0e88033037e0664054859907e2005c15c804d0e9a1d0c29781ef26622584194851102ae27da00bc015016e16640df803f010e003c17f81d1006602ec12c801701020fdc12b83a903de0f2c30181230685005e00a8599007e003ca2c8427016e06fc05482ff03a200cc3aa852f002e277c4fb83a303de0f1c1e484472bca33a442486b50121005e09e83530c060cb200ac03f2b5e00cc0e280331c36003c01f82ff07f65204015834103da07bc0618038801f00fc01b95af007e00dc02e80b7002e00dc007803f043a00fc01b805d002a02e429f80b701761c6421480172089005605b803f006e017408880dd001e0e8c2108045108e06fc00a80a12bf20ae2022c03f006e017400b89d4801f044401b80b7001e0c640df822b037e0d4c01f8111108e06fc007803700ba0c6406e838d057607bc05087af038d00de01b8033800a00fc00682c50801005602e82bb03de0114079400f801e202403c8033006e018400a941300be108c095401580c200dc00a840f0066003c06e81191c3602da00ac037002a0186019800f01ba017403e80b7037e013408c82ba809b0ea402f8fdd07d100ce297804d05ea00dcad782f6801f01340888061016e00cc17a800f05e100ce01b808100660af2030c1bf0a3602040f7404d885e00fa01bc111006e170c42440378a1a07140ad93a5022201344239387034207bc1a080dd0c222cb426d965701360cec1b292f30a0e00da026c15b270e044442e802b10ad0106979808c80674ebc02e83468057003c01582ff04fe0442015c61707f6003c4048445084254c424a400f801e03f4007802b0c2e20041fd949b1e2600cc221801a80672f94083802b0c2e0fec789877b2936214c007885101ba020442388010b7600cc0e28341057657fc1a98843015900ce221800c801f214c42880dd006620540538081001e00dc01580bf108e56bc026400f90a6214406e8033102a029c170802b001e211c1fd93830e4602ac04a85a100d6018c2aa81c50b76170c39280b302d100ce0158d731e8e003c42980810c2e0fec411803327062f949ac81b508c6018c036824f10a6214406e884700560fec30b882300661c8c04080ab0b4215546b98be527063d1c0da80630ef61bec2f580410ae6375419c823a8083507c2dd872502c900ce428885300c21b8c01580dd108e185c1fd93591e2642d426e850f0a2a01bc031814d0d7e17ac9ca8849003616ec254941e801f00ac42888530c2e20041fd81a100be10f421b935929361dec154808f216a01bc031800f10463cb4145809d1ba203e40e483130e16151c04b400f801e00ac429843726b21dec02f82a9216a01b4031884729362f9421e808110a220040d080710082267c019825107025344a334071801e214c0e280aa801f214c007402b90a620040d0802b115601c405585c3012610dc5f29359050a052c19b409390a6214401580a7012603140408341108e03741548071015622ac0f685c3079e1c8c1b285550e4a0e5417080b324021cf491485ed01aa15cc5f28fc9047a04b42e340b3879e07b430b8801034223944d688070296149419a83530f9248b2049c853108e214406e802b014e01c4055872305c206840e281ed06ca1c942e18555079e024c85c90b30a4a26b2049c853108e020442880dd0056029c03880ab038a0d040f685c3079e18ac39183650aaa1c941ca86171002068421e8575219226248624071ab5e214c428802b014e03740408847006e031402640378682) (ReplayFast.packedGroup 6 0x3dc00d849b01b6039c01d812100c20992025c00d01d2020a021c49b007a00e4a3e806301b600ea01ec14101b2126c0128243015e06040064039805203340128140805f006407d4025821a035c035802f004900d6014844c80071ab400c8002805f03341d68193028e00b403e80790aea04044d7402d8bc200d4040402b806e00861d59315010a4c54091818f00ca006403c8093001245f401688590056015400080eb0aea15dc2bc8021005e16543dd820304d207941d8402f8be217b49da8538805b048c1fb83a9262a063c032808501d615d42bc8159035e46e2015c01900f2024c004917d0246023c05f83a9211a037c01e9314805301e404b402780f602ea011d1471b9a450200cc07901650056078870f1cbe126a009c095004e029a005c00b046e042477f400b9b6237346d240078026127c0098007001624d49504013800e002c0098015003240442be80a68033001c0058013002a523c021826a802b002c00380151fee400c1bf9008802b005425a8499254d005695d83992541002e00381310016001c08d400b800e002c070935b093e418a005c00702623fdc00586ab01f1002e03c8057014a16741cf4007800e002c22d812480171ab407c800700160844801400b8212001e0bc8029000e0054005803900f6018426e8095005a191c0138a00801700a400580159e923c1434181ea801700a40bc802b0a46002c06181790046264c296852b00ea005400c802e801700ac019802900164a42015c02b000e24d4944402b800e00a40bc802b0186012a015c007005200ac025c015005900be8d890e7259e47a4968911700b24c4c193402b89c614cc29a85df000e00a4243802b005b24d495d402b80f6017c341948f036e010c01780470f360c3c9a4878d01a5001e01481791fd240246db8683005611bc03c8007267e191c2918080805736dc0bc84dd01ba145c027402982f208dc7f48db7083a400c3f8900d004701ec29193b4803301ec291858880171ab4001400980120064038806f1336000c005802900560064038806f1336000ca7687190dc614b429582f91366173c0118e71005a01a4127825301ca0ccc21a8288805b00ac00c807100de1c644cd89b300da53b43ed80292bba1232014c02b003201c4037899b0e321b8c000810d00ba00a417c802280570064038806f133601b4a7687190012000c4d987db005616dc42484031b9a0452015c01900e20024037899b000603dc03694ed0e3226cc3ed86e305f2008c02e8055093600040328073050e116438993f50efe1df40c440198012047c00c8003024e266c05f8049026d006608f8009003200ac24d804b0e3213cc055802c809700240158019072e126c9ac80ab2c7e00b614a803b01b60362015c11f00320e5c02680090056097402d808e8057047c00c80090a5a14ac025848b1c36028401584f32c9600b2025c019034200040268055023e148c2fb8009009a02842bc8360803314f408f80090016017400c88150231006608f80090016006424d807f0e32012c039c05d00aa1b8c00081110a4e03b42fb404b823e002424d800b00ba015414387130d0e54d42ca818b022d006600c84890239006600c8009023e002c29585230a5a01cc38c899b10b200b424687b105da0a54147893b01320eac02594f1002101ce004811f01fe002a00cc009023e002c29585230a5a017402a800101a2021403f848d00ea0e0c72186591336327403985f70122205440c8595017a15e40c2818b02f60e0407a400b84ba03dc0438069091a266c02480808013264c344948b0252047c004806f087a10e44c68718801325bc08f94f301ca1a248db812b00aa04b438c899b10b21c4ca6a8019236e001c004896f29e60394ab4828701960394046800a825b25bc8db800729e603940948689102a031c72483a5001504ae08f8079011e02fc09b411f8f0a043200cc019018e1ec41ea83c729e2047ca244129a9e625bc18641278006266c40a805d023303b42c740ff902a017407694f481431c6440a80a1023903ee36f805081db15d408e40af81f603fa016c6e3004600b4676805d00aa0462016c02d000603b40578075049d03b602e80010dc6008c01487c4805b1b8c0118055053207fc016852301da04741688274805b1a2c4c98055050e1c4c19c802c823b11344244119826e520a08bcced0aea15dc2c28fb10289045608a859d0b3e451208ac6c92281044601182ed155d043603c808081f703ec218924a81f711c478780fa819b03440458085006e03342c681850021042e0b381cb037e2f7207fc0ff24b104060d282a681a3021c080808b00fe01f42ba80df030a04fc00093b7034a1adc06841018aea037c0c2870e81ff373492340f98066000a07bc0f9083a03da07cc0f90926084493e40f981f24a1a07ec0fd0862373488a40fda21e127488640fb893a491a07cc431253d03de24e8dcd24f5004604e80a10aea01f434a85c7027e000400880c6803301f400c40f380fa000c03b88ac81e315d406f401980f20d5a005c00b02b203fc075400f8032003a076c195001d013e027800e81d7153c00740df8e5e003a06ec155001d035ead4800e8193032400740d588fe003a068c273001d00be017800e808f011c00740cd88d6003a063c55d001d030e2a8800e8183239c00740bf8a16003a05dc1cd001d))) (q (ReplayFast.packedGroup 5 0x26086800d00120d2c035844c801301ac003800d000200240308005072e01441748167082607545c4854b00a600bc5c1838f002225444a9895912b6232c97f886f10e62764722838908662e443718b81076609dc026835c80130184003800d00022bc41cb8b8518aa01642a58067013e180403580530dbe30ec20c8009105620a42e9800b0022254c4ac88ff10de1e9c27c8c530dc61d6c007400b800e00040068af1071a002a008c053005a1fe43d48575018e004404e80470d2a0afc01c8032801700846154009800e00340008af1072e019c5c2805912e625dc97f886f0b66314c02480b90012003c0038001001a2bc402c839700ce2e144b992ff0b66314c02480b900120b5417080031832101c12f929505461acc005400f800e003400080590dbe2bc41cb89e70ede01a439284071832513412f82ed03fe022415189bf0169003601e8007805212ca001c00100be0b9c6044001800e010400383970342013c00086df0962071401e800500c2017406080630006489400d80c92582016c00a4007838a013c0df8007001a00d41a54007800e004c1f280250009001e00e8007004a015400240078dbe00040e5853d00a600dc5e48067082e001c31187c9105625dc4bc886f112e005c2c989e70dc6003c02292950f523a5c1c680e31779005e4128027006e0b5406d8089107a04bc01d4007839600dc03386df0056042c16a80e705ce02b49b787510856033c5ed80091e16005c373800704ca41b200ec1cb003a0b84032806d007e004c015403f804a001402b80ee80571b7c0e5853d0216024401b8bdb005600fa036c1cb003a0194170800d0a7a042c048803717b600fc01486df00573a841f7802b1779019606288250e4a09bc097806500d616d4006802680cb1b7c25880a2803b2b54012801c809f07140328025072e0142022c409080e033a009c06b016e013a001c0030025008e2c6802280330064022400f8032003a034c019021d019600c8112802f006400b40638032020a028c01900a1009e00c802680bf0064197405d80f602c202dc07b04cd016600c8c50803f00645c7401b80320c0200ac01910b1002e00c87b729d215d400a803901e6002c332401580f6007c00c80770d6e005400d404d825e013202bc06d01290156030808680230d24008404f803202a2026c039059d012e30181aa808700e40c6403d804a0352019c03d006601f44d48103020a11ba01fc39700cd00f603c939701490036012800c807701e43e240238072097200dc03d05aa126c021801b069621240e08025001a0ff43d682d701fa058c011849d086200fa00dc4a1007a03dc019804b007a) (q (ReplayFast.packedGroup 3 0x3a844f386bf0021003e0038001001a00145788397170a016460c82e1006e027c6258555001e314c1fa8ea113321afc36f845b002301ac7634005800e000400883970012001425281428023001c00081d5003e003c5c8801100262dfc17483e71d421b7c568808b0d7e1554274806b04ba116c4cc809b0c360bb43b54013800e00040ea801f001e2e4417483e700223a84630896d10e61b7c35f8ad119d200c43518995019e2e041c38b8300d6096c18580231cd5004600081d5006e2e22007c091001300040068009021a003c1cb806b00221f243e3834b00a630ec0ea8b8280230034000800f072e059a007c00701a9) (ReplayFast.packedGroup 2 0x6e001c0068001000a0164625855515e20e5c04f8009001e10ac5c280ad1ce61d4462987bf07ea00642d9899912c225ac22d88cb10e2012c0838043025e004416a8003269e02341048c3b06be0e1c976800a8023001c0068001000a0164004800f015a314c5788397170a16cc4b4886f07ea)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38420 : (runProg 6 (evenMask 217) (s38420,get4 s38420 0) p38420).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1.H2 := by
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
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
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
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
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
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
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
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
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [24, 12] (by decide))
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
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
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
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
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
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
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
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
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
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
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
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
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
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [14, 35] [16] 0 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4233 := (m.poolC true [14, 47] [16] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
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
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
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
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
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
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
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
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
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
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 53] [12] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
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
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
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
  have Z6485 := (m.poolC false [23, 58] [12] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6525 := (m.poolC false [27, 58] [12] 0 0 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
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
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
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
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [57, 58] [12] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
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
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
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
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 54, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h8 h16 h44 h60 h64 h72 h79 h80 h84 h103 h106 h108 h124
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s38420 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u109 (R u93 Z3141 93) 109),Z6857,(R u1 Z3 1)⟩,⟨(R u84 Z922 84),(R Z4231 u79 79),Z7639,(R u84 Z922 84)⟩,⟨(R u93 Z1532 93),Z5186,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 Z2338 45),Z6102,(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨Z176,Z3399,Z7050,Z176⟩,⟨Z1119,Z4520,Z7738,Z1119⟩,⟨(R u103 Z1798 103),Z5419,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u113 Z2550 113),Z6390,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3674,Z7207,(R u65 Z446 65)⟩,⟨(R Z1251 u72 72),Z4952,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨Z1954,Z5599,Z1954,Z1954⟩,⟨Z2772,Z6548,Z2772,Z2772⟩⟩,⟨⟨(R u44 (R u16 Z584 16) 44),(R Z4055 u79 79),Z7516,(R u44 (R u16 Z584 16) 44)⟩,⟨Z1410,(R Z5060 u79 79),Z1410,Z1410⟩,⟨(R u106 Z2170 106),Z5864,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨Z2877,Z6734,Z2877,Z2877⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3208,Z6895,(R u65 Z34 65)⟩,⟨Z988,Z4328,Z7658,Z988⟩,⟨(R u93 Z1580 93),(R Z5230 u79 79),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u45 Z2395 45),Z6154,(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨(R u8 Z263 8),Z3495,(R Z7094 u64 64),(R u8 Z263 8)⟩,⟨Z1144,Z4586,Z7771,Z1144⟩,⟨(R u44 Z1827 44),Z5452,(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R u49 Z2588 49),Z6434,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u106 Z500 106),Z3773,Z7308,(R u106 Z500 106)⟩,⟨Z1316,Z4974,Z1316,Z1316⟩,⟨Z1976,Z5657,Z1976,Z1976⟩,⟨Z2792,Z6584,Z2792,Z2792⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4103,Z7537,(R u109 (R u93 Z654 93) 109)⟩,⟨(R u84 Z1444 84),Z5096,(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u44 Z2199 44),Z5986,(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨(R u113 Z2933 113),Z6766,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3263,Z6974,(R u65 Z67 65)⟩,⟨(R u84 Z1031 84),Z4384,Z7685,(R u84 Z1031 84)⟩,⟨Z1654,(R Z5253 u79 79),Z1654,Z1654⟩,⟨(R (R Z2486 u80 80) u108 108),Z6214,(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩⟩,⟨⟨(R u8 Z303 8),Z3546,Z7118,(R u8 Z303 8)⟩,⟨Z1182,Z4702,(R Z7807 u64 64),Z1182⟩,⟨Z1850,Z5497,Z1850,Z1850⟩,⟨(R u60 Z2633 60),Z6472,(R u60 Z2633 60),(R u60 Z2633 60)⟩⟩,⟨⟨Z541,Z3825,Z7353,Z541⟩,⟨Z1353,Z4998,Z1353,Z1353⟩,⟨(R u103 Z2025 103),Z5711,(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨Z2822,Z6622,Z2822,Z2822⟩⟩,⟨⟨(R u16 Z780 16),Z4142,Z7564,(R u16 Z780 16)⟩,⟨(R u93 Z1484 93),Z5118,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u44 Z2251 44),Z6022,(R u44 Z2251 44),(R u44 Z2251 44)⟩,⟨(R u60 Z3000 60),Z6819,(R u60 Z3000 60),(R u60 Z3000 60)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3317,Z7003,(R u1 Z104 1)⟩,⟨(R u93 Z1076 93),Z4462,Z7706,(R u93 Z1076 93)⟩,⟨Z1735,(R Z5276 u79 79),Z1735,Z1735⟩,⟨(R u113 Z2516 113),(R Z6292 u64 64),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u16 (R u8 Z364 8) 16),Z3615,Z7149,(R u16 (R u8 Z364 8) 16)⟩,⟨(R u8 Z1211 8),Z4916,(R Z7848 u64 64),(R u8 Z1211 8)⟩,⟨(R u109 Z1906 109),Z5537,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2731,Z6504,Z2731,Z2731⟩⟩,⟨⟨Z568,Z3873,Z7497,Z568⟩,⟨Z1385,Z5023,Z1385,Z1385⟩,⟨(R u103 Z2058 103),Z5748,(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨Z2850,(R Z6688 u64 64),Z2850,Z2850⟩⟩,⟨⟨(R u16 Z800 16),Z4183,(R Z7604 u64 64),(R u16 Z800 16)⟩,⟨Z1500,Z5151,Z1500,Z1500⟩,⟨(R u109 Z2316 109),Z6066,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R Z3050 u124 124),(R Z6838 u64 64),(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3158,Z6869,(R u65 Z20 65)⟩,⟨Z936,(R Z4236 u79 79),Z7643,Z936⟩,⟨(R u93 Z1536 93),(R Z5211 u79 79),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u109 Z2358 109),Z6120,(R u109 Z2358 109),(R u109 Z2358 109)⟩⟩,⟨⟨(R u84 Z183 84),Z3451,Z7057,(R u84 Z183 84)⟩,⟨Z1128,Z4536,Z7743,Z1128⟩,⟨(R u103 Z1809 103),Z5425,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u113 Z2554 113),Z6402,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z465,Z3689,(R Z7237 u64 64),Z465⟩,⟨(R u29 Z1261 29),Z4957,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z1962,Z5606,Z1962,Z1962⟩,⟨Z2776,Z6556,Z2776,Z2776⟩⟩,⟨⟨Z599,Z4070,Z7520,Z599⟩,⟨Z1414,(R Z5064 u79 79),Z1414,Z1414⟩,⟨(R u106 Z2180 106),Z5954,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨Z2882,Z6738,Z2882,Z2882⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z3233 u64 64),Z6914,(R u1 Z38 1)⟩,⟨(R u84 Z1019 84),Z4335,Z7663,(R u84 Z1019 84)⟩,⟨(R u93 Z1592 93),(R Z5235 u79 79),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u109 Z2411 109),(R Z6166 u64 64),(R u109 Z2411 109),(R u109 Z2411 109)⟩⟩,⟨⟨Z283,Z3501,Z7105,Z283⟩,⟨Z1148,Z4604,Z7784,Z1148⟩,⟨Z1831,Z5459,Z1831,Z1831⟩,⟨(R u113 Z2602 113),Z6444,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u106 Z504 106),Z3795,Z7312,(R u106 Z504 106)⟩,⟨Z1329,Z4979,Z1329,Z1329⟩,⟨(R u103 Z2008 103),Z5666,(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R Z2808 u39 39),Z6594,(R Z2808 u39 39),(R Z2808 u39 39)⟩⟩,⟨⟨(R u16 Z682 16),Z4114,Z7542,(R u16 Z682 16)⟩,⟨Z1451,Z5101,Z1451,Z1451⟩,⟨Z2231,Z5994,Z2231,Z2231⟩,⟨Z2946,(R Z6778 u64 64),Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3298,Z6980,(R u65 Z71 65)⟩,⟨(R u84 Z1035 84),Z4408,Z7689,(R u84 Z1035 84)⟩,⟨(R Z1658 u80 80),(R Z5258 u79 79),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u49 Z2494 49),Z6246,(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨(R u103 Z345 103),Z3566,Z7124,(R u103 Z345 103)⟩,⟨Z1195,Z4715,Z7812,Z1195⟩,⟨Z1857,Z5508,Z1857,Z1857⟩,⟨Z2660,Z6480,Z2660,Z2660⟩⟩,⟨⟨Z548,Z3830,Z7367,Z548⟩,⟨Z1357,Z5003,Z1357,Z1357⟩,⟨(R u103 Z2029 103),Z5716,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u103 Z2829 103),Z6656,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R u16 Z784 16),Z4150,Z7569,(R u16 Z784 16)⟩,⟨(R u93 Z1488 93),Z5127,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u60 (R u44 Z2262 44) 60),Z6030,(R u60 (R u44 Z2262 44) 60),(R u60 (R u44 Z2262 44) 60)⟩,⟨(R u60 Z3006 60),Z6825,(R u60 Z3006 60),(R u60 Z3006 60)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3325,Z7012,(R u65 Z118 65)⟩,⟨(R u93 Z1088 93),Z4476,(R Z7711 u64 64),(R u93 Z1088 93)⟩,⟨(R u106 Z1755 106),(R Z5283 u79 79),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u113 Z2521 113),Z6356,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u16 (R u8 Z368 8) 16),Z3633,Z7160,(R u16 (R u8 Z368 8) 16)⟩,⟨(R u8 Z1221 8),(R Z4922 u79 79),(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨Z1924,Z5546,Z1924,Z1924⟩,⟨Z2749,Z6520,Z2749,Z2749⟩⟩,⟨⟨(R u44 (R u16 Z572 16) 44),Z3877,Z7501,(R u44 (R u16 Z572 16) 44)⟩,⟨Z1392,Z5042,Z1392,Z1392⟩,⟨(R u103 Z2064 103),Z5779,(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨Z2859,Z6704,Z2859,Z2859⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4196 u79 79),Z7618,(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1504 29),Z5156,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2320 109),Z6078,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u60 Z3056 60),Z6843,(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z3182 u64 64),(R Z6877 u64 64),(R u65 Z24 65)⟩,⟨(R Z959 u20 20),(R Z4247 u79 79),Z7649,(R Z959 u20 20)⟩,⟨(R u29 Z1556 29),(R Z5217 u79 79),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 (R u106 Z2362 106) 109),Z6130,(R u109 (R u106 Z2362 106) 109),(R u109 (R u106 Z2362 106) 109)⟩⟩,⟨⟨(R u65 Z226 65),Z3460,Z7084,(R u65 Z226 65)⟩,⟨Z1135,Z4547,Z7754,Z1135⟩,⟨Z1819,Z5432,Z1819,Z1819⟩,⟨(R u113 Z2558 113),Z6412,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z488,Z3729,Z7254,Z488⟩,⟨(R u93 Z1292 93),Z4964,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1967,Z5613,Z1967,Z1967⟩,⟨Z2780,Z6564,Z2780,Z2780⟩⟩,⟨⟨(R Z615 u108 108),Z4082,Z7526,(R Z615 u108 108)⟩,⟨(R u60 Z1423 60),(R Z5071 u79 79),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R (R u106 Z2184 106) u108 108),Z5962,(R (R u106 Z2184 106) u108 108),(R (R u106 Z2184 106) u108 108)⟩,⟨Z2889,Z6744,Z2889,Z2889⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3242,Z6950,(R u1 Z43 1)⟩,⟨(R u84 Z1023 84),Z4355,Z7673,(R u84 Z1023 84)⟩,⟨(R u16 Z1623 16),(R Z5241 u79 79),(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨Z2435,Z6184,Z2435,Z2435⟩⟩,⟨⟨Z293,Z3527,Z7109,Z293⟩,⟨Z1161,Z4614,Z7789,Z1161⟩,⟨(R u44 Z1835 44),Z5467,(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨(R u113 Z2612 113),Z6452,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z518,Z3811,Z7332,Z518⟩,⟨Z1337,Z4986,Z1337,Z1337⟩,⟨(R u103 Z2013 103),Z5678,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R Z2813 u39 39),Z6606,(R Z2813 u39 39),(R Z2813 u39 39)⟩⟩,⟨⟨(R Z719 u80 80),(R Z4122 u79 79),Z7552,(R Z719 u80 80)⟩,⟨(R u29 Z1468 29),Z5106,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R Z2236 u108 108),Z6006,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u60 Z2961 60),Z6798,(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3305,Z6987,(R u1 Z90 1)⟩,⟨(R u84 Z1039 84),Z4426,Z7694,(R u84 Z1039 84)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5264 u79 79),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2508 113),Z6260,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u8 Z356 8),Z3585,Z7128,(R u8 Z356 8)⟩,⟨Z1199,(R Z4904 u79 79),Z7834,Z1199⟩,⟨(R Z1866 u108 108),Z5520,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u84 Z2670 84),Z6486,(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨(R Z560 u79 79),Z3858,Z7386,(R Z560 u79 79)⟩,⟨Z1369,Z5010,Z1369,Z1369⟩,⟨Z2044,Z5723,Z2044,Z2044⟩,⟨(R u103 Z2833 103),Z6668,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨(R u16 (R u8 Z788 8) 16),Z4156,Z7576,(R u16 (R u8 Z788 8) 16)⟩,⟨(R u93 Z1492 93),Z5138,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2301 45),Z6050,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3041,Z6829,Z3041,Z3041⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3337,Z7025,(R u65 Z128 65)⟩,⟨Z1102,Z4506,Z7725,Z1102⟩,⟨Z1765,(R Z5301 u79 79),Z1765,Z1765⟩,⟨(R u49 Z2526 49),Z6370,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u8 Z372 8),Z3642,(R Z7166 u64 64),(R u8 Z372 8)⟩,⟨Z1231,(R Z4926 u79 79),Z1231,Z1231⟩,⟨Z1943,Z5575,Z1943,Z1943⟩,⟨Z2757,Z6526,Z2757,Z2757⟩⟩,⟨⟨(R u16 Z576 16),Z3881,Z7506,(R u16 Z576 16)⟩,⟨Z1396,Z5047,Z1396,Z1396⟩,⟨Z2073,Z5807,Z2073,Z2073⟩,⟨(R Z2866 u64 64),Z6713,(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨Z883,(R Z4210 u79 79),(R Z7629 u64 64),Z883⟩,⟨(R u29 Z1508 29),Z5163,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2324 109),Z6084,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u60 (R u44 Z3066 44) 60),(R Z6847 u64 64),(R u60 (R u44 Z3066 44) 60),(R u60 (R u44 Z3066 44) 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3199,Z6889,(R u65 Z28 65)⟩,⟨(R u84 Z969 84),Z4318,Z7654,(R u84 Z969 84)⟩,⟨(R u29 Z1566 29),(R Z5224 u79 79),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨Z2382,Z6140,Z2382,Z2382⟩⟩,⟨⟨Z244,Z3470,Z7089,Z244⟩,⟨Z1140,Z4570,(R Z7762 u64 64),Z1140⟩,⟨(R u44 Z1823 44),Z5439,(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨(R u49 Z2578 49),Z6420,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z496,Z3756,Z7284,Z496⟩,⟨Z1307,Z4968,Z1307,Z1307⟩,⟨Z1971,Z5639,Z1971,Z1971⟩,⟨Z2784,Z6572,Z2784,Z2784⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4088,Z7531,(R u45 (R u29 Z628 29) 45)⟩,⟨(R Z1434 u20 20),Z5090,(R Z1434 u20 20),(R Z1434 u20 20)⟩,⟨(R (R u106 Z2188 106) u108 108),Z5978,(R (R u106 Z2188 106) u108 108),(R (R u106 Z2188 106) u108 108)⟩,⟨Z2916,Z6748,Z2916,Z2916⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3258,Z6966,(R u65 Z63 65)⟩,⟨(R u84 Z1027 84),Z4366,Z7680,(R u84 Z1027 84)⟩,⟨Z1645,(R Z5246 u79 79),Z1645,Z1645⟩,⟨(R Z2482 u108 108),Z6196,(R Z2482 u108 108),(R Z2482 u108 108)⟩⟩,⟨⟨(R Z297 u72 72),Z3536,Z7114,(R Z297 u72 72)⟩,⟨Z1171,Z4687,(R Z7795 u64 64),Z1171⟩,⟨Z1841,Z5475,Z1841,Z1841⟩,⟨(R u113 Z2616 113),Z6460,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z531,Z3820,Z7344,Z531⟩,⟨Z1345,Z4991,Z1345,Z1345⟩,⟨(R u103 Z2021 103),Z5700,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2818,Z6614,Z2818,Z2818⟩⟩,⟨⟨(R u16 Z729 16),Z4132,(R Z7556 u64 64),(R u16 Z729 16)⟩,⟨(R u29 Z1474 29),Z5113,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R Z2240 u108 108),Z6014,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u106 Z2991 106),Z6807,(R u106 Z2991 106),(R u106 Z2991 106)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z3312 u124 124),Z6993,(R u1 Z100 1)⟩,⟨(R u29 Z1044 29),Z4450,Z7699,(R u29 Z1044 29)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5271 u79 79),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2512 113),Z6276,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u8 Z360 8),Z3595,(R Z7136 u64 64),(R u8 Z360 8)⟩,⟨(R u8 Z1204 8),Z4910,Z7844,(R u8 Z1204 8)⟩,⟨(R Z1870 u108 108),Z5527,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u113 Z2708 113),Z6494,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z564 u79 79),Z3862,Z7490,(R Z564 u79 79)⟩,⟨Z1380,Z5016,Z1380,Z1380⟩,⟨(R u8 Z2049 8),Z5742,(R u8 Z2049 8),(R u8 Z2049 8)⟩,⟨Z2843,Z6678,Z2843,Z2843⟩⟩,⟨⟨(R u16 Z793 16),Z4172,Z7589,(R u16 Z793 16)⟩,⟨(R u93 Z1496 93),Z5144,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2312 45),Z6058,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R Z3046 u124 124),Z6834,(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩⟩,⟨⟨⟨(R u8 Z154 8),Z3355,(R Z7030 u64 64),(R u8 Z154 8)⟩,⟨Z1114,Z4514,(R Z7731 u64 64),Z1114⟩,⟨Z1789,(R Z5306 u79 79),Z1789,Z1789⟩,⟨(R u49 Z2530 49),Z6382,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u1 Z408 1),Z3651,Z7202,(R u1 Z408 1)⟩,⟨(R u84 Z1238 84),(R Z4932 u79 79),(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨Z1948,Z5587,Z1948,Z1948⟩,⟨Z2768,Z6536,Z2768,Z2768⟩⟩,⟨⟨(R u44 Z580 44),Z3885,Z7510,(R u44 Z580 44)⟩,⟨Z1406,Z5053,Z1406,Z1406⟩,⟨(R u109 (R u106 Z2116 106) 109),Z5855,(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,⟨Z2871,Z6726,Z2871,Z2871⟩⟩,⟨⟨(R Z906 u20 20),(R Z4214 u79 79),Z7634,(R Z906 u20 20)⟩,⟨(R u93 Z1528 93),Z5181,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨Z2329,Z6094,Z2329,Z2329⟩,⟨(R (R u60 Z3074 60) u64 64),Z6852,(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u109 (R u93 Z3147 93) 109),Z6858,(R u1 Z5 1)⟩,⟨(R u84 Z923 84),(R Z4233 u79 79),Z7640,(R u84 Z923 84)⟩,⟨(R u93 Z1533 93),Z5188,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 Z2339 45),Z6108,(R u45 Z2339 45),(R u45 Z2339 45)⟩⟩,⟨⟨(R u84 Z177 84),Z3413,Z7054,(R u84 Z177 84)⟩,⟨Z1121,Z4531,Z7739,Z1121⟩,⟨Z1799,Z5420,Z1799,Z1799⟩,⟨(R u113 Z2551 113),Z6392,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u65 Z447 65),Z3675,(R Z7214 u64 64),(R u65 Z447 65)⟩,⟨Z1254,Z4953,Z1254,Z1254⟩,⟨Z1956,Z5602,Z1956,Z1956⟩,⟨Z2773,Z6550,Z2773,Z2773⟩⟩,⟨⟨(R u44 Z585 44),(R Z4056 u79 79),Z7517,(R u44 Z585 44)⟩,⟨Z1411,(R Z5061 u79 79),Z1411,Z1411⟩,⟨(R u106 Z2171 106),Z5868,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z2878,Z6735,Z2878,Z2878⟩⟩⟩,⟨⟨⟨Z35,Z3209,Z6896,Z35⟩,⟨(R u84 Z1016 84),Z4330,(R Z7659 u64 64),(R u84 Z1016 84)⟩,⟨(R u93 Z1581 93),(R Z5231 u79 79),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u45 Z2398 45),Z6156,(R u45 Z2398 45),(R u45 Z2398 45)⟩⟩,⟨⟨Z267,Z3496,Z7095,Z267⟩,⟨Z1145,Z4587,Z7772,Z1145⟩,⟨Z1828,Z5454,Z1828,Z1828⟩,⟨(R u49 Z2589 49),Z6436,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u106 Z501 106),Z3774,Z7309,(R u106 Z501 106)⟩,⟨Z1321,Z4975,Z1321,Z1321⟩,⟨(R u103 Z2004 103),Z5658,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨Z2794,Z6586,Z2794,Z2794⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4104,(R Z7538 u64 64),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1445,Z5097,Z1445,Z1445⟩,⟨Z2209,Z5988,Z2209,Z2209⟩,⟨(R u113 Z2934 113),Z6768,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3292,Z6976,(R u65 Z68 65)⟩,⟨(R u84 Z1032 84),Z4388,(R Z7686 u64 64),(R u84 Z1032 84)⟩,⟨(R Z1655 u80 80),(R Z5254 u79 79),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R (R Z2487 u80 80) u108 108),Z6218,(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩⟩,⟨⟨(R u8 Z306 8),Z3547,Z7119,(R u8 Z306 8)⟩,⟨Z1183,Z4704,Z7809,Z1183⟩,⟨Z1851,Z5499,Z1851,Z1851⟩,⟨(R u60 Z2639 60),Z6474,(R u60 Z2639 60),(R u60 Z2639 60)⟩⟩,⟨⟨Z542,Z3826,Z7356,Z542⟩,⟨Z1354,Z5000,Z1354,Z1354⟩,⟨(R u103 Z2026 103),Z5712,(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R u103 Z2823 103),Z6624,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨(R u16 Z781 16),Z4146,(R Z7565 u64 64),(R u16 Z781 16)⟩,⟨(R u93 Z1485 93),Z5121,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u60 (R u44 Z2252 44) 60),Z6024,(R u60 (R u44 Z2252 44) 60),(R u60 (R u44 Z2252 44) 60)⟩,⟨(R u60 Z3003 60),Z6820,(R u60 Z3003 60),(R u60 Z3003 60)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3318,Z7004,(R u65 Z115 65)⟩,⟨(R u93 Z1077 93),Z4466,Z7707,(R u93 Z1077 93)⟩,⟨(R Z1736 u42 42),(R Z5279 u79 79),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u113 Z2517 113),Z6350,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u8 Z365 8),Z3619,Z7150,(R u8 Z365 8)⟩,⟨(R u8 Z1215 8),Z4917,Z7849,(R u8 Z1215 8)⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5538,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2734,Z6512,Z2734,Z2734⟩⟩,⟨⟨(R u44 Z569 44),Z3874,Z7498,(R u44 Z569 44)⟩,⟨Z1388,Z5024,Z1388,Z1388⟩,⟨(R u103 Z2059 103),Z5755,(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨Z2852,Z6696,Z2852,Z2852⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4186,Z7608,(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1501 29),Z5152,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2317 109),Z6068,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3051,Z6839,Z3051,Z3051⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3179 u64 64),(R Z6873 u64 64),(R u65 Z21 65)⟩,⟨Z953,(R Z4238 u79 79),Z7644,Z953⟩,⟨Z1553,(R Z5212 u79 79),Z1553,Z1553⟩,⟨(R u109 Z2359 109),Z6122,(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨(R u84 Z187 84),Z3452,Z7066,(R u84 Z187 84)⟩,⟨Z1131,Z4538,Z7744,Z1131⟩,⟨(R u103 Z1810 103),Z5426,(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R u113 Z2555 113),Z6404,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z471,Z3691,Z7243,Z471⟩,⟨(R u93 Z1281 93),Z4960,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1963,Z5607,Z1963,Z1963⟩,⟨Z2777,Z6558,Z2777,Z2777⟩⟩,⟨⟨Z605,Z4074,(R Z7521 u64 64),Z605⟩,⟨Z1416,(R Z5067 u79 79),Z1416,Z1416⟩,⟨(R u106 Z2181 106),Z5956,(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨Z2883,Z6739,Z2883,Z2883⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z3234 u64 64),Z6924,(R u1 Z39 1)⟩,⟨(R u84 Z1020 84),Z4336,Z7664,(R u84 Z1020 84)⟩,⟨(R u93 Z1594 93),(R Z5236 u79 79),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R Z6168 u64 64),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩⟩,⟨⟨Z290,Z3503,(R Z7106 u64 64),Z290⟩,⟨Z1154,Z4606,Z7785,Z1154⟩,⟨(R u44 Z1832 44),Z5460,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R u113 Z2603 113),(R Z6448 u64 64),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u106 Z505 106),Z3799,Z7314,(R u106 Z505 106)⟩,⟨Z1330,Z4980,Z1330,Z1330⟩,⟨(R u103 Z2009 103),Z5667,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨Z2809,Z6596,Z2809,Z2809⟩⟩,⟨⟨Z696,Z4115,Z7543,Z696⟩,⟨(R u84 Z1453 84),Z5102,(R u84 Z1453 84),(R u84 Z1453 84)⟩,⟨Z2232,Z5996,Z2232,Z2232⟩,⟨(R u60 Z2947 60),Z6794,(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩⟩,⟨⟨⟨Z87,Z3299,(R Z6981 u64 64),Z87⟩,⟨(R u84 Z1036 84),Z4414,Z7691,(R u84 Z1036 84)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5259 u79 79),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2505 49),Z6248,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R (R Z347 u72 72) u79 79),Z3572,Z7125,(R (R Z347 u72 72) u79 79)⟩,⟨Z1196,Z4718,Z7815,Z1196⟩,⟨Z1860,Z5510,Z1860,Z1860⟩,⟨(R u84 Z2661 84),Z6482,(R u84 Z2661 84),(R u84 Z2661 84)⟩⟩,⟨⟨Z554,Z3833,Z7373,Z554⟩,⟨Z1359,Z5006,Z1359,Z1359⟩,⟨Z2030,Z5719,Z2030,Z2030⟩,⟨(R u103 Z2830 103),Z6660,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨(R u16 (R u8 Z785 8) 16),Z4151,Z7570,(R u16 (R u8 Z785 8) 16)⟩,⟨(R u93 Z1489 93),Z5128,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u44 (R Z2264 u42 42) 44),Z6034,(R u44 (R Z2264 u42 42) 44),(R u44 (R Z2264 u42 42) 44)⟩,⟨(R u60 Z3009 60),Z6826,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3328,Z7013,(R u65 Z125 65)⟩,⟨Z1091,Z4492,Z7720,Z1091⟩,⟨(R u106 Z1756 106),(R Z5284 u79 79),(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨Z2522,Z6362,Z2522,Z2522⟩⟩,⟨⟨(R u8 Z369 8),Z3635,Z7161,(R u8 Z369 8)⟩,⟨(R Z1223 u20 20),(R Z4923 u79 79),(R Z1223 u20 20),(R Z1223 u20 20)⟩,⟨Z1936,Z5550,Z1936,Z1936⟩,⟨Z2750,Z6522,Z2750,Z2750⟩⟩,⟨⟨Z573,Z3878,Z7502,Z573⟩,⟨Z1393,Z5043,Z1393,Z1393⟩,⟨Z2067,Z5781,Z2067,Z2067⟩,⟨(R Z2862 u64 64),(R Z6708 u64 64),(R Z2862 u64 64),(R Z2862 u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4198 u79 79),Z7624,(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1505 29),Z5159,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2321 109),Z6080,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u60 (R u44 Z3060 44) 60),Z6844,(R u60 (R u44 Z3060 44) 60),(R u60 (R u44 Z3060 44) 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3183,(R Z6882 u64 64),(R u65 Z25 65)⟩,⟨(R Z960 u20 20),(R Z4250 u79 79),Z7650,(R Z960 u20 20)⟩,⟨(R u29 Z1557 29),(R Z5218 u79 79),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u109 Z2363 109),Z6132,(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨(R u65 Z227 65),Z3462,Z7085,(R u65 Z227 65)⟩,⟨Z1136,Z4555,(R Z7758 u64 64),Z1136⟩,⟨(R u44 Z1820 44),Z5433,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨Z2575,Z6414,Z2575,Z2575⟩⟩,⟨⟨(R u106 Z489 106),Z3733,Z7257,(R u106 Z489 106)⟩,⟨(R u93 Z1293 93),Z4965,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1968,Z5619,Z1968,Z1968⟩,⟨Z2781,(R Z6566 u64 64),Z2781,Z2781⟩⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z4083,Z7528,(R (R Z616 u80 80) u108 108)⟩,⟨(R u60 Z1426 60),(R Z5072 u79 79),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R (R u106 Z2185 106) u108 108),Z5966,(R (R u106 Z2185 106) u108 108),(R (R u106 Z2185 106) u108 108)⟩,⟨Z2891,Z6745,Z2891,Z2891⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3243,Z6951,(R u1 Z44 1)⟩,⟨(R u84 Z1024 84),Z4356,Z7675,(R u84 Z1024 84)⟩,⟨(R Z1628 u64 64),(R Z5242 u79 79),(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u44 (R u16 Z2453 16) 44),Z6186,(R u44 (R u16 Z2453 16) 44),(R u44 (R u16 Z2453 16) 44)⟩⟩,⟨⟨(R Z294 u72 72),Z3528,Z7110,(R Z294 u72 72)⟩,⟨Z1167,Z4615,(R Z7790 u64 64),Z1167⟩,⟨(R u44 Z1836 44),Z5468,(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨(R u113 Z2613 113),Z6454,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z519,Z3813,Z7333,Z519⟩,⟨Z1341,Z4987,Z1341,Z1341⟩,⟨(R u103 Z2015 103),Z5693,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨Z2815,Z6608,Z2815,Z2815⟩⟩,⟨⟨(R Z720 u80 80),(R Z4123 u79 79),Z7553,(R Z720 u80 80)⟩,⟨(R u29 Z1469 29),Z5109,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R Z2237 u108 108),Z6008,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u106 Z2978 106),Z6803,(R u106 Z2978 106),(R u106 Z2978 106)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3306,Z6990,(R u1 Z91 1)⟩,⟨(R u84 Z1040 84),Z4427,Z7695,(R u84 Z1040 84)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5266 u79 79),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2509 113),Z6264,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u8 Z357 8),Z3589,Z7129,(R u8 Z357 8)⟩,⟨Z1200,Z4906,Z7835,Z1200⟩,⟨Z1867,Z5521,Z1867,Z1867⟩,⟨(R u84 Z2673 84),Z6488,(R u84 Z2673 84),(R u84 Z2673 84)⟩⟩,⟨⟨(R Z561 u79 79),Z3859,Z7390,(R Z561 u79 79)⟩,⟨Z1370,Z5011,Z1370,Z1370⟩,⟨(R u8 Z2045 8),Z5738,(R u8 Z2045 8),(R u8 Z2045 8)⟩,⟨Z2835,(R Z6672 u64 64),Z2835,Z2835⟩⟩,⟨⟨(R u16 Z790 16),Z4167,(R Z7577 u64 64),(R u16 Z790 16)⟩,⟨(R u93 Z1493 93),Z5139,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2303 45),Z6052,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3043,Z6830,Z3043,Z3043⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3339,Z7027,(R u65 Z129 65)⟩,⟨Z1107,Z4510,(R Z7726 u64 64),Z1107⟩,⟨(R Z1786 u39 39),(R Z5302 u79 79),(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u49 Z2527 49),Z6372,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u16 (R u8 Z373 8) 16),Z3644,(R Z7169 u64 64),(R u16 (R u8 Z373 8) 16)⟩,⟨(R u84 Z1232 84),(R Z4927 u79 79),(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨Z1945,Z5577,Z1945,Z1945⟩,⟨Z2762,Z6528,Z2762,Z2762⟩⟩,⟨⟨(R u16 Z577 16),Z3882,Z7507,(R u16 Z577 16)⟩,⟨Z1401,Z5049,Z1401,Z1401⟩,⟨(R Z2082 u72 72),Z5809,(R Z2082 u72 72),(R Z2082 u72 72)⟩,⟨Z2867,Z6719,Z2867,Z2867⟩⟩,⟨⟨Z900,(R Z4211 u79 79),Z7630,Z900⟩,⟨(R u29 Z1509 29),Z5164,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2325 109),Z6086,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u60 Z3067 60),Z6848,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3205,Z6890,(R u65 Z29 65)⟩,⟨(R u84 Z970 84),Z4319,Z7655,(R u84 Z970 84)⟩,⟨(R u29 Z1567 29),(R Z5225 u79 79),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u45 Z2385 45),Z6146,(R u45 Z2385 45),(R u45 Z2385 45)⟩⟩,⟨⟨Z247,Z3488,Z7091,Z247⟩,⟨Z1141,Z4574,(R Z7765 u64 64),Z1141⟩,⟨Z1824,Z5441,Z1824,Z1824⟩,⟨(R u49 Z2579 49),Z6428,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z497,Z3763,Z7285,Z497⟩,⟨Z1309,Z4969,Z1309,Z1309⟩,⟨Z1972,Z5643,Z1972,Z1972⟩,⟨Z2785,Z6578,Z2785,Z2785⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4099,Z7533,(R u45 (R u29 Z634 29) 45)⟩,⟨Z1440,Z5091,Z1440,Z1440⟩,⟨Z2189,Z5980,Z2189,Z2189⟩,⟨(R u113 Z2921 113),Z6753,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3259,Z6971,(R u65 Z64 65)⟩,⟨(R u84 Z1028 84),Z4370,(R Z7681 u64 64),(R u84 Z1028 84)⟩,⟨Z1647,(R Z5247 u79 79),Z1647,Z1647⟩,⟨(R (R Z2483 u80 80) u108 108),Z6198,(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩⟩,⟨⟨Z298,Z3538,Z7115,Z298⟩,⟨Z1172,Z4691,Z7803,Z1172⟩,⟨Z1845,Z5476,Z1845,Z1845⟩,⟨(R u113 Z2617 113),Z6462,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z534,Z3821,Z7347,Z534⟩,⟨Z1347,Z4992,Z1347,Z1347⟩,⟨(R u103 Z2022 103),Z5701,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u103 Z2819 103),Z6616,(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨Z750,Z4134,Z7558,Z750⟩,⟨(R u29 Z1477 29),Z5114,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2241,Z6016,Z2241,Z2241⟩,⟨(R u106 Z2992 106),Z6808,(R u106 Z2992 106),(R u106 Z2992 106)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z3313 u124 124),Z6995,(R u1 Z101 1)⟩,⟨(R u29 Z1051 29),Z4452,Z7700,(R u29 Z1051 29)⟩,⟨Z1712,(R Z5272 u79 79),Z1712,Z1712⟩,⟨(R u113 Z2513 113),Z6280,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u16 (R u8 Z361 8) 16),Z3596,Z7139,(R u16 (R u8 Z361 8) 16)⟩,⟨Z1205,Z4911,(R Z7845 u64 64),Z1205⟩,⟨Z1871,Z5531,Z1871,Z1871⟩,⟨(R u113 Z2713 113),Z6496,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z565,Z3864,Z7491,Z565⟩,⟨Z1382,Z5017,Z1382,Z1382⟩,⟨(R u8 Z2050 8),Z5743,(R u8 Z2050 8),(R u8 Z2050 8)⟩,⟨Z2844,Z6680,Z2844,Z2844⟩⟩,⟨⟨(R u16 (R u8 Z794 8) 16),Z4174,(R Z7596 u64 64),(R u16 (R u8 Z794 8) 16)⟩,⟨(R u93 Z1497 93),Z5146,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2313 109),Z6060,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R Z3047 u124 124),Z6835,(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩⟩,⟨⟨⟨(R u8 Z159 8),Z3357,Z7034,(R u8 Z159 8)⟩,⟨Z1116,Z4515,Z7733,Z1116⟩,⟨(R Z1791 u39 39),(R Z5308 u79 79),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u49 Z2531 49),Z6384,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u65 Z434 65),Z3654,Z7203,(R u65 Z434 65)⟩,⟨(R u84 Z1240 84),(R Z4933 u79 79),(R u84 Z1240 84),(R u84 Z1240 84)⟩,⟨Z1950,Z5592,Z1950,Z1950⟩,⟨Z2769,Z6538,Z2769,Z2769⟩⟩,⟨⟨(R u44 Z581 44),Z3886,(R Z7511 u64 64),(R u44 Z581 44)⟩,⟨Z1407,Z5056,Z1407,Z1407⟩,⟨(R u109 Z2121 109),Z5856,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2872,Z6728,Z2872,Z2872⟩⟩,⟨⟨(R Z907 u20 20),(R Z4215 u79 79),Z7635,(R Z907 u20 20)⟩,⟨(R u93 Z1529 93),Z5182,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u45 Z2331 45),Z6096,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6853,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R u109 (R u93 Z3150 93) 109),Z6859,(R u1 Z18 1)⟩,⟨(R u84 Z924 84),(R Z4234 u79 79),Z7641,(R u84 Z924 84)⟩,⟨(R u93 Z1534 93),(R Z5208 u79 79),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 (R u106 Z2356 106) 109),Z6114,(R u109 (R u106 Z2356 106) 109),(R u109 (R u106 Z2356 106) 109)⟩⟩,⟨⟨(R u84 Z181 84),Z3422,Z7055,(R u84 Z181 84)⟩,⟨Z1124,Z4534,(R Z7740 u64 64),Z1124⟩,⟨Z1800,Z5421,Z1800,Z1800⟩,⟨(R u113 Z2552 113),Z6396,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z455,Z3677,Z7233,Z455⟩,⟨(R u29 Z1255 29),Z4955,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1957,Z5603,Z1957,Z1957⟩,⟨Z2774,Z6552,Z2774,Z2774⟩⟩,⟨⟨Z593,Z4062,Z7518,Z593⟩,⟨Z1412,(R Z5062 u79 79),Z1412,Z1412⟩,⟨(R u106 Z2172 106),Z5871,(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨Z2880,Z6736,Z2880,Z2880⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3211,Z6899,(R u1 Z36 1)⟩,⟨(R u84 Z1017 84),Z4332,Z7661,(R u84 Z1017 84)⟩,⟨(R u93 Z1583 93),(R Z5233 u79 79),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u109 Z2409 109),Z6160,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨Z281,Z3498,Z7096,Z281⟩,⟨Z1146,Z4588,(R Z7775 u64 64),Z1146⟩,⟨(R u44 Z1829 44),Z5455,(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R u49 Z2590 49),Z6438,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z502,Z3793,Z7310,Z502⟩,⟨Z1322,Z4977,Z1322,Z1322⟩,⟨(R u103 Z2006 103),Z5659,(R u103 Z2006 103),(R u103 Z2006 103)⟩,⟨Z2796,Z6588,Z2796,Z2796⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4106,Z7540,(R u109 (R u93 Z664 93) 109)⟩,⟨(R u84 Z1447 84),Z5098,(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨Z2229,Z5990,Z2229,Z2229⟩,⟨(R u113 Z2939 113),Z6770,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3293,Z6977,(R u65 Z69 65)⟩,⟨(R u84 Z1033 84),Z4402,(R Z7687 u64 64),(R u84 Z1033 84)⟩,⟨(R Z1656 u80 80),(R Z5256 u79 79),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u49 Z2490 49),Z6228,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u8 Z308 8),Z3563,Z7120,(R u8 Z308 8)⟩,⟨Z1184,Z4706,Z7810,Z1184⟩,⟨Z1854,Z5501,Z1854,Z1854⟩,⟨(R u60 Z2645 60),Z6476,(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨Z546,Z3827,Z7360,Z546⟩,⟨Z1355,Z5001,Z1355,Z1355⟩,⟨(R u103 Z2027 103),Z5713,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R u103 Z2827 103),(R Z6628 u64 64),(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨(R u16 (R u8 Z782 8) 16),Z4147,Z7567,(R u16 (R u8 Z782 8) 16)⟩,⟨(R u93 Z1486 93),Z5122,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u60 (R u44 Z2259 44) 60),(R Z6026 u64 64),(R u60 (R u44 Z2259 44) 60),(R u60 (R u44 Z2259 44) 60)⟩,⟨(R u60 Z3004 60),Z6821,(R u60 Z3004 60),(R u60 Z3004 60)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3319,Z7010,(R u65 Z116 65)⟩,⟨(R u93 Z1082 93),Z4474,Z7709,(R u93 Z1082 93)⟩,⟨(R Z1737 u42 42),(R Z5280 u79 79),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u113 Z2518 113),Z6352,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u8 Z366 8),Z3620,(R Z7151 u64 64),(R u8 Z366 8)⟩,⟨Z1216,Z4919,(R Z7851 u64 64),Z1216⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5540,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2738,Z6514,Z2738,Z2738⟩⟩,⟨⟨(R u16 Z570 16),Z3875,Z7499,(R u16 Z570 16)⟩,⟨Z1390,Z5025,Z1390,Z1390⟩,⟨(R u103 Z2061 103),Z5774,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨Z2853,(R Z6700 u64 64),Z2853,Z2853⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4194 u79 79),Z7609,(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1502 29),Z5153,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2318 109),Z6070,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u60 Z3054 60),Z6840,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3180 u64 64),Z6875,(R u65 Z22 65)⟩,⟨(R Z957 u20 20),(R Z4239 u79 79),Z7646,(R Z957 u20 20)⟩,⟨(R u29 Z1554 29),(R Z5213 u79 79),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 (R u106 Z2360 106) 109),Z6124,(R u109 (R u106 Z2360 106) 109),(R u109 (R u106 Z2360 106) 109)⟩⟩,⟨⟨(R Z189 u72 72),Z3455,Z7082,(R Z189 u72 72)⟩,⟨Z1133,Z4539,Z7745,Z1133⟩,⟨Z1815,Z5427,Z1815,Z1815⟩,⟨(R u113 Z2556 113),Z6408,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R Z483 u42 42),Z3725,Z7248,(R Z483 u42 42)⟩,⟨(R u93 Z1286 93),Z4961,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1965,Z5608,Z1965,Z1965⟩,⟨Z2778,Z6560,Z2778,Z2778⟩⟩,⟨⟨(R (R Z613 u80 80) u108 108),Z4078,Z7522,(R (R Z613 u80 80) u108 108)⟩,⟨(R u60 Z1417 60),(R Z5068 u79 79),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u106 Z2182 106),Z5958,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨Z2884,Z6740,Z2884,Z2884⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z3235 u64 64),Z6947,(R u1 Z41 1)⟩,⟨(R u84 Z1021 84),Z4350,Z7665,(R u84 Z1021 84)⟩,⟨(R Z1604 u79 79),(R Z5237 u79 79),(R Z1604 u79 79),(R Z1604 u79 79)⟩,⟨(R u109 Z2420 109),Z6170,(R u109 Z2420 109),(R u109 Z2420 109)⟩⟩,⟨⟨Z291,Z3505,Z7107,Z291⟩,⟨Z1155,Z4607,(R Z7786 u64 64),Z1155⟩,⟨(R u44 Z1833 44),Z5462,(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R u113 Z2604 113),Z6450,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z506,Z3800,Z7320,Z506⟩,⟨Z1333,Z4981,Z1333,Z1333⟩,⟨(R u103 Z2010 103),Z5671,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R Z2810 u39 39),(R Z6598 u64 64),(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z714,Z4118,Z7544,Z714⟩,⟨(R u84 Z1456 84),Z5104,(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨Z2234,Z5998,Z2234,Z2234⟩,⟨(R u60 Z2950 60),Z6795,(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩⟩,⟨⟨⟨Z88,Z3300,Z6982,Z88⟩,⟨(R u84 Z1037 84),Z4418,Z7692,(R u84 Z1037 84)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5262 u79 79),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2506 113),Z6252,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u8 Z354 8),Z3574,Z7126,(R u8 Z354 8)⟩,⟨Z1197,Z4719,(R Z7816 u64 64),Z1197⟩,⟨Z1863,Z5512,Z1863,Z1863⟩,⟨(R u84 Z2664 84),Z6484,(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨Z558,Z3837,Z7374,Z558⟩,⟨Z1360,Z5007,Z1360,Z1360⟩,⟨Z2042,Z5720,Z2042,Z2042⟩,⟨Z2831,Z6664,Z2831,Z2831⟩⟩,⟨⟨(R u16 (R u8 Z786 8) 16),Z4154,Z7573,(R u16 (R u8 Z786 8) 16)⟩,⟨(R u93 Z1490 93),Z5132,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2297 45),Z6046,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3018,Z6827,Z3018,Z3018⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3333,Z7022,(R u65 Z126 65)⟩,⟨Z1095,Z4494,Z7721,Z1095⟩,⟨(R u106 Z1758 106),(R Z5298 u79 79),(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R u49 Z2523 49),Z6366,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u16 (R u8 Z370 8) 16),Z3639,Z7164,(R u16 (R u8 Z370 8) 16)⟩,⟨(R u84 Z1228 84),(R Z4924 u79 79),(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨Z1937,Z5554,Z1937,Z1937⟩,⟨Z2754,Z6524,Z2754,Z2754⟩⟩,⟨⟨(R u44 Z574 44),Z3879,Z7503,(R u44 Z574 44)⟩,⟨Z1394,Z5045,Z1394,Z1394⟩,⟨Z2068,Z5782,Z2068,Z2068⟩,⟨(R Z2864 u64 64),(R Z6710 u64 64),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4202 u79 79),Z7625,(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1506 29),Z5160,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2322 109),Z6081,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u60 Z3061 60),Z6845,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3195,(R Z6883 u64 64),(R u65 Z26 65)⟩,⟨(R u84 Z967 84),Z4314,(R Z7651 u64 64),(R u84 Z967 84)⟩,⟨(R u29 Z1564 29),(R Z5220 u79 79),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2364 109),Z6136,(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨(R u65 Z232 65),Z3463,Z7086,(R u65 Z232 65)⟩,⟨Z1137,Z4567,Z7760,Z1137⟩,⟨Z1821,Z5434,Z1821,Z1821⟩,⟨(R u49 Z2576 49),Z6416,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z491,Z3735,Z7259,Z491⟩,⟨(R u93 Z1299 93),Z4966,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z1969,Z5621,Z1969,Z1969⟩,⟨Z2782,(R Z6568 u64 64),Z2782,Z2782⟩⟩,⟨⟨(R (R Z617 u80 80) u108 108),Z4084,Z7529,(R (R Z617 u80 80) u108 108)⟩,⟨(R u60 Z1429 60),Z5088,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R (R u106 Z2186 106) u108 108),Z5974,(R (R u106 Z2186 106) u108 108),(R (R u106 Z2186 106) u108 108)⟩,⟨Z2892,Z6746,Z2892,Z2892⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3245,Z6956,(R u1 Z45 1)⟩,⟨(R u84 Z1025 84),Z4362,Z7676,(R u84 Z1025 84)⟩,⟨Z1639,(R Z5243 u79 79),Z1639,Z1639⟩,⟨Z2469,Z6192,Z2469,Z2469⟩⟩,⟨⟨(R Z295 u72 72),Z3530,Z7112,(R Z295 u72 72)⟩,⟨Z1169,Z4676,(R Z7793 u64 64),Z1169⟩,⟨Z1837,Z5469,Z1837,Z1837⟩,⟨(R u113 Z2614 113),Z6456,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z522,Z3816,Z7340,Z522⟩,⟨Z1342,Z4989,Z1342,Z1342⟩,⟨(R u103 Z2016 103),Z5694,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u103 Z2816 103),Z6610,(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨(R Z721 u80 80),(R Z4124 u79 79),Z7554,(R Z721 u80 80)⟩,⟨(R u29 Z1470 29),Z5110,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R Z2238 u108 108),Z6010,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u106 Z2982 106),(R Z6805 u64 64),(R u106 Z2982 106),(R u106 Z2982 106)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3310,(R Z6991 u64 64),(R u1 Z92 1)⟩,⟨(R u84 Z1041 84),Z4434,(R Z7696 u64 64),(R u84 Z1041 84)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5267 u79 79),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2510 113),Z6272,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u16 (R u8 Z358 8) 16),Z3591,Z7131,(R u16 (R u8 Z358 8) 16)⟩,⟨Z1201,Z4907,Z7840,Z1201⟩,⟨(R Z1868 u108 108),Z5522,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R Z2675 u124 124),(R Z6490 u64 64),(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨Z562,Z3860,Z7395,Z562⟩,⟨Z1374,Z5012,Z1374,Z1374⟩,⟨(R u8 Z2046 8),Z5739,(R u8 Z2046 8),(R u8 Z2046 8)⟩,⟨Z2840,Z6674,Z2840,Z2840⟩⟩,⟨⟨(R u16 (R u8 Z791 8) 16),Z4170,(R Z7587 u64 64),(R u16 (R u8 Z791 8) 16)⟩,⟨(R u93 Z1494 93),Z5142,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2305 45),Z6054,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3044,Z6831,Z3044,Z3044⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3351,Z7028,(R u65 Z130 65)⟩,⟨Z1108,Z4512,(R Z7729 u64 64),Z1108⟩,⟨(R Z1787 u39 39),(R Z5303 u79 79),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u49 Z2528 49),Z6378,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u8 Z376 8),Z3647,Z7170,(R u8 Z376 8)⟩,⟨(R u84 Z1234 84),(R Z4928 u79 79),(R u84 Z1234 84),(R u84 Z1234 84)⟩,⟨Z1946,Z5579,Z1946,Z1946⟩,⟨Z2763,(R Z6532 u64 64),Z2763,Z2763⟩⟩,⟨⟨(R u44 (R u16 Z578 16) 44),Z3883,Z7508,(R u44 (R u16 Z578 16) 44)⟩,⟨Z1402,Z5050,Z1402,Z1402⟩,⟨(R u109 (R u106 Z2110 106) 109),Z5813,(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,⟨Z2868,Z6720,Z2868,Z2868⟩⟩,⟨⟨Z901,(R Z4212 u79 79),(R Z7631 u64 64),Z901⟩,⟨(R u29 Z1510 29),Z5178,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 Z2326 109),Z6090,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u60 (R u44 Z3068 44) 60),Z6850,(R u60 (R u44 Z3068 44) 60),(R u60 (R u44 Z3068 44) 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3206,Z6891,(R u65 Z30 65)⟩,⟨Z979,Z4322,Z7656,Z979⟩,⟨(R u29 Z1568 29),(R Z5226 u79 79),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u45 Z2386 45),Z6148,(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨(R u8 Z261 8),Z3489,Z7092,(R u8 Z261 8)⟩,⟨Z1142,Z4575,(R Z7767 u64 64),Z1142⟩,⟨Z1825,Z5442,Z1825,Z1825⟩,⟨(R u49 Z2586 49),Z6430,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u106 Z498 106),Z3765,(R Z7291 u64 64),(R u106 Z498 106)⟩,⟨Z1310,Z4970,Z1310,Z1310⟩,⟨Z1974,Z5645,Z1974,Z1974⟩,⟨Z2786,Z6580,Z2786,Z2786⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z4101,Z7534,(R u45 (R u29 Z637 29) 45)⟩,⟨(R u84 Z1441 84),Z5092,(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u44 Z2197 44),Z5982,(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨(R u113 Z2927 113),Z6759,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3260,Z6972,(R u65 Z65 65)⟩,⟨(R u84 Z1029 84),Z4374,Z7683,(R u84 Z1029 84)⟩,⟨Z1650,(R Z5248 u79 79),Z1650,Z1650⟩,⟨(R (R Z2484 u80 80) u108 108),Z6202,(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩⟩,⟨⟨(R Z299 u72 72),Z3540,Z7116,(R Z299 u72 72)⟩,⟨Z1173,Z4694,Z7805,Z1173⟩,⟨Z1847,Z5480,Z1847,Z1847⟩,⟨Z2626,Z6464,Z2626,Z2626⟩⟩,⟨⟨Z536,Z3823,Z7351,Z536⟩,⟨Z1348,Z4996,Z1348,Z1348⟩,⟨(R u103 Z2023 103),Z5704,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨Z2820,Z6618,Z2820,Z2820⟩⟩,⟨⟨(R u16 Z778 16),Z4136,Z7559,(R u16 Z778 16)⟩,⟨(R u29 Z1478 29),Z5116,(R u29 Z1478 29),(R u29 Z1478 29)⟩,⟨(R u60 (R u44 Z2248 44) 60),Z6018,(R u60 (R u44 Z2248 44) 60),(R u60 (R u44 Z2248 44) 60)⟩,⟨(R Z2994 u124 124),Z6809,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z3315 u124 124),Z6998,(R u1 Z102 1)⟩,⟨(R u29 Z1056 29),Z4454,Z7703,(R u29 Z1056 29)⟩,⟨Z1725,(R Z5273 u79 79),Z1725,Z1725⟩,⟨(R u113 Z2514 113),Z6284,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u16 (R u8 Z362 8) 16),Z3613,Z7146,(R u16 (R u8 Z362 8) 16)⟩,⟨(R u8 Z1209 8),Z4912,Z7846,(R u8 Z1209 8)⟩,⟨(R u109 (R u103 Z1899 103) 109),Z5532,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u113 Z2714 113),Z6500,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u16 Z566 16),Z3866,Z7493,(R u16 Z566 16)⟩,⟨Z1383,Z5019,Z1383,Z1383⟩,⟨(R Z2051 u39 39),Z5745,(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨Z2846,Z6682,Z2846,Z2846⟩⟩,⟨⟨(R u16 (R u8 Z795 8) 16),Z4175,Z7597,(R u16 (R u8 Z795 8) 16)⟩,⟨(R u93 Z1498 93),Z5147,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2314 109),Z6062,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R Z3048 u124 124),Z6836,(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3359,Z7039,(R Z165 u20 20)⟩,⟨Z1117,Z4518,Z7735,Z1117⟩,⟨(R u103 Z1796 103),(R Z5312 u79 79),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u49 Z2532 49),Z6386,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u65 Z440 65),Z3671,Z7204,(R u65 Z440 65)⟩,⟨Z1242,(R Z4935 u79 79),Z1242,Z1242⟩,⟨Z1951,Z5593,Z1951,Z1951⟩,⟨Z2770,Z6540,Z2770,Z2770⟩⟩,⟨⟨(R u16 Z582 16),Z4050,Z7513,(R u16 Z582 16)⟩,⟨Z1408,(R Z5058 u79 79),Z1408,Z1408⟩,⟨(R u109 Z2122 109),Z5858,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2874,Z6729,Z2874,Z2874⟩⟩,⟨⟨(R u84 Z920 84),(R Z4219 u79 79),Z7637,(R u84 Z920 84)⟩,⟨(R u93 Z1530 93),Z5183,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u45 Z2332 45),(R Z6098 u64 64),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z6854,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R u109 (R u93 Z3151 93) 109),Z6861,(R u65 Z19 65)⟩,⟨Z934,(R Z4235 u79 79),(R Z7642 u64 64),Z934⟩,⟨(R u93 Z1535 93),(R Z5209 u79 79),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2357 109),Z6118,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z182,Z3427,Z7056,Z182⟩,⟨Z1125,Z4535,Z7742,Z1125⟩,⟨(R u103 Z1808 103),Z5422,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u113 Z2553 113),(R Z6400 u64 64),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z459,Z3679,Z7235,Z459⟩,⟨(R u29 Z1260 29),Z4956,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z1960,Z5604,Z1960,Z1960⟩,⟨Z2775,Z6554,Z2775,Z2775⟩⟩,⟨⟨Z594,Z4066,Z7519,Z594⟩,⟨Z1413,(R Z5063 u79 79),Z1413,Z1413⟩,⟨(R u106 Z2179 106),Z5935,(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨Z2881,Z6737,Z2881,Z2881⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z3232 u64 64),Z6905,(R u1 Z37 1)⟩,⟨(R u84 Z1018 84),Z4334,Z7662,(R u84 Z1018 84)⟩,⟨(R u93 Z1590 93),(R Z5234 u79 79),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6164,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩⟩,⟨⟨Z282,Z3500,Z7099,Z282⟩,⟨Z1147,Z4599,Z7782,Z1147⟩,⟨Z1830,Z5458,Z1830,Z1830⟩,⟨(R u49 Z2591 49),Z6440,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u106 Z503 106),Z3794,Z7311,(R u106 Z503 106)⟩,⟨Z1327,Z4978,Z1327,Z1327⟩,⟨(R u103 Z2007 103),Z5662,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨Z2805,Z6590,Z2805,Z2805⟩⟩,⟨⟨Z671,Z4107,Z7541,Z671⟩,⟨(R u84 Z1450 84),Z5100,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨Z2230,Z5992,Z2230,Z2230⟩,⟨Z2942,Z6775,Z2942,Z2942⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3294,Z6979,(R u65 Z70 65)⟩,⟨(R u84 Z1034 84),Z4406,Z7688,(R u84 Z1034 84)⟩,⟨(R Z1657 u80 80),(R Z5257 u79 79),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u49 Z2491 49),Z6244,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨(R u103 Z342 103),Z3564,Z7122,(R u103 Z342 103)⟩,⟨Z1193,Z4714,(R Z7811 u64 64),Z1193⟩,⟨Z1856,Z5505,Z1856,Z1856⟩,⟨(R Z2651 u20 20),Z6478,(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨Z547,Z3829,Z7364,Z547⟩,⟨Z1356,Z5002,Z1356,Z1356⟩,⟨(R u103 Z2028 103),Z5715,(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨Z2828,Z6654,Z2828,Z2828⟩⟩,⟨⟨(R u16 Z783 16),Z4148,Z7568,(R u16 Z783 16)⟩,⟨(R u93 Z1487 93),Z5123,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u60 (R u44 Z2261 44) 60),(R Z6028 u64 64),(R u60 (R u44 Z2261 44) 60),(R u60 (R u44 Z2261 44) 60)⟩,⟨(R u60 Z3005 60),Z6824,(R u60 Z3005 60),(R u60 Z3005 60)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3320,Z7011,(R u65 Z117 65)⟩,⟨(R u93 Z1083 93),Z4475,Z7710,(R u93 Z1083 93)⟩,⟨(R u106 Z1749 106),(R Z5281 u79 79),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u113 Z2519 113),Z6354,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u16 (R u8 Z367 8) 16),Z3632,Z7158,(R u16 (R u8 Z367 8) 16)⟩,⟨(R u8 Z1217 8),Z4920,(R Z7852 u64 64),(R u8 Z1217 8)⟩,⟨(R u109 Z1917 109),Z5542,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2748,Z6516,Z2748,Z2748⟩⟩,⟨⟨(R u16 Z571 16),Z3876,(R Z7500 u64 64),(R u16 Z571 16)⟩,⟨Z1391,Z5028,Z1391,Z1391⟩,⟨(R u103 Z2062 103),Z5775,(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨Z2856,Z6702,Z2856,Z2856⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4195 u79 79),(R Z7611 u64 64),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 Z1503 29),Z5155,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2319 109),Z6072,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u60 (R u44 Z3055 44) 60),Z6842,(R u60 (R u44 Z3055 44) 60),(R u60 (R u44 Z3055 44) 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3181 u64 64),Z6876,(R u65 Z23 65)⟩,⟨(R Z958 u20 20),(R Z4246 u79 79),Z7647,(R Z958 u20 20)⟩,⟨(R u29 Z1555 29),(R Z5216 u79 79),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 (R u106 Z2361 106) 109),Z6128,(R u109 (R u106 Z2361 106) 109),(R u109 (R u106 Z2361 106) 109)⟩⟩,⟨⟨(R u65 Z221 65),Z3456,Z7083,(R u65 Z221 65)⟩,⟨Z1134,Z4546,(R Z7747 u64 64),Z1134⟩,⟨Z1818,Z5430,Z1818,Z1818⟩,⟨(R u113 Z2557 113),Z6410,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z486,Z3726,Z7251,Z486⟩,⟨(R u93 Z1287 93),Z4962,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1966,Z5612,Z1966,Z1966⟩,⟨Z2779,Z6562,Z2779,Z2779⟩⟩,⟨⟨(R (R Z614 u80 80) u108 108),Z4079,Z7523,(R (R Z614 u80 80) u108 108)⟩,⟨(R u60 Z1420 60),(R Z5069 u79 79),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R (R u106 Z2183 106) u108 108),Z5960,(R (R u106 Z2183 106) u108 108),(R (R u106 Z2183 106) u108 108)⟩,⟨Z2886,Z6743,Z2886,Z2886⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3237,Z6948,(R u1 Z42 1)⟩,⟨(R u84 Z1022 84),Z4354,(R Z7666 u64 64),(R u84 Z1022 84)⟩,⟨Z1606,(R Z5238 u79 79),Z1606,Z1606⟩,⟨(R u109 (R u103 Z2422 103) 109),Z6178,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩⟩,⟨⟨Z292,Z3506,Z7108,Z292⟩,⟨Z1158,Z4608,Z7788,Z1158⟩,⟨Z1834,Z5464,Z1834,Z1834⟩,⟨(R u113 Z2605 113),Z6451,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z512,Z3810,Z7323,Z512⟩,⟨Z1336,Z4985,Z1336,Z1336⟩,⟨(R u103 Z2012 103),Z5675,(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨(R Z2812 u39 39),(R Z6600 u64 64),(R Z2812 u39 39),(R Z2812 u39 39)⟩⟩,⟨⟨(R Z718 u80 80),Z4120,(R Z7545 u64 64),(R Z718 u80 80)⟩,⟨(R Z1462 u124 124),Z5105,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨Z2235,Z6000,Z2235,Z2235⟩,⟨(R u60 Z2959 60),Z6797,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3304,Z6983,(R u1 Z89 1)⟩,⟨(R u84 Z1038 84),Z4422,Z7693,(R u84 Z1038 84)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5263 u79 79),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2507 113),Z6256,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u16 (R u8 Z355 8) 16),Z3575,(R Z7127 u64 64),(R u16 (R u8 Z355 8) 16)⟩,⟨Z1198,Z4730,Z7833,Z1198⟩,⟨(R Z1865 u108 108),Z5516,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u84 Z2667 84),Z6485,(R u84 Z2667 84),(R u84 Z2667 84)⟩⟩,⟨⟨(R Z559 u79 79),Z3854,(R Z7376 u64 64),(R Z559 u79 79)⟩,⟨Z1368,Z5008,Z1368,Z1368⟩,⟨(R u8 Z2043 8),Z5721,(R u8 Z2043 8),(R u8 Z2043 8)⟩,⟨(R u103 Z2832 103),Z6666,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R u16 Z787 16),Z4155,Z7575,(R u16 Z787 16)⟩,⟨(R u93 Z1491 93),Z5133,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2299 45),Z6048,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3038,(R Z6828 u64 64),Z3038,Z3038⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3335,Z7024,(R u65 Z127 65)⟩,⟨Z1096,Z4498,Z7724,Z1096⟩,⟨Z1761,(R Z5299 u79 79),Z1761,Z1761⟩,⟨(R u49 Z2525 49),Z6368,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u16 (R u8 Z371 8) 16),Z3641,Z7165,(R u16 (R u8 Z371 8) 16)⟩,⟨Z1229,(R Z4925 u79 79),Z1229,Z1229⟩,⟨Z1940,Z5573,Z1940,Z1940⟩,⟨Z2755,Z6525,Z2755,Z2755⟩⟩,⟨⟨(R u44 Z575 44),Z3880,Z7504,(R u44 Z575 44)⟩,⟨Z1395,Z5046,Z1395,Z1395⟩,⟨Z2070,Z5803,Z2070,Z2070⟩,⟨(R Z2865 u64 64),(R Z6712 u64 64),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4206 u79 79),(R Z7626 u64 64),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1507 29),Z5161,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2323 109),Z6082,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u60 (R u44 Z3062 44) 60),Z6846,(R u60 (R u44 Z3062 44) 60),(R u60 (R u44 Z3062 44) 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3198,Z6887,(R u65 Z27 65)⟩,⟨(R u84 Z968 84),Z4316,Z7652,(R u84 Z968 84)⟩,⟨(R u29 Z1565 29),(R Z5222 u79 79),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2365 109),Z6138,(R u109 Z2365 109),(R u109 Z2365 109)⟩⟩,⟨⟨(R u65 Z233 65),Z3465,Z7087,(R u65 Z233 65)⟩,⟨Z1139,Z4568,Z7761,Z1139⟩,⟨Z1822,Z5438,Z1822,Z1822⟩,⟨(R u49 Z2577 49),Z6418,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u106 Z492 106),Z3738,Z7278,(R u106 Z492 106)⟩,⟨Z1304,Z4967,Z1304,Z1304⟩,⟨Z1970,Z5623,Z1970,Z1970⟩,⟨Z2783,Z6570,Z2783,Z2783⟩⟩,⟨⟨Z618,Z4087,(R Z7530 u64 64),Z618⟩,⟨(R u60 Z1432 60),Z5089,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u106 Z2187 106),Z5976,(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨Z2893,(R Z6747 u64 64),Z2893,Z2893⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3246,Z6963,(R u65 Z62 65)⟩,⟨(R u84 Z1026 84),Z4364,Z7679,(R u84 Z1026 84)⟩,⟨Z1641,(R Z5245 u79 79),Z1641,Z1641⟩,⟨Z2475,Z6194,Z2475,Z2475⟩⟩,⟨⟨(R Z296 u72 72),Z3531,Z7113,(R Z296 u72 72)⟩,⟨Z1170,Z4679,Z7794,Z1170⟩,⟨(R u44 Z1838 44),Z5472,(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R u113 Z2615 113),Z6458,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z525,Z3818,Z7341,Z525⟩,⟨Z1343,Z4990,Z1343,Z1343⟩,⟨(R u103 Z2019 103),Z5697,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨Z2817,Z6612,Z2817,Z2817⟩⟩,⟨⟨Z722,Z4130,Z7555,Z722⟩,⟨(R u29 Z1473 29),Z5111,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R Z2239 u108 108),Z6012,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R u106 Z2989 106),Z6806,(R u106 Z2989 106),(R u106 Z2989 106)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z3311 u124 124),Z6992,(R u1 Z99 1)⟩,⟨Z1042,Z4435,Z7697,Z1042⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5268 u79 79),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2511 113),Z6274,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u8 Z359 8),Z3594,Z7134,(R u8 Z359 8)⟩,⟨Z1203,Z4908,Z7843,Z1203⟩,⟨(R Z1869 u108 108),Z5526,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u49 Z2682 49),(R Z6492 u64 64),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z563 u79 79),Z3861,Z7489,(R Z563 u79 79)⟩,⟨Z1375,Z5015,Z1375,Z1375⟩,⟨Z2047,Z5741,Z2047,Z2047⟩,⟨Z2841,Z6676,Z2841,Z2841⟩⟩,⟨⟨(R u16 (R u8 Z792 8) 16),Z4171,Z7588,(R u16 (R u8 Z792 8) 16)⟩,⟨(R u93 Z1495 93),Z5143,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2306 45),Z6056,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3045,Z6833,Z3045,Z3045⟩⟩⟩,⟨⟨⟨Z141,Z3352,Z7029,Z141⟩,⟨Z1111,Z4513,Z7730,Z1111⟩,⟨(R Z1788 u39 39),(R Z5305 u79 79),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u49 Z2529 49),Z6380,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z406,Z3649,(R Z7171 u64 64),Z406⟩,⟨Z1236,(R Z4931 u79 79),Z1236,Z1236⟩,⟨Z1947,Z5580,Z1947,Z1947⟩,⟨Z2764,Z6534,Z2764,Z2764⟩⟩,⟨⟨Z579,Z3884,Z7509,Z579⟩,⟨Z1404,Z5052,Z1404,Z1404⟩,⟨(R u109 (R u106 Z2115 106) 109),Z5816,(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,⟨Z2869,Z6723,Z2869,Z2869⟩⟩,⟨⟨(R Z904 u20 20),(R Z4213 u79 79),Z7633,(R Z904 u20 20)⟩,⟨(R u93 Z1527 93),Z5179,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2328 109),Z6092,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u60 (R u44 Z3072 44) 60),Z6851,(R u60 (R u44 Z3072 44) 60),(R u60 (R u44 Z3072 44) 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3207,Z6893,(R u65 Z31 65)⟩,⟨Z980,Z4326,Z7657,Z980⟩,⟨(R u29 Z1569 29),(R Z5229 u79 79),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u45 Z2394 45),Z6150,(R u45 Z2394 45),(R u45 Z2394 45)⟩⟩,⟨⟨(R u8 Z262 8),Z3491,Z7093,(R u8 Z262 8)⟩,⟨Z1143,Z4583,Z7770,Z1143⟩,⟨(R u44 Z1826 44),Z5445,(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R u49 Z2587 49),Z6432,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z499,Z3767,Z7307,Z499⟩,⟨Z1315,Z4973,Z1315,Z1315⟩,⟨Z1975,Z5648,Z1975,Z1975⟩,⟨Z2787,Z6582,Z2787,Z2787⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z4102,Z7536,(R u45 (R u29 Z638 29) 45)⟩,⟨Z1442,Z5093,Z1442,Z1442⟩,⟨(R u44 Z2198 44),Z5984,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R u113 Z2928 113),(R Z6763 u64 64),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3261,Z6973,(R u65 Z66 65)⟩,⟨(R u84 Z1030 84),Z4378,(R Z7684 u64 64),(R u84 Z1030 84)⟩,⟨(R Z1653 u80 80),(R Z5252 u79 79),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R Z2485 u80 80),Z6212,(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨Z300,Z3545,(R Z7117 u64 64),Z300⟩,⟨Z1180,Z4696,Z7806,Z1180⟩,⟨Z1848,Z5495,Z1848,Z1848⟩,⟨Z2628,Z6470,Z2628,Z2628⟩⟩,⟨⟨Z537,Z3824,(R Z7352 u64 64),Z537⟩,⟨Z1349,Z4997,Z1349,Z1349⟩,⟨(R u103 Z2024 103),Z5708,(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R u103 Z2821 103),Z6620,(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨(R u16 (R u8 Z779 8) 16),Z4138,(R Z7560 u64 64),(R u16 (R u8 Z779 8) 16)⟩,⟨(R u29 Z1483 29),Z5117,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u60 (R u44 Z2250 44) 60),Z6020,(R u60 (R u44 Z2250 44) 60),(R u60 (R u44 Z2250 44) 60)⟩,⟨Z2999,Z6818,Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z3316 u124 124),Z7001,(R u1 Z103 1)⟩,⟨(R u93 Z1070 93),Z4455,(R Z7704 u64 64),(R u93 Z1070 93)⟩,⟨(R Z1733 u42 42),(R Z5275 u79 79),(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R u113 Z2515 113),Z6288,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u8 Z363 8),Z3614,Z7148,(R u8 Z363 8)⟩,⟨Z1210,Z4915,(R Z7847 u64 64),Z1210⟩,⟨(R u109 Z1905 109),Z5536,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2720 113),Z6502,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z567,Z3868,Z7495,Z567⟩,⟨Z1384,Z5020,Z1384,Z1384⟩,⟨(R u103 Z2057 103),Z5746,(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨Z2847,Z6684,Z2847,Z2847⟩⟩,⟨⟨(R u16 (R u8 Z797 8) 16),Z4182,Z7599,(R u16 (R u8 Z797 8) 16)⟩,⟨(R u93 Z1499 93),Z5148,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2315 109),Z6064,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R Z3049 u124 124),Z6837,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩⟩,⟨⟨⟨(R u84 Z175 84),Z3395,Z7041,(R u84 Z175 84)⟩,⟨Z1118,Z4519,Z7736,Z1118⟩,⟨(R u103 Z1797 103),Z5418,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u113 Z2549 113),Z6388,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u65 Z441 65),Z3672,Z7206,(R u65 Z441 65)⟩,⟨(R u84 Z1245 84),(R Z4936 u79 79),(R u84 Z1245 84),(R u84 Z1245 84)⟩,⟨Z1953,Z5598,Z1953,Z1953⟩,⟨Z2771,Z6546,Z2771,Z2771⟩⟩,⟨⟨(R u44 (R u16 Z583 16) 44),(R Z4054 u79 79),Z7514,(R u44 (R u16 Z583 16) 44)⟩,⟨Z1409,(R Z5059 u79 79),Z1409,Z1409⟩,⟨(R u109 Z2128 109),Z5859,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2875,(R Z6730 u64 64),Z2875,Z2875⟩⟩,⟨⟨(R u84 Z921 84),(R Z4220 u79 79),Z7638,(R u84 Z921 84)⟩,⟨(R u93 Z1531 93),Z5185,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2337 45),(R Z6100 u64 64),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u45 (R u29 Z3124 29) 45),(R Z6855 u64 64),(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38420 ok38420)
