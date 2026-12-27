import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H4_R1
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
private def s36497 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3473755) (lf 9076843033735778336848) (lf 57349)) (node (lf 7046897705) (lf 9371765731446508404766) (lf 7046897705) (lf 7046897705)) (node (lf 15436677254) (lf 7896161325630509187124) (lf 15436677254) (lf 15436677254)) (node (lf 1049465172316979368) (lf 1071964473856475204) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 1138699) (lf 954849988058832926) (lf 1138699) (lf 1138699)) (node (lf 1071961176664227982) (lf 8264952085320225423400) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 12322848423588720623630) (lf 9371909865326282195008) (lf 12322848423588720623630) (lf 12322848423588720623630)) (node (lf 140753327947984) (lf 7231862342004387381256) (lf 140753327947984) (lf 140753327947984))) (node (node (lf 117110136283269) (lf 98961281540148) (lf 117110136283269) (lf 117110136283269)) (node (lf 135802505322663) (lf 9297969755648862617644) (lf 135802505322663) (lf 135802505322663)) (node (lf 1549291054145634376) (lf 1130511267736879112) (lf 1549291054145634376) (lf 1549291054145634376)) (node (lf 1040507) (lf 9003056020057410568204) (lf 1040507) (lf 1040507))) (node (node (lf 1351843) (lf 1144030864524427348) (lf 1351843) (lf 1351843)) (node (lf 12953559213) (lf 7822284274044454305838) (lf 12953559213) (lf 12953559213)) (node (lf 876645) (lf 1130537656821645332) (lf 876645) (lf 876645)) (node (lf 3391773) (lf 1153012775078117412) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1089541) (lf 3309929) (lf 1089541) (lf 1089541)) (node (lf 8560118005452542083208) (lf 7896125284738862252062) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 15638077641) (lf 9298023804341949300790) (lf 15638077641) (lf 15638077641)) (node (lf 16980484331) (lf 1062977065811017832) (lf 16980484331) (lf 16980484331))) (node (node (lf 112711552835717) (lf 92369916117032) (lf 112711552835717) (lf 112711552835717)) (node (lf 12148170899) (lf 8265006128515753967656) (lf 12148170899) (lf 12148170899)) (node (lf 15101206729) (lf 9371954905720602493000) (lf 15101206729) (lf 15101206729)) (node (lf 8389566517) (lf 1153022668803866632) (lf 8389566517) (lf 8389566517))) (node (node (lf 14429905047) (lf 1008906378532118582) (lf 14429905047) (lf 14429905047)) (node (lf 4362543157) (lf 8265006130714777223212) (lf 4362543157) (lf 4362543157)) (node (lf 2056403) (lf 698139315498287116) (lf 2056403) (lf 2056403)) (node (lf 2089087) (lf 9076626824669780443150) (lf 2089087) (lf 2089087))) (node (node (lf 99517413499013) (lf 6715371534432717832222) (lf 99517413499013) (lf 99517413499013)) (node (lf 8523341855) (lf 9298077843139431333934) (lf 8523341855) (lf 8523341855)) (node (lf 1089999768121016482) (lf 1130504672546062372) (lf 1089999768121016482) (lf 1089999768121016482)) (node (lf 3326245) (lf 1153049058962374692) (lf 3326245) (lf 3326245)))) (node (node (node (lf 13221601413) (lf 3375485) (lf 13221601413) (lf 13221601413)) (node (lf 7315234859) (lf 9371954882630858309662) (lf 7315234859) (lf 7315234859)) (node (lf 59928820162635) (lf 1135007169977630774) (lf 59928820162635) (lf 59928820162635)) (node (lf 9298226494919463764140) (lf 140753461534830) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 86871016292486) (lf 918828887084392492) (lf 86871016292486) (lf 86871016292486)) (node (lf 99517816152213) (lf 954855485617061928) (lf 99517816152213) (lf 99517816152213)) (node (lf 7852433429) (lf 9372081008709192351820) (lf 7852433429) (lf 7852433429)) (node (lf 2023543) (lf 7674485122781442850828) (lf 2023543) (lf 2023543))) (node (node (lf 1515669) (lf 1135012670153392192) (lf 1515669) (lf 1515669)) (node (lf 516147) (lf 954857684640317484) (lf 516147) (lf 516147)) (node (lf 15101305037) (lf 1071941932861472780) (lf 15101305037) (lf 15101305037)) (node (lf 17249050849) (lf 1153056754067488782) (lf 17249050849) (lf 17249050849))) (node (node (lf 88859811120685952352403462) (lf 774706002561171486) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12953559225) (lf 9372080992216517935150) (lf 12953559225) (lf 12953559225)) (node (lf 16443613413) (lf 828753601303609382) (lf 16443613413) (lf 16443613413)) (node (lf 3359035) (lf 9076861025044543668262) (lf 3359035) (lf 3359035)))) (node (node (node (lf 10134610055) (lf 774708756708950046) (lf 10134610055) (lf 10134610055)) (node (lf 1433647) (lf 7084333443002902364200) (lf 1433647) (lf 1433647)) (node (lf 130306155323589) (lf 7822338327135587500096) (lf 130306155323589) (lf 130306155323589)) (node (lf 1144045712696983726) (lf 5534662808028219293704) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 1204243) (lf 918829992434565166) (lf 1204243) (lf 1204243)) (node (lf 1499191) (lf 7084333445201925619756) (lf 1499191) (lf 1499191)) (node (lf 16577650899) (lf 9372081014206750490710) (lf 16577650899) (lf 16577650899)) (node (lf 1144050111280234678) (lf 8560036924712169029644) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 1288081174635470870) (lf 1008918477656555596) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 1400987) (lf 7379508373079091216430) (lf 1400987) (lf 1400987)) (node (lf 8523603999) (lf 1062934733740933134) (lf 8523603999) (lf 8523603999)) (node (lf 3211529) (lf 9076861015148939018260) (lf 3211529) (lf 3211529))) (node (node (lf 31338833174565) (lf 9371729702649489375262) (lf 31338833174565) (lf 31338833174565)) (node (lf 125907840344261) (lf 9371810779537410097204) (lf 125907840344261) (lf 125907840344261)) (node (lf 1908967) (lf 1130511270958104632) (lf 1908967) (lf 1908967)) (node (lf 3293515) (lf 1153049060304551992) (lf 3293515) (lf 3293515))))) (node (node (node (node (lf 548883) (lf 3375457) (lf 1153056758496673872) (lf 548883)) (node (lf 92919941079177) (lf 7822284265248361283614) (lf 92919941079177) (lf 92919941079177)) (node (lf 5436416069) (lf 8265105214304626065460) (lf 5436416069) (lf 5436416069)) (node (lf 16040960235) (lf 140750642700356) (lf 16040960235) (lf 16040960235))) (node (node (lf 13624254603) (lf 1134996726899245086) (lf 13624254603) (lf 13624254603)) (node (lf 385069) (lf 7379517376979811090472) (lf 385069) (lf 385069)) (node (lf 44535523156041) (lf 918844280381472840) (lf 44535523156041) (lf 44535523156041)) (node (lf 16443662547) (lf 9076536749378697986056) (lf 16443662547) (lf 16443662547))) (node (node (lf 47832447049751) (lf 1008905283517022260) (lf 47832447049751) (lf 47832447049751)) (node (lf 9076653869361651925142) (lf 7527091331768779194412) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1007711) (lf 1130531058946473992) (lf 1007711) (lf 1007711)) (node (lf 2056427) (lf 1153056753933271052) (lf 2056427) (lf 2056427))) (node (node (lf 1351717) (lf 1135024762163740739) (lf 1351717) (lf 1351717)) (node (lf 16980091053) (lf 9371810776238875213870) (lf 16980091053) (lf 16980091053)) (node (lf 942147) (lf 1130504671606538262) (lf 942147) (lf 942147)) (node (lf 3522845) (lf 9002839860469435924516) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1409392645) (lf 3342701) (lf 1409392645) (lf 1409392645)) (node (lf 3154485291) (lf 963857187447881758) (lf 3154485291) (lf 3154485291)) (node (lf 114912455598217) (lf 8265042165009354391606) (lf 114912455598217) (lf 114912455598217)) (node (lf 139104127639725) (lf 1130537662458789992) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 112161729912970) (lf 1134999476013858856) (lf 112161729912970) (lf 112161729912970)) (node (lf 16308920467) (lf 900812289685913640) (lf 16308920467) (lf 16308920467)) (node (lf 7718215763) (lf 1008918473160114252) (lf 7718215763) (lf 7718215763)) (node (lf 139104664576181) (lf 1153029265873731592) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 100615985488007) (lf 900825489529700416) (lf 100615985488007) (lf 100615985488007)) (node (lf 101717107974313) (lf 900814488709169196) (lf 101717107974313) (lf 101717107974313)) (node (lf 9224371956932425629850) (lf 1130493675819008012) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 115457101795695841518534718) (lf 9002893891570336563214) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 6641602578041397330052) (lf 756691604051656734) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 17114341567) (lf 1008901980485697582) (lf 17114341567) (lf 17114341567)) (node (lf 7047258181) (lf 1130517866685792292) (lf 7047258181) (lf 7047258181)) (node (lf 3309863) (lf 7674674288259443916838) (lf 3309863) (lf 3309863)))) (node (node (node (lf 7231862348606289805445) (lf 3473789) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 59926403915789) (lf 6715389554328785485864) (lf 59926403915789) (lf 59926403915789)) (node (lf 59928820162573) (lf 9298122883533751631926) (lf 59928820162573) (lf 59928820162573)) (node (lf 69826438291503) (lf 140753998405750) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 783713206178758790) (lf 954857684640227372) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 101716973625493) (lf 1144006672785195048) (lf 101716973625493) (lf 101716973625493)) (node (lf 134705007206597) (lf 1135024762163740750) (lf 134705007206597) (lf 134705007206597)) (node (lf 8523800631) (lf 6789068428839538032652) (lf 8523800631) (lf 8523800631))) (node (node (lf 1302683) (lf 918844286085726280) (lf 1302683) (lf 1302683)) (node (lf 1564861) (lf 1144008871808450604) (lf 1564861) (lf 1564861)) (node (lf 16980353229) (lf 1130538755796418572) (lf 16980353229) (lf 16980353229)) (node (lf 3162371) (lf 7674674278363839266836) (lf 3162371) (lf 3162371))) (node (node (lf 100616656707719) (lf 9297933719155262193694) (lf 100616656707719) (lf 100616656707719)) (node (lf 565315) (lf 819754093462863924) (lf 565315) (lf 565315)) (node (lf 16443547813) (lf 936839992360697894) (lf 16443547813) (lf 16443547813)) (node (lf 3350935) (lf 8560172056890246201400) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1237127) (lf 810734798842003486) (lf 1237127) (lf 1237127)) (node (lf 7449468943) (lf 7822203205952626606120) (lf 7449468943) (lf 7449468943)) (node (lf 130306960629957) (lf 9371864829330008408128) (lf 130306960629957) (lf 130306960629957)) (node (lf 17248936169) (lf 7231763262812585050120) (lf 17248936169) (lf 17248936169))) (node (node (lf 14161191059) (lf 1008901980485435427) (lf 14161191059) (lf 14161191059)) (node (lf 65424767508503) (lf 7822203208151649861676) (lf 65424767508503) (lf 65424767508503)) (node (lf 16577650839) (lf 698136016694919176) (lf 16577650839) (lf 16577650839)) (node (lf 974965) (lf 8560117989505461846028) (lf 974965) (lf 974965))) (node (node (lf 12819095695) (lf 1144026463994478659) (lf 12819095695) (lf 12819095695)) (node (lf 1548349) (lf 8264952088618760306734) (lf 1548349) (lf 1548349)) (node (lf 17114587351) (lf 140747891392526) (lf 17114587351) (lf 17114587351)) (node (lf 3375377) (lf 7674674279463350894614) (lf 3375377) (lf 3375377))) (node (node (lf 2751782921) (lf 7822230222052832739358) (lf 2751782921) (lf 2751782921)) (node (lf 125907571875973) (lf 9298059832039456702516) (lf 125907571875973) (lf 125907571875973)) (node (lf 16040911015) (lf 1130533261190987832) (lf 16040911015) (lf 16040911015)) (node (lf 3490125) (lf 1153056756886061112) (lf 3490125) (lf 3490125))))) (node (node (node (node (lf 1204357) (lf 3514795) (lf 1153055660595642472) (lf 1204357)) (node (lf 128104447402121) (lf 9371810767442782191646) (lf 128104447402121) (lf 128104447402121)) (node (lf 57729259970569) (lf 9371954894725486215220) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040943787) (lf 1062963871671484496) (lf 16040943787) (lf 16040943787))) (node (node (lf 1155085) (lf 774711497837576227) (lf 1155085) (lf 1155085)) (node (lf 368681) (lf 7896026211044618059816) (lf 368681) (lf 368681)) (node (lf 5436465225) (lf 1008916274136858696) (lf 5436465225) (lf 5436465225)) (node (lf 16309182643) (lf 7674593206973476683784) (lf 16309182643) (lf 16309182643))) (node (node (lf 10671546515) (lf 1144013272338382900) (lf 10671546515) (lf 10671546515)) (node (lf 1515577) (lf 8264961094718503436332) (lf 1515577) (lf 1515577)) (node (lf 1810635) (lf 1130534357481406472) (lf 1810635) (lf 1810635)) (node (lf 14020088513050138345532) (lf 7674584203072756809742) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 88255274414891845003001860) (lf 1135030259721961539) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 4362592303) (lf 7896107279136445759534) (lf 4362592303) (lf 4362592303)) (node (lf 1990885) (lf 1130533258909286422) (lf 1990885) (lf 1990885)) (node (lf 3473695) (lf 8560226089090658467876) (lf 3473695) (lf 3473695)))) (node (node (node (lf 4630683653) (lf 3309935) (lf 4630683653) (lf 4630683653)) (node (lf 15772000427) (lf 7896161313535881281566) (lf 15772000427) (lf 15772000427)) (node (lf 1663051) (lf 7822338321638029361206) (lf 1663051) (lf 1663051)) (node (lf 15906676909) (lf 1130534364192292972) (lf 15906676909) (lf 15906676909))) (node (node (lf 2080497675) (lf 810742501865848876) (lf 2080497675) (lf 2080497675)) (node (lf 64325255864357) (lf 9298059825442386935848) (lf 64325255864357) (lf 64325255864357)) (node (lf 14295916691) (lf 8265096220299510841420) (lf 14295916691) (lf 14295916691)) (node (lf 139104664330421) (lf 9076734907762302648328) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 7896026205551422750854) (lf 105558351306816) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12416639145) (lf 9298059827641410191404) (lf 12416639145) (lf 12416639145)) (node (lf 8389402717) (lf 882790748511567884) (lf 8389402717) (lf 8389402717)) (node (lf 9445881521099733975230) (lf 9076734911060837531662) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 8412526040113556504708) (lf 9297915704756752678942) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12819226783) (lf 8265096203806836424750) (lf 12819226783) (lf 12819226783)) (node (lf 7315693605) (lf 1130533259848810532) (lf 7315693605) (lf 7315693605)) (node (lf 3244337) (lf 1153022670817132582) (lf 3244337) (lf 3244337)))) (node (node (node (lf 2617319431) (lf 3383707) (lf 2617319431) (lf 2617319431)) (node (lf 130304812884133) (lf 774711500119310376) (lf 130304812884133) (lf 130304812884133)) (node (lf 100344827939109294114947084) (lf 7527172407557188288576) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 13503516619794991923246) (lf 6124949611188743929864) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 122889) (lf 1008900880973979692) (lf 122889) (lf 122889)) (node (lf 134702859460757) (lf 8265105207707556298792) (lf 134702859460757) (lf 134702859460757)) (node (lf 990909030104334484) (lf 1144052852273938510) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 140204310421687) (lf 8707538819708075819020) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 156136825323532) (lf 963880277192015939) (lf 156136825323532) (lf 156136825323532)) (node (lf 2056381) (lf 9371900847131911159852) (lf 2056381) (lf 2056381)) (node (lf 6510338127) (lf 738675560569667598) (lf 6510338127) (lf 6510338127)) (node (lf 3260675) (lf 8560172037099036901396) (lf 3260675) (lf 3260675))) (node (node (lf 127005338427527) (lf 7084333437505344225310) (lf 127005338427527) (lf 127005338427527)) (node (lf 46734412161093) (lf 9297978767246163886132) (lf 46734412161093) (lf 46734412161093)) (node (lf 7449944167) (lf 1062940781927301158) (lf 7449944167) (lf 7449944167)) (node (lf 3506497) (lf 9076680890955053170744) (lf 3506497) (lf 3506497)))) (node (node (node (lf 4899282953) (lf 864777994370547742) (lf 4899282953) (lf 4899282953)) (node (lf 131403384971431) (lf 9371729708147047514152) (lf 131403384971431) (lf 131403384971431)) (node (lf 8707854109071898132676) (lf 1135012667535769664) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 15906709713) (lf 8781289765007005958152) (lf 15906709713) (lf 15906709713))) (node (node (lf 5704687637) (lf 1144009973803499566) (lf 5704687637) (lf 5704687637)) (node (lf 93696104730989123407855638) (lf 9371729710346070769708) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 712789) (lf 1130485978969063432) (lf 712789) (lf 712789)) (node (lf 974905) (lf 1153022669072302092) (lf 974905) (lf 974905))) (node (node (lf 1843359) (lf 123151745400899) (lf 1843359) (lf 1843359)) (node (lf 8389140541) (lf 7527091332868290822190) (lf 8389140541) (lf 8389140541)) (node (lf 1585320401457348688) (lf 1130494775867523092) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3195157) (lf 1153035863883120662) (lf 3195157) (lf 3195157))) (node (node (lf 57727112241161) (lf 9371756724247253647390) (lf 57727112241161) (lf 57727112241161)) (node (lf 954875284611965060) (lf 7896125296833490157620) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 1908841) (lf 1130538758749208632) (lf 1908841) (lf 1908841)) (node (lf 3457359) (lf 1153035866970128452) (lf 3457359) (lf 3457359))))) (node (node (node (node (lf 1335431) (lf 3342691) (lf 1153056760375722092) (lf 1335431)) (node (lf 128105521160329) (lf 8265042151815214858270) (lf 128105521160329) (lf 128105521160329)) (node (lf 7047028745) (lf 864791189248278582) (lf 7047028745) (lf 7047028745)) (node (lf 68726792429645) (lf 1130537660848177232) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 5167751181) (lf 819747502097350696) (lf 5167751181) (lf 5167751181)) (node (lf 1466419) (lf 7527136365566029725736) (lf 1466419) (lf 1466419)) (node (lf 6510223433) (lf 9371900862525073948744) (lf 6510223433) (lf 6510223433)) (node (lf 7852679221) (lf 7231952413996934955016) (lf 7852679221) (lf 7852679221))) (node (node (lf 12282224791) (lf 100060793167926) (lf 12282224791) (lf 12282224791)) (node (lf 35737953558569) (lf 7527136367765052981292) (lf 35737953558569) (lf 35737953558569)) (node (lf 1827019) (lf 1130538755527983112) (lf 1827019) (lf 1827019)) (node (lf 9445872513900345131196) (lf 7231952417295469838350) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 125905692598437) (lf 1144052852273938499) (lf 125905692598437) (lf 125905692598437)) (node (lf 4228309023) (lf 918829986730311726) (lf 4228309023) (lf 4228309023)) (node (lf 1892515) (lf 140754333909014) (lf 1892515) (lf 1892515)) (node (lf 3195173) (lf 9076734923155465437220) (lf 3195173) (lf 3195173)))) (node (node (node (lf 11074084997) (lf 3424633) (lf 11074084997) (lf 11074084997)) (node (lf 8633859947400709554314) (lf 8265105202209998159902) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 13758980235) (lf 9371864823832450269238) (lf 13758980235) (lf 13758980235)) (node (lf 139104127590605) (lf 1099009161364930670) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 43433863667727) (lf 900814488306286627) (lf 43433863667727) (lf 43433863667727)) (node (lf 93091568025198314593337380) (lf 7896125290236420390952) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1744981) (lf 9298122895628379537484) (lf 1744981) (lf 1744981)) (node (lf 1135041812513849524) (lf 1153055654153191432) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 1237129) (lf 963875884313002048) (lf 1237129) (lf 1237129)) (node (lf 12953526441) (lf 7896125292435443646508) (lf 12953526441) (lf 12953526441)) (node (lf 8389369933) (lf 1044920335097200652) (lf 8389369933) (lf 8389369933)) (node (lf 141304359002337) (lf 1153049057485979662) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 88858040197222780681601030) (lf 6715389548831227346974) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 4362592313) (lf 9298122879135705120814) (lf 4362592313) (lf 4362592313)) (node (lf 15906709733) (lf 1130538757407031332) (lf 15906709733) (lf 15906709733)) (node (lf 3522869) (lf 8781587019075087368230) (lf 3522869) (lf 3522869)))) (node (node (node (lf 9597689991) (lf 3506559) (lf 9597689991) (lf 9597689991)) (node (lf 1062944631225090188) (lf 9297933724652820332584) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 114912724082829) (lf 8265042170506912530496) (lf 114912724082829) (lf 114912724082829)) (node (lf 16040911023) (lf 9002641686692668473352) (lf 16040911023) (lf 16040911023))) (node (node (lf 5435924489) (lf 1144008871808360492) (lf 5435924489) (lf 5435924489)) (node (lf 9002857885867424759956) (lf 9371954888128416448552) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1098999269653250196) (lf 9371954912317672259668) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 140204310192311) (lf 9002749775282748817420) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 1302559) (lf 1144024264971190339) (lf 1302559) (lf 1302559)) (node (lf 2056383) (lf 9298167914032467279916) (lf 2056383) (lf 2056383)) (node (lf 8523604055) (lf 936833944174329870) (lf 8523604055) (lf 8523604055)) (node (lf 3514795) (lf 8707908119275567382548) (lf 3514795) (lf 3514795))) (node (node (lf 8486322021408760414342) (lf 7822203200455068467230) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 97926681079912863791333380) (lf 7822284277342989189172) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7449927719) (lf 1130537658029604902) (lf 7449927719) (lf 7449927719)) (node (lf 3195205) (lf 9002947957855609290808) (lf 3195205) (lf 3195205)))) (node (node (node (lf 11342520453) (lf 918821190502998046) (lf 11342520453) (lf 11342520453)) (node (lf 855780147877691534) (lf 7527082322370501181480) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 8707854107422429315212) (lf 9298113881832055013440) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 140753462198504) (lf 7674512142180183867400) (lf 140753462198504) (lf 140753462198504))) (node (node (lf 117110136283283) (lf 900818892459933748) (lf 117110136283283) (lf 117110136283283)) (node (lf 135802102669479) (lf 810742496161595436) (lf 135802102669479) (lf 135802102669479)) (node (lf 6510256201) (lf 1130494775062216712) (lf 6510256201) (lf 6510256201)) (node (lf 860217) (lf 8707800028486463782924) (lf 860217) (lf 860217))) (node (node (lf 303139) (lf 1008922875703066708) (lf 303139) (lf 303139)) (node (lf 499757) (lf 9371765740242601426990) (lf 499757) (lf 499757)) (node (lf 17248821469) (lf 1044920335634071572) (lf 17248821469) (lf 17248821469)) (node (lf 3211543) (lf 7231871364596804927524) (lf 3211543) (lf 3211543))) (node (node (lf 31338833158153) (lf 7822239229252087496734) (lf 31338833158153) (lf 31338833158153)) (node (lf 15503909065) (lf 963869282075787316) (lf 15503909065) (lf 15503909065)) (node (lf 15638257833) (lf 1044942876092203076) (lf 15638257833) (lf 15638257833)) (node (lf 3424599) (lf 9076861041537218084932) (lf 3424599) (lf 3424599)))))) (node (node (node (node (node (lf 548869) (lf 3490139) (lf 9076861048134287851600) (lf 548869)) (node (lf 7046766601) (lf 7379562407478526738462) (lf 7046766601) (lf 7046766601)) (node (lf 126458200129670) (lf 8265096207105371308084) (lf 126458200129670) (lf 126458200129670)) (node (lf 7449976939) (lf 1130534361507938372) (lf 7449976939) (lf 7449976939))) (node (node (lf 1006739467) (lf 963857187447791646) (lf 1006739467) (lf 1006739467)) (node (lf 8781505959233624260750) (lf 9297969753449839362088) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 100949364644900102929465358) (lf 9298167925027583557696) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1990771) (lf 7674584199774221926408) (lf 1990771) (lf 1990771))) (node (node (lf 954862087049461892) (lf 954862087988478004) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 135801968320663) (lf 9371756731943835041836) (lf 135801968320663) (lf 135801968320663)) (node (lf 778333) (lf 936833943771676680) (lf 778333) (lf 778333)) (node (lf 2072827) (lf 9076842996352382992396) (lf 2072827) (lf 2072827))) (node (node (lf 1368227) (lf 1144030862041055299) (lf 1368227) (lf 1368227)) (node (lf 16980123837) (lf 7896071250339426730030) (lf 16980123837) (lf 16980123837)) (node (lf 827459) (lf 140747421474836) (lf 827459) (lf 827459)) (node (lf 3440925) (lf 7231952429390097743908) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1409359877) (lf 3342697) (lf 1409359877) (lf 1409359877)) (node (lf 1044936279962468488) (lf 8265060166213724373022) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 14027399305) (lf 9371810780636921724982) (lf 14027399305) (lf 14027399305)) (node (lf 15906726093) (lf 1130533264412213352) (lf 15906726093) (lf 15906726093))) (node (node (lf 94567463469188) (lf 1008898681950502947) (lf 94567463469188) (lf 94567463469188)) (node (lf 16308936883) (lf 9298023796645367906344) (lf 16308936883) (lf 16308936883)) (node (lf 123159329734856) (lf 9372081006510169096264) (lf 123159329734856) (lf 123159329734856)) (node (lf 7852433461) (lf 7674728314962298044424) (lf 7852433461) (lf 7852433461))) (node (node (lf 100615985488019) (lf 1135007172595253302) (lf 100615985488019) (lf 100615985488019)) (node (lf 3825639465) (lf 9298023798844391161900) (lf 3825639465) (lf 3825639465)) (node (lf 1728667) (lf 1130484879725854732) (lf 1728667) (lf 1728667)) (node (lf 14093884496544902529086) (lf 1153022669206519822) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 125906229502117) (lf 7084306415907579953182) (lf 125906229502117) (lf 125906229502117)) (node (lf 12953575607) (lf 9371864819434403758126) (lf 12953575607) (lf 12953575607)) (node (lf 1876069) (lf 882795697320525860) (lf 1876069) (lf 1876069)) (node (lf 3162407) (lf 9076861023945032040484) (lf 3162407) (lf 3162407)))) (node (node (node (lf 11074183301) (lf 3391869) (lf 11074183301) (lf 11074183301)) (node (lf 3020201997) (lf 9372080983420424912926) (lf 3020201997) (lf 3020201997)) (node (lf 59928551710789) (lf 8265096208204882935862) (lf 59928551710789) (lf 59928551710789)) (node (lf 1957999) (lf 1130538762775740532) (lf 1957999) (lf 1957999))) (node (node (lf 95667109314694) (lf 94568939372588) (lf 95667109314694) (lf 95667109314694)) (node (lf 134702322573477) (lf 963862685006020648) (lf 134702322573477) (lf 134702322573477)) (node (lf 102762974726246480931749908) (lf 1135023662652096590) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 8523800691) (lf 8559928838321111941132) (lf 8523800691) (lf 8523800691))) (node (node (lf 12416360585) (lf 1135012667535679552) (lf 12416360585) (lf 12416360585)) (node (lf 1007679) (lf 963864884029276204) (lf 1007679) (lf 1007679)) (node (lf 16980386013) (lf 1130534357749841932) (lf 16980386013) (lf 16980386013)) (node (lf 17249050817) (lf 7674584206371291693076) (lf 17249050817) (lf 17249050817))) (node (node (lf 100617059377319) (lf 7822194193255813709854) (lf 100617059377319) (lf 100617059377319)) (node (lf 17248559293) (lf 7084369478396991160372) (lf 17248559293) (lf 17248559293)) (node (lf 15906676933) (lf 1130504672680280102) (lf 15906676933) (lf 15906676933)) (node (lf 3391803) (lf 1153052357631524902) (lf 3391803) (lf 3391803)))) (node (node (node (lf 11208351879) (lf 774706001822973982) (lf 11208351879) (lf 11208351879)) (node (lf 3154468879) (lf 7379481348182792060968) (lf 3154468879) (lf 3154468879)) (node (lf 114912724033677) (lf 7896125303430559924288) (lf 114912724033677) (lf 114912724033677)) (node (lf 16040960233) (lf 6051171642093026263048) (lf 16040960233) (lf 16040960233))) (node (node (lf 1543675923) (lf 918829986596020270) (lf 1543675923) (lf 1543675923)) (node (lf 65424767508531) (lf 7379481350381815316524) (lf 65424767508531) (lf 65424767508531)) (node (lf 14430134423) (lf 9372081019704308629600) (lf 14430134423) (lf 14430134423)) (node (lf 1112522164304265398) (lf 8707610877302113878028) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 1288081174635470862) (lf 1008918473160097859) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 2056363) (lf 810743595673223214) (lf 2056363) (lf 2056363)) (node (lf 15101321431) (lf 1071941932995690510) (lf 15101321431) (lf 15101321431)) (node (lf 3260681) (lf 1153055654958497812) (lf 3260681) (lf 3260681))) (node (node (lf 22542605918217) (lf 7084360459103108497438) (lf 22542605918217) (lf 22542605918217)) (node (lf 112713432342661) (lf 7527172400960118521908) (lf 112713432342661) (lf 112713432342661)) (node (lf 15638257831) (lf 1130517868027969592) (lf 15638257831) (lf 15638257831)) (node (lf 3375437) (lf 9076861034940148318264) (lf 3375437) (lf 3375437))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408225) (lf 9076861061328427384936) (lf 77978150488493595035746308)) (node (lf 128104447402149) (lf 7896071241543333707806) (lf 128104447402149) (lf 128104447402149)) (node (lf 57729796874309) (lf 9298122882434240004148) (lf 57729796874309) (lf 57729796874309)) (node (lf 15906726091) (lf 140754334285892) (lf 15906726091) (lf 15906726091))) (node (node (lf 11476787339) (lf 1134993975838007326) (lf 11476787339) (lf 11476787339)) (node (lf 4362461225) (lf 7527091329569755938856) (lf 4362461225) (lf 4362461225)) (node (lf 53331750412365) (lf 8265060189303468556360) (lf 53331750412365) (lf 53331750412365)) (node (lf 16443662515) (lf 1153011673687425032) (lf 16443662515) (lf 16443662515))) (node (node (lf 10256777031044682629126) (lf 1008905279020490804) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 9076626847213796245654) (lf 819749695416352812) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 12765696389844770111562) (lf 1062934733338279944) (lf 12765696389844770111562) (lf 12765696389844770111562)) (node (lf 2072701) (lf 6789068429939049660430) (lf 2072701) (lf 2072701))) (node (node (lf 29140078370853) (lf 1144031961552699459) (lf 29140078370853) (lf 29140078370853)) (node (lf 1135012671898681516) (lf 7527172397661583638574) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 106994141370981130044981282) (lf 1130511268676403222) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3359007) (lf 9076626836764408348708) (lf 3359007) (lf 3359007)))) (node (node (node (lf 2483134469) (lf 3162479) (lf 2483134469) (lf 2483134469)) (node (lf 90068884478223274941366282) (lf 1008893184392675358) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 128106595131529) (lf 9298059833138968330294) (lf 128106595131529) (lf 128106595131529)) (node (lf 130307900154029) (lf 1130538761970434152) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 918828891447050372) (lf 1144006672784883747) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 8929043885775664726162) (lf 7822320299542938452008) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 102158438002440724053245970) (lf 1135019264605536332) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 134706483601589) (lf 8560226073697495678984) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 118208171532423) (lf 900825483422752832) (lf 118208171532423) (lf 118208171532423)) (node (lf 12416639157) (lf 7822320301741961707564) (lf 12416639157) (lf 12416639157)) (node (lf 1810525) (lf 747682759690207244) (lf 1810525) (lf 1810525)) (node (lf 141304358953199) (lf 8560226076996030562318) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 8412526040113757855906) (lf 7822176178857304195102) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 12819292335) (lf 1135002771931119662) (lf 12819292335) (lf 12819292335)) (node (lf 7047258149) (lf 1044925283906158628) (lf 7047258149) (lf 7047258149)) (node (lf 3326247) (lf 8560118003799113007142) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1105927) (lf 3506557) (lf 1105927) (lf 1105927)) (node (lf 95119232770189) (lf 7084324435803647606824) (lf 95119232770189) (lf 95119232770189)) (node (lf 59929625468997) (lf 9298167919530025418806) (lf 59929625468997) (lf 59929625468997)) (node (lf 69826438094895) (lf 140754334695542) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 1006739465) (lf 963864889196724268) (lf 1006739465) (lf 1006739465)) (node (lf 134702591025317) (lf 8265096200508301541416) (lf 134702591025317) (lf 134702591025317)) (node (lf 121510330671253) (lf 1144031961552699470) (lf 121510330671253) (lf 121510330671253)) (node (lf 7986667575) (lf 7674512144379207122956) (lf 7986667575) (lf 7986667575))) (node (node (lf 1269907) (lf 918844280247222339) (lf 1269907) (lf 1269907)) (node (lf 1548467) (lf 7896161321232462676012) (lf 1548467) (lf 1548467)) (node (lf 1135030266232471756) (lf 140747891376140) (lf 1135030266232471756) (lf 1135030266232471756)) (node (lf 3187075) (lf 9002839851673342902292) (lf 3187075) (lf 3187075))) (node (node (lf 127005875314855) (lf 9371720695450234617886) (lf 127005875314855) (lf 127005875314855)) (node (lf 614467) (lf 7822239241346715402292) (lf 614467) (lf 614467)) (node (lf 15369543845) (lf 1130517866820010022) (lf 15369543845) (lf 15369543845)) (node (lf 3375425) (lf 8707746009480191049784) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1368199) (lf 819744752982736926) (lf 1368199) (lf 1368199)) (node (lf 61026049810471) (lf 7895990182247599030312) (lf 61026049810471) (lf 61026049810471)) (node (lf 121509793800333) (lf 954868679756595264) (lf 121509793800333) (lf 121509793800333)) (node (lf 16040927441) (lf 7674485120582419595272) (lf 16040927441) (lf 16040927441))) (node (node (lf 7748434236364146507923) (lf 1008901984982138926) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 65424633258007) (lf 7895990184446622285868) (lf 65424633258007) (lf 65424633258007)) (node (lf 1108007568553951382) (lf 1130481580922486792) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 7986913337) (lf 8707691942095406694412) (lf 7986913337) (lf 7986913337))) (node (node (lf 14966579343) (lf 116553870327875) (lf 14966579343) (lf 14966579343)) (node (lf 4362575925) (lf 9297969756748374245422) (lf 4362575925) (lf 4362575925)) (node (lf 14967038111) (lf 738675560972320788) (lf 14967038111) (lf 14967038111)) (node (lf 3408145) (lf 1153022669743390742) (lf 3408145) (lf 3408145))) (node (node (lf 7046766631) (lf 7896017198347805163550) (lf 7046766631) (lf 7046766631)) (node (lf 125908377247941) (lf 9371846808334429126708) (lf 125908377247941) (lf 125908377247941)) (node (lf 2023655) (lf 1071957876786708536) (lf 2023655) (lf 2023655)) (node (lf 3539277) (lf 8560226106682844512324) (lf 3539277) (lf 3539277))))) (node (node (node (node (lf 1335429) (lf 3539297) (lf 1153056760107286632) (lf 1335429)) (node (lf 101716168319113) (lf 7527172388865490616350) (lf 101716168319113) (lf 101716168319113)) (node (lf 7047094345) (lf 9372080995515052818484) (lf 7047094345) (lf 7047094345)) (node (lf 9224444023324234301610) (lf 1130533262801600592) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 106507) (lf 774711505823563816) (lf 106507) (lf 106507)) (node (lf 532525) (lf 8264961092519480180776) (lf 532525) (lf 532525)) (node (lf 6510223439) (lf 1135017065582280776) (lf 6510223439) (lf 6510223439)) (node (lf 9224480056519836713138) (lf 8560036922513145774088) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 12282159251) (lf 1144013269854871604) (lf 12282159251) (lf 12282159251)) (node (lf 35737953558581) (lf 9297978762848117375020) (lf 35737953558581) (lf 35737953558581)) (node (lf 2056413) (lf 1098963530357309448) (lf 2056413) (lf 2056413)) (node (lf 114852565098911132447113276) (lf 7674593210272011567118) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 88255274414894044026257412) (lf 1144037461594194016) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 4362592287) (lf 8265042160611307880494) (lf 4362592287) (lf 4362592287)) (node (lf 1876131) (lf 1130534358420930582) (lf 1876131) (lf 1876131)) (node (lf 3490079) (lf 8707800041680603316260) (lf 3490079) (lf 3490079)))) (node (node (node (lf 4630814725) (lf 3342703) (lf 4630814725) (lf 4630814725)) (node (lf 11745452171) (lf 8265096195010743402526) (lf 11745452171) (lf 11745452171)) (node (lf 5302231115) (lf 7896125297933001785398) (lf 5302231115) (lf 5302231115)) (node (lf 16980484301) (lf 1130537662727225452) (lf 16980484301) (lf 16980484301))) (node (node (lf 3154370575) (lf 810742495423397932) (lf 3154370575) (lf 3154370575)) (node (lf 64325255864341) (lf 9371846801737359360040) (lf 64325255864341) (lf 64325255864341)) (node (lf 16309215443) (lf 9298113888429124780108) (lf 16309215443) (lf 16309215443)) (node (lf 134705544077493) (lf 1153035862943596552) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 1237141) (lf 954868679756480547) (lf 1237141) (lf 1237141)) (node (lf 106115288703145) (lf 9371846803936382615596) (lf 106115288703145) (lf 106115288703145)) (node (lf 794717) (lf 1130511268005314572) (lf 794717) (lf 794717)) (node (lf 9445881521099197104318) (lf 1153035863346249742) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 1368103) (lf 9371702681051725103134) (lf 1368103) (lf 1368103)) (node (lf 17114325167) (lf 9298113871936450363438) (lf 17114325167) (lf 17114325167)) (node (lf 7852564549) (lf 1071946881670430756) (lf 7852564549) (lf 7852564549)) (node (lf 3162419) (lf 8560172046994641551398) (lf 3162419) (lf 3162419)))) (node (node (node (lf 1543626759) (lf 3408255) (lf 1543626759) (lf 1543626759)) (node (lf 130303739076749) (lf 7822194198753371848744) (lf 130303739076749) (lf 130303739076749)) (node (lf 100344827939107644646129676) (lf 900825483825446976) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 17114718443) (lf 6789032397843495747592) (lf 17114718443) (lf 17114718443))) (node (node (lf 5435940873) (lf 1135001675037114412) (lf 5435940873) (lf 5435940873)) (node (lf 134702322458773) (lf 9298122875837170237480) (lf 134702322458773) (lf 134702322458773)) (node (lf 1098999269653364884) (lf 9298122900026426048596) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 135805995245751) (lf 6789140486433576091660) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 156136825651220) (lf 1008916278633300040) (lf 156136825651220) (lf 156136825651220)) (node (lf 1564851) (lf 8265105209906579554348) (lf 1564851) (lf 1564851)) (node (lf 8523620447) (lf 747682759824424974) (lf 8523620447) (lf 8523620447)) (node (lf 3350935) (lf 8560226080294565445652) (lf 3350935) (lf 3350935))) (node (node (lf 6715398561535624495238) (lf 7379481342685233922078) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 42336097181701) (lf 7379562419573154644020) (lf 42336097181701) (lf 42336097181701)) (node (lf 7986815079) (lf 1130533259983028262) (lf 7986815079) (lf 7986815079)) (node (lf 3522881) (lf 1153029269094957112) (lf 3522881) (lf 3522881)))) (node (node (node (lf 9740205152082650513412) (lf 900809546275553310) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 131403384971407) (lf 6715425583125804515368) (lf 131403384971407) (lf 131403384971407)) (node (lf 8117504253868195217548) (lf 1144019866924728384) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 17248919761) (lf 9002650693891923230728) (lf 17248919761) (lf 17248919761))) (node (node (lf 10182981059645083369476) (lf 819754099167117364) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 101717107957927) (lf 7084360466799689891884) (lf 101717107957927) (lf 101717107957927)) (node (lf 6510272585) (lf 738675560167014408) (lf 6510272585) (lf 6510272585)) (node (lf 958569) (lf 7674728317161321299980) (lf 958569) (lf 958569))) (node (node (lf 1843393) (lf 138546787237955) (lf 1843393) (lf 1843393)) (node (lf 4094074925) (lf 819750794927980590) (lf 4094074925) (lf 4094074925)) (node (lf 15101321425) (lf 1130504671472320532) (lf 15101321425) (lf 15101321425)) (node (lf 3277077) (lf 8707908120375079010326) (lf 3277077) (lf 3277077))) (node (node (lf 3825541157) (lf 7084369466302363254814) (lf 3825541157) (lf 3825541157)) (node (lf 1026932878649892996) (lf 8265060178308352278580) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 7047028777) (lf 140754334187576) (lf 7047028777) (lf 7047028777)) (node (lf 3539279) (lf 9003056050843736145988) (lf 3539279) (lf 3539279))))) (node (node (node (node (lf 1204363) (lf 3178857) (lf 1153056760912593012) (lf 1204363)) (node (lf 828755251310133384) (lf 9298059819944828796958) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 14027399365) (lf 7822284278442500816950) (lf 14027399365) (lf 14027399365)) (node (lf 68726792233005) (lf 1130538760359821392) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 5167489029) (lf 864783498371137576) (lf 5167489029) (lf 5167489029)) (node (lf 3691421747) (lf 864783492666884136) (lf 3691421747) (lf 3691421747)) (node (lf 123709085556937) (lf 9298122893429356281928) (lf 123709085556937) (lf 123709085556937)) (node (lf 68727329415253) (lf 7674674271766769500168) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 14429708439) (lf 954863187500105782) (lf 14429708439) (lf 14429708439)) (node (lf 4362543159) (lf 864785691690139692) (lf 4362543159) (lf 4362543159)) (node (lf 2056415) (lf 140747891343368) (lf 2056415) (lf 2056415)) (node (lf 9445872513900345000124) (lf 7674674275065304383502) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 99517145063557) (lf 6346436652957855711262) (lf 99517145063557) (lf 99517145063557)) (node (lf 8523341879) (lf 7822338317239982850094) (lf 8523341879) (lf 8523341879)) (node (lf 1990891) (lf 747687708499165220) (lf 1990891) (lf 1990891)) (node (lf 3227941) (lf 1153035864822644772) (lf 3227941) (lf 3227941)))) (node (node (node (lf 13221568645) (lf 3449251) (lf 13221568645) (lf 13221568645)) (node (lf 1417261) (lf 9298122870339612098590) (lf 1417261) (lf 1417261)) (node (lf 15772246155) (lf 954863182198456374) (lf 15772246155) (lf 15772246155)) (node (lf 139104127590573) (lf 1130537662861443182) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 96217938911371) (lf 900814494413422636) (lf 96217938911371) (lf 96217938911371)) (node (lf 93091568025198314593337364) (lf 8265060171711282511912) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 46734814781461) (lf 9371909871923351961676) (lf 46734814781461) (lf 46734814781461)) (node (lf 1103514964915290292) (lf 1153056753664835592) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 1515671) (lf 963875879145463872) (lf 1515671) (lf 1515671)) (node (lf 864792845495992488) (lf 8265060173910305767468) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 761933) (lf 1130531059214909452) (lf 761933) (lf 761933)) (node (lf 141304359002305) (lf 9076861011850404134926) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 88859811120685952419553314) (lf 7084324430306089467934) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 1441187619047702584) (lf 9371909855430677545006) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 16443580645) (lf 140748495478820) (lf 16443580645) (lf 16443580645)) (node (lf 3359031) (lf 9002947947960004640806) (lf 3359031) (lf 3359031)))) (node (node (node (lf 10134560903) (lf 3539327) (lf 10134560903) (lf 10134560903)) (node (lf 1062952877763674252) (lf 9371720700947792756776) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 130305886871749) (lf 9298059838636526469184) (lf 130305886871749) (lf 130305886871749)) (node (lf 17114718383) (lf 9076428662987640897544) (lf 17114718383) (lf 17114718383))) (node (node (lf 663565) (lf 810743601377476654) (lf 663565) (lf 663565)) (node (lf 9002839869819446395028) (lf 9372080988917983051816) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1761367) (lf 9372081013107238862932) (lf 1761367) (lf 1761367)) (node (lf 135805189939383) (lf 9076536751577721241612) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 52228882882575) (lf 112155421147203) (lf 52228882882575) (lf 52228882882575)) (node (lf 1466539) (lf 9371954890327439704108) (lf 1466539) (lf 1466539)) (node (lf 6376054815) (lf 1130517865209397262) (lf 6376054815) (lf 6376054815)) (node (lf 3547567) (lf 9003056024455457079316) (lf 3547567) (lf 3547567))) (node (node (lf 8486322024707295297670) (lf 7895990176750040891422) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 97926681115941660810297348) (lf 7896071253637961613364) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7986798631) (lf 1130538757541249062) (lf 7986798631) (lf 7986798631)) (node (lf 3260741) (lf 9076734934150581715000) (lf 3260741) (lf 3260741)))) (node (node (node (lf 13490004101) (lf 89620801503262) (lf 13490004101) (lf 13490004101)) (node (lf 1071961176664260774) (lf 810740297138339880) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 8707854109071898083468) (lf 9371900858127027437632) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 130857723298000) (lf 7674521149379438624776) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 12147925125) (lf 900818886352986164) (lf 12147925125) (lf 12147925125)) (node (lf 100617327796375) (lf 7822230229749414133804) (lf 100617327796375) (lf 100617327796375)) (node (lf 794709) (lf 828747552714588168) (lf 794709) (lf 794709)) (node (lf 1693418338862825528) (lf 9002947933666353479692) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 319523) (lf 1008922871206674499) (lf 319523) (lf 319523)) (node (lf 8389107757) (lf 7379562416274619760686) (lf 8389107757) (lf 8389107757)) (node (lf 17248821457) (lf 1130531059751780372) (lf 17248821457) (lf 17248821457)) (node (lf 3277079) (lf 7674593222366639472676) (lf 3277079) (lf 3277079))) (node (node (lf 57728185999397) (lf 7896026205547059920926) (lf 57728185999397) (lf 57728185999397)) (node (lf 14430052487) (lf 1008905279020580916) (lf 14430052487) (lf 14430052487)) (node (lf 15638241481) (lf 1130531062973005892) (lf 15638241481) (lf 15638241481)) (node (lf 3211609) (lf 1153051260133146692) (lf 3211609) (lf 3211609)))))) (node (node (node (node (node (lf 548871) (lf 3539291) (lf 9076897076931306881104) (lf 548871)) (node (lf 57728185999369) (lf 7527136360068471586846) (lf 57728185999369) (lf 57728185999369)) (node (lf 15436791942) (lf 9298113875234985246772) (lf 15436791942) (lf 15436791942)) (node (lf 7315742763) (lf 1130537660042870852) (lf 7315742763) (lf 7315742763))) (node (node (lf 9597722763) (lf 1008895937332641822) (lf 9597722763) (lf 9597722763)) (node (lf 3154485289) (lf 9371756729744811786280) (lf 3154485289) (lf 3154485289)) (node (lf 12322920488879407095822) (lf 9371954901322555981888) (lf 12322920488879407095822) (lf 12322920488879407095822)) (node (lf 7852679251) (lf 8560027915313891016712) (lf 7852679251) (lf 7852679251))) (node (node (lf 1237015) (lf 963869287243235380) (lf 1237015) (lf 1237015)) (node (lf 7010591510958326464662) (lf 7084369473998944649260) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 761931) (lf 1130517864806744072) (lf 761931) (lf 761931)) (node (lf 2089211) (lf 1153049057351761932) (lf 2089211) (lf 2089211))) (node (node (lf 1400995) (lf 1008923970718318659) (lf 1400995) (lf 1400995)) (node (lf 12685058221) (lf 8265006131814288850990) (lf 12685058221) (lf 12685058221)) (node (lf 827427) (lf 140754333892628) (lf 827427) (lf 827427)) (node (lf 3473693) (lf 7674674287159932289060) (lf 3473693) (lf 3473693)))) (node (node (node (lf 2483101701) (lf 3244397) (lf 2483101701) (lf 2483101701)) (node (lf 1044936279962452104) (lf 9371864810638310735902) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 15638012041) (lf 900819986267308086) (lf 15638012041) (lf 15638012041)) (node (lf 15906726061) (lf 1071984265065775208) (lf 15906726061) (lf 15906726061))) (node (node (lf 112159649513604) (lf 1008898686447255592) (lf 112159649513604) (lf 112159649513604)) (node (lf 12282388627) (lf 9371810772940340330536) (lf 12282388627) (lf 12282388627)) (node (lf 1728595) (lf 954875276826361932) (lf 1728595) (lf 1728595)) (node (lf 68727329169461) (lf 8560172030501967134728) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 118208171532435) (lf 1135007169977540662) (lf 118208171532435) (lf 118208171532435)) (node (lf 4362543145) (lf 9371810775139363586092) (lf 4362543145) (lf 4362543145)) (node (lf 2056395) (lf 698140415009931276) (lf 2056395) (lf 2056395)) (node (lf 14093884496544902398014) (lf 7674728318260832927758) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 125905692565637) (lf 7379454321087469649950) (lf 125905692565637) (lf 125905692565637)) (node (lf 12953575599) (lf 954858784151945262) (lf 12953575599) (lf 12953575599)) (node (lf 7315726437) (lf 1130511269615927332) (lf 7315726437) (lf 7315726437)) (node (lf 3211559) (lf 1153055656032239652) (lf 3211559) (lf 3211559)))) (node (node (node (lf 13221666949) (lf 3416479) (lf 13221666949) (lf 13221666949)) (node (lf 7315234853) (lf 6420241649148895789096) (lf 7315234853) (lf 7315234853)) (node (lf 59928820162629) (lf 9298113876334496874550) (lf 59928820162629) (lf 59928820162629)) (node (lf 69826438324303) (lf 140753864188020) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 95668115988618) (lf 94563235029036) (lf 95668115988618) (lf 95668115988618)) (node (lf 103916265447589) (lf 1008898681950814248) (lf 103916265447589) (lf 103916265447589)) (node (lf 134704470319301) (lf 1144030862041055310) (lf 134704470319301) (lf 134704470319301)) (node (lf 8523800679) (lf 9076437672385918910476) (lf 8523800679) (lf 8523800679))) (node (node (lf 1515657) (lf 1144019869408149568) (lf 1515657) (lf 1515657)) (node (lf 417835) (lf 1008900880974069804) (lf 417835) (lf 417835)) (node (lf 14832804045) (lf 1130537656284774412) (lf 14832804045) (lf 14832804045)) (node (lf 17248821441) (lf 8560027921910960783380) (lf 17248821441) (lf 17248821441))) (node (node (lf 96218610196615) (lf 7895981169550786134046) (lf 96218610196615) (lf 96218610196615)) (node (lf 17248559289) (lf 7379517383576880857140) (lf 17248559289) (lf 17248559289)) (node (lf 15906676901) (lf 882796796832153638) (lf 15906676901) (lf 15906676901)) (node (lf 3506491) (lf 1153056755678101542) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1171591) (lf 783715955963707422) (lf 1171591) (lf 1171591)) (node (lf 3154436111) (lf 7527055300772736909352) (lf 3154436111) (lf 3154436111)) (node (lf 121510062301325) (lf 8265060184905422045248) (lf 121510062301325) (lf 121510062301325)) (node (lf 17248936173) (lf 6124958618387998687240) (lf 17248936173) (lf 17248936173))) (node (node (lf 5570207763) (lf 95668451000366) (lf 5570207763) (lf 5570207763)) (node (lf 31339772698647) (lf 7527055302971760164908) (lf 31339772698647) (lf 31339772698647)) (node (lf 16577716439) (lf 698134917183275016) (lf 16577716439) (lf 16577716439)) (node (lf 1144050110474928310) (lf 7231952416195958210572) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 10551960982613777367054) (lf 1135019267223158860) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 2056347) (lf 7822230230848925761582) (lf 2056347) (lf 2056347)) (node (lf 17114603743) (lf 1130534357884059662) (lf 17114603743) (lf 17114603743)) (node (lf 3293449) (lf 7674584207470803320854) (lf 3293449) (lf 3293449))) (node (node (lf 57727112241189) (lf 7379508364282998194206) (lf 57727112241189) (lf 57727112241189)) (node (lf 125908377215173) (lf 900818886755680308) (lf 125908377215173) (lf 125908377215173)) (node (lf 16577847527) (lf 1044936279022436408) (lf 16577847527) (lf 16577847527)) (node (lf 3391821) (lf 9076897063737167347768) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 1106053) (lf 3473761) (lf 1153051262549065832) (lf 1106053)) (node (lf 101716168335497) (lf 8265006123018195828766) (lf 101716168335497) (lf 101716168335497)) (node (lf 7047028805) (lf 9371909858729212428340) (lf 7047028805) (lf 7047028805)) (node (lf 15906726059) (lf 1044949473161969744) (lf 15906726059) (lf 15906726059))) (node (node (lf 13624270987) (lf 1144003926154002462) (lf 13624270987) (lf 13624270987)) (node (lf 385065) (lf 819747496393097256) (lf 385065) (lf 385065)) (node (lf 5436465229) (lf 9371864833728054919240) (lf 5436465229) (lf 5436465229)) (node (lf 16577880275) (lf 6789149491433807593480) (lf 16577880275) (lf 16577880275))) (node (node (lf 10256777044238822162438) (lf 1135006073083625524) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 9076653869361651826838) (lf 7822239236948668891180) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1827037) (lf 1130533257969762312) (lf 1827037) (lf 1827037)) (node (lf 14020088513050675347516) (lf 9002677718788222386190) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 88253503491431971867082756) (lf 1135030259721961507) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1564735) (lf 900815588220796974) (lf 1564735) (lf 1564735)) (node (lf 1892581) (lf 1130517865746268182) (lf 1892581) (lf 1892581)) (node (lf 3408159) (lf 7674728330355460833316) (lf 3408159) (lf 3408159)))) (node (node (node (lf 4630618117) (lf 3244399) (lf 4630618117) (lf 4630618117)) (node (lf 11745468587) (lf 1134993975838097438) (lf 11745468587) (lf 11745468587)) (node (lf 128107132035209) (lf 9371846809433940754486) (lf 128107132035209) (lf 128107132035209)) (node (lf 16980484325) (lf 140754334580840) (lf 16980484325) (lf 16980484325))) (node (node (lf 112161729912964) (lf 1144006675268616232) (lf 112161729912964) (lf 112161729912964)) (node (lf 1482805) (lf 7896107275837910876200) (lf 1482805) (lf 1482805)) (node (lf 14430150867) (lf 1144026463994495052) (lf 14430150867) (lf 14430150867)) (node (lf 139104664461525) (lf 8781587002582412951560) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 118209782210711) (lf 918839888039215168) (lf 118209782210711) (lf 118209782210711)) (node (lf 106115288719529) (lf 7896107278036934131756) (lf 106115288719529) (lf 106115288719529)) (node (lf 6510321749) (lf 1130494775330652172) (lf 6510321749) (lf 6510321749)) (node (lf 9445881521099734106334) (lf 8781587005880947834894) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 8412490009117514285188) (lf 7895963155152276619294) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 12819292319) (lf 1144009971320078382) (lf 12819292319) (lf 12819292319)) (node (lf 7852630117) (lf 1130531060825522212) (lf 7852630117) (lf 7852630117)) (node (lf 3260715) (lf 9002839861568947552294) (lf 3260715) (lf 3260715)))) (node (node (node (lf 1006706695) (lf 3539325) (lf 1006706695) (lf 1006706695)) (node (lf 130303739125925) (lf 7379472340983537303592) (lf 130303739125925) (lf 130303739125925)) (node (lf 59928551661581) (lf 9371954895824997842998) (lf 59928551661581) (lf 59928551661581)) (node (lf 13503584176538450182222) (lf 5239505895649074839560) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 122893) (lf 1008900880973791267) (lf 122893) (lf 122893)) (node (lf 134702591025301) (lf 9298113868637915480104) (lf 134702591025301) (lf 134702591025301)) (node (lf 134704470204565) (lf 1135030259721961550) (lf 134704470204565) (lf 134704470204565)) (node (lf 69826975031351) (lf 8707529812508821061644) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1269899) (lf 109956397858883) (lf 1269899) (lf 1269899)) (node (lf 1548459) (lf 8265096202707324796972) (lf 1548459) (lf 1548459)) (node (lf 1826911) (lf 698139315632504846) (lf 1826911) (lf 1826911)) (node (lf 3195139) (lf 1153022669609173012) (lf 3195139) (lf 3195139))) (node (node (lf 100617059360903) (lf 6641611579735509680158) (lf 100617059360903) (lf 100617059360903)) (node (lf 680003) (lf 7896026217641687826484) (lf 680003) (lf 680003)) (node (lf 9003074085041038983332) (lf 1044926383417786406) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3408193) (lf 8781532985775163473976) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1122313) (lf 819741998096760862) (lf 1122313) (lf 1122313)) (node (lf 61026049777679) (lf 8264925063722461151272) (lf 61026049777679) (lf 61026049777679)) (node (lf 130305886822541) (lf 963875879145553984) (lf 130305886822541) (lf 130305886822541)) (node (lf 17248936145) (lf 8559928836122088685576) (lf 17248936145) (lf 17248936145))) (node (node (lf 1220629) (lf 1008901980485607470) (lf 1220629) (lf 1220629)) (node (lf 65424633159703) (lf 8264925065921484406828) (lf 65424633159703) (lf 65424633159703)) (node (lf 6510272597) (lf 698139315229851656) (lf 6510272597) (lf 6510272597)) (node (lf 974953) (lf 9002839847275296391180) (lf 974953) (lf 974953))) (node (node (lf 8191210140077751713934) (lf 117658683621454) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 4362575917) (lf 7084369475098456277038) (lf 4362575917) (lf 4362575917)) (node (lf 17114587295) (lf 1130493676355878932) (lf 17114587295) (lf 17114587295)) (node (lf 3457297) (lf 7674728322658879438870) (lf 3457297) (lf 3457297))) (node (node (lf 31338833174537) (lf 8264952079822667284510) (lf 31338833174537) (lf 31338833174537)) (node (lf 117111747289221) (lf 918833285265195060) (lf 117111747289221) (lf 117111747289221)) (node (lf 16577781927) (lf 1130534360702631992) (lf 16577781927) (lf 16577781927)) (node (lf 3359055) (lf 8707800059272789360708) (lf 3359055) (lf 3359055))))) (node (node (node (node (lf 1138823) (lf 3162467) (lf 9076870070726705397868) (lf 1138823)) (node (lf 128105521160357) (lf 900806792127774750) (lf 128105521160357) (lf 128105521160357)) (node (lf 5436416009) (lf 7379562420672666271798) (lf 5436416009) (lf 5436416009)) (node (lf 1941613) (lf 1071971070926241872) (lf 1941613) (lf 1941613))) (node (node (lf 368653) (lf 783718705078321192) (lf 368653) (lf 368653)) (node (lf 532521) (lf 9371765736944066543656) (lf 532521) (lf 532521)) (node (lf 5436448841) (lf 1144024264971239496) (lf 5436448841) (lf 5436448841)) (node (lf 2007157) (lf 9002758780282980319240) (lf 2007157) (lf 2007157))) (node (node (lf 14429642899) (lf 864791194952532022) (lf 14429642899) (lf 14429642899)) (node (lf 31339772813353) (lf 9371765739143089799212) (lf 31339772813353) (lf 31339772813353)) (node (lf 1810587) (lf 1130537656016338952) (lf 1810587) (lf 1810587)) (node (lf 141304224719085) (lf 8560036925811680657422) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 99517413531813) (lf 1144037459110920259) (lf 99517413531813) (lf 99517413531813)) (node (lf 8523358271) (lf 9298059828740921819182) (lf 8523358271) (lf 8523358271)) (node (lf 1925351) (lf 1130537656955863062) (lf 1925351) (lf 1925351)) (node (lf 3522847) (lf 8781587017975575740452) (lf 3522847) (lf 3522847)))) (node (node (node (lf 9463472261) (lf 3482023) (lf 9463472261) (lf 9463472261)) (node (lf 15772016811) (lf 9298113863140357341214) (lf 15772016811) (lf 15772016811)) (node (lf 99740291179273090748661770) (lf 8265060179407863906358) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16980484269) (lf 140753327054956) (lf 16980484269) (lf 16980484269))) (node (node (lf 5301854223) (lf 819749701120606252) (lf 5301854223) (lf 5301854223)) (node (lf 64324987297813) (lf 918826688195428392) (lf 64324987297813) (lf 64324987297813)) (node (lf 14430134419) (lf 9371900864724097204300) (lf 14430134419) (lf 14430134419)) (node (lf 1135041812513980628) (lf 1153049057083326472) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 10134659209) (lf 954868685058244672) (lf 10134659209) (lf 10134659209)) (node (lf 12953526453) (lf 918828887218683948) (lf 12953526453) (lf 12953526453)) (node (lf 8389369941) (lf 936833944040112140) (lf 8389369941) (lf 8389369941)) (node (lf 9408965512754617893054) (lf 9003056021156922195982) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 30239724216359) (lf 6420241643651337650206) (lf 30239724216359) (lf 30239724216359)) (node (lf 17114325151) (lf 9371900848231422787630) (lf 17114325151) (lf 17114325151)) (node (lf 7852564517) (lf 1130534359360454692) (lf 7852564517) (lf 7852564517)) (node (lf 3391797) (lf 8560226090190170095654) (lf 3391797) (lf 3391797)))) (node (node (node (lf 2617368583) (lf 3441023) (lf 2617368583) (lf 2617368583)) (node (lf 846771849111306380) (lf 7895981175048344272936) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 114912724082885) (lf 7822320312737077985344) (lf 114912724082885) (lf 114912724082885)) (node (lf 16040943791) (lf 7674476113383164837896) (lf 16040943791) (lf 16040943791))) (node (node (lf 663567) (lf 1144008871808172067) (lf 663567) (lf 663567)) (node (lf 6936804533563976614036) (lf 9371909852132142661672) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1098995421161226388) (lf 9371909876321398472788) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 140204310323415) (lf 7674584201973245181964) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 156136825651212) (lf 1135017068199903304) (lf 156136825651212) (lf 156136825651212)) (node (lf 1564843) (lf 9298122878036193493036) (lf 1564843) (lf 1564843)) (node (lf 6510338079) (lf 882790748645785614) (lf 6510338079) (lf 6510338079)) (node (lf 3449251) (lf 9002947938064399990804) (lf 3449251) (lf 3449251))) (node (node (lf 8486322024707362447522) (lf 7527055295275178770462) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 97926681115943860034904130) (lf 7527136372163099492404) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 7047274535) (lf 1071947981182058534) (lf 7047274535) (lf 7047274535)) (node (lf 3547567) (lf 8560226100085774745656) (lf 3547567) (lf 3547567)))) (node (node (node (lf 11342520455) (lf 900806791725080606) (lf 11342520455) (lf 11342520455)) (node (lf 105015105872015) (lf 7084360464600666636328) (lf 105015105872015) (lf 105015105872015)) (node (lf 8707800064226900869260) (lf 7896161332227578953792) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 17248886993) (lf 9076437670186895654920) (lf 17248886993) (lf 17248886993))) (node (node (lf 12147925139) (lf 864790095440904244) (lf 12147925139) (lf 12147925139)) (node (lf 105015777091751) (lf 7379508371979579588652) (lf 105015777091751) (lf 105015777091751)) (node (lf 794711) (lf 1130493675550572552) (lf 794711) (lf 794711)) (node (lf 7852597305) (lf 8560172032700990390284) (lf 7852597305) (lf 7852597305))) (node (node (lf 15033958558) (lf 139646433083459) (lf 15033958558) (lf 15033958558)) (node (lf 499765) (lf 7896026214343152943150) (lf 499765) (lf 499765)) (node (lf 17248821471) (lf 882790749048438804) (lf 17248821471) (lf 17248821471)) (node (lf 3326229) (lf 9076861016248450646038) (lf 3326229) (lf 3326229))) (node (node (lf 2751766537) (lf 7379517371482252951582) (lf 2751766537) (lf 2751766537)) (node (lf 1026937276696404100) (lf 9371864822732938641460) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 13282128667113555558440) (lf 936856485035114564) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3342675) (lf 9076843027138708570180) (lf 3342675) (lf 3342675))))) (node (node (node (node (lf 1335435) (lf 3211625) (lf 1335435) (lf 1335435)) (node (lf 1044936279962468516) (lf 9371846796239801221150) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 15638012101) (lf 7896071254737473241142) (lf 15638012101) (lf 15638012101)) (node (lf 13429788191944845590572) (lf 140751448268880) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 5167751181) (lf 918826693899681832) (lf 5167751181) (lf 5167751181)) (node (lf 92487031301390908245950482) (lf 7822284270745919422504) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 14027432137) (lf 9371909869724328706120) (lf 14027432137) (lf 14027432137)) (node (lf 8389566565) (lf 8560117987306438590472) (lf 8389566565) (lf 8389566565))) (node (node (lf 12282159239) (lf 963870386754863158) (lf 12282159239) (lf 12282159239)) (node (lf 3825655849) (lf 7822284272944942678060) (lf 3825655849) (lf 3825655849)) (node (lf 1826971) (lf 140754333794312) (lf 1826971) (lf 1826971)) (node (lf 9445872513899808129212) (lf 8560117990604973473806) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 125906229469349) (lf 6420223629252828135454) (lf 125906229469349) (lf 125906229469349)) (node (lf 4228243487) (lf 7896125293534955274286) (lf 4228243487) (lf 4228243487)) (node (lf 1925283) (lf 1130494776941264932) (lf 1925283) (lf 1925283)) (node (lf 3260709) (lf 8707908128071660404772) (lf 3260709) (lf 3260709)))) (node (node (node (lf 10000375941) (lf 3187075) (lf 10000375941) (lf 10000375941)) (node (lf 3020251173) (lf 9371909846634584522782) (lf 3020251173) (lf 3020251173)) (node (lf 128656552321162) (lf 963870381587415094) (lf 128656552321162) (lf 128656552321162)) (node (lf 130307497500845) (lf 1108016360619688046) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 96217938911367) (lf 900814488306475052) (lf 96217938911367) (lf 96217938911367)) (node (lf 101716973740197) (lf 9298077839840896450600) (lf 101716973740197) (lf 101716973740197)) (node (lf 7852433477) (lf 9298167931624653324364) (lf 7852433477) (lf 7852433477)) (node (lf 9298262528114529304756) (lf 6789041407241773760524) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 12416376969) (lf 1008911880586788928) (lf 12416376969) (lf 12416376969)) (node (lf 516157) (lf 9298077842039919706156) (lf 516157) (lf 516157)) (node (lf 1024093) (lf 1062934733606715404) (lf 1024093) (lf 1024093)) (node (lf 17249067233) (lf 1153052356020912142) (lf 17249067233) (lf 17249067233))) (node (node (lf 88859811084653856798556166) (lf 7379472335485979164702) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12953575609) (lf 9298167915131978907694) (lf 12953575609) (lf 12953575609)) (node (lf 15638241477) (lf 140748495216676) (lf 15638241477) (lf 15638241477)) (node (lf 3408183) (lf 1153035864956862502) (lf 3408183) (lf 3408183)))) (node (node (node (lf 11208302727) (lf 98966985793588) (lf 11208302727) (lf 11208302727)) (node (lf 8707709974640019669132) (lf 6641611585233067819048) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 112713566560397) (lf 9371846814931498893376) (lf 112713566560397) (lf 112713566560397)) (node (lf 140203773485231) (lf 1152998479547695112) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 663561) (lf 819750800632234030) (lf 663561) (lf 663561)) (node (lf 9002857884217955877012) (lf 6641611587432091074604) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 7986667543) (lf 9298167937122211463254) (lf 7986667543) (lf 7986667543)) (node (lf 1144050111280365782) (lf 1153011673955860492) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 1288063580368977934) (lf 954875276826345539) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 1466523) (lf 9372080991117006307372) (lf 1466523) (lf 1466523)) (node (lf 8523604047) (lf 1044920335231418382) (lf 8523604047) (lf 8523604047)) (node (lf 3383707) (lf 9076843000750429503508) (lf 3383707) (lf 3383707))) (node (node (lf 1384489) (lf 8264925058224903012382) (lf 1384489) (lf 1384489)) (node (lf 97926681115943859833552900) (lf 8265006135112823734324) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16040927463) (lf 140748629696550) (lf 16040927463) (lf 16040927463)) (node (lf 3293509) (lf 9003056044246666379320) (lf 3293509) (lf 3293509)))) (node (node (node (lf 13490266249) (lf 86866653634590) (lf 13490266249) (lf 13490266249)) (node (lf 1071952929991475342) (lf 7822230227550390878248) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 61028331806735) (lf 8265105220901695832128) (lf 61028331806735) (lf 61028331806735)) (node (lf 140753462198480) (lf 6125057697579801018376) (lf 140753462198480) (lf 140753462198480))) (node (node (lf 14295408773) (lf 918833290969448500) (lf 14295408773) (lf 14295408773)) (node (lf 135801968418983) (lf 7896017206044386557996) (lf 135801968418983) (lf 135801968418983)) (node (lf 696393) (lf 1130504670667014152) (lf 696393) (lf 696393)) (node (lf 2056315) (lf 9076734909961325903884) (lf 2056315) (lf 2056315))) (node (node (lf 352291) (lf 1135023665269669972) (lf 352291) (lf 352291)) (node (lf 1024061) (lf 7527136368864564609070) (lf 1024061) (lf 1024061)) (node (lf 1153045214564942032) (lf 1062934734143586324) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3293463) (lf 8560036937906308562980) (lf 3293463) (lf 3293463))) (node (node (lf 57727112224777) (lf 8264961087021922041886) (lf 57727112224777) (lf 57727112224777)) (node (lf 15436792008) (lf 1135006070466002996) (lf 15436792008) (lf 15436792008)) (node (lf 15638241449) (lf 1062957274601717828) (lf 15638241449) (lf 15638241449)) (node (lf 3359067) (lf 1153055658179723332) (lf 3359067) (lf 3359067)))))) (node (node (node (node (node (lf 548875) (lf 3318163) (lf 1153055658985029712) (lf 548875)) (node (lf 101716168335525) (lf 864777995108745246) (lf 101716168335525) (lf 101716168335525)) (node (lf 1646665) (lf 9371900851529957670964) (lf 1646665) (lf 1646665)) (node (lf 7449960523) (lf 1130538759554515012) (lf 7449960523) (lf 7449960523))) (node (node (lf 11476770955) (lf 1008893184392585246) (lf 11476770955) (lf 11476770955)) (node (lf 4362461229) (lf 7084369471799921393704) (lf 4362461229) (lf 4362461229)) (node (lf 1712209) (lf 9372081002112122585152) (lf 1712209) (lf 1712209)) (node (lf 16577896691) (lf 9002749773083725561864) (lf 16577896691) (lf 16577896691))) (node (node (lf 30238650327059) (lf 963869282075697204) (lf 30238650327059) (lf 30238650327059)) (node (lf 9076653869361651925158) (lf 7379517379178834346028) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 778315) (lf 1044920334828765192) (lf 778315) (lf 778315)) (node (lf 2056435) (lf 9076861010750892507148) (lf 2056435) (lf 2056435))) (node (node (lf 1466531) (lf 1135024764781297750) (lf 1466531) (lf 1466531)) (node (lf 16980091061) (lf 9298023799943902789678) (lf 16980091061) (lf 16980091061)) (node (lf 876611) (lf 1130494776001740822) (lf 876611) (lf 876611)) (node (lf 3490077) (lf 8560118002699601379364) (lf 3490077) (lf 3490077)))) (node (node (node (lf 4630585349) (lf 3309933) (lf 4630585349) (lf 4630585349)) (node (lf 1400875) (lf 954849988058923038) (lf 1400875) (lf 1400875)) (node (lf 128107132035269) (lf 7896107283534492270646) (lf 128107132035269) (lf 128107132035269)) (node (lf 139104127639757) (lf 1130534363923857512) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 918828891447050372) (lf 1008898681950724136) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 16308953267) (lf 7527172394363048755240) (lf 16308953267) (lf 16308953267)) (node (lf 5839167571) (lf 963882476215320652) (lf 5839167571) (lf 5839167571)) (node (lf 139104664576213) (lf 9002893888271801679880) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 118209782145171) (lf 1144014371850010678) (lf 118209782145171) (lf 118209782145171)) (node (lf 106115288719541) (lf 7527172396562072010796) (lf 106115288719541) (lf 106115288719541)) (node (lf 1663131) (lf 738675560435449868) (lf 1663131) (lf 1663131)) (node (lf 14093884496544365527102) (lf 8560172033800502018062) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 125906229436549) (lf 7527028273677414498334) (lf 125906229436549) (lf 125906229436549)) (node (lf 12953575583) (lf 963865983540903982) (lf 12953575583) (lf 12953575583)) (node (lf 7852597349) (lf 936838892849070116) (lf 7852597349) (lf 7852597349)) (node (lf 3260711) (lf 7231952430489609371686) (lf 3260711) (lf 3260711)))) (node (node (node (lf 13221798021) (lf 3441021) (lf 13221798021) (lf 13221798021)) (node (lf 7315234829) (lf 6641602578033813061672) (lf 7315234829) (lf 7315234829)) (node (lf 44535388872717) (lf 8265105215404137693238) (lf 44535388872717) (lf 44535388872717)) (node (lf 69826438291535) (lf 140754334679156) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 95668115988614) (lf 954857689941966892) (lf 95668115988614) (lf 95668115988614)) (node (lf 134702859493557) (lf 1134999473396236328) (lf 134702859493557) (lf 134702859493557)) (node (lf 117112149942421) (lf 1008923970718318670) (lf 117112149942421) (lf 117112149942421)) (node (lf 8523800663) (lf 1152999579327774732) (lf 8523800663) (lf 8523800663))) (node (node (lf 101165137297544) (lf 1144019866924638272) (lf 101165137297544) (lf 101165137297544)) (node (lf 11585104751533025017898) (lf 1135001672419491884) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 16980353237) (lf 1107970729880502284) (lf 16980353237) (lf 16980353237)) (node (lf 1157564759124213952) (lf 7231952420594004721684) (lf 1157564759124213952) (lf 1157564759124213952))) (node (node (lf 127005338443943) (lf 8264916051025648255006) (lf 127005338443943) (lf 127005338443943)) (node (lf 1153027620231151800) (lf 7527091336166825705524) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16443547845) (lf 1130511269750145062) (lf 16443547845) (lf 16443547845)) (node (lf 3522875) (lf 7674728341350577111096) (lf 3522875) (lf 3522875)))) (node (node (node (lf 11208417415) (lf 810737553727979550) (lf 11208417415) (lf 11208417415)) (node (lf 7449468967) (lf 783718699374067752) (lf 7449468967) (lf 7449468967)) (node (lf 130306155323533) (lf 9298077853035035983936) (lf 130306155323533) (lf 130306155323533)) (node (lf 16040960209) (lf 6789041405042750504968) (lf 16040960209) (lf 16040960209))) (node (node (lf 12013707411) (lf 954858784151855150) (lf 12013707411) (lf 12013707411)) (node (lf 65424767508519) (lf 783720898397323308) (lf 65424767508519) (lf 65424767508519)) (node (lf 14967038103) (lf 1130480481410842632) (lf 14967038103) (lf 14967038103)) (node (lf 7986913385) (lf 7674674273965792755724) (lf 7986913385) (lf 7986913385))) (node (node (lf 10671546511) (lf 1135019264605519939) (lf 10671546511) (lf 10671546511)) (node (lf 9224227824150015983770) (lf 7896017207143898185774) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 15101321375) (lf 1130537656418992142) (lf 15101321375) (lf 15101321375)) (node (lf 3326217) (lf 7231952421693516349462) (lf 3326217) (lf 3326217))) (node (node (lf 3825541159) (lf 810734799580200990) (lf 3825541159) (lf 3825541159)) (node (lf 117111478853765) (lf 8265042163909842763828) (lf 117111478853765) (lf 117111478853765)) (node (lf 1958119) (lf 1130531062167699512) (lf 1958119) (lf 1958119)) (node (lf 3457357) (lf 1153055657374416952) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 1138821) (lf 3490145) (lf 9076897090125446414440) (lf 1138821)) (node (lf 128105521160359) (lf 9298023791147809767454) (lf 128105521160359) (lf 128105521160359)) (node (lf 4899512329) (lf 9298167918430513791028) (lf 4899512329) (lf 4899512329)) (node (lf 16040943819) (lf 1130531063778312272) (lf 16040943819) (lf 16040943819))) (node (node (lf 7453250302387237781643) (lf 1144001175226966046) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 532527) (lf 7822239234749645635624) (lf 532527) (lf 532527)) (node (lf 53331750412361) (lf 954873077803106376) (lf 53331750412361) (lf 53331750412361)) (node (lf 16577880243) (lf 7231871349203642138632) (lf 16577880243) (lf 16577880243))) (node (node (lf 84023517546408279781031942) (lf 1135006070465912884) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 9076653868811560468630) (lf 7896026213243641315372) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1810643) (lf 1071941932593037320) (lf 1810643) (lf 1810643)) (node (lf 14020088513050675216444) (lf 6125057700878335901710) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 88255274378863047984037892) (lf 1135030262339436640) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 4362592311) (lf 7822320302841473335342) (lf 4362592311) (lf 4362592311)) (node (lf 1925349) (lf 1130531059885998102) (lf 1925349) (lf 1925349)) (node (lf 3440927) (lf 8560172045895129923620) (lf 3440927) (lf 3440927)))) (node (node (node (lf 2483200005) (lf 3285391) (lf 2483200005) (lf 2483200005)) (node (lf 11611234443) (lf 1144001175227056158) (lf 11611234443) (lf 11611234443)) (node (lf 1044949476249731208) (lf 918834384776822838) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 15906676941) (lf 1071986464089030764) (lf 15906676941) (lf 15906676941))) (node (node (lf 1171471) (lf 783720904101576748) (lf 1171471) (lf 1171471)) (node (lf 31339638464533) (lf 8265042157312772997160) (lf 31339638464533) (lf 31339638464533)) (node (lf 16309199059) (lf 7896161338824648720460) (lf 16309199059) (lf 16309199059)) (node (lf 139104664461493) (lf 9002947931467330224136) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 118209782145159) (lf 918839882200670272) (lf 118209782145159) (lf 118209782145159)) (node (lf 12953526455) (lf 8265042159511796252716) (lf 12953526455) (lf 12953526455)) (node (lf 6510321741) (lf 828747552983023628) (lf 6510321741) (lf 6510321741)) (node (lf 9445881521099734106302) (lf 9002947934765865107470) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 8412526037914533249156) (lf 8264898036627138740254) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 17114325175) (lf 7896161322331974303790) (lf 17114325175) (lf 17114325175)) (node (lf 7315693637) (lf 1062939682415673380) (lf 7315693637) (lf 7315693637)) (node (lf 3326251) (lf 9076626837863919976486) (lf 3326251) (lf 3326251)))) (node (node (node (lf 1543577607) (lf 3359103) (lf 1543577607) (lf 1543577607)) (node (lf 103915460010125) (lf 7527046293573482151976) (lf 103915460010125) (lf 103915460010125)) (node (lf 100344237589254090412032012) (lf 9372080996614564446262) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 13503584176538450182190) (lf 5460866824533992112136) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 5435940877) (lf 1008900885470511148) (lf 5435940877) (lf 5435940877)) (node (lf 103915996881045) (lf 9371900844932887904296) (lf 103915996881045) (lf 103915996881045)) (node (lf 1098999269653364932) (lf 1144037459110920270) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 140204310421719) (lf 7674521151578461880332) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 156134677839884) (lf 954873077803057219) (lf 156134677839884) (lf 156134677839884)) (node (lf 1548443) (lf 9298113870836938735660) (lf 1548443) (lf 1548443)) (node (lf 6510338135) (lf 1130485979371716622) (lf 6510338135) (lf 6510338135)) (node (lf 3219847) (lf 7674728321559367811092) (lf 3219847) (lf 3219847))) (node (node (lf 127005875364007) (lf 6715398556030482104350) (lf 127005875364007) (lf 127005875364007)) (node (lf 1613893) (lf 8264961099116549947444) (lf 1613893) (lf 1613893)) (node (lf 1892455) (lf 1130531060959739942) (lf 1892455) (lf 1892455)) (node (lf 3440961) (lf 9002893914660080746552) (lf 3440961) (lf 3440961)))) (node (node (node (lf 2751537159) (lf 864780749256523806) (lf 2751537159) (lf 2751537159)) (node (lf 96218744414351) (lf 9297942731852075089960) (lf 96218744414351) (lf 96218744414351)) (node (lf 130306960629901) (lf 1008911876090347584) (lf 130306960629901) (lf 130306960629901)) (node (lf 17248919785) (lf 8707502788712033533960) (lf 17248919785) (lf 17248919785))) (node (node (lf 3556941829) (lf 1135002774548742190) (lf 3556941829) (lf 3556941829)) (node (lf 93696104730989123407855654) (lf 9297942734051098345516) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 5839167561) (lf 1130484879457419272) (lf 5839167561) (lf 5839167561)) (node (lf 7986815033) (lf 9076626823570268815372) (lf 7986815033) (lf 7986815033))) (node (node (lf 1581215) (lf 117653516173379) (lf 1581215) (lf 1581215)) (node (lf 532541) (lf 7379517380278345973806) (lf 532541) (lf 532541)) (node (lf 1843297) (lf 747682760227078164) (lf 1843297) (lf 1843297)) (node (lf 3178773) (lf 8560172038198548529174) (lf 3178773) (lf 3178773))) (node (node (lf 57728185999399) (lf 9297969747952281223198) (lf 57728185999399) (lf 57728185999399)) (node (lf 1026937276964864197) (lf 7822338320538517733428) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 1892519) (lf 1130537659237564472) (lf 1892519) (lf 1892519)) (node (lf 3408207) (lf 9002947964452679057476) (lf 3408207) (lf 3408207))))) (node (node (node (node (lf 1204359) (lf 3228003) (lf 9076897092324469669996) (lf 1204359)) (node (lf 128104447385737) (lf 7896107270340352737310) (lf 128104447385737) (lf 128104447385737)) (node (lf 57729796874249) (lf 7527136373262611120182) (lf 57729796874249) (lf 57729796874249)) (node (lf 68726792478797) (lf 1130534362313244752) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 630797) (lf 810740302842593320) (lf 630797) (lf 630797)) (node (lf 1369129474180087848) (lf 7379562412976084877352) (lf 1369129474180087848) (lf 1369129474180087848)) (node (lf 6510223437) (lf 9298113886230101524552) (lf 6510223437) (lf 6510223437)) (node (lf 8389566579) (lf 1153012773199069192) (lf 8389566579) (lf 8389566579))) (node (node (lf 10671546503) (lf 864791188510081078) (lf 10671546503) (lf 10671546503)) (node (lf 3825655861) (lf 7379562415175108132908) (lf 3825655861) (lf 3825655861)) (node (lf 1827027) (lf 1107970729612066824) (lf 1827027) (lf 1827027)) (node (lf 9445872513900345131228) (lf 1153012773601722382) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 95119098552453) (lf 1144052854756982908) (lf 95119098552453) (lf 95119098552453)) (node (lf 4228309039) (lf 9371846805035894243374) (lf 4228309039) (lf 4228309039)) (node (lf 1990887) (lf 1130538756467507222) (lf 1990887) (lf 1990887)) (node (lf 3178789) (lf 9002947946860493013028) (lf 3178789) (lf 3178789)))) (node (node (node (lf 10000343173) (lf 3252619) (lf 10000343173) (lf 10000343173)) (node (lf 15771984011) (lf 9371900839435329765406) (lf 15771984011) (lf 15771984011)) (node (lf 15772262603) (lf 9298077847537477845046) (lf 15772262603) (lf 15772262603)) (node (lf 15906480301) (lf 140754334613612) (lf 15906480301) (lf 15906480301))) (node (node (lf 5301985295) (lf 864785697394393132) (lf 5301985295) (lf 5301985295)) (node (lf 93089501971846011145191444) (lf 7822338313941447966760) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 16309182611) (lf 8265105227498765598796) (lf 16309182611) (lf 16309182611)) (node (lf 1135041812513980596) (lf 9076861008551869251592) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 12416376981) (lf 954868679756505152) (lf 12416376981) (lf 12416376981)) (node (lf 12416622761) (lf 7822338316140471222316) (lf 12416622761) (lf 12416622761)) (node (lf 761941) (lf 1130517865075179532) (lf 761941) (lf 761941)) (node (lf 17249067261) (lf 9076842997451894620174) (lf 17249067261) (lf 17249067261))) (node (node (lf 56628540153895) (lf 6641602572536254922782) (lf 56628540153895) (lf 56628540153895)) (node (lf 1581121) (lf 8265105211006091182126) (lf 1581121) (lf 1581121)) (node (lf 6778560549) (lf 1130537657895387172) (lf 6778560549) (lf 6778560549)) (node (lf 3424565) (lf 8707800042780114944038) (lf 3424565) (lf 3424565)))) (node (node (node (lf 2617434119) (lf 3473791) (lf 2617434119) (lf 2617434119)) (node (lf 1062952877763674276) (lf 8264916056523206393896) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 130306155323595) (lf 7896107289032050409536) (lf 130306155323595) (lf 130306155323595)) (node (lf 17114718439) (lf 8559919828922833928200) (lf 17114718439) (lf 17114718439))) (node (node (lf 106505) (lf 1144008874291871788) (lf 106505) (lf 106505)) (node (lf 9002857885867424759972) (lf 9298167911833444024360) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 9003002017000365523092) (lf 9298167936022699835476) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 140204310323383) (lf 8707601870102859120652) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 1279072875734794252) (lf 1135017065582231619) (lf 1279072875734794252) (lf 1279072875734794252)) (node (lf 1564827) (lf 9371909854331165917228) (lf 1564827) (lf 1564827)) (node (lf 6376054863) (lf 1130511268139532302) (lf 6376054863) (lf 6376054863)) (node (lf 3482023) (lf 1153035863748902932) (lf 3482023) (lf 3482023))) (node (node (lf 8486285992611741450374) (lf 783713201815928862) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 97926090784102505085681668) (lf 864790089736650804) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7986864231) (lf 1130534359494672422) (lf 7986864231) (lf 7986864231)) (node (lf 3178821) (lf 8707800052675719594040) (lf 3178821) (lf 3178821)))) (node (node (node (lf 13490004103) (lf 918823944785068062) (lf 13490004103) (lf 13490004103)) (node (lf 131403384938639) (lf 7379508369780556333096) (lf 131403384938639) (lf 131403384938639)) (node (lf 8707854109071898132620) (lf 8265096213702441074752) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1153052362330144976) (lf 1152999579059339272) (lf 1153052362330144976) (lf 1153052362330144976))) (node (node (lf 14295408787) (lf 864790088998453300) (lf 14295408787) (lf 14295408787)) (node (lf 101717107859607) (lf 7527082324569524437036) (lf 101717107859607) (lf 101717107859607)) (node (lf 712777) (lf 747682759421771784) (lf 712777) (lf 712777)) (node (lf 958521) (lf 8560226075896518934540) (lf 958521) (lf 958521))) (node (node (lf 1335331) (lf 963886879429279828) (lf 1335331) (lf 1335331)) (node (lf 8389107765) (lf 8264961095818015064110) (lf 8389107765) (lf 8389107765)) (node (lf 15101305041) (lf 1130511268542185492) (lf 15101305041) (lf 15101305041)) (node (lf 3162391) (lf 6789149506826970382372) (lf 3162391) (lf 3162391))) (node (node (lf 7046766629) (lf 7527091324072197799966) (lf 7046766629) (lf 7046766629)) (node (lf 1026937276964839556) (lf 954862082686828596) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 15638257865) (lf 1130517868833275972) (lf 15638257865) (lf 15638257865)) (node (lf 3539285) (lf 1153049061109858372) (lf 3539285) (lf 3539285))))) (node (node (node (node (lf 729663413244969092) (lf 3228009) (lf 729663413244969092) (lf 729663413244969092)) (node (lf 1044928033423917192) (lf 918821190637289502) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 13490495625) (lf 8265006136212335362102) (lf 13490495625) (lf 13490495625)) (node (lf 13429720636300764741676) (lf 140751448006736) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 112711552835723) (lf 92364211552291) (lf 112711552835723) (lf 112711552835723)) (node (lf 12282405043) (lf 7896071247040891846696) (lf 12282405043) (lf 12282405043)) (node (lf 15101206733) (lf 9298167929425630068808) (lf 15101206733) (lf 15101206733)) (node (lf 8389566549) (lf 9002839845076273135624) (lf 8389566549) (lf 8389566549))) (node (node (lf 14429642887) (lf 963870381587324982) (lf 14429642887) (lf 14429642887)) (node (lf 35737953542185) (lf 7896071249239915102252) (lf 35737953542185) (lf 35737953542185)) (node (lf 1728715) (lf 698136016963354636) (lf 1728715) (lf 1728715)) (node (lf 9335178535360133824700) (lf 9002839848374808018958) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 125905424130181) (lf 6641584558137745408030) (lf 125905424130181) (lf 125905424130181)) (node (lf 8523341871) (lf 8265060175009817395246) (lf 8523341871) (lf 8523341871)) (node (lf 1990819) (lf 828752501791981604) (lf 1990819) (lf 1990819)) (node (lf 3309861) (lf 9076843009546522525732) (lf 3309861) (lf 3309861)))) (node (node (node (lf 11074117765) (lf 3219847) (lf 11074117765) (lf 11074117765)) (node (lf 3020251149) (lf 9298167906335885885470) (lf 3020251149) (lf 3020251149)) (node (lf 1679437) (lf 1008906378532208694) (lf 1679437) (lf 1679437)) (node (lf 139104127393965) (lf 1130538762373087342) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 783713206178758790) (lf 918828892922937388) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 134702591025331) (lf 9371864816135868874792) (lf 134702591025331) (lf 134702591025331)) (node (lf 5704818709) (lf 9371954907919625748556) (lf 5704818709) (lf 5704818709)) (node (lf 1135041811574325428) (lf 7231763265011608305676) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 1220745) (lf 1008911876090257472) (lf 1220745) (lf 1220745)) (node (lf 1007677) (lf 9371864818334892130348) (lf 1007677) (lf 1007677)) (node (lf 15101305045) (lf 1130533258238197772) (lf 15101305045) (lf 15101305045)) (node (lf 17249067201) (lf 1153055654555844622) (lf 17249067201) (lf 17249067201))) (node (node (lf 88859811120682653817520134) (lf 7527046288075924013086) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 17248559295) (lf 9371954891426951331886) (lf 17248559295) (lf 17248559295)) (node (lf 15638241445) (lf 140754334023716) (lf 15638241445) (lf 15638241445)) (node (lf 3424567) (lf 1153049059096592422) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1122439) (lf 756694358199435294) (lf 1122439) (lf 1122439)) (node (lf 1062952877763625100) (lf 6715398561528040243240) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 130305886871693) (lf 918839882334961728) (lf 130305886871693) (lf 130305886871693)) (node (lf 140203773452463) (lf 5460875831733246869512) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1225023080049508360) (lf 864786796906020910) (lf 1225023080049508360) (lf 1225023080049508360)) (node (lf 9002857885867424645268) (lf 6715398563727063498796) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 12618104422856248672278) (lf 9371954913417183887446) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 1144050111280365750) (lf 7674593209172499939340) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 1288081172555022350) (lf 963882476215304259) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 2056371) (lf 7084360467899201519662) (lf 2056371) (lf 2056371)) (node (lf 6375989279) (lf 1130531059349127182) (lf 6375989279) (lf 6375989279)) (node (lf 3178761) (lf 1153049057888632852) (lf 3178761) (lf 3178761))) (node (node (lf 2751782949) (lf 9297942726354516951070) (lf 2751782949) (lf 2751782949)) (node (lf 117111747322053) (lf 9298023803242437673012) (lf 117111747322053) (lf 117111747322053)) (node (lf 16577798375) (lf 140754334040102) (lf 16577798375) (lf 16577798375)) (node (lf 3342661) (lf 9076843020541638803512) (lf 3342661) (lf 3342661)))) (node (node (node (lf 900812293645844612) (lf 954852741804097566) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 1071961176664260750) (lf 7896017203845363302440) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 12322920488879407095882) (lf 9298122889031309770816) (lf 12322920488879407095882) (lf 12322920488879407095882)) (node (lf 140753462165712) (lf 6789140484234552836104) (lf 140753462165712) (lf 140753462165712))) (node (node (lf 14295670933) (lf 918833285130903604) (lf 14295670933) (lf 14295670933)) (node (lf 105015642742935) (lf 8264952087519248678956) (lf 105015642742935) (lf 105015642742935)) (node (lf 794697) (lf 882790748243132424) (lf 794697) (lf 794697)) (node (lf 1024123) (lf 1153035863212032012) (lf 1024123) (lf 1024123))) (node (node (lf 417827) (lf 1135023662652096579) (lf 417827) (lf 417827)) (node (lf 12953559221) (lf 864786791201767470) (lf 12953559221) (lf 12953559221)) (node (lf 843877) (lf 1130534358286712852) (lf 843877) (lf 843877)) (node (lf 3375389) (lf 9002758795676143108132) (lf 3375389) (lf 3375389))) (node (node (lf 3825541129) (lf 9297978755151535980574) (lf 3825541129) (lf 3825541129)) (node (lf 14362935430) (lf 1144013269854961716) (lf 14362935430) (lf 14362935430)) (node (lf 15638012073) (lf 1130533261996294212) (lf 15638012073) (lf 15638012073)) (node (lf 3391835) (lf 9003056057440805912656) (lf 3391835) (lf 3391835)))))))
set_option maxRecDepth 524288 in
private def p36497 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x14a40b580c086033e342d7919f1f250bf617e830106cd46a60c181d8a1ab43547c651a78bc210742de8600a34b07a47bd51a385f207628cec6632339468634387150d69467e3378f9aa33b099c7ca519b8f021e328ccc23506cd465e7c6841d080144a689487d8a32b009c8c445db82f6176c17681bea32709940de5191808a051a8c7c51908e146362cd8660a317099c0de5189879216cc25e83daa30f0344788816701a244e47885121883e448285bc06b216d461625684eaa3071a1c2e385a0a30312fc1ed517f807a44fa8bec2ed22e145ee410807322f3201c3b2430d8bd6017c201430b86160d4c1865177806a029a8bac5bb0c0145ce35a82a30d7145c60bd9170a25f05ec0f681bd225e01ca8b8c5d500ae06fa8b7c17b01c60b940df810d0f4e45b6417877aa2d7019420042df8336040416dc2df06960b6a8b4c7010aa60e843929167a05a0582846c06b2119459608d856b09d5458e8b18bdf06f62bca8b1c37106d60db458046bf816a02dc4ce46b98d7e164435c51618936150423d515f8d421a8c63c515d8b9606c2263c4c70a51456e04280a2a2b31a1c35b51578d0e171c35b515587560c127ffc59f003d3c768aa8f1c9fb33f647ff91569ddb3c0477486f31dd93c7678e86f31e3d455e7ec8fd4a2ab1be437b8f349fff1bdc7ff51538f92208a780c6f90dee3c020c7c179005609240c74fd98df21bcc7ec51518d0e450a053c085014d453e38287030e8d1b9634386ba8dc31b842cb86e483b717b40ed514d874a42b28a5c0c3045e021412e51498a7e15041fb514790b61f1e1a387d50f8d451642a87bf90761efa8a1c5e50e561b7a8a0c25704be08bc052513f810a029289ec14d014944ee2578692a27302140605137830a08bc00f5135803216827f2c6f30df23f92899c29f06cd44c60c185e90b4144be063875ea25b0d3c294512b81b6037472d47998f3244a641f87608f6320dc3d851278bea06f4892c0c71035448e11682789b0337bc1578d80a24300ec1fa511f8b421c1c3468528832705e4842819290730dbc1dd47558eaa20e288ec3c907b12a261738a88a23705e40c7470d8dfe1c3288bc707222d44661e485a908160f6288bc6890a514456116808b017d444e358871aa22310cc297844ea21f046c2b5816c815b15b41da8732815302a400780aca21b15141ef8472a2171c142b486d90e6144261ce80b902c5441e35686a70b4144161bd861b0e21440e40788110fa144061d48732a1ff13040a9471d8a921c7287ec7030e361c7434385c10b4143ee02283f0a1f317ac200474f8036005c2b580c08e9b002c3a7874ca1ef183c21e50f58112116405350ef80d243ba879c5710e4e43c64278808a1df13a42f58404a1db0ecc39a50eb8b7a0fba874c18305ee083c0ec50e78b56063a264c3af0e5d131626284c90a5143962b78174a1c7022c13780bea1c30a9c1b350df8a8a11da800c29f060d3f6e8008fd50dda3f6a800c6f90de2400286ec387071206c279bd0dd1e6e1be479050dd8de21bb478e47358e0a1cd286dc181008e007a86cc4ad0a51435e2e1846907dd435620e90c4a1a7170c23483f6a1a320fc3b8482b907a20aa6b2c37f02e9358e6b28d630a51433e20d8400a19b172c02383f28fbb201c3ee50cb907e1e62864c6870dc5431e21090c58bc210023d0c0e706cd1d4e3a987a08eeb1d4c3ba408f829a023a843c08d01811e2e843878aa18717bc13d50c1832e007a85fc53d0a662d62858d0b10f1542f6321827ea177120481bc7570f211d763ae878a8fe340dc3f850b98e0a076c2f485ed0e6942de2f78400a16b17b40ec50b38306076a858c851101142be07b80fd003d42b6116827ea157151426847ed8aa214cc240875d0fd942a68448570a14f17bc20250a5830617bc0ed50a38a82126c23950a182de320a84fc737213b1cfc641509b895a135a84cc73d0e7e319284bc8510fd91dce4178772904b20dc41250958d0e1ad23dcc6330c6e2d623adc75b0f71424e2a1838721231c0c38e508f907e1f62846c5ef03b1422e3c0880a8eaf1d5c3f8475d8eba20242b850899086202a843c85110811fe63aa87f8a10b1f74403879ea1070e0482f50818fb220fc3fd507f8f6e20ec3c1472f8e0a1cba83ec7d9107e207283dc149029a030283cc6a106ee1c3a83bc7b71076211a83ac22d04f541ce116863d0332095a838c58d0dbd41be3ac884aa0db024430a905ea0d7179436f506982020fb426c5067909e2102832c84320ab0dd482a5063861e0d6c1415061830a061c1b3505f845a096a82ec4390a51416e1a6827aa0b31c0c1c4863f0e3d40ee37f903aa0af016403f800f0181415637f853d0d421c3a829d03f077541463e68781908a1e02827c195070a0952826c37106da2cc23dac8450f69412e05081a104b9412615e9042a08f03b434a84d2a08b0a7c821c22d070a0d9a820c53d02a540fe42187cca07b0a6c178503b8a7a1c3a81cc5c707e920563cb80c7907a1e8a062c0c5002a031a3e9c75b0fa51d2e3a588150b1540de41a8856a06b12b4269503383360882421c845108540c63e5902f90a21e2a816c8590f2720443c9484f90a2213a815c09104b540a61c28256a04f213c42887ca8eb31d643c350258aa215c2811c53306de054a810c5550726058280fc43708e1407630983610a51) (ReplayFast.packedGroup 6 0x15413285d503793d962d485f49d07170c1f948518402079c7be48458bd2075a005c7730015100e2f78402907b1784201483b8a6643fa41ac051225d20662ea8e82902f16947b24811830642e2407c7092039201e0bc90e6900b1bfc88248038e06444a400c48b22211ffe39e909e8ffb151483447138dfe1c4a0c6c179031906460bc819087ab0f241ea43dd87920f720e0c17b038106e60bd81b8837b05ec0de41bb82f606ea391c7010e451ca638087288e4b1c0439247f58dfe41e2387c6ff0e1d1c4637f87108e4f1c0439347d5881a3e5a3cac7d50f291e263ea87888f6720443d947e99022203a3e4c8110fd11d463e48750886b201c21a477d900e1df23f3c8350fcd1db641a876c8f6f20ec3db47af908a1eba3d6c8450f591f9642287e48f8721443e147bb90a21eea14ec83d05391d2641e87488b1720642c547e1902e162a285c8050a151f16400850a8f871ff428547b39006142a3d7c7ff0a1512ae3fa84aa886b1f8421a43478f8a0d1a3d6c7c3068d0a763d9829c84571eb411547518f5e08aa005c75100151d263a4800aa24b06048ae510f8e0e44ea0c7c5b1031d442e0a4910e8e3b1c0c38e51098abe4422880c705220143760c090dca1c7018c87140eb829603aa349c7070d2508e60c282388e5b1c1439647318e0a1cc2399c7050e65075e0c181d683ab060c0ea41b1830206c20d7c181035d06ae0c081aa835b06040d641d38306074a309c7090c251c6e381871a8e331c0c38c47178e061c5a155c187055506a60c081a882db05240b6471f8e061c7a81dc37d20750c0e0338302a1d317ac8d250b5875e442a056c7050159429603590a4a0b3152482c508d88c60fca822c35b06aa0c1a12fc111003d096612c834d04bd3e6e20f8400904710344114f9980be136c1ff4f978062208a741c1eb1d053e5602f8f8d8bce10027c2c5c3232d3dee1d590448f0f1e1c1a388110f893d9610085f48ecf07bc3b34f43887211da788c2f306cd193e2f2864e9d0705ec13391269b4f44942fa48379f0a0514037430383060c0c85a48338306369a411c3c90b5246023d5c02700e51e8e00d8102898f132c26343db87920f6a0dfc17b037d1d9e0bd85d5233d1d961c383668c9f1cac36e41db80ce060c18181da81d317048d0406f9d0601bc3d18f8501d2193c7b284e92361193e0378203211a3dec8748419236601bc2ea817b04061d9440387a922e206f48be82e104ce3e647ca86f31f2e45447cd40e99f0a3a0c3d1806f0be2087c0748f6509d246c403740e980de1064101804f0c9e468c03980e91e85193e03791b100d601bc10184190ece1f243d590a504c220cc41185ef00de1bcc7cb8f9b0d0e450c36f8f950e42174432785810be91eae8db806e81d303a40138f8c8f473a0c7c291ad0f450bde0c182f68f4743a40378419040642347bd85d51e221eac3d187c9107a208c41b4f1180de17541018f1123161012846c06f030642348dbc2f923631bb47cc51ad80de17c4235821ea347008c0394f8580de1be47c2518b8bde179c7bd8f951f2705ec8c54f1180de01ac0328f7b1f263c42874c05121d2060c7bd515383060be484650e980a2013c7bd8f6505ef0bdc8464f938baa43a276ac065080936a62d485d10be9369e2f691a288d701ac85340e9808a060c6d48da701a2035c7888ed500c602148d6801f08d6117407491b09f23454c3b348378ebe01cc8dd8f930b4a17d2037cf910bc201bc203883721e63a0a8dac2ad232546be27291b4a34b01a42748402906f20dc03291c6a2df015c8b7519d8a8a134a879c05f080120fe2038400906f01bc20390c51f2120be2a990f2905b132c0a347c1906e20b21ecc2470b5e11341ec477b90a21f041a347638ef620bc3b1406f80de0194788805f107d464e07184bf006203ca8c3c38505b943a60bd81e92325435634386dc907f0344741406f9f2201bc74187d98bc2109420044d98306423226ac4d50a1e13623bbc35b04f11dc62c886dc8b0b00c425f80e307b604341ebc7d7060320f43bb406f9f220f5c037858503ba0c022c2d1b70b0a15fc3b88f7b00a201cc3b288070f5206f48ce8f930b5e43523b8c20f0603469c18043d79f0a07fc87483d7230e3d921ebc06f236e013c03987610eca20fc40387d90ee21ea48d28f7b07ae1bc47cc51a58b0a15fc8cfc2e5037d0f5e0688f11236e178403785a30b0636a46d38183233e3e342d785b31f263e5c34385a1234a3d0c25f80e307ae03cc21f82ad015218a435b51a581a23c4401e91ad0c56456a8cbc041237d01be03790e981ae3b521ecc6030c3d01be8cb806f23490766071810c80df178c0c1919703ba0764170806f03fe03447c28f1121d20be40428f651f320f6426e87d7107a1ddc08680e101c646bc00f5197a32e013c02680d71eca3c448e18ed4a32f465c8dbc5e1236d471e0688f10a32f01cc3b0883f0fb20f662f083d9232d47162cc801ea387059c89c51c18fb220fc3b08072a37f11b41f951bd809e01ca8ddc0d71daa009c0118f8d1e8611b48d651b988d6117429451b7804e465a8dac4e10a5146ce0a0807300463d0a8d8c74f0a5146be01e8f4287b3009c1e480d71daa0f641ed843f097e46b47a1519f8b7a10748cf51ad807a034489f8f10a35700f4052519f810a060c02083f307ea007c235845d0962)) (q (ReplayFast.packedGroup 6 0xc227bac1c304f13d863ab84809e0f16fc0d54eb78eda1e42015c5b7005520fe2df8765807206b22c1c425213d160601e8102814f47fc05342118d761ad414f8764814f084475b900b1e0e3e8c053804f00a23dd47e082f723ad029e80590171ec23c1c7d185810bce4874032883f04223adc0118ff922f220843af8301018e1d8420284db014e481437c8fe3040e3f040bd85d508f617d4130858302763dd4071810b0e9a056404080c881cf039c1555017a01605048eb500380c647427fcd205042201cc75b4f07814e487410881891e0e018c10f4f0784223adc91c82110312029c90e8581010a087c13b80c2814f160490e91c12466084475b90171f4600944228fc100a2481490190032416106c8058ff922523d8491d826108f61e9406b908f21963c1c01e80a6a477487403282111d6e030c042923981ae3c1a91bc5650e6148ce90e8581080e47060328f8ca02f160491990172033101c7c65017a0323d84169901704223adc2c0921d108a3f0402892331f1a4704379900aa38348141088eb7083a3fe401391a3a382462280cc581246e3fe480c82111d6e160490e88451f82014490291298046468c8948822a46f48cc2c08f8d008e172c20e81af20161bcc80b82cb23ad48d63ab87c4a467019490e484580c62112918c03f03590636157818ca02b172c80a522f86ce1a2c155522d8b96011c8f8522b83ae3dec8d442d38086172416981aea45301041f8522789ce1012911c5ab005548362e5804707ed43de04490f6a033402c3349018a3bf1f341dd46118c2208e28d9c59b0b1e1aea8bdc5ab0ba23e6401550a780a23e4a17bc20705ed16062c0920d1e0d405602383f48b0347fc80582111d6e10642c04f3ba3be06422c0c2111d6e1604025804f009a3dd48e18f3a8b0347fc80585811f4616ac91390150ba24814108917b1d6d1606913920504223adc8538f3b009a01cc8538f3b202a47fc80585d1240a1d7c8bc882b10423d942fa8ff90b02168c8d9922508fa400a853c03f0302489c8ff900b240a084475b808500ca007c070913902b2429c039875f018e0c0491184db024a042c7ba50a784223adc02780511eea3f0409290a6a44701941088eb70186101413085ef2445489e8ff82111d6e00940138fa31ff2172c33d9225883642328bdd17b0be9488e23d8fc0a3ff084475b80dd23fd029e2db911d223610fc11d80a6a44316f4213908ca1cf0114873508d8082423290fc7e70f8947ce10591f2a41316f49044f938bb23e4a90ec2111d6e034479d52178562485a90dc069218948662db911ca417178490552178b6a064290ac0ff05b1484e21b8612a4230a7c18451dfa3be03ca8fdc4bf23f5483e03290c4a41b084406b8eb6a41710848b55209883a0fca903c5ef03ad48161088eb70406480c80591ffa3fe400a901c21101ba3ada900d11d20fb41f42fa51ff8cea4062015c02b0486446a8fec05705ca06fa8fcc5c9035d47de14f83ab061147d628684eaa3c3163420051db870a417a8ecc0ff2069475608a80eaa2db16fc0d64f99a19620742fa47a7806616dc3b382af0fbe1d4c0c84767897e0f6a108c1391eea3e64783803504223cec029805f23b2402c2129113107a01fc7e084db03ba08641328fe305ca06e43d3916d03b24782108cf991e0e00d402c821100fe47547e08407083e10947fc900b03d61d9a8eac0591f323c1c01a8211010a060c2f784d9003e075c1d582a5028a0c22108cf991e0e47548ed8fc1041a08448fe51db880e480c7d181dd083e10947fc900b0baa476a8ead1d500b21be4862900a9f333dd40668f3b23ea47e40ee91f71ff200ec0a2813f1fc63d84071802923fe3e647d182af031a1e743b980f3097213041fa85c7202d3e6609f8f61028a3f8c0ee8209042e3f0480585d51f3245ba8ffc24323fd47de8fc8059005a47dc90082431f46480e109821723fb47f47f1520183ba051409f8fe31ec212fc8fd91ff9f46085c8fec6f9201547ee2db911b210a0f6a8fcc059012201fc01d80391ff23e8c12c824323ee29340f991d4a3ef10242069003218e402a8fac0db0846400a8f9c5e30b7e47c68d481d7035e3dec0d651ef8b9606ba8f6c35504b547ae2e581ac8fb3017c3ec51e9807206a28f3c0310792038c0059192a3cb017c86251e380be109403f51e1827e3d828efc7730f394776188830b05ca2a428edc0330b5617d440e908f2196447488d843f047645da3b3c5d51eca207440d908f018e1f547b08143026a3f8c3b38f74a3b305148ebc6f91fc547560a28fe288f717540f881bc88eb11d4288847aa3a718dc33d51d184ee17a4859484584ee21128e7c4b70d1e03aa8e6c78902a9472e3d7880aa3930a7c16a51c78bda075a8dfc2a7221d46ee11a85a0a36f03ac00f51b384d2194288cc445223146c61d78366a35b150c38b51a58b860fda8d0c5e708091d9e02b8766a33f1f0c3bf51978a7e1342327c6870c9d462e2a08470a30303e4075517186920c3a8aec03b0b7a0fca89dc031231144be25f8f96a24f43443bc51138422017403f4f778bbe4352428c8511f0e07ac7bb511189a2147c239510587e60fc42e384d2a1ff020c3a650e7899a40e285cc05f07fd427e02f883ca0f31b8c36e83ad20d315b40b650638872023a80ec3ab20c53e5e7b285a90062207484783da9efb) (q (ReplayFast.packedGroup 6 0x63c1a7836104b602e46b78d41261e145428e85270a46203c0108d2719ca16c40fa911b0f2e031c6bc8427214e34aa213c6031a4e16c401081f522361e6c412861f219620743cb8d9b1a72178c10790b30c9235a490584268c9334bc693817900260d3c1ae80450b7a348416a85a1055e1a0c4598add0e96175c3248d470da22c0a6cdc5d1083217d26bcc34f06c2096c0a68149262a29120c7c34f06c2096c05c8d6f1a824c3c0c78d271b3607740fb81df1a7235e46954d9ba63e347c13480791489063e28a8527017200ec23c834f06c2096c6b78d41261e05340a48d9b1b66063c3cd882507b2033405f8d549b6700ec0a681491b4611345728269017e35426cdc03b03ba36cc6d1844d15ca099c9918d9a9b67077401d81f703be36cc2268df91af237126d9c28d15c9350698785270a2a35046d98e25261a343c01d84791c02113452781f703be3752986c0d71a8138966a080d700f2343a6b7c0b9007235bc6a080d71a1d37566ea8e251af3178c0eb4d6f8a2a149c0a6814b21b611e405c8039069e0d8412d8d6f261a05340a482471af21134572932301924c82991cae50a3a0d5c0eb85ed0e6a2cfc3258b349adf010c01c814d0296436c010819b261a35bc6bcc0d719fd35be123844d0b5e0f645728af7104e099c3ee911d07ba03c46b78ced041610446bc442781a2347a05cc42701713e467c88f64a62b09a40648d1ea61f4c8c9878d3c817302e41a7836104b6052c1ab814d003e060c13d931f26424c4499193151a794c8e12182471b5d4c86990826904ca3752990c5270a3a14542918d5304ce358a98fc14d0292032298acd2b1a3e349c13282452621109e0a5814d084d4c4e0ef883681734c540a5814d017209141238d27084f060400f40b9869e0d8412d9313262a109c28a852708f241ec05c531d87260eea6b4cd69089211146984d699a6a11346fa40b986c2052c1ab814d029209e4988801f1186218445f80b91aaa113468f4427869e0d8412d93130a4e052c28a814d21b6007c4618d69084e11dc45f848d012e34d298dd31b03be07d467b531b9b3607a46794427884e10a410f889326334c640fb81eb1b354c666d581df1b9935a61a7836104b605340a5801f0b26149c28a83f308ee05340a5801f02922184461835720f64bd4988866d017235a298ac34f06c2096c989814b029a34f46e8801f030216646d7824303be224c98a8dfd08024c5e20f841d043d4c561a7836104b606046d78d3d0486149c28a83cf08f2025c45f5313829605340c1801e9f3307dc7cc8806a623052c0a688af003d4c3e1228d26a61b00e4672930b829a052406880c11a3d4c260e482229007151c1c38802a45b17bc035922c83570b2c0d55307813a0552982c1c30662088a981c0ff066e051a980c65908014bfe311862f0b414bf62e185c1099d4bee3df87cea5f31c2497bc60f0a514bd60c2818304f104ae24e83e3085d0496092812b003d4bce24e86330a9212b41ef83f9099e407c88352f18aa61c0429987aea5df12b426852ed846609fa975c52f252d4ba631686210b414b9e35486af0b414b962cb858d0d754b8e21785e108094b860e1915504460d6c334827aa5bf14cc96a521d8736487296ec4930aa24b6e29992d525b3422c2b852d78a3e146427552d586f202540aa52d38aa6155450852d1838609f2967c60b08790a0619881c9043509f6140835504f94b360e1830aa5971cf4963c65b258d4abe36c92aea593070c822d04504f54b1e1d98732a58b210c91f52c3853602d40b252c18d421a8c64b52bf8536059295ec64303660e9413d52bb8bda075295cc5310fe94ade25a80eaa56b0e0c84852b38a1e13aa958c06303a54abe0908308a55b0e842b08726a55715a488052a98b8a06b2930c0ed24c14a9e16686b6a28f1c04364829b228e1c92952c23d056d039e34780e6a17b02bc85e52a38b8a06aa950c84f24654a7e0e1827aa53b06ac2e485c50e3d48762a9921c900b14e4402529b868a08f415c46a58d4a41da94cc1c5003d4a5e2198450a52b07348aa52938c6218942d05291872a49a62ac9268a51f0e54392528d909a48fa945c3770d4a1c3a902c55b07421b1c902923ea4d70e249355289845a0ecc13f5287879e133a942c29f05b14a0e28c84768fef170c1fa475b85761d6c3fb52818d820414185527f83920c1293ec561246549ee26992798a3e11da93bc1b305dd41de1bb90770e1d05961cc855b02121b2c0b282f124eb1efc3c7526b8a8649aa939c5c707e549c62f481d4a4df196c1d9827b00c609fa936c4b101d549ae3a0925aa4d31b1c392526784aa49962e281aea4c7065416b51458e4a451417752618d2a0b6292fc063003d497603a8224a4b718d48485037a06e120a92cc3a10e4a495e8168162a4ab17ac1fe52538aba10cc92452518122185412d524f8c961c9a83bd07705754936429924b90861fd2924c7270fe2120a923c35b04ad49161aa8256a48714d434f870ea4831574919523f8d3e40ea91ed0670e1d48ee3d98858a4731b343925233873648763648724a3ff47fc227415781e2055a902d0670e49480e2f181d4a3ff1f9c3c251d78bd643ca8e8c6c10e491f263e4884aa13f17240d55017887a14a2805c8490fce11427fcc4d3099e01147414fe3808606a27e0c3a102ca1c947d1c1050d82) (ReplayFast.packedGroup 6 0x7dc6794cfb840a080c0688d5c902b080c6e24205840a077409b8581807e1602102c26d1a3607d43378dba83df08146838cf703de33ea3cdc6d9061d08161028de503e23702102c20503da37322c0c5c504a606b2136c26d03ba16048f1476180be01fa136c26d0b03003401a802a8843014c0ec426d884205146f2826d03ce3732210c14504da08040f58dc084db052c0a6818300ba007a0c7c467227902e60a5814d0f3501361368d3d1c2201342118d0a809b20546fe80b91b5e00cc13684071a7a38442108e2103fa0134039818f1afa02e46d78d3d1c2209b42108e2103fa20546fe85b70066101c0a58761211e432c1ed819109720ab408185811a95063e05c8daf1a7a384413684211c4207f440a8dfd080e44a4026c04b009a063a05ccd61001a00fc05c4d619a7a3844136814d093a029409b45b58b6a0ad479d48159a7a3844712813684db2054685826d00ca37aa40ac05f04db02e46b78e211a7a38447128dfd0b523e34717826d004200d401f8d0b1b5e10440fe8815223a10fc70e48159a7a38447128dfd211e20746d4426d9ade388469e8e111f1a38bc2e88e251bfa16a40a5814d1a82028c6b5801f22d608ec6e881811ac236bc02a826d0066079440a4e258082118c89e4e1d86c20d3c0a680a5015200fc12b4d6f9ade342c83d8deb81a235826b7cd6f017236ce01a807e9adf0d841a7814d042e00ac12b8035014535ae0a5814d030601ac00f4815902a446a69ecd6f1ad634f42438361069e367e12b85270a2a053405480a3008211c26b7cd6b1a7a121c293814b0a2a053401f8d6f1b3e03546b04d9f80b203746854d6fa1b611c489e4d6b9ad603646854d6b819e358404880590171352e00680b89a8f15840b14d3580b241ea698c53d06fa1c42697c36f221234ae81883ba9a4f01ac9034d218a7a1c4268fc14902e933960f482031b99203e3c4884d0e211e9e19a83c688530edc0ba442784ca2912005c00b01e504de09b8427019a034467244278056109c0328d1e884f04dc06b8ce900ca00aa09bc05f005500de4ed80b7145100ae09b814b029a00ac0c08039003d00ae3d38429087e02e409b8d35084e00dc0ee80cd101e3484015907b1aa9348683d8d50805700cc2db8e1d0055203e3d380cd017204dc69a842720f6355420690c71ab91e9e05c81371a6a109c01b8d311a4e203c69881dd028a04fc69787a71a41203e20690c71a7110a605c81371a6a109c01b807908511e6e2c9801e885305340a5801f017234d41b0834f06ae06040c182550cce19cc13d931f26424c44470809d1a95109e2e1803b085235ba01bcdb306c20d3c01b81810306095498c8893084e090c83d81831a560d5c97a8d1f04ca2252213c181012a349a01bcd9f069e0d8409b8e25007209544078427006e00846a38d211aea1e6c206879f012e1f7490c4d478a46145401b84d10072351c6f5840d097e01ec5554d47869e0d7452980f11a8e291a213c037007201b428a8523084e349c6b584d1097e02545294d9f826e389401c880f040207dc0a28d9e9c4b052c0a6801e901f38944078d349c4b36cc69c8e2520f60d841ab827f240d38961b0835704f64c7c0668d5c9b6736cc69a4e1da10a4472700c097149d37ae6f58d309a6b34d483d8e0101aa347a700c0db1a6937ae1218da29a6b34d4066907b1ab137563378e1c8e2b0cdc10d4137826e37546f587151a0d37ae6ea87151a3602e26eec121028d346e3378d1a9bab04dc6d98d3901ae341a6e2c1ff1bc936ce33880b8916704cc1844815902a06f2407c667017104de05c880f0cce22cc09b880f080e105c8e08d2581a23562689cd130822105c6fa4d139a06102c67f480f901e1c54459c8b319c9203e09b8407101e0324689480f901e02e2064c36106ae05340a480c9218645aa68bc59b0c81344e06880d71a3d203e3398d1a8f3707dc91141378172052c0a681370f36339467f90db19e607dc8bd8d0f0cca346a38ac0d7101d04de05c83cf0df21bcc3768715040604da38ac5150a4633ec6898d1b1a2e170407486870e2a4a9c268413781721be46d98137211e20746d486ed0de60f3c28a85231b8a133c97e84d11a4a38f47208deb0d0e1c549534dc581723714692c6651a4936ce01386ed0de616a43b09179211e20841ed8da9097237147c885d50cca39246d98e449b8b38f472080e91c71349606b8d4a826f080c01387d5026e035c697413781ae348409b8073009e34926d9c5c10d0e03a47208ddd1b3718248984d79829605347ff4d6f88c20fca6b4c1ed00e535060a5814d2389162e3a9858a904f0b9c5394823812e2c9a05cc0b91a7a03340c7d07b1ac102e605c834f06c2096c29385150a46063c3cd8823104e00ec01c803708f213447c68d69084635026b4c247089a2cdc6b480cd20f635326b4c34f06ba03c457b8d47828a0b526a0c0db1be9209e05c818f0f360d3c1b0825b104d22ce06d8d02904f208c83d80cd19d1208e01085270a2a339401d8039006e11e4698930f1a4e34844118d390cd635a46908d310a2a148c26884bf166d208e0fb88070f3e1f74411480f81ba34d23cdc0d726151a0e0a6814904ee0322324c8270fba4472213c427008e00ec679442799fe00e46d1418f86c20d5c0c7907b04fd063e213818f029a05240668649017e33a2324c0d7084f)))) (q (q (ReplayFast.packedGroup 6 0x16442c686e2a6a7491c16e535186ce418411885a0a6630e14998534ba6962ea405a89dca69f35f455d534d834609629a5c0b3016e28aa35fc6bf15894d266aa9347866e4d026aac3850e0a0ecc32d822d20ea49bc12b82bd1aaa410c28e8734a68b10cc05b848d0aae120a9a1c04107ed4d0614a828f14d91a3634685a0a67f0cdc550533d80b2358299dc05d03a5412611683850046412412a533987be11c211cc08b04714cde05a855f02c54cd61ef84d4a663095c997c2bd06cd4c8e2b683b50e694c3e32f85a09b474a2c6078bdd1b464c8c30a83710c6e2fcc29c8711109a1f4c98783b30cb641d49979330a6671b442d04da397ba303c945930f2646196c1d9837120ea4cbc99887cd0f02210c9218c031afa2fcc24e83df08ea02446d1532f864a0c6c997533187760e3c14a932f979e070c540532d838601f4111532b81324a5e2469296a65308c49095327871e414a992c7d307754c8e1498afea643196c98fc5ff0cf54c662ad8162a62b1e046be53118cba484a987c28f16d14a2e9458c10a61b0eb41b3530b832a373416a53078462184a945cce3190a0dc4945930b0f9a4c1c14a829315b22d6c91cc5ff24714c2e30a8c8506e2210c690530786220eec14a838f15b20ca462652eb82124abe2ad8160a5370f7c94d52a78a3e11c294dc0ff09a94a2e92c8c84a4c714f496a5261a3f619e292fc29f02320c2292cc295051e0a4c56c8bbf16b606541169028a48f0d6c12e523980fa488e0ca8224a4330e140d19207845a095a8fdc6550cb216828f5c29515b120be380882ea0d315248344df5874a37d26b4c0511ad147161b9929aa32b0ebc957428180ea0a028bdc48b25d545762b09258a25f0e14931418d805e0632896c1f722f51d9e018876689570f34255429d82fe0a723a8c17d0ea110d61e58434845705f4115501986f240627bac5611ee939261cd8e48a2530df46d14d5180be3542892c033243106ae2e481aaa1e314d494550c3881e46527bec1eb1ef93f963768fe49abb17146ae50a9808e47aa41fc217107d429e215915c880701ac2015085808e4492834c70308c211548969090a0b70e84817884f0ac23dd40b086c1020a13aa80cc53b260d3ffe29d83bb20a24c1a7c8c561108240bc427816304d24ab27bac3a10e493cee1be853d0f02210c0a9926120753c561c380ff0d620b62731c1c322a939262ac92389c8b15941d787309c83150424f857c9c7b14dc96a4e398ac240bc427816105d21c926bec53b1af938be71085a10e0e0a8c8214e2585423712710c1c70cb241d270ac2d50cde3732708c3551bfb0d2412b400b810600a40054df5a0b60f1a6f5d0f10e4937961d58f749bab15b41da87309ba304641d683049b9b0d6c1a58dc9832a095a6e2c27b04fe021492f4dc1870a491c16b4dab86e2490a6d1c53d02a92a5e1da83a907662dec5018dab18b2314c884878d0f022a5c29585410a86368a54bc3a9076a280c1d98b7b18a644243c687811b5631642b2873d152e15f424f8c51051214ec58b815524d60df462d4a9781222a5a6ddc355069236ce31b825a952f0ea41da8a0307662dec62991090f1a1ed46d58c59075e30541aa8349051a0a2454b8b17209e49ac12a8bd318b6062414d8377062e1a8415c4daf812e31426d5c3b5075243926d3c63f0e39368e62d8c5106fa35f604b81549ac70ecc32d872e9ac30ed48344d5d807e094c0d8446988b611a42944d55840e20ca6a9c5c11b3511ee028847a9aa3108c6d94d4b8b8a09440d64d0f9a1e080c0f48f149a1f39940f58e6c99f739940ef8e6299db052c0a680aa831f0034200404d9b4e06f2011c023031e01346818d4b040b0354674404d809a19c46a88023031e04dc102804d1a0e33ec68785d11ad6354c01e8cff19da10348974d518046063c6a58ce9009a33dc02a8cf7026e354c3338cff1a1e35343388d069a9b16a420688189a97019483d4d258672086a689c13909d5063e09b804d006a063a341c0330b6e446a0c7c14d014601be31b80a48047008c0268137031e01ba293c0632271032606e8d248047008c00690c700df008c02680dd1ba9008e036804d026e008c2038f8500de10446898527001a40640648d548a4f063c02640ab830200fc00f4023804601be09b814900de003406891391ab901be02680dd031e3832011c13700da01340a680dd0a4e00840138025004635ac6a58d610156354c129806e8a4f037409b85271aa21a0c09b80dd0a4e35446a68d6b0082358a6a6c13701ba149c6a8804d029605346b190db1aa620dc70a8dc90b5635326b1d07b1aab03446aa4d538b8648926a8c04d1a96003489e452781ba04dc0268527001a01940c78d248a4f0374293868399f641ec69245278d0616a483d80d11aa6149c6a6c05110311a0e06e81371ad600fc341806b00da0d841ab907b1ac51a0e6b5803f007a01ac3418d4d1a4a08140268467015208ec06891fb1aa135360688d4c9ac709fc69390a506620892293c5270a3a1454291907b1ac535d62d48d6f8baa17d26b0cda31aea17142c0825303620b241114d4b88ce11b46fa4d3d90b249f268dc43f1a1716a488e4cfb8cce0132136c41b04d933ce854871084db11848664205809a0774102826d19e616040158ce500c633ea679c20303ea36aa136c20504da077409b8d070b02) (ReplayFast.packedGroup 6 0xd4c1ad8e24826b04d499593eb072a3a8414f83ab05264d240e18e63060e374408286c1138e15849f3d1671ee93e8e7ba8fa302c13a860ba813527d60a4c588839506e23a843c087cd06360eea750d32b026a4fac9f382930e4244a406680d71d414da6287851f08f13a8658888cf0e161d1c18d8f2326d23a849f480791b454fbe1d8910aa7d74cac9f393eb053e070c6e88174a7d704d49f593ed85262d6a9f5d32b27ce04d4149817516220e3c467865b07660dc49be831b26d20eec3e6884320761a5416fc2df27d2368c976801ea7d303fc1508110a7cf04d49a453e5827235829afc1391ac205d28e8c18726bd1c3611683b30cb6358c9bd85ed20e90d1632d80ac826b1c349958295072a0e141b88345053e47440ca81c31cc60b5409a821aa3a30eac14f822d27ae214c3c691d1135e4f8e95690bd1a8d47461d5811923a22b121a2c22d070a0dc41a28195209e095c048861527b314f49ec53e18eb244a21a2c39504c20dc41a293dfa7560eea8e8c3090aba47429eec44d1f8d4f6e04893d98e2241bc89453d790861e0429e91290e2202449d6c61523b54e7e28692828e1b0dc4386853d24b2185431b8711197e212c3ac8d7c8e1b4cac11683710e0a0ecc32d9289270a41d40c18295273e1c349d6884b071e4dcc3ac8a932776368c050904ea75b08b41b8870d109621343ac87d307764eac827809122511c3638693aca79b18dc89f470d8cb60ecc83a92890e0a08b40a49323208617b49bd870d209e373431b917ea4a3210c3c083850a7a3cec894871106b649429b2c69520754cae9b89365053e0dc4147853d26824f3489780ed0d2a4caa9eac70904620d9a9b2d36526e14f4e9a58d46a7a349f44e353598ac24d629e7c0b31481097e08b825ea79b06541c2870d05aa212c6e687590c6e4ee21a2c53d06891c361c281950e194e5615182d4a6cb4d941478b770a7a0dc418d83bb068b1f341a29394a7970e141b382d5034244da9e4d26315d90446088926ca78b128c33e470d85aa0b6c6e686950e1920a60ca821c8ea326bc9e38ad08d3b024486f43458f9a210c3c08385047640ec8948d7d068a1a7404986050ea220a430f43458f9a1f2c37f8f3b05321dea135c34504d60bba9d7c39d02c54e564218710a70b052c1509042a6db14f41be932ba77e054a6d1c0bd27291f260d080fb05b5114640287c9265502669b684511b460264590528ba70a2c82228c4511b464a2c9d7939f27894f1e059839d26314f1614f8385278705d41d787050292374408c83671ac208bc9e0c06301854ebe9b684511b464ebc94553bfa0de40ea9d7cc6f183e48e45508705063a4efc50680b526c60ecc32d822d275e4a2493790ed20f615a48218c7d053205929dfc56d076a4efc32d93af21d94efe91c9362a77b0a345c2536d88a2368c9b6937124724d029d5c32527554eee6be8c34a77335f45cf53b7893a474a9dac1a1227d4ece1ef92eea7633cec3c653a580ce075a9c1d3830f194e3635a82d8a6db4e9494584511b464db40ba537593fa30fc2af89fd26ea058a9b6c65b26460ecc14993af26922c442ff807d27260c6c111936d26d217b421f929b0d0e4e329d7c22d20ea17b491c937aa75b196c116928924de44e48ed904f0c2a18dc55d934f158a14f43c280970fce4a5a9d5c31b15254ea61ad827aa74b4a2c22893a51b454e9e2a29338a74b4e7c9a4932d8bfe4cb29d1c3df08e94e8616d90a909a94e7e14f865b07661c141169043251249bc83d5031a062058a386c6150e194cae29c861b26554e361d98705119e2cec9c692ff27324c429ced139209d20461c2835b058209520edc1db1022018c6b0539ba0062044033816ca7330d6c1a6836123754e5e1ad834d05ad4e5605d801ea727067403e8224a72303d400f538f85461a4a9c6c8cf0b414d7e150801ea06f0e14821906105461682228cda3251640dc9af8451270d4e262a283df254e133a9c3cb2105122e12424d3870efd026604c8c6506f64e2204cc5390c360262228cb2108a21854407c37b0a7a203c93140998132201442487e727174a5c637445196420dec2288c65271314f49318789109a1c3c9218695253631da9c3d02f02c511461bd85390c36026438888490fce1144990938585222a82228c48708a210cc63753838f02498a9c0c08d010a11ca999c6d726654dfe119801ea6fb071405e827c996332c44028b4ca6f709ec9ae827ea6f308cc1415377808210ba8ddd06123760d9a9bacc3f016a27f29b9c393071e27f29b8c28f05262bb28b6c03f22d94dbe01f915aa6cb0e449b2535f9b460cdc9af536d86e22c4459d838f262a477a9b4c37116222d341c790531b554d7e9458da3206e4d229aec06323514d2614a829314ad40de9a493690c2a40dc332935d26bd40de30a9037015a4d7e824928926cd40de31b8c6518de123421986430cb62e1405b935f141a44242af9036a6d7089c12e5369a69235549b3cb85051a4cfa9b1cb85051a2a829a4d36326914d961c78b76a6c718549b1935d20920cdc9449340a6bb4d841c2861500461c141da90610ada1cd42f5935ca0931c1406283b3045a41249379138a6c7196c9a3535fa6be4d8609d8d60a6bf0e1430a80230e0a0ed483086651baa195c9aed29300ca1b3c202535b85460d9a9acc0b302c54d5e6be8cb0a6ab)) (q (ReplayFast.packedGroup 6 0x1d4435f89af0db2457456c41d7853e0e1408280670266048408981d705aa1d440d091371a820d9c382828d13ba2edc5df8f3b0ab60e849a5c78d02c14aee95d92b1288629b45bb831d0e7e3c865df86c926963c82a23c6b505ad23ae1c283c711d638560ca821b1c2a0872a22c6870b761682a1dc195070a0df49ed912f05aa1a54076903b20de41029edc53d06fa0d6c6e6904f0c2a4f6a70ac195070a04fc70a53cb8bf21682475c8b328760a7c18383050d8251140b789dd11d60a7c1c2811d0266044c16a8f3b0342214c00f8f75029a2efc38293caa88b50ec459816f053e0c141c28121051a1d469d88750a87722cc0b78385078e51145bb89dd0e7e2efc364927d28764572a22c16f070a0f1ca21c28d15261afc4d7873f28832b64a1fc6c922b950f60b780c4a877214c066878122514f7e9ef8e96a873068c2dd82d6a86f37cc71681fb1b7d50a62ef86dea51b0df48208789251902fe02c807f001e02fa8b3c55b074239240849166a83f0b041b352518e4a3cec42950a186fa4942459d41719060cd44598ad7131e505c641941f07464284a14942b839a073c9ba87070e1248642d053759ef64e140a68023026e007c30a80a11c3942861c294171906507c1d183c7053e428451f830728564dd45de542b8d8208b483a82790e5602bc8ae8ce2a6eb507c14f941719060e8c18386c1060a428451f8385016645749ba81330226047416a942b286b33b409b542b870a0d9c9e580fb226d5056116827920ea02bc32194151a8d507ea0b8c831166428451f942b1896507c1c29433874a508aa18d37b285f178c13d542d83463702a15cad728530a345de5427a4e24aec397542584fe09e42f4909d80ba46a281bd2190caa196481b91fa916750946718195070a427414f82d5282e320c1d190a1147e4eac5de80b322ba1b044595425a13a505c64183a3070a508e39f83c6a84304fc16a509da14228fc625909d283d40de3839036a83f338c364915d283b02d4666509d947e312c1cc941d282e4272a0eca3f032a505c6418385078e0d4c1aa83a9074a0b548278ce3177a03b404893590f1a03fc3c08cd70a6e0542850d4172141506e3c08150a83348643128e2ea82f0edc09a5415a05a4ab293fd137025304a493f54058766501290cc6312431504e1d8865b268e4deaa08c12d06114fee29c84490e214f7e74581e51d694eae1d5822d070a065419481c304ae41d4331821ca4f703b4a08524f8a8a49ea0edc56d076a076a78ac3710e1d389636c87349b93271c9ac8aec89df08b41c386350e3e0b2c12b4135a7f6372409a8e2505264dc49a4833706de0e549278b3b1afa1e043e683bb06362c4414f932d1cc63c545978121169a13bc5a9524f866e233c1c385490f721c7c35886a90d5e47ec927829f0756398c0e192d102320c1c05789c70d824572927c36f072a2c4418d83bb0f961f344278781249e504c96a86c90e4a49762ae8b449c4b4fec1c38dc9072a0a547128311066e4d04116863506de095c1dd82cb0f9a41643c0934e9c4b4fec6e48635052a0e1c38183951c4a4fe49a08abb045a476c1b78d7d04ae00fc89e87811ef61f349ef4e258c6a0e1c82c8e25032a5034a03825705aa028404f8185046203d4973801f0bf24972712d0590d5e1aa43588635052a0e1c1ca9341114a2b2c11691db23f60dbc29b921304ae024401f8e2502aa4b9c3bf8781109e1f3493483bb15a24eac09081cf22a9504e28185370e4a1b2462154118122053aa07d19b26b1503631a8dcca81709ac39146238c46484aa04c0ff05b5491e1c2924705a9501e0ca8258a7f704d49fd8dc90e421d1c09a8d1f06de0a3c5de940718960a7c1958f7b1be60c940ba937315ad501e1ca831b0d920eec3e5884f0e4a1574666465f8cbe43b2a02c65f0cba40daa01c63704b1500679192b11f614ffe1d58149023237441b3826f1ac14ff68cd8d7c8ea31d4453653eda3364cda9e1c19b05a94e6e0cd82daa68f0ecc32f827b24b317b4991524f962238f462141db83b64e6c9914dc9826a4dd46e4832b249e49649a393fca6eb1c143818ce2a4b34dc49278dc9053e0e149ba87030c6a4fdc38c93f90d521abc92c5375870a04d46e4829f2786338a927cdc9026a453c927934727f61cdc9f65373838637429a3cd1f1ef549660ba8149023237441d68367061217b4118913503ad372609a93471b92312c626838706de196c39b80ad27ee4dcc9dd919b26e937269a381351b9249649fed3ed068a05d29f8c07d09454e768179336a4b34e7492c8ce2a73b08b41a2865b0e1a49bc9ce92889b930e3c9a3813506de0c6c1dd87cd0f0235f46e493f10e6e4fee1498b589b9308b414a8dc90e6e496631a92589b930e1465e8ad70c6e37229fcc387032a18d48a08dcd01f60b529fbc6330e394fd631b8256a68f4d1c9b853f386de35f29f8cce316b632fc1c386331c7a152466c86b10e3d4d1e09a8385249e05d41478bbf11d62ef405686350e32194c32b92e6a49f04d41478bbf0e6e2ef26aac55d249d04d66aa813506220dc41ca83bb0f9a0cdc9a3837127ae4d229f5c3b102e9412654992411589355609a8337269204d419b93eb23d620ce32d8d5510664a2430a904890670ec4116865b24de4c8c4199074a7d74d1c09a53d187264cda995d32510b53a869e88b109c4b) (q (ReplayFast.packedGroup 6 0x1d6442c53b9853e46529c5c37f27164f249ba93bd053e4ee29dfd3bf24c54f261d49422a77b4e2c04c937505123a829ddcce3287e28fa750cb5b1b9240b475053b985124ec604c8b5916b64ec46e4538b8d2a02649c548eb8f1223aa9c5cbbd277e4f229bac39d073e29029b3c095138d188e3298622a69f0e649f6534b8a42144c2684d3d977e27741d08d3ca67f0364733527f8efe0e7c81793589a7b2ef45df89dd1a7a4f22924c635240d1c4e82883ba8be718549c540998be6065404c8385249218fc903809924921c4c0ba85f30c7e0cdc0ca8385281a501c16a8257269e028407a835524fd492604c85f3066e4fe2821c5f70cf517ce9a587130be60264116863527d64cfa81bc55d24911f2608e92948be71c4c09a893d2696026438185f3270a08b482187c902ea347c6d1903704fd410e9a585f30e2608b404c8703070a347c82182c30c6a095a2f9d34b0e260ec41d983ab026a307c64285f314194d961ad82c304ad4d8e6ea80ad0bca43f29a0d34126c54d2e389813526c51c4e1c280990e260ccc0ca934aa69f06541c28dcd04ae370416a82310d521abc09f821b044a178c89a90b2a6971d0c31a9245a48a0f1a99fc703070a4cc412b851505961c7a389c33501320e1438992bb874a1d0c1e3471382de02641c2871324a30ea4915c73b078d1c761c286af0c761c62389c71313ba0a344d747138e261c72790c56107420a7c183933d11671b0408293e68e3b02641c28743078e0e8c5bb828d15251c4e04c83990e3a29b456c93590ac21e4c42c88a5070a1d0c31a93f7078e1c6495a83550d521abc28886c90e52190c389471d8e3a0262419c09702a11c7617083850e8618d438e9091078e1c6428883550d521abc12b825b0302068489f828d063a1c4c8358f208e2719f433c86130b4217dc25145f38d921c4c8ae41d786fa35f204cc1d7282e02641c683a507660ec450683ab183e321438985f28ea307fc10181e91f551c4e05a8c6e83af075c19b875083af02641a983850ea2065489782d50d2a505c04c81d707520d54459838501fe20cc63b87890a6a0df442687130c2a095a3a8d4170132075c1d48aa1282e02640eb83a92779075e04c875103ae0bd485241d781320d4c459838503ae06548978fb185aa36ce4198789109a4d920ebd41703ae4d8a4c9c6c722b920ce076881586fa41023a8d41703ae4d9c0eb941725764d8a0ebc099077a02641d181d706aa0d4c1c28751032a413c12b82d50c6e46ac00a90b3027e178c1124751813222cc1c283a7071a0d544c9828d135e2b64a07883283af02641a9838503ae02641d383a3071a0d5445983850ea22ddc4fe8c4d26b21e343c0837d225220549dd4993977e27744c98d3d8efe40bc9e9499386fa44a440a93b890670df4894934f102b02446d9475181320e9c1df838d06a622cc1c28751102a20cc4c993cf177d264e04c83bf13260c747d8499381320e9c1c6835311660e140da89dd0ac2494479d82ed269520ce78b81e71e45205640a828d177d20560578099077e0e9c1d18815063a500240ac0af036a50fc4ee475194da26bc56c93b126b107bea2089ae83af0654a10821a8133505c0eb81ef01321d4449e922b10651d4604c832b267d17ce40a8d4681335014a0b81ef127a075c3a88705013207349ba409983ae1d4432d81d7045a09fc0f79417183e22cca02875113261c8449e82ad013248ac62c8aa126f601c42f990570bc60c7474e4993a876264a40ac7931a791d460f79417280a24f40eb933f053e07340e781c326ea2054550914f03461d44a1b533f83de505c64281d71166307c637855d267e214c919540583de05d4a0b81ef127a075c83a8149206d07be19a88b3287607ba9ebc13f044948ae1168385032a095c30a8023283108163638c4683df075c0f781832856081240ad3750e0e1c242d0420583ae05bc1c283c71166081439f8a41189a4f5c66742059166075c0b78385078e50140f78183045a48ac031805d04fe19a43369037102a0814681522b870a46a432c85ed0bc64534057913920be19cc31b922b1456288c2468fdaa4570e846a3933f0f1938562f6937a9a6b214c3924993829208b438293471ef648ac9ae80671ac107be19a8385078e38541c281d7078e05bc116827920ea34d44c9801900b21cfc334903703de2b62a02c9af15262b149ebc39906fa4cdc9eb878c9327501483d8992a80b08b41c2870520f644e412a81a3280934d6116827920ea505444289af0cd240dc69a81eea82b0e84a0a54399d2e07ac75a533f86fa4f5a99ec29f0609264e4c9903683af505ca1c8b85051a505ca1c933f03ad016e02d933ca8730cd40eb53e181224f829ecc37d27b135069df912891d72134389406f80de09520edc841109e39220ebd41703ae23ac9b181db039605d41c2829f02924f548978195282e24f46a08119044a511418441db83ae05d4a0b81d7170a307c4759363032a076c6a08c85044a178c859806300ce05b42b58c6f18fa02dc36687470dc23d029edc139043523ae47592bb832a086c6a0c19511660e1409f93db05a923aea0b936303af22cca1d88eb116605bc0eb46bf99fa080468441d7870a0f1c95d829f03ae0c2436086bf13ba3cec4298f750e7e2efa35fc385078e4aec14f81d706120a3435f4751870a50e235fc6c1053e) (ReplayFast.packedGroup 6 0x264091c33703dd02663d3813501322c8409183870e16307c2f992d124a231949309018a5a3048c04c8b210e161ac463b8e3d24c331bc3bf884f25a117ce69e8eef0f4e026409a8b21012a05d4091838710064fdc63b8c6526ae14dc3c287e724c217cc38c5261870e4fdc632880318ee0ec4381814920c21aa43578c6f0866123494b844f0c2a0f4493085ff18b13bbe3d380991ddd4b463ff924119094a6616c804305ad3fa63708fe89c730e6c71c877ea4bb15841d08160a4af0e1c35885470e3d46668cd8e3ca2a304fc85f4d478742351a3d3cd3d074a048c1c387430f4d44ae1f681012155135e2a284790a3e135a85fc2eb00720b52824c40722493f063bf884f24f93dae2df85bb05b53c861ca855d0776409c9194eefa6924a2a091ceef0246026409a833725153bbe19a81229dd3190c057827c9db712b4769c3df21553a867508c6e9d8b069c16d4ea188a2319272dc6c9016a4572724d32b0e4d35260c2818304f5350611980c099634ab41d0856124ad149e13f852704f5193e06092f485d70b549fc81ac85c7071c13e42df8e124662120c4ad0a8a0f7c2674129a822019c13c41239a7a02640918175026a2c841488aa10252307c0f7c29f26e504a604c81351642320c931877f05222a841bd86ff127a34f41d893bf101e1a541208c6f02521d1c34f865b18ee4df416f4129909e0d14642839b1c9215743bd8c7d0e4a0b8c175811b1ed5048e0f7829f06fe34f41d283c70e7e32c41488d41131e2b5c67181c31cc63c8451f864f0252059c09182d905ae3794021937e9a830dfc69e83a51a920f1a327c6952856070c7318d41060e04b43274d49853e34f41d2837f277e1a5416c8133027e03fc9708ec4996302646588b5a9a83398c0b392d099630a7c04c8b5906fe3cec3c688531a7a0e940b78ea1138e0b642b08fc10d2a03346a042c387324cda0f7c37f1a7a0e941e3873f1a9202540f786690cda0a44161930102de396c6588a3f283a44aa658c13706fe34f41d283c719623b4c9ad91431db645447774edb8dd61b9c7744ed386b609c416c813f0445396e9dd80d51df532c656c9049277a498a0f7cd4905220b0c1bf8d3d074a0f1c39f9301013205bc72d90bf015e07bc8958edb101e498c30a82450f12213465883a504f61bac3738ed304163ba276dc37f1a7a0e941e3873f052205bc05781ef0132203c93186150f12213476d8cb186b64e5c13782d90336067409f80ff044617fc33a83f508ea1a7c6584edb826e0dfc69e83a526b609ec0e386df1dde203c1228edb0416454637a8f02a17f0dfc1d292f504fe09f4976835b05b203ec07a80ff217e4a6456b50bfa5323b1634f8aca9cb70a4469e83a528564eec05780d104fe09f472c8209272d352604c837f1a7a0e941e3873f16b20df485f8d490efe0554066941902de4d9a6a4c37f074a0f1c39f8b5b24ba2c42161c37f1a7a0e941e3873f260204dc34a9395286e396c336866522a2029c12282471db6352477e82c301aa0d9c1398ec4a54315749504e5b86fe34f41d283c70e7e1a549ca816f277602bc0668e5aa7774efc895d3bb1895396e0b7837f1a7a0e941e386950e7e4e54148942b286e4c0497a827f04fa0d6c11a81c71cb60b5409f80ff044a502c33a912b1df9396e34a8291285650dc2e48209277e312c2d093bb0d0e034472d539581322d645ad8b112076210492ec84f24ba48ca980c09906fe34f41d283c726024e548ad80a3282e4bd40a6823325da4d6c33491fb033a4f5c16d535b8e0e4d6a9cac03d007e0b6a980c37f1a7a0264a1193c326024e529e1c35b0466028c01e93c2a72b02a41bf83a5078e5004112821b0cde17e42fe8669030609fc909915b007a4e542d05401874a0dfc0c082c30b92066c8ad80a304fe0534a0091faa6030e9401a807d00ea456c051930125d950de9df8c4b0d92338a6a0cd4116b1508e1bf8d3d074a0264a0b800d007a00fc16a835b02de508aa15d3bf15ad508e69e83a5227250420f7c1ef152550665ad943f16215046a08827ea82f456c051801504664bb4a08c279281f17a48d450d98a8a4362308c08b0c2134f604c9371066a34f2a06c78125a9502e34390710d69501625a8528a4634fe491882d49f4715841d08fa2a8031c1c1b34fa3a05e213c7d153f985aa172416c4129875a04a2986c29f26190d1e1a39358a6e34dc49c343478f260d1a9f6c37b24854f9e42c8728a4a315249284d3da7da34f49f353ed9a7a4fb2928c6330e3d37264278f749a7b34f41c393f905124f249fc92511a7a0e1c3a1871b0a561c6430a93f701322d6c1cf94010f1a05bc6e4540181322cec04b87e5252e2d129fcd2511a7a0e1c3a1871b0a561c6430a93f7100602645768b9f012a4d5c3c287e7252e2ea29cdc0fb273534f6a0b8d3ca7630e5c42787bb28161dea9bac56b02d934f604c8d3d270d3a8607680ff251a2d3269ec37f27920dfc69e816f26ea0a2404c93b1053e3a8269ec09902de34f29f6c13517094f9e1448099026a2c82928d25127cd4fae81f903aa7cf026409a9386a7a70a7ca0853cf8ad604b40b6538b8bd61b7a928c16f27164f3c1449250a6af0de471e9356a4a34f3c358837f1762494471e877f205e27745df83a127a54f3e1bf93c901320dfc3a18aed138e0e741e383a31d414e2e0b7938aa77b))))) (q (q (q (ReplayFast.packedGroup 6 0xe948524a3189ea13ec51853659ca6036c74d4e9d870a4d9244dc8930526226a746c38725ce1c7a3a8c7511d3a07ac1008e8c9d3b1d4474981e71d39345e2c88d16aa530604a94553585260a3c4575533938a28ec30d8a20a3030a848c0459d8b26167432055318b8a1d928eac2a123a954be35982d6aa5b0d4c8875351870a4d42a76c4b30d9e13aa9eed3dd1fad53aea7694eaaa57202c6908a6ea72300f49c855298306086aa93c5c307dd4d0e2e19342aa4b0d4c1a482dca9ef53dc192831b1341525e1d786d1292d04f60a1813d236d548e02f803900fd54868588160a0630e4c818532f858a4cba8d8c705053e46c2a8fc167028d54762e386b4aa1b53fca86551b86b60d3416e4dc1870a068c2dd82571b820d6c0a082dcaa3313d427d8c74aa2f0184031933c93370a4c4cd551585122e0aa85d4ef2a15544e298852f18cd20a619b8828aa231fa42b8550f89f629a2a86c9bb05122742a85d50b051a0a24525550b95c20a4453055098b2e163435a54478302061ca23550780c201640a3550589f628d238ac1950e29540ea81828f052a2672a81c9d1051a268aa23c59f0b26511aa80cdab06e2414aa7fc293051e26d2a7ec555072653ee2b890b102c553e64d18291137553de4d1831d13e553d627f84fb18a953ce298852f0a5a32caa78c2d90d0e4e369fc938ca9df0a4c1478295148953b6551837b149553ae54e924315454df6427902f045a0eac9be54e9a3364baaa73c017001a040aa72c547220e1c6aa53c0f1056e4e52690c37d0f02210c8948d210122529aa71c6a3296d0bce1b382f304f152a60e58222a1c7172435b4c03980652a46074c038d42300a79fd0e305f91e66039879922353c8e79186f71e7d3ce679c86f91e450c5618a8a9315020c4c550544f801e513aa70c00f001a0302346c68d0a511b963728730a9bf0aac1b354dd865e0f1aa6dc337033601e410d54d98d1e0aaaa6bc29b05e30e6417854c78aba02dca63415786ea14dc0ab461182261842a6ac13b2309534e1ba92768f471e8c8d55359873e4d62a68c56b23093e8e1d58fa298071a7c60154cfa13e4a8c38c54cd853652da15dc36b05750db61b5836d15fd532e2598528a23f17ac88f4c4d87320e8462654c984520dcc3d654c78c96120aa62c5972319530e1b99276a9831e343da82ba91670eac0e183a10ac2398c45983069b4f0e246d352fb85360e3c9bf92fb05dd52860cb94a0a7fb4ff499b464f803a006432754bf87120d9aa5ec1c306623742a5dc19904b152e60cc821ca79717f49e554b786ea52da9b5c18926d552de83f9394a96b416431f872b0daa4ca488354b3a3364f1aa58c08d08794d8e1da8705029241849b19090a95f006c00b80c2a95b0fb40245459870251629b1c62926c552ae8ab84d2a9531a8c66b54a78c2a0962a52c68b0d6d11e62e08478a9471b648c254a181420952a4fc3890c7e4bb482c549d8c6a4bb438c5401874a0e04a00549b8d9217caa4cd49917ba0c6c5e7549986420c5c60f5497854e0c1aa4ac1c307565052a49c29b057152460e183ab20e939261ca8e48a91f522c06d80dd1cb9523679980d11d65522e77f80d71d6552260a2821ea90f1c1c1548366a90b0aaca41c01b00220292a40d02f109e4df2a3fc5590aba331aa3ec36b28d509ae1358728a7630a6c9d8547b823215240a4856b095a461436d8529086e441aa3cc5ff0cf151de9ca906f21e1216e1be885aa8eb065c03c8224a8e741bc0eb485b90a6216c8209324a8e306040c1821c890710cc2468482a0ff03c483f546f832e028412c546d806a02920dfc5d5037d4ec638086c9276151ae1ca946986420eeaa33c7cb109e49a293bc6c924ed51961c783951899518e1a68526a8c317fc340545f8232358293bc39b062e0a6c2b08f7522ba451c42a80af044e1efc93b8278a8bb1a1c36f545b874a516619c83c6a52f14ec94b545787061c6a712c3af1c4951561d1832d078d514e2f085a0a8a317fc1ef842ea7c71a549f1544f801a030a9e7c3ad279d41161d581c3065a513c3c988591eea4ab436086432089513e19683a10ac2351c0b0944d815e0414a24d4491bc9512e13d833128930d6c73154458ad604b48c2504186fa4102308c2a51cc509ce1398610a88702bc6f2544185de1ca40d986431be950ee39f8344a82f1714a0b5437839a09e2a15c257284700fca0ec5bf035d5066293905ea82f00e40d74fa3a05e213c7d1835b26f95006116906d10a61e349be53e383120ae29ebd05520ce49a29e1c5bf04b11e2e3c587f4a74712749d153bb8f12213482a539586ea14dc07881528d4b14f407886a4a6ff0e3c1dd506d86fa14f43c0884320d94df61d093e2a5d70e6497553738d424efa9b3c69f277d4d5e2c686b6a0db44a48368710a49b14f4926927ca4eb011c8f742b78f061edc15b50418f02210c82082b320750bc6084855b05e249d40b0431f8b761ada18ac315179e0c7c60f4315862a0c645ee530f874a0f1a83fd07f05754c0614d92f58a7a41da475c53d06fa23ac89452ed84b6095c970c03f23f14b4600e801301493bbe4288eef24c307dc0fa8e9c9ddf07cc4284dc9807e00f416a4d3d8e6e0d12102c7a7040a31323d3c6c90d96337a32ed19b203117ce6e487ca83df3b9c74d80cb1e3504d632e930e81331e9c69e81751dde) (ReplayFast.packedGroup 6 0x386a174c7ab08320ba26b7cf7d1f26385c8e08d5a85d33634383870321c6077402887ab1be235bc410917916f201440ee87ab1be23e4c23d826105d2380a6b7d5af03ba35ba8d1c7070e06438a8bec065018537c602881dd1f2637c48be80dd1c2d438e16590e29be307740288f932b7a035c2f385cb244a350a3d5c7ab1be245f62f395bc9be3363410a8dfb1be206e468481dd066e009c6e780510e0e1c0c87191a31c511eae8be8df11b1a08540dc8d091b9e01440ee8e271f261ea48bc91fd0f5637ea8fec0d71a76172c912517d9b1a08540dc8d919b2234228b7c2c9210937c66c68215037234246f8840f1bf54476384836306b21c142f391c104f219826f8cd8d042a06e46c98d089b2f0cdc8424d938b96035c69d92251b2303747074d8d8372088c6c5c1810b7e3626384870728a5361e384852506ca146c289911f1c0d35d62f082229a9f113488e4b7988221eaa3ebd08f2185084e5ba86c716f106ee3838705285106e60dc840723ae06ec10995b0861b10342098df68377085c1048dcf0372101c10981dd027206ec13382651c4e47046af41bb9b9e379c6c784070376470471385d9027e35ec8b784db09ba0c3471541bb9b9e379c6c782e506be0d64182840706c609e41748e27037604fc6bd87d70bb245bc26d830c8faf146c2908e2d0af62ddc27584f316e90ba638487052b6d06ee7078d5f1c4e11f45b941b9842e082410981bb03ba1f5c0638de71b9e06e409c8d8e83731c24382805723fa0b947c985cf037256ec71341bb8fae031c109820903ba1c243828d75103a423c09c82e90baa3df46c38d891a9e01640dd8d970e1214941b2851b0a2606042f5911f2b7a17142e48d8b1b223654adc8d8d084645aa0ddc51b0a421b0417384eb0376099c8d08d929b0f015c8fe917d037a3e4c6f68df104c256fa174c1390412361c1098dc306be0d64182851b0a4256cc2f58ddb09d61374174807d184d56ce3848707030216842e495b2ab6f179c33047d790361f5c109820903ba35d4adb55bf8bca1982adec7090e0e06042e585a0ab7316b425e844507a956de10b82091b9e084c38483630a4a0d9428d83590a2614840c095b71bf656e4715911f0b4617142e48199099e388c71484bd23120f54016843f088a34ec7079177084609e46af8265171d56e610b82090426379c384870706b20d7c0c086c1060e56e42d085c90dd638a2addc2610cc156e66e782e706c60d642f3827b1c4e099c03e8b6eab6f373c6f3870906c6149438383650a360d64289835f0302172c20f911f0b4238ac18385e705ce09ec713826716dd35d6384852506ca146c2898181102e172c88f95b0902f205c6e18d751bc1205e38485250e0e0d9428d85130302205c88f85a10bce56dc3778e06ab6f36a43778e3eab6b38c46d48dfe902f17142e488170baa56ce37a8dd8902f205c37a8e32ab631be43768df0ab5f16a42d38e04ab5b405424d920cab570174106807eab47568c24f80a92b5619b472e55ab89423e52ad4c05503d6099402655a780ba00e4104807eab4b171c81a55a3893e02a433684a101a24704763404d8baa01329f3c561073e4424325879327cd55f62aa957cab4302d424994fcab3f0c6c9bf559d804e16bc1ed41938b6e064a3ccc24503ea1e62970c2cb25c1566e1ae83570609566617288f29ec70abc1588f628c933bfc0668f3287b31134016864907b13e267c484bd1f054cae995928e9d3f154ca88928e9d333a6425e8e9eab2f03b426a55958a3e144426755938a2e15f2ac8c37d25b205526f5c5531bd50f762a284ce8327064c1ee524587024912ac7c541231e15f2ac6c3830e3140d629f9034ab173c5437583baa42b0a7c1959214ab130e0c3a193f6a42717841fe46278c4e484aac3c6390d5a1c7aac2c3a124d1560e1b59468ab030dd40a948338a7620ca996c3312659334e1b78cd28c230cc4308547f8aa651fa9cdc3372735044607b8110a62308d49884d55873e3552abfc361004618541a7825a9b8b35246e251478736451a8eec10523b916161e48584aafb14c4679557b87362db2389c36f0e25521e0a59486a85b16eca164f9187223e42abcc39507220e3c5bc554b8306552aabbc37b0e1d55562a985551365334e1bc95549937334c64d84ed192d334e27984f919a51c4e38981548ec703d43b155758aa615542a78a3caae7171c1fb506fa0de2012815cf3b22520d6c8154839872620e29d7c0b3275d55c6a948600aadf034406680d51ca955b606e80db1c9955ae00a800d01455486a908570aad317bc2d055678aaa1dfc3c0902f1016058c06a8570a68711b49a14237846e184aab2c51f0a22134aa88d51110b137ae6f58570aac70a2459255618aa64a3aaafc28f05262bc2aaec35306920b5aaadc1df03ea3a42a7cc18129f14ed61c28257276a096aaacc395105d555e1ad829f26f555561be8b22a3034294111512d882e44b2258c4b123014c360a4930c9fff0de47ff55538c6a495a35fc6bf03fe080c6f355518eba351aaa7c36f02a953e60c28256933753e414a899aa3ab17143204763896a4752085c763021555361478ae4aa9717bc97f5549a43a2d72aa3c245106d5516090933c9df309141218ef8aa87171c16d5541aa4e19eaa9fc5f9216554f62dd85bf05ad54ee2de83f4aa73025c63455378746)) (q (ReplayFast.packedGroup 6 0x121c17487070302364c37986ed1c66390c8ea85eb252500b60008027033e388c2c095c48003009c10587090e0e0604016804b000237ec71385e70b42172471495b90fb61dcc09c813f028a363c6bd8de70566464a000c001028a1be46f040018302000491285c9004e067c3798e3b108a03546b34001804e1854243820b0e121c1c0c0867b0bce16842e490e303d617542f385a50e121c142fa881d211e446400095bb0099012e01687090e0e06046848d110bce16842e48d8c805b18543218027090e19ea013cde30096009c6c582c91a11009e6c5804b0356389c6fd80271bc600b42d7820b033e0d8c1ac818107b234ec01f82970886349c2f784d900d6489413f8dc5080a0b842e4913901c2136c0938e2902b2363c027810f07ae430a221cde71c4e373c2ec826710690a5e02584431b1606ac7138dfb23460a5c7148dcf00a23e4c3eb87a48887362c03686bf03d20a5c6e741ab8096362c3d58de28097378c0d5804b1c0619b4705404b8356378c02582c922de3442025c1ab1bc600b42d2804b2346110c3798e3a85ef07c417b44438e121c142f3866104c20a5c101820b1bb60bde028804c8097378c38487070302012c2e785a10b9250a2025c5f100da1afc01685a5041641f42f8806d0d7e00b42d2820b0bea20848bc820b005a16946a7802721861f5417b94531ad203445bc84430096470c6ca4443833e06042e482d3113d0bde0cf8de11bde1f541698d728593067c40b41ab9bc6067c40b8de30ba200b42d2820b030206ac68082030bea206c06382c91b8e48942e491fc8593099c23d4297833e146c29085ef09b201ac17b82f909d610120d5cde3005a1694105819f07b20a5c0d58ce725c23454164908f103a36a468d86e72b6e3462164c20b033e462437380011a3220648a98cf88357082c2d283d90c2a067c1af85210302009c1018da9103a423c685843f035600fc97080d10de6359c032808522fe470c8db41ab8416067c1b1835104b606ac6a2913b1a460b247f142978886082c2f886bf1b52207c3d8881d211e378c2e8802d0c8616940cf85130e061c1429083d52b3a3e5c2258cef05a6133c30a8acd1556186c33c84a1052e0edc3a34443841617c435f8da9103a423c0cf84430faa12f467782d31a29112e13082671a4e33e2221c20b1b52206c415881d211e0f246f185d1005a180c2d2819f0dfa1c140138d0b0886112c06887ef115619343a5934b0aa2120425492348fdf067c1058de3005a36a440e908f004e342c068844b0886206c1e485d10c0616943f7880c913f48946b8480d86c60d6455486430c9642dc13d8a628fdf1c0c250889f0aba12043f7875715ae20342b8489f8dfa227c562874b0aa615c425491ca8fdf157424087ef0eae210c40690f10ae255a2016c19f1b1600b471185811a76035c40b8d08805b1c243838181005a179c2d085c50cda38da6a1d0b7223900b60c0802d1a3648942e290b70846570268dc19f03d6080c67c88178846548a016cd7f102e067c0168e310b0254c46a180d71a2100b6105819f1b5220748478d1b1b0e009c0168d0d1aa234fa6c3cd1b0416067c6c381ad0b9246247194d87807200fc68680d71a7d346e105819f255247540108d1a9aff06046ff85c52b66361a40bc20b0e1214941b2851b0a2606046bf95b51b521714912911f102e38fc8d195ae9aff2074847820b033e572471885811a8600b43ea91891afd572638485250e0e0d9428d8513030257242f5911f252617243798e32ab93206c06395c9033e0d8c38383510a360d6429081811a4e17bc26c806b244a4a4c0d2840504b6371409384eaab93067c1b1835106b209ecae4867304b6374c6a8826708f63432ae4c20b033e377c133847b14c6108c68e4de39b16383cae38d8b1c1e1c2429283650a36144c0c085c9223e468c70d86ef1bc54756384870323a9571e3798e18ab8b036c69d4d4f805a353aae1c0dd19cd57061018d0cab7f04fc6bd4d938b92364aadbc7070e0a17b417c86deaad30264540534b9566128456c4d93833e1c1c38182d326961ad26bfce3b05a635fa239c26714c50ba60cf85250a2611cc2c084708417101c10582e92ad1082e1058d8b083237ec6c58d92ab671bbc3738de123463812ad7c6e71c7555a61058d01080e362c68484131a0a067c85485cb06c60d44136c26d211a096a105c40d04154e2e6888cf906c60d6413d81eb03710ba60cf95228417067c6c5840f1a12101ca9141b984ce297a0cfc1b905d2081c1058181244a17240cc819f2716035c0688d3b22b6357a9c5c0d701a255a437a938aaad335148ad8d66a8a7013c5bc51c39a8a470c6b354298df24e2e3798deea44b1c24383956883730ba4103820b03721c2438381811a1233f42f785a10b921bd468a516f8cda34723d5c66d1c590ba63d582e91bb71c2429283650a36144c0c086ed1bb6447c2e490e38de637626f8c7070e0a4e2a2d3c4131a090ba60dc82e90f56169c6c6c6f31a29169e8d18d8c85d30ba4063881b0f5245e43d585d51b1a0774383870322de489487185cb0e1214941b2851b0a2606046f885a7223e1bb4721516fa2de48968d1805116f247f63798e04a2df1c1c38190e304da106c2e5836306a2144c2909015211a134c12d916e9be337c420b85f49be31c2429283650a36144c70c911f0dce) (q (ReplayFast.packedGroup 6 0x95c23883d51bee36946fd8dff02f216c412281f70b0a2cc45998b27117a293430b84491a66083410f8d012b6e009470388070ba61b0c2c5420d841a10422c2c30d1bf510468bb8dc72b52355a1eac5130a4a11c40df800108220f542e685850ebe571c3af80010e121c1c222840b08e6252433d8db70b4217943738db88ebf00041b1835104ae1c243838dad1c1e091422288bf0cf6173e2f385a08b0b144c292847100020d8c1a882570e121c1c2e785a10b0a36b47078245088a22fa2c2c1830baa0c346e5844512910f560df84110a261494238800106c60d4412b858507aa174c2ea830d0ebe111459382451b7256dc6ce475f9c3656dc6e5458580020d8c1a88257037e36b47078245088a102459343d58a261494238800106c60d4412b830d0b5e00042398837088a2c9c14880010e0617d4900881d0062423c6b683d5059a12e435c44738b5e00cc1228f98882300043818e131b62388c01985b703ee102c20884731eca207484790cb0416064425c82ad0d7111ce2e985d5014e56dc6e944119c46000438487070b9a38cc20885cf0baa16840c18dd2882300046d885b700663d9440e908f2196082c351819085eb091c69441bfa16e01cc33486750bc210443379175234e4794087c36306b209ec000835104ae0bd408781bf081e102468241bf8b0a1d7c12281bf08e6374a3afc5210a26133c0008d9d20de099c5c745858a42144c2678a4d165606fc837410f80020d8c1a882571b6a44746888e17021e1054526441180020d8c1a88359043219bc13d82570b0a344470b810f082a22ec20845858ebe000441b8dcb0b0a384a3afc00101ba33e467a8d0d0b0b099c12288af082317f46c442f59bee07f606e8d00837f077c0fa8cf8821f00046da82451c6101ce0398e4b0a360d641af8521021e382c0df8d9909d613742018ddf061e0bb4613840d081e38b42c18d1c837f01cc72586ed243638b2087c073021e17840df8e4a821f01cc725810f037f1bb4716410f8e121c1c2de9135080101ce08787070e0a17ac8748d9900e638b4adb81bb0dba377c26d8057037e07f419891a683fb0b8408780011b7e382c2db8585028236120dfc0731c5a17ac87c87090e0e017c89a8d1d0b7a103c70540738bd601cc8798d1c80e743a46cc810f000236fc01281fd009e1064039875f018e56dc6f88ddf05c206fa087c2f51be6043c0dd91dc85eb20f468e90c31c5a47f40c19225000236fc6f980250dea391c2e38e0b0822170471b84030242366402782f4a18747f40c192251be600046df883d1a3a07e401285bb0b7a391c70592170f3e1f7486151fd86b20d7c18390e9060947de05a8b72907b017c41e51f194e60c6c53a483d907a42dc6ef51dd8de2392a41ec13906b20d7c0d983051be236640d980011b7e37cc0f9851b0a42392c27584dd107a08748ee51ef8b1a1b72544c35906be1b041838a88a04b124c81251d587260dbc299956702a9472e25684cea183096c12b80852181470e1d5822d053e3dec9c2814d2afe372400f9517286d46de1ad834d05a9468e02390a923b647ba8bfcc65197e2fcc6a78cb6a2f303b4811516f9aaa40b48845153865647da89dc36f2b3d448e1d681190656484288fc5650e5912a61b784a8a23b07d46885119875e1cca721c3a91c8544061d29074a1e3154c41a50e38e76440283ed3df03c607f47df4fab878a0892428c85103e607dc0ef8faa868f1c041d083468cbb19746a350779d66078c7de5037873e192c05b9036a0df00046d284bd1b6d419e00095469f2f0d8c7cb5053aab620da749c1f503be07dc7495051848a3b7281fcfa103d63e020d8c1b104493f8e2d4803303ee48027cbc00104ad3c46000836306a2095a721c383245535fe1d98d7e9c7f4c544054e3b891615c2701c37f066a4f22136c1f704d937be925880a9bd34f6c1824de3800247c26edc3ad24bd37361c486350e3136561c4925a9b270c8435083710fea41dc42683412649363636092109b17151c6c3c7430c6a4ad26bfc65b04fd35c63a188029ad340fc98e4d4f872a353a6b3c1ad05b50c9e1bf83269a9f0daca33946a85e30a6c18b86cb05e106d6364831d036a3eba691cf7f03d23a1a68dc54709a1342e6e6912e96f341440a94327853e0c9c16c48ab87460c1244fc0971d81120e24190970efd20d624b85709057085c0d748218a86159439c857c903f419c6d54819874a448a40bc543101b158c2be47ef8ad214a20c9c03303251f5e2aa83992a411ec63ac81d68f5741bc80c4799865655123a5c17d02fe1eb237ec4bb0f85193605a8d468c07025c8ff45818fce113a254c395077511ee425875901b644a2225c37d0f02210c9fd9128888703b49b643d981224f621ebc03526ed0bd62d8879885d30bd478842c98d62485214bc4d124e6134a0d5c5b1035509b60f98fd4841700cc1ed41ab848a07cc88d419f8bd6460a013c047000235ac9164001804e378c0cf80010b9642a41b1835104da106c000410f9be61be4716404d8df237a2025c37d20a634c2016c1eb0402370a013c02701ba067c0009275005a0b2c68a8d8b0de63422016c0012b7a172c0cf87090a4a0d9428d83590a260d7c0c080dd19fa362c912911f0bce342467c83071a320b9c9c54027833e000420f95228003000406e80268003362c000802d004e) (ReplayFast.packedGroup 6 0xf1c07c88be92930dfc1af800105aa0b5c38483630a4a1c1c28983a5078e252408780a904fe09e48988d530b8e19b42384a4584fe35246d1494986fe0d7c00082d501da0b5c01687070e0604fc07f86b52a7a17049c986bf041629649468a52917f00041b18f9704aa19946e2483d802a0034052482b82120c5c36583992079209e6958160903b0a7c94a48078a7e0f7c851851f09a11f76104909c8f3f03fc81a479d853e0cac16c47678a76025c389475f8dfe14d43d74483890635f2373c55709221212361c36f10a621643c0879302aa03346a346bd86b65202313c2350c4d174e219848d1ec117462dd90948b9f19342e6d0b1204916c618687308b531b5436785a08b4f49a42c5d027095116162aa93ae8b070dbc5bc84a88a3715a43964473862212a2213c78110862054823870e882f15942a18731061a1cca128c24d04a20d9a208c5df0d1e1682205c07b00ee007a1eac2db2152135a186c5e52122182487e42f5845a37f483a42e780ca0ffa159c6090b9d083642988590f021e4c10642b19082212c8178759041b058c005c815001644a20e9c6e323621b72085c60b011210f2027c4010b2a10f2012c04f01c6042c01241b980be3e6a09ec0391055043e01e915a80e700ec1f84051a38e0c240e94025804a46f2026c841109e3552016d0b7021e17c409e807300020d8c1a8835f005a0acc110804d041a06e41588051083233d468a840d1a02171c8738673211a0b546778d0d19ce09741578249148d0ac620c8cfc8373106467c405180020d7c1a8869505ae17c4110802d06b2106467a82b1037243a41828cf105ca29ca026c10f027a0004159870300e60d441af95b12852013487382d522ad013637c80011b4233f46e18de10baa01446a684731bda199402642b586264dfa159c13d021e04e41ac835f060a37c4ad841bb8d72455c26841b99a32000467a8cfd06b20d7c67c830703c2209a087c1b90376043a10ed5292795043e039813d043a17f4381870705660c7c10e85bd0b7219a433a90b7021d0ace1a8835f2a7a08766c485992ae106ee0dc813d0a360d641af8521027204fc10e803522260c140dd84eb0b050876000835f027a0d4416a807306c61494289852104aa19bc105821d05ce429c26882b50b760acc57a8afb07a238142608d768567000415942b58a42144c268870300020d7c1a882d50e0e1af417a82b3856a36846db82b31ad90bd64588d88856b360415882b51ae50b9e28985210a4a0d8c1a8800104aa0d7c09e82d500e61c0c105821d214e2cf457b84d128ee2cda10ec67508ed06fe6518beb28ee32620dcc13d00e600041a8835f1bce06e41739471043a017417a830d05aa00046d68d7b005e07cc1b1835106be148409c80791b1e03ac071801f037e34ec12a8243031a2bd43ce80db0ee6383c079857b09f22bfa0dfc0811af600046d68179010a357c02991e71bf606fc23180d51c1d0c3609f81b885eb06e40008dad061a379a173c1b9000236b46f382f505ce0c3615795be85eb00041a8835f28410b9e0008dad1bce07cc38383590e0a0d7c85b82f51b9e379c1ac835f1c560c1c41341b9800208946848dad1bce07cc0dc8e0f082a42dc6e7830d151238aa0dcc35906be06e485b830d060d06e600082251bce13641868dcf1c560b9c00082251b5a379c0f9836306b206cc3368e2704f606e2186c70706b21c141af82f5a1d217ac18286de827b04f403983c50af6453a106c4190b4d07f629e8712827b051409e41bf8a261484882419184ee198209ec13d037e01cc0c881fd041a000467a82451a19083603981bf027a06440fe80dd20ce384a0fec0011b22083441b8d0503ee00944038797018e07f46e58183244a171cae3420d832208348e0867a841b36440008143041a33d40fb90b719d600041b18359043e09e42138cf8841b000420b8203149a42dc10f420b8002082c17a8db0841709141218d3e83fb01446b741918286000438487070e06170c7c286410cca552c10f8d910322341406b8d3683230d8c1ac827b03fa07ac0c841fd800233e46ce8dd7225a34b20c8c001032207f467a80d71a5107f612195c283232934522841704ce34420a1c00106c60d4412a8f851f2d04f60df81fd1c1e37ec09e814301ba34220a1c36306a2000412a823b1b5a16dc01983d51b9e077c88d879f0fba050c6bd84090ecd04f60df81fd1bf6383c20481bf03fa08340398191000236b40fa8d0903be373c0a18d7b00ba060c6fd836306b2144c29084d1097e2cac12182851a762e3c332813d04fd06460df81fd1bf600046d685b70066083438487070a261c0c290820b0c8210fc89287df0ea6064415686b71c52133c25e82ad0e0e1c0c35e8c970d4238a2105c1bf000236b42db80330a261c0c29085c125fa38a48c487df0ea64b040c841fd841a01cc00087090e0607f441b8df7006616dc0fb86651c2e1744205830d1b523f8c40e843f211e432c320820b0322170425c92c11c31102e000883703ee37dc019823b100e432c40e830d1b5107f60a281fc827b00d41af8521010a04f20fec073041a07f420580dd082219946884411800233d40fb80330b521c2438185d11b523f8c40e843f211e432c1058683032208ec32085c10d4634520fec14503f90f5601a95aa841b06fc00083630a4a0d4428987030e0a)))) (q (q (ReplayFast.packedGroup 6 0x1b1c68c822891870c6c493486f8aca21ba45dc565259522de3e5902f109e201a12ec38504b922d618988b186e24c9c38748af828240d2455c183030e0604195933d112f0d241e048958a62224e1b883211ad21fd2437c73d1c8121ae2988f1490c34fac1dd43a782920e9a403cd471dd24ab23cdc3ad0306061c096879a8f9f0e4c1c7886a8f0f196c13d475581da40d237dc7811a2908f6114833704790e9e38283b520c108f611e8229062206d409d8141074e22dc47a89150536538c49a86fb127a4b7c3c4884d20aa25043c384f512711bee48a88f50b32164c2cf81710a7e21bc17889390ac612b481a918509a21adc36f8d1d10410e9e0c18181045208f40a2821f028204ec18883a70be2201c430913b0f9a1f3c3c0875510ee22142568293119e158c81a84eb0d2a1b0437d48858526231a43bd3951c7a22c2403c013003a028c430913b100e1f2c3e6902f0f0221dc4658e3d12ed21de97584f112f221ce0b8887e90c30a4c45a4807871e44ec3b387cb0f9e40bc3aa88070526232a403c6cb25d61bec34a84f7100e258499a8952900f05c443b880710e50e9e11e8293074d1e1e2a38599030600640c084ad08024c5c26843a7916a44ec29987d10fd24094461423d866208a60c39529027201f4114823d1cc654d211ec293117622d427f88cf02e221841c7913b19ea1f2a114d52900fa16640c0813f036a167c0c388b7125208a448a83a70f0e21bc327834907660b5436f894511ea158411e4787836a05c427f893c874f0a2446f4229aa5204e40c18187030237446f4830b1cc621bc1d786c111be02cc8ae894484174c8c3348dd4836b082c1d283a9115608a419a820b0b3e0ea41d185990dbe0e9c1d281830f0e221414481b5112522160c18181112a1b2418e8faf03be3e2a3c3d529045206041058349030e50821d3c22904160e8c1a48187030222d41d3889906660b5409f9528874f0e8c1d2828511b908a610583a7112e0e94432886110ce08a41b983a310d60e3414d83a9111a1c040b988850f0e4b7a44bc20b074a0ea444b88ab91ae0a244784897841615841d1838d112e05cc45588af26b20a6c380878d0f26532442c921d119d22be14488b491570a24458489784160e9445788db07460e9446e83a90b32167c0c086df0d920c5c44b818b112a0ce411e4897877a3e2a2cec26904ce3c5a11ec6c906e60c5c8a3823d1f151496350886687871a8447e4243893a4ce2105c2430786225c01685930b3e1c0c35b852500260074051820b012a16746a2849d221a217a44bc3c30b26167c12187030d6e33f4723874503020f0c2c9859f04861c0c35b8cfd1b6e060c6ec81df1126234c38288d7005a22c446785310aa617fc3fa947110820cb4427923311690f0e12183510e06061c0c0833507830b5407f9446848706140c382430706225a121c243030a00640c383c111f1090e455824306fe234c2c9859f0d6e33f41bf88b103020f0c9b68fe71f4a03b47b14243848622aa47cc36711f200aa121c3c3048623e40c0824720a123e6009801d014522ae0c28187112f34cc1b3485f90be2434351897c90bf1a8434f8902909334ac691424380464184121885f109205bc676485f83060604692484991260a2444a816f0c9d090e1bf81830302090c1e0884910a2339c44b88a90d4223aa424c013003201fc00e80a3085a04fc09c817302de22ac6768ce711522264452885f1a7e44a41cc855501aa2122121c243078251c2121cd4906fe0da40c088f901b620dc121817302de353247cc013003a028c10c8183030e060403e8de902e604e409f8d3f11f2263c69688ea91f312644aa88f911d534fe0c18181106e3b7c7738ecf1a7e3b2a6a4c013003a028c1bf83690306061c0c084871a920f0409c813f1bd205cc0b78d531dae3b8c7758ed11a7e3b326a9c0951a9b234c467957d10c13526338833928e134fe15795989a67004c00c801d014600aa696c9090d42263a695c1f503be3a52037c381002606140c0801d00de53e2694c171111921de0b888769157060c0c388aa9a3b166400c90ce9a3315649478d2110a534563e6931c9a23126c2be4d0d8a86390424f86332505341614888b69a0305c443348f991f21a844aa4cfd91621a844694cf98aaa15842af8cce99eb40bc99b88c299e3060c0c294710cc609ea677c349060933b61488295051a22dc45783a50c9d339e04a8892992f0c4ca6b4c278c42309c399850d0a3242441a68612984f0d241aa90910a22184a264d33309912de636a851a95130c4ca6648bf80f2065c10d47358cb61cd2408c6b123b10d7e0e19000858355bcab68e6b01ae3b0207cc0f92afe0e94116837f06ba0b0445f82d481f303e41d29385045a0dfc830935b10220d7c81481a3007e47ec6e2435f874a0dfc1e382c11022094c16d822d26b61704539866506be05bc89c4a7384fe366c13c4949907a5042408c0f9045a413c7bd84d9074a0dfc8ed83c70cca44021afd14d00c64402160c22d01f20dfc1d282c1102255fc1b342c1874a08b41af902906fe03e41608367117f33b4032806b04f107ce0f988bf040207fc74248bf83e63e1c1018e7e83e707cc930435f874a03e4116837f007a4e146e28665078d03e61bf835f0e061c1c00082d712923e5c2e086b506fe0d7c00082d5074a0d8c4a482551b92) (q (ReplayFast.packedGroup 6 0x237e29f84a10af92376298902491a7213c817856111a6058246dd02f0b09235e91e958491a74a047ba48cf87621662465c199240d231e854804309a922de6be92df167922be2a4871e8c1319fc304868085ff06848e8405d80ba00e42e48de285f70bfc17d83668e93038c0298748915b0a9495b48a980d62222452c41b22d5228628c8517221a49ec769489d8aca14fc30084a111371cf42be4899849e092c17e426d84da20da446c56911191f3e1b587ce8487151412142518002094244ac7411a19223609094a2911300048f9480d8a7e2032208c737184d061e0c38410910b0e04987473587661cd243fc53f23950b261c382c890f71524ac348778b7645622d8c3550b61042e22f810a827b16fc09e48738c564ca2433c4231f29219690c8e2e85e70eac179485f8e0651ea42ed4b51b4d1f3e18992fa8f371c149ff478786a6555a3aac5b91b811bee2dc942c8cef0004997464f87124d8a2d8c3632731167e2b490ed0c4e16a220bc5690b521cc21e0c569030b0e0c1d48184836b0a9c34941858e7616c487141818e6e4fda0bbc2a502264552037c739082d01360269054802706d403780128033167479e82651f85004e00981b5030a060400c94f904b240a41c4809102ee0f041838940878305dc048828f060e23ba00cc013036a0f0400c45998e0652fa1e0c6150c6a18dc1e0828f11c10f0614788ef0307025c9ec4019830606d2009c1b5002600640c28181078225040c182592052024447a83078a7a0bd68948789048f21343fa4183830a060430a8637125a060c968825483070f044a0853906d251cc388401980de06d2009c1b5052a060c0c281810786091c00986770c6e0bd4a7c90290c860d243278279003222a445688a5114214f4249955880330c1c2cc859f030e52f436f85990032059c0b59185080919de0c083c306de091c0c1818525a2096412a8615069209ec13c864f0c86198c05786770622522445488ad072a012a33bc159048e19dca3886fb113a157424146fb876233c44504677915a22341d88cf08b2722dc98e45258a761c4a239c1df03ee3efa123c183030a091a1e1c38924910f060da83890c6a53e21d3c14109a10ac629b80f10642160a11ec3751af906d611e81b511360a54682417782ee23d2123c3b30f0d05de48681770df623cc1c7824682ef004c4848183030e05dc1d68119061e1b0415883a70f361f2c488884f2ac10ac627a890482ef0c1c25c8013121224340bb86f70026242418384b9121a05dc2928393048d05de42e836f02ee4db44358841109a40bc3e984f52b3e241447983a710ce0e4c2aa81632042014c07182b0874f060c0c3879b075a04b4488847306090c1e0098307121213ec481430780260e9c183898e874f217c27d832106de25f444a886110fe0e541c78981123613d43cd8976860f51dc4bc42298d2a1d5200ed2b30af9004e11485990b3e004c188801d06560cdc1d383c10f3e1a541e186df0e420dbc43083068787158ca6a43c18452004c00e832b074e0c441b785930b3e1ad41e0897d0a7a0eec3e6878102a603b433b88848783164c2cf86b50452004c00e832b074e0c441b7853707761f343c0815301da19dc1e0829311a50f061148013003a0c441959501074f05c43e74307932e22a445d828b11dd007618885930b3e1adc457885f06de00744be8861072621ca00ec36f003a24349ca94e30f020d048ef401d86de2184a3b83931a01004e2c9859f060e1adc11483a707820f0c123801320764db442580ed0eb240d48948091003a51dc4888877030a060412a834902e2193c46d8f9110cd00761908902802708a418383c10b26167c35b85630026060400e885f0a7e12b48e5903501da20543c4884d1a6218541498cfd04b253e41a7835123720292123c53d06de06041dd886100961c4c3e682471a4233f21e1c3c10a7a0e9c1b7818710de465437d88610e26025c1e146fb86420c6c47943c18b26167c35b890d06420e9c2b1836f07761f2c3e68781272a25f4256903501da560429d896510de265c0b8905b11110e9e1c983950df605c445d888c860f0f041a48171060d08a61d38229113205c445d86fb030222ac432887b11ca4f1c4b64865851e4cdc43248ab9a421e3244cc229117654d237dc393072205c44324677830e06048c343a7845221bc1d3890d0cee05c4444467786420dbc37d93f312c90e9e4c382290cee0e141d388890726156c44c88c70efe40bc97581611246041445548c792ca14ec1b78185030205540488254913321bc114435f86520d7a33bc22911a60a1c45d88ee8b4f198433b4307870a193ca9a425d9f620b5a114c22904ba0e542cf85990dba060c0c385a706220c841858307020a0d241d683c110ce2414934902d24b90f060c381810781169e12e83951132169c4c3489984ba0e541b781810a7a230c43085830d2a1a8407688991209230e1ca85a6912f1f4c254425d8b3e166436e899704ba060c0c3818106220c8418388971221097629e818503020a4c46b88c30f02210c8948d310fea024430a825d1221230e1b787cd263a34a244cc32b05b508a61b78187030208a44cb892711860e3c89d88610f9a1a5435087811222205407682dd070a498c46b4229872a08a425487cb109e49a448e924112d908a6188818106360c94491891d1132) (ReplayFast.packedGroup 6 0x255c47d87f38e82200a0aec00704560dbc47f894b10de25640b888750ac20e54380849f101a35a43a082630a7a255a003c171000e23fc43c849f09fa13dc43788811106223c4068701072a1fcc3a0888b0a7a34ac67386f11a69001e6a68d8109fa13dc4b5896f02ba1d04003897282bb25bc2b18e40800f001c34a86a102b936162b191849b0323fc6a6895a9aef246c00f83ed09a135ce3e38d6f89ba3dd26a6c4911a9935b63a08e409ad321d46a6894c9a5714f46954d5f87fa0ffc2c6800d07e535161f9887e91ff08ac47f495f8e7a0ff492a895e91ff351447f894c9aaf1f4ca3e47f38ac21fca6a9c88b118a25ca6a6c393118935262f5916a918b02d44624d45892a180a4afc657223d226e2c7843c90c715843e147af87de549c2e387168a33449c086422b894208aa11fc7410af908ae3d7822b079a0f2c0b8888b0a8620844478701047e21e43a0857d1b4e145c28c854d0ac6218c4af8d45110108fe11f822b113534fe1f392ee932f04b436c94d091ff1234301489b91fe180a3d7c7af0456265c0b8889b111d265e11f89970f5e08ac0b8888f110236aca3b884d10d21f4c89d886d1a670a7c1959194932f1ebc11581711106223c699889b8aca14fc44d43d987be265c34a93892b2a18541ec910c9a5b14f469647af845605c429e87f30f5d34ce27888808f5f08fc1ca83710dfe0f341e587c30f5e1f2c420885307761c3c375928e9a5b0e5437f83cd079615643d7885324d134ae1ca83710b0608a44304d298fce114a47fc48d10f908fe0b9823e8fe7157443e423f845605c4438422b894208ac3f9823f104234a211fc22b047e2084243849b1a5602d447f4d2b8726231447fc95b0c070f241e593f30a76180a462c3cb0abe231211fc7f312ea0e4c2af823f0fe608ac05a93370f1a1e443c087571a5625a43a08e4127ee18cc44a8519070e4e9c048891302ae260a11fc7f30796121c11f8975016a231685d93368fe708ac3a08d2d0ac20f2c46284870936256c05a87f2918b34b42b083a10e0223fc4628d3312b5231647f822b0ac21c041e683cb1b4e34fc4628d458a6e467c71e4d3f91fe15841d087011a674cdc3c6853719cd23fe11588ff1b4e150c2be85630a32145c0b9895f11920a4c49b495f87be3b4c886813f2ad64b8a47fc22b1a5a150c2be856312be25740b98803125e353c47f4d2d8ac21c0411583cd079649ac69680b5118a14ec8cf92d49a5b15843808d470f1a14ec6734d2b8796123424047f389021fcc3ca8d469a3b487c22747c7879a0f2c285879502c10a761b8931c84570a743e3822b07261bfc1e683cb0a7a1f0c3d7877f0f1a553c06681628f8f157c2b089750ab6157c2a6822b07261cf43e39501063625bc85a89188f8f237c4b5422b8f8e08aa688c5411a211f1e0b985350dfe0f341e5923f10821f0c2af89308457347429f822b0f8e12842be85651a5305cc4a347c782e61cf44a3422b8742158437f83cd079605cc498853d045516261b886ff079a0f2c3e187cb10824c7437b8f14853b25cc1e683cb0abe0a742b289990e020e840b9857312864cdc1b7878d27fa1e043d789670a6e22844bf429d853a26242af81730b12250c29580b50a760e4c4b3816309361e4c2be88590e7a56144cc429d853a25fc29b85898abe0f341e58173128602d41c9836f02c64ff43c689670f5e150424d87010afa1cf44cc429d853a0f7c4b381731286161e1c9830186de4ff214ec53f10fe4bbc07f890f06ea05cc09f8133128646141c9887727fa10bc24d896684c70f341e5850b0f2a1e240b180cf02a908fe2af856112e908ae2858795266d05763cf8900800f0e4c1b886ff0b12002400380050006161c81d936d10c22104425884d06360c84817875901e644a43b7877306020a7408687c702ba08fc131822a9a4b10e448d4d238dfe0f341e5893b126214f428587950c9a0b0c4a3888d122d1f167b087c49a3b05cc49b4d1986e20e4cac54d1586fe44ca686c5eb037134160cc85fd044934069e7907899fb1aac2d04cfb925205b2055c22d06960a9412b80ab20bd33d666c8ce328ee3042282c9770a0a40da678c96519db422c11e45398a7243c2673c3cb079a1eba613c3ab2591265e2a2936d207603b442593e12221263eaae933c930f09dc04293c088c31184a93498187560cb4964497d872a0dc429883bb0de21bdc91e956092f315c42a9855509f628da4bbc39f0926192c417496d8c6e420a4b2c52f21e1258631a867c92ab02645f34043808650724a9c035227d06162e0860b0b41004e00981848783004c1e044178026105a2cfc0130b3d132600984c88817004c20542b380260aca2d4c0130b510c36009830c80df004c03749458026470a4a0c0132181067e009819e927b004c6c4493980263a32346c0130d1924d600994e4925b004c9c8485d8026217242fc01310bd097e009825e826b004c09a49298026368a493c0132665219600988649247004c949491d802647ea092c0130249246e00990ae922b004c974491180264bca486c01325fd242600992e6920b004c8c149038026441a47ec01321f9168600985a0803f004c00f45db80ae176a47cc2430a3e3b4a47ac1f51d2d23ce0f48e8a91e333ec0f481f51e1d23be2b1840491cb18549ec48e186ae147439941f1a0fa4f7c7c081f11f41))) (q (ReplayFast.packedGroup 6 0x234e0b7888291a3218c468816f110e004c2a98533079a0f2c978880b0ae21c043d9884b0b161e2444584ff06fa114c894903b27f621d40768695266a21e2468c0130aa614cc1e683cb25e2202c2b887010f66212c3c68853255a351c7ba847d12e6229e374903a910f218c00985530a660f341e592f1101615c43c6885302de22049568d4708fa13ec4b54863802614cc1e683cb25e2202c43190251261218e00983cd07964bc43e6885306de0e54ab086f107750276009853307920f2c30a8635013920ae27d89828c43151c48187168b17004c29983cd07961c042a9850a861b101487780651ac1027646c809d203234a43c24013800e004c4ca8d81000e0c3449f8013132a0dbc1ca858b0622188441384a91c9204143e58643205e213c4318d47251e49a429b853d0a7602bc36086c9130a25ec4c88963124225c488488ed203a244485b46218b160c44003830d127e004c41589948b17001c186893f002626542c588a7064a1884415c82b0f9612a2415c007110e0c3449f8013132a0e5438083cd0796213c3e1928f24d214dc36086c9130a25eca2289208c43001c186893f0b16229c1928013132a0dbc1ca84a91c921f2c321884f10c64a3c93485370a7a14ec364898512f626444b1892111a642dc69385ef0482189c481458b800e162c4768007061a0a3c49f458b800e162c490830d127e004c4ca836f0756070c04c890b0c420c844438e49297a190c9d446218386001c186893f002626541b788b30b260a7c4a8458b800e0c3449f8013132a0c6c364858b251d114e1e683cb11f50c36003830d0a7a264429d958912c50c3600383cb079a004c4ca8701061a142c3ca816f1b12221a186c007002636044ca4013800e004c4bd830d09e22612115c3830e761c6a009c007045626442a3894b127e0e0c39d871b10061a9c485800704562644009856d110e1cec1c1871b256a170430a830d130a0f241e595891b0e188448a896311a2195c29d809d0992114c49087e30f7620aa4a5c007045626442a380070456264439b8d9512951d6e1b781090ab6209a38ec53b013a167e1c98712861b001c11589910e6e0c342b480070e62146c1d483b3127e23b438e86530b3d1c76003822b13220a1c6e688d08b3f001c2cf897b061a15a439883a9127e42d4490851b0456264434a8a891216195c484459f800e0c342b487310692146c11589910a8e1c6c84886ad0d4e0aca261c7050e6623841a488fd0a5210463059090861b13a400386d912421b3c36a822b13220f241e5859f12f614dc20891430ca616a4261890b070e1c74484830d11a21c642a483790c2a258c04e8453239a1faa261c53706ea0a6c351831701e21d6c2614d6985360c5ca714411800e167c4bd85370db224842b4822b1322438c49f836f1ad20e3c20885110a92258c89d87131ffe1f3404888d10f024e540a9890b01da36a411886290c2536a61c486d50b52242431d81a326a51046003856904562644871893f1ad2167c4bd86d912421b5420885a9071e001c89d87cd0f024e5448589390c7218ec6d44411800e08ac20889909b5323447ff896290f7194c208459f800e1b64490822b132215a447f893f071e35a42a384ad0d9e1b546d488870b3e0c348a1834f07124be446889030b523ffc38b863912c5167e00385690d821b64490822b132223fc49f8d6906de4c743e5902f071e151c4b8855f2212058c47680af07662044944890b11a21f3c7ff81b312c60a0c2cf834d10f536a6003822b132215a447f893f0db224841c78d690a8e12b436a870502923584294876712c610dc032840112060902462c4ad0ada13aa115c007045624fc46280070132242c29e83210d420a5414782931162229c47688d129222482462c0070456231449f422b800e08ac4c2853d0dfe0f341e5816f110e156c3e1884101321fd4485492b8dd21c3a261c3c9079a03c4261422b800e08ac4bd888d124205bc44383990132242c82a892b108108ae0039477045536961c9950090c70f341e5870110c5368e03c861100ea007a0b6c56b024a05b26d0c231045e405a6cec5c10d750c36395830c92ff13ec4bf4d9989ea26226c8cd6100ca023449480c29b1f13d44414d73879a0f2c91d83a11ae5220627d88809b1b38ec43c4d898c9a25c26c0c55d12e135a6003831106360c8449093b91215354e32b8b78929f0d0c4a74d4d8e6e42d269ac3b50db24f4a696c6d90e69231632d88c49a5715444ba4d23876a442a68ec55109012546190890a929f25cc2498d5292970a4c468492ba05e4cdc4b849178622363247fc5470025231614788ec8913196ca48422b8132242a003c1730912001c115892b09ee24ea244c173000e252c4a3848902e221c447f89370a6e24c43e2c3cd0796231405a855f06861f1247fc88d122e23fc498448982e6001c4a58947091221bc497448982e6001c115892b091224c24a5c173000e253c4978701000e08ac495817110e212542b0853b1295253e0038173126215742b18e410e82250c115892b09b613f449b81711a4621c24a5c3c9079a0f2c04b8d1c91ff0e6446248fb902a14f48cf422982de223a0aec8430f022054114903a800f08ac00388ff129621bc4ac8701072a05c443a856106de05744a7853704c635a20aec007045623fc4a5886f12b205744a88d2d1a9e) (q (ReplayFast.packedGroup 6 0x1f823a6c0030e99230634f8cd4917b0e4c1c889da91672d5c3268b4285d3351c5dd91091995083e30a80230b720e04442822d229a4404312820f0bc64d742d0870705d1223e8b78c6c91170ec40a48637070a08b490c91db26b63c44050891d270a2912443c0b3016a2e9a441cd4711033adc06f487d81b63b1a3d9d0250f6521e611683b102921c142b687350cb64d1c1b390750d1e0bf437148758e3a3322438cbf9158621b61c28865032a189490347f1a98e1fc46aa4869a0da218e40588dc9077124c24b8ca683a74d6c0e947c78fea2bf23e2c7f517f11ece2b8855319951e562498cc88e3b124c282470d87563072301d1d5019a036ca7e458b852654522c4d06d101514664ed82891389142614689ac89f31fd453f44d78fea2d9a055c923015501be1c4806e898714243bd936b057109761c28195053e0972247c1951a41122e3258e4888fb15c46ab881288a7196c47083b320ea4a246b187050702516479f870c879b1f2c42083bb0dee21aa1e5c69523390f2636487ce835306a484f88c686870a7c19488b2864f0dc491990272b3d098e11683ab1ef650549ad8f11039e248a114c3830219004e92e80131a8d04363a18335261d03e619a80f881df14ec1d085251c72553a009c0030d42014c82a936d1096038c0778759021a44a487f8778800f0fb426b40058e6e3652001c01309ea0c9c4b78003015e08a2001c327002613d44b7800512760dbc00380030a66358408c891f04c64092193c00700060c9c4cb84ad002613fc0028d23015e08a4498891906de567c18d838f0f9a1d9c3c0895b204603b4769894c8453004c1e58228864f004c27d8003000e0ed41e5910b015e08a44b5430d8bd60c32114c4930fd9001e2c5847d0006052400980070e06151c114896910c6262c2b584ad0a5210dc27f895922ca09042f5890284c7440cacf422988fa00144a3801312ea122c3014007800a11f44a3836f002614cc1e683cb13321bfc0038969045211f46958012800f11f44cc80131a56001a114c7c3013b1dfc404884122524fec2b8400786fa1bfc0098533079a0f2c3e184530efe202442080ed225215c481d87110122121c34a8615249d000e00180131b1e000c002887108fa223c009809d000e220204ec003002614cc1e683cb0fa21f4c3f4887d0aa238ec285857110f21bfc247888b10ea24444404007a27622344364005800e000c0b7888b000a004c44084f50a8e0f0444140078dfe000c0098533000e05bc44084ad09fe21d443e855108a6339c076880b1da63632003c8630006234a002c00308fa08a2001c8690026155429983cd0796001c00186ff06fa142c3d98ce70f2a1e24425880b02aa40ec388857101224fec41d8615000a121c4ae8937273e1cfc4b592c72212239a001c007000625fc00940078006004c0ac80070dfe253a003c0030026155429983cd07961ecc425809d000e1a5481d826309b63662131c00307960f3400985330aaa1ecc425809d000e1a5481d8989095a339c40584ff12ae3b4c131409d8026155429983cb079a142c3c4800301da114cac080ff121d001e00985330aaa0f2c1e6850b0f2a21a400184d5000e0cf41b7837506fa1f1c4a1890f020a0c9c49292eb13120cd42b491851a1a051a003c4d507960f3400985330aaa1ecc4258003000e1854698809d12ce0f7c8ce8957095a13cc4c4409d87960f3400985330aaa1ecc42586151a62339c40580030139001e00985330aaa0f2c1e6850b0f120554048956519ce202c2b884870f66212c00190df000e34c4131c967013b38ec4b94007802614cc2aa83cb079a142c3c481550122339c4058571000611244b38005125e001c1ce88e32106498c4604007802614cc2aa8ce71016098c2b84005802614cc2aa858880071f1400384ad0a8e000c002856900124bf404e871b0d4e0acc28d8b79098502762b48349069e1ccc97c8416801315a425685470e061c5c84886ad06920d3c20b92f70e65001600380031006151c3e280130aaa11f448984ff12b2001407693b312d2002495a9091128e0e24190871d11b1002623e809c800b11f4401891306ea151c009853307920f341e581530efe1e043e187cd068638246c19469099a515c4a340038e6e221c3e2800709f2004c2aa847d0a6613fc0018959122215c44b4848b12e9000e1c9800709721f1426d80130a66002400280031012202c409902f0f021f4c810815328d2567c28c80f2910f1cdc23e8743128d13e62a3847d06de0dd427c873b1022244a27cc547102223da003c0070e6e162a003c0130aaa14cc27c8ce71016001c2b844f98026155429983c9067e382400385711c3e202c20d878108c240540aa8e351b7a092427c83891b4e1c64415c5c707dd13e600988c909f222f22c5c47d1056004a003c7c502b2004c003817510d20f042a4858b092e256a434c47d0b1625d2431c4f500251f1600984f512de162e009853309261f1223ec0130a660f341e587010aa64bc4429880b0ae2221c468858b1ae60e8423e921d123e0b24431890688fb0f341e5801325e2214c2c5878d255a154c299880b0ae2351c23e83a1110e23442a3870110222404431c37504c5162e44388d10a8e218c0098533079a0f2c2c5878925e2202c476816f102221a427f958110ea03b49d9896510f123b6431801309ea) (ReplayFast.packedGroup 6 0x1cfca1d865b199228ec6fa82c303863122293c31302e600dc189852701f2302c11683a519ba114c670855302de28ec299837529020e84ab3815510121e9a229d43b08a5149e5dc828d15a6149c2c4c17319b9149e5dc838106724f2443a4313806e31fc149828f052a2d545dc8ad3062622ec670852702e20eac0e194151475149e45d8ce118921b240b88a3b088717cc89d4313806e31fc1498b55051e2ee4116829515a6110c6708313189218441988de50386525445f892914750c4e01b8c7f088633841ca8cdd0aa60a3c5dc829316aa05d4299836f0f2a15c440588130f021f4c6be83bb19720c4c4458c0a888700dc63f8cdd05262d541478bb9052a2b4c2448c490a66251c89d4037888600dc0b984d71176162429386bd02e20cc40e186eb06e20a4c5ab89c50686164c1908afc8dd72c7c6408a0b24c63e8c3bf46bd89ae22ec0b886bd05262d5c28c82e913891af658f8c81183a282c7e092628b1732043648c1c8b130a541488b1e8a4f29541498a9e89af162c4a84037888605cc221803709ae0a542c488bb104a08b429e86bd135a2b5436182e9255a49f4375864315222ae41d58541093e18dca0a827f0a4e073484384768d7b14f445d88250d7a1e2c36182e9292a49f461e93370f1a40bc42187cb1a311e2e41288d30f1a22ac421819520aa3032386c31b0ecd1af651e88870f9a44eca3e89fb275627aa26bc037088622ec1168c810b12282c26b877f108244a482a8d3101224eb45ed44d78ac2213ca4092330e190ba629e86c31ee900de28485890a7a1af4247878b051e276c01b82e90f1a22ac42184d68dd714f49f987670f121bac4268f148f17223c5c146bd88861cf42b285890a121af41d78e4506621ccc06280370ca6249c2fe8f388d7b16241be84430d7a0a3c45e8b7506361d9c4378b9c8d7b1cf42b28b8314160e74720893b18c516260b884428a13142454f828f14d5142614a828d1705123e640828f1775110e247844316a602649b98c088887110c247850902de1e2c35e8589090e125c24c93bf101e1f1c42d8cbb193a0f6446047c7aa6628c41ec8a168f17196c39f86bd090e036c472867c8b13271442d8b568a33239c5ab45098a122d4c1448bb68a13247c0b78518891f110c24785090f8e2eda284c381051a2b4419c816f279228e466f935901321e348328c08891f14c42218381091e03e40b7890f12321622247c44302de123c284878b088605bc24785090aaa00dc062853107021cfc9e481451cee037406b9590891f05bc298838106724f24431885b091d218e51489db12ee28f23c5c78b051a218a3c5c85b15a9142628489da891f2eec2c2878b091e1e32431cbbb10b7155429883a12ace44a406d80cd2aa1084e109828d15221b2456a4443888605d23e2c37120824c723d3c0db0ae1110e4a784430f4e0a4c14a8b5314aa2d0c46e880b1026210c3e9905522762bf409189208f4f31f427ccb1f25ba31b2221c907052a110c27c8ad119be02641ca947f1812216c393928f0c8652443d38c4689f308b41d8814909f2218c31b886928de1f1443888dd1016210c8368d2110d60d2c0cc8695126e52f408886e1148a443c48e487192fa332a434ca7f15aa2b0c46e880b1026410444b48638a6220ec3d9880b10261e043e981d719762fc482084a889f30ab41c2886910e1110e1d8865b20ea06cc43c8385069615b439a86c10886302456887cf297a311a221c3b10cb641d40d9822d1afe02ec43c8385069615b439a86c1268e14c443189130c6e110c27c89571585110e11683b1297a51bc3718a4504be04448e789370885244e5f88ab90f9e52f461948638a624fcc431891292af4224812490798fa31b4298902510161e040eb890718c5253e2c5894f12a32bac1478b1e929f253c1478295176e29ac29e8ba7204a202c42184d71a41253e5c1828d129e2a7a29cc1d7211614e24a7cc7d18da14c4812880b108634840ca905517b5218e0eb878110c522ce670816f116628ea4a6c37502a9252e812908b27e520d62c2902f10121554297883490eb21d467049478fa21fa48128cc8928720f489c493f8c2a4da249dd3fd18d9223e4478a0a926f1a8434f8c009263248ca0c492f96ae4b7466549258bfa368c9824921987a4b7458747c58a621f343e888430fd223743e2491f95d64b745d347c782de28e4229940119bd114e39f84528d7b14c41d2816f121e15c4404880b0f02210c3e3837f066a4f249318f3b16ae1af44e247c78a62498c3e349198926125c653896d012244a4489c789109a1f122c4c5310b1215c2487c54d2aea242e39f92c6920f14c44458c6d17b624066f7902491ef409485882c291b714c42b890891009146629888f70a32236a453c0b3114e16123c5c531147a30343c5858491f71e0481548e78d922c3a28cc4930a322d0c473858491ef155428c48db8ae24b6c40488db138923b624c92da8b9b17342c244d7832a135a443c8431a4241540ca89ea806f221c01b48e7a3364b7a453d15d0f1a210c453421397761b2410948e3a4fe075a46cc097012a2ce23aec5550eba1612459c64d1991126e24d93888fc322cc4e247c18ca21f043f048d3947a4cdc66548d18aba3922464c70721c120961ca83931479187e30f8749904a1f82001c0030e910836001820c8017000c00547e18006)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x55845fa44858c861212569c5691a5927364f389f10a0a2732568c4ff14292b0e2998602957328249ca89e292eb40944ba8570824b15bc0928174953f28242e78c6a942f02cc5bf4125805a05242b58a17095a2ae4243849311a612645f285450c6e2a7c29985290872049423d8c93071241642cc818111cd11ee23d87f49573285c256856b029200b42b78ac314aa459469193cf0bd6475c3a3840128ba00540068ab90ade128c05282c09587052431a85470712365438f873702362a244734ab98a8a0f7429491b908aa032a54fc3ed014211d248fc8ab0a0a247a548ce9b01a23c6a544c389076216641e1883b148a442a51dcc13272a336a4b3c967147525a64ae811b0ad61b64712919506160d2c4b44a17a9ea285c1d888c1221529fe80a825894d731549ca8bd294ab35248b248cf845a233a50bc4ff09f6285a522c03f227d28f611e958101e2318251dd13b17a1259e4b38f149473125c3ae4a2998c214e463c4a17851e2e3a505c28d153927ee69193cf0dbd27ae1a491ec9333052ca024995943a1f5c6164991a356051a4c5c28f172d236646c809f003d262619b9238930f0e4cac149859d3607a47d449838cea1d424bfc55529f525ee05980b517490aa615492b681cf0ed42b48167011a25ec462843d1c4a039c9ea497b8c1e52c24bac55512e713ec513497189f62e024b7c195205125ae5d580b513bd25a61ad898704b5259e3fa83710d3e567c5e5496584b6096411781a1226e01940b64963a2be2f7c34f8bd892bb0ed431286310b52105c4adc66526452566329861285570aac2cb91a892af143c8fa49518c26168231ec29f061d18ae31e862b0b41236646c801e929f198433c494b8db61b4c89a494781aa033477f493b852a0a345c44937853e1b6c9a84931a5ae184a497c001283d2486339825a923f48745b64919872a0e7cabd408fa26e023a489c49909263252487cbb51b562f02483c493092e32b247ac3b119f5239e381856b095a534435385290bd61b7c48193cf087645f2065ceb31e66032c77f48e5a5f221ca46cd13720c5234e24c8493092e3222460d0b7238241d245ec56b017622f4494469389661a4a45ec4b5202d22ce14a8ac89157487460c4897852a299a447d21d188122260909152910f560c5fe4879872a560c90e8bc8856b0dac15a482591ba2092345c11f0d1521d6661871d176521c61478b6290d31c74513486389f631aa41dc63520bd20964b287e189f632923e3c22d04a91ece1a992b68f4f124c24b8c5e8f2b13ec504478b845a15a41d9865b0e6a1b3c36a89308d17045400f465d80ca007a31dc8f51f01084e31d803706020e0c31a8dcd0f16149c109905f261e4b841e1452787465372109c65d0f2a00dc1808d870a8e18ec6d385330a4e18ec01b8da70cba1e2c3ca86e10602361c2a386350a660e0c19a83c706aa4ed4109868b01aa3d023cac0370602361c286863b1b9a0ea472190e30e62195c19790c88f17197401b83011b0e151c31d86351b4e14cc1c1945528b20d541d48257032a149e3c584970a4d1e2e6198bf11ad232ba293c52712f11bae1cc86bd86ea4ff2345ca310aaa15c4404902f0b0a13ec5d7465d82de0c0231dc0370e860c02293c8091016213c3c0823d0a4e3032314c91d039e09f227ccad105222d4a26bc0c50581123e1de8333245d0c0601b848f24d61d041808633093e4fdc1c384f909ae2254437958f01220f7c31482930fc22bf45a5878d0f02055a314cb1f141631b463a8c810be7466432644d7806e123c2a18741060218cc38b849f24d62254ac780410b8e0fd435384d7123a19f2180c037091e49ac2f984f90c520a4c4128b39138a0c045a14629941631b405a8c63163e282c32e8c808be700dc247926b1176135a2c4c1cd203913e60b8848f891e31f401b80991812162466385f314720e4c99b902f0f9613e4a3e8cde89f31cdc6d384f88be70a3c5db859909f116262478c7d006e32dc66393f30efe40bc1478bb70be6337c69e85888be74fcc3c087cd013251f460444f985262d4a25dc88904f9123e0ba848f097613e4390839509ae0a4c14a8b4314aa124c1b785330f66556440488130c86213c3e9956107761b041888c270a3114269d1824311f255ac69244f9891e00dc4978d3d09ad123e01b84f90976123c2cc8174891f14cc2478633051e14245d390251016204c3c087d32a9e51f4048940716cd123e1c48181091d166682c83c30b920e24319905f007e08b40a4888b076247e42cc8e210d1624742c9c8730b4113e625d84f90b2614cc46c85f312ca202c3c0954e8be70a4c59c4593897613e43908037071218d4299883b0f66202c3c0859320be0244aa74593851e4fcc5ce4527a43a2f3227cc4bb006e13e426b892f1a7a05d227cc037071218d4299883b09f20f0c116905f007e44fc6bf852689f314cc1478b9d12962e9a25dc0370976318c27c8593190218cc299838918da1c748128b831012202c82f902f0f020244326815514160dd44458bda8b271cdc6d384f88b134f4451c452799764fcc3c0880b0f6512ee01b8c6d0a664094404880b0f021f942a88533012e35f411e883322f62004219833f17b618543e19257097631d2189c63b0c52168215dc69501da0aea01bc0370626149c5aa858905122ee41488ad306724b7c3bf902f1166) (ReplayFast.packedGroup 6 0x46120cfc545095a067c0ba46038ade05d407383850292180c116921907624d6c48e827f04f64ed431fc5ef1245180e1e780cb81ce554c256856f01fe046c8b2854b1a4e16043a380cb0c060a7c1958dd08c0717ac1c286df28ba166c15182dd09aa19840d09209083619fa065d1650bd615bc25188d314aa10048eb883d019516062569165023617ac3b183851a462574367944f00ca452c89b8d91034625642d0419f829215ac47284ad01fe4594855819f2339152e981807d23ad0f3e2b783cf02e912161ca838f140111ee5138dab14590f3e29980e7070a15bc0a483cf204a202c3c0954f012211ec11683b126b6222c90c905f10761f1c3128a730a9600040d088bc88f70dbc29983cf204a204c3e9828f10161e04aa7809127e6202442780e7070a16042428637280e11ec82c829504b609641aa822f03420b2cacf816d0186545c52f447b8a66409440987d3051e202c4218385121e12a4188829508f512161b78ba3090a12a4ab083ad025a245a2c0c28f12ba34cca0382952b3e297a23dc8fb14dd0f3e0a480e7070a11ec11683b1111648649ad891d04f609fc9da86350c4a25744918865039e0f3c4598853101620944474505998a487461d4485ab3e2dc223dc4fb067d0f3e3c0884327e632946d58caa867f0a3c5d242bb8a9224e2092c8730b51039e09282bb08f60cfc07383cf0a664094404880b205e1e0411e958101da3b6c50285cf058631a44468c16879f281c2aa8533079e1e0440585710f4e2c3c4888c70879f08f4ac08c5f01da3b6a073c125067e12b423d82bb029215ac07384930a6640944058781108608f4ac080ed1db645942f5905518ce1c0c2a3852909a610c435387ed015e27ea073c33f08f60aec092848518e2039c48887a681cf0aec092847b067e1214638853301ce31cc678891118bd039e256916502921c0c2b585470a5210c41c48d2310ba317c073823d012e4bbc3c283cf0b01121682a8b0f10962d9c62f433f88f60aec24288630aa2124c29990251012202c81790970f024e5455c8a9f016a0b0c63d833f1835121623d82bb024a218c2998375204a202c3c08843272a28f40aa809120aa046c31f8c7888f70aec0928bd70926154429985711012202c817884f212e1e04242847b17be1c0c2a3850513c602d4161864d17860cfc5f04505895a2f5c0a4856b0a5210c43018be1243a2f0c28293ce8c07348c282c0af1a39121615d84fb17b111ee58781d717a90cfe2b48484862714cc2a88d7d012e10cc419833f0dfa200215dc1250626124c24b85330576180c50f89e708f628b448889728577049418985330a0a1f44190847b10e21e0c3c087b70f9a0ad4a3e9583068221e412082bb1db521e624b8493185e265c4834871895a052424b8493204603b476d8cab0712151c31a811b15124244269873711cd1f46299849709260c8423d87d10f021f34ac183410722538c5d28ca50b32330a3e8c5332a9e4e540488ca51986046c31f4505824a0c4c24984970a662fb431b85050f9a13ec3c08bf72a9e02449d145058626124c24b8bed06de567c5e493cf0a0a25a45ff839512fa221c2cc88708a0b0cc414a8a7a88fb0e240c043138ade05d4092853306264094404880b1026213c3c087d327e6408c07685051db61f4415a887908fa560c14a8c3907222afc9968ba290f314cc189902510261f4c404884f10161e049f98505024a408c0768edb0fa20ad442190970aa2265c5aa90550e6e30da3e8c56b22762f1c096899715aa4612282c5330626409440587812a9e02449f988130fa60494282939502361f4443c863f28fa32d243cc781272a210c299847d20aa336a3e8c533204a204c3e982b510161e049ca93f31086202484b85510ad6348c05787d1071212140c08c308fa30ad482a9583052a31141c88acd09122eca282c5330626409440587812a9e02449f988130fa61f4443c84fb0a0918fe31f854920b24b948d9849d08ee11d448292d68a0b0e246038bef0a0a18fc82f8b6490f313ec603897d18091f462998313204a202c3c093f310261f4c40490970aa215ac69180af0fa20e2489d848503022f1a3e8cd23015e14cc812880b10261f4c4218809212e15442b58967090b121471243138292049443c83130fa22d5c3e8853308fa334482a8b0f10962d9c65647d18a6611f4261c4fb198911f62a9847c862715ac0a481250e0a348c44b8389098612b42a38529011a45942f583fb10ba1b3c061891b06264bbc1f380a520bd130e44b88791a9a130c27d8c3a89870c841c4836f0a660e3c6b4829b22761d9c38987cb0f9a1f4465280910f6a1fa431f90590ae21a5426148979a4621e42998125112e265c19088b518820e3c89d87670f9a32ac3c091791db522d682a86a1161e212c45a8c2f16cf1d6411e48978ad62d9c712865b12d20cc4147889696cf2d9c6618d6918812d9ea3b86a1116a30ea43cc53316ce2ffc2a995590ae20a3c14a86431012204c5b18a7b109e1f4ca48887896cf04945b38bfd16ea12b44cb8bc9071e0c6c8b2876710ba2fb25bac4fb17ed2d9e29984fb17ee2c3c4cb8bed1792025c1c7831b0e252d5e1c48547023618d454488e70e3d104620888fc96ab348c057848501592d4e36c830a8c9f151c39b864e96970a3c5cc4b0f848236cc76d4aeb99a251dc6624ad58d82)) (q (ReplayFast.packedGroup 6 0x168412d8873013e19a40a3930912350546455891702a10bee2c289cd257228b438e8a4282db03b4299857105f6202c3c088152b022daa0a8c051115600f40e587a10e861cfc1df82c1013e05b4345814701fe246c07683fb113205442aa855115a1054616080910a664b640a84899892612644898c93142a2f949268c2485f715c43ae880b0f0224da0e5c03d00a20efc45583810ade22b439f87431a0a25642ff8fab044600040cb81cb039250d417d88990ce619b44b288c905fa24c42d04899a86a00049e782c111323f6c42dc493092e241c655885b143d25664ac84a30581256609090b71a0a4cf418582230436243c18291590cde433412581872b2a184a456c8ab12b222b249bd581139924868ae8cc0915b15bc25188ab00a200b416088ad107a43123d0c00d032e3eaca9f821a807b00f449087a11223048403c89108f43248401e87a100a20efc45581210c6e19d43368d0528de088c43988bf03962572490c937007a1e842438051070205bc03c8075027204fc46c8763256e0d6c39f8743124214cc048896792f2202c3c09129129a28ec5fe871d16d5253e894894d13dd00f63d08051115615bc4a793f102420efc1c084a31a0a00f449083f912cb0d6c118830912bb1b4c2d041b5896606d24a7c7a10ade4fc449bc7a11156245e33a9180917f0c2c18482a503922362456c83d044602942cb90b2814b0efc1c094751f56488c89e80a50496006ca6f47a38926125c5f647a180a20efc45583810f4618dca3788bf013e1a2c45687a1122301d448847a180a218dca3788bf013e1a2c7888743077e0e040a380ed122e26242ff81030f423eaa48bc91709261264649928d191d22b631b946f013e1a2c456807d00ea04fc46c8801256e0d6c12b813d1f1a19ea456d46f013e1a2c0a388ad29ce429438a48bf8582096423a807d20291e8e02888ab129e1e8c090803d00fa1f5e85b91d7061500f601e866f04a63eaa3d1c94f107a22ac3d1807d11a624da3d1c94f11561e8c4ac87d68f4742940a388bf0e2a1e8a3ebc05102de1d0ca79873f020a234c4bc84ff101226543eb902f24ba25dc56849598bfe46024a7c8ab058201f44698075126f01f48eb90c51fb5247e8eb8956915b028446c90a5043600043d0c24b0f41049e09388ac922f0b0404880a1013e05b4299868b12ea051c40580ed2835244609f88ad11b106d636981b4807b0e040908147007a46ac8a0801b032a040a487c66904452396894815506ea304a465d137128120be5758bfe8fa306ec269463fa106291412b43cf8c7e02cc1e7463f945e02dc4f0462b8fa220bc53844bd80360044a57816c83ff26140ff863e83f31c1c3158f1083db07b425e84bf027e3d520f6cfef027e13047a741e383c607b40fc81e11d1e12f474a41f99d0e12f474041ed83f207b47bf84bd1ef1078e7c488cb03c63a62465cfad097a3e9a0fdc03b2ae5079641b81e503f607847da41e59faa07947d448bd845a0e049339082916b0314459c16f00a122ae1e280508faf274c3eb8b6e912f2a9c559853915611e860a587a0911706549cb904e8fa31d744d9859d873e16723c5c67f0c1219822cec59d105d1e0e72b81eb1ca11abe3578e7701ae3b1a357c0d1019a397231fc1e71d21160674881eb1d55146e12d85c504a912ee464862a879f02d45d642fb824e44dc17d41a38bfa52e20cfc87b0b52168432b851a81cf18c42c7858d1196253a065c419081a3a8a028c05101ce15bc0cf856f02ea160407383850292032c116921907624d6c48e84bb0c7e41d2065c0cb00a315bc0ba86af0c6e0f3c073888b034601443c1849310c51e0e29988bd0aa6544448f4051870a0a7c09683ad279e0cac3cc951700a206548a541a381ce1abc2c083cf1066348c1da8417111618dc0d194f48d5f15bc0ba83cf0b02039c1c281490d5e08b490c887907624d6c48e84bb0c6a22f427d8a288d5f0f3c44b858101ce15bc3e88dd48b03039c2b785810f064864aa987470ad21cd4092822d070a1e2c3578d7e8f071604073856f0f06222c0ba47838b021e0c11683cf01ce0e142b78533229e1d1c1e1883b0c6a065441e8e1d276a3deca08838d07624b4c3d385711012202c817884f0f021f9445988ab153e4cdc1898a0490bb0fe449148258ad6046c47a47838b0208b407383850ad2486439a878b1afe0494357c95d2769160607386af2aa615bc3a380e70d5e15bc2c081748d5f15bc3c18747229e039c47290590d521abc45a81750292209442e88e78bd65172472c783079e225e2998863204a202440587810fca225c38e88bd89f631ea3c1c0e70ade1e0c45a81750c6e348c41281a3024922d61e794f4916731ec634831318e5225e5bf8b8106262df2408c5471021221e4438a17140d221e05a80b713a121e62b492c6897708b41c291db04ae4ed433c883d034212ea438c50f254d04be097812711b1219607f8eda90bb0eb449b48258236255c96b8637093a0fec23b88250ec60e1488588d906aa412a419c2310c45068e24e838503460f842fd914b00b610ba412c09f018520061c2930a8f07039c2b7876302ea348ca27913f0f051f460ba870512ba347c0ba83851a460ed436786d5289e4ed48a0835b03464d423c1c95d076a0e144b24603907a096a1e7c0e70ade0f3c0cf8602824b1cac09246fd80d2) (q (ReplayFast.packedGroup 6 0x25d44058781101240bc3578091066a253c852858505ea253405a8b6282db192424381ca81cf00f400c805101ce05bc062838106720f1c1aa94a1075201f40b78da70d5e1924048809f08ce121c3459245028e065421683fb1235039e0288381007a515400c8da702de0ce406283c706a60d541ab83590752528407386371b7649144b7809f0d1607fc43985dd0cf21164232821d096614a42a6889902da051a216c53312cd07fe324866b2a6e0712073c139027e01d40734151827204fc073d2b711b10066028816f007a039c9558019090e25840ff4019807a039c02892ab02de180c06283810a4e05448528019028a14cc2ce8f33085a3ce200cc051070200f429380e7255605bc30190a5018a14cc2ce82f50032245a2cec3cf0aa616742b88809109e48748fb88e485eb39dc0f48f1682a303142b784a305ea19f499d863502a217a2301c0c50672180c03e85ff28f21abc12982248c0715bc25182f523ca19fa2f4c4ff112d177633e82530581054633e81511f7a094c98943bda2ae4bba17ac56f11a6128c324948b0497513c89f4193889a064a073c8b501cd06962fe85a081cf00f4028838101ce177433181a50cc219ac118825b04ae00fc45691e30c9106960738051070200f40b783a9078e051419c83351a4e19ac32982c110fa0244a1185bb0bf63734469853320a60bd2073c051070200f40738145078e0ea443340e780a20e0401e852701ce49c40b78643034a0f1c3a893c9071a14cc32484870c550696028803d10ea06941de94c5066a0e0429385e70cc2248c11893d5290a096a0d2c051066a050409d856f00a20e0401e85270ad20ea439886cf0cae248c34084a3080e121c32985a90b461c14073927102de21d427083fb034a024487b9483235e53642958367049617a417a88ff0c0622ac4a6877f205e1614a8748ab89f629f2301c99f134235a44d545e99a1e3a4c0688e7d2b523a1217ac8ab05ea15543ae952b0ae10bd617a89b0834b146c12c81a50401039e1c0852706720f1c1aa83a9298a039c2f48867038917a62f48d9b0c0642ca464cf1107024cc41e348ad842e192243ec3a9082d219e43385e70f15216e83585e523191f761d188c88c93523406e80d51ced05464a3887d0c91029684887190a8e4b9201ec0a500a200f44b681510deb05bc377c0652271071619c822282a30e941168381229a20642f481f912da18dc050809f04ae054426c80ab839a02aca1a836682a308b483981c5123a521c46c40a580a200f41d2822d070221d4052832f024223240a886ef124618fa377c03d014a0144197822d070203e40b7914d1bca1cfc3a1866d0cd2199497686ee814b01441c0803d10ea03e411683a502de0f144b480a50c7e1d0c318866f0ce6250c12a8251294a1bbe42d8fd8814b25a402883c5007a21d407c816f074a08b41c0914d103217a43a1866d0cd2199445690831e22095c41e87dd2822341405294a50d1e216c54887a10dde1bd48024151839e0542496c011032e0aaa31fc22d070218fa456c3a5045a0e041b386651e2121d601181371093185470e40ab854e073c055482f8d4628d2047c0b7135100f60478937007a01444178423078a349c4c147ef8e0a1fba417c051011e121c01e816f0e7e1d0c33988ac85f712b468d408f916a023a0f1c5b9278504f6286918e811f24dc01e805107020f1439f874312ee05bc047849303fe18dc0f1813900f601dc09f88d9096a1d8c1008257035e04f42c6858f0cc2474a0f1c2c1013e0284345814705f6349c1fd841d125a246c35c882f2846078c42488750d422fda17dcd270ea107fe24b8493120e2e6465588a7143d023e028816f12ee1d0c39f83bf078a24dc01e838103fe01ec03b813f0272023c46c8edb0c6e12d43b1853312ea0804404880b04b640bc3c0884301220bea047c051007a24dc1e283bf12ee07fc09c813f0702023c4b2866f04a609b24b2d46d045e24dc03d913d00a21cfc01e83811e2245041b3807b07f2109433d86610b1e06bc74e8fd8811f01dc03d8137011e080412a825b24ca4d6c42e420186b603ac89b41ff83fe032468141ff87020b0454881ff04021e842fd85f70cde4e940ea8f1112ca3454a15497780a21d0c39f803d12ee124c5338ac9158e05bc45389a892ef01443a1803d0a661cfc1e2816f115a555448b866f0ae21d747ed880913661b04427839f0e49023e03b807b0a3e12d4047840a92e715a47124959896611a247dc59120e122b61c088ad066a23ea49bc03d00a21cfc0b789370a660a3427f8958922f14cc48b49698e7e01424accb8d172e173c4e948e593ae273c92089e085f714cc17d894f11ca19348948baa91f714ccaaa88ad122e15c43ae880b11f626c249bc1cb1263124c24c8aa8839714cc27f81ca922f299c53885cf133924466a888bfaa460962456d5550a6615c4405884311564ae4537875d136122ae52e875d133d1e8675580d11e55072e531875d134900f6028943d0079054636d830a825f21cc0c3403d82a204bc01e84ad115601443a1863728de01d409c813f12222364852919d10024adc0d194a482a304bc455815100fa04e43eb4151825e00f402888ab0e7e12b403e8079027204fc85281a307e6134426a88e712ad04be01e8051077e22ac1c081cb02a218dc682946f025e22fc36986db12ca) (ReplayFast.packedGroup 6 0x276c57884f5042608e2578c5551ae2562427a84fb04262e6c56e8ae892e3074c4ed897115862e1a4b8c7ed102225c429984fb102256845d249db93be13d427d89db10222762570c32b02421b6c2f7830a86670ccc9e44463870e4fda0e9c46303a605bc578886b15c12bc696e8b7e95cf4b745d245978b2e4d5a231c86b08c6074c0b7828915e52b06563923f1581118e0b781d315ce118c3f6c4f50601118e0b78d23015e046c3b180190ada1c140a4944f01ca152c6c890d90f4e118c3f68433051a2a62072c4fb01c92bbe0ce952e927f44a46988091127d162e363858a95cf074c0b7886b2ac621ac5734aeb963a48749de92de95cf1c7423144b182ce12c21eac8430f020df489488150e220244076861507a92b7e3658c4e95bb125c96d461f893a0f622d6c5ad0c3d1ac61c386b092e714643658b1491bb32ec3658c388c7b0ed49e789731a6a1b64096863d06522112117c22f20c5074e14781d311ba2b564358adc91bb0a3c0e98719a5ba2d8a358c6b124a1074e147871910d60edc2b788dd070e1cdc0c081d291bb0a4c5788ae7072a124c2998deb29de1b0436483371bb62b7a38cc28f0e3221ae27a82128e3308e41b7829315ce237427d880b15d21e044218d7d10d62b9434a929b09fe2b8a11ccaef25ba2eaa0e9cdd5015a0ed40548387029221ec2ce865703a6242411c871926be199c1604ab989fe13ec64c4aa9806a456a41dc5531075152e256811b0a964592553c7471fd12a7e96f8b4695131cfc32d8df494e715146bb47838f0607a41018ee094bb21dc8ac85c10cf129169518f070cf11a7630a869c947b40bc98c4a3b869645c2008c011001a04c24b0c38b06cd032e51d80cb12c128ee2048413082a3a92517c04507e50e9e0a094ab074d28a66018fe6942f0d541ad8331060923fe47f8852843b168410e94a89403151c35385e88e3f151c38f46e584b2096c2e483550dc9275e4eb8c848e2f151c38b867d0d5a1a9c48e49fb929e10024f0c34b19dd0a9615280f724d9188639b887b1baa02b42f2862086e70dcc3da92a50f5918b639b887b099218b24ebd16f18dd18e6540829b152505fe190817e857718e415d430f8eee0c3a47fc7b50f5a089c47f49cf86a60d6c1518a72900b21ec6b192c70a1a23f20cfc01f12362012004c87b0e6e00240cf84170b521a9ca96462d90f61cdc31089030c5a273c48a459d8e6e354c2ce415786ea055c351907e91ff0e2447f40f581ea03ec00f4009895a00223adc31b0eb5273e49391be82ff0c94540417d82fa05fc3bd49cd8d420ddc46b49a58342007a40fc395103e49a23afc4a70ebd26568cd93ae9157158438088ab20b5261629f84d284c70e1413149838dce0c02213c37d084d25f6321911891170654827888b1b6646da4bbc4a128c125d6366830085cf0b9c1fe4969aa4e43ac34048c9922a4242247c44b0f190bce11683a507021c0c3a18d870c6a1cc46e6930f0a2a18fc464948325da0bcc24741d583aa4aaa4b3d49b28f925962bd8fd488871b24221471f87121c7c92b92ec92c33fac2078eaa85cf0b9c4a7c5e7129b42dc13e424d849a46da4a3c0e30015251635083210d2d24de0828d848993163432b84c8925f124c652492d812a2c22495d2d51679245e119801e92230e049e448ff84ae4f8c38f433d867a35f2472d2eb1609236e1198866916b0d6c1a682d889df1c0c7bd86030a2a13ba1e6c371072a25f41e687cd109e210c495956091670e3c1c989f680274154420902f002522b659f92dd195900262a392fd001122ae25287c291530ccc98742e38cb20b8a44cc1c30441225e427902f09b2201a433c3ab2265206632c881883a3074413e40ab800202aa430c73710f102761be852f013921262b4890a907715445a448278e7e42d2079c52f01e51ece318934c84d31ecc13482671e25040635981011d8920662fb867e900b151c69f42cf8aa20b3a3d9cfb904ca3cb23bac00d1259083e337820e8eb70e643ad42cf8a5e38ea0f9c3c503e5075639f81d4833f1cdc0cf4209859e24ba02ec20900b912161c984848e630e2441d42138032084a37acd6b11510d7e1d5835e8d2f0dbc430462b8726209a2dac02f0b69180e1c289448bd30e2431a871e8bc70e441ca839313c1167639b887b070e1674484850f0e3218b448a85a9271d177680c8b1a8b3b0e1c484871a8a9b406459244ab8aa2155450340f391b6201430d8507201503961448b1c813740ec04d80e501e61a5c3ba84aa88cf0f9c0244465aac62e22231c289163508de21d823688b30dd48b142f599a60552055c22d015507fe01188492afd03e6852805180fa17fc0e2403d8ec6102a00cc051007a00640ff80f912da1bd417a40f983fe014401e8019116603e417a442d840607a47df42f58702206429384d881f353844a180f9117907fe00c8051007a0e04a2d41d58ca621f20e5c6530b4105b61c081452791039e256854507d6134200cc05102de031400c80e700a200f40b6838100f601dc0a28139027e23643d983c681cf05b40738019039618dc48841cb807a00640b6863723ca1a020b6c8b3018a006431b88b301ce00f46d3805107021abc324846508c61274293816d03aa072c25683a709a20f74169924483970bd432484870a66072c9e4859c83ab075493885e30cf1072e32484870a66)))) (q (q (ReplayFast.packedGroup 6 0x2f405d80f5026a0cdc01282bb09da1c1417187fd0d9e1b540d380490ba20c0a024c0250e0a04d417187fd05761b3c36a81a7017a02ec07a833709da100415d86d5068a04ac054804907d21caa0d3c3b102920b1415e81a723750c0ea8d941285c70094139c30d057504d601282bb09da09cc2798d61026604d41718d7f219222d209ac02509e635840998273057613b49aa83b1060604a445a8687026a09f2279c0bb017a03d4a8f44ed853e046419587c91ac2547c05d80f489571e04421870f116d0c4e3c087e510860c4c14a8d7d09550c4ea758ac10526294c1898a4e89bb46dca0942bfa68e1b8a15dc56d0e6908d614f879a804b009411a829f297a0cac09f811922aa073c89182bb05b600e43b287fd0ee10aee09f829f065604648aa81cf22461a1c86a8d010fc21ff211ac02506561372109c4f3057d009610982bb004a05bc33b813900fa01e43fe8234857f13b415f4235860215bc25187470dc208d233bc213066e13760b787ed04e7046c4b887fc842705bc0128825028a050410987ec846b234c26e421382de0aec054856f0e8e0ec488587fd046a012410984ad07ce2952109c7fd015215bc15d816f0e8e0ec488582350092084c251896884271ff4054856f057605bc3a383b1221608d4024841b15ca0aec0b7856f0e8e245c1094235817a0ec40a48677034e08d413986410cfa431c33c482582de28e441280fb05b600e40a3811b0fd928e651c87fd079928e615d816f076203ec3f6811b2216189c52a84ad2a121f8215fcc9b277e2caa012c02502de0afc9cd88258fda1ff63b188248a974fa412f801f00ea4c0a15fc2bb004a0afc1e6c16f0fd90afe19b83b10236442c3b1854b104a542407d87e0804b05bc3f682bf00490b1e1498b28857f0aec04e853302de0afc0b78a38857f124c1e68a9a804b009415f93e901fe1ff48ce84d50a2e42a447a813b28110afe0b78a39042714cc55c8212804b05bc5738025057605bca0595090fda121c1d881490ad6046c8858763104a03ec3f082bf058e255c27592d722d6148425983e323761704238402582de0094573c7ed013b4fa404e8824804b05bc3f682bb2a1205bc2b787470762056426d811b22161d8c05d80bd26ba209407a87e1028a0b2c8b58407093a00923f0d16b0c4f01ec0a342bb8e060e1c15d829f02320cac3e4930d22aa08cc0e780f50fc10aee0b782bb0fda0cdc1d8856b0236442c3b188f501f601e4a8f454d8a9a31a215dc16f0fda05bc15d862715cb1e9c24b849315a30a4c59a46278a6605bc3134ab99016204c3c087d325be2a56525913b1491189e313881114730a4414a86a989f62c72313c21310161e0496f8a4b27e6293a109c571204a084a15dc811070e05bc92882bb0c661aa448e86270b4228e42f0867a9473121c24e8a39052a53d251ccab929ea14cc1498e9f0d922922510c80b0f024b7a26ecf7109ba4022496c0971259271632d85450ad243b436786d5121a4c442d486b307d6426a4dac5cf161525e690e89f927da26e248bc83703ea3aca395c3b30e561b3c48b42bb8b1a163c15d49738d8e2a52239c473207d219e14f886700020b5a258c4b1125124ae2879278922f16c49bd442d885a50e2484c9172821074632c81d091530d6c57785b0914f0de4299815290d34a640808cfc906b1b1c4b947e18762052416f890905b1173613b925926b9009641b8f571ee241dc0128eb28427154c56441d386fe22a204ec4ad225500661098019013a03e40e98037066a0dfcac48533279255d42e693af14721e34a068b388b9b271456e8a20803302742e681d301f220d43f080191c061d742a98add0a7227223f0cd710b3a00643f0880b0f0240644ed47e18a5e125c4bc45cd81f221a404e81d30032380c2e687e10a6615549d7878d0f0224ac96f88a7167d1f8600c8d71115a45bc3f045cd80320e74ac485cd095a1514432853315a245bc4da84270f1a1612568c3cf122625fa4dac555132a2a7a2e6d589003214cc4da88a70b9a130a4dac289136921a604e80f903a600645728e0309fe13ec4348865143a1c745684ae5851226fa56acad513910cce1bf833295ab4b74516409d813a0c023aeca430f56272a358d0a110a50f3627d8cc3079a130a072c4fb1681027656a86b101ca027407c88112a261e9c3ae40e581ca03e2255c4fb18c1039600c80e4813b074c00c950c81370df437f852f140e12ac21982cf013a1f0c40587811086055404d81528d631ac41804ad5851e03e2358c0f9051e1ac24dac4fb169d1ac64da80f915aa1ac45728ae68d631ac4573c4fb18d645bc63d4ad5936a03e42ce8ad515cb14cc2a284ad10ca2b9457384ff18a52b9e88484270f192b9627f8c5a95ab084c07249b583a626d418049db89f6270a4dac9db136a283c3ca8b0f09fe280a4dac9db136921a64348a3693b70064a7f49b58c66495c3ca47198a8a109a07cc0f915aa03e438c497181f6051a07cc86b03a625c44ed89b50aaa14c43858ae701f20df427a84ff006e2b8c4328ae5092e4b646be40f995ce1c2c27a8037095a03fc19a837f277e1a5490a940909aa46742e58047215203e41f94ae795ce13ec5744ae789f62b9a4eac4f5006d26d64da84fb13b24efc3d584ff0d2a275494d89d2936b21ac4da49db83a643924a3c053128e054a4b8c1d312e2) (ReplayFast.packedGroup 6 0xedc091400b801604344ea400b80722044256800b01fe00940e9801100924672008c2ad0072204426d800b0972009400880e5141e026c502401183a6004410680391022002c01281f30aa61d7451241f395ba27dc51292df277a48ca0e9c5330022083401c8811095a002c01289c9137626e407289cb0aa648cc29c88530e3226fa0afc841109640bc3ac815e838f1e04083415f82c2041e81786ff02c605f44a3400b804a15bc214810d13aa00942b781750a660dfc01c84ad02be002c00883370aaa03fc2b88487038e0dec08388412aee1c4434a861528120b6426a919d033a0a8c866891d263d041e0728011066e00e407f8107120e3b6c48941c780720434136415f9442002a083c3a506fe213c8179481100e071c13b400b821a275408685330aaa002c2b882ad00220cdc01c80ff041a041c0af89c501ca1e9a0afc533097213fc0af89b524fa1b2442c91690f2604140a3807d1172074a0afcb33092e3b6c59f4107a04a2d1a005c011066e04342aa8809205e213c0058037020e0a7c1d581c30c221f2418294db003e0414119944302bd041e97581f301ca561458a400b90161e04404884f021a14cc00882ad007203fc10682a100162714072827e801712e4114880b0f022024427902f0aaa0e6490e816102c62354029810700150a865918b1301ca552213fcb2303ae2c6213bc8a90d5622d2114c9b51629019e298852d169d00e601c8067004a276a01cc0670072009414982290f29019e561803909f609dc1148c7b29ea0044575932d00cd09de43080e52a3108361d5827683e7239458f41d38742155492e8d4700a6041c10690b7100d03961bf8335286500e60e98533007209fc27a81f3006e0e9413b80e484ff00e40e98ac304fe0a84199951885434b74424886284ff275401c81d325ba2b0c29992d50efe218c1d28277109e130c44793670a09074e0128011146254144ed92df0efe1e24427884d04fe0e940e9827709f625e439f8a3684ff276c96f8789109a4b7423d879484ef070c3cc41f395861aa2008c011021b0e1c012810d21c9004601c80ff002207cc091833527421a5427a8037277e09b62aa92db09324b7496d8c93092e219465541f3802200e407f802521ca0cd49d080498d2a4efc56a4011807201240918335002214cc07f93a10d2a13d427f803703e62d1c47b8b1283e707cc594903b161e212c3d88b3483e703ec812839904da202a024c0390092009429989bb13920cd413b880b204a270201cc039024600440f984f5006e13ec96e92df10921dfc44b8cc483e714cc072c1f3073203ec07241f389f62c32008c33506fe07cc0084039804a276c148803884db210c3c09129207609b449642778f02210c894903b025209b634a83d4846b0b5c0008130842748fc58e41f3853e4542024c049035a14ccad041ad852a0a4c5284049876e0122094c097012a26fa008c011066a048a07dc493016a25fa033c4fb18350126012899a802300442b780251aca4aec0ba403989f626aa008c123046a15bc0128d65261e019c00884d90ea219a413e8065074a03d483d8233041207cc33494308023359498783a5028e004408f803927421acc355891d04be0e94a7080c105d606b41198787285e07ca01cc0490ea219a401c8d4104f9019e091856f004a359498783a5046a084c29981a713aa1d8c03380fb02522424ab584d904da0b02094c1330ade00946b2810f00ca04a2136d555090e19b42b8827b10160d6c79d4129804a03d483d908704664d6c26c827b0cda19a4835866512ae11dc7ed8493092e2ad2033c025046a048c1d289d5028e019c9d086b30d562474094825f89b209f2094c11f01821364119827a80cf00942b78d65046a048c1d2930f13aa051c08f804900ce04a413e835b0cda48c416040678ade00946b2823502460e9498789d5028e047ca7080c105d608cc15180390cda19a448e80672152550a033c42f019613ec5554049809246a41ad86590071004600882eb06a60a8403342358ade00946b2823501da03fc099813122a60d941b188670d2a174435f936d034d08d614f87c9075600943ce91c9028e4fe417594350242538416f82350d5618a44344235aa121012098c29f0f92016c07a4067802204c4175950700ce1dda109c56f004a3594a1981238ade00940ba404985d6012416c4101914e2a5204ed53d0c01016e0a688da8093542400691a880734dec13f858d2a1253846b34025804a01240b7856f26be34f4012804900b6051405d80f5013a18f43fe80790072137204ec0250092016c05d80f50576051404e812300f24d5412f89290a96473c84a86e3116a4d1a04ec0250092016c05d80f50576051404e93550eca0b6c8db8687057d02760b783010a9e0094024805b017603d42b782bb076205143828149053e04648aa82350da21b5c137827706d202749f484b1081600e408089270c02188c29984a30cf6185410988d304d9084e4988cf3034d0276180809d2b4e0b6c34a8212834f2b1c96e8a58813b14cc14f854f00f6102c8ad80eb013a0b6c34a82110ba217042e393690cf6121c2b881358956202a04ec5330a9e20fca9890a926d219ec243857110120c4c4054049804a34f4012813526c204d419b816f017602f407a804927d224a40d387ed013a12b4054846714a9069e16588c68093)) (q (ReplayFast.packedGroup 6 0x165426440fbab120bca07cc149119d039607c8b688137027c117406787125272008c5110821002e033809b0a66004407280fb0016155424b92d903ad002e005818b136d03ee00589c903ca2c02072c067002204d4299800b167a2bdc3fa884b0fd2409459a40118022151c09a816500ce002c07283c101f62ce457e8153168503ee0b283830022151c072873b212208ac35383a9033e019c00580fb0c5a245432b85f70e5e17b402894cf034e121c33f41a78aaa14cc2b88809205e11cc9758a4881f705941c180110a8e039439d909104561a9c1d481350ade128c48a86570e5e177c33f40e5833e1554033813501ca0e84299800b01f62cd46788af8833f04d404d8067001626dc4df818b9382054e1ba8e3f059d04d609a84f5006e069c27f85330022019c0058153111a062c58782411db62c045a38b130d2a03b41ba81a883172ca447b8b0682a7069c09a84ff0a660044033819f07be155429981530ae2409424383d9168d054e2a28809101640bc3c088430316054a0d3c13509fe004404d80671392187c4de419f9652173c5994153968e19345ae4013a49a004a09ad58902c9019e09a81530a66019c2aa800b25ba4b7c96d87a3092e1e241238caa826b00442a381650706054c0548067026a15543a1871b256a1a9c48a85f709ea025496e92df25b6125c7828ca70efe1bb41e0884f1eea241a0a9c06706f214cc0058011026a0594ac485090c5e074c07681530efe213c81780f701fa12741ec84f5006e12b412086b707f61c1c6bc819f0ad24b742c28cd104720a444479045034d074e99a8ed3095e1ada0d4c31705365304161418b927e109a09ac00b026a4b7496f8789109a06a40c5905517c906a6033855502ca4b6cac488d283174b74649413580ce155447641239df220da033c165024604d4033805108d6212441390a480cf026c03381a903164b744d441a9813605940088123026a074c56a800b03521cfc30f80a9012a3b720e9c165026a019c39f83a90022048c04d800b07065624004887b0152025449a86570e5e17b402881a91dba062c27a89ac826b019c299813505961fd209ac13501362b5209ac011024605941c187430a8e1c6c95a86a7122a04d42f78050826b0594008809b2b1202540548743026a151c1c1800b253a3b740c589b319e2269a091c09b09fe4b7450a4067813604d2008c01109f6048c0338b4f00162bec4808b408247004404d84fb138615540058afb02ca562459b852f024503960f981d2802313ec0b2809b0016004407292dd19864dcc5fb40e5ab12155407292da8597212c3ac92de858b252c18542bf8b821ada15ec6070ca210d441842a58692518a150cc8718f651dc5f0428787420e745c4411382260a920f2c5550247125c09141658136439209ac00b136e4b744f3410d85360c5c0b24101829a067a079d02f109e35bc92e40e18d8206cc3e7409b82de038407983b50e0a026c0a4800b079a348c08d888d095a12f4a2788c500ca3644a6c80c30fde022c2a3896081c3043457280f3054202f404d80bb123604341438533001611641e6888d095a2954070814500fa1f6420f842309b247a40f284d5106e069c34a870f026a212c42691f10eb21f4c157810081c30f34150809b095a2954079856d0e6a1b5444680bd0176246c143810d015212e4005951f06220cec0ee81350d2a135484288a507ce20dc00f80e10b6a39e406b8eca826b14cc0058459026a15c42a882bf057a1f343c088430e1e2a7a15fcc71277e2c6a15ed37f05262c2a09ac5330016116409a42a181e6348c1e642879a7a03ca13fc5dd18bd043604d80f3079a0434691427792b63752136d3692155083609980fd01ee23d20cfc5450a5210e453940f382de026c27a83010ad6046c8c2820d01e6067c57285330d82154c2b88e9f10161e0496d827e833f026c27a8301041a067a086c10d095a151452a806501860f7c24e9380821b12b41d8910b14aa019405d810c845312b42b5811b230a17ac0a4870321b210dc481824107ba29542349375069222ba079c16f041a13d4180809b120e08a4079819f8ad6046c8c284ad02921c0c2a391af04da4f3c1528a5500ca02340cf426d8ad6046c8c28149095a151c38191af0bd602a447386df09a6133c2c8859b01fa0fcc686843d0836023416042299076074a079d2dd012a22b40798cd0841b05bc04d84f50a8a002c180856b023612b48c2820d279e0a9452a806507be3b4c1208a73021e217c8ac843908f1083604d84f5060215ac08d9185095a15140a488e71be209041ee91af14aa475c8dc8455058107ce24b8b3e83a714cc0058b3f1606048e6768570821b246c76940e5892e24ba04dc4fb041a026c27d80e5051e2ba2072d2dd050e2e9204dc4fb013603940b78b1c81cb13ec04d816f03a5026e27d809b00160f3408d853305262bec5a0902510261f4c15a8295161a294c36c8048813713ec0b7809b01ca04340f940e581ca31ea04dc123023605bc27d809b03e614cc005829315f62d0424990251d3e204c36082950fa6294c15a80491619048e09184fb041b05bc0f9cb1d03a74b746354123876e1fb2086c29315d21c745a040e596a20a1c5da409b96a24b74662404986624b3201cc76505b500962d8861280331a7c46b4011a5ba289a005c2ad001613d400c400b8016) (q (ReplayFast.packedGroup 6 0x1d1c25144c3a8da2642245c775100a51dc3ce44478076464221ad0fb07e200ec0a343c5a7e620ba1d7d20d05ba170c46243618d9625ca1adcfcb1fae111c775433586563772196c3611b410c363638309872a4caa0f9c1f304723202183cc7324d231b211ad52714fd07ae14f82352509018e5518a7528ee2a7202cc17300b20ce419783350a3a14540118615078a051495a806303d6242c183406380b20cbc801806283d74c6c0f5800d2869018e1b0814d02920e9413d806301810c1e0a487d480b3016483d402b805650d41b0834f004618546cf405986c20d3c28e8149074a018c02c930f12161d1413d8669121e1d4409b86770db25054ab541eba63650746728d0703d633da13bc28d0522161407d857084871b243f4423187024fd2105d58912da1774048830701321e9a08cc32d2b12013643487a7122217342ee86a1207621044278d550c05002e04c804d043a046400583dd0461046608c804d043a02640ba82430619046610e804d013205d4188848b28be090c3f284f1100a044c08c83af1baa0c2c18481c906960d6c10582770ffe250426193bf0e350d969b9871a84871dd444690b5100a51dc3ff404d843a013404c800b062205d41088231851e0c84072404d809a0264245404d809a087604c88a2809b0c44026817504230eac0e18119297a512450b82a701764a7c492891c809b02643038365086a04641d685cf073e1dd41ba831109e618b405b855d0c96120c3cd804d20b2355442988570f021d5c10893950d5a2012108d0590c6e3c4431682110d76165442f821d0fca01f437387948423416431b83ad0292168443982310c1e084442f82430fca13dc3ca404d8b9e01343ce44f3854e0c2436987e509e613c45008804918f16f42e18680918b01141fb48b98a7a2732100c4b5256e08041a582568fab1b6435387090d66493433b440387fa100c6ba4249a2121caa0c9c249032505fe20687d521021402005c00b02fd18e6005863889f3002c27c48b7801633d2457c00b12a922b6005917e862b002c18a48a98016300a453c00b1899229600594649147002ca4c47ff80161ffa3dcc00b0f71225e0059098911f002c466488180162632435c00b15d921a600589dc90cb002c5de4863801623a2430c00b197920fe0058ca88a03002c280483b80162dda418c00b179d20be0058c34904b002c61448138016307a408c00b1895202e0058a329013002c6214805801631da3fec00b17611fb60058cd68fd3002c66c47e5801631f23f0c00b19b91f3e0058a188f83002c51147b1801627f23d3c00b13d91e8e0058a0c8f3b002c641479b801631923cac00b18b11e1e0058afe8eef002c5f9477580162f723b8c00b181d1d960058c108ebb002c588473b80162d62397c00b138d1cae0058b448e3b002c59d471b80162c8238cc00b16991c4600588a28e13002c5404707801629b2371c00b14ad1b6600589ae8d67002c54946a980162a82353c00b15ad19de0058ad88cdb002c565465f80162aea32cc00b155d19460058ccc8c7b002c61f462d801631ba314c00b1589188e0058b9e8c3f002c5db461380162ea2303c00b1709180e0058a2a8bdb002c5fd45dd801628fa2ebc00b193d173e0058c848b9b002c52045b5801632fa2c5c00b19c516160058bbe8ae3002c5ad456f801632822aac00b1921154e0058c8a8aa3002c5c9454f80162cba2a5c3a10ac20574429878d1eea058436089368a7314dc36141f78af610ba0fac1f703ea3422299c6b90d2514c631894ba83fb0e540fe452f8e7a42d2296c6d50cbd141638387090b4113fea7481d689f7025470044f592de4f3482744f3801632149eb8c82838f0e4c29e836f107218ac0e387ca89db1f2c41c44298852283a26ec4dd13d21a7c4f744dd8d4220ba264c4c31fca3f74378900e89871a543748fe50dee3f7a25dc00b16423a8464144b18956124a257c00b17ce28646148967194112ae00593488947002c35c8a288793002c1498aff16220f245ad4499801647aa24bd16b12990db6005836c8927002c945448b801605fc5ee8323154111ee005937088f32a4406a80dd1ccd11ce0058c5906422f9a233c467159a1a8453e44678d3e1a8c541446580164d0222cd3070b410b1614083310392172416244518aba122a21ac00b170a275c5064429940a281c22889ba821b02d408644118d1e196436e43e9816a264a0d1d49103860cc40d1891c87bb196c1d981c30662309ca4b827b0dae08cc49285b087ab070ca2541db83b61c3a1e6c00b051e2f7204cc00b01310f0618b93b086ff0a2458c4205801608121b2c00b270d0cce0058cce86270a5455843038d2a219a179c28f141d0bae2eb87c085c756240ba400b90d6002a088c3850656016c098829f23921f244d240078176044448d89290142001a16fc22d0702420cabf84ba85af25ac05b80b314590b3e04b8b1885970b0c9e88c22856f02d444082c2850f02444b6424186ea0ab40c492752b2e0902123c4f11735090615b9580836317fc0d842398d8e1b2c611422f92322e241cb8c22838f071c3e6422b911a315a0d3c3890c6a1cdc05281a6841f0cac3014101820229ca098c32b026107ce390858a83cb0dd4a5341d3aabe11920d4c5cd2561069e39b8804833f06843ba418b8cc6083a0b2c393050d054e1c192ba826b) (ReplayFast.packedGroup 6 0x20c440988a5128a00120c5c09902c6002c057800503161a843b287751e4217b20c5c163000a1c2c3a38099015e002c0ab818b044e06cc180853d1162076c2e741b38ad6046c0d942278e16026445b888d064e140c45841b3a30a12b447d83a722b23f9a0c5c70b0a5622c4451416382de055e04c81570f4e17343d8800507360dd482a894510821e8c364839b0e020c5c14d884f0f760f043bd872305de21a411392bc82af02644538157106218f40c5933682af055ca1f80990eca229c67c816303171e3442190550009055e00280b50132055c05a8841109e49f41994157a0aa17b207dc3830a4d004e45c8012815b1c2431486bd0cbd019e3a0881680a301948d0403f82421b4c15391850a6500160c5800500a2026405683890c6a00fc3a18d8b01f65634033869506aa0f1c18880b7051a1c2431c94b70cd902de41d851501c900fe0c5800500a20264056863507120c542328731078608b4048883d290600fc38f92ed227e24242f4838d0a561c4c27940af86ea0dbc3ba40ad89620264056871d0f0e1d740b7872f07321af439540ad85220264371865f09261acc384816f0db20e6435e862880a3062c00282e32b1212c4ac4859908c900160c58051015a0264ac480051a7a166413580b7001602bc102822909e622941dd87cd0f0238f41218808815f56240028d3d0b3209ac05b82932b12001469e859904d6096c0d980b70762002c409862d0b9e1dd414d855d012a0e6c392914702ae215c11388050eae09e413d81ff045202bc32189830f2909ae1b683750ee9096e00583c9102618b42e78775053615741cd9144816f002c38d875d0e563c842b84005ab12002c3198549016e00141cf809904b6204c31685cf0c0e1dd414d83750e0223fc6aa425b8132002c1e6828f06d620ec3098f210b0902deac4847a815b062c1718050814b0fb405b886880a3062c056809902ea1d0c1c1833902a6390c1e3835504d6362c31a825b1b9a20f405291b32166198402893c484d705d419c80a9091209aa05bc0b70c0509ae06281b703ea0fb475e42518e6e0e2431a80051b9a14342a386e483eb1cbc1448868836f06dc144875d062e1e1a0dbc83b062e0392056c18b02de06dc05688130f3618b4466809709761dfc3c2884f0fce4a5c30a86212482173a056c00b015a22940fa836b0ece20fc79085b483eb22943b3882e815b1cdc05686571a7a21ec0fa828f107507d6147847b071235a449a87fc836f05bc005809910621ddc3ba838f0ecd062e0c581b701321dc20dbc79d102206dc0fa85dc83ff127403e945081c30ed411682bb0cb603820fac79d06d60a6c1c7800b05260a3c39d8865076208b415a87510f9609ec3dd81b305de1b0436482bb0b1506de40882f112ce1f842c5856905261cec147886507661cd432d822d01c3038413d418b8316204419c816f0bba0e640db80990ee20dd46b4829b062e0bc43f687e1095a07d444288790e76162c2ca86c90ac207fc42987bd288107fe04c877106ea1e043da87ad06e635f48e280ed079621820fac0990ee20c5c14d85dd10ca07d42c5891105121cea0fac3990d9215849ac83470f1e1e4c3df885904d506de408816f0bba0e6442f86c90ac21c9442c8793036e4d6443241b7874a0264a698770833f213c394418b81321b443538811063a1dc414d82850b161b243dc823b07021b5c1d2822d08fe055c3f681f5033e095c3e38231031618c441e9411010a254c89f891b008206dc8ac84d4836f3e7c1018e88833f1b443b882851022162c36487b90dae08ec1c0822d08fe0a6c353831d03ea0e941ba839b0b2a22040cf8d5d007e06bc2d1858d11f64dec05386430ca21574394885310aa1ed43d687bf2926181417786990c3a06dc3a4419f874a55fc84188bd04a2062ca0b819f0f0507d611683a50702062412b87c70462062ca41883d03fe50444a981f506ce0aac74946d78dae1a9a3dcc6a70e76233c3b882850b161b4440883a502de17743b894c30e750a1640886d10d4e0c7432887b90e7623443f0828510ca50ec96185dc91a31cfc43c88cf850a21923dcc6a708a61b5e14688648da31a9c14a879c8aaf1dd41498786895718b405b86068917204c149875c8913025c04a871c88ff1cec048809704b61ee443043ed816602d430942f982de02645698037017a02ec15d87d50dae1b4417c848b0eea11fc089891b0d42243449493bf07da1c6c050826c85f30aec3ea809915a600dc17c83dd052a1c2217cc65b01760ec4255848920ea0be4a3b853d1b260a5427b80ed0cda547c32c8113081512ae1ee84aa8977026411e877488ff18b43cd848d0866155c3ce83b120aa12ec420822d212e11fc85e8480919b026427948c58866123422748a38f3a22342a288350f35223604c848a906b0df404c8d7d27761dd231dc94f21e516463638ade8a3320d428c442d8b2247ba0efc42d1e0e18ec0ef88f290bf1d1439f858a861f0eac18747d581321e743b8836b00161d4414982950e76524435347518c86196c2c588d10ca1124e11d829309251b9e87595408d771ab46a242cf812a0b3a356c87f008a40d20d0cdc90342491a0d2c5f903490e7e3568607073e173a356c395072216121e6c3cd01c9165638086ff0b15147607293950ff905fe25f817e8a2b35a43fe44f38eea204c6b488048947))))) (q (q (q (ReplayFast.packedGroup 6 0x8c465181bf02ba1e340e44111830e08f450e8231038a00b43b18111023a06949358ca2834b0e4c0c381c5046244ec18d87cd2a0206920e4d3d1192906960ae8c98830f061c0e481a522ba02d416341a5847a07240e74187847a1b040ea8187039241341ca8231076e14f41498b29137a02d432693fd19621e348178b270c861e0442187cb0a82127c17a8d3120761f1404886150d2a0a5457a847712564e3c33d8a4d086e06920eac18703920a4c59841c98392061c12e8be904d6286c1478b9508860752135c18704ba05240e48be9051e0a545ca8ab1076221b212ec25d023a14f41b8839504620edc18d83270d2e160ca808f210ab21a540768301206a323a12ec25d04d600b414a828f041e298a135c25d03920a5453b425d84b60724118828f16c205c4a4a89e484b70ca412e41c9872a25140c381c9047a286a0e4c187051e2e544b3811d292a0c4a0c3c36f046249ac11e81870392073e14989bc8393110c1478293023a2b8c1a182951499061e118926b039e08f41ca81870392096c5f241c9872a0c84a3e852503921f2a12dc9e527fa2f8a0e7c23124d61d04231849f00ce0edc14981ce84873dec08e423d82e208c61498099115e0edc2a782310bae08f42b7839508e651f43b387cb0aa640bc4278555266e35543e785990aa108f62a782310bae08f41478550847b02640d342318e1608c41c7839507220e4c08e856f0aa21f3c17c945e84632514457420b84164044376901a84171bcc3749012839f2c5c57a8d4f16590416118843f0e42073c08e86c922ce3dd418088590f2649740828d8511f617aca2e86ba839f08c40e780b322ba1b043638301024236120e7c1cf02c62dea0e7c231041609043bf802d075608f49f98bd3039e2c5a11ec23104821dfc11e42418ac20e84817884f24ba1c94ac281050d823614180423184161c840ac854f115e0ab40268795130e12bc14787cb26fa1542105c20b10a61e341188561275e154493e8807023a070c14886588463082c3c6925d020a214c2b083a12b0a1c9495686c10d92190c6c2811d06024ebc5c8829113022ab2113d3fd18a5082e3c0901883b719342aa41d5823a0eac01681cfa70a04420e4d02f0aa607240b88a1283934f4464441c58ade05c464e81c518ba28740e4875b023907260e28c5d143a0e4c64e829515660cc41478b970392466c0e741c9838a317464e8a1d0ade072414a8ab3066207541908beb053e127c0e1861106be4eac73187c929b610b459981390056007c9319305043608cc6518f7721ba219a0eacc5d07260a3c5cb81cf205e13b20e7d2af289a4c620e4c36f072632349fe8c94838b05cc2b7410786e20e541dd87cb0ac218ac3e687812a0214f44a281068367314427f8a028347143cac9401d8ac600720ccd37b2a15065e04b8095166d061e04a882282c70dbc1c9816282db0a3c5c54163a7fa0a3c5c641578dfa3e3208ec11d182a05cc412411d82c627d40ab811d1859058e0b8882482af209414788bb16dd0476612916f16de20941ca93370f1a40bc3e58293160e49ac615829d20da41041c28bc482330fccad283f081cf40e42e38905098a10dc1f940b787560f52052c0ab0c0e0c843508377014a21ac29e90550d2e211c42583410f6e1d6415c954f047a062404894030c4502ae05580e7107602dc43586130a7a05bc434934f25a9039e05586a1104e187c05b886b012a13c447587fd0c2a186c311850909ee1542055c0ab10d216144318012815705bc303839f1289029604c937301c9013602680b703150136052873f01ce02ac02682770b15013605580990eca013482a884b0eb208f489482870b6902ae026822d014a05bc1d1809907020464a0a81cf0e8602ac43a87dd124618fc8a6864319624ab405a885320da1942055c1cf045a0e8c1c0823105be027c055411984161d0c0b1404d814a05bc197809902321d0c026411981ce04641468584823302943a18099023245bc9ac81870f19046608e80e481cf05bc05b80590cee026438480a50db2039c8b793590f1a1d0c0ab40e78e121c1c1d2822d28025204353877f293e08f432f4059813202940b7805901ce04640728869023b218c3a1816c82330474073805902de0264052811922de4d643c68743030f17b40abc84320aa194208cc11902ad04760738059014a05bc04c874302c60474072886302db004c43241638f4e17743e093bb047904769ac878d0f02210c08e8771047a218208ec53d0fea06ca073c099014a1d9407385b5047a1e24426874320aa162a073c16f02ae01642c2816f0b9a02643b280a5077e0314199809b22121e343c093950fd2044c2a280e7003e246c03c8197014252b2073c339023a01d40e4828106160c140e2800103321a3c1ae85df030e1b74439860f235d01661c0822d02c6379402c87dd034502de39f80a4815b499c4f540a58702149c002870b02de026429e80ad01ce076c1d493c908a605b4a2c8311014a03140728869016e509c383829b05e223c46878037048216ec0ea40e78702149c0b7883b08a6055a056c3810a4e05bc0ab83a90702149c0b7945927920504002870b015a0a3435940ad84c202941c093c906220ea4a2c8099072e0a3436c8709015a4afc6b48833006e19b4073887c83b70e04293816283671e9c47187768317055c0c5816f0132) (ReplayFast.packedGroup 6 0x30a0b4c4ad1da9021600d85cb008e0fdc0008d6b0bde06e485b841b004e0144160806b210a4c0c04c816704860214061d087098902163cf8ed4803700042e580471ad617bc0dc90b708360144160806b0036421404c9149048602142948405086e10e484385a1003e030c0b48167055209bc10440858002011c85b841b0b9617bc0dc80510036421404c914904860b0428f808513323b52042c01b210a011c2f781b9216e106c02882c1004e081c035801f010a05a40b380bb080a42942709210810b011c6b585ef037242dc20d8051058201ac00f808b003642140138207010a082413a80c4810b0b040a384e31da9006e00080471ad642dc1ef85ef0372106c013820700a2075416081950386006c045808d0206021431b892a810b106c16085ef00d6021410084e7028d08062348529128215041c0951f02e9070e2f781b908360b0403580c10186070c100408588363b541604051808e35ac2f7806b0b96000411e8085003e44fc9b7805123721d3c2024051896a12dc0288592848717bc03588ee847b009c10380470bde06e485b841b08f21bd411e80d101ba1be4795423d804e081c02385ef037242dc20d84790dea08f437c87a0847b009c10380470bde06e485b841b08f21bd406a86f91cd908c606a8e6083df39e406d8e4e82c707bc0b1933f1d7908ae149954c843b39e406a8e5e8423081452782931531081614882951631032e065842f00dd072685c8402838b11249ee41a98a860262055c0ab10c904f61c7839110620be407241178d3e1a8460340d9843a0ffa05ec66f1c81029e0b780bd00de127400b8273000a1c2c37081c50e8e0814784900901b2051475d40178122029c30a80170ace4f64002401782e2045c0b780a708da18dc05e806f093a005c971814515524f940e24117814e117c23780bd00de05242b583f9021f18bc108890c814f02f4037849d0762029c885816f02e2046c04c818b0cb64c840d490750676045c0878626814f02f4037849d04c211ac13986e10392159c09e8005040a107c20e870b014e05bc3a38ebb1f8a404c2d282f6839302f4037849d002e08720e2c1c90389045e1d880a322b64de200bc017001a045c47a421da342410c20241c580160712108c505299502f60b880bc8367256448640bd836602f420382110ada08742968400843b06cc05e840707fd08460b78407036645ac2f580bd218a001438587470132165c105420182e205bc10e41d5a6ca037406b8ee6814318dc12c80a10402007a0e4c70b000907161028aa683674fbc20382e682db468c12c416381a6033c729415d870e1d049fb414f8662084208ec35b1dca1114773411187a201ba084c08d0cb904162a2853d06fa1e04421842702aa34c428f869c80df058c088810918ae01bc62d810518ba314c0a7811d02ba3154a3b8d3317a50576088816318a6053c08e810518ba0424115414f82c604440378c5b0f2a0df40b88a0305861e34421814f248631520a7c1630222042462b806f18b605743ca410982c604443ca810518ba15940a7873d12fa04240b1811100de316c1be8d7d0efe425c0828c5d0f2a22ec629934516f5053e08e8109087e058c088806f18b607240d941098222058c0848c5080df04440b18795020a317439c814f0aca208454b8daf00de568c399414f8222058c084c795020a21bc62e41058222058c0828bd3038a1a543ca81090fe6316c0a78c530462390428b80ff2339053e0b181110f2a15ec08881630f2a04240828bd30fe6316c0a7823118a5053e08881630f2a04240828bd30fe6316c0a7809122521dfc12081d4829f04440b1810517a6071434a8109029e1e5429f847701fe55920a7c16302221e54084810517a61fcc62d8615101e060c58b863718a104160e481630222314c0b18111047a316c0e286950212280c0828c5120b22c5c04a83750f2a05b43c68781029e03b48ce85171ad908f635081c48463157429e81c50d2a04440b18795021214fc3808c511b5e075c21987850f12142c3f384a5250e2312096c12d279e3524a6841c5839204440b181c518b61e543a0811102c604240e28c5b1406041462883a10f2a369c58b8c5306f202540b6878d0f261e0442c814f01da076c9348c56844f127c319871683b7158c256880d20d20bea0e2c163022240ec420902f03920712084c16302221e5408481d582e2280a0e4c11102c605c43ca410982c6044462a87950ac2042462b85630392316c34f802d247e51dc9df884117a62c5c817884f20b64d64919852304862dea0e4c1630222042462b87950392073e2b18d6c839304440b187950a860e8462887411b2a2c5c1bc82268213058c088815902121e340e2c16d18a504260b1811118aa042408e85370f024b545358b170d8e48148ae8c5b016613bc5bd4109894e158436692eb02121e3c3fc84de82af158c8358156837f025c94b416382e6058c04a8379037e1e343c091291afa175cac48552837f05cc0df865902de1f3c0e2856f0aaa0b0c884811d07ba15420e2c17302de076c3e741bf82e60a440b141a587324ff20c3ca451db105b6088864d1405058e026854e8223061c088886f04610446088816d0222058c1478111046205c44e941878222061c4c541118526061c118811111762cca088c231117608f40c38231143a04449358187038a)) (q (ReplayFast.packedGroup 6 0x2ec19c809902ce04b4002870b014207740a9800724c61dfc817818b1092242c32d8d63006e145c2868a5d25d60254269814f029104b60b38153013202ec02680fb0142060482283dd025a162c9df8570830302ec04c816701f602840a9804d02de0a4438493730d4d05be04c888f0f0e1cec009857110921cfc485865b1ac600dc28b850d14ba13c4269871882a7026405d804d000e1cbc43487a705221b6419c815326e617720b3c0bb009a001c13081f5051209243c682890176013404c878706ea1e044218d7d0e3a562482a873a829f13c4336828b265a0bc4404413d8e760a24148813d10c903ee3a180fa827b054c2ee858b208a1a9a09ac04d027a00dc04c8007029e1e1c39788b905e215c43ae873f026a0ff20a7c04d027a00dc04c80070512028402492630efe1e24817884d20aa02520a4c1c90d6502563d392eb10610126148804d027a00dc04c800700921b6438488b90d42025433b88eb0e7e4f246b1865b048a0a9452e8186827b00dc04c80070ee21cec2ee82f105120a4440888650d4e01261ee8048825b1d94350858a824b39b472b8eab093e250a07cc00701f1046e0208109a9c20b0207cc0c50c9103861c281ea815702ac07080e501f21a8c54e40f9a4d60a4c0578a530562296a072ca75052649ac52340e181560a5414880e10d4649ac57940e185220a549358b1c8177001c0ba40b78152523a057c8bb2a1502ae233829512c5029e119822d0145012605b80490822398a052c2c3051e0a54534400782e2001a005c53f095a04242944007800e05bc04c847b001602bc1e680a70c0e02944328005015616141cf82bb28fa0c043b387cd0c461e04114851c81570e24128945f0302092a053c00702de02641e680af08ca11ec14780a7060213c440280ab0c9e1e7441a879b03fe09ba055c30109e2201404c839f05ee09bc42981ff0f0235f445640a7813202bc00584ab0c5a029c0c585cf075a0cc49e7855d0c9612f4a2784830f3618dc055879d071208a482c88cb236608f2055c70b09462c3c09640a780160ed469184bd289e029c4cb90b50662465440287ff05321a92053c11b0132052400284f30e1612b44518d910fdd028605580e4800f05c4003401783e60a4c28c4007813205bc07c814f000a001c245855706ca0e3c4a2400782de053c002818b0ada0d1439a8007106a225c05380170a620492003c22d013205bc002818b1afe49bc385800b015e0284418813d0a7a4dfc458876700961f3434a88a9057a1854836834b000d028604c816f000a062c1168d7f0176059c937856d001602bc35080e106521a5c82a820d0682211c42587b70eb20ae41e281890142029a07cc16f013212c40d382f9001603e419686a881f302640b784b1034e062c116800b052a1dd41368635078603e438f818905320794402426d81321dd43ea888d20aa1a8441a884b26da1e6c3ac80ed0c6e44a4048826d04b10be624c85ce834f08b40d38d7f05f2504a196c0990e1208b43908395031625143b387d5293e197a194c83128ee2022136d27504d90c9e547829518350b362dd85df113a14fc7bb92ef06260b3443b43198ac6436215ec82f01320e3c4a2877684831c741208b3f117608aa120c241057a1c741b7947d2b3e0a5457b8b090456293c0b88343137d0af659b871d0a6e1f2c3e6884f0f024a44aa78b390126158c15e8171137d0af6427902f072a0a3c99b8f75255a22ac36282bc84830c640e18af706421c741db8171137e12a412087ca86331c7459e8171137e152c17486c7006d0c5618886b08627128403340198a6a0062186ca65091a299a182c43901450a2e12d828b1411096e4058293051e270c4ec825b117628da17dc9ab05160a54504428b82e6202a12dc80b24d628d417d8a3504b627e4182884d207634c434a8615061a07f4048940723b626ac14589d8861b0c4418c8d0b13550c163e98789095244a418883190122222c4d542fb93d20e544a2425b946a096c14a89aa85ef1f9493485ce85eb267c53c82c714f50bbe34a903508cd0b8e04b8a0485bf05340a5840a8597334445d8baa858f025c05a848d01be1da43b5902f0f020b1619e9336852f14fc14b42c394162e02056c355069202b215dc55906190ad620385f48557101c28042a7880e0f6a037c40f00dd0a6e206806e80e301c40374287892a01ba142c49100dd09de27e806e84eb0f4c0374273882a01ba137c4f700dd09ae20c806e84bb104c037423d823e0b1211ac64d059506861c281a0845f0c6c790421b86c60cb2104d229046907ae19581ea840f55e41174201835224e20aec15d0131070e3f9809882bf14f40af41b986fa251a0b5c5050d1905a62de8a2e822714fc2b18d85095a40d42f584d1080200340734101881201ba061d21b2309023e85b821a811b12b437e9185022a0402042c085011e2672042c0b3016a299a035d2cf0a510166495939f08ee13ac21b895c80a3138c2738468804f46bc264401b8002011c6b590b70836009c10385cb0bde06e403580510582006c1fb808500b24294089801f011a05a4061882d02d505a6023801b0b960fdc2f781b9216e106c0288169058105ae294816b018901666b585ef00d605a4061814701ee132c48d8929011a101426387ef048601640ba40c38266059c061853f009a05d2061c4d3244e) (q (ReplayFast.packedGroup 6 0x136468740d78136050416085f109b223c49708e730dd2035c32440eb8136079c26c8e6481cb399406a8e90819308c473d409b800a01b416080d101ba026c02480c91176001c054813524d613641c6827d1e26190c0f48167014226a44d99253134d032602480d1000e039204dc0eb00da0b0406880dd01f621bc2a08d5b01921d142ba8143000e039404d91b908ba0f840a78f2b0cf6080c2f38655123a05ac34486910d263cc41b08300829f469c04dc09b0195050e236814e826b02a4116894881d701b432440e580da0374a8186490e7a039479586f30dda3cbc4738f3081cb480c3348f1304d207a452f943f14e1035e0028695009239b473a8e5f09821cf404d86e1206a029204dc66904bd024e04980d5000e005c03480772272051434a87d91e39024e003801700d201dc89c81450d2a0014024813f1fb210ac26a80ab116a0b6c8b6824f05b20d4ca1281ed0149005e0038005009201a4250801701ae21bc44a80930136266c0728a9b1546292c9c1823481cb0a4c524844314b5035e1488295002e001c002804900d2128443780930136266c58d8b25160a060411a409b8c6e05b48b04093800a001ca8580c50c6e0b0404d916104b224ac03b8139027e102c93a82ff01d5005e0038005009201a425080172a16540c93580d7052a0a345be809316fd035e09280c502ce0a3c186889f14c9005e00380051176005c14a8485014226844d489b301770dbc11740a1852a0dbc0508ab5151608bc55f40a186de0a5404b93fd151a03bc5644017800a001c02480691176128405680a102ce2a6c54c831324d6123404b80170dc23bf2056c99b13e6281c5028a1124d6025c507912925421dfa050c005009201a445d84a1012a31a460b8e5b18bd025614888bb012e024c60c8c73163649ac6388fc12251024e04b848d058e07a426c8ede80d301a43ec809280d3024c03480bb241e0b02049c0690176136404a82c12382024c05080dd04ba395a050ce5504d63bda049c0db01ae3a442c08ead1d5605ec37c81d50276050473d81ef00ae038c0148f930f4a024c3a6409580d202ec003805f00fe00ec04a90570142036c792829b1e55025606a80cd012901a60568007000a012405d80e500d2127c0a1866b02a6055c06684d9241609f47388e691cca099c09a415782a61364905827d024a39320a9c0d701a201bc9058ebe828703940a180d700de09ac77a414381ca15ec089ceb505363aa2056c00720ae0124056863b2a1502b6002849f000e415c0a280490176039493588bf0cce19c4a9181572676049442880ad0141039624f8113015e266c03881530a861d0407287ae8227044c24f81370286096410485c31d061894007800d087a15cc26286bb07fd055e3e383492159044e24f90cc815b059c147809714c9022e24f800480d3022c24380bb000a012400384d900d2542c092849f24d602b4256895f2172484c687816e815b001402480bb011601a4a85926b093e001c09284d90a7e121c26884cf01fa03fc16980ad04b219cc33885c10c4a044c4af90b911e205ba089c41702de04fc687406989b214fc09b89fb05ce09f400a80690ac612b443f86fd1a864be408982d3235e1a1c21e845702ae0964057408b800a14fc05d8137000e13648e08065018a0ffc06090870ac612b4045852906b209ea0c0c79310b249020b7c167090a05bc4d38a8b157e2af4174854b12e905be1b793f30efe40bc84b816f135226cc219855d090105be9fe8d471591059e54d89a315462a1c54c837d0349054e4cd815315362a1c54c8cd30349054e1498485035a0dbc9fe8a4e81cb070c935899b00e203940a98293090a06b435e8a4e82a72a6c54386eb153101c614a8291040a01c41638b1a829f19bc06540bb8176001c3774149936607f44d840bb817600d43b0413d936626c4a7b81fc826b02940888b7d052a299205dc0bb01aa03440028049000e049409a800d107a55ac05381d1093e18dc0fc8d0307fa13642b1827d04f239041a4866904ae032c80a845d063104d64fd8124825b09bc1804125810a0a5444340bb800a02ec06e80fb093e20f4092806f04d643147934125a3c2423207dc06f04d63c948d38f2a817700140038ceb19d202ec735810104ba39a4736804124121174a9d8319242502ee04884870af6127c41e80bb1cd20a6c8628124817748847c28f8d0cf1028675f829b1d850256779829b1ded01260b980058176012404a8149028202ec02480a101f6001404a800701321c2c026930f027e04cc1a6818b10f2358c6bf813526aa53840d840fb874a062c39f93c91ac62a2432d834d1c2902860248005012a03b405d804d01321c2c05081b705121e1c3ae86a12601012609682890176026400380fb065e01340a98049029e04f40b3904526e61d920b3c12d051202ec04c80fb0141053e1ee80a0809304b41448153052202ec04c80fb065e025438387110e121a9c0098677109204cc024412d8176026400380fb012a03b4026872f0e761e1c40a877f205e0924435812d0dc61cac99b86a106460d0497a412d809a41141ee8570812b02ec02681670132054c09680050e1602841d28095029e0a441bd87090d660bc427c884924ee19da0a7c0050e1601340b74095817602640b3812d000a1c2c0508153009a05bc05d812d012a052639f818a812b) (ReplayFast.packedGroup 6 0x1240ac8005093e01a4243852f0126050c5bf888718be025c29d8289163649ac63881d70efe1e14817876d0fce4ebc06f850700de113a0a1c39316960a3c3868b7281270014297849f01264f4481787cb02860a3c89d8b708287161c04941258a862322049c0050a5e012424f8093024a2df45b68b870732167435e8b5e824b0124002849f0286319c9358124828744243c88757016a157c243813d88661202049c0050a5e012424f837d0a7a024c5be81a516d9024e05a855f000a14bc0248159018a159424f873d073a442404993fd0f1a2c643c08155012204f491b87330daa1b3c33586530b423ce429887b3067504f62b2873d06920d544f5851b0c4a199c2d4872c826b08b4460827882630dbc228412f87ee032a092c22b06fd03ae0758fee823b3ae40378ffc81f70b5c443950112f6096a075c06f1d5d03961208b1881af28bc263858d0162005420040d18a6e3182066c57b019503260a6801e818f0d6c0e2811c8163163c1f5843c815f02bc287853f014e05d2057d0eb015b02b47f882731d5102b6080806f1d65029e52a93ce813342dc04c853f0a1e048428684eb035215dc2a0832b086a029c06585d10af22b8414f87990692027489780b6814f048448f40a1a72a538c3bf83412739026e8188838812b40ec69892630b59024e4ca92d480e3248c22c406989420012030c0d101aa3ac202ac4c52a39006600384b1015e266c02a805b003201845928b1b0c9a1e34421854b04250186258805b00aa001c4cd80af00c1006602d8055000e266c25880af003201861488aa50742498c030877e8033016c02a8007133612c40578b2506fa00640348211093e2c6c32681050f1901a61d080688033001c4cd84b100b601541be80af164a0c0400c8b1c80d34ff458d4061a05e4cdc54d405b80aa0a4c25880af052a296c003899b0726542c00b82e90a7a1b043618891002649a4523888906010156003899b096202bc02a8293052a0e4c52d8a5914a20dbc05a93fd132608440e7830080ab0154003899b096202bca85801700c20a4454e8aa515460e84164874114ea016c54d406180aa001c4cd84b1015e542c00b8b2516462c741d082c90e822bcc58d805b8d7a089c1084055800e266c25880af2a16005c02a8291164a2c8c3818b1b0c9a1e343c0939515e60a7c195838702ba016c3e4813100e202a406090bf09420b0202ac007133612c40578a4b154a17cc54d404b8a7e0ef481a4017802e019400380c6802f001403484a100c2001400380690096051400b950b024a49ac02a85650e7a237c79185d11e71015600b806900960014a85926b000e0494a8180610d82081c37088fb10b6015405080b102cd0156049812f276d005e034804b00f601dc16f801700c2001405388bb28221b8447d83530ac6136413e85e50caa01542a08093060a05aa02ac06100d2012c03b800511761b8426c827d062601ec00b80a728220e34048800700aa059c050813c812701ec03b815080ab005c002804b28da022403088bb028a01a4370856311f6024c03b82df000e1794a07865528ba05ac29f809500aa079c7dd4061815a026c0038061018f44e400b40ad80d20014250809b0272012a04dc005000e01a4250809b018a0494056804a8163457449d409b802e001c377809a815b05142128f36813701a400284a1009601dc00b807b014e50441a48353028a026c3a080ad0602158c8c284eb027e1f64259938d0d721322056c069000a1284025807709b613648d0827c8137001403484a11032007404d804b00ee101204dc00500d2128400e88191da9025606a8487000e025404d801712a651b40568087014a0c9c1458d7f07320284635848d18c102b609f8f0b097e130478c81fb1e3d026e003804b1286075204ac005000e0354a7b809b052a0a3404a80ad11760c745b64095852a121c935950b042202a404a40ad863a308c60b8c21091e351a04dc007000a53dc04d8005000e005c054926b02ce0ee4050409b890e208445d8167051e0c3202ac04b1e36015411694250766033404d8295015a02d43148ac924d607f456340ad81360a5478d804b00aa08b4a1283b3019a1b64935814881373c6c0258055045a50941d9835301361e8c78d804b019a3b9c09c803500d204fc03b80ad0c6e236495b80d88137012c116942507660e3478d80cd02723da405a815b0c5a31cc60c926b18e21364894827d1f521dfc32182ed033d01564cd80b5035a2a6c1488b1a8097012c00280690136035406b85f701f611e419d82ad0282087409d80c9000e136420e80e51d4605ec132805501d61dbc8688773097e00c48f380c70ff61f6c15582a7016215fc0e086cb0b660bec75882cd1d5d03ee37b86f11d5e1924758873d28b903ae04d813b02820cec06491b50439035e06a82c101361e8426c80e50b0217547be80c710360ad437c86f30b5611e475792e1106d012e06b809b1cda012c37c84788097012c06bc0d70136001c00284d901ca192439e86691ce209f41338a5f14e22984221950280970c4406b809b058239b426c80e50baa001c00280690276050406580c900ae0cec075873d0e82012c33d8e6f0b4a0ad440d80c70bb606f473a826110b5012e30a86651ce209f41338a612a0629bc0b2804a81d719fc34081a3118e4d0c15986ab1309035e075847901ae)))) (q (q (ReplayFast.packedGroup 6 0x146a9387f7088e00b4028410b82da19bc0c4817112d102f609b85c3000e05b4085866f017a06240f7410b826e170c02580070c2a05b41fc83fb0a0a06140a98023036601ac1fb84ad0a52421c08582c08037006c111406b82da003c22384e300d5061609b804b009205b40c4815702e207ac90681470242089400b413782da032c3378171000e523c4a18648821f1ae44b180ea816f0484369801c809701240b68145028204ec033810f07f2012c33785b90bfe067c0d8801d212a04dc49180b6826f00740b681b1036a345c347833b070a0b74129948e8097051408783f902da032c2e183fb0a0a012c095890d1af206ca025c1450276043c1fc80cb0b8614140338141000e01240b6804b066e0cac26c81850152345c32090a9026e0acc305860d00aa05cca9283f729c20a0ca85418582da248c1c284b303da0a8c275945d02e60eba025c1450196170c087813b07f2019c0a0800702da061449184b309d6012c0f7d34302120fda0c2c0cb0b86019c68b82bf02e60fdca7080a90581043e09d8141028a001c024801103de0544065806702da043c0b581a3095a05cc6f887d10bd61aac0c284c4821f032c0a8816d0fee4054a9390d7001a18dc22d810f0bde087ca7089fb2a1507be0a2816d0cde198c0c481710dce02b20f6c16d29d907ae02290d283d302a4043902883cf05b426241e58bd654242644113953a31d418e8011183500160898004819b0334002404d809a0012057c0af0009078e24d800483bf424c00241db8a5e00120eac3130009074614b8004839f465c00240ab81560012025c04b000907261658004817b02f400241c5848600120ded18b000906de4c280048363344400241ad8d5a001208cc1190009019e033800483531aec002401d803a00120d3c965000906964bb800483473614002419f91be00120c5c86f000906264068004830f21fc0024181904200120bad5a3000905ce81a800482e33904002416fa4d600120b6c563000905ae29f800482cf1cf4002415b8aca00120acc7450009055e2be800482ab15ec00241538af200120a7c577000905262a18004824b1504002411d84ee3182053c0050af6029a08dc5e1092d002e00285630015010e93a80430195044e2a1823e81cf0a2ca599128819b158c00881210bf617fc1fc866f0cd2033496b830b09d6349c25985b112a10336008812107f217ec0b886d30b4219bc334823700d20fec20e87d9018215e480f84c305810136090801100d21d040898b5302e6013433d81210022033418586db0da6243449180a901cd033603d84470199039e090830b01d21b4c36d8923121a05cc954898f234a039a089c1210616566c36d852f0ac61384330857925f1039e0b8801100d207dc062887f09b604fc055809901623f640678f0081633cd4794817f1e1902667e78fdd02fe3d2a026c0110bfe01f411180110e8e17fc03e80cd0037006c1124011800a00442bd804c80230264002804d002204846c286ad10fe1b6c85b81570802566c00a80af08aa00b418c40af90fe40d43568563005a02c204cc121000a054c04c409d89ba258c04e82e9022d027604e8bfd0d46330a04ec0b5058e248204cc099009a004486384010db6082a04cc04d02e20044090800d01320504a738ae1103a15dc04e80a72b5a42dc4c7409d805a031414f90b70616566c4f0898f235e02740ca90f50d5d0266006804d0022048419a814706620264057941d093e19c441e8259235a047485b81df05dd02be0068099014f044c135806f1fed0266ad684612a7646b485b81f108ce3ae41359010809b04840268049000a158c406801d0afa1b6c8eb854101321004057800d29ce046406540658e820012026c12102a60014090804d00ca032c0b88d850e7a029c2c6811b07e9029e6c290b722d6100400683f50fee163c33d830f0cc1019609090b7009a0c2c198832f25ae255c33490c50bc218048d3866f00ca1624238883d03c6542a026c6db09ca13848b58401009a029a058d0fb07e602c426340a782a2032c01682c1237220f2026c4e1014e1b6c200916b09ca42dc07382c102ea0134ab540e78af219a4053802d002219bc13e80e7024a0034a9d81730bfa542c3aa80ab01d703ac13981011d4d0496006953b0af200440da81210c020cc414081470292539a073c12109a621fc0a081690b7a566c8dc805880230484008802d000a158c2bd81251b0a053c36986db23ae100400680e70e820c7a073c0cb01ce05460a88e0d04d6340a0a8c27304ba341a092c011000a1d04a8490f30d720cac00880050af604840a390e702a2032a008c0050242158c0aa80110a7e20348c286d30db642dc2008015001a055c0a380ff13c2049435b858f2b3600b48d7849f0879055e25685630242461429f832b074e05040ed829680230484008832b0d72150c97291b30ac642dc0ab84eb147612cc6ce909082af100400a85430e06158c47e834f02ae46ba008c1550ac604840a390e702a2032c85b857706161b6c200801529ce0b4499e835706b246bc00890950b1e055e720843c82a342dc86285e10616539c36981510ba105560908153828a1f5a0a8c3870249053e195812101fe1f5c19a4149833a06542d0813f019a15ec337901f0152135a092c7410249050e5688c5e8127024c06fc8bb0009024e0348049025a) (q (ReplayFast.packedGroup 6 0xbc78c86ef01b63b92017c029028a10947e48423027e3f1c6f082df07f2136c37986ed1fa602647e88153235e00bc093840b0112033c772402f82ce5172014c42305be01ec21283f900be000c09c813f000e136c019806d0df237ec7b780e300a63ecc0bd82e500ae07643bc86f70de23fdc7f98ff502a613848d790871e4e01743a68029005e3bd47c78089007a47e202ec153004601ec09f80810106102c77a81270ec6520c031945d08fa06ea029c4db027e04e42128423004600cc036800305be1be47b780e307f213641708127081602040398f270842014c3bc86f71fe601747c78179005e1d32039c423084a211433d406d8df23d42019c13f026e1be40194063814602a404481bc8067136c09c8003084a01ec2118023006204fc7a98f59088a018c7a2904900661f7c3a981aa80c704fc26d81390006109403d8423004600c437b8f5b05be17248fc803d1af60fe437b86f11ebe3d6c7ae8153212a46bc21d8200806312fc0bf803105561fec84790d1054e168c2db85af1ee63e748c982ad035d01467f08f4d02fe3f4a016d1f10642018a001c00300fa01d403c808b00a200b4025d1e107e900b6011800300fa21c4016400380fa01d400185f90801000e0258003027e01f403c8119026e01d40a280730e0601b420092e5099101ce09f807d00f2046409b804b0d72000c0088145099237c4036c14f00fa01d403c806d00e603248d740738a3e00b2036c4b50059012e0018155027e01f403c8119028a012c03687d900e63f4c37c8ff680e70554039844d00d620040544073a01a0a6c7fd406d8096000c0aa813f00fa01e400881450ce201dc054809700d73bc437c8f04809701d403c800302aa04fc03e8119026e00440a28007009201b4035867100e601dc07280850b3a012a042c085144a281405d8a1e810b121c0368143056e0a4c16740778c6209340ca838509ea20a416a89cf214901ce24389f7185e024c05a8c3911063ce4496911509e901ae08c81370fb2077c025c11d04ee22cc6188cb306361a5c3798fe0800704fc03e8079023204dc0088145000e0124001807300d6002c08e827718620c6c0258fc680d704dc08e88b300ce01aa039c13f00fa01e408c8137000600440a280070092019c08e810104ba22cc039806b84ee01aa039c023026e002c40080a91dea09dc0cb406b996625145f7405180920002025c29b1fa9000e03e843f00e601e40ee8023050e012c10b821910ea20dc0bc805104ea01ac11d8f1104b21a0ca41946d12a6021c04481e90f2e020412b8103071201dc78d8f490272000c7b440778de21bdc35c9007200a054c8d7406b80fa008c0ee8079087e01cc143804b042e08640288111002202a409180c7161a012418d8b1c80a310fc7e38051012e3bca028cfed106e09140bc948328da254c0f480811e4a040c7a7802f031a04e43cb80031ed9012e03e802700ea3e32013c0230cf5007600e9033025d00760ce85fd0441002e2f080010016063ca9d400b8fb2178400586010022008c00e896f0e2a08b4852401d8fb217840058601127a008c0b6801d0336009c05480a310e200fa013c5e10fb245ac160401d866e023a005c00b028a04fc7b5400b8bfa16fc2dd85e10022002c47d8027028204eca8d9525003a19a43aa8198804f00442fe84d90b7616fcaae93971ed617f4099801d0cd21bec13d950a801716f40b380ac8003062403381670002002c013817302da178420e801128ba030a013c00100ce002c2de81890cd2059c00384ad02da03b40a0813f026603fc07e91850bd6482420e893d002245ac08d82c108f246e40258051004e27bc5ef844317a1014637b936c8097012c1e782851ab1002e0b68137030e04cc07f8877230900060008137027e032a000c00b0312059c033806b000204e4028406b82da04ec8c285eb28ba0cac8ab40018016171c26684ad02d605b40a3811f022a13a4035800121b6011c046814d03a214a41fc843b0b421aac00d81ae80d7002c11284cd028e048400b400b8046061c0b98141027e002c0f180110036005a005c173027e002c48d83fb02a202ba005c173026605b48c285eb01ee04fc0d6818702d600540a6840107ca141400591af01120b02025cc7306422ffa01fc125029a417201cc1bf0fc61fac8178789058900b60b691d71a25008e01687d90045009e18b83211841008e05e802d00d6019c0258049021601f40c280230c620062011c66502ce054c03e807b0c2a008c09f81370a0a00e435c9265007e16843058026807f04fc09b86b900ee01f409c806d000e01240b684db09660aa401f8d130a52102c84e86c10872421c428809d04fa0214058403982ce01f403d813f026e05b401c84b31a261b4c0744039826e217435a803881d303a436f82db0d1e352ca784185805a042c03e80bd009218240c285a1016e005a0c2c02d021601f40248631030a037ca8541858c62019c024802d027e01ac09b804b027200740c285c505b60e2c0b681570a2605c4085807d017a1854011806d000e136c47d878b024e102c11982fd10a2119c17a80991ec63e920c2c5c1212904de25681ce821702f4879802c817b00b409c8067009605b42f59185003a19bc0f2406b805a04e42e1912100a334340d1402d809605b409b80bd02160544028816b095a00b4234806b1d05) (ReplayFast.packedGroup 6 0x560ac81550001004e0b584ad0012003c866801102da086c00981b7035204cc2c691851be2100401e883d069e0952009c16d095a05ac10d8189219a171c8468255069e0d44028400b895a05ac004800f036e3fe40b486788013003c0058003014e0022005c0030012022c863883d241619d435740098012003c008802300ce004c00190c5243617848b58049000e002c08786b929ce03ac0a384dd06220cec10a82c104ee55ac0128e110065004e00180ca801304dc07f816b095a133c007801102da004c06188770d0e177c00486de802705ac25684cf026e003c008816d0026000c3818009009e14a409988e725ad004e09b80ff02d612b42678597001e00440b690f30802013c06580150dfa022c6f89159113646ba007c00f027601a4024800107f2008c0ea8027003e0084009402780d2009c0b6817100920004003828b003e07545078a0506fa35f43c4884d2485009e0248069001e000400381d502ce007c009828b141e2844503923f0aba51dc42089e3109e0cac91989f28027009c63d8c6b18f224cc00980b517b250fc1958c1a804f009c0168c730ac251dc91f8bd710820cac4279233183100b601682a1247e0cac420902f046900b61be80b50a6a1bfc1d0864d19624ff43c686470c8a1e04421874b0e1e1a6c04a4027862231c464380a1016a50fc5ef832b1841007e00f80df001e012403480010622001c0338027072600b401b829d0f9640bc99b8107198900de01b8cc2805b01a40338007001e0124000801f01be009c1888da5005a00de05a855f013500b61c9802302da334429b88390b3e1d9c3e58091006e24ac82d402786220a2c013802d06225404a3b8485065627c2016c3952a01009e1888a2d14860dbc29b822f0b0627fc078832b13dd007e007804900d20004188800700ce008c00f828b004e059c0168a2d13be04c4521402d8bc65402013c1a52a05007e0038003001e04ec062804900d20004188806700460e4c01280fb003e3ccc06e8e76803f0e4c188806900ce05b40b3828f003e13ac360915d2a022f0200fc0690582059c1fc84b5004e032c1fd867b0c8619841eb8cb10b1e007c0e9809f07ed009e25984b50a3e01a41fc85fb0cd216841608071046e0fec054801f07c621c2012c393004a330c6978bb2804b0e4c14e87cb205e4cdc19f402183da059c03486810cfa17ec0e5400f8092003c2ff8017001e01a400185f70046033405b85fb0076144401080f8801f000c0348067004605b40658025028e04842748027007e00b41f38047044a136477780470082003c26486b922e61ad40d082d50b3613ec1a7843d222e054c035403f80d213a406585c7099100b6034804900020fda013c0690006138c1fc80cb02da04ac1f0868b0a0a00fa012c0690006032c033816d004a147c29085230966138402a84c8804b000c03480cb008a04cc1fd83f9000e019c011816d00920004012812507c2141401f801f018203d40a591b900b2006c02184d91dde00b40b14025826605b4275800300d2032c024800100da01141fd83f9004648341fb858f017201bc0ed8025004e198413881911132013403180a9290640a40814063800601a4065920d0046096427d8062809b01a4011868102a6000c35f91af21ee0b02013c069004d00960ed8023004a01342d3406f80d2008c47d81670d0101b62e380690bd62414343909510f6019c36e406380d23bb40a280631df6037472c40638de601a47768145009234ec69c8e571dee1ba47828f0302ce001c0a98063235e0fec84380d31d85018e370832b066202aa014c6c711ba00a411c405f811604a40ba4057a40a31aa029c05300ae01240038a0680af014c02b8007143d015e14393f305261e04003829513821f344d4947d1312279a029c04900a605bc02b814280bb0a4c072405780a605bc024828703aa0c04079877f27e609fa029c049006e0e8404b805318e24fcc147876701de1dfc5d583111f463102029c53b07421584380837d03ae238c0c1844b0efe1e2430b84410c32214c0be884d0f861c9c392903b0d0a0baa01bcc5f19560ba4147853d0886224c36086c7173230bc5f68889006d013e027826b00de37e2027cd07053633fa01dc16d02ad00366af816d00760464007800d0802013c2c683ef098a06a2028c5c710560fcc007800d1abe013c0f3403d8bd6495401d8401001a046201dc0d721f500d685b90f3043d00ce85b813480630fbc1f8858d031d00be0248300805312143b34025875605dc3cc81028043168448e80248007000c010803b00be107c03f4021800604e40a2813f000e136c014801109b200bc0188f471ece3e9c01082ed23ae3f42010c0572a463e0c0bc80e300be01fc01a8ee5004207643bc877d0e9a1ea40418f19017e47041308fcd0bb20702018c049027e000c09b80290022136c13b8032805f017c001802900fe00d400884d92a4604e409f829b005e1f6401881551ebe00a409f8003002200bc09b804909b612fc019c113064a0c6c5474031853604040088137004611d441b8f53020212fc15780311dbe064c7db403183c22adc547809705ca3b3a017c7d900520a6c080813f028a136c0d380508053000c09c8145027e001c26d842500f6108c0118029005e00c47a4803301aa3c2a019cf490dde036c764402f8052108c0a280071f8e))) (q (ReplayFast.packedGroup 5 0x5bc319850909e231ea007c00300920014004800d074205941cc8c23265a0d0400c800300924cb4552800b0c6e3c441078be10d4213c41918c7b25ea03b447c400d800e000c024800b00d2003450783d9001d003600180490016001c00840058012001c024800b000a1dfc427800d24d22842008c16f0c661424007c4f114110036002877f109e40bc004804900024cdc18340058012003c00480110016000c034804924c60de471e8005001a321a002c009000601240058069000a228463583e918f500460038003009201a493183791c7a283c50488a10009003e00380030092002c034800f142226ec0b78a0f24d20f6442992c51411003e09280030092002c034855b001e31cc592933702de18dc3c68c87225202449d1847718f610c43af400f8016000c0348049001a002c001804902de18cc28484f116390036363915d1eea02d44298c71020a015a004c049001a05bc02d800300d20034002816f00ca01f42ff80cb038a0024110908502ba200c00e4009800601a40068005038a17fc03e80cb02de002498b400d800e000c0058069052a0044006800f00fa17fc00f80cb00360c4419b8012801b000c03480150622003403e85ff002d0036008800c802b004400a800d003f000c034807d0bfe0cc400bc01b0195005600588c30022000c024800b002e17fc03e80690196006c19b8393003e045c34b4011800e000c024800b00d20004008807d0bfe07fc065801b06220cc419b88c300261b8400f83710029007e2c88c4f192e304a00ac48500520eec0308a3d0f95004e242836f0576290c4a289f08023002c14a80070092016c00889b3136215641ca86c727ae4a441b88309062a267a008c0030092002c14a801700b612e414780690ab60e4c0088adb128a004c18881c68023000c024800b052a005c02d828f00d200445378d4f0756505454181cd0056098a009c39309720dbc5388adb128a08b41ec815f150a21d481d838506050036003800b052a003c00684f1159d003614a8011159a14e400640118d8e0ba2007c25b1366207c4d8400dab0a2b6a005c001005d00266cb90a880070124096800182da003c00880090016022c0b881590002405400180412a760fd42c68035002d000e0018009001e002c045816d02e20564000901500460962001c00f001604940458007004600240b6800302e20564000800d03163d0c4958109002205b41fa868b11f613aa006c0412ad6012a005c009001e00c400a801300920034005809700ba0b3a006c015002606240038009001e1c14049805f11c20032005c00f002a004c0548189002205b40ba800b11ce4614061813b00d5) (q (ReplayFast.packedGroup 4 0x37c0c5872106de0a3c5d093fd03910026005855b000a000c000816700d2060406f818b00922e1c63380b300224eba002c001000a002c001815b02ce067c06f80070092002404b84f101ce2e02004c00302b6059c0cf818b001601242788c60800b002c001800102b6059c0cf80df03160a3c123800302b6059c0cf80df001601240c184f10c2a069405240018016000c02480070012003450886c7000a281417180690002281c246800f141e10a43f889d1002634dc77e86e1085a083c4f191590d423bea009c005000601240048007001a0b8c5028a07091a003c5078069000220f49ec861501b1003e001806900290036002800900060124005800d001e1b1c0098c6702de317c58c864d27ce1e345be878125aa03440e18bd5021a0a4460b932d1531004e0078003009201a404b8013016a014c638801580ca05bc0548efe8027264c00540118f1a1e443c087570016156c024801118e2123409e40119afa0da4024814902de424413f86150071003e005855b009231a4643816f18e6153405a85d30f090036006953918d244a43bf8789205e21349e392eb1712308c3d5903b20aa2c9434a80e117c1003629e837d0dfe156c36383a111724814ac2915d10a621643c0874b0f2606e40b040058012000c024800b000a00341d0800f190e) (ReplayFast.packedGroup 1 0x38003009201a400080df0302001400482f313bd00260048393000a000400180690302)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36497 : (runProg 6 (evenMask 217) (s36497,get4 s36497 0) p36497).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H4_R1.H3 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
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
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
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
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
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
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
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
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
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
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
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
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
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
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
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
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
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
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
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
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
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
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3923 := (m.poolC true [25] [16, 32] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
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
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4281 := (m.poolC true [19, 38] [16] 0 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4309 := (m.poolC true [19, 62] [16] 0 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4329 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4365 := (m.poolC true [21, 62] [16] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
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
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6231 := (m.poolC false [9, 63] [60] 0 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6399 := (m.poolC false [17, 63] [60] 0 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6627 := (m.poolC false [39, 63] [60] 0 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6687 := (m.poolC false [53, 63] [60] 0 0 (by decide))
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
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 63] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h8 h14 h24 h44 h60 h64 h76 h78 h80 h99 h103 h108 h120
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u12 := (R u76 Z565 76)
  have u16 := (R u80 Z777 80)
  have u88 := (R u24 Z1201 24)
  have u29 := Z1466
  have u93 := Z1467
  have u35 := (R u99 Z1765 99)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u124 := (R u60 Z3052 60)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have u97 := (R u113 (R u99 (R u65 Z1701 65) 99) 113)
  have good : Claims4 f s36497 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3738,Z7806,(R u1 Z3 1)⟩,⟨(R u24 Z1007 24),Z5257,(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨(R (R u99 (R Z1814 u97 97) 99) u103 103),Z5632,(R (R u99 (R Z1814 u97 97) 99) u103 103),(R (R u99 (R Z1814 u97 97) 99) u103 103)⟩,⟨(R Z2678 u124 124),Z6554,(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z194,Z4227,Z194,Z194⟩,⟨(R Z1199 u88 88),Z5347,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R Z1999 u35 35),Z5742,(R Z1999 u35 35),(R Z1999 u35 35)⟩,⟨(R u120 (R Z2892 u88 88) 120),Z6796,(R u120 (R Z2892 u88 88) 120),(R u120 (R Z2892 u88 88) 120)⟩⟩,⟨⟨Z505,(R Z4439 u103 103),Z505,Z505⟩,⟨Z1404,Z5441,Z1404,Z1404⟩,⟨(R u44 (R Z2264 u12 12) 44),Z5992,(R u44 (R Z2264 u12 12) 44),(R u44 (R Z2264 u12 12) 44)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z7024,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4670,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1528 93),Z5535,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2491 49),Z6224,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3452,(R Z7500 u64 64),Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z35,Z3799,Z35,Z35⟩,⟨Z1039,Z5279,Z1039,Z1039⟩,⟨(R u99 Z1850 99),Z5661,(R u99 Z1850 99),(R u99 Z1850 99)⟩,⟨(R u120 Z2762 120),Z6654,(R u120 Z2762 120),(R u120 Z2762 120)⟩⟩,⟨⟨Z292,(R Z4282 u103 103),Z292,Z292⟩,⟨(R u93 Z1286 93),Z5368,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u120 Z2073 120),Z5782,(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R u60 Z2959 60),(R Z6838 u64 64),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R u76 Z548 76),Z4495,(R u76 Z548 76),(R u76 Z548 76)⟩,⟨(R u60 Z1426 60),Z5459,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u109 Z2323 109),Z6034,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3211,Z7126,Z3211,Z3211⟩⟩,⟨⟨Z926,Z5196,Z926,Z926⟩,⟨(R u29 Z1569 29),Z5557,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 (R Z2521 u97 97) 113),Z6360,(R u113 (R Z2521 u97 97) 113),(R u113 (R Z2521 u97 97) 113)⟩,⟨Z3496,(R Z7556 u64 64),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3873,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u24 Z1099 24),Z5306,(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨Z1927,(R Z5685 u103 103),Z1927,Z1927⟩,⟨Z2785,(R Z6698 u64 64),Z2785,Z2785⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z4335,(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨Z1341,(R Z5390 u103 103),Z1341,Z1341⟩,⟨(R u44 Z2152 44),Z5816,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨Z2999,Z6893,Z2999,Z2999⟩⟩,⟨⟨(R u80 (R u76 Z603 76) 80),Z4546,(R u80 (R u76 Z603 76) 80),(R u80 (R u76 Z603 76) 80)⟩,⟨(R u29 Z1473 29),(R Z5481 u103 103),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2357 109),Z6086,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u120 Z3304 120),(R Z7172 u64 64),(R u120 Z3304 120),(R u120 Z3304 120)⟩⟩,⟨⟨Z962,(R Z5214 u103 103),Z962,Z962⟩,⟨(R u80 Z1644 80),Z5586,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u113 Z2553 113),Z6406,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3589,Z7625,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4194,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1148,Z5329,Z1148,Z1148⟩,⟨Z1962,Z5718,Z1962,Z1962⟩,⟨(R Z2839 u103 103),Z6732,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨Z406,Z4386,Z406,Z406⟩,⟨Z1360,Z5420,Z1360,Z1360⟩,⟨(R u99 Z2229 99),Z5862,(R u99 Z2229 99),(R u99 Z2229 99)⟩,⟨(R Z3048 u124 124),Z6965,(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨(R (R Z747 u13 13) u16 16),Z4602,(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨(R u93 Z1496 93),Z5511,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2398 45),Z6150,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3352,Z7285,Z3352,Z3352⟩⟩,⟨⟨Z991,Z5234,Z991,Z991⟩,⟨Z1750,Z5607,Z1750,Z1750⟩,⟨(R u113 (R u99 Z2604 99) 113),Z6496,(R u113 (R u99 Z2604 99) 113),(R u113 (R u99 Z2604 99) 113)⟩,⟨Z3668,(R Z7722 u64 64),Z3668,Z3668⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3758,(R Z7817 u64 64),(R u1 Z16 1)⟩,⟨Z1018,Z5261,Z1018,Z1018⟩,⟨(R u44 Z1829 44),Z5638,(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R u113 Z2708 113),(R Z6567 u64 64),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u65 Z227 65),Z4246,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u24 (R u8 Z1204 8) 24),Z5353,(R u24 (R u8 Z1204 8) 24),(R u24 (R u8 Z1204 8) 24)⟩,⟨Z2031,(R Z5753 u103 103),Z2031,Z2031⟩,⟨(R u113 Z2927 113),Z6804,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z531,Z4450,Z531,Z531⟩,⟨Z1409,Z5445,Z1409,Z1409⟩,⟨(R u45 Z2304 45),Z6008,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7036 u64 64),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z883,Z4687,Z883,Z883⟩,⟨(R u93 Z1535 93),Z5541,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2502 49),Z6252,(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3458,Z7519,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3817,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u29 Z1044 29),(R Z5286 u103 103),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1857,Z5667,Z1857,Z1857⟩,⟨Z2769,Z6664,Z2769,Z2769⟩⟩,⟨⟨(R (R Z297 u72 72) u78 78),Z4306,(R (R Z297 u72 72) u78 78),(R (R Z297 u72 72) u78 78)⟩,⟨(R u93 Z1299 93),(R Z5374 u103 103),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u45 Z2089 45),(R Z5791 u103 103),(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨Z2979,(R Z6847 u64 64),Z2979,Z2979⟩⟩,⟨⟨Z555,Z4514,Z555,Z555⟩,⟨Z1441,(R Z5465 u103 103),Z1441,Z1441⟩,⟨(R u109 Z2328 109),Z6048,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3237,Z7134,Z3237,Z3237⟩⟩,⟨⟨Z930,(R Z5200 u103 103),Z930,Z930⟩,⟨(R u93 Z1583 93),(R Z5561 u103 103),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2525 49),Z6372,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3505,Z7580,Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z87,Z3877,Z87,Z87⟩,⟨Z1114,Z5315,Z1114,Z1114⟩,⟨Z1940,Z5696,Z1940,Z1940⟩,⟨Z2805,(R Z6710 u64 64),Z2805,Z2805⟩⟩,⟨⟨(R Z352 u103 103),Z4343,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1347,(R Z5396 u103 103),Z1347,Z1347⟩,⟨Z2179,(R Z5826 u103 103),Z2179,Z2179⟩,⟨(R u60 Z3006 60),Z6906,(R u60 Z3006 60),(R u60 Z3006 60)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4554,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1484 93),(R Z5487 u103 103),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2363 109),Z6096,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3317,Z7240,Z3317,Z3317⟩⟩,⟨⟨Z970,Z5220,Z970,Z970⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5590 u103 103),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2557 113),Z6418,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3613,Z7691,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z129 65) 99),Z4203,(R u99 (R u65 Z129 65) 99),(R u99 (R u65 Z129 65) 99)⟩,⟨(R u24 Z1158 24),Z5333,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z1967,Z5724,Z1967,Z1967⟩,⟨(R u120 Z2871 120),Z6738,(R u120 Z2871 120),(R u120 Z2871 120)⟩⟩,⟨⟨(R u65 Z441 65),Z4401,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1370,Z5424,Z1370,Z1370⟩,⟨(R u99 Z2235 99),Z5958,(R u99 Z2235 99),(R u99 Z2235 99)⟩,⟨(R u60 (R u44 Z3055 44) 60),Z6986,(R u60 (R u44 Z3055 44) 60),(R u60 (R u44 Z3055 44) 60)⟩⟩,⟨⟨(R u80 Z758 80),Z4619,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨Z1500,Z5516,Z1500,Z1500⟩,⟨(R u109 Z2420 109),(R Z6166 u64 64),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3392,Z7345,Z3392,Z3392⟩⟩,⟨⟨(R u24 Z995 24),Z5240,(R u24 Z995 24),(R u24 Z995 24)⟩,⟨Z1754,Z5615,Z1754,Z1754⟩,⟨(R u113 Z2614 113),Z6516,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3677,(R Z7732 u64 64),Z3677,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3763,(R Z7841 u64 64),(R u65 Z21 65)⟩,⟨Z1025,Z5267,Z1025,Z1025⟩,⟨Z1834,Z5646,Z1834,Z1834⟩,⟨(R u113 Z2720 113),Z6610,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z247,Z4253,Z247,Z247⟩,⟨(R u24 (R u8 Z1213 8) 24),Z5357,(R u24 (R u8 Z1213 8) 24),(R u24 (R u8 Z1213 8) 24)⟩,⟨(R u8 Z2037 8),(R Z5763 u103 103),(R u8 Z2037 8),(R u8 Z2037 8)⟩,⟨(R u113 Z2939 113),Z6810,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u76 Z539 76),Z4466,(R u76 Z539 76),(R u76 Z539 76)⟩,⟨Z1413,Z5449,Z1413,Z1413⟩,⟨(R u109 Z2315 109),Z6016,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R Z3182 u64 64),Z7087,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z907,Z4703,Z907,Z907⟩,⟨(R u29 Z1555 29),Z5545,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2508 113),Z6276,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3464,Z7540,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3824,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u93 Z1077 93),Z5292,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1871,Z5673,Z1871,Z1871⟩,⟨(R u120 Z2773 120),Z6676,(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨(R u8 Z302 8),Z4318,(R u8 Z302 8),(R u8 Z302 8)⟩,⟨Z1322,Z5380,Z1322,Z1322⟩,⟨(R u109 Z2116 109),Z5797,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2991,Z6861,Z2991,Z2991⟩⟩,⟨⟨Z564,(R Z4523 u103 103),Z564,Z564⟩,⟨(R u76 Z1447 76),Z5471,(R u76 Z1447 76),(R u76 Z1447 76)⟩,⟨(R u45 Z2332 45),Z6062,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3260,Z7150,Z3260,Z3260⟩⟩,⟨⟨Z934,Z5206,Z934,Z934⟩,⟨(R u93 Z1593 93),Z5567,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2529 49),Z6384,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3547,(R Z7587 u64 64),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3881,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1139,(R Z5319 u103 103),Z1139,Z1139⟩,⟨Z1948,Z5708,Z1948,Z1948⟩,⟨(R Z2810 u56 56),Z6718,(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨(R u24 (R u8 Z359 8) 24),Z4351,(R u24 (R u8 Z359 8) 24),(R u24 (R u8 Z359 8) 24)⟩,⟨Z1352,Z5403,Z1352,Z1352⟩,⟨(R Z2184 u108 108),(R Z5837 u103 103),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z3038,Z6927,Z3038,Z3038⟩⟩,⟨⟨(R (R u14 (R Z693 u13 13) 14) u16 16),Z4567,(R (R u14 (R Z693 u13 13) 14) u16 16),(R (R u14 (R Z693 u13 13) 14) u16 16)⟩,⟨(R u93 Z1488 93),Z5493,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2384 45),Z6114,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3323,Z7251,Z3323,Z3323⟩⟩,⟨⟨Z981,Z5224,Z981,Z981⟩,⟨Z1723,Z5596,Z1723,Z1723⟩,⟨(R u49 Z2576 49),Z6430,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3618,Z7695,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u8 Z160 8),Z4211,(R u8 Z160 8),(R u8 Z160 8)⟩,⟨Z1187,Z5339,Z1187,Z1187⟩,⟨Z1971,(R Z5730 u103 103),Z1971,Z1971⟩,⟨(R u120 Z2878 120),Z6744,(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨(R u14 Z478 14),Z4418,(R u14 Z478 14),(R u14 Z478 14)⟩,⟨Z1383,Z5430,Z1383,Z1383⟩,⟨(R u60 (R u44 Z2245 44) 60),Z5968,(R u60 (R u44 Z2245 44) 60),(R u60 (R u44 Z2245 44) 60)⟩,⟨(R u60 (R u44 Z3062 44) 60),(R Z6991 u64 64),(R u60 (R u44 Z3062 44) 60),(R u60 (R u44 Z3062 44) 60)⟩⟩,⟨⟨(R u80 (R u76 Z810 76) 80),(R Z4631 u103 103),(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,⟨(R u29 Z1504 29),Z5523,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6184,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3413,(R Z7376 u64 64),Z3413,Z3413⟩⟩,⟨⟨Z999,Z5246,Z999,Z999⟩,⟨(R Z1760 u97 97),Z5619,(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨Z2628,Z6528,Z2628,Z2628⟩,⟨Z3684,(R Z7747 u64 64),Z3684,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3774,(R Z7848 u64 64),(R u65 Z26 65)⟩,⟨Z1035,Z5272,Z1035,Z1035⟩,⟨(R u44 Z1838 44),(R Z5655 u103 103),(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨Z2751,Z6620,Z2751,Z2751⟩⟩,⟨⟨(R u8 Z263 8),Z4266,(R u8 Z263 8),(R u8 Z263 8)⟩,⟨Z1254,Z5364,Z1254,Z1254⟩,⟨(R u8 Z2048 8),Z5773,(R u8 Z2048 8),(R u8 Z2048 8)⟩,⟨(R u60 Z2950 60),Z6829,(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨(R u76 Z544 76),(R Z4483 u103 103),(R u76 Z544 76),(R u76 Z544 76)⟩,⟨Z1418,Z5455,Z1418,Z1418⟩,⟨(R u109 Z2319 109),Z6024,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3206,Z7118,Z3206,Z3206⟩⟩,⟨⟨Z922,Z4731,Z922,Z922⟩,⟨(R u29 Z1565 29),(R Z5551 u103 103),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2514 113),(R Z6292 u64 64),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3489,Z7544,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3860,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1091,Z5298,Z1091,Z1091⟩,⟨(R u109 Z1906 109),Z5679,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2777,Z6690,Z2777,Z2777⟩⟩,⟨⟨Z320,Z4329,Z320,Z320⟩,⟨Z1329,Z5384,Z1329,Z1329⟩,⟨Z2136,Z5805,Z2136,Z2136⟩,⟨(R Z2995 u124 124),(R Z6882 u64 64),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R u80 (R u76 Z596 76) 80),Z4530,(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨(R u76 Z1456 76),Z5475,(R u76 Z1456 76),(R u76 Z1456 76)⟩,⟨(R u45 Z2337 45),Z6078,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3293,(R Z7162 u64 64),Z3293,Z3293⟩⟩,⟨⟨Z957,Z5210,Z957,Z957⟩,⟨(R u24 Z1611 24),Z5575,(R u24 Z1611 24),(R u24 Z1611 24)⟩,⟨(R u113 Z2549 113),Z6396,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3570,Z7608,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3885,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1144 u88 88),Z5325,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1954,Z5712,Z1954,Z1954⟩,⟨(R u120 Z2820 120),Z6728,(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨(R u8 Z366 8),Z4367,(R u8 Z366 8),(R u8 Z366 8)⟩,⟨Z1356,Z5411,Z1356,Z1356⟩,⟨(R Z2188 u108 108),Z5846,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3044,Z6956,Z3044,Z3044⟩⟩,⟨⟨Z724,Z4587,Z724,Z724⟩,⟨(R u93 Z1492 93),Z5501,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2394 45),Z6138,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3337,Z7278,Z3337,Z3337⟩⟩,⟨⟨Z986,Z5228,Z986,Z986⟩,⟨Z1735,Z5601,Z1735,Z1735⟩,⟨(R u49 Z2588 49),Z6440,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3633,Z7709,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u76 Z181 76),Z4219,(R u76 Z181 76),(R u76 Z181 76)⟩,⟨(R Z1195 u88 88),Z5343,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z1975,Z5736,Z1975,Z1975⟩,⟨(R u120 (R Z2888 u88 88) 120),Z6756,(R u120 (R Z2888 u88 88) 120),(R u120 (R Z2888 u88 88) 120)⟩⟩,⟨⟨Z495,Z4430,Z495,Z495⟩,⟨Z1395,(R Z5435 u103 103),Z1395,Z1395⟩,⟨(R u44 Z2253 44),Z5980,(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨(R u60 (R u44 Z3072 44) 60),Z7011,(R u60 (R u44 Z3072 44) 60),(R u60 (R u44 Z3072 44) 60)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4654,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 (R u14 Z1508 14) 29),Z5531,(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u80 Z2477 80),Z6210,(R u80 Z2477 80),(R u80 Z2477 80)⟩,⟨Z3424,Z7491,Z3424,Z3424⟩⟩,⟨⟨Z1003,Z5251,Z1003,Z1003⟩,⟨(R u99 Z1799 99),(R Z5626 u103 103),(R u99 Z1799 99),(R u99 Z1799 99)⟩,⟨(R u120 Z2661 120),Z6546,(R u120 Z2661 120),(R u120 Z2661 120)⟩,⟨Z3719,Z7761,Z3719,Z3719⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3739,Z7810,(R u1 Z7 1)⟩,⟨(R u24 Z1008 24),Z5258,(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨(R u99 (R Z1815 u97 97) 99),Z5633,(R u99 (R Z1815 u97 97) 99),(R u99 (R Z1815 u97 97) 99)⟩,⟨(R u49 Z2682 49),Z6556,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u1 Z195 1),Z4231,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1200,Z5350,Z1200,Z1200⟩,⟨Z2001,Z5745,Z2001,Z2001⟩,⟨Z2893,Z6798,Z2893,Z2893⟩⟩,⟨⟨(R Z510 u78 78),Z4442,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1406,Z5442,Z1406,Z1406⟩,⟨(R u45 Z2297 45),Z5998,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7025,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4671,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1530 93),Z5536,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u49 Z2493 49),(R Z6231 u64 64),(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3454,Z7512,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3800,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1040 u88 88),Z5280,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R u99 Z1851 99),Z5662,(R u99 Z1851 99),(R u99 Z1851 99)⟩,⟨(R u120 Z2763 120),Z6656,(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨(R (R Z294 u72 72) u78 78),Z4293,(R (R Z294 u72 72) u78 78),(R (R Z294 u72 72) u78 78)⟩,⟨(R u93 Z1287 93),Z5371,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R (R Z2078 u72 72) u103 103),Z5788,(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨(R u60 Z2962 60),Z6840,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z550,Z4506,Z550,Z550⟩,⟨(R u60 Z1428 60),Z5462,(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u109 Z2324 109),Z6036,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R Z3233 u64 64),(R Z7127 u64 64),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z927,Z5197,Z927,Z927⟩,⟨(R u93 Z1580 93),Z5558,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2522,Z6362,Z2522,Z2522⟩,⟨Z3498,Z7559,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3874,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u24 Z1107 24),Z5312,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z1930,Z5688,Z1930,Z1930⟩,⟨Z2787,Z6704,Z2787,Z2787⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R Z4338 u103 103),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1342,(R Z5391 u103 103),Z1342,Z1342⟩,⟨Z2161,(R Z5821 u103 103),Z2161,Z2161⟩,⟨(R u60 Z3000 60),Z6895,(R u60 Z3000 60),(R u60 Z3000 60)⟩⟩,⟨⟨(R u76 Z605 76),Z4547,(R u76 Z605 76),(R u76 Z605 76)⟩,⟨(R u29 Z1476 29),(R Z5482 u103 103),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 Z2358 109),Z6088,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R u120 Z3305 120),Z7207,(R u120 Z3305 120),(R u120 Z3305 120)⟩⟩,⟨⟨Z967,Z5215,Z967,Z967⟩,⟨(R u80 Z1648 80),Z5587,(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨(R u113 Z2554 113),Z6408,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3591,(R Z7629 u64 64),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4195,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u24 Z1151 24),Z5330,(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨Z1963,Z5719,Z1963,Z1963⟩,⟨(R u120 Z2867 120),Z6734,(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨(R u1 Z408 1),Z4387,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1364,Z5421,Z1364,Z1364⟩,⟨(R u99 Z2230 99),Z5868,(R u99 Z2230 99),(R u99 Z2230 99)⟩,⟨(R Z3049 u124 124),Z6966,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R (R Z748 u13 13) u16 16),Z4603,(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨(R u93 Z1497 93),(R Z5513 u103 103),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2409 109),Z6154,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3355,(R Z7291 u64 64),Z3355,Z3355⟩⟩,⟨⟨Z992,Z5236,Z992,Z992⟩,⟨Z1751,Z5608,Z1751,Z1751⟩,⟨(R u113 Z2605 113),Z6504,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3671,Z7725,Z3671,Z3671⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3759,Z7835,(R u1 Z18 1)⟩,⟨Z1019,Z5262,Z1019,Z1019⟩,⟨Z1830,Z5641,Z1830,Z1830⟩,⟨(R u113 Z2713 113),(R Z6568 u64 64),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u65 Z232 65),Z4247,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u24 Z1206 24),Z5354,(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨Z2032,Z5756,Z2032,Z2032⟩,⟨(R u113 Z2928 113),(R Z6805 u64 64),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z534 u12 12),Z4451,(R Z534 u12 12),(R Z534 u12 12)⟩,⟨Z1410,(R Z5446 u103 103),Z1410,Z1410⟩,⟨(R u45 (R Z2312 u13 13) 45),Z6010,(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,⟨Z3158,Z7042,Z3158,Z3158⟩⟩,⟨⟨Z894,Z4691,Z894,Z894⟩,⟨(R Z1552 u78 78),Z5542,(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨(R u49 Z2505 49),Z6256,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3460,Z7520,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3818,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1065,(R Z5287 u103 103),Z1065,Z1065⟩,⟨Z1860,Z5670,Z1860,Z1860⟩,⟨Z2770,Z6668,Z2770,Z2770⟩⟩,⟨⟨(R Z298 u78 78),Z4309,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1304,Z5375,Z1304,Z1304⟩,⟨Z2107,(R Z5794 u103 103),Z2107,Z2107⟩,⟨Z2982,Z6857,Z2982,Z2982⟩⟩,⟨⟨Z556,Z4515,Z556,Z556⟩,⟨(R u76 Z1442 76),Z5466,(R u76 Z1442 76),(R u76 Z1442 76)⟩,⟨Z2329,Z6050,Z2329,Z2329⟩,⟨Z3242,Z7146,Z3242,Z3242⟩⟩,⟨⟨Z931,Z5201,Z931,Z931⟩,⟨(R u93 Z1590 93),(R Z5564 u103 103),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2526 49),Z6378,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3506,Z7582,Z3506,Z3506⟩⟩⟩,⟨⟨⟨Z88,Z3878,Z88,Z88⟩,⟨Z1127,Z5316,Z1127,Z1127⟩,⟨Z1941,Z5700,Z1941,Z1941⟩,⟨Z2807,(R Z6712 u64 64),Z2807,Z2807⟩⟩,⟨⟨(R u8 Z354 8),Z4346,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨Z1348,Z5398,Z1348,Z1348⟩,⟨Z2180,(R Z5827 u103 103),Z2180,Z2180⟩,⟨(R u60 Z3009 60),Z6909,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4555,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1485 93),Z5488,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R Z2381 u78 78),(R Z6098 u64 64),(R Z2381 u78 78),(R Z2381 u78 78)⟩,⟨Z3318,Z7245,Z3318,Z3318⟩⟩,⟨⟨Z971,Z5221,Z971,Z971⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5591,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2558 113),Z6420,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3614,Z7692,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z130 65) 99),Z4206,(R u99 (R u65 Z130 65) 99),(R u99 (R u65 Z130 65) 99)⟩,⟨Z1161,Z5334,Z1161,Z1161⟩,⟨Z1968,(R Z5725 u103 103),Z1968,Z1968⟩,⟨(R u120 Z2872 120),Z6740,(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨Z455,Z4402,Z455,Z455⟩,⟨Z1376,Z5425,Z1376,Z1376⟩,⟨(R Z2238 u108 108),Z5960,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u60 Z3056 60),Z6987,(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨(R u80 Z759 80),(R Z4623 u103 103),(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R u29 Z1501 29),Z5519,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2421 109),Z6178,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3393,(R Z7352 u64 64),Z3393,Z3393⟩⟩,⟨⟨(R u24 Z996 24),Z5241,(R u24 Z996 24),(R u24 Z996 24)⟩,⟨Z1755,Z5616,Z1755,Z1755⟩,⟨(R u113 (R u99 Z2615 99) 113),Z6518,(R u113 (R u99 Z2615 99) 113),(R u113 (R u99 Z2615 99) 113)⟩,⟨Z3679,Z7742,Z3679,Z3679⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3764,(R Z7842 u64 64),(R u65 Z22 65)⟩,⟨Z1029,Z5268,Z1029,Z1029⟩,⟨(R u44 Z1835 44),Z5652,(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨Z2731,Z6612,Z2731,Z2731⟩⟩,⟨⟨(R u14 (R u8 Z249 8) 14),Z4254,(R u14 (R u8 Z249 8) 14),(R u14 (R u8 Z249 8) 14)⟩,⟨(R u24 (R u8 Z1215 8) 24),Z5358,(R u24 (R u8 Z1215 8) 24),(R u24 (R u8 Z1215 8) 24)⟩,⟨(R u8 Z2039 8),(R Z5766 u103 103),(R u8 Z2039 8),(R u8 Z2039 8)⟩,⟨Z2942,Z6812,Z2942,Z2942⟩⟩,⟨⟨(R u76 Z541 76),Z4467,(R u76 Z541 76),(R u76 Z541 76)⟩,⟨Z1414,Z5452,Z1414,Z1414⟩,⟨(R u109 Z2316 109),Z6018,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3183,Z7099,Z3183,Z3183⟩⟩,⟨⟨Z908,Z4706,Z908,Z908⟩,⟨(R u29 Z1556 29),Z5546,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2510 113),Z6280,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3465,Z7541,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3825,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u93 Z1082 93),Z5293,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u45 Z1873 45),Z5674,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u120 Z2774 120),Z6680,(R u120 Z2774 120),(R u120 Z2774 120)⟩⟩,⟨⟨(R u8 Z308 8),Z4319,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨Z1323,Z5381,Z1323,Z1323⟩,⟨(R u109 Z2121 109),Z5800,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2992,(R Z6862 u64 64),Z2992,Z2992⟩⟩,⟨⟨(R u80 (R u76 Z592 76) 80),Z4525,(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨Z1450,Z5472,Z1450,Z1450⟩,⟨(R u45 (R u14 Z2333 14) 45),Z6064,(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨Z3261,(R Z7151 u64 64),Z3261,Z3261⟩⟩,⟨⟨Z936,Z5207,Z936,Z936⟩,⟨(R u93 Z1594 93),Z5570,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2530 49),Z6386,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3553,Z7591,Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3882,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1140,Z5320,Z1140,Z1140⟩,⟨Z1949,(R Z5709 u103 103),Z1949,Z1949⟩,⟨(R u120 Z2815 120),Z6720,(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨(R u8 Z360 8),Z4362,(R u8 Z360 8),(R u8 Z360 8)⟩,⟨Z1353,Z5406,Z1353,Z1353⟩,⟨(R Z2185 u108 108),Z5841,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3041,Z6948,Z3041,Z3041⟩⟩,⟨⟨(R (R u14 (R Z694 u13 13) 14) u16 16),Z4570,(R (R u14 (R Z694 u13 13) 14) u16 16),(R (R u14 (R Z694 u13 13) 14) u16 16)⟩,⟨(R u93 Z1489 93),Z5494,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2385 45),Z6118,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3328,Z7266,Z3328,Z3328⟩⟩,⟨⟨Z983,Z5225,Z983,Z983⟩,⟨Z1725,Z5598,Z1725,Z1725⟩,⟨(R u49 Z2577 49),Z6432,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3619,(R Z7696 u64 64),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z4214,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1190,Z5340,Z1190,Z1190⟩,⟨Z1972,(R Z5731 u103 103),Z1972,Z1972⟩,⟨(R u120 Z2880 120),Z6745,(R u120 Z2880 120),(R u120 Z2880 120)⟩⟩,⟨⟨(R Z483 u12 12),Z4422,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1388,Z5432,Z1388,Z1388⟩,⟨(R u44 Z2247 44),Z5974,(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨(R u60 (R u44 Z3066 44) 60),Z6993,(R u60 (R u44 Z3066 44) 60),(R u60 (R u44 Z3066 44) 60)⟩⟩,⟨⟨(R u80 (R u76 Z822 76) 80),(R Z4643 u103 103),(R u80 (R u76 Z822 76) 80),(R u80 (R u76 Z822 76) 80)⟩,⟨(R u29 Z1505 29),(R Z5524 u103 103),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u80 Z2470 80),Z6192,(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3417,Z7383,Z3417,Z3417⟩⟩,⟨⟨(R u24 Z1000 24),Z5247,(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨(R Z1761 u97 97),Z5620,(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨(R u60 Z2648 60),(R Z6532 u64 64),(R u60 Z2648 60),(R u60 Z2648 60)⟩,⟨Z3688,Z7756,Z3688,Z3688⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3793,(R Z7852 u64 64),(R u65 Z28 65)⟩,⟨(R Z1036 u88 88),Z5275,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u99 Z1845 99),Z5656,(R u99 Z1845 99),(R u99 Z1845 99)⟩,⟨Z2754,Z6624,Z2754,Z2754⟩⟩,⟨⟨(R u14 Z265 14),Z4270,(R u14 Z265 14),(R u14 Z265 14)⟩,⟨(R u29 Z1255 29),(R Z5365 u103 103),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2067,Z5777,Z2067,Z2067⟩,⟨Z2952,Z6831,Z2952,Z2952⟩⟩,⟨⟨(R u76 Z545 76),Z4486,(R u76 Z545 76),(R u76 Z545 76)⟩,⟨(R u60 Z1420 60),(R Z5456 u103 103),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u109 Z2320 109),(R Z6026 u64 64),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3207,Z7120,Z3207,Z3207⟩⟩,⟨⟨Z923,Z5193,Z923,Z923⟩,⟨(R u29 Z1566 29),Z5552,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2515 113),Z6350,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3491,(R Z7545 u64 64),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3861,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1095,Z5301,Z1095,Z1095⟩,⟨(R u109 Z1917 109),(R Z5680 u103 103),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2778,Z6692,Z2778,Z2778⟩⟩,⟨⟨Z340,Z4330,Z340,Z340⟩,⟨Z1330,Z5385,Z1330,Z1330⟩,⟨Z2145,Z5806,Z2145,Z2145⟩,⟨(R Z2996 u124 124),(R Z6883 u64 64),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R u80 (R u76 Z597 76) 80),Z4531,(R u80 (R u76 Z597 76) 80),(R u80 (R u76 Z597 76) 80)⟩,⟨(R Z1461 u124 124),Z5476,(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨(R u45 (R u14 Z2338 14) 45),Z6080,(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,⟨Z3294,Z7165,Z3294,Z3294⟩⟩,⟨⟨Z958,Z5211,Z958,Z958⟩,⟨(R (R Z1629 u16 16) u64 64),Z5576,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2550 113),(R Z6398 u64 64),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3572,Z7609,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3886,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1145 u88 88),Z5326,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1956,Z5715,Z1956,Z1956⟩,⟨(R u120 Z2822 120),Z6729,(R u120 Z2822 120),(R u120 Z2822 120)⟩⟩,⟨⟨(R u24 (R u8 Z369 8) 24),Z4370,(R u24 (R u8 Z369 8) 24),(R u24 (R u8 Z369 8) 24)⟩,⟨Z1357,Z5417,Z1357,Z1357⟩,⟨Z2189,Z5852,Z2189,Z2189⟩,⟨Z3045,Z6957,Z3045,Z3045⟩⟩,⟨⟨Z742,(R Z4591 u103 103),Z742,Z742⟩,⟨(R u93 Z1493 93),Z5502,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2395 45),Z6140,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3339,Z7280,Z3339,Z3339⟩⟩,⟨⟨Z988,Z5229,Z988,Z988⟩,⟨Z1736,Z5602,Z1736,Z1736⟩,⟨(R u49 Z2590 49),Z6444,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3637,Z7710,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u76 Z182 76),(R Z4222 u103 103),(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R Z1196 u88 88),(R Z5344 u103 103),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z1976,Z5737,Z1976,Z1976⟩,⟨(R u120 (R Z2889 u88 88) 120),Z6771,(R u120 (R Z2889 u88 88) 120),(R u120 (R Z2889 u88 88) 120)⟩⟩,⟨⟨(R u76 Z499 76),Z4431,(R u76 Z499 76),(R u76 Z499 76)⟩,⟨Z1400,Z5436,Z1400,Z1400⟩,⟨(R u60 (R u44 Z2254 44) 60),Z5986,(R u60 (R u44 Z2254 44) 60),(R u60 (R u44 Z2254 44) 60)⟩,⟨(R (R u60 Z3074 60) u64 64),Z7013,(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4655,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1509 29),Z5532,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u80 Z2481 80),Z6212,(R u80 Z2481 80),(R u80 Z2481 80)⟩,⟨Z3427,Z7493,Z3427,Z3427⟩⟩,⟨⟨Z1004,Z5252,Z1004,Z1004⟩,⟨(R u99 Z1800 99),(R Z5627 u103 103),(R u99 Z1800 99),(R u99 Z1800 99)⟩,⟨(R u120 Z2666 120),Z6548,(R u120 Z2666 120),(R u120 Z2666 120)⟩,⟨Z3726,(R Z7762 u64 64),Z3726,Z3726⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3741,Z7815,(R u1 Z11 1)⟩,⟨Z1009,Z5259,Z1009,Z1009⟩,⟨(R (R u99 (R Z1817 u97 97) 99) u103 103),Z5636,(R (R u99 (R Z1817 u97 97) 99) u103 103),(R (R u99 (R Z1817 u97 97) 99) u103 103)⟩,⟨(R u49 Z2688 49),Z6560,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u65 Z221 65),Z4234,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u24 Z1202 24),Z5351,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R Z2002 u35 35),Z5746,(R Z2002 u35 35),(R Z2002 u35 35)⟩,⟨(R u49 Z2901 49),Z6800,(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨Z512,Z4446,Z512,Z512⟩,⟨Z1407,Z5443,Z1407,Z1407⟩,⟨(R u45 Z2299 45),Z6000,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z7026 u64 64),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4675,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1531 93),Z5537,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2494 49),(R Z6232 u64 64),(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3455,Z7514,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3813,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1041 u88 88),Z5284,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R u99 Z1854 99),(R Z5664 u103 103),(R u99 Z1854 99),(R u99 Z1854 99)⟩,⟨(R u120 Z2764 120),Z6658,(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨(R (R Z295 u72 72) u78 78),Z4294,(R (R Z295 u72 72) u78 78),(R (R Z295 u72 72) u78 78)⟩,⟨(R u93 Z1292 93),Z5372,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2083,(R Z5789 u103 103),Z2083,Z2083⟩,⟨Z2965,Z6842,Z2965,Z2965⟩⟩,⟨⟨Z551,Z4507,Z551,Z551⟩,⟨(R u60 Z1431 60),Z5463,(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u109 Z2325 109),Z6038,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R Z3234 u64 64),Z7129,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z928,Z5198,Z928,Z928⟩,⟨(R u93 Z1581 93),(R Z5559 u103 103),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2523 49),Z6364,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3500,(R Z7565 u64 64),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3875,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u24 Z1108 24),Z5313,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z1936,Z5691,Z1936,Z1936⟩,⟨Z2801,(R Z6706 u64 64),Z2801,Z2801⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),(R Z4339 u103 103),(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨Z1344,(R Z5392 u103 103),Z1344,Z1344⟩,⟨Z2170,(R Z5822 u103 103),Z2170,Z2170⟩,⟨(R u60 Z3004 60),Z6899,(R u60 Z3004 60),(R u60 Z3004 60)⟩⟩,⟨⟨(R u80 (R u76 Z608 76) 80),Z4550,(R u80 (R u76 Z608 76) 80),(R u80 (R u76 Z608 76) 80)⟩,⟨(R u29 Z1477 29),(R Z5483 u103 103),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2360 109),Z6092,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R u120 Z3310 120),Z7209,(R u120 Z3310 120),(R u120 Z3310 120)⟩⟩,⟨⟨Z968,Z5216,Z968,Z968⟩,⟨(R u80 Z1651 80),Z5588,(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R u113 Z2555 113),Z6410,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3595,(R Z7632 u64 64),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z127 65) 99),Z4198,(R u99 (R u65 Z127 65) 99),(R u99 (R u65 Z127 65) 99)⟩,⟨(R u24 Z1154 24),Z5331,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z1965,Z5720,Z1965,Z1965⟩,⟨(R u120 Z2868 120),Z6735,(R u120 Z2868 120),(R u120 Z2868 120)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4390 u103 103),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1368,Z5422,Z1368,Z1368⟩,⟨(R u99 Z2232 99),Z5954,(R u99 Z2232 99),(R u99 Z2232 99)⟩,⟨(R Z3050 u124 124),Z6982,(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨(R Z750 u13 13),Z4614,(R Z750 u13 13),(R Z750 u13 13)⟩,⟨(R u93 Z1498 93),Z5514,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2411 109),Z6156,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3357,Z7312,Z3357,Z3357⟩⟩,⟨⟨Z993,Z5237,Z993,Z993⟩,⟨Z1752,(R Z5609 u103 103),Z1752,Z1752⟩,⟨(R u113 Z2612 113),Z6510,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3672,Z7730,Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3761,(R Z7836 u64 64),(R u65 Z19 65)⟩,⟨Z1023,Z5263,Z1023,Z1023⟩,⟨(R u44 Z1832 44),Z5642,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R u113 Z2714 113),Z6606,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u65 Z233 65),Z4250,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u24 (R u8 Z1207 8) 24),(R Z5355 u103 103),(R u24 (R u8 Z1207 8) 24),(R u24 (R u8 Z1207 8) 24)⟩,⟨(R u8 Z2034 8),Z5760,(R u8 Z2034 8),(R u8 Z2034 8)⟩,⟨(R u113 Z2933 113),Z6807,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R Z536 u12 12),Z4462,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨Z1411,Z5447,Z1411,Z1411⟩,⟨(R u109 Z2313 109),Z6012,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R Z3180 u64 64),Z7050,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z904,Z4701,Z904,Z904⟩,⟨Z1553,(R Z5543 u103 103),Z1553,Z1553⟩,⟨(R u113 Z2506 113),Z6264,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3462,Z7523,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3821,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u93 Z1070 93),(R Z5290 u103 103),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1863,Z5671,Z1863,Z1863⟩,⟨(R u120 Z2771 120),(R Z6672 u64 64),(R u120 Z2771 120),(R u120 Z2771 120)⟩⟩,⟨⟨(R (R Z299 u72 72) u78 78),Z4310,(R (R Z299 u72 72) u78 78),(R (R Z299 u72 72) u78 78)⟩,⟨Z1307,Z5376,Z1307,Z1307⟩,⟨(R u109 Z2110 109),(R Z5795 u103 103),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2989,Z6859,Z2989,Z2989⟩⟩,⟨⟨Z557,Z4518,Z557,Z557⟩,⟨Z1444,Z5467,Z1444,Z1444⟩,⟨(R u45 Z2330 45),Z6052,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3258,Z7148,Z3258,Z3258⟩⟩,⟨⟨Z932,Z5202,Z932,Z932⟩,⟨(R u93 Z1591 93),(R Z5565 u103 103),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2527 49),Z6380,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3522,Z7585,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3879,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1128,Z5317,Z1128,Z1128⟩,⟨Z1943,Z5701,Z1943,Z1943⟩,⟨(R Z2808 u56 56),Z6713,(R Z2808 u56 56),(R Z2808 u56 56)⟩⟩,⟨⟨(R u24 (R u8 Z356 8) 24),Z4349,(R u24 (R u8 Z356 8) 24),(R u24 (R u8 Z356 8) 24)⟩,⟨Z1349,Z5401,Z1349,Z1349⟩,⟨Z2182,(R Z5830 u103 103),Z2182,Z2182⟩,⟨Z3018,Z6912,Z3018,Z3018⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4559 u103 103),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1486 93),Z5489,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2382,Z6102,Z2382,Z2382⟩,⟨Z3319,(R Z7247 u64 64),Z3319,Z3319⟩⟩,⟨⟨Z979,Z5222,Z979,Z979⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5592,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2574,Z6426,Z2574,Z2574⟩,⟨Z3615,Z7693,Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z141,Z4207,Z141,Z141⟩,⟨Z1167,Z5335,Z1167,Z1167⟩,⟨Z1969,(R Z5726 u103 103),Z1969,Z1969⟩,⟨(R u120 Z2874 120),Z6742,(R u120 Z2874 120),(R u120 Z2874 120)⟩⟩,⟨⟨Z459,Z4403,Z459,Z459⟩,⟨Z1380,Z5426,Z1380,Z1380⟩,⟨(R u44 Z2243 44),Z5962,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R u60 (R u44 Z3060 44) 60),Z6989,(R u60 (R u44 Z3060 44) 60),(R u60 (R u44 Z3060 44) 60)⟩⟩,⟨⟨Z776,(R Z4626 u103 103),Z776,Z776⟩,⟨(R u29 Z1502 29),Z5521,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2424 109),Z6180,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3395,Z7354,Z3395,Z3395⟩⟩,⟨⟨Z997,Z5242,Z997,Z997⟩,⟨Z1756,(R Z5617 u103 103),Z1756,Z1756⟩,⟨(R u113 Z2616 113),Z6520,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3680,Z7743,Z3680,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3765,Z7844,(R u65 Z24 65)⟩,⟨Z1030,(R Z5269 u103 103),Z1030,Z1030⟩,⟨(R u44 Z1836 44),Z5653,(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨Z2734,Z6614,Z2734,Z2734⟩⟩,⟨⟨(R u14 (R u8 Z261 8) 14),Z4258,(R u14 (R u8 Z261 8) 14),(R u14 (R u8 Z261 8) 14)⟩,⟨(R u24 (R u8 Z1218 8) 24),Z5362,(R u24 (R u8 Z1218 8) 24),(R u24 (R u8 Z1218 8) 24)⟩,⟨(R u8 Z2043 8),(R Z5767 u103 103),(R u8 Z2043 8),(R u8 Z2043 8)⟩,⟨Z2946,Z6815,Z2946,Z2946⟩⟩,⟨⟨(R u76 Z542 76),Z4470,(R u76 Z542 76),(R u76 Z542 76)⟩,⟨Z1415,Z5453,Z1415,Z1415⟩,⟨(R u109 Z2317 109),Z6020,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3195,Z7101,Z3195,Z3195⟩⟩,⟨⟨Z920,Z4707,Z920,Z920⟩,⟨(R u29 Z1557 29),Z5549,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2511 113),Z6284,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3467,Z7542,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3830,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u93 Z1083 93),Z5296,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1894,Z5675,Z1894,Z1894⟩,⟨(R u120 Z2775 120),(R Z6687 u64 64),(R u120 Z2775 120),(R u120 Z2775 120)⟩⟩,⟨⟨(R u8 Z309 8),Z4322,(R u8 Z309 8),(R u8 Z309 8)⟩,⟨Z1327,(R Z5382 u103 103),Z1327,Z1327⟩,⟨(R u109 Z2122 109),Z5801,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R Z2993 u124 124),(R Z6873 u64 64),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R u76 Z593 76),Z4526,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u76 Z1451 76),(R Z5473 u103 103),(R u76 Z1451 76),(R u76 Z1451 76)⟩,⟨(R u45 Z2335 45),Z6070,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3263,Z7160,Z3263,Z3263⟩⟩,⟨⟨Z941,Z5208,Z941,Z941⟩,⟨(R u93 Z1595 93),Z5571,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u49 Z2531 49),Z6388,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3564,Z7606,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3883,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1142 u88 88),Z5321,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1951,Z5710,Z1951,Z1951⟩,⟨(R u120 Z2817 120),Z6723,(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨(R u24 (R u8 Z363 8) 24),Z4365,(R u24 (R u8 Z363 8) 24),(R u24 (R u8 Z363 8) 24)⟩,⟨Z1354,Z5407,Z1354,Z1354⟩,⟨(R Z2186 u108 108),Z5842,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3042,Z6951,Z3042,Z3042⟩⟩,⟨⟨(R (R u14 (R Z695 u13 13) 14) u16 16),Z4582,(R (R u14 (R Z695 u13 13) 14) u16 16),(R (R u14 (R Z695 u13 13) 14) u16 16)⟩,⟨(R u93 Z1490 93),Z5497,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2386 45),Z6130,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3333,Z7269,Z3333,Z3333⟩⟩,⟨⟨Z984,Z5226,Z984,Z984⟩,⟨Z1733,Z5599,Z1733,Z1733⟩,⟨(R u49 Z2579 49),Z6434,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3620,Z7706,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u76 Z175 76),Z4215,(R u76 Z175 76),(R u76 Z175 76)⟩,⟨Z1191,Z5341,Z1191,Z1191⟩,⟨Z1973,Z5732,Z1973,Z1973⟩,⟨(R u120 Z2883 120),Z6746,(R u120 Z2883 120),(R u120 Z2883 120)⟩⟩,⟨⟨(R u76 Z488 76),Z4426,(R u76 Z488 76),(R u76 Z488 76)⟩,⟨Z1391,Z5433,Z1391,Z1391⟩,⟨(R u60 (R u44 Z2248 44) 60),Z5976,(R u60 (R u44 Z2248 44) 60),(R u60 (R u44 Z2248 44) 60)⟩,⟨(R u60 Z3067 60),Z6995,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨(R u80 (R (R Z827 u72 72) u78 78) 80),(R Z4647 u103 103),(R u80 (R (R Z827 u72 72) u78 78) 80),(R u80 (R (R Z827 u72 72) u78 78) 80)⟩,⟨(R u29 (R u14 Z1506 14) 29),Z5526,(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R u80 Z2471 80),Z6194,(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨Z3420,Z7390,Z3420,Z3420⟩⟩,⟨⟨(R u24 Z1001 24),Z5248,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨(R Z1762 u97 97),Z5624,(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨(R Z2651 u56 56),Z6538,(R Z2651 u56 56),(R Z2651 u56 56)⟩,⟨Z3706,Z7757,Z3706,Z3706⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3794,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1037 u88 88),Z5276,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R u99 Z1847 99),Z5657,(R u99 Z1847 99),(R u99 Z1847 99)⟩,⟨(R Z2756 u56 56),(R Z6626 u64 64),(R Z2756 u56 56),(R Z2756 u56 56)⟩⟩,⟨⟨(R u14 Z267 14),Z4278,(R u14 Z267 14),(R u14 Z267 14)⟩,⟨Z1278,Z5366,Z1278,Z1278⟩,⟨(R u120 Z2068 120),Z5778,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u60 Z2957 60),Z6833,(R u60 Z2957 60),(R u60 Z2957 60)⟩⟩,⟨⟨(R u76 Z546 76),Z4490,(R u76 Z546 76),(R u76 Z546 76)⟩,⟨(R u60 Z1422 60),Z5457,(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R u109 Z2321 109),(R Z6028 u64 64),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3208,Z7122,Z3208,Z3208⟩⟩,⟨⟨Z924,Z5194,Z924,Z924⟩,⟨(R u29 Z1567 29),Z5553,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2517 113),Z6352,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3493,Z7552,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3866,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u24 Z1096 24),Z5302,(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨(R (R Z1920 u97 97) u103 103),(R Z5681 u103 103),(R (R Z1920 u97 97) u103 103),(R (R Z1920 u97 97) u103 103)⟩,⟨Z2779,Z6694,Z2779,Z2779⟩⟩,⟨⟨Z343,Z4331,Z343,Z343⟩,⟨Z1335,Z5388,Z1335,Z1335⟩,⟨(R u44 Z2150 44),Z5809,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨Z2997,Z6890,Z2997,Z2997⟩⟩,⟨⟨(R u76 Z599 76),Z4534,(R u76 Z599 76),(R u76 Z599 76)⟩,⟨(R u29 Z1468 29),Z5479,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 (R u14 Z2339 14) 45),Z6082,(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,⟨(R u120 Z3298 120),(R Z7169 u64 64),(R u120 Z3298 120),(R u120 Z3298 120)⟩⟩,⟨⟨Z959,Z5212,Z959,Z959⟩,⟨(R u80 Z1638 80),Z5579,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u113 Z2551 113),(R Z6399 u64 64),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3574,(R Z7611 u64 64),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3923,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1146,Z5327,Z1146,Z1146⟩,⟨Z1957,Z5716,Z1957,Z1957⟩,⟨Z2828,(R Z6730 u64 64),Z2828,Z2828⟩⟩,⟨⟨(R u24 (R u8 Z372 8) 24),Z4374,(R u24 (R u8 Z372 8) 24),(R u24 (R u8 Z372 8) 24)⟩,⟨Z1358,Z5418,Z1358,Z1358⟩,⟨(R u44 Z2199 44),Z5855,(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨(R Z3046 u124 124),(R Z6958 u64 64),(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨(R (R Z745 u13 13) u16 16),Z4595,(R (R Z745 u13 13) u16 16),(R (R Z745 u13 13) u16 16)⟩,⟨(R u93 Z1494 93),Z5508,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2396 45),Z6146,(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨Z3341,Z7281,Z3341,Z3341⟩⟩,⟨⟨Z989,Z5230,Z989,Z989⟩,⟨Z1737,Z5603,Z1737,Z1737⟩,⟨(R u113 Z2602 113),(R Z6446 u64 64),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3639,Z7720,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u76 Z187 76),(R Z4223 u103 103),(R u76 Z187 76),(R u76 Z187 76)⟩,⟨(R Z1197 u88 88),Z5345,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z1987,Z5738,Z1987,Z1987⟩,⟨(R u120 (R Z2890 u88 88) 120),Z6793,(R u120 (R Z2890 u88 88) 120),(R u120 (R Z2890 u88 88) 120)⟩⟩,⟨⟨(R u76 Z500 76),Z4434,(R u76 Z500 76),(R u76 Z500 76)⟩,⟨Z1401,Z5437,Z1401,Z1401⟩,⟨(R u60 (R u44 Z2256 44) 60),Z5988,(R u60 (R u44 Z2256 44) 60),(R u60 (R u44 Z2256 44) 60)⟩,⟨Z3105,Z7014,Z3105,Z3105⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4666,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 (R u14 Z1510 14) 29),Z5533,(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R Z2482 u108 108),Z6214,(R Z2482 u108 108),(R Z2482 u108 108)⟩,⟨Z3428,Z7495,Z3428,Z3428⟩⟩,⟨⟨Z1005,Z5253,Z1005,Z1005⟩,⟨(R (R u99 (R Z1812 u97 97) 99) u103 103),(R Z5630 u103 103),(R (R u99 (R Z1812 u97 97) 99) u103 103),(R (R u99 (R Z1812 u97 97) 99) u103 103)⟩,⟨(R u120 Z2667 120),Z6550,(R u120 Z2667 120),(R u120 Z2667 120)⟩,⟨Z3733,(R Z7767 u64 64),Z3733,Z3733⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3756,(R Z7816 u64 64),(R u1 Z14 1)⟩,⟨Z1017,(R Z5260 u103 103),Z1017,Z1017⟩,⟨Z1818,Z5637,Z1818,Z1818⟩,⟨(R u49 Z2693 49),Z6564,(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨(R u65 Z226 65),Z4235,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u24 Z1203 24),Z5352,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z2030,Z5752,Z2030,Z2030⟩,⟨(R u113 Z2921 113),Z6803,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z524,Z4447,Z524,Z524⟩,⟨Z1408,Z5444,Z1408,Z1408⟩,⟨(R u45 Z2303 45),Z6006,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7029,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4686,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1533 93),Z5540,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u49 Z2500 49),Z6244,(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨Z3456,Z7516,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3816,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1042,(R Z5285 u103 103),Z1042,Z1042⟩,⟨Z1856,Z5666,Z1856,Z1856⟩,⟨Z2768,Z6660,Z2768,Z2768⟩⟩,⟨⟨(R Z296 u72 72),Z4295,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R u93 Z1293 93),Z5373,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u45 Z2084 45),(R Z5790 u103 103),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2978,Z6845,Z2978,Z2978⟩⟩,⟨⟨Z554,Z4510,Z554,Z554⟩,⟨Z1440,Z5464,Z1440,Z1440⟩,⟨(R u109 Z2326 109),Z6046,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R Z3235 u64 64),Z7131,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z929,Z5199,Z929,Z929⟩,⟨(R u93 Z1582 93),(R Z5560 u103 103),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2524 49),Z6370,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3503,Z7578,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3876,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u24 Z1111 24),Z5314,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z1937,Z5693,Z1937,Z1937⟩,⟨Z2804,(R Z6708 u64 64),Z2804,Z2804⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z4342,(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨Z1346,(R Z5395 u103 103),Z1346,Z1346⟩,⟨Z2171,(R Z5823 u103 103),Z2171,Z2171⟩,⟨(R u60 Z3005 60),(R Z6900 u64 64),(R u60 Z3005 60),(R u60 Z3005 60)⟩⟩,⟨⟨(R (R u76 Z615 76) u108 108),Z4551,(R (R u76 Z615 76) u108 108),(R (R u76 Z615 76) u108 108)⟩,⟨(R u29 (R Z1483 u13 13) 29),(R Z5486 u103 103),(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u109 Z2361 109),Z6094,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R Z3313 u124 124),Z7238,(R Z3313 u124 124),(R Z3313 u124 124)⟩⟩,⟨⟨Z969,Z5217,Z969,Z969⟩,⟨(R Z1654 u88 88),Z5589,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2556 113),Z6412,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3596,Z7689,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4202,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u24 Z1155 24),(R Z5332 u103 103),(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z1966,Z5723,Z1966,Z1966⟩,⟨(R u120 Z2869 120),Z6737,(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨(R u65 Z440 65),Z4395,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1369,(R Z5423 u103 103),Z1369,Z1369⟩,⟨(R u99 Z2233 99),Z5956,(R u99 Z2233 99),(R u99 Z2233 99)⟩,⟨(R u60 Z3054 60),Z6984,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨(R u80 Z755 80),Z4615,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u93 Z1499 93),Z5515,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2412 109),Z6160,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3359,Z7343,Z3359,Z3359⟩⟩,⟨⟨(R u24 Z994 24),(R Z5239 u103 103),(R u24 Z994 24),(R u24 Z994 24)⟩,⟨Z1753,Z5612,Z1753,Z1753⟩,⟨(R u113 (R u99 Z2613 99) 113),Z6512,(R u113 (R u99 Z2613 99) 113),(R u113 (R u99 Z2613 99) 113)⟩,⟨Z3675,(R Z7731 u64 64),Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3762,Z7840,(R u65 Z20 65)⟩,⟨Z1024,Z5266,Z1024,Z1024⟩,⟨(R u44 Z1833 44),Z5645,(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R u113 Z2719 113),Z6608,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z244,Z4251,Z244,Z244⟩,⟨(R u24 (R u8 Z1209 8) 24),Z5356,(R u24 (R u8 Z1209 8) 24),(R u24 (R u8 Z1209 8) 24)⟩,⟨Z2035,(R Z5761 u103 103),Z2035,Z2035⟩,⟨(R u113 Z2934 113),Z6808,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z538,Z4463,Z538,Z538⟩,⟨Z1412,Z5448,Z1412,Z1412⟩,⟨(R u109 Z2314 109),Z6014,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R Z3181 u64 64),Z7082,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z906,Z4702,Z906,Z906⟩,⟨(R u29 Z1554 29),Z5544,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2507 113),Z6272,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3463,Z7525,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3823,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u93 Z1076 93),(R Z5291 u103 103),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z1870 u108 108),(R Z5672 u103 103),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u120 Z2772 120),Z6674,(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨Z300,Z4314,Z300,Z300⟩,⟨Z1321,Z5377,Z1321,Z1321⟩,⟨(R u109 Z2115 109),Z5796,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2990,Z6860,Z2990,Z2990⟩⟩,⟨⟨Z558,Z4519,Z558,Z558⟩,⟨(R u76 Z1445 76),Z5468,(R u76 Z1445 76),(R u76 Z1445 76)⟩,⟨(R u45 Z2331 45),Z6058,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3259,Z7149,Z3259,Z3259⟩⟩,⟨⟨Z933,Z5203,Z933,Z933⟩,⟨(R u93 Z1592 93),Z5566,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2528 49),Z6382,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3525,Z7586,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3880,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1138,Z5318,Z1138,Z1138⟩,⟨Z1946,Z5707,Z1946,Z1946⟩,⟨(R Z2809 u56 56),Z6714,(R Z2809 u56 56),(R Z2809 u56 56)⟩⟩,⟨⟨(R u8 Z357 8),Z4350,(R u8 Z357 8),(R u8 Z357 8)⟩,⟨Z1350,Z5402,Z1350,Z1350⟩,⟨(R Z2183 u108 108),(R Z5831 u103 103),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3037,Z6924,Z3037,Z3037⟩⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),Z4563,(R (R u14 (R Z692 u13 13) 14) u16 16),(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,⟨(R u93 Z1487 93),Z5492,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2383 45),Z6108,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3320,Z7249,Z3320,Z3320⟩⟩,⟨⟨Z980,Z5223,Z980,Z980⟩,⟨Z1712,Z5593,Z1712,Z1712⟩,⟨Z2575,Z6428,Z2575,Z2575⟩,⟨Z3616,Z7694,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u8 Z147 8),Z4210,(R u8 Z147 8),(R u8 Z147 8)⟩,⟨Z1186,Z5338,Z1186,Z1186⟩,⟨Z1970,(R Z5727 u103 103),Z1970,Z1970⟩,⟨(R u120 Z2877 120),Z6743,(R u120 Z2877 120),(R u120 Z2877 120)⟩⟩,⟨⟨(R u14 Z476 14),Z4414,(R u14 Z476 14),(R u14 Z476 14)⟩,⟨Z1382,Z5429,Z1382,Z1382⟩,⟨(R u44 Z2244 44),Z5964,(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨(R u60 Z3061 60),Z6990,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨(R u80 (R u76 Z809 76) 80),(R Z4627 u103 103),(R u80 (R u76 Z809 76) 80),(R u80 (R u76 Z809 76) 80)⟩,⟨(R u29 (R u14 Z1503 14) 29),Z5522,(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨Z2435,Z6182,Z2435,Z2435⟩,⟨Z3412,Z7356,Z3412,Z3412⟩⟩,⟨⟨Z998,Z5245,Z998,Z998⟩,⟨(R Z1759 u97 97),Z5618,(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R u113 (R u99 Z2617 99) 113),Z6524,(R u113 (R u99 Z2617 99) 113),(R u113 (R u99 Z2617 99) 113)⟩,⟨Z3682,Z7745,Z3682,Z3682⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3769,Z7846,(R u65 Z25 65)⟩,⟨Z1031,Z5271,Z1031,Z1031⟩,⟨Z1837,Z5654,Z1837,Z1837⟩,⟨Z2742,Z6616,Z2742,Z2742⟩⟩,⟨⟨(R u14 (R u8 Z262 8) 14),Z4262,(R u14 (R u8 Z262 8) 14),(R u14 (R u8 Z262 8) 14)⟩,⟨(R (R u24 Z1223 24) u56 56),Z5363,(R (R u24 Z1223 24) u56 56),(R (R u24 Z1223 24) u56 56)⟩,⟨(R u8 Z2045 8),Z5772,(R u8 Z2045 8),(R u8 Z2045 8)⟩,⟨(R u60 Z2947 60),(R Z6817 u64 64),(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨(R u76 Z543 76),Z4471,(R u76 Z543 76),(R u76 Z543 76)⟩,⟨(R u60 Z1417 60),Z5454,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u109 Z2318 109),Z6022,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3205,(R Z7106 u64 64),Z3205,Z3205⟩⟩,⟨⟨Z921,Z4730,Z921,Z921⟩,⟨(R u29 Z1564 29),Z5550,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2512 113),Z6288,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3488,Z7543,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3854,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u93 Z1088 93),Z5297,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R u109 Z1905 109),Z5678,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u120 Z2776 120),(R Z6688 u64 64),(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨(R u8 Z310 8),Z4326,(R u8 Z310 8),(R u8 Z310 8)⟩,⟨Z1328,Z5383,Z1328,Z1328⟩,⟨(R u109 Z2128 109),Z5802,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R Z2994 u124 124),Z6876,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R u76 Z594 76),Z4527,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u76 Z1453 76),Z5474,(R u76 Z1453 76),(R u76 Z1453 76)⟩,⟨(R u45 (R u14 Z2336 14) 45),Z6072,(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,⟨(R u120 Z3292 120),Z7161,(R u120 Z3292 120),(R u120 Z3292 120)⟩⟩,⟨⟨Z945,Z5209,Z945,Z945⟩,⟨Z1606,Z5572,Z1606,Z1606⟩,⟨(R u49 Z2532 49),Z6392,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3566,Z7607,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3884,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z1143 u88 88),Z5322,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1953,Z5711,Z1953,Z1953⟩,⟨(R u120 Z2818 120),Z6725,(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨(R u24 (R u8 Z365 8) 24),Z4366,(R u24 (R u8 Z365 8) 24),(R u24 (R u8 Z365 8) 24)⟩,⟨Z1355,Z5410,Z1355,Z1355⟩,⟨Z2187,Z5845,Z2187,Z2187⟩,⟨Z3043,Z6954,Z3043,Z3043⟩⟩,⟨⟨(R u14 (R Z696 u13 13) 14),Z4583,(R u14 (R Z696 u13 13) 14),(R u14 (R Z696 u13 13) 14)⟩,⟨(R u93 Z1491 93),Z5498,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2393 45),Z6132,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3335,(R Z7271 u64 64),Z3335,Z3335⟩⟩,⟨⟨Z985,(R Z5227 u103 103),Z985,Z985⟩,⟨Z1734,(R Z5600 u103 103),Z1734,Z1734⟩,⟨(R u49 Z2586 49),Z6436,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3632,Z7707,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u76 Z176 76),Z4218,(R u76 Z176 76),(R u76 Z176 76)⟩,⟨Z1193,Z5342,Z1193,Z1193⟩,⟨Z1974,Z5733,Z1974,Z1974⟩,⟨(R u120 Z2887 120),(R Z6747 u64 64),(R u120 Z2887 120),(R u120 Z2887 120)⟩⟩,⟨⟨(R u76 Z489 76),Z4427,(R u76 Z489 76),(R u76 Z489 76)⟩,⟨Z1394,Z5434,Z1394,Z1394⟩,⟨(R u60 (R u44 Z2250 44) 60),Z5978,(R u60 (R u44 Z2250 44) 60),(R u60 (R u44 Z2250 44) 60)⟩,⟨(R u60 (R u44 Z3068 44) 60),Z7010,(R u60 (R u44 Z3068 44) 60),(R u60 (R u44 Z3068 44) 60)⟩⟩,⟨⟨Z830,Z4650,Z830,Z830⟩,⟨(R u29 Z1507 29),Z5527,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u80 Z2476 80),Z6196,(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3422,Z7490,Z3422,Z3422⟩⟩,⟨⟨(R u24 Z1002 24),Z5249,(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨(R Z1763 u97 97),(R Z5625 u103 103),(R Z1763 u97 97),(R Z1763 u97 97)⟩,⟨(R u120 Z2660 120),Z6540,(R u120 Z2660 120),(R u120 Z2660 120)⟩,⟨Z3715,(R Z7758 u64 64),Z3715,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u97 97),Z3795,(R (R u65 Z34 65) u97 97),(R (R u65 Z34 65) u97 97)⟩,⟨(R Z1038 u88 88),(R Z5277 u103 103),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u99 Z1848 99),Z5658,(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨(R Z2757 u56 56),(R Z6627 u64 64),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z283,(R Z4281 u103 103),Z283,Z283⟩,⟨(R u93 Z1281 93),Z5367,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u120 Z2070 120),Z5781,(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R u60 Z2958 60),Z6836,(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨(R u76 Z547 76),Z4491,(R u76 Z547 76),(R u76 Z547 76)⟩,⟨Z1424,Z5458,Z1424,Z1424⟩,⟨(R u109 Z2322 109),Z6030,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3209,Z7125,Z3209,Z3209⟩⟩,⟨⟨Z925,Z5195,Z925,Z925⟩,⟨(R u29 Z1568 29),Z5554,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2519 113),Z6358,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3495,Z7555,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3868,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u24 Z1098 24),Z5305,(R u24 Z1098 24),(R u24 Z1098 24)⟩,⟨Z1924,(R Z5682 u103 103),Z1924,Z1924⟩,⟨Z2780,Z6696,Z2780,Z2780⟩⟩,⟨⟨(R Z347 u72 72),Z4334,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1337,Z5389,Z1337,Z1337⟩,⟨(R u44 Z2151 44),Z5810,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R Z2998 u124 124),Z6891,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R u80 (R u76 Z602 76) 80),Z4535,(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨(R u29 Z1472 29),Z5480,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u109 Z2356 109),Z6084,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u120 Z3299 120),(R Z7171 u64 64),(R u120 Z3299 120),(R u120 Z3299 120)⟩⟩,⟨⟨Z960,Z5213,Z960,Z960⟩,⟨(R u80 Z1642 80),Z5580,(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u113 Z2552 113),(R Z6400 u64 64),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3575,(R Z7622 u64 64),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z118 65) 99),Z4190,(R u99 (R u65 Z118 65) 99),(R u99 (R u65 Z118 65) 99)⟩,⟨(R Z1147 u88 88),Z5328,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1960,(R Z5717 u103 103),Z1960,Z1960⟩,⟨Z2831,Z6731,Z2831,Z2831⟩⟩,⟨⟨(R (R u8 Z375 8) u16 16),Z4378,(R (R u8 Z375 8) u16 16),(R (R u8 Z375 8) u16 16)⟩,⟨Z1359,Z5419,Z1359,Z1359⟩,⟨(R Z2215 u35 35),Z5856,(R Z2215 u35 35),(R Z2215 u35 35)⟩,⟨(R Z3047 u124 124),Z6963,(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨(R (R Z746 u13 13) u16 16),Z4599,(R (R Z746 u13 13) u16 16),(R (R Z746 u13 13) u16 16)⟩,⟨(R u93 Z1495 93),Z5510,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2397 45),Z6148,(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3351,(R Z7282 u64 64),Z3351,Z3351⟩⟩,⟨⟨(R u24 Z990 24),Z5233,(R u24 Z990 24),(R u24 Z990 24)⟩,⟨Z1749,Z5606,Z1749,Z1749⟩,⟨(R u113 Z2603 113),(R Z6448 u64 64),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3641,Z7721,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R Z190 u72 72),Z4226,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R Z1198 u88 88),Z5346,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R Z1998 u35 35),Z5741,(R Z1998 u35 35),(R Z1998 u35 35)⟩,⟨(R u120 (R Z2891 u88 88) 120),Z6795,(R u120 (R Z2891 u88 88) 120),(R u120 (R Z2891 u88 88) 120)⟩⟩,⟨⟨(R u76 Z501 76),Z4435,(R u76 Z501 76),(R u76 Z501 76)⟩,⟨Z1403,Z5438,Z1403,Z1403⟩,⟨(R u60 (R u44 Z2259 44) 60),Z5990,(R u60 (R u44 Z2259 44) 60),(R u60 (R u44 Z2259 44) 60)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z7015 u64 64),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4667,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1527 93),(R Z5534 u103 103),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2490 49),Z6220,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3451,Z7498,Z3451,Z3451⟩⟩,⟨⟨(R u24 Z1006 24),Z5256,(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨(R (R u99 (R Z1813 u97 97) 99) u103 103),(R Z5631 u103 103),(R (R u99 (R Z1813 u97 97) 99) u103 103),(R (R u99 (R Z1813 u97 97) 99) u103 103)⟩,⟨(R u120 Z2673 120),Z6552,(R u120 Z2673 120),(R u120 Z2673 120)⟩,⟨Z3735,Z7805,Z3735,Z3735⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36497 ok36497)
