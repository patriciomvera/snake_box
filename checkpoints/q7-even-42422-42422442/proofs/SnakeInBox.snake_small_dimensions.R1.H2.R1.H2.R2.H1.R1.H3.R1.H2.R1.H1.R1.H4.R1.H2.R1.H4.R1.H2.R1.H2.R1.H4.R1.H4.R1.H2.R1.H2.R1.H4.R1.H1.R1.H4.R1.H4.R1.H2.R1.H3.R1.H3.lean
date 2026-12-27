import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1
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
private def s20523 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 7527055295275178770462) (lf 57349) (lf 57349)) (node (lf 499755) (lf 1062957274601717828) (lf 499755) (lf 499755)) (lf 17248821471) (lf 3539291)) (node (node (lf 1946329093) (lf 9371729710346070769708) (lf 1946329093) (lf 1946329093)) (node (lf 581699) (lf 1044925280483049480) (lf 581699) (lf 581699)) (lf 16577781959) (lf 1144021518205829148)) (node (node (lf 1400995) (lf 7896107282434980642868) (lf 1400995) (lf 1400995)) (node (lf 1663115) (lf 8707908120375079010326) (lf 1663115) (lf 1663115)) (lf 69826975031351) (lf 1144013269854748707)) (node (node (lf 61026049777679) (lf 129752774836236) (lf 61026049777679) (lf 61026049777679)) (node (lf 14564384969) (lf 8781713147352444665944) (lf 14564384969) (lf 14564384969)) (lf 3547567) (lf 9371702679952213475356))) (node (node (node (lf 7158066364012550996100) (lf 7379562407478526738462) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 2056371) (lf 140754334302278) (lf 2056371) (lf 2056371)) (lf 1876131) (lf 3285391)) (node (node (lf 5838921751) (lf 9371810775139363586092) (lf 5838921751) (lf 5838921751)) (node (lf 13758931077) (lf 118753162035208) (lf 13758931077) (lf 13758931077)) (lf 16040943819) (lf 1144001175226966046)) (node (node (lf 8412526040113556504708) (lf 7896125297933001785398) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 14899822790) (lf 140748494864420) (lf 14899822790) (lf 14899822790)) (lf 17249001717) (lf 918839888039215168)) (node (node (lf 1466419) (lf 1130533258775068692) (lf 1466419) (lf 1466419)) (lf 1810635) (lf 3490077) (lf 9371729701549977747484))) (node (node (node (lf 4764803079) (lf 8264916056523206393896) (lf 4764803079) (lf 4764803079)) (node (lf 12684992669) (lf 1130538760896692312) (lf 12684992669) (lf 12684992669)) (lf 7315693605) (lf 3391869)) (node (node (lf 172041) (lf 8264952088618760306734) (lf 172041) (lf 172041)) (node (lf 48933166964805) (lf 140750642249740) (lf 48933166964805) (lf 48933166964805)) (lf 130307833036972) (lf 864785697394393132)) (node (node (lf 22542605918217) (lf 8265060189303468556360) (lf 22542605918217) (lf 22542605918217)) (node (lf 16443449493) (lf 891820483728162884) (lf 16443449493) (lf 16443449493)) (lf 2056427) (lf 1008916280780783688)) (node (node (lf 846776247694688404) (lf 1130538756467507222) (lf 846776247694688404) (lf 846776247694688404)) (lf 761933) (lf 3309863) (lf 8265006121918684200988))) (node (node (node (lf 24740957888517) (lf 9371810772940340330536) (lf 24740957888517) (lf 24740957888517)) (node (lf 12819292335) (lf 140754334629998) (lf 12819292335) (lf 12819292335)) (lf 7986815079) (lf 774708756574732316)) (node (node (lf 999903581552459926) (lf 7896125293534955274286) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 48933703852041) (lf 8707836061681529323540) (lf 48933703852041) (lf 48933703852041)) (lf 202317522337872) (lf 864786796906020910)) (node (node (lf 15772000427) (lf 138001863180296) (lf 15772000427) (lf 15772000427)) (node (lf 135804250415303) (lf 140750776565830) (lf 135804250415303) (lf 135804250415303)) (lf 9408965512754617893054) (lf 6420178592157042720796)) (node (node (lf 855784546461073558) (lf 137999850012710) (lf 855784546461073558) (lf 855784546461073558)) (lf 1843423) (lf 3547567) (lf 7527028273677414498334)))) (node (node (node (node (lf 77978150488493595035746308) (lf 7084360459103108497438) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11584834534455200006170) (lf 140754334285892) (lf 11584834534455200006170) (lf 11584834534455200006170)) (lf 1153045214564942040) (lf 3440993)) (node (node (lf 99516339626131) (lf 7896017206044386557996) (lf 99516339626131) (lf 99516339626131)) (node (lf 1630403) (lf 1044926379994693640) (lf 1630403) (lf 1630403)) (lf 1908841) (lf 810737553727979550)) (node (node (lf 88255274414894044227608610) (lf 8265060178308352278580) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 51132727140365) (lf 1153051257046138902) (lf 51132727140365) (lf 51132727140365)) (lf 16577880247) (lf 864791194952532022)) (node (node (lf 16040452263) (lf 138003205521422) (lf 16040452263) (lf 16040452263)) (node (lf 14564384969) (lf 9076870070726705397868) (lf 14564384969) (lf 14564384969)) (lf 3227913) (lf 7084324429206577840156))) (node (node (node (lf 1409392645) (lf 9371810767442782191646) (lf 1409392645) (lf 1409392645)) (node (lf 4362575917) (lf 129752774836304) (lf 4362575917) (lf 4362575917)) (lf 1990891) (lf 3482023)) (node (node (lf 100615985488007) (lf 9371846803936382615596) (lf 100615985488007) (lf 100615985488007)) (node (lf 12027736550504451858498) (lf 1062968266563715080) (lf 12027736550504451858498) (lf 12027736550504451858498)) (lf 7315742797) (lf 810740302842593320)) (node (node (lf 88859811120682653817520134) (lf 9371909859828724056118) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 130856783528134) (lf 1153049058962374692) (lf 130856783528134) (lf 130856783528134)) (lf 17249001689) (lf 963875879145463872)) (node (node (lf 16308953267) (lf 140754333892628) (lf 16308953267) (lf 16308953267)) (lf 1827019) (lf 3440927) (lf 7896017197248293535772))) (node (node (node (lf 2617434119) (lf 6715425583125804515368) (lf 2617434119) (lf 2617434119)) (node (lf 4362592303) (lf 1130534363923857512) (lf 4362592303) (lf 4362592303)) (lf 15906709733) (lf 3539325)) (node (node (lf 253979) (lf 7527091332868290822190) (lf 253979) (lf 253979)) (node (lf 57729796874311) (lf 140753326931980) (lf 57729796874311) (lf 57729796874311)) (lf 17114718443) (lf 918828887084392492)) (node (node (lf 57727112241161) (lf 9371954905720602493000) (lf 57727112241161) (lf 57727112241161)) (node (lf 990910679371776148) (lf 972885277557784644) (lf 990910679371776148) (lf 990910679371776148)) (lf 208914994659388) (lf 1008918477656555596)) (node (node (lf 9002857884217955877012) (lf 1130511269615927332) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 15101305037) (lf 3457325) (lf 8265042150715703230492))) (node (node (node (lf 9887797112474035109892) (lf 9371846801737359360040) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 17114325167) (lf 17179967496) (lf 17114325167) (lf 17114325167)) (lf 7449927751) (lf 819740898585133084)) (node (node (lf 1843359) (lf 9371954891426951331886) (lf 1843359) (lf 1843359)) (node (lf 119310502125765) (lf 738672807629848598) (lf 119310502125765) (lf 119310502125765)) (lf 16577880275) (lf 963865983540813870)) (node (node (lf 59926403964965) (lf 138003205521416) (lf 59926403964965) (lf 59926403964965)) (node (lf 9076798002144061571270) (lf 9076861042636729712710) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 141304291655872) (lf 7379409283991684235292)) (node (node (lf 1107989974220062870) (lf 1062940781927301158) (lf 1107989974220062870) (lf 1107989974220062870)) (lf 14967038111) (lf 3162439) (lf 6641602572536254922782)))) (node (node (node (node (lf 1597573) (lf 8264952079822667284510) (lf 1597573) (lf 1597573)) (node (lf 1548443) (lf 1130522267014070342) (lf 1548443) (lf 1548443)) (lf 843843) (lf 3539297)) (node (node (lf 12147990677) (lf 7527091331768779194412) (lf 12147990677) (lf 12147990677)) (node (lf 97926681079912863791333380) (lf 107757508788232) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 15638257865) (lf 864777994370547742)) (node (node (lf 125905692598437) (lf 7379562420672666271798) (lf 125905692598437) (lf 125905692598437)) (node (lf 100344827939109294114947084) (lf 1153012775078117412) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 16577781975) (lf 918834384642531382)) (node (node (lf 12953444525) (lf 1130485979774369812) (lf 12953444525) (lf 12953444525)) (lf 15101272265) (lf 3195149) (lf 9371720694350722990108))) (node (node (node (lf 4630814725) (lf 9371846796239801221150) (lf 4630814725) (lf 4630814725)) (node (lf 4094074909) (lf 17181925456) (lf 4094074909) (lf 4094074909)) (lf 1990819) (lf 3342709)) (node (node (lf 963857191810515078) (lf 8265105209906579554348) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 15503794375) (lf 140753058463752) (lf 15503794375) (lf 15503794375)) (lf 7315497005) (lf 900812295390167080)) (node (node (lf 127005875298439) (lf 8265042170506912530496) (lf 127005875298439) (lf 127005875298439)) (node (lf 1761491) (lf 972868784883367974) (lf 1761491) (lf 1761491)) (lf 16443580633) (lf 1144019869408149568)) (node (node (lf 64324987412501) (lf 1130511268676403222) (lf 64324987412501) (lf 64324987412501)) (lf 2056403) (lf 3195173) (lf 7379517370382741323804))) (node (node (node (lf 13355901063) (lf 9371756729744811786280) (lf 13355901063) (lf 13355901063)) (node (lf 4228309023) (lf 140754334580840) (lf 4228309023) (lf 4228309023)) (lf 16443613413) (lf 3473791)) (node (node (lf 1269899) (lf 7527136368864564609070) (lf 1269899) (lf 1269899)) (node (lf 57729259986953) (lf 118753162035214) (lf 57729259986953) (lf 57729259986953)) (lf 17114718383) (lf 1008900885470511148)) (node (node (lf 7046766601) (lf 85222083428360) (lf 7046766601) (lf 7046766601)) (node (lf 1098999269854576788) (lf 8707836088069808390212) (lf 1098999269854576788) (lf 1098999269854576788)) (lf 1720444884563509310) (lf 1144026463994478659)) (node (node (lf 4228309031) (lf 1044925283906158628) (lf 4228309031) (lf 4228309031)) (lf 1826911) (lf 3391803) (lf 9371864809538799108124))) (node (node (node (lf 1215988393071165446) (lf 9371909852132142661672) (lf 1215988393071165446) (lf 1215988393071165446)) (node (lf 175926223028284) (lf 1071938082556772360) (lf 175926223028284) (lf 175926223028284)) (lf 6912794663) (lf 918820090991370268)) (node (node (lf 1843393) (lf 8264961099116549947444) (lf 1843393) (lf 1843393)) (node (lf 118760746303684) (lf 7969876227838769135638) (lf 118760746303684) (lf 118760746303684)) (lf 1675403390463279156) (lf 864790095440904244)) (node (node (lf 11068532865973856059404) (lf 138004547862536) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 9076798002144061472918) (lf 1071975465952673872) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3219847) (lf 9371657643955939688476)) (node (node (lf 4362526761) (lf 140754334040102) (lf 4362526761) (lf 4362526761)) (lf 1843297) (lf 3457357) (lf 7527046288075924013086)))) (node (node (node (node (lf 1204363) (lf 7527091324072197799966) (lf 1204363) (lf 1204363)) (node (lf 1564827) (lf 1130534361642156102) (lf 1564827) (lf 1564827)) (lf 106994141370981130044981282) (lf 3178857)) (node (node (lf 2080563219) (lf 7379562415175108132908) (lf 2080563219) (lf 2080563219)) (node (lf 112713432342661) (lf 108857020432392) (lf 112713432342661) (lf 112713432342661)) (lf 15638012073) (lf 963857187447791646)) (node (node (lf 6641602578041397330052) (lf 9371810780636921724982) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1062970472097464516) (lf 972867685371740196) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 140204310323383) (lf 1144014369366499382)) (node (node (lf 1417385) (lf 1130512368053829652) (lf 1417385) (lf 1417385)) (lf 778315) (lf 3178773) (lf 7379481341585722294300))) (node (node (node (lf 1105927) (lf 9371909846634584522782) (lf 1105927) (lf 1105927)) (node (lf 499741) (lf 1130533263338471512) (lf 499741) (lf 499741)) (lf 7852597349) (lf 3342711)) (node (node (lf 188437) (lf 7084360467899201519662) (lf 188437) (lf 188437)) (node (lf 14430036103) (lf 1062931982679457804) (lf 14430036103) (lf 14430036103)) (lf 130307497500845) (lf 1008913530189774888)) (node (node (lf 8486322021408760414342) (lf 9371864829330008408128) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 14430134419) (lf 8707908129171172032550) (lf 14430134419) (lf 14430134419)) (lf 140753999036632) (lf 963880277192015939)) (node (node (lf 64324987297813) (lf 1062934734277804054) (lf 64324987297813) (lf 64324987297813)) (lf 9224371956932425629850) (lf 3326245) (lf 9371765730346996776988))) (node (node (node (lf 1006739467) (lf 7379562412976084877352) (lf 1006739467) (lf 1006739467)) (node (lf 8523341855) (lf 1130537662727225452) (lf 8523341855) (lf 8523341855)) (lf 16443547813) (lf 711654507528044572)) (node (node (lf 990895282651873428) (lf 7527172397661583638574) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 57730333745221) (lf 140753326931982) (lf 57730333745221) (lf 57730333745221)) (lf 7449944145) (lf 810743593928343587)) (node (node (lf 127554691580068) (lf 90170355646472) (lf 127554691580068) (lf 127554691580068)) (node (lf 65426915254295) (lf 9076861041537218084932) (lf 65426915254295) (lf 65426915254295)) (lf 141304358756543) (lf 1144031966183538774)) (node (node (lf 65424633159703) (lf 1130538757407031332) (lf 65424633159703) (lf 65424633159703)) (lf 8523604055) (lf 3408193) (lf 6420223629252828135454))) (node (node (node (lf 14161207443) (lf 7084333445201925619756) (lf 14161207443) (lf 14161207443)) (node (lf 1581245) (lf 1062931982679457800) (lf 1581245) (lf 1581245)) (lf 15638257831) (lf 1008892084880957468)) (node (node (lf 352291) (lf 7896071253637961613364) (lf 352291) (lf 352291)) (node (lf 1679563) (lf 8560262110191096102934) (lf 1679563) (lf 1679563)) (lf 16443547829) (lf 963869287243235380)) (node (node (lf 15906218149) (lf 17181138952) (lf 15906218149) (lf 15906218149)) (node (lf 6510288983) (lf 1108015258624950352) (lf 6510288983) (lf 6510288983)) (lf 3416479) (lf 7084306414808068325404)) (node (node (lf 532533) (lf 138001863278660) (lf 532533) (lf 532533)) (lf 1585320401457348688) (lf 3490135) (lf 6641611579735509680158))))) (node (node (node (node (node (lf 548869) (lf 7895990176750040891422) (lf 548869) (lf 548869)) (node (lf 499739) (lf 1130533261996294212) (lf 499739) (lf 499739)) (lf 15101305049) (lf 3318163)) (node (node (lf 3557007381) (lf 7084360466799689891884) (lf 3557007381) (lf 3557007381)) (node (lf 614467) (lf 1062939679260966920) (lf 614467) (lf 614467)) (lf 16577781927) (lf 756694358199435294)) (node (node (lf 1466531) (lf 8265042163909842763828) (lf 1466531) (lf 1466531)) (node (lf 1679437) (lf 1153049058022850582) (lf 1679437) (lf 1679437)) (lf 13798700558169410289718) (lf 1144013272338382900)) (node (node (lf 11142328850567594852390) (lf 138004547862540) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 1777879) (lf 9076861052532334362712) (lf 1777879) (lf 1777879)) (lf 3383707) (lf 6420241642551826022428))) (node (node (node (lf 872488965) (lf 7527136360068471586846) (lf 872488965) (lf 872488965)) (node (lf 1400987) (lf 118757658394704) (lf 1400987) (lf 1400987)) (lf 1990887) (lf 3375473)) (node (node (lf 47832447049751) (lf 7527172396562072010796) (lf 47832447049751) (lf 47832447049751)) (node (lf 15369543813) (lf 127550328799240) (lf 15369543813) (lf 15369543813)) (lf 16040943787) (lf 1144021518340046878)) (node (node (lf 30239724216359) (lf 8265060179407863906358) (lf 30239724216359) (lf 30239724216359)) (node (lf 15973564614) (lf 8707836070477622345764) (lf 15973564614) (lf 15973564614)) (lf 16577896681) (lf 918839882200670272)) (node (node (lf 12282405043) (lf 1130534358286712852) (lf 12282405043) (lf 12282405043)) (lf 2056413) (lf 3522845) (lf 7084360458003596869660))) (node (node (node (lf 1543626759) (lf 7527055300772736909352) (lf 1543626759) (lf 1543626759)) (node (lf 864795044384964764) (lf 140754334449752) (lf 864795044384964764) (lf 864795044384964764)) (lf 7852564549) (lf 3416479)) (node (node (lf 729109) (lf 9371756733043346669614) (lf 729109) (lf 729109)) (node (lf 57729259987013) (lf 17180524556) (lf 57729259987013) (lf 57729259987013)) (lf 130307430383788) (lf 864785690951942188)) (node (node (lf 57727112241189) (lf 9371864833728054919240) (lf 57727112241189) (lf 57727112241189)) (node (lf 14832672917) (lf 7969885260326791331908) (lf 14832672917) (lf 14832672917)) (lf 7852630077) (lf 1144024264971190339)) (node (node (lf 1098981675319574692) (lf 140754333909014) (lf 1098981675319574692) (lf 1098981675319574692)) (lf 6241755165) (lf 3326247) (lf 9371810766343270563868))) (node (node (node (lf 42333143932933) (lf 7527172394363048755240) (lf 42333143932933) (lf 42333143932933)) (node (lf 12819292319) (lf 1130538762775740532) (lf 12819292319) (lf 12819292319)) (lf 7047274567) (lf 810737553593761820)) (node (node (lf 1302685) (lf 8265060175009817395246) (lf 1302685) (lf 1302685)) (node (lf 57729796874249) (lf 8781623037976501747732) (lf 57729796874249) (lf 57729796874249)) (lf 202317388120144) (lf 900827139535339566)) (node (node (lf 11745452171) (lf 138001997414408) (lf 11745452171) (lf 11745452171)) (node (lf 119311441649815) (lf 8560262136579375169606) (lf 119311441649815) (lf 119311441649815)) (lf 17249067233) (lf 6641539521041959993372)) (node (node (lf 1107989974220161190) (lf 1130522264866586662) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 17114603743) (lf 3195205) (lf 7895963155152276619294)))) (node (node (node (node (lf 1106053) (lf 7379508364282998194206) (lf 1106053) (lf 1106053)) (node (lf 1564861) (lf 108862053679174) (lf 1564861) (lf 1564861)) (lf 843877) (lf 3473761)) (node (node (lf 10537312403) (lf 8264952087519248678956) (lf 10537312403) (lf 10537312403)) (node (lf 1663171) (lf 1062940778772611080) (lf 1663171) (lf 1663171)) (lf 7047258153) (lf 810734798842003486)) (node (node (lf 88255274378863047984037892) (lf 9371864822732938641460) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 59928820162573) (lf 747687703466000420) (lf 59928820162573) (lf 59928820162573)) (lf 17114783975) (lf 864791188510081078)) (node (node (lf 16040583343) (lf 129752774836238) (lf 16040583343) (lf 16040583343)) (node (lf 15101272265) (lf 9076897092324469669996) (lf 15101272265) (lf 15101272265)) (lf 3293449) (lf 7527046286976412385308))) (node (node (node (lf 2483134469) (lf 7527172388865490616350) (lf 2483134469) (lf 2483134469)) (node (lf 4362575901) (lf 138004547862608) (lf 4362575901) (lf 4362575901)) (lf 1925315) (lf 3178869)) (node (node (lf 118208171532423) (lf 7896125292435443646508) (lf 118208171532423) (lf 118208171532423)) (node (lf 12027736542807803314182) (lf 1071975465952673800) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 7315693613) (lf 819747502097350696)) (node (node (lf 100617059377319) (lf 9371954895824997842998) (lf 100617059377319) (lf 100617059377319)) (node (lf 5436448841) (lf 9076861023945032040484) (lf 5436448841) (lf 5436448841)) (lf 16577798361) (lf 1008911880586788928)) (node (node (lf 16308920467) (lf 738675561106538518) (lf 16308920467) (lf 16308920467)) (lf 2056415) (lf 3490079) (lf 8264952078723155656732))) (node (node (node (lf 4764917767) (lf 7379508369780556333096) (lf 4764917767) (lf 4764917767)) (node (lf 4362592287) (lf 1130537662458789992) (lf 4362592287) (lf 4362592287)) (lf 16443580645) (lf 3359103)) (node (node (lf 1286299) (lf 7896026214343152943150) (lf 1286299) (lf 1286299)) (node (lf 44535120453641) (lf 1062931982679457806) (lf 44535120453641) (lf 44535120453641)) (lf 16040943791) (lf 918841537910636588)) (node (node (lf 2751766537) (lf 9371909871923351961676) (lf 2751766537) (lf 2751766537)) (node (lf 1098999269854691476) (lf 1044942872669454404) (lf 1098999269854691476) (lf 1098999269854691476)) (lf 208914457788476) (lf 1008918473160097859)) (node (node (lf 1098981675319459988) (lf 891802896575283236) (lf 1098981675319459988) (lf 1098981675319459988)) (lf 1810637) (lf 3359023) (lf 9371846795140289593372))) (node (node (node (lf 9887797121270128132100) (lf 7896125290236420390952) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 17114325151) (lf 675621309442588680) (lf 17114325151) (lf 17114325151)) (lf 7449927719) (lf 864780749122306076)) (node (node (lf 1581213) (lf 7084369478396991160372) (lf 1581213) (lf 1581213)) (node (lf 128106595147973) (lf 7305658333195195957270) (lf 128106595147973) (lf 128106595147973)) (lf 9224480056519836713138) (lf 1008901984982138926)) (node (node (lf 59926403915789) (lf 127553751547912) (lf 59926403915789) (lf 59926403915789)) (node (lf 8191327264458147414166) (lf 1153051260267364422) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3162371) (lf 7526983236581629083676)) (node (node (lf 9076653868811560468630) (lf 1130533259983028262) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 2089183) (lf 3293511) (lf 6715389548831227346974)))) (node (node (node (node (lf 1204359) (lf 9371756724247253647390) (lf 1204359) (lf 1204359)) (node (lf 2056381) (lf 1130531063107223622) (lf 2056381) (lf 2056381)) (lf 876611) (lf 3162467)) (node (node (lf 12147925125) (lf 7896026213243641315372) (lf 12147925125) (lf 12147925125)) (node (lf 11953940559313576148996) (lf 972885277557686280) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 15638257833) (lf 878307491057238046)) (node (node (lf 125905424130181) (lf 7527136373262611120182) (lf 125905424130181) (lf 125905424130181)) (node (lf 1062970472097464516) (lf 882795692287361060) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 16577781943) (lf 1008906378532118582)) (node (node (lf 1433773) (lf 1130493676355878932) (lf 1433773) (lf 1433773)) (lf 778333) (lf 3244301) (lf 6641611578635998052380))) (node (node (node (lf 11074183301) (lf 7896125284738862252062) (lf 11074183301) (lf 11074183301)) (node (lf 499765) (lf 1044953871208480856) (lf 499765) (lf 499765)) (lf 8929278100447367282850) (lf 3162487)) (node (node (lf 963870386419851410) (lf 9371909854331165917228) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 13490512007) (lf 1108015258624950280) (lf 13490512007) (lf 13490512007)) (lf 7315693645) (lf 918826693899681832)) (node (node (lf 6715398561535624495238) (lf 9371846814931498893376) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1990867) (lf 1071947978161913894) (lf 1990867) (lf 1990867)) (lf 17248887001) (lf 1144019866924638272)) (node (node (lf 3557072917) (lf 1130512368188047382) (lf 3557072917) (lf 3557072917)) (lf 1728667) (lf 3227941) (lf 7527091322972686172188))) (node (node (node (lf 13356032135) (lf 7379517376979811090472) (lf 13356032135) (lf 13356032135)) (node (lf 8523341879) (lf 1071986464089030764) (lf 8523341879) (lf 8523341879)) (lf 15906676933) (lf 3506559)) (node (node (lf 1286173) (lf 7896071250339426730030) (lf 1286173) (lf 1286173)) (node (lf 48933703852101) (lf 17180524558) (lf 48933703852101) (lf 48933703852101)) (lf 1144045712696983726) (lf 1008900880973979692)) (node (node (lf 11342766245) (lf 137998641561608) (lf 11342766245) (lf 11342766245)) (node (lf 1761367) (lf 1153040265016705092) (lf 1761367) (lf 1761367)) (lf 1720444884026638398) (lf 1144026468625399884)) (node (node (lf 3691307031) (lf 1130531060825522212) (lf 3691307031) (lf 3691307031)) (lf 6510338135) (lf 3522875) (lf 9371909845535072895004))) (node (node (node (lf 1215997189164187654) (lf 9371954888128416448552) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 1581247) (lf 747680004065902600) (lf 1581247) (lf 1581247)) (lf 16040927463) (lf 963859940924637212)) (node (node (lf 123158188507292) (lf 9371765743541136310324) (lf 123158188507292) (lf 123158188507292)) (node (lf 127556839325892) (lf 972859988790345750) (lf 127556839325892) (lf 127556839325892)) (lf 2007283) (lf 864790088998453300)) (node (node (lf 11068532865973856010252) (lf 138004682096648) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 9076798001593970114710) (lf 1108004263508508752) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3227907) (lf 6346436651858344083484)) (node (node (lf 532535) (lf 891820488761327684) (lf 532535) (lf 532535)) (lf 12986944728738600517712) (lf 3490125) (lf 7895981169550786134046)))) (node (node (node (node (lf 1335435) (lf 7896026205547059920926) (lf 1335435) (lf 1335435)) (node (lf 2056383) (lf 1130537660177088582) (lf 2056383) (lf 2056383)) (lf 1892581) (lf 3211625)) (node (node (lf 2080563207) (lf 7527136367765052981292) (lf 2080563207) (lf 2080563207)) (node (lf 15369576645) (lf 972886377069330440) (lf 15369576645) (lf 15369576645)) (lf 1049465172316979368) (lf 963877533244899358)) (node (node (lf 8412526040113757855906) (lf 7896107283534492270646) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 129757137707204) (lf 1044925280483409956) (lf 129757137707204) (lf 129757137707204)) (lf 140204310192311) (lf 900825489529700416)) (node (node (lf 1581229) (lf 1130522263658627092) (lf 1581229) (lf 1581229)) (lf 12765570287955020955674) (lf 3375389) (lf 7527055294175667142684))) (node (node (node (lf 1006706695) (lf 9371954882630858309662) (lf 1006706695) (lf 1006706695)) (node (lf 12953559221) (lf 1071975468972752984) (lf 12953559221) (lf 12953559221)) (lf 7047258181) (lf 3187075)) (node (node (lf 5972877333) (lf 7379508373079091216430) (lf 5972877333) (lf 5972877333)) (node (lf 8486466154191170060422) (lf 90165322481676) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 130307833233612) (lf 1144006675268616232)) (node (node (lf 8486322024707295297670) (lf 8265105220901695832128) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14161584277) (lf 1153049059096592422) (lf 14161584277) (lf 14161584277)) (lf 140753864818904) (lf 963880284506996808)) (node (node (lf 99517816152213) (lf 1130533258909286422) (lf 99517816152213) (lf 99517816152213)) (lf 6510321741) (lf 3162407) (lf 7379562406379015110684))) (node (node (node (lf 13624500363) (lf 7527136365566029725736) (lf 13624500363) (lf 13624500363)) (node (lf 12953575607) (lf 1108015261108060268) (lf 12953575607) (lf 12953575607)) (lf 15369543845) (lf 878288799225069596)) (node (node (lf 1302559) (lf 7896107279136445759534) (lf 1302559) (lf 1302559)) (node (lf 48933166948361) (lf 7969669061156398088212) (lf 48933166948361) (lf 48933166948361)) (lf 7315726417) (lf 810743601377476654)) (node (node (lf 3154485291) (lf 137999715434504) (lf 3154485291) (lf 3154485291)) (node (lf 65426780905495) (lf 1153051260133146692) (lf 65426780905495) (lf 65426780905495)) (lf 9445881521099734106302) (lf 1144037459110920259)) (node (node (lf 100617327796375) (lf 140754334023716) (lf 100617327796375) (lf 100617327796375)) (lf 6376054815) (lf 3473729) (lf 6641584558137745408030))) (node (node (node (lf 1220629) (lf 7527055302971760164908) (lf 1220629) (lf 1220629)) (node (lf 17248559293) (lf 140747554865160) (lf 17248559293) (lf 17248559293)) (lf 16577847527) (lf 1008913529384468508)) (node (node (lf 417827) (lf 8265006135112823734324) (lf 417827) (lf 417827)) (node (lf 15772262603) (lf 8707836062781040951318) (lf 15772262603) (lf 15772262603)) (lf 2007221) (lf 1008905283517022260)) (node (node (lf 1062952877763674276) (lf 17181925384) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 5973401673) (lf 140753326932048) (lf 5973401673) (lf 5973401673)) (lf 3449251) (lf 7527028272577902870556)) (node (node (lf 434217) (lf 972885282054144068) (lf 434217) (lf 434217)) (lf 1585320401457315920) (lf 3359067) (lf 6715398556030482104350))))) (node (node (node (node (node (lf 548875) (lf 8264925058224903012382) (lf 548875) (lf 548875)) (node (lf 516139) (lf 1130538759554515012) (lf 516139) (lf 516139)) (lf 17248821469) (lf 3375457)) (node (node (lf 29139004465157) (lf 7379508371979579588652) (lf 29139004465157) (lf 29139004465157)) (node (lf 680003) (lf 140748494503944) (lf 680003) (lf 680003)) (lf 15503777959) (lf 774708756708950046)) (node (node (lf 1351717) (lf 9371846808334429126708) (lf 1351717) (lf 1351717)) (node (lf 59928820162629) (lf 9003074039953478221846) (lf 59928820162629) (lf 59928820162629)) (lf 17114783987) (lf 1144013269854871604)) (node (node (lf 11142328850567594852366) (lf 138005084798988) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 123709622509769) (lf 1153051261475323992) (lf 123709622509769) (lf 123709622509769)) (lf 3178761) (lf 6641602571436743295004))) (node (node (node (lf 2483101701) (lf 7896071241543333707806) (lf 2483101701) (lf 2483101701)) (node (lf 2056347) (lf 138003205521488) (lf 2056347) (lf 2056347)) (lf 1892547) (lf 3408241)) (node (node (lf 100615985488019) (lf 7896107278036934131756) (lf 100615985488019) (lf 100615985488019)) (node (lf 8412634141899923931268) (lf 17180524552) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 9224444023324234301610) (lf 774711505823563816)) (node (node (lf 88858040197222780681601030) (lf 9371864823832450269238) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 15973728458) (lf 1153040262869221412) (lf 15973728458) (lf 15973728458)) (lf 16577896665) (lf 963875879145439267)) (node (node (lf 12148170899) (lf 1130537656821645332) (lf 12148170899) (lf 12148170899)) (lf 1810587) (lf 3359007) (lf 7379508363183486566428))) (node (node (node (lf 2617368583) (lf 8264925063722461151272) (lf 2617368583) (lf 2617368583)) (node (lf 1564735) (lf 1062977065811017832) (lf 1564735) (lf 1564735)) (lf 7852564517) (lf 3473789)) (node (node (lf 729097) (lf 7084369475098456277038) (lf 729097) (lf 729097)) (node (lf 40136939708425) (lf 1062968266563715084) (lf 40136939708425) (lf 40136939708425)) (lf 1957999) (lf 900827139401121836)) (node (node (lf 2751782921) (lf 8265105225299742343240) (lf 2751782921) (lf 2751782921)) (node (lf 16443285653) (lf 8560181070686570725444) (lf 16443285653) (lf 16443285653)) (lf 208914994790492) (lf 1144024269602144328)) (node (node (lf 1098981675319574676) (lf 747687708499165220) (lf 1098981675319574676) (lf 1098981675319574676)) (lf 761885) (lf 3375405) (lf 7527172387765978988572))) (node (node (node (lf 42334217674757) (lf 7896107275837910876200) (lf 42334217674757) (lf 42334217674757)) (node (lf 17114325175) (lf 140754334679156) (lf 17114325175) (lf 17114325175)) (lf 7047274535) (lf 810733699330375708)) (node (node (lf 12953313437) (lf 9371864819434403758126) (lf 12953313437) (lf 12953313437)) (node (lf 57730333745161) (lf 9076861015148939018260) (lf 57730333745161) (lf 57730333745161)) (lf 7986913395) (lf 918829992434565166)) (node (node (lf 8633859947400709554314) (lf 16844980232) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 135804250415255) (lf 8707836089169320017990) (lf 135804250415255) (lf 135804250415255)) (lf 17249067201) (lf 6715326497336932417564)) (node (node (lf 1107989974220161174) (lf 1044926383417786406) (lf 1107989974220161174) (lf 1107989974220161174)) (lf 1827031) (lf 3293509) (lf 8264898036627138740254)))) (node (node (node (node (lf 1204357) (lf 7527082316872943042590) (lf 1204357) (lf 1204357)) (node (lf 1548467) (lf 138001997496390) (lf 1548467) (lf 1548467)) (lf 827459) (lf 3490145)) (node (node (lf 99516339626117) (lf 9371756731943835041836) (lf 99516339626117) (lf 99516339626117)) (node (lf 1728707) (lf 140748628738056) (lf 1728707) (lf 1728707)) (lf 7047028777) (lf 819741998096760862)) (node (node (lf 88255274414891845003001860) (lf 9371909858729212428340) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 59928551661581) (lf 8560036937906308562980) (lf 59928551661581) (lf 59928551661581)) (lf 17114783959) (lf 900819985864613942)) (node (node (lf 1071961176664260774) (lf 17181925390) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1843417) (lf 1153055660864077932) (lf 1843417) (lf 1843417)) (lf 3326217) (lf 7895981168451274506268))) (node (node (node (lf 4630618117) (lf 7896107270340352737310) (lf 4630618117) (lf 4630618117)) (node (lf 532541) (lf 138004682096720) (lf 532541) (lf 532541)) (lf 1925283) (lf 3228021)) (node (node (lf 118209782210711) (lf 8265060173910305767468) (lf 118209782210711) (lf 118209782210711)) (node (lf 98531217821732469624815622) (lf 140751984590856) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 893005) (lf 864783498371137576)) (node (node (lf 100616656707719) (lf 7527172407557188288576) (lf 100616656707719) (lf 100616656707719)) (node (lf 6510223437) (lf 1153051257985663012) (lf 6510223437) (lf 6510223437)) (lf 17248985321) (lf 1008911876090257472)) (node (node (lf 1482805) (lf 1130493676490096662) (lf 1482805) (lf 1482805)) (lf 1826971) (lf 3522847) (lf 9371756723147742019612))) (node (node (node (lf 4765048839) (lf 7527082322370501181480) (lf 4765048839) (lf 4765048839)) (node (lf 8523358271) (lf 1130538761970434152) (lf 8523358271) (lf 8523358271)) (lf 15638241477) (lf 3383707)) (node (node (lf 1302683) (lf 8264961095818015064110) (lf 1302683) (lf 1302683)) (node (lf 57730333745223) (lf 90165322481678) (lf 57730333745223) (lf 57730333745223)) (lf 17114718439) (lf 963864884028997667)) (node (node (lf 7046766629) (lf 138003205521435) (lf 7046766629) (lf 7046766629)) (node (lf 1098997070428668052) (lf 140750642348100) (lf 1098997070428668052) (lf 1098997070428668052)) (lf 2089087) (lf 1008918479804039244)) (node (node (lf 1499191) (lf 1130512369127571492) (lf 1499191) (lf 1499191)) (lf 1810589) (lf 3457327) (lf 7896125283639350624284))) (node (node (node (lf 25840603750411) (lf 8265060171711282511912) (lf 25840603750411) (lf 25840603750411)) (node (lf 9371810785588483047582) (lf 972858889278226440) (lf 9371810785588483047582) (lf 9371810785588483047582)) (lf 7986798663) (lf 864776894858919964)) (node (node (lf 1843357) (lf 7379517383576880857140) (lf 1843357) (lf 1843357)) (node (lf 128107668906183) (lf 7969741119849947774998) (lf 128107668906183) (lf 128107668906183)) (lf 2007157) (lf 1008901980485607470)) (node (node (lf 11068532865973856059428) (lf 138004279394312) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 9076798002144061571222) (lf 1044953867785797712) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3187075) (lf 7895918118056491204636)) (node (node (lf 4362526773) (lf 1130534359494672422) (lf 4362526773) (lf 4362526773)) (lf 1826975) (lf 3342663) (lf 7084324430306089467934)))) (node (node (node (node (lf 1335431) (lf 7084369466302363254814) (lf 1335431) (lf 1335431)) (node (lf 1564851) (lf 1062958374113345606) (lf 1564851) (lf 1564851)) (lf 942147) (lf 3260771)) (node (node (lf 810733704834072708) (lf 8264961094718503436332) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 11953940561512599404548) (lf 1044942872669356040) (lf 11953940561512599404548) (lf 11953940561512599404548)) (lf 15638241481) (lf 900806791725080606)) (node (node (lf 99517413499013) (lf 7896071254737473241142) (lf 99517413499013) (lf 99517413499013)) (node (lf 120960038027460) (lf 1153029267752779812) (lf 120960038027460) (lf 120960038027460)) (lf 16577650871) (lf 1008913531129298998)) (node (node (lf 1433769) (lf 747682760227078164) (lf 1433769) (lf 1433769)) (lf 761939) (lf 3162383) (lf 6715398554930970476572))) (node (node (node (lf 13221666949) (lf 9371864810638310735902) (lf 13221666949) (lf 13221666949)) (node (lf 4094009373) (lf 1130531064315183192) (lf 4094009373) (lf 4094009373)) (lf 1876069) (lf 3252619)) (node (node (lf 963870385950048390) (lf 9371954890327439704108) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 118210990497927) (lf 140753326931976) (lf 118210990497927) (lf 118210990497927)) (lf 7315497005) (lf 918841537642201128)) (node (node (lf 8486322024707362447522) (lf 7896125303430559924288) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1728659) (lf 140748629082150) (lf 1728659) (lf 1728659)) (lf 140753999134952) (lf 1144021520621748288)) (node (node (lf 7852171301) (lf 1130522263792844822) (lf 7852171301) (lf 7852171301)) (lf 2056395) (lf 3260709) (lf 7896026204447548293148))) (node (node (node (lf 4899282953) (lf 7527091329569755938856) (lf 4899282953) (lf 4899282953)) (node (lf 4228243487) (lf 1130534364192292972) (lf 4228243487) (lf 4228243487)) (lf 15906676901) (lf 3539327)) (node (node (lf 10478164998020038606868) (lf 8265006131814288850990) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 57729796874309) (lf 1062968266563715086) (lf 57729796874309) (lf 57729796874309)) (lf 7449976937) (lf 1008913530458210348)) (node (node (lf 15637749927) (lf 85222217662472) (lf 15637749927) (lf 15637749927)) (node (lf 65426915254343) (lf 1153049061109858372) (lf 65426915254343) (lf 65426915254343)) (lf 141304358953199) (lf 1008923970718318659)) (node (node (lf 7986405415) (lf 1062939682415673380) (lf 7986405415) (lf 7986405415)) (lf 8523620447) (lf 3350935) (lf 9371954881531346681884))) (node (node (node (lf 1543675923) (lf 6641611587432091074604) (lf 1543675923) (lf 1543675923)) (node (lf 17248559295) (lf 891795194289242120) (lf 17248559295) (lf 17248559295)) (lf 16577798375) (lf 963856087936163868)) (node (node (lf 303139) (lf 7379562419573154644020) (lf 303139) (lf 303139)) (node (lf 127557845983430) (lf 1062931982679932950) (lf 127557845983430) (lf 127557845983430)) (lf 16443662517) (lf 918833285130903604)) (node (node (lf 11611234469) (lf 138005084798984) (lf 11611234469) (lf 11611234469)) (node (lf 1777753) (lf 140751984590928) (lf 1777753) (lf 1777753)) (lf 3293443) (lf 6420223628153316507676)) (node (node (lf 450601) (lf 1130512371275055172) (lf 450601) (lf 450601)) (lf 12986944728738600517712) (lf 3408215) (lf 8264916051025648255006)))) (node (node (node (node (lf 1335443) (lf 8264961087021922041886) (lf 1335443) (lf 1335443)) (node (lf 1466539) (lf 1130538759688732742) (lf 1466539) (lf 1466539)) (lf 1925349) (lf 3309929)) (node (node (lf 3691241495) (lf 7896071249239915102252) (lf 3691241495) (lf 3691241495)) (node (lf 13490495621) (lf 1044943972181000200) (lf 13490495621) (lf 13490495621)) (lf 16040960235) (lf 1008893184392585246)) (node (node (lf 8412490009117514285188) (lf 8265042165009354391606) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 16040681671) (lf 1098968476817162276) (lf 16040681671) (lf 16040681671)) (lf 135805189939383) (lf 900825483422752832)) (node (node (lf 1581225) (lf 1130531059751780372) (lf 1581225) (lf 1581225)) (lf 1827037) (lf 3391773) (lf 7895990175650529263644))) (node (node (node (lf 1543577607) (lf 6641602578033813061672) (lf 1543577607) (lf 1543577607)) (node (lf 12685058221) (lf 1130534362850115672) (lf 12685058221) (lf 12685058221)) (lf 7047258149) (lf 3219847)) (node (node (lf 188425) (lf 7527082325669036064814) (lf 188425) (lf 188425)) (node (lf 1646665) (lf 140748494503948) (lf 1646665) (lf 1646665)) (lf 130307833233580) (lf 1144021519011135528)) (node (node (lf 1384489) (lf 9371909865326282195008) (lf 1384489) (lf 1384489)) (node (lf 16443449541) (lf 9076861025044543668262) (lf 16443449541) (lf 16443449541)) (lf 2089211) (lf 1008916274136809507)) (node (node (lf 103915996881045) (lf 1130534358420930582) (lf 103915996881045) (lf 103915996881045)) (lf 794717) (lf 3211559) (lf 7527136358968959959068))) (node (node (node (lf 111062084173963) (lf 7896071247040891846696) (lf 111062084173963) (lf 111062084173963)) (node (lf 12953575583) (lf 140753326931995) (lf 12953575583) (lf 12953575583)) (lf 9003074085041038983332) (lf 756694358065217564)) (node (node (lf 10551960982613777399830) (lf 8265042160611307880494) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 57729259970569) (lf 8707538824106122330132) (lf 57729259970569) (lf 57729259970569)) (lf 202317522370664) (lf 819750800632234030)) (node (node (lf 11745468587) (lf 91269867290632) (lf 11745468587) (lf 11745468587)) (node (lf 103366625961301253300994070) (lf 972886377069412422) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 9445881521099733975230) (lf 6198817663272125448220)) (node (node (lf 105015642742935) (lf 1130511269750145062) (lf 105015642742935) (lf 105015642742935)) (lf 8523603999) (lf 3506497) (lf 7084306415907579953182))) (node (node (node (lf 1946329107) (lf 7895990184446622285868) (lf 1946329107) (lf 1946329107)) (node (lf 2105537) (lf 747687700647411720) (lf 2105537) (lf 2105537)) (lf 16040911047) (lf 1144003926019784732)) (node (node (lf 1351843) (lf 9371810779537410097204) (lf 1351843) (lf 1351843)) (node (lf 13758980235) (lf 8781623039076013375510) (lf 13758980235) (lf 13758980235)) (lf 16443547829) (lf 1008905279020490804)) (node (node (lf 1433647) (lf 16844980236) (lf 1433647) (lf 1433647)) (node (lf 6510288969) (lf 140753998102608) (lf 6510288969) (lf 6510288969)) (lf 3482023) (lf 7895963154052764991516)) (node (node (lf 532521) (lf 1130522266879852612) (lf 532521) (lf 532521)) (lf 1585320401323098192) (lf 3391835) (lf 7084333437505344225310))))) (node (node (node (node (node (lf 548883) (lf 9371729702649489375262) (lf 548883) (lf 548883)) (node (lf 516123) (lf 140750642962500) (lf 516123) (lf 516123)) (lf 17248821465) (lf 3408225)) (node (node (lf 10182836931262867980292) (lf 7527082324569524437036) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 1614019) (lf 891803990382395400) (lf 1614019) (lf 1614019)) (lf 9076870068535266164902) (lf 783715955963707422)) (node (node (lf 29140078370853) (lf 7896125296833490157620) (lf 29140078370853) (lf 29140078370853)) (node (lf 44535388872717) (lf 9076861016248450646038) (lf 44535388872717) (lf 44535388872717)) (lf 16577880279) (lf 864791188308672547)) (node (node (lf 16040452267) (lf 137999715434510) (lf 16040452267) (lf 16040452267)) (node (lf 15101272279) (lf 9076861061328427384936) (lf 15101272279) (lf 15101272279)) (lf 3211529) (lf 6715389547731715719196))) (node (node (node (lf 4630585349) (lf 8265006123018195828766) (lf 4630585349) (lf 4630585349)) (node (lf 9224227824150015983770) (lf 138004279394384) (lf 9224227824150015983770) (lf 9224227824150015983770)) (lf 1892515) (lf 3457393)) (node (node (lf 118208171532435) (lf 8265042159511796252716) (lf 118208171532435) (lf 118208171532435)) (node (lf 1630279) (lf 1044953867785797640) (lf 1630279) (lf 1630279)) (lf 1941613) (lf 783718705078321192)) (node (node (lf 88859811084653856798556166) (lf 8265105215404137693238) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 15973728454) (lf 8707908128071660404772) (lf 15973728454) (lf 15973728454)) (lf 17249001705) (lf 963875884313002048)) (node (node (lf 16308936883) (lf 1130538756333289492) (lf 16308936883) (lf 16308936883)) (lf 1827027) (lf 3408159) (lf 7527082315773431414812))) (node (node (node (lf 4764852231) (lf 9371729708147047514152) (lf 4764852231) (lf 4764852231)) (node (lf 4362592311) (lf 1130533264412213352) (lf 4362592311) (lf 4362592311)) (lf 6778560549) (lf 3506557)) (node (node (lf 237595) (lf 7379517380278345973806) (lf 237595) (lf 237595)) (node (lf 48933703852103) (lf 1108015258624950284) (lf 48933703852103) (lf 48933703852103)) (lf 8523735087) (lf 918828892922937388)) (node (node (lf 7046766631) (lf 9371909869724328706120) (lf 7046766631) (lf 7046766631)) (node (lf 1098999269854691524) (lf 1153030369411907652) (lf 1098999269854691524) (lf 1098999269854691524)) (lf 208914994790460) (lf 963882476215304259)) (node (node (lf 1098977826827436180) (lf 1130494776941264932) (lf 1098977826827436180) (lf 1098977826827436180)) (lf 1843421) (lf 3391789) (lf 7896107269240841109532))) (node (node (node (lf 42334217805837) (lf 8265042157312772997160) (lf 42334217805837) (lf 42334217805837)) (node (lf 12819226783) (lf 140754334695542) (lf 12819226783) (lf 12819226783)) (lf 7986864231) (lf 819744752848519196)) (node (node (lf 1581215) (lf 9371909855430677545006) (lf 1581215) (lf 1581215)) (node (lf 99135754491495030974873608) (lf 6125057705276382412822) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (lf 7852679219) (lf 918829986596020270)) (node (node (lf 1417261) (lf 118757658394632) (lf 1417261) (lf 1417261)) (node (lf 135804116066455) (lf 1153040265150922822) (lf 135804116066455) (lf 135804116066455)) (lf 17248821441) (lf 7084261378811794538524)) (node (node (lf 1107986125593821334) (lf 1130531060959739942) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 17114587351) (lf 3342661) (lf 6420241643651337650206)))) (node (node (node (node (lf 1335429) (lf 7896017198347805163550) (lf 1335429) (lf 1335429)) (node (lf 1548459) (lf 972886381565771846) (lf 1548459) (lf 1548459)) (lf 827427) (lf 3514795)) (node (node (lf 10537312389) (lf 7084369473998944649260) (lf 10537312389) (lf 10537312389)) (node (lf 1613893) (lf 891820483057057800) (lf 1613893) (lf 1613893)) (lf 13282128667113555558440) (lf 864780749256523806)) (node (node (lf 99517413531813) (lf 9371954894725486215220) (lf 99517413531813) (lf 99517413531813)) (node (lf 100344827939109294114947140) (lf 8707610890496253411364) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 17114783927) (lf 918834390481076278)) (node (node (lf 11745468585) (lf 698140415546802196) (lf 11745468585) (lf 11745468585)) (node (lf 1777865) (lf 1153056760375722092) (lf 1777865) (lf 1777865)) (lf 3178765) (lf 8264916049926136627228))) (node (node (node (lf 2483200005) (lf 8265042151815214858270) (lf 2483200005) (lf 2483200005)) (node (lf 4094074925) (lf 17181139024) (lf 4094074925) (lf 4094074925)) (lf 1990851) (lf 3277173)) (node (node (lf 819742003734659206) (lf 9371864818334892130348) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 14430052551) (lf 1062977062656868360) (lf 14430052551) (lf 14430052551)) (lf 892973) (lf 864783491928686632)) (node (node (lf 127005875314855) (lf 7896107289032050409536) (lf 127005875314855) (lf 127005875314855)) (node (lf 6510223433) (lf 1153052357497307172) (lf 6510223433) (lf 6510223433)) (lf 17248985305) (lf 1008913531800387648)) (node (node (lf 3557187621) (lf 1130494776001740822) (lf 3557187621) (lf 3557187621)) (lf 1728715) (lf 3178789) (lf 7084369465202851627036))) (node (node (node (lf 11208417415) (lf 8264952085320225423400) (lf 11208417415) (lf 11208417415)) (node (lf 4228309039) (lf 140753058881640) (lf 4228309039) (lf 4228309039)) (lf 15638241445) (lf 3408255)) (node (node (lf 1269907) (lf 9371765740242601426990) (lf 1269907) (lf 1269907)) (node (lf 48933166964745) (lf 140750642249742) (lf 48933166964745) (lf 48933166964745)) (lf 16040911023) (lf 1008900880973791267)) (node (node (lf 57727112224777) (lf 16844439560) (lf 57727112224777) (lf 57727112224777)) (node (lf 1098999269451923604) (lf 8560262135479863541828) (lf 1098999269451923604) (lf 1098999269451923604)) (lf 1720444884563640414) (lf 1144026466477916236)) (node (node (lf 3691405335) (lf 1130522264732368932) (lf 3691405335) (lf 3691405335)) (lf 14832738461) (lf 3359035) (lf 8265060165114212745244))) (node (node (node (lf 25840603750407) (lf 9371864816135868874792) (lf 25840603750407) (lf 25840603750407)) (node (lf 1581121) (lf 1062930883167813640) (lf 1581121) (lf 1581121)) (lf 7986798631) (lf 900805692213452828)) (node (node (lf 15101075613) (lf 7527091336166825705524) (lf 15101075613) (lf 15101075613)) (node (lf 1044953874296258756) (lf 1153012774138593302) (lf 1044953874296258756) (lf 1044953874296258756)) (lf 7852679221) (lf 819754099167117364)) (node (node (lf 11068532857727317475340) (lf 129752774836232) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 9076770979996205891734) (lf 1062968266563715152) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3195139) (lf 8264852999531353325596)) (node (node (lf 450613) (lf 1130537658029604902) (lf 450613) (lf 450613)) (lf 17114587295) (lf 3408201) (lf 7379472335485979164702)))) (node (node (node (node (lf 1597575) (lf 7379517371482252951582) (lf 1597575) (lf 1597575)) (node (lf 1564843) (lf 1130533262130511942) (lf 1564843) (lf 1564843)) (lf 548899) (lf 3309923)) (node (node (lf 1237015) (lf 9371765739143089799212) (lf 1237015) (lf 1237015)) (node (lf 13758963909) (lf 140750642249736) (lf 13758963909) (lf 13758963909)) (lf 15638241449) (lf 918821190502998046)) (node (node (lf 125906229502117) (lf 8265006136212335362102) (lf 125906229502117) (lf 125906229502117)) (node (lf 129757137707210) (lf 891802891542118436) (lf 129757137707210) (lf 129757137707210)) (lf 140204310421687) (lf 1144014371850010678)) (node (node (lf 1581231) (lf 1130494775867523092) (lf 1581231) (lf 1581231)) (lf 761883) (lf 3244303) (lf 7084333436405832597532))) (node (node (node (lf 13221798021) (lf 8265105202209998159902) (lf 13221798021) (lf 13221798021)) (node (lf 499757) (lf 1062968269717995608) (lf 499757) (lf 499757)) (lf 7315726437) (lf 3277175)) (node (node (lf 963870386419851398) (lf 6715425586424339398702) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 15503909063) (lf 140753461166088) (lf 15503909063) (lf 15503909063)) (lf 130307900154029) (lf 1008898686447255592)) (node (node (lf 8486285992611741450374) (lf 8265060184905422045248) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 16309215443) (lf 8707836071577133973542) (lf 16309215443) (lf 16309215443)) (lf 135256306680024) (lf 918844288233209928)) (node (node (lf 7852171285) (lf 1130531059885998102) (lf 7852171285) (lf 7852171285)) (lf 1663131) (lf 3309861) (lf 8264961085922410414108))) (node (node (node (lf 9740205152082650513412) (lf 8264961092519480180776) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 8523341871) (lf 1099008061853302892) (lf 8523341871) (lf 8523341871)) (lf 16443547845) (lf 734173611149213724)) (node (node (lf 10478164998020038606860) (lf 9371810776238875213870) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 44535120437257) (lf 1108015258624950286) (lf 44535120437257) (lf 44535120437257)) (lf 7449976913) (lf 1144008874291871788)) (node (node (lf 15637749925) (lf 137998775795720) (lf 15637749925) (lf 15637749925)) (node (lf 48934106488855) (lf 9003074065242245660740) (lf 48934106488855) (lf 48934106488855)) (lf 141304358887615) (lf 1144031961552699459)) (node (node (lf 65424633258023) (lf 1071946881670430756) (lf 65424633258023) (lf 65424633258023)) (lf 6510338079) (lf 3375425) (lf 6346436652957855711262))) (node (node (node (lf 10134659219) (lf 6715398563727063498796) (lf 10134659219) (lf 10134659219)) (node (lf 17248559295) (lf 972859988789870600) (lf 17248559295) (lf 17248559295)) (lf 15638257863) (lf 1008895937198424092)) (node (node (lf 319523) (lf 7527136372163099492404) (lf 319523) (lf 319523)) (node (lf 127557845983428) (lf 140747555340310) (lf 127557845983428) (lf 127557845983428)) (lf 2007269) (lf 918841538447507508)) (node (node (lf 12684992677) (lf 138005219033096) (lf 12684992677) (lf 12684992677)) (node (lf 53332287348809) (lf 140753058463824) (lf 53332287348809) (lf 53332287348809)) (lf 3350935) (lf 6641584557038233780252)) (node (node (lf 4362510377) (lf 107762542051396) (lf 4362510377) (lf 4362510377)) (lf 1585320401457348696) (lf 3424599) (lf 9371720695450234617886)))) (node (node (node (node (lf 1597587) (lf 9371765731446508404766) (lf 1597587) (lf 1597587)) (node (lf 1466523) (lf 140750777180230) (lf 1466523) (lf 1466523)) (lf 1876163) (lf 3342697)) (node (node (lf 5838725143) (lf 8265006130714777223212) (lf 5838725143) (lf 5838725143)) (node (lf 15369609413) (lf 140750776483848) (lf 15369609413) (lf 15369609413)) (lf 15906726091) (lf 1144003926154002462)) (node (node (lf 8412526037914533249156) (lf 9371846809433940754486) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 130856783528134) (lf 1107975676206120996) (lf 130856783528134) (lf 130856783528134)) (lf 9372058511608756486326) (lf 918839882200645667)) (node (node (lf 105564794618024) (lf 1062934734143586324) (lf 105564794618024) (lf 105564794618024)) (lf 1810643) (lf 3473693) (lf 8264925057125391384604))) (node (node (node (lf 2617319431) (lf 7527046293573482151976) (lf 2617319431) (lf 2617319431)) (node (lf 12685058205) (lf 1130537661385048152) (lf 12685058205) (lf 12685058205)) (lf 7315693637) (lf 3375485)) (node (node (lf 729111) (lf 7896017207143898185774) (lf 729111) (lf 729111)) (node (lf 44535120453701) (lf 140748628738060) (lf 44535120453701) (lf 44535120453701)) (lf 1067481769849749676) (lf 810742501865848876)) (node (node (lf 2751782949) (lf 9371954901322555981888) (lf 2751782949) (lf 2751782949)) (node (lf 14564237461) (lf 1153051258119880742) (lf 14564237461) (lf 14564237461)) (lf 2056435) (lf 1008916274136809539)) (node (node (lf 134702322458773) (lf 1130537656955863062) (lf 134702322458773) (lf 134702322458773)) (lf 6510321693) (lf 3227943) (lf 7896071240443822080028))) (node (node (node (lf 42333143932939) (lf 8265006128515753967656) (lf 42333143932939) (lf 42333143932939)) (node (lf 17114341567) (lf 1130538762373087342) (lf 17114341567) (lf 17114341567)) (lf 1892455) (lf 756690503801831452)) (node (node (lf 10551960982613777399822) (lf 9371846805035894243374) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 57730333810761) (lf 738671708118220820) (lf 57730333810761) (lf 57730333810761)) (lf 202317522370640) (lf 864786790262095907)) (node (node (lf 11611234443) (lf 137999849668616) (lf 11611234443) (lf 11611234443)) (node (lf 103367511432038939215151126) (lf 1044943972181082182) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 9445881521099197104318) (lf 6346391615862070296604)) (node (node (lf 135801968320663) (lf 1130512369261789222) (lf 135801968320663) (lf 135801968320663)) (lf 15101321431) (lf 3522881) (lf 7379454321087469649950))) (node (node (node (lf 29139004465171) (lf 8264925065921484406828) (lf 29139004465171) (lf 29139004465171)) (node (lf 565315) (lf 90165322481672) (lf 565315) (lf 565315)) (lf 16040911015) (lf 1144000075715338268)) (node (node (lf 1368227) (lf 7527172400960118521908) (lf 1368227) (lf 1368227)) (node (lf 1925323) (lf 1153040261929697302) (lf 1925323) (lf 1925323)) (lf 2023543) (lf 1008913530995081268)) (node (node (lf 25841409253391) (lf 138004279394316) (lf 25841409253391) (lf 25841409253391)) (node (lf 15101272279) (lf 8707908156658962727000) (lf 15101272279) (lf 15101272279)) (lf 3514795) (lf 8264898035527627112476)) (node (node (lf 516157) (lf 1130531062973005892) (lf 516157) (lf 516157)) (lf 15101321433) (lf 3490139) (lf 7379481342685233922078))))))
set_option maxRecDepth 524288 in
private def p20523 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xaa62318281188e0aa22f2c33106d104a623280f70bca04a2585c3a106492ba623085e517f52b7e1308ba48bdb051c2f64acd86a602d253fc2f9062d187e0a38c170bcb302c247437181fe077c5e5434386e229fc0a883428bc70f941b645c385f20c7a1a1ca7f06e20d0c16e8b1305ca2c6419f8c6b14fd162e1408c428687162c58c80c514fd0cee1a1833a8b1729fc2c58c4f14fe2b341b885e3163e11842c58c690bca12145858c170b862c842ea861f091e10e42978b1c8bcb162c02885e3163e0a2453f82bb01820ba456f8b13004e17922f1ca7f0bc62b3601d8acc8bc7162c2408a7f06e2030405e8adf15d201445f3807705d202d458981cd03be09fc21d8027161603dc23285e302512c5e07b81288bdb03dc2328c648b172c5c53f80410bda17542c6858b00ad04ee02780ff03be04ea2f6c5ed06e231be23182aa98db0f1c2044c4386ae0ab255dc439185518e62318c428bcb0dc423082e9162609fc15e86390bca180c30e8aba979f09fc0138bce983f307c2c64be189a22f8210ac05104292f9e144805106ce0aea1a8c145007e0d42193c3d517cd0c8e19183a9064d165631d85948c63170c27885d50c6131ae0608ade8b9f19342e7820886370f2c18d4c6995d202f453f4c63892e10ca628c23d03912ef61f084088c73318c628437186e229fa1cfc0ff17790d462378c1709ca140c31c85c2869b0d341cf835088db01342364c67875e0ea41b4440f881e102c632c1d30251318e19f834118c62c4a236c46d189a305a61dc2f90649305e07b8c16842b11dc14482ed1875076614081d9042a314c626cc4d0bd531761f283b88bc716f431e85e301823172149c27f0525318e2218b1c8a0b14142194b1b808211b21b8c37116353186175849a8c73175431c413981fe04e262fc5030c5618ce31d863286e30dc42998b2098bb314456f4c5b81ee00fc60bc46f182d316613f80270525315e2ce85a6981b30342f14c55804e30fa627c363189d314e07b84710251314619f8293162511b6140846d06aa0ab25eec18917b9313e05e8ae8989b180c2e04c4b87520c4a214c42909a5312621b848e988f31042474c45891e310e1558c41980a186261fc27f08860a4a1b8c0c516310dbe1b783a706e130f6198836c97f707640e54abb857a0ba4247843b1625162e012802315750856236835b055907a6301858a83cf079c10a81e88c6b03d45fd41cb81ee072a2dfc5bf0b2f18d42cb4c3b86c60aea61cc00d001602ba61bc00b0161072e23280490251071e0e5820d038d30d606483d504b215445cb80dc978b0f941578368977b014c5de40b784d22f12059c0b7002602ca5efc50f17bd30ce12583d717d5130e17c8320898301dc04a441d898610742604c3187920c6a617c171185b19142e4c6290b9130ae231848e9853116c090433b86760ee2613c26103c1309603b80b0973f106c20e84d296e32dc45b684d516dd06165cf8184983f175430f45c7983e171a611c4530c95042e07a802b02d6042a610c0910389190610486410c7d307e321864e8277120c09d4c1d8caa174e10485e10ba5306e19984ea983304040af80208aab155426945e9808217a260bc1d50251305600a84328c5f11c4155c2810555155e0c5855709a516d62da86210c5d304e07f847f086530462dd8584981f0f841904c0d8c7a161a605c5bb0c3117a614082ab00ae17a431d858498130b8c164896289d310cc29f84e90771190632685ce8af319042bc860707ed301e1168546852309fc1484c058c7617a2601c3a5076e0c52600c1d510a52ffe07a810a97fb09fc21d82d5052116ce2c985b297f706cc21e802f02192fe621d82d9091d2fde1f7826b0abd2fae5f583f697eb0f2c14b831497e714f41f3851b0ab92fc60648251013a03725eac24917a92fbe11b84b50a952fb61fc8beb84e2183430785dc8c4b0f04256862497d3097c2af45718af616a22b7c0090ae215ba5f3c3f917cb154c5f1cb950c092f86134856097bf09942ad4bdd81fe11e40aa813697b70f2c18b4bd989f614da5ebc1a303c52f5611682708ac314f42b04bd387960ee25e8c45b006e0a922dcc6030bc916c631e85b08aef15dc2dc405d81a201725e7cbb30525169617c8314811f023c2d245838b4a160c30283f8979b14f409d847f090615825e5c4830271023e32686048117023c045802097930f2c1a44bc78bf20fe25e2c53d07d613442af4bc381fe121409d4bc187920c522c9c6350b252efe31e85e2977b121409c4bbb8b3a181a5dcc6430b8d17e65cd86068bef183c2fc457b8af617da5dbc5e50c0616da5dac49905ed156e29e855a9767178c31e861a8c97127425e46238c46137a313c57f0c8d188e325864d0c4515f62be8626974f08d45d34bb1972a18fa5d7c1eb043a06325d6c1010206089a5d5c5d90b3b190c2ce4ba985160a341dc4ba7878a12bc2a54ba583462e8e0ae823d044d2e8606383c501a9184e5cd85d88bbf0f142a445bb8c7616ea2c0c5810bbd15b62b6861308312e7e2a986510b9b18a42e645cb8c9a172a5cec3310695189626f854b0c4a2e6e3218640973319342d24b978ca616ae30785aa972b19343254b9384e21686325864d0bad15fe2bf85a0894b031c1df822b01a90ff606483d7049603721fdc3fd07260fea111c4a504460ee25c8c2ff063d) (ReplayFast.packedGroup 6 0x11243254cd1885a12f22d9c5b300d506fe01981be999f149c4bc4ccd80820ab2424c461091d16e60ea88488b6f16e42db43b3874a0ecc1a44ccb8522303402b4cb787ae32da2dcc5b9052917a623185e89993019c06b4cc787d21454056836c8943150425083b8998b0efc5834cc38126330627d834c997f029c0558020997b0f5406383bf0ae506fe0df812099770f4c1ea893c99730ebc1d4836c996f037c0b9c08f07ed05be0b9820102dd32d619883e5055e0e045e2836b186b13fc04b8c3499670f541eb882899632d2c55182c516bd32be16b82d515612d565a68a9705c62d52090c459024132b628683e70ab92fbe2868ba496b30eec5ac8bee8b4316842a84cab890604d2654c15b0962019c0b84ca7964218340f14ca5898e328e12c83dd0aa506be0d785ce994313143124c9f88aa04725b4c3c5095e32242a5442980f62da2211c4230851326e1e0854a97870fac5e14133809e04ca64cc4550235323e287855c9913056c31f86450b9617242be818302da050c26e4c8796420c8a642c15b02e131d61e08bee98df13142a94c61860201722fbc24d0aa10d7e2fb835e987f043c0e04c2d898e154a5dbc1a303892e3e27f809703cd2e2e309854a8bab0d2c1d78316861f17541874b8988fe04d25c3c239078a129c2a54b79821e070a5b4c4ed0389188e263862296b3191c2f983f28c47188c2a94b57895e2e9c59ecc2d02d917362e6818296572e5c06f4b0781060352575c331068d0c461cc831095cb17443294ad78a0215422fbc5f70ca517562ea8646950f116408d4a75812e13fc0f24a73889e046a025c11b0232106c0058136807b00f453a804d009629ca53ac03d150e012453a403d807a00fc0208aea958f11346304ab3889611345ab45918062325c5db8c3e824f11c409341d9970e0762149c46517f107660ec8b8f15662b5c01d8b6916b2009c02b85870b22034c563805900d20c1c5bc41d9971e2acc56b803b16d22d6401380570b0e2efc64781d9006632620eccb8f15662b5c01d8b6916b2009c02b8587177e323c0ec8b8316560a4c0df8443171507665c78ab315ae00ec5b48b59004e015c2c285bb0b0e2efc6478ae5167a130458381d905252da65b48c8e970f2b9459e814515652e0e2238c74823f00cc22c81bf023d2da619f8b8295cb2b945c4818908fe04f45b4813695cb2e245728b8717ba2da60278c85160d2b9656b8ab315ca326c559803b16d22cac012805696d32e240c4847f1566054c09b804f19112b965c4818908fe2acc56b803b0b0a30145728b2b02a62da2572cab3004a161c2d88c97171618d45728341190d2da609b805316d20b446374c95804600ec02b4b83992a2e0a64ec02300ad2e3e5c78b871566326e1718b7897132e245c78b8709b22de264ccb2b088e0a4a64bc1b5192d322e23580231915325e222810c971f2e3c64ac0c51565324e2238aba88d311a401185e8971f2e3c5c14c9183460792647cae501822aca646c1d310a5322e0c080571822049a644c0bd160d321e0628b82990b02f4559458f85d60a922b5c56b0b1e01aa641c04903a62c5a5c7c533171d32060d1826103c931fe227811c98bb0cc462e4c7d879629fa63dc45b023d31e622d811c98ef0f9461d4c7580620a4a639c26303c9162e025858a98e30fdc2b9860698d7068c0e043a7874e0ebc1924c69875a0edc1904c4588c610ec6224c6587da0382629c09509f60d1a627c0db189b0fc40794c47860a2ff2621c265044d30a62ce84a48bdb01242f64c1b8bf6166a574c43b15d1302e30c8c050c5d2fee21d812897ef0be45fa4bf38872123a5f4cbe9105a027448d4be98142027c40b407387da098c0704009801201ca092c5bb0249165e0e986368013165c0044be786920ebc18a4bcd88a629fa4e6c3ef01c1272e4e589cd07712ebe1308bae95770c1c148464d8a620d3a321cbbf052518f65cc80dc8c7711f415d46378c5e31345f0462983e623c2155c2ab18822aea310c4970a5614c427584328c3f0e9c1d783208c2f2e6c5d345bf80e616fc0934615831211fc09b4601873a1802307c3e10985183624282ba8c0711dc15d460187420c822f0c4650c3d103e07f8bcc84471504111435183aa0d420ecc049081d042602681d881ab031c06a40df8192037a07ac0f50211043607a810c81af031c06b429584fe0a5206ec0c901b9049607b8124855b0a04156412781ee049a2d6c5e10b59168e2f085a28ba3183c2e845f38c1e18322eac60f0be516362ea858c8aeb180c2ba45eb8c0617aa2f8c6290be115ce32185728413190c10445fb8c9a17ea2ffc6210c6d164631e85908ad718ec2b544198c2e10622fec61508310e6e300839a8bf717ec1cd45d18bfe0e6a2b9c5fd073508262e88208801315cc004456b8ad600222bac57500112f860268c5296370b3c58d4bd181fa30a25e5c53f1835042e220810a8c5f01343174635829a18d25e1c53d17d113ae29f84ea82cb04040b2455d8a7a15722afc53d0abd04de07f8136826b03fc09a40d981960362090c0fd0241047e07e811e823703f408d411d81fa0472099c0ff02650aee14482ba823303f408c40e1819a03822efc2390bbd0a9614382a486e3013c1b84ba587d62f82590c48117cd2c7e1328bf2963b14f45fb4b1980a62f0a589c28717a1085e10e821703c5)) (q (ReplayFast.packedGroup 6 0x14405a4bcd83462f32690c13702e1192e22a864a9a3f129c63e4d1d849a09c264dc24f1935346e1c18b9c9a33143c0f246138c2609c268bc3ed18752a262bf86529077095412b883a94fb29f40a68a889a2b167c2e4816e9a0304146804d1388fe134a66cc4ff012e3362688c2391741343e27681c285630ac419141a7866e141c27a81a69a1b13440c64b9784b20f745cb8ca297bb08e45ee458984720f142c44d0b972a275a684c4fb0385341e1578d0587ca0c7a0a1c1431519340e26283229a0301ec0e041bb8376089a67fca8d02962c4267ec0bd155932ae0d1850f03c52e2629681588ab72e24655855a8b7f143c2df4cfb87b2296a5d1c267174533e628a80ad03c92f1e1e68bc699ef0f745f84cf587820c2c2a54cf387060cc44dc4cf1879e29fa677c61f06d5050e542814315612f765d085df00f62f722eac3cb0ba933b60fe81f310ad16d62da84f0881f0fbc135840e99d708b42a44ce98a361582673c4ff13d1339627d81c699c713ec0e24ce187d630ea66dc2af064533664f48b97972e037253ac9e914ea037227cc5d904e1069608181a482bb13440ae41618a8205841134117847a045c27c81c299af131463b4ccf8a1e0872664c4af02b605b264fcc8b1741326e0d085ce99270f1411c80d50c4e177a09bc5c90b3d0236027813681130224046802099172eac1384c7f838e283c1a64c798492092c4024927893231fa40ec38906dd103e207804f01c108761f5855c841f087410781c289d7249c04f881c834f069c275411d83860714019811c8dab1b4436a843298e712bc4564c5587820f143e7415d84d230440ae89d1031e0dc40c641a5834a0082622c3cb052e0c4e189834681b30f3c06c4bdd89da072228cc51917b930b61248247119930861e08748982b2d5c0e44c1187de09ac2b04bdd8a2e10ca5bcc4ed071e2de25e8c50f17492f3e2ef807b09da0d3222ec29b08b92f3613182268147028c1ed80dc86270ebc1894bc7812203625c1c4ad19352de614b834c93e708fc4f94b57843a05ea289c5090a2610ca583c1a318e52b5e1f2832486df0abc1b7462384ae188a563c23916ad11be161846e88d701142354abb808a322a1d9c2d907652ace1618c4493e713ec4f94a5b84ae30b24dcc3cd1371262e17c898a94af10e44244a5384622c1a149c1470525291611e8b78947700ac6494a37846a27da4f4c3dd13d1275e12989d694670f8461d458f8472163a514c3c914fd049e0268126944711dc5634a1585b631524e8c3ed13a1283e01b8c788c1b014c3064a0b806e2f42500c25917322e541ee89e901ba13fc04b836c93f70eec19683f893ef0f0c66449f3834630824f4c2590aa110a611c83c50b3a2e6c06a84290bbd27960958c2693af0f6456b49d587c609942ae49d184ce03824e6c3d507ed26e6048899f89f60d2a4c5cbcd0629260604e83fc92df0f4c1df83f692d702b40394967879210224aec3db013e03724acc3f70c872f8c2a8462f849a188a2dfc3ef04d615722c7c3c501ad162606b85a30c92152a2c1c37f0811142e2c180de8a0b142c282456f84d62732237c43b179e30aa205cbbf17050ede1e582f918b90ece0a38bfa875b0a5c17b43298062190a175c1d30251085610a8a0f14160b4c4f94215842a27ec16389f6842b0b0415f8a22842300c42238bfe802f005c60a411b978e152a005c0f7042208541d6813d05d6046c194800b0296275a175c4790c2a062400b804f19b204d2005c2eb00162f740628a3a875b0eb426283b706490ca610a832912aa013c5ee83b7075a0c92194c13d042a11e41db83ad07660e7c09a818906510ece04b8219043e333c0f24215827a08542c7803305d5085609e82150b1e0bb601b82ea842b046c1d9421181ee0844237856f12d5084608d813d05d600cc10889510186259a108c151018a28ca08dc13d0422087c176845505d605e4019811b038a14c410a858912d6051c4ae4215876e0bb409e82eb00160eb410a42ed827a0edc1d6858f081615bc176896a881704f42c783b7075a11bc176c40b05da0c822c7c58f12b204fc4ae458f829605144e2446f82a211ba2c4c151028a27922b7c14d02a22562237c96b02962742205c47919ad0bae0bc8c9e80d301a42c9858881ef28a407b8980842b185419240f781ee262a0e5c14100ad03de4b783b7075a0c9407b80230396085409e815302aa32544ea8a450b0e2efc2d88c93192e18d45008a57068a267a10ac615009e336a07bc9e9028a27a401d805908d6294c0e58c95182203da0e5c3b7074a0c5c15e82cb05c60b5c1708a15148a280451b844d0b1e002c1c1863a81ef016401d89e908d6294c10a89b901ee008c1db83a5062e086410f8c950b0e16145df85b1180a18bc50a847d03a62c5c0e58411148a15bc03a899f03c20bac4ea8157158e21541838a0085d70edc1d283171926325c5008ab3006a163a10ac9e9004600ec6708215192a161c2c28bbf180a18bc50a82eb0b762c5c0e685be85d7102c232846f148a296c59082eb1576280210ac2cb05c60b8450a8a45042a28da2dfc585180a033c066862f142a0144057446b830211ac2df4ce1828a27a266fc3dd01bd33761e282390a9511a6165846899b702f44dc4cd9893a086410f8449182614240f24cd78892126a66ac50d06d133462108cd099a7) (q (ReplayFast.packedGroup 6 0xce019834c841b2d341608b6083ef2d4c15f8b7483e31134295852703ee2d4c293852b03ee2ab4293852b092a07c46dd81f783ee07c42268449089e10d4293820d156a0b6c5ad420d818a12bc2568a85152e084401885b683ef07c424b844d089e125423a852b0a4e36f459282db05822e345428515027e33fc54f8053027107c618984970892113c24a85230a56149c106837116d607dc42581f111d907de5b585270a56148c24a844f0892125c189820d06e207dc0f6885296d7149c2958523092a113c2248497062608341b884ff0a2a143c5b58dbf03ee21a26dfc4ff0a4e148c24a844f0892125c2958313041a0dc428a850f16d636fc0fb88649b7f149c2958523092a113c2248497062608341b884ff0b412dae48285a112010dc647a81fb10b108366e4820d122207d442c420d90b214540d1892f022e070c44c820d095e2e145b58dbf06ae0dc45844dc983e607f427f88530a2a143c43285a110d1327e1168c9e9917322c25245a1849a0f642d08d1c9b8b16746884d4d87aa35342fb420d84160834590860d03c1370e1e383469b8301ec1a64be387ae0fe45f189e89b7b370c54b4b8d971a312e09f8a84971b33fc54b860d05822a7a1d0c3af07420d1a587c37d16dd2bae5758a83027e2a2a575c14b028a2c3a189c527089e11241898dbd0a4e14ac6e08523092a11242268aeb1719190e1ea864295d712bc0cd8c4b1b8a229c1bc8aeb1149371e1e583469b8b0df41bd8aeb1161370e0a58b149b832e3424a8dc101e212bc2568dc303360df44514dc3833631ca6e0c3130892113c2938dbc9b7f2cb409f8b3e9b7b2ad40a58b2c873f183428a839e971b0c4c227852b0a4e2c96592814b15590c4e293852b0a4612542278449089a125c5c683cb062536ee16280bd16ce2c8457f4b8d81e236ec2568b85095a2e345968b5b0b220b045b58b21017e2c226ddc86310da0df45c284af033620fa625c3c918961022575c3cb15d536e604e825102e52e761e3837f1739305611e810f182935463038b9b1aa2337262bcd1118ae03726dbca5318ae25726dac22d095e2e2c6954db38afa182a60ec15b183a296a6c6cd8d064531561de8c54998b08c466246218926188208dc3bd0235329e0288ca68357033c0d54db196422f625f2c3d517ca0fda6d7c3631b2536b61268249048e233a6d5ca9305aa2a9a544ca89094936a663a87889b4f20544eb88289b4b2f544034da387aa0f5c1e988389b430eac1904d9f867a07126cec62718e9366e125895c9b33013c6124d9787560ed41924d9587ca0daa6c9c0510575364604783f89b1f12142194d8d95ae0aea6c5c3af07420d2a6a6cd4d0ca5190e32183f89b130f541268bec9b0f0e3c17a4d85849a0c9a5e3c23f178d360e16e8b48979b03345e64d818456035a68ec22d1a3935fe1be88209afb112c22781c292b3093430941a587aa2562044c23f034a07140e180fd011135ee12a81729af30a9400784329aef028c3934d75849609c26b9c44d068d310e2ce8a36961b2d745b682d11541145e13285170351023e04780dc82e70f5c0b980dc950314f40d18c4294fb2a040a8814714f92a06540813f029629f2540cb0d028a2a026b8c3bd19d535362f983f88c2708b43098cea9a2b095412888c489ef0f5c125850a89e713cc27b4bab946e2eac69545c58b8a32124fbc0670962345451b413780ce12c409b4837833a27dc41b4d3984aa25724fbcccf13ed2e8669c865093ef03ac0ce89f7121e213c3d580e7102209640cd8197111623045b4c4c7046a2da24fbc19d033607ec3bf82311082020c5d045c593ee17125d8ca5b17622e0a5d0cba10c4e2e9a478cbb10a95215e1e28d4d174d20de478885689d720dc2754d6f818e03243b74d6d8c7e2e9a06cc24101b135ae28a80b09ad30f945004d67815a2742314c1f90c513366116854a89d3120427449e584c204ac12c83dd13ca33640f14397872e152a639c4ad18e506e60dc8ba088ab115425d4d658726035228cc26507d6146426485609abb14346ae4d638a1e158228cc3eb086614642668560835306a40f14b0b873a2c2a0d5c53f0356089a1d6c499071e0eb26b0c2af05e9355e5d085df00f6355a6afc233170535761c18c3c836318fc2cd8231174206c42ef418d972a328c262818c82d305a460e4ce984ca33a26adc477086527de5ca8a5a826f321409b89f6975f04ac5d74d5984ca143c2b2855c9aaf13b468d4ccf84ca333a10ec2650a1e159410e4d5583522f2e2798bca9aa7135c2a54d51894e0c6a5e4cbc9075e2fd26a7c3c514a506e60dc85de814709440514857909e07bc42b4c7b8b3a035201bc03718f523c60fa81fb11e13536323857f14a513de27b84329a9710f40864d49838a00cc0e14d4787ba096406e4cdf84b2337a1a7c3cb06320ebc1a74ced99da245c0fa885e9a8b031455a4d4387de350617c84d1064934fe1578cef87ca33ba41bc0a1013a20da69ec38106622f2614b8bc89a77114425e416382c6318269cc57d09b92cae651825907ba2caa69bc455097934d626584cf086534ce19883811a630f2c14b8346814b02a405280209a5f09ac1f785611a5b15bc1b3832286730ce41dc4d2b845209c267cc26319f129d61ee825917322e5453a4c8f84ca323a694c1c108b20712693c26303c5349617f83249a47) (ReplayFast.packedGroup 6 0x338a1b5c36b063211964b684651425106e5a98963058625821b5c319063f30244b282d114190c6618f831902520af41b589ff037f2c4c01e83b507460bb418b406b807a084c01b8221037d0016315862d0ada164c002806a86d70c6417189f901fa116c17482a708350c7e18c896116ce11f44b9812912da13644b2431986320c7c094c0fd089e04a21b0c53f0a7a12041b5431f92da0b5c513431985ba0d82174c5410a7e0a246c741e986ca06da0efcc13063d06fe19f8d9e82a70cfc21c403d82a600f20dbc53f0a7a120c0ef851e8223259416f8968809b2ecc224403d8436088401e804d036e055c4f385b703c607a45098111037e0ed41d1817905d20c5c58942e985d210e2088c2890b6e29340ea8541076a14fc1d1853d01fa27fc0df811102f2063c2198a47063225fc23e830d119229242638924837f0aac03b81bf0a6e0d8c69141e982ae01340db89e70b6e293409e8c5b0b820a9c0f4803f12fe008c23645b7818a28d42948a5088db284c09e8057164a0b3c0608b75146911961658a268873031451a42ab81822672149cbed144106de02680fd12da113c2498b6712c204a40db89770a4e25ea0dbc96312be04f40ea863712c60afc4b241298a8214fc1448d5a809b00f40db812912be25840268045129d0136026896308ca04f429f853d052618642dd8c17162e25dc0e68b6a852701344b180510876119409e829312d20d8c15589770bc20af42f6863b12e50aae59082bd091d013621d8465027a013416185e112ee0aac5f989750a4225ea155c2c3009a18e2094c1b7027a04a40208ab305a2118c15582d1008218e2094c1b7007a04f407e843913ba00fc0948c5b0b76186423682e313f111b623282ab989216dc501412993ea14fc29e8a0505560d9c2408b21086a147c15e81cd025110e609e843b05ba10e45df861b089216dc4f584db13c110e621d82dd18b10aae2a083b5044a0eac1d18a0513ea0a2427441b7936606dc155846d027a255c318861d0872254e0628a3e8c3b0b44224861d018a07a464a898888db0d1423646318c6210e44c24631827a26cc0db82ab12ae0b44605844888db0314060899a855726cc0db82d1008204f423682ab067a27ba155cb6708be0aaa236c1b713660cf45b3845f027a0cfc168846d01822692236cc0b17e506de4d9895f08da0cf40268b67027a25d421c833f12a606dc4d18977182e1394318446d96ce04f44b482cd08da25dc4d1c47b134526ce5b3841b12c611f44d1c5ed12e52686244853692af03144f14437818a290220dcb67051e16dc24389df142e00fc21b84d5143211ec50e85e105ca106c19f80c11331121e5b3845b050e15041da822507560e8c07e84e908fa121c52f84d503b1121e5b3847d051e121c52a89ed086e00fc2f082e508360cfc06089a2890f13540628a39067e03044d04109861a0a4201ec157007a04245c6803d090e16dc08484d50b2d121e01e8109027a121a2cbc0bd1375121e24385b708c200fc60b85bb0c3202f44de89bb1892136c16e82d10b2e26ca2dbc5410b6d165e23e8b6713f1106e50889fd147a11f45b3410982ae04f44b6895f12ae106c2f6897308fa258c0848597059a25a22f6c54109aa25c42dbc1791a6d106e09e8b6712c22ba41b0c2d512c900f60ab82210436078409e853f0a7a00f420d896d12be255c4bb84650bda12042dd8b670a3e18644b0836117f225a220dc4870b6e120420d45b7807e0a242a0853f0a7a03f45b38433086a11642db8b8d17f6147c1b08a1497f70bac4e04a1588ca00fc175848f136226fc4da8a150c352e3605e89b6942b2efc50a45b78a7e14f42db8a4d13fe147c16d8361146916de29f853d05ca0b7450289fd06d70d8428f403d82ae088410d81e1027a0dac5b3803d164a2f4c2db8b5385a20b744fa45b78b2e258a01ec03d0b6e2d4c4b6895f12c2074c5fd4b53817a16de29f853d136e27044d989b116a6147c1a982ad188216da1b5c36b12be121e05e89ae86d70dac23d8977083702f44e0436b88be00f40ab82210436078409e848706d6074c4ab89b713660b4431c8b8c86d7117c0ab813d07560ec458b85c10bd6106c1a9836b19fa26cc05e896299fb0ab42cb82d1136e2c9405c8b75867e26722cbc96d12ae0b0c05c8961067e254a20dc13d08be2c5c2dd86190836055c2a08b75171a165c0c784bd017a25b44b984d512e12dd622f813d14262dd45f98a210a42286a5bac96305ca2dd45084597827a117c58b85bb0c32055c2cb8b8d92ae26dc1688bf3138614844df4597971a0af42cb4b8d99fa2e3405e8972971b14f42638929171a247a67ec8c711962e361ab8cfd0a522e3451a4cfd94a20b444bd4bed94120b144bd4bd397a625a450882c513f92f4e5e98961059e27d25e9c2c105b6258a235c05908d52e361648a2496eb14a45104b6b89020d9c28f4b678a8214fc07e828708b610ca5a9c46308ca277a592ca1313fe0b144b64aad865a12b408d45b788760b0c615444988ca123a1b8c4c7064d0d3612583d717d90c4e11b84af0235084617c8bd2841b14ac293820d0a4e14ac15e8b21042202fc67e421195ee2bfc1708a7a841b0844189820d16cd0c4e16782e116c108465568aa5058e2a7a0fbc1f7042108361658b7483ef07dc15382c7041908465a38b6705a608320e5c0250395)))) (q (q (ReplayFast.packedGroup 6 0x1cd43a986a30eb20ff4196835b16f90a1e20d8b24826f0934349406b846a04da008c06b098a0a2414381bf087e004414687450e6a0bbc24c81fd0d790a3630a8295083e0b040358289051a328c12c86530b56037404b8d9508b2257439d4615852a107c16081bf0d461a4c12685530bdb195400fc5811a3900461448287051a03ac3008349003e0044143828d18a5179e0608ada8bc313ec6e045b7845a2e0a21dc3bf087516d61de8db8837f0fac0df4597877e08ac1a64593845a16361e98aac8aef0ef41168c3288b72c742948c10889f0de404f81728893310c303444384d632b2094c1290cb510ee1fa842f977633120f3c0b103cd107e094867b01d61cbc0fc86ff0e5e04a433d81f313e61c52201c15b158d100611d84fb176d0ffe11d8bb6861b068c1328d1885ab2d341868ac2858b2eec1fd42c384ae2f92160c3d107aa0f5c1e98448857f099465542a782521a0214ac3e1037d08561ef840883ef16d464b406b80d60a2414381f715262a6c15f8aa083ef0a2414381f705960b5c5a141f785120a1c5a482c516b907a61eb82511b2104a609481e9052a0a24145828d03ee116c20383ff08060afc50f8a21077107de1448287054e08540fb42a785120a1c5e941f785120a1c15381f6852b0a241458287051a0a540fb840508022f4c10a83b8852b0a1c20383ff080628245038ba883d304a40f4806b80d60a2414382c083d304a414482c303d20b5c15f82d50b2e0b0c09481e9057e0b5c1448a9a83d30b0c0f48295047210ec20f85a30c922e0a20fc43b03d210ac212841f085e28dc0cc86d4852b04f414383fb0c0e16745cd844f1a22163c2ef8cdd0052110c253831b052a179c2bb810b0686353c37b810f007a1b2a161c28705862d341448b41169204a454882d10a662d2a161c12905120a1c161858d168a0b8c547458d85860a1c1448b430a662d1a161c129050e0b2c54b812905920b2c1438a95025214cc1658287152507a60948289050e07a416182c185822a3c1638a9085830b4c1608a9885870a24143859315422a445528a99058616322c9c2890b260afc16a8a9b0b2f2a7c2998a9c8b270a241438a9715262a3c1648533152907a60948289050e164c0f4860700d60fec16b82cb05c62d1c5a18533168901ae16d806a83d304a41438b9b03d23374253831b00aa1ad22c9c12900aa1ae20f4c12905120a1c0f4844f00d62d345a082d1169216362998cb085270a4c6884511834608f461f44db9b3a28da243c3c5061e337222dc40707fe100c5178a31175104a6094838f08b512062d3823b08e7068c214446989da324a22dc12908b30a2414382f0889f16745cd858f061a3372224c289051a1a6c66a86a2887f0a2414583ed064110ee084874c85e715fc176c0c31a210a9e2008405175107a611c859d173633d42c7412983d21d0409483c505120a3415382ed07f20f441e983d50e7633543a242ed82520a1c303859d17362f3c68842a783d21d04084832d0e6d0a4e3138cdc83d304a4143828d078e07a41a4829189da01ec64941e9850e0a346e1412985220dd4094873703d208e4215841f097612b45568b8301ee1d0431f86470afe28dc36282a70e8a100c14942a7972a33ec0c986e2852714f41f18ba885230dd4094873703d208e439d837f155a1d020f4c3d1037f0a241458320825304a41e88289098504a61e2828702520f243a08d5107ed04a6145828706290426145828707960c52035c289050e0b841678b4080af00ec1718056809b0304570403d846e12bc1de854a805b00b40358a25018a259201bc51106d100b60268037005a116c01e80fd05da285c4b8812905d2121c523404d806e00b45b3803d054e06fc17689711306013452a846909020514523847913d501362398d86806f00dc3168108806f01ac0168b67037e135c02682f508fa00da026c473009901ae035802c806f136c26b8a48805b00f4179802d00a61872016c1e905e604a42f0802d006e0a4c4ff89e7004e10fc182803f0522179c2c6814500ad0a4e2f681e98c5600b40f48a03060e260a0f4c29303d2164c50141e985e604a4149844f0bc2009c1798129005a16dc17b829317fa2efc30d85930876185401b81e9089227aa0f4c61505e6178401b80fd05d2116452c8a5703b207a42cb461582a217822dbc2f3025217841498037007a0ed44318593148e05244f5848500a618546c6444f8b26291a179c2930b6e0bcc2c98a1685e716dc4fa844f142600b42f082f3052600dc01e830502a2218a227c5b713ea00b414980370a8214fc07e844f0c56285c18284d7143211cc2198737144214cc17845e18bc218b609484548c570a4c2c945e1852617842c989708c3b18546cb45ed89b600b22f0c02d0213136c4b6404d818a28f2016c541052604242db8a0d0252289c2f685b7141a04a451389f9087600dc2a0853d08fa1784269818912fa2784026802c8bdb135451645e182a225922dbc2a708ab0ed46d0410988aa28aa016c02d0211164e2a084548adb150429e81891a2512060a8897086d709f42b4433f87620e8c1a34319828a316a149c3b507460c5201bc319006e2f4c1b58533052500de01b8319067e11b62368963141a0b84508446d88da2594163896888db0b2c1678a24806f0dac18c803d07460ec423680370c9a2f4a236c2130442) (q (ReplayFast.packedGroup 6 0xd54154405383662662000c011002e054c01880ff0912150429f800108a610cc24185368003005c21e8153004a04442448053142e29642318c2b036a186c30c85b1180a14dc086858b000226ec1568353036d014e00b843d0222014c0988c2b0c3616c408581b51309014e00b843d02a6044425780f50b62186c2b68c2b09aa2862012c0310222005c01689cf087a05340298a111856186c2d8863513360d1451f8c97004a25a2029c017005a273c0a6894d006204440a980ff0912084c29e822105d2183422984571472070c51f8139120a212c2a185370a2a13fc5908b1911da26d44e8818f04a6073c405888502d227a2018c11102a603fc00b81cb13fa014c17480310c36079459089b5017a25a20f2c02d139e053421e8849148100c601689cf0062053421e8bbf0b6204340f2813880a700b44e7814d087a014c50841e588a228e46238a248397044400b8039039607940f880c512c107c60a68591087a07c450d840b0c3621242908a1c83e3053421e805380a630aa0f2c02d076a0eac1d183b11392272c4ad815108dd072e0e5802d018a256a0e5c017029a04440a980ff0912072c24281e50a6e2c8405f89be83cb00442a084f2839713b42c88537164202fc4d841118222005a0a9c017022200e413e8017091200b40ac81530426088442c81cb1a12212a0e5c017091200b40ac853d02a621a410d822103da214c0f1851509fe168443241818c8e15fc6624153805a05340a389c6827f02fc4d64139836a28fa098c1b51435010625784ad110d005e0208039005a084c1d182210762005c4ad85330262107c29681c312ea06d409c84791ae6126a09cc977005a256c10d822112be078c09f85b882630554098852d12e904c64af802d12b6150429f82130436088427681b5038604c429389768263004427f81d503c61bbc0984017808200e4299802d02a6010401c813902aa005c0c08527086e149c4a982210436078c0168213038603144f181b503aa23b20c0c0410a5a00e200bc46d008200e423b852d027205542a0853f0a4e125c00b860306a6031451f8a4106a2278a09cc533083e14b409c81cb030211b417082d7144627f20c0c3a3076206040f28a23068d060601682210426070c51f814b030107961d883ab06d200b411082130386052c4258865036a298c1aa8a1a839700b40a9c0c5139d04e60168343083e14cc09c844d1446126c236814b0442086c23c81e307620eac1b4853d10d221944298501086d04e62968533067d04c62498c6280ef00b44ec81b3134d010601689d312da052c012804113ce00fc09880770272293460b85bd0b62325c5258a2705c20b5c51a833d13fd04e65908b8c826301044f3802d02b2274c4b6814b043608842158a4d08aa2c844db81e1191901064b68b8d12da01043068363087101064b6804102a60aaa020c96d142601044ff828712fe00b44e9814b144e04b651d8c0d1939049e01f81ca8223044417182e5144901de18f846480a70ca430d403992f604b4528803900a62884590847480a700b44ed843d024d00e601689db025a294421e8053007225ec0a58a6708c204e40988a2105a230ac05e80c10c32270c4d48c0500ee2b346664139825a299c29a8a51005a276c4bd814b13e2056418c842b0b7a0b742d88a090c6a0d144d4412d92f604b40628a42825b04b42958a66825b00440298039005a276c4bd814b004a150411083b10a62299464b85af0b760c644f880ff08f2188409c405380a604b45108131890a25ec05e80c5138636bc521412d8022014c07f85410a7e04b45288479086605540f2412d805a276c21e897b024f0b440a5802518560314060861b148626a42d88c9706822992029c1cd005a276c4bd814b004a086c11089f103c60784590812c807300b44ed897b0296009410d822100720734093805313e20784028812d94422f842de85b1192e03145328a430a4610fc6a58a5080a700e401689db12f6052c01285410a7e04b402981311442005c0f28a5105a217a20f2c02d13b625ec0a582130442112c2268d7d14ca2fb40c0c1b51095049e10d822103c6013c0f2403992f600e402784748073004401c80150a820ed411283ab074627c422c8a67024e2884028836109d2270c52181f10a76115c0e98a5107662822093c9f108e21164533802d13b625ec0a580250a7e14f40628a430a4a299464b85af0b76049c64189c306ca263428f818108f6298222cc9f1007200b44ed897b029600940ea8c170b7a17042d885eb192e29942a780511442116431b454f92f611d605e89c288b325ec58d8bed067a290a21fc02d13b606d40d98a65068226a2215c21b044213fc0f18c00884b0cc41bf834686770cec2d2441f88ea07c424d416f820e05ba20dc00d186d0dc6614860686b7096c64842ef87aa296a162c25706e10a9e04e81e8852b09644ae414f828605040a78b3a851705440a68a848513095c60e401180220a2419141bf8af2152a09bc253064d04a61628cc4821323c46514011837e0424144828b181e107c1de843f00220dd4262828905160c841e883e5052a04dc0758129054e0b0612c8be4826f107c1de83f7026e181427f8b950a9e1cd42bb86a2852b10ac21284d3032e15a2146ccaf16a904de14483f70c0a2e645ca81370ea60a341968b60826f2f946518136851b) (ReplayFast.packedGroup 6 0xdbe6d989fa867f07e421986a884db00ac2d98bfe848b08a4115866083cf111c013417b875e0c741b44123870a0dba00ec20b020203f400e817a815f1ab4341865d0d6e048c359401d885a109c2ab8323015e129c0c9819904ea09141368265067e007435386830d760f742f68a5a803b09d40cc8193015e10b42138557064609b421080ff002a00741fa849b0a4e0abc0f34437898e2e5a1fac0ff01fa29f219fc6e10d5a1a3c39883dd098e296c32886530afa16ac26e848d0e360abc1fa426d885a10841368559064a0be425d4123865a165a057c193033210b4213855704ea082c131826b07da038c074832505f2048c05786e0824703fc05786ad0e121cc43958721065a048c2638b32815f02bc0fe86aa85232e846514215887a0a4411d86c083e30ef422741eb8b3a181c14341e183c20dfc21581e103a60cfc105823d0896074c07e856303e210dc123821503d61c5a225c1d307be03f465681f112ce112a228c4ed0755112e3a784db0dad10de07e81f1086d10fe1248db4887b08f41484103820603f462841e184ee078221cc56307c631b213bc56304ed07860f081d3085603f40f8c3c512b2347427685d903e2071a0f0c1d3067e082c07f8015003a040c0f981e10e2d10de1e28db5086e0a4608180fd03860a440e04437847a1b5a0f0c1e101d202c221ac3310a2a2f12219c23d067d10ae21581f90cc510ae07f810303e60cfc333820b03c60afc27f85150cfa1684339441f8a1a077a205c0ff020609940f1440787ae2fc21b1c0cd06c50fd64ae8726876b0f7c2c143b3877a0fda1d5c07b17390e7e19883830bc50dae1ea855286cb00041db43638a7a09ac5d643198e561a3c18c872086c308dc55643578d821a1436886c7045a0c621aac237095e0cbc08d435182b619021a7c38b17790d2625784ad0d8d0d062a984d707f102d607f8015003a040c0588d27016905a65cd8168863f091c12486dc842b092c126869e83d703fc0818263015a14540f541d5893214da0e9c1d301da03a4078831f003a00540ea80830d120e3410a80b10df2027c0618afe863f074c07480f101da158c0ea80830de21a24381824b078a36d435f831f01722e5a18fc4c703261b6a0e9c0ed01e2074c0eac66303f219aa0e9c0ed01e203a400e800f012a07540fc868f078a34441e3859b1732074c2b18c930e6213b412c8d1b1b6e1c9a0e9c38d042a074c39381cb12ba09643984215878e085213bc3e304bb0f1c1c6840883ab1bc434483c71a22166c5cc8d9b0df211a468d41d39aee1c220e8c3e71ab902be00e833f002a074405780e703de07cc37841d1803a003c19f8095063e03fc080810303a2074c11381ef03e609cc37841d3932e074c4c841d183de0c7c19f81d1068207540e98427086207cc06186f104ba09dc5d683830a7a147c4e0434181fe040408181ef03e602e437889af04ba089a0e8c0b9067e0c7c07f8101020603f40e889af15ce089c0d982450d12198c0618aed071a0d041df86fa83a307bc0e8833f063e1a2433181f301861bc41e2834104ef040408189b5044e09dc57f434187060e3437c844f0df50c7e0078015003a0334065833f012a0c7c057834106921a2404e898f018225521a4c01d002a033418f80af01fe03f41a481b31356074c4e24349932a074c4c74341803a0054066831f015e003c065833f012a199c3778083131e02f44a8431f8432033407f8015003a040c18f433f820603f4684433d8bae0e4c31e43298a362e9218fc1e11ad6078a095c12b17ad0c661eb8aac85d30f9415784c285a30f1c14b8bc107160ebc1a442ad84922eaa155c4b504410aa66778323012e13145cb401986f20fda009c01900260222143c37912dd08962688d2d174908861168b8b04e1086e1578d94842716745cd8d5683e301ec6e241e597320ff20efc331178904b626684c9005d00fe16b812c804f009c16b803f199501a602c80691929073e0e38a0f069d072e28789d4837f127423e802e836f08b46ba415387ba054a0dac63f02d333742538a2882a709645ca8553027f1314519413987be1792047c3d7011e0fd2098c3eb05fe13241924111983e295a008c0111af102260088088821b004427940a58022029207ac0110a31022e0088d3480ef004428240538022144a023c011197d00e6008808a8063004460c402f802210ca010c011004100961de83d5037d000601c80010a7a005e203836a8003000409e803102a6005c24480250a6e0e7c22a4025802203fc2a083b50a7e0eac22b82e903bd0006018815301fe00041748457002e122429b803102a603fc00082e908ae00b41108213038618340128111075614f41d88b21005e212c4828515163227440c7880b110a280431f8c75053e23fa017cb2101fe0ba422b802f017e06d44df402f805a04fa000c011004a00c4088815301fe005c244802d0a820ed429f83ab07460ec400089cb08c600bc0298483086610d46158619180a0ab4023898680a700b429b83450186264a017c02d06a60d541ab89d9036e26b2000c011002e054c018811101fe00b42a0853f04260eac29e8221076210f40008457068a10cc0e0845f0906123c1b4861b0b62014c425890512020434097802f11da14044d340538022005c21e8153022214fc2a080ff0062000422b8433068a120c012807700a6))) (q (ReplayFast.packedGroup 6 0x3740a4c0bf017a29b2043c24b045a17741384007825a032420a80070006104403d80b90ace05242d385a90b5602dc2bd86530782053c0f981f90186021c07a85990c66140c2fb867f0e0a33cc3ab414f85a21c8a096c0c9050a0a0c1e282390bf615cc2cd863f0b4e3444529854917e213b409680b90293351c06e824b0e6504b603d80b91a8e1c141ff8718824f14345e24125821619b208dcd310ce104361e283c10ce1042e2568cdc820712b4243401f850a0a0c00f839a81ff0abc15440fd87c6158c20440f5850a0a0404f835c801f00dc1e680cb055e003a068c03707ca0f34065838306620da45e2800f8572000462e82ff0602003a05bc283050a15ca05ac239023502be1e58c9300f62f9a052c2f9019603641e7833a811717742f985d7172a09341ea83bd06821162044c0e9106101de256846e80e30f842e1400f801e0772035c00f0751016600780d080a7003c0df4047801e04b2022c00f021900fe00780a48077003c07a4039801e022a017c00f00ed009e00780528043003c023401d801e00e200dc00f005d005600780208023095c0c2400f885a108400d801d00d606740cc8195001e12f407f80fd063601c400a87210d8e1b94114824904e2175c2e58027167e0044596402782b612ac26b8183007605ac5428027162900ee55e8a6903ce2b0200ac31b01fa0524236801106160c14560401195b22ad45648b5b008a00fa007c01100d606640ce801d003610b4210800f01fa005425f82a5027201640a4846d06922dec55a8ac901120c2456c803b192a08842c282470492049202cc00f08420054152801d027201ac0cc8195033a1c8436386e5049202ba00acc7d00d60664668401180d6065400e842d084e108400a8431057a000402c801105f2363426983eb09860aec1db8219145e25e42ae82e3041a293a02cc06b0332007400d842d0842016425e831a80b310b421080fd097e01c405a8b5b159e2c54560844102d60c2c02c826c816b03f416b8a8514d2053c18386c680e32b0c1a18ad3169a2dec02c844702d60b54136406b803a006c2138421001e01ac03882a509361ac45aa828d16ee0b7455240718036007403580b50d6603fc15e80b70d6e0cb459a8ac315a62a94093804500b22aec2c385850b621654085807109be0f5c1b740b7803a04e205ac6b301fa0d0c195832d0d6204e435b406b80360074213842101fa0be40358343150a02d415e82e309362ca205acbf50d6101ae00d806b0d6e03c407681e10d5901ae00d806b0d4e10b421080b70cba040c5ea86ad04e609e40cd80b4820717645cd859d174e34440dc85df0d4a01ec35484ed020502de00d80eb19e2038c35684a709061162035c01b003a064c0cb80b70d4a1ab435d8229049a09c42eb85d9173601ac01e86b680d703a40a98682803b01ac00d81d3042a00740c981990d5a1a9c1248c7d094e0904231818c84831ab432e83c5044108560358421085a12f463e41d380d610b4210819b04f609d405ac4bd074629fa035c27d00d6063429e80b5003a090205ac06b031a09a407180b50d8208dc0768318831b03b42b440b580d6038c24180ed06ae02be1d28db480d7006c07e806b015e06340f0822d085615a41348363033e090c1da80b5055a0c7c0e3807b191502be00d8199067e1ab2035c01b00d60664057406b803601ac0c681e10ad209a4156418d8d5a11d40ca847080d70fc41de856906ae09a41da806b0e1e1c84080c2471b6901ae1dd806b048a120c196834d0d0a2eac32b406b80d619aa05ac0ff01fa2e22035c6c100d61b82057c6ad03c202ba044c72b065a1c8200dc48f016a04f407f800f002a03f400d8a7d0a5a02240e9827d0ad214f413481010482067a080c275092502d6247813d085a109c13e8215033e02d4133855701e628cc1a481e10cd611d42c440b5827a123c13e8215033e09a408080b513a1040607981e101fe0404360868f0cd61cc40c68d6c842b123c00e827d093a123c13e8214893b03cc63280b5827a109c21080ff01fa29f424d85330a4e077c05a421582ce07840e982150cd5124e00e819e891f03fc07e848f0926051458844938296123e07e80ff18962a32236c0ff08d9120e124824b0d0d11d6360866b00ce1c82238c6e10d821c840ad8237096a30bc63a42ad885a109c21084310e561b543a486eb055a19da237c3c1044111b659f8b35157e05ac18586c688d308dc63a84b51679053e534816b156905261a18abd06162cb20a1c14f02862c440a48b2884d303fc08082691a1911965ca82ee88c714f4120c0cb04822eb21d2c3bd18410e8e1d183a51759118611e8a8088bf09341104459877a08821b6cb99172a351c5c789e8856f0cc41bf836c83bb04340ee4227941e00ca01bc33107060f9415b803683bb0f3401c8d1a83b707740ed82268013010c02c800884230ccc10844578662331a19ec24b1a560cf46da445590a21e04439887103d707ac662444b83f21f6a1d4c0a513a10bae12b8b6880930124175417b875205ea205c0cd17450ed6287840a869f0f1c1da4139878e0d3a009c37f027100360068012887b096c5eb4425878e10920e5c563039510ce11c8d56837308c40dc42eb828e0baa150c237199103461db8c6901a2033c15c80210542300a10dc3310702086a1fac25f0aca32b21b2ccb506c9) (q (ReplayFast.packedGroup 6 0x27a42628729012e13fc0ee40a580260f4c1ea8756814701cc00983bf018e0a1414183d50735004e00380a50e5a028c3ad8073078a074c3a583cb0456031c10385d70bb2004c1098754840f001c051875b014a347439641d3800e028c3ad80a50e5a093403983c301b506d61988d68814b01cc1e28073000e039c34e80a30eb609641ee80c7050a0a0c05285d10122166c3298097013a294c38986fd19ce0d6a0aec073018e0a1414181d2814b001c051875b014a06d208dc29f008e30ea051c00701461cb408d815d0e96350c376824900e60f14101cd1f0441057608d8073000e080c376815d09b61b4a101c00701461cb403983c50492036a08dc0070d3a028c396824b00e60f1408d82211a3e1d2a0f3c23904e1028e03983c5018e001c142828307ea1d54073869d07b615cc2d3800707ea1d542b28ccf014506d6073869c8237001c39680db895a0882051c0a30e25029606482850506036a039c073000e19e40f38073000e19e45e380a481c30fa401080e0814b07e437e4073814a01cc1ba837d06f219bc33a83310236049c33f411b814a0f5403983790cea0cc41be866f06ea0a141418bc50a2a19a412980870c9e07bc33284fb02360eec2b981f30369077665c8ad6810f0abc2a98551098a13fc04341bf852e06361d08314830b0cc4068800f186a365209cc3790d310296052807306ea04e41be837901c61a8434a841f0d3105ee303860b173615f467584e109da268209cc3bd01920f5c05b85a7027202fc1fe413986ea03ac399837d06f21c7420f872882470a1414180c915ca048a052c0e300e60de4052412384b206fa052c0a50d32048c075872882470f541de8122814b01cc1be80e301d602943488cb50e3902961ea83bd024633cc0c2407380e60634052817b01d60ef407a8139077a0a1414183d518e2080c1fb86071736152410381a5082a104420681f903e6317c278417b831a01cc0038755000e33cc37e81ef03721c4a0a7c51b029e33a20b5c38102f5053e18e8372814b06340398007041a02940a7875507ea1cb20a7c3bd04321ca407a81dc814b001c13f8281029e1d54052874b02d612b4195873f0712049c15783af066e34145a18b6508a6011a052c00701c61a740528241812e0742052c3e70a7a001c19e80a50da50856196816a829f053c10a82198a1a034210ac0e30d310836003875b031a053c07186a0831b08340038679031a196407ac3d701e9083600383bd0cf1053e1eb814e831b039c33680730cea25ac0c6414f81920a0c14283bd18e103d61428283019231c2039c0f5013e053c050809700e5053e07180f501d6028404f86910d1a07e44f9868a81eb03d41e98281050a0d742bd8609076503d60038679000e053c00380f503cf03ac396414f81c61a7209cc0e30d2101ce32c80730cd10156003832d0d39004e142828307b217ea003c01301e2001c076866c800f004c078813900aa004c078872907b6031c003871d06f6027c1e2814e83bb039434c405581e2004c0f3872301da19b408180f100260154399853d03ba016439141dd81e2004c003832b0e390156009800701e21c740f38723065603c400981e70e46001c38e827f050a0a0414180ed01d219b434880c707860f742b985fb0bde166c51b86c303321abc02a848d05cd074e68883c5183506d606380c90cda039c32c414f850a0a040a741539736167468884510bbd04fe1ef82b6803f054c0da40138026007c1c683c701fa1d441e480ed003e03a40038743027e0dec0f08756827f1a84125867f045603d43ab821309f1007e076801301d2007c34b81d30ce1007e00f81dd01da001c0f081d3027d007e07480ed0cb2079c34c83d9018e007a0f3c00703c107760748013000e077434b869506f61a640f0c00100b1077607681dd0026001c00081d300b219c20eec00703a619d41bd866e83a70f741e28122837f02441ac89e883731454068401f878a007a09fc0f50ce9036e1ee85fa802704fc06d830301da004a0b5c27f050605aa07ac3db01ea15c46cd418d83e619a209fc0e9027e03b432c413f800e040c19580e90d29040e13f828302050436256813e8027001c009810d045a001c13f8283031a19bc3388b83095a0cac187418d831a092c0dc84ad019208b41428283037e2f520c6c24b1b6a06e4256818c837f184c2eb85d909da17ec2ce83db01aa0eac3a341b9849608820c6c6e703261b2209fc27f05060cac243401384fe0a0c34a86970cb20cac0814007827e001c0dc80e90d4203b432c80c7078a007c1ec8699055e004c0f9818c83730e2c21c418d8a2a1a320c2c1f90d1505ae11683c102d5060e0d18cf882d712b41878b82815f0a5c05784ed07422fd20a7c0b70bea0d7209fc0f1000e04e60748690825b13b42a584a718890246064828505060e6c2d680dc800f001c09c408798ce341a003c0f10ac6001c1ee83db0eae0abc3998757002607cc28a8718800f159c2b1812d000e021c076867f02460f0404886708247032400f409183fa0eb432f4087825a19b439980c9010e2e6c05b83c101221c8c379823302461ca404f813f172d048e14b842509da151c2538c30810f096409140078ac603241428283000e1ccc12c80870ae6048e32785a713d203744ae84ff012e048c39440878782053a003c24b0ac6001c1c580870b56) (ReplayFast.packedGroup 6 0x25ac01983bd000e038c0d388e502461e6a0d3c22d155a0f541854007877a25ac0718007034e091c464887709b61e520d3c24f034e07cc464424f9b6a1e0a0d3c4db03e621da003c26b004234bc00381f9026e22f2003c4c5000d00ce0938033034d075e0f987b8839307cc44b40338066049c1de84431a5e13141248bd51b6a001c2ee85f307f60dd41be82d9114500ce0938033034f0ef4162824917aa11642ee84ad0be60fec0bdc37d128600de01b829e80670ef4093896b04d6103c010850d1a5e131426484cd06620e0c0228bc500662f54003817b0bb60fec2be837d09c206642448a7d10c505fe0e484a716ad04de1c181a719860a8c0234033962600ca093c3bd024e23444b588c502fe235c1ea813707f21314303859d17360c1c585843282ff09ac071879709b621e40108239095a042c5568647073215fc2f9848714a60fec14788b906ea330a093c127077a0c2407182e7070608e416284ad02162ab432383990afe121c5298d11051e178447e412792d60ef4071840f1a5e13140bf81d7083a0cc41c1812705ba12b4587889883af34bc071826b03ae00820bfc50d0f7a244c0638239049e0cc41c1812702fe24b20ebc4c506620e0c093830e82ff0df41fd8b7315a22cc4308817f03ae174a187c30f095a0fe41fd839906fa1eec08584870c8e0a3c2bf8cc314a623d2187c4ad0c1615f426f430b83e6233a184c2c512710c1e0718796860b28dc5298882860312d422c42f183e61e52173c2c50f850b7611b862485b30abc15642d5877a0a02168c14f09ee3452029cb9f00a50b0e11c8aac856b131c161429f855e31a415783e519b60ad430f829e81c30a2c55840a797e2247a010cc65014e03841808020857720d46dc8924856f10a43c040ab87ca0ad419183210c3e0dcc055851d053d0ad61578600855b0f94191832118ce0bfc23d85548553177c2a284ad0fa10a7e25084d2850b0b9416c8a90837713f41424129926623f43e1837d0251033e0678338829f0f5c28540ab87ce053a02ec4b9096e006a018c02d03750086055802100620172146c491092a006a142c29f1b8d06161c18184850713fc0684281845a3622122c2b505e101c6262807081af08c406b4211807a1e3208dc53d07de084408d4215842a091213fc3bd07f217e463a427b8a4e125c0238c1084f312b425788aa84eb07cc449426d8a7e0842134c24d049620e2113c4e50013140c2ff82268007000c004424580061062113c0030bf908560018574841b057c01f420b84960924401420783e6232a0aec233155904b6096854882730d6c6cc843c824b09345c98a5a8117022c5ea41238472362208cc04300da04362ce8b9b000608e41e28d1101ae2e0c03a80290ad503d668f8cdc814b046454382268147068c4f2409181163472039c44913f501561058a748027169c32789e91a8e13fc04b835a800f08b43124003800601540518733000e033400982150ea20244002c3b705d20002001c00700aa004c0018c1108b61434287800501ea02941e987288007000c00381d1015a0e0c198853d019a015403983b7024e0294391810d0e39029600981f3042a1c42001c00300aa004c26880f507a6029439440f580e608e400983bf018e0a141418c710bf60dd41bc863f000a2e0c3a340b7866a348a002c003000e0154009800507a61ca46a180a597aa1ba2002c0730472004c1df80c7050a0a0c2fd815d0c7e01ec2ef854b09da129c2ea40038bb216740398013077e294c0528d811736105c20a80030822103420985df09e208545d38004814b17742f985d91736167402a801300e6034c1438729024a10cc1e58722800f01cc02a80068123028c3ab80a500e6004c1df80c7050a0a0c0ae8c710ba201ec1bb86470e862de42ef405581ea0154048801301ce0fd409c40558122028c02a80b682070e040574055802601cc1df82850506031c63883d3012214f4073869900b21a5c02a810281eb028c04880b781ce1a82048c07300260efc07a801307ae01cc1df80c7050a0a0c2e88647016e024427685de816f004c1eb807b02b90246039823900e6031c141828500260efc1eb85d10c8e2e1c0398013077e0f5c1418285018e0dd46c585d10c8e2f6c66e807300260efc1eb8283050a031c1cd85a301ae02dc30383f90616048c391809104a21c441ff8cc50de902460398013077e0f5c1418285018e0e6c2d180d501760242091c073018e0a0c1428013077e0f5c1cd85811ae9001e069800701e5028e0098073077e0a1414180c707aa31c41be80a30b46294c65e8607050e0dd4103825904a608340398013077e028c2d181ff01ae035403d812307aa0a141418cbd0c0e0fe40638c7106ea17443238bc9048a100467a86f4848b01cc00983bf0146168c0ff80d704a60f541428283197a181c1fc80c70ba2191c67a8710841b1ce434a84570e19081e1428283002601cc65e864f07aa154c1df80c70c0e0fe42e8864709ae33720eec4fb1a65048e00983d500e60efc1428283197a181c0638c7106ea193c09181dd050e0df4394871d0662331c3858253010d077600983d500e60efc1428283018e31c405185a303a5048e05185a3050a0a0c0098073077e031c1ea8c710246074e06184a48247004c1ea8073077e0a141418cbd018e31c41ba85a70c9e1a4465181231a8e))))) (q (q (q (ReplayFast.packedGroup 6 0x7961eb89fb0776181c5cd812903a605bc05d83d70c0a2e645f8815d19e623aa0b7c1b903a501960b780650005074e05d8c4c837f01ec5db418598ea1e1a0bdc9fb17de32ca0b5c1d30b3602fc0f2413796b21fb2004c0090f8502ee0cb800681570f54161409b813a0944037408f84722ec2010ca3700ce3482003c3bd0042001c04d808f07ea2392047c021000e039c04d880104b232d446c82d906fa190c1fd808f1b7213fc3038097119216741ad88bd198a03ac3cd409b877a02ac010800701ce026c1fa88348157026c003802107ea05ec00383f507ae026c07380211af60aec04b825b0a2a02ac64882dd121610ec0b5409b877a095c2a6800701ce008404d84c7058a2f9409b837503bd026e01082ef098e0b14160864f0ca62e5c2ce85ab0be602ec04d8d11030a06fa0dac8bd14a61e6a0b5c0eb0fa1026e1eb825501ba0fdc04b816a80430cb401040338be20c42010c00701d6008404d800701ce1d842568239016a09041ea88068043001c075800707ea026c01080e707120eec0da83f907f60f543b8803305e6191a0dac6050c0e2e545cd803307aa095c043409b8042001c04d83bb07ae0fe43038b9b0c0a2e6410c80eb036908661c48434842b0f5c0dacbf102161e5204dc09b004105ae1ba8d3e81370eec1eb83f90c0a2e6412a821501b900860038021013605ac04d800700420fec07386071736042c075876081370eec1eb83f90c0e2e6c003802107ea026c08580eb0f41026e0038021036a03ac1dd83d707f2181c5cd86051732042c04d41b587760f5c1fc8605172a27a427f8b991a8e025c003802106b603ac1dd83d707f2181c5cd810b02ba1e4a0b5c0e7014f0df43ff409b99ee1e52010c00707ea0eec01080a7058a026a053c37507760f5c12a83f90c0a2e6406e809702d60f9461e851507ae0df4053416b87ae0fe40b586048137039c1be88308043001c1fd8607004206d40758b9b07ea039c01940218042001c1fa80eb07f6181c5cd83bb036a042c04d41b587760b12010c3fb0c0e167400383f501ce06d40cd80eb004106d628a83bb1af6025c1cf416b86ea06d204dcdb90f71018e11c80628067042c3b84021804200ca046c47f0119018e119876280671fdc51b877080430eec1ea82c50fce01cc3b04007804200cc03180070432026c13583bd02d6089c16a837d030a20aa16ac9cd17ca181c5cd84d719b109ae04d803300c608640108389044e07e419889b9030a2032113c1f30372249210cc219004104de197882a8137038c010403781720dc2010cc4d0066018c003896b044e008416a800700c600cc4b58227006e00861de8d2f013607e4197826b11fe36d409b8021114506fe19787c4837b0f2c0df4069804601a2031c30300c5014e2118052806306f4018411b819a046a095c2610255084e11c821285ab0b7416a82d885bb0cbc4a142d9865e236216ac3d5065e1f141158124853f07e43d342278492091c46441df99b60a7c23d81de84370924126824b100d085604b821a82d7092412688e48067001c0198063065e24b2031c32d000d00ce003803301360cb4031409b8712107a019c389000e00cc16c844280df020c62b4063927232d4411405f865e32d4496403387d20cb4197892d055e0a7c66d832108f605aa004ca371141001e0038353006601bc00483bd00be018c1eb83f90c0a181c5cc8b9b17e207e404d8d851a9a119c67986d9117a336467584a90966089a094c4ad19b1026e1de83d707f207e43028b9917e2181c5cd88e5119e230c0d1827f19d6220427681fd148a211a031c801100e0f5413f87e703fa06643ec405f877a017c1eb824b07f218143038b990b3a2e6c06e81f905ba1e6c3c982f104fe33ac0d181fd0f0613b4522877480bf0b54403400980de00cc003835311ae32cc46886df0ffa09641dd83270c860fe423386050c0e2e642ce8b9b17e2037404d809900be1e5c67988b90466152c2a484a90011017e2ef84e50b1e3374031805f095212cc10a406f877a0b140948033000e01ba168c7810f221ee43d68ceb021e068c11e8d0e80df0b4403742dd81721292037c24900de20d2094c033000e04a41df83bb104624e40c287bc801312cc2778008825304a412b864309fe001c1f881a781a203ca094c007006632cc1fc86070c0a2e64414893904aa2fc406e8919012e145440e827f1142069c0688128834f145411e81a3085203443e140ab855e31a405540338066069c1eb824b05ba0ef41fc86050c0e2e645cd80dd012e26040fc85b711920c3445e42dd834e00cc1de82d187ae0fe4308858117a901d603a8002834f00cc00381a710022f542ee85f307f60dd41be841f1055069e0198007034e08b4120cb830c8e17cc1fd837506fa107c3ff41a7824600ca093c2490601048e124806f895a1162019c007077a00cc46887fd07ae0fe43028b9917e223141eb8aad02ba07fc45c80dd012e0c32019c3bd000e01bc019825507ae0fe43028b9904820372019c51b0066208a037c3bd024609541eb82d107f201bc0368605173203740d3812707ae0ef41fc86051732069c3038b9b17e2093e63a888e834f2fc4489412782ce0ef41eb83f90c0e18145cc8bf10e0e04340ae87af178e23aa091c00710461434019c03301a21d9a019c10b0c8e0cc41c185f3178a35fc1fd4007824e) (ReplayFast.packedGroup 6 0x15fc662879c813303342308115041d01ce1dd812880c701cc003809900c6057407183bb07a60de41fb8607173631d41e982c30f1105761dd889d01c61efc0af8a3680c70264031807300ca0eec0038c4d047e06041e9837907ee181c5cd815d03460c3415f804f184a071427684ad0a8905761dd815c8303209444e83d706c102660398065083a1594256832d16f5018e03180e3077602641e9837907ee181c5cd807300c603ac032821917a205761278c751b721fb204cc06301d6001c47c815d1049018e039800700c6039c04c415f8b3e167403385f10c0e0cb44fd84b1062102661dd809907a60de41fb86070b3a2e6c1828da881331efc26d889c80c701cc1dd800701320f4c0ff8062813306041eb89fb0c0e2e6c0858210812731d43af407380e62f1c049807303360eec003828f07a60de41fb8607173609ac0cc81f502161de2043c15f048e1db2039c093000e06e4039808701c6064c1dd828303de23140198814810f01cc07183bb065a0262039c3bb010e0f4c1bc83f70c0e2e6c03940878776021a0dcc19301d6024c00381b903d2039c031c3bb06f20f4c1fb86071736018a0f4c3bb06f20f4c1fb8607173618145cc8033042906e6075815f01ce06063b6880f0302018a0afc3d703d1024e032853d07e206e40d1809303222b7c20580cb01e5024e0dc8bc7033606e4003828f00ca0eec1bc83d307ee181c5cd823d0a7a0a9c5e6811502be068c04981c0856b2e6c2ce8bdc854f0eec08582a68127024c15a41158a7a08f45e6815f022a0ad601f856e854f1e5c0198766851f1efc123c32d021608e42568647155a15fc2f983991a220fec243807b06ea0a3c66041e782161e720dcc193000e079c07580e3037208661dd8247050506e607581b911f1079e1dd81e707a60de41fb86071736066c03941e780ca001c10c81e68507202401988b8848f0eec1e9837907ee181c5cd8d5e837306e40aec3d702b901ce6af807284330eec073808791f2021c2d186491abd079e0f389fb07a20f5c6ac882483cf0eec303859d0336021e3df8a5311f10196043824700ca0eec003828303ce0f4c1bc83f70c0a2e646cd80e304310a0e04389f3000e0194123808707760a0c1e9837907ee18145cc8d9b03f207360718812810f091c0328007039a021c2c98064829f0f4c1bc814f07ed021e04387d2839b0eec0e681e707a60de40eb822b17d6064c6d641e783e624a20e6c1e7054e0eec1e98379034607341fb81fd0c0e2e6c0d6816705a20fdc303859d047a129403d81c1021e0ada153c1a309f629140fe887083cf0a0c0f383bb07a60de41fb86070b3a0a9c1f8818f03fa1152153c8c3198a1e820f3c3bb04920a0c1e9837907ee18442c081f903ce1eb2141c1f912190a06695887c84ff21f426d879c824f049c3c64247848e0192106c20d160d09461bc82b4848f0f540eac22d1559053e3038129973604a209bc50106bd02ae1c781d480cb02ac0718007015601940758cbb127a0eec0ff882880cb02ac003824700ca038c1ea83bb065a02641bc80bb07e62054685860481332094153891480cb091c055800701c60f541dd832d00ca0de405d83f30c0a2e5417787fd032604da032c32d07aa0eec412872504b22f8c4fd82c5029e0c9c27f86050c0e234c2628b991772064c6a3889d012e02642588baf10ba320403288f8848f03ac055422791962fc440140ab800e02ac11387c3127a091c14342278776001c0738da3044e09443b881ff83fe113a128c0e70776368c12882279b460b0c3e940ab800e02ac113827e84d7042c3d7422787aa09ac1968227065a0eec16281930f2d07fe0ff8aac84ff0f5416187be8157039c05583bb07aa02ec135832d058a1d840c8827f0ebd09ae1dd83d504a30de412383f681570f541dd80ab065a27ec16286070f3a2e6c0c88210848f181c5cd810a80c7018c5c141e98776091c04e832d03d1091e16187b48373038c41240bb84b2113a04ac29d0129021e26d88b280bf039c3e1403384aa113a003c00717de00cc02f80bb01c6091c0dc8251077a021a120c1f904810946126824b1069091e0c9800683a7091c1258818817700cc05d805f0372244c67981ef11ed05ae1de8db91225017e019805f03a625ac0b581f30f6505ae00381d300be00cc0b5896b032609441238bef124909461df8bef1b6a22ba0b5c05f03a6001c4b58033032609341df80879b6a07cc4484037877e0f5c125816b07ee00dc0b9405f817600cc3de800700be25ac128891307aa094c1c1819311362e9c189863f065e2e54043892c80bf02ec01987bd000e208c02f825197de24e2112ca5311ed017e1eb83bf044a017c1fc424183e623ba112c383066218143038a01073a084a0e4c12b107d05ee4778cc50f6504063b58a5310190346258817a806700cc0688225000d01ce08587a280670cb400380d10066064c071896b00e60eec0e484db02021ee2039c3bb050100ce196800701a2064c07180e7077609043e188a1001212c403980670066167a120c00701a2064c07180e707aa089e1dd83f90c0e2e6c13f810b0f1107960f9878682f708a45d58205004105be1268d2a81a3074c00381e502de05ec5f783bb01a20cb427f8d4d043307cc40f417b8176001c0bd816f0176079440a81d3000e18145ca8bef105232cc12982830aa1)) (q (ReplayFast.packedGroup 6 0x2ce40a28aae829b05840a5814d155d063e41b802282c32c9c0a88a8282430484142809282430b4c16f82e11529008e0118181092e055403182650a1e06a401d4023830a008a088caa3161a0b3454c41019b562a8201ac0350549008e0118057832a0602011c19f031e071402b802280c718a40b04057857a015c03183eb113e24dc47d81b5020208bc650406383f2222c48480631181015e63981c9070631cc0e4850d0a6e015c0ac8b190559015e0908c3903a1008e01188a711ba250403189308047063c639819f038a008c1c780568163014405840578a1e14dc17b8a0b02b204bc0988044804704f40d7802307120bd417b8b1914160562011c4eb01662ae457a8b0114f203140118afb0a5214bc56581d9160a044402b41c5838a063c6678c73039214341c18538838b067c639818f199e06bc0e98a0b038a2ed20e9c15916320bd40e2c3890389072627580b315ea2c041718a78838b13ac0598b08837323540ad8468836b24dc1958930835f240c48e81ed126106960cc841c831f10740c2c199030305740bdc1fb03fa23ea0aec15d10bd05ae0b580c3018a29c20b5cae301822aaa0b0c91703de23ea010c2350041057e47d81fb10bd05760fc884e829f08d465441379416326418d40b784fa20da054c26700b202da035c96b07da274417c83250152130c31d81630b4a0a64035412387da0be419284c300a629fa05bc3ed019a0be463283b9016e187a08dc11b0b4904561f58d40821f0f9406582f906750236460888b121e08a4046410184ca358a07dc2ff044503e644f80670f81039607c80fb0b9d02860d7863e8137131c0844099878e0d2a031c3c100c5024e5a58b6d05b62a8a046c3dd0249021e12b812280c70924155400d801a018c0038087011a038c04983790136074c0f981f11031023604683bd010e026400c86071736018c0f9815f033207d442d409980c60034043808d077a00643038b9b0b3a00c448987b31ae21294276807b03fa071c42a810f174e2242046c087001a018c0038092810f00340398063000e097c2b280e701660ef40ce81970ab6021c050801914f62bbc302814517321f842038854810f24840fa886a806300c407183bd0062003403180870032181c2ce80e7011a07cc0bd4087800e018c0068031124207cc043403180620034003806301320de4075824101350286050809f1031026e0b58822813324840f78906806300340318007077a00c41bc80190c0e16740808db902f500c649087cd106600c4483400d801a038c04c400d8136068c04c823f00e6001c287830d057e013c0588c25001a34a427a803a81370ef400380630132026c07580190c0e18445cd8581007a039441187f117aa064c40040e5803218145cc807300c62f4409b409980e614f40318007077a039404c80190c0a181c3088b991736160408a87bd1b361dac066829f007a2f543c58adf0f3504561de800700c601cc07280990032053c0ae8607173604540af8607173618442c08ba717aa07f428781c910f5057e01e889a822b068c08a823d056905761de800700c601cc07280990032181c2ce8a530c2216045cd88f719b201045ea81fd036a063c426414f81ca313209bcd9b0066234204cc3bd126a1f3401b8833026e241c2878c11013222ac6da824909a2238209bc1f91269039610e807380c601cc003894b01ca24e41bc83d30766181c3088b9b0b0200f45ea81fd115e23940c7886e81cb001c0318073129604dc4928379077a0aec07283bd0032181c5cd803d115e16743e882a91a2233740f784ed00f6129c4858c1503ea21ba09bc00700c601cc4a583bd0032181c2ce8b9b007a22bc09b883501ca1f441548d1114a613b403d83ff121504de1de80330322239208bc37907aa094c2808117072a0692049c093126901ce1de807301c6001c0318073026e00643028b9513ae181c0a7815d0122244a0aecb9b0b3a0334177803d01221ef404688d11136068c56f823d005a0ad20a7c0e700e504de073814e80e70ef40318073026e02ec0758091104504de0318007026e053e0488934826f03ac0394123898e3222039c3bd00c6048c03980bb003218143038b950b3a2e6c4eb8101174e20643f88129847a11ca091c3bd00c6001c3e68833047200dc49a812305da049e1ea859b0b3a168c5ca86070c92328c6a983f8824708e41608025098e09e40c888e08137241c0fc809a822f275c0508136813703ac49a409383e62482046c2250f79021e073893480e71f4405d876a80cb2f7c15f808d061900c61eb809a804f08f4066826303462edc6a481c302c2045c01880270419018e1dd80630126021c071800700ca018c03983bb029e07cc5ea812317a207541eb881a8247082c1404073810e038c03180070b260eec0c98073012704a42ec407380e627ec1eb8bd5100500661e98018810f021c03180650776001c1168123024e0f4c1bc83f70c0a181c5cc8b9b1b36024c0f981850a1e3044268815f02b9049e093879d03e62f443da4123810e018c032800702460a1c039c0730c0d057e1248bea8247048c13f8bd109b609d20aecc750f05021e031822d0b1a001c0328063032605740438123040e026627d8098810f064c0ae823d07d6021c13281a3061a0afc287804f022e1584612804709ea2eda0aec0730bb22f540f388bf0c8e) (q (ReplayFast.packedGroup 6 0x168c62b80f50c9202741ba837d025a011c48d415f8026001c1de80bb07ae00340b0815f0f520b14174832f0f49057e00680cb01d633c40028bf7094e057c47c4161877a003411984c71a3e0422081c233001a032c0758cf1000a2fdc253802503f20df4497403380d22432009c00702c20ef401980d3001a05440b9890d0026040c1be890482e7003411c83bd02a2331404185a301ea19241ba837d025a000402c894682c30ef412a8007006600340a8816102cb01a43e94161801a054406580eb19e2129c0b081f9000a24f20b0c3bd02a2088447e415f92020cbc317415d802205440f587a082ab020c07a4151801a052e1f5802f01b100765fa82fd0039050e2538cf0803b34f41c08297048a007209dc37506fa02bc48040d78b3a035a09bcbf5052e0e3c17d8045074104c61e5806a80bb07ac02e81eb017604be0fc876680bb07e43e14047972a0db4651860d1a0500be1f583cb18fa262c25b802f18761334023805d043e2f2a090c3750241044e1258112825700444604007835a001a08ec44503ed046e1f580d985f2036207ac3d701ea0fda009c7ad0e02004a083c1071645044e12c825511ad000e12c80e50005015602a8472821b12b445740039a8e000c66f40e181c2052c1458b288013002449c40a9978e02a41f8810d01e5043e287812a821b06b40cb800681370ef411c809a80af093402b40a9801a06b4054800681eb31ec30340a9879603341f6826d015203d41d88001071e06ea080c2cb16c503d601c8d16816f35f408e40a980d602a2055c5e714ed001e003801101560ef401940ab823602b4003800d09f62f1c1de819b003206743038b9b0226010a003c11b033602b4008811b000e02ac00680b701ea1b34009837506fa02bc45240f584760efc11a815b04aa03245d3863f0c8a191c2e785c90afe06841508d0101a903660468324816f0f5c075878d06aa2fdc3e340ab8156066c3f940ab847603ac3b68239018e056c5d384af0c7e191432385c90afe05b4688810500f631ac0e08c9b1035026e09380d480db318400a400780d2001a031cb9b01e9010e01e875e807f12bc11b809a80270efc12a83d702e632dc1fb804300da181c5cd80128063016c0314013974e0432008c013002202b43fc8031117e0de41de80bb1b72230c10e88b6806300440188013015a1fe41fa88c3077a048c1be8cb51175004e00880ad0ff222e4125801303e222fa009c011117200fc00988c2807f004401880ad0ff200dc3c983cf049614f41de8db510ea043c06c4013815a1fe401b879301960d940184011815a046c006803f016e03ac0978379002202ac3ce401186fa0034075813703360df4006823b026200440d18013173610a408041378f42040c46f413186fa101c2d384fb0796084c6998798825f0ef41eb83f7025e181c302823b04b6068c2398a750f4104be0cd812e816f00fc40383d5001a0ef411d80eb0ec20f2c05b801907ee200c17480a6816f0f543028607173211cc1098227022e1fea01fc00d07ea159409880eb03360674032812f06ea00fc05b412f877a0f5c6dc83f7025e21dc30b860682630fd440183bd0032181c5cd803d03361f9a097c7610b6a1e52091ccd70581046e0568bc71899044e5cd859d047234442a5807b094e073a056c0ad0019040601e8782815b028405640b786f20df446d40ad8796048a055c37506f20df405788da81430f2c08d406985d2078202bc3bf17ca0dac0618a88804714246aa401183ba231a005c0b700ae002c0cc815e8017015c47d800b113e038c42b87c08017015c008819910be064c46a8023104e01a4253800b127e131c148848d17ee24c2034cc7d0045002e02b80110332217c011800b05f20fac190832508fa017663e826d00b90046050856900ae23ec44f8011032a217c08384af004604dc1a18069098a136417c832316162ca451183148143004408a802280d32cbc596818919a6050a008c02300ae23ec413889f11aa056c0cf813d095e03241198303011a30ec63b83d107d624ec2b4893f19f6131c31182890b8a00445ca8291156e06c41718068811b0be41e58bdb18461692043c38f007f0a5c01f8bf480af07e40118057010e038c3d583c5032623041248202810f07e4043819503fa213a043c1f91116015c07188c10492012c3d54057830a015a031c24b17aa175c2ec8b9901be046406e405780ae07e4408808d03f2008c408888b00b61eac1e783eb19e216946118c3a80b7092c025c3c51b6900fe17d831b1a7606f2011c023009600fc0cd8197033a2104427886d108a21cc1178bb107ba039c3f2403f804600fc48488fb121e0f04256845e807f015c0118569009605740cc81a518e629740fc889f126e235449f803f045e31d40ad82570141012e011804b02f6066c0cb888b115a21fc45a823317620f7407387f48097008c0b3841d18e605ec0cb804b00b62424460890f046e021c63a405b82ce31cc20e810704fa2cb2025c13d009629cc0a3403f913e06e449b403b82420402011c02302a2067401d815500c6145c13d85be8077008c0a8819d033206542b783ef019a14f401d840f025e04ec056813101c6090c0ed816500b60c843068045015500ee0ac80630a2e143c10b8c610076044c01f41518046039c0c04023804609f40c7414782c2051c0a88a8a82c3) (ReplayFast.packedGroup 6 0x2b61e2824917aa36d42ec81290079028e02380e700fb07e4091405581ce048a014c0c7095a00a200cc05500c2038c02a8061003203b4065401980aa01840db822d07ba049412685d717322e5406e85f7012e13fc03e8c8101da006203ec0ed02f9015603e80a3078a093402a80cb1a3a08842ec816901bd0156116824d04e2068c2eb80550bb1028e13a83c5049a34742d082210bb2006428084ad02d2224204dc0e9013501f61e2824d0bda03a40a883d90aa6131468b81a504410186030875f01d202b2032c38501fd0186056806101e21e22030c06103f21e443c283dd045a04940f987830f0e028c0fe877280c302b41f18563191e0792001c197033a09cc13e819b02fa000c03180eb001602040308105141e27dc042831b0c9634dc2af849f073a0c52030c17d095e02ec030814d15d611e4032813480c301846698bc280c3038405d4003895e03ac0cd80e7010205f40bd81a9046a2e9c2c482930c7e018403e800283630be41f0860f00a60c920b0c16115ba030453c4161817a02e453740ab815603140618a6a821b12bc08640e5895e1e2a06fc4ad095e1fc206dc16103e6049a06bc0c9013707cc06b40758136315406d40298472042c14985890c7e00a45cc80e501ba01d406f4005800a31e2005c005001503e600280f8835f001427541a9800a35ba0d2c00518e506460028cec831f001441d4185800a30b20c0c0050d9d05f6002887e82f700144024173800a23320b2c0050f6d0586002892282bf001448e415d800a245a0aac0051255054600288b0828700144a2413b800a24ea098c005105d04be002876e825b00144134127800a24da091c00512610486002888a822f00144844103800a23ea07ac005121d035e0028894819700143fa40c9800a227a05dc005108902d60028840815f00143f240ad800a1e3a054c0050f81029e00287d4813b00143e4409b800a1f3a049c0050f5502460028872811f00143bf408b800a21b2043c00510cd021600288e2810300143cf407f800a2352039c005127d018e00288e880bf001445a405d800a252202bc0050e79011e00289028087001446e403d800a229a01dc53f0a82006a01bc9190f5e244c40a803387ba023a012c32b0c4900762eb81b68033001444a85011161004e6378c3a802312bc3f5400d80760484006809305ae2d3a006c2e31b05001e25784ad11350016054801301ce001400c8013001a00440038d17098a015c1e5806900d623e408b88ea8033004c0738011000e004c0a888fd02a200340f9813111e5004e002800d0022001c009801907aa007411c8033016a00941978375015e202a019c4af03221fa200ec0190026001c0c8800507aa08e41df80c7001a0044003817d0136049c03d808100fa163c00186050c7e0fdc01e837506fa2f24442401980260014006801102a20064303828700650066008800702a22e6c01e81911119004e0028011002600640488808803300141df800d002200dc05d806911f1004e0a888fd006e204a002c0050022004c3d1801901ce1d8a00cc00500220ef40a887ad001a02ec03487a880270014008815101221eb2008c013001a00441ba837906fa02bc0348cc504620efc0a8894703f2049c49780e71059004e008837d06f20034002801300d21f1a009cbf70019004600e83d5002200741ea8019000a001c00980e70085004e00981ef000a07e43d7401d802600740f581ef001a05440348928803b006400281510ee2017c00281510026075a00cc013003a0ef402380051b7202ec00c87b4808f0f5c064800702fa0efc11880f507ee021403f86050c0e000c06b401d802600741df823102a90076002815103de1ee2009c01307aa004400e40039732000a021c3bd07ee181c5cd81910085007600e8197000d00760028007008e00746b3812e808f011c00281f90f7d011e00683cb000e01ac0028151077a017200ec005189d0066091800c802700340038013077e0f2c662859d0c0e0fdc034800d02a201ac6d14013801a00140a8816504660ef400680190c0e2e6c68f854a80230efc21783f6800b054403980a9000a011c1bc837d0022018c1de824d002636d4444801d1109018e486801d1209011e02380910021011e0548151000a004411683bd18660732008c0eb000a02a40a88073002203ac00280a9077a054447e83d5000e0fdc3038b9b032600f4441401186f20df447c801d11e900160fc80eb02a201cc065801106f20df400980870009004e0c98006800b00144974011802208cc0a8807302860092008c0eb02a201cc00380e3032632cc4508355010e24ca003c0ad02a2003400980070022201c1ea80470ec20efc662859d0c0e0fdc1ba80af014d011e0098007002203ac0fc87fc800f004c003800d008e0ef403182510139018e0098063008e003403483bd0116353c232859a811709443b64063808e004c00380eb00c6022c404409d80d2203a031c047046600346788103094e0de40124047801a004c0038151102601a441c81eb0ee203ac0fc88288027004c03183bd04b20044006809d00d2011a04ec00d00d20964008844f0f3a03ac0fc88d280c7004c0a8800d00c6057403488e680c7054400880eb03f2235a009c0070026057c1de80bb04aa0f5c0068069008e018c303813b07ed011e1de80bb04720f5c66280830b36)))) (q (q (ReplayFast.packedGroup 6 0x9c014800f007a250c5d5809a807b00a4034809c805f00a40178089001d00be0178081001d009e00780ed003a009c0c9800f010a1fba017c9d109a2321c5d24029801e00bc01e8085032600bc115803d07ba049402c824d0052236201ec03d00aa01fa02cc03d00aa016403fc0250fdd0166007801f005d00f6017824d009500be04d800e804f03a4007c0550262092c007814312ba07f45cc80870bae0654050400f8662009c02e807f0a360f9c02a8131000207441c1809706d20cf4007803d00b20ca400e8043015a00ba013c055004d02865ea8042804f08b409881f300ea0f74137802703fa068c04389e5024a010a04ec05d013a0074050890513e601d407781f312650286050809d003a03bc02e40a183f224ca04ec05d013a03c4499409d928e027401288a8813b01742578cdd0c7e2e646cd8088813703b400e407f83e601d200ec09d003a03c43dd401d803a027402a807e803b026c3e5809d07be03a43b483870662280400e409b813a024e0f981cb00e90216125822d04e2016c2ec83c5045a16745cd80d50b6e33742ef807b1146129c27683c9062e0e346c5407f80fe020604085d917aa07f43ff81950fbd02060768769173616dc0b4882a80ff08b4125807f04e2175c5cc8d9b01da1f1a03fc24b009601f401288a480fb08b4125807f1b3501d60af807d122202041e38075071a03f448f408181d2057a03ec0f102bd01d640b824d045a01d45f4808080eb08b4126807513d213fc03e80970103351c03fcb990bae09c203ac15f0c9e194c2ce85ab1a8e02e4688807480fb04fc0af407581da1ec2035c00b000600945e3807f02fa0204009805b02f5019e1e2803f00c9018e07c812680a70444080805302422a6a024c4af095a20fa019c0b5011e136c045402d804a067a013c07d008d004e07380270026038c054401387da009c07380250192004c03f8ba70c8a17240a780d9024d009e02483c500660924013802d004a08846da81a50032028402f4049804a012407180608093012401982491b6a038c0508c54809300cc11680490726038c09280a6809310fc019c0130066038c0404033802600940be83c51b6a004c012817d174e19142e484af045a0814126817100c6019c0a58084804f00b400980e3004e00cc040804b03060612019c0270492012c071806900e9009e01280e300c20f14009817d0492009c110402d8066039c009802501c60334257802d009100ce0738025014500be0248033095a00ba024c1f9012500ce1e2822d0a960a4c016864900f616045ea81f303fa05cc28880ba805b0f14116854b05261924041858117aa04aa009c1930066004c073802d0136017c6b38019014500ce0738013004a0322009c4af046e00b40198013078a2e9c1498db50c8a01ec102824d0b9205b408281b319ca03d2009c03301c600b4053824d02de36d42eb839318aa2e541f680128067038c07380a901ce136c5d381270c7e2e5401680e700e60f2c019806b02b900ce4eb8069027500b607180e7005900be0fc8116805b2f4408a8193034a00b4054812701f21622016c1f301b6035c0688164804f01a40d24025809200b40cd802f004e03a407681990326059c13b80330226040c46b8939078e0e34012410381fe1c7c03288d081ff08e408780288067208c3fe83c7071a03f4012402d809200b4017802701d206640c981fd01fe0f140fc8077109a00cc64f40ff8492040a024c02f004e03a407681990326066c02487790ef61dd43ae825500ed0126017802701d203b40c9819b03fa1e5c3de876707c201242b1825c809301243e140378ed6366c3e6403380f608f4309822109da05fa016c02f004e03a407681990326066c0b38129005a00cc01b88230e3e1ef40328563127101962638ca5172e2cac08c864e806f00dc0fe877a806f00dc124822b04e217642eb8b9502a620cc67d8563106900de124822b04e217642eb8b95173234e4652856302a6252a019c8d103fa210a016c027025203a40c9802d0ac6086c03b402d805a009c07480ed0326066c3fe87970066235c089802987ba00a2019c0270ac604a2016c027025205dc0ba8179005e03a407681990326066c099802c804b00cc01b84c700921d9c11c8bb1004a0f6441081df1049012626384ad021e2e5c1488239013e12343dd80650f7d00de25688290f86095408582930c7e01ec0418b9911fa257427d8d1b127900b625683c10ac600b401981fb03ea00dc08f80490f8603fc47e411f8ece202407fc1bf052501262638257095a32940878b9705221944100848d091601242e640338fba1de40198860805b03dc01684ed023e15140b0863f01fe2e5409a852d194a051c3ee413590c214b40a34133849201da094c02707c20972090c10105922a9a080c11100a60b7c1638a9c80a70b8c1708100805f009c0c9860f146628a40178052804f066c0058199178e03cc27d8027032104460888b0d05ca0b3c5af410f87ba2ec2081c24b0fb103fe0ed813281c301ec14940cd8152040c42b80c8818f12bc14940a3824207e4064405581d2033400080a30086015401e80e70246031c0f9815e818f2b7c0fc804680ab01540518043018e057c07081f9008e07f4087808681c3017412680e300960272063c0e7018d028e07380a302be031e0f981228147028c071809d00aa) (q (ReplayFast.packedGroup 6 0x44001800f002e0024002801f0016009400d841d013e0d4c01180c514f1008e01180510162309403c84fb0131008e05981a3083610740138499124e00b427d8261038e309402781e30a4e3512008c00f004a002400b841d00c6001404f8353003e002c00880b30836068c01180270932249c01684fb04c2071c612804f03c6006c2938b8480470d4c00f8005013e018c00b8011004a10740288c2500360134554401b802e018c004800506a60094003810d1b3600645cc85d702dd0046012841d15e6008c57d400f800603b41a98009000a027c031801700ba003c012841d00360044011c10d09ae2e5a008c0111551006e012841d15422dbc060804a801f003c00684771b262bc4579807514ed003e58984fb001e01540e3400f9b62003a00bc009004a000c1c684fb0026000c1e4818c802728a46118a32801f003c579801715ed003e0078af9002e2c0a007c05714ee005c53d4009801e00240318003004a00ac20e4009800628a4010800f000a0094005807d000e018c1ed811312ba169c2d5859d1736194c0048a5b19ba1e5a007c00301da003a008c05916c9003e0128005032a003c6cd85a703fa07e45cd8777174e20f2007c063032a002c002809f00221314007809f07b6002c0128259052a169c5cd801300de2e9c4414013804a011c0058003170628cc3de401180c6002c5cb800f801e07ec430400f8016018c47e4005801e001400f800b00421d9c0fc8762801f001400f800b0006003c0768766801f06b4002801f00160094001800f039608b401080610ee212bc12683d9002200b43b0813d02b6296c2e2864f17722e6c01882a10026301a008c01f032a07f43ae400f803e000c07681f30ec900161a980030036001401c800f00f60f1c27d899f066a008c00f81c702ae010c0588026801f07cc0fe801f004a00440ca800e8023009400f80031a2216742ec801080730e3400140119a3a0a4c00881cb1b49003e06387d6800b0d4c00f800b004a000c3f684af00c620a41ec8ba70c7e19145ca857d14b6369c3fe81a3032a1f7401c839100be0014007882300e2137201cc00b003e00943f684af00c620a45d383d90c7e2e5452d87fd032a0a4c011c02500f613ec63f401b81a6007c005802500060e3400d80a5004600e402e803b007a07f43f68809095e041a01ec44b0fb900ee011803b1466000a01dc025083900e6001838d078e007c01283e114660ac41d380df083a03ec02280e10131008e001838d004a034c00d80a5001600b40c581870046132c2678137008a090c20e803b00720a3422e403b878e0ccc0d58347012a0262011c01b00ba002c016818900060e3401280a5003e023420e80df166e2dbc5918aa9028200f43f0401b80c6000c1c683c7003e00940ca801b07c22e7c033841d01be03dc01d805d15522dbc060803f006a2b8200dc19500060e34012805309322ed46c38a0b053605641f084851632008c692801a80a7018c001838d06a60174032801f02d62aac02980bd15f9019e015800280772e7c24c82f71b0e0a7423e831d056600ec26983b909460cd40364065832a04f400f8025000600ac191841d01be183456a8ac508d62cda031c2770005017e130860d194e309a025c01f004a001c06f8033045a092c13885d70bb22e642ce8d6501b900fe03a806716a100ce03084b101c9001e0058025000d00c65cd8397041100ae0d88a288053141c1578d61051a132c5c8402181da000a009c02b09ce0472005c0f10005001601e800f09c5000e001819500d600940ce802100162f1c0148013000a02a409683c5007e046c03940058006004c0ca8005004a0674010800b178e01ac0148237079609c46da804b0bae0e4c5ca8a5b14fe16940538c2319c100a600981810192032c030803107b601a40a840218006004c0ce8195001600940d28bc700d60084064800518aa0882010c013046e31542a586450b92321403180051b69000e005802500420074014823b09f60e0c00181a30a2a02dc5ec400380162f1c0018013031e009402f80470065017e04881f502a9011e11c823700c100ce263801300d200cc0d28c550212152c64480ca804300a403b8013032e011c12f85650ab606bc0598aef14f6051401040478006002c11d8077002600940c78bc709f606a403281050386068403f805f008e029a03fc1af086e02bc06582eb025d01de009800b004a00a40018bc70476068c27d8401038604e4082850f00cb0194030812f014e0a842e38ca480cb100c0c0805f00ca032a014c029178e002a007c48d001d01d616b800e80cf0b84007405d86f6003a02cc2cb001d015e171800e80ab113401a40538836130200ec01d00260fd428681a6808f08e41a88ba6808700bc055400d801a0bdc007403d8656003a017c0b9029100a600980f2804306740018025016a12bc0ad80eb011e00840a5808a804f0bd4029800e803f03a4009401d86fe10e2007c029001e048c00e82771265007602a8027003a00a4007882104b2048c07f801f125900a6078802900ea06740fa80868053009c00e83c500aa04c402b819700860954033805d00522c7c0a18db712ba12040234029804e007402b80550262065c02180670aca0172013c0ed001e03ac091400f801e01540138029013a086c03b80691285009e013800f8126003a013c02f0496) (ReplayFast.packedGroup 3 0x41d78013032a004400a800703fa012200ac00f000600041d78013032a0094008841d001200541ef83690a4e009a00ac31d144600545bf8b7109b22e02009c025002210740078009055a0abc009801516de2aa402b80c116fe01545704015817e030c0628a7914de0d9c1a280550a6d004e008800f000603b41ef801f004a037c0198007047235d42eb8a01003a0432000c00307be303c1578001019e0ae456b801d00262e7c0b182a30029004e001800f181e0abc0008025002210740768035066231744cf80f7008200bc019808300950046001802507920be40098314801f0dfc0014009869e000a002c003071a))) (q (ReplayFast.packedGroup 2 0xe00280010016000c031893c8007000c07680050002007c00588250012328c3278b9b004a22745d387be8013001401280010016227400184c5146624d401084db0f7d001e00c88b2800300040018405001100060018001001e0034004852d08490006007800307be00041d78013000e00a45e24007804a) (q (ReplayFast.packedGroup 1 0x6543be805b0fc5002600f800500020084001822d04d209c42ec8b9b0bae2e6400385b700ce00dc02d8832800f00140008003004a07e403180071111) (ReplayFast.packedGroup 0 0xc6000c0fe800700420004002801f0012))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20523 : (runProg 6 (evenMask 217) (s20523,get4 s20523 0) p20523).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1.H3 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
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
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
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
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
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
  have Z1498 := (m.upC 28 1 [12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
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
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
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
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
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
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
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
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2504 := (m.upC 48 0 [32, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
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
  have Z2641 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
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
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4465 := (m.poolC true [25, 62] [16] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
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
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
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
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5926 := (m.poolC false [43] [12, 60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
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
  have Z6685 := (m.poolC false [53, 63] [12] 0 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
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
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h12 h28 h56 h62 h64 h72 h76 h80 h88 h103 h104 h106 h124 h126
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u71 := (R u88 (R u80 (R u72 Z387 72) 80) 88)
  have u70 := (R u88 (R u80 (R u72 Z393 72) 80) 88)
  have u68 := (R u88 (R u80 (R u72 Z396 72) 80) 88)
  have u16 := (R u80 Z777 80)
  have u24 := (R u88 Z1201 88)
  have u92 := (R u28 Z1413 28)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u120 := (R u56 Z2840 56)
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have good : Claims4 f s20523 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z5226,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u29 Z1470 29),Z6550,(R u29 Z1470 29),(R u29 Z1470 29)⟩,(R u80 Z2471 80),Z3741⟩,⟨⟨(R u12 Z470 12),Z5430,(R u12 Z470 12),(R u12 Z470 12)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6800 u68 68),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u113 Z2615 113),Z4188⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5611,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u109 (R u103 Z1912 103) 109),Z7383,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,Z3018,Z4465⟩,⟨⟨Z1167,(R Z6082 u70 70),Z1167,Z1167⟩,⟨(R u106 Z2270 106),Z7823,(R u106 Z2270 106),(R u106 Z2270 106)⟩,Z3339,Z5087⟩⟩,⟨⟨⟨(R u65 Z34 65),Z5258,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u93 Z1495 93),(R Z6600 u64 64),(R u93 Z1495 93),(R u93 Z1495 93)⟩,(R u113 Z2510 113),Z3823⟩,⟨⟨(R u12 Z522 12),Z5463,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u106 Z1756 106),(R (R Z6856 u68 68) u104 104),(R u106 Z1756 106),(R u106 Z1756 106)⟩,(R u113 Z2719 113),Z4251⟩,⟨⟨Z934,Z5674,Z934,Z934⟩,⟨(R (R u103 (R Z2025 u71 71) 103) u104 104),(R (R Z7545 u64 64) u104 104),(R (R u103 (R Z2025 u71 71) 103) u104 104),(R (R u103 (R Z2025 u71 71) 103) u104 104)⟩,(R u124 Z3079 124),Z4518⟩,⟨⟨Z1254,Z6216,Z1254,Z1254⟩,(R u109 Z2315 109),Z3456,Z5114⟩⟩,⟨⟨⟨(R u1 Z92 1),Z5322,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u93 Z1534 93),Z6648,(R u93 Z1534 93),(R u93 Z1534 93)⟩,(R u49 Z2529 49),Z3874⟩,⟨⟨(R u28 (R u12 Z579 12) 28),Z5516,(R u28 (R u12 Z579 12) 28),(R u28 (R u12 Z579 12) 28)⟩,⟨Z1820,(R (R Z7000 u64 64) u70 70),Z1820,Z1820⟩,(R (R Z2784 u120 120) u126 126),Z4326⟩,⟨⟨Z992,Z5756,Z992,Z992⟩,⟨(R u106 Z2178 106),(R Z7733 u104 104),(R u106 Z2178 106),(R u106 Z2178 106)⟩,(R u109 (R u93 Z3151 93) 109),Z4572⟩,⟨⟨(R Z1354 u92 92),Z6288,(R Z1354 u92 92),(R Z1354 u92 92)⟩,(R u62 (R u45 Z2337 45) 62),Z3505,Z5143⟩⟩,⟨⟨⟨Z264,Z5372,Z264,Z264⟩,⟨(R u93 Z1590 93),(R Z6700 u64 64),(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R u49 Z2577 49),Z4130⟩,⟨⟨(R Z776 u71 71),Z5553,(R Z776 u71 71),(R Z776 u71 71)⟩,⟨Z1836,Z7273,Z1836,Z1836⟩,(R (R u56 (R Z2865 u24 24) 56) u64 64),Z4378⟩,⟨⟨(R u93 Z1077 93),(R Z5992 u68 68),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z2223,(R (R Z7775 u64 64) u104 104),Z2223,Z2223⟩,Z3263,Z5059⟩,⟨⟨(R Z1407 u92 92),(R Z6420 u104 104),(R Z1407 u92 92),(R Z1407 u92 92)⟩,(R u109 (R u103 Z2410 103) 109),Z3620,Z5199⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z5236,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R u29 Z1483 29) u61 61),(R Z6568 u64 64),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,(R Z2482 u104 104),Z3760⟩,⟨⟨Z491,Z5437,Z491,Z491⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6812 u68 68),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,Z2628,Z4202⟩,⟨⟨Z905,Z5620,Z905,Z905⟩,⟨Z1939,(R Z7391 u64 64),Z1939,Z1939⟩,(R u124 Z3029 124),Z4470⟩,⟨⟨(R u88 Z1181 88),(R Z6144 u71 71),(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨(R u124 Z2276 124),Z7844,(R u124 Z2276 124),(R u124 Z2276 124)⟩,Z3353,Z5091⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5267,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u29 Z1502 29),(R Z6610 u104 104),(R u29 Z1502 29),(R u29 Z1502 29)⟩,(R u113 Z2515 113),Z3830⟩,⟨⟨Z555,Z5472,Z555,Z555⟩,⟨(R Z1786 u39 39),(R Z6864 u68 68),(R Z1786 u39 39),(R Z1786 u39 39)⟩,(R u62 Z2742 62),Z4262⟩,⟨⟨Z960,Z5697,Z960,Z960⟩,⟨(R u103 (R Z2029 u71 71) 103),(R Z7556 u64 64),(R u103 (R Z2029 u71 71) 103),(R u103 (R Z2029 u71 71) 103)⟩,(R u124 Z3084 124),Z4531⟩,⟨⟨(R u93 Z1293 93),(R Z6232 u64 64),(R u93 Z1293 93),(R u93 Z1293 93)⟩,(R u109 Z2319 109),Z3463,Z5121⟩⟩,⟨⟨⟨(R u1 Z102 1),Z5340,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u29 Z1555 29),Z6660,(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R u113 Z2549 113),Z3879⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z5523,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1824,(R (R Z7030 u64 64) u70 70),Z1824,Z1824⟩,(R u103 Z2827 103),Z4335⟩,⟨⟨Z999,Z5782,Z999,Z999⟩,⟨(R u106 Z2184 106),(R Z7741 u104 104),(R u106 Z2184 106),(R u106 Z2184 106)⟩,(R (R u62 (R Z3181 u61 61) 62) u64 64),Z4602⟩,⟨⟨Z1358,Z6364,Z1358,Z1358⟩,(R u109 Z2357 109),Z3531,Z5152⟩⟩,⟨⟨⟨(R Z269 u8 8),Z5381,(R Z269 u8 8),(R Z269 u8 8)⟩,⟨(R u93 Z1594 93),(R (R (R Z6730 u64 64) u68 68) u70 70),(R u93 Z1594 93),(R u93 Z1594 93)⟩,(R u49 Z2587 49),Z4143⟩,⟨⟨(R u80 (R u72 Z812 72) 80),Z5580,(R u80 (R u72 Z812 72) 80),(R u80 (R u72 Z812 72) 80)⟩,⟨Z1846,(R Z7312 u104 104),Z1846,Z1846⟩,(R u113 Z2933 113),Z4399⟩,⟨⟨Z1102,(R Z6004 u68 68),Z1102,Z1102⟩,⟨Z2236,Z7789,Z2236,Z2236⟩,(R (R Z3314 u120 120) u126 126),Z5063⟩,⟨⟨(R Z1411 u92 92),Z6430,(R Z1411 u92 92),(R Z1411 u92 92)⟩,(R u109 Z2421 109),Z3642,Z5209⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5242,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u93 Z1487 93),Z6576,(R u93 Z1487 93),(R u93 Z1487 93)⟩,(R u49 Z2497 49),Z3764⟩,⟨⟨(R u106 Z504 106),Z5445,(R u106 Z504 106),(R u106 Z504 106)⟩,⟨Z1735,(R (R Z6840 u68 68) u104 104),Z1735,Z1735⟩,(R u124 Z2662 124),Z4211⟩,⟨⟨Z922,Z5653,Z922,Z922⟩,⟨Z1948,(R Z7500 u64 64),Z1948,Z1948⟩,(R u124 Z3033 124),Z4479⟩,⟨⟨(R u88 Z1229 88),Z6172,(R u88 Z1229 88),(R u88 Z1229 88)⟩,(R u124 Z2285 124),Z3373,Z5101⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5276,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u29 Z1506 29),(R (R Z6628 u64 64) u104 104),(R u29 Z1506 29),(R u29 Z1506 29)⟩,(R u113 Z2519 113),Z3849⟩,⟨⟨(R Z560 u76 76),Z5494,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u103 Z1797 103),(R (R Z6873 u64 64) u68 68),(R u103 Z1797 103),(R u103 Z1797 103)⟩,(R u56 Z2750 56),Z4274⟩,⟨⟨Z982,Z5712,Z982,Z982⟩,⟨(R u109 (R u106 Z2110 106) 109),(R Z7605 u104 104),(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,(R u124 Z3092 124),Z4550⟩,⟨⟨Z1317,Z6256,Z1317,Z1317⟩,(R u109 Z2323 109),Z3489,Z5128⟩⟩,⟨⟨⟨(R u65 Z129 65),Z5351,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u29 Z1565 29),(R Z6672 u64 64),(R u29 Z1565 29),(R u29 Z1565 29)⟩,(R u113 Z2553 113),Z3884⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z5533,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1828,(R (R Z7145 u71 71) u104 104),Z1828,Z1828⟩,(R u103 Z2833 103),Z4350⟩,⟨⟨(R u28 Z1009 28),(R Z5962 u68 68),(R u28 Z1009 28),(R u28 Z1009 28)⟩,⟨(R u106 Z2188 106),Z7749,(R u106 Z2188 106),(R u106 Z2188 106)⟩,(R (R Z3234 u61 61) u64 64),Z4619⟩,⟨⟨(R u28 Z1365 28),Z6378,(R u28 Z1365 28),(R u28 Z1365 28)⟩,Z2382,Z3591,Z5164⟩⟩,⟨⟨⟨(R (R Z322 u8 8) u39 39),Z5407,(R (R Z322 u8 8) u39 39),(R (R Z322 u8 8) u39 39)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),(R Z6760 u68 68),(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,(R u49 Z2591 49),Z4155⟩,⟨⟨(R u80 (R u72 Z823 72) 80),Z5593,(R u80 (R u72 Z823 72) 80),(R u80 (R u72 Z823 72) 80)⟩,⟨(R (R Z1866 u68 68) u104 104),Z7355,(R (R Z1866 u68 68) u104 104),(R (R Z1866 u68 68) u104 104)⟩,(R (R Z2970 u42 42) u60 60),Z4426⟩,⟨⟨(R Z1119 u24 24),(R Z6012 u68 68),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z2240,(R Z7799 u104 104),Z2240,Z2240⟩,Z3320,Z5072⟩,⟨⟨(R u28 Z1418 28),(R Z6448 u64 64),(R u28 Z1418 28),(R u28 Z1418 28)⟩,Z2435,Z3675,Z5213⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z5249,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u93 Z1491 93),Z6588,(R u93 Z1491 93),(R u93 Z1491 93)⟩,(R u49 Z2505 49),Z3793⟩,⟨⟨(R u12 Z513 12),Z5454,(R u12 Z513 12),(R u12 Z513 12)⟩,⟨Z1751,(R (R Z6848 u68 68) u104 104),Z1751,Z1751⟩,(R u124 Z2674 124),Z4231⟩,⟨⟨Z930,Z5662,Z930,Z930⟩,⟨(R Z1975 u70 70),(R Z7539 u104 104),(R Z1975 u70 70),(R Z1975 u70 70)⟩,Z3043,Z4511⟩,⟨⟨(R u88 (R u72 Z1239 72) 88),Z6200,(R u88 (R u72 Z1239 72) 88),(R u88 (R u72 Z1239 72) 88)⟩,(R u45 Z2303 45),Z3412,Z5105⟩⟩,⟨⟨⟨Z88,Z5302,Z88,Z88⟩,⟨(R u62 (R u29 Z1510 29) 62),Z6636,(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,(R u49 Z2524 49),Z3857⟩,⟨⟨(R u28 (R u12 Z568 12) 28),Z5510,(R u28 (R u12 Z568 12) 28),(R u28 (R u12 Z568 12) 28)⟩,⟨(R u103 Z1809 103),(R Z6927 u70 70),(R u103 Z1809 103),(R u103 Z1809 103)⟩,Z2779,Z4296⟩,⟨⟨Z986,Z5724,Z986,Z986⟩,⟨(R u109 Z2122 109),Z7618,(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R u124 (R Z3103 u92 92) 124),Z4567⟩,⟨⟨Z1327,Z6274,Z1327,Z1327⟩,(R u109 Z2328 109),Z3496,Z5137⟩⟩,⟨⟨⟨(R u1 Z195 1),Z5363,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u29 Z1569 29),Z6680,(R u29 Z1569 29),(R u29 Z1569 29)⟩,(R u113 Z2557 113),Z4123⟩,⟨⟨(R Z722 u70 70),Z5542,(R Z722 u70 70),(R Z722 u70 70)⟩,⟨Z1832,(R (R Z7166 u64 64) u71 71),Z1832,Z1832⟩,(R u56 Z2846 56),Z4369⟩,⟨⟨(R (R Z1039 u68 68) u92 92),(R Z5974 u68 68),(R (R Z1039 u68 68) u92 92),(R (R Z1039 u68 68) u92 92)⟩,⟨Z2199,Z7761,Z2199,Z2199⟩,Z3247,Z4692⟩,⟨⟨Z1380,Z6396,Z1380,Z1380⟩,(R u45 Z2394 45),Z3615,Z5194⟩⟩,⟨⟨⟨(R u65 Z447 65),Z5420,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u88 (R u80 Z1646 80) 88),(R Z6774 u68 68),(R u88 (R u80 Z1646 80) 88),(R u88 (R u80 Z1646 80) 88)⟩,(R u113 Z2605 113),Z4171⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5602,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u109 (R u103 Z1899 103) 109),Z7377,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,(R u124 Z2987 124),Z4446⟩,⟨⟨(R u88 Z1134 88),(R (R Z6026 u64 64) u68 68),(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨(R u12 Z2249 12),(R Z7810 u104 104),(R u12 Z2249 12),(R u12 Z2249 12)⟩,Z3331,Z5077⟩,⟨⟨(R u28 (R u12 Z1425 12) 28),(R Z6540 u104 104),(R u28 (R u12 Z1425 12) 28),(R u28 (R u12 Z1425 12) 28)⟩,(R (R Z2459 u16 16) u64 64),Z3722,Z5222⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z5229,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u29 Z1471 29),Z6552,(R u29 Z1471 29),(R u29 Z1471 29)⟩,(R u80 Z2474 80),Z3756⟩,⟨⟨(R u12 Z471 12),Z5432,(R u12 Z471 12),(R u12 Z471 12)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6801 u68 68),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u113 Z2616 113),Z4190⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5612,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1924,(R Z7387 u64 64),Z1924,Z1924⟩,(R Z3023 u60 60),Z4466⟩,⟨⟨(R Z1170 u24 24),(R Z6084 u70 70),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R u124 (R u106 Z2271 106) 124),Z7825,(R u124 (R u106 Z2271 106) 124),(R u124 (R u106 Z2271 106) 124)⟩,Z3341,Z5088⟩⟩,⟨⟨⟨(R u1 Z36 1),Z5259,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u93 Z1496 93),(R Z6602 u104 104),(R u93 Z1496 93),(R u93 Z1496 93)⟩,(R u113 Z2512 113),Z3826⟩,⟨⟨Z531,Z5464,Z531,Z531⟩,⟨(R u106 Z1758 106),(R (R Z6857 u68 68) u104 104),(R u106 Z1758 106),(R u106 Z1758 106)⟩,(R u113 Z2720 113),Z4252⟩,⟨⟨Z941,Z5675,Z941,Z941⟩,⟨(R (R u103 (R Z2026 u71 71) 103) u104 104),Z7547,(R (R u103 (R Z2026 u71 71) 103) u104 104),(R (R u103 (R Z2026 u71 71) 103) u104 104)⟩,(R u124 Z3080 124),Z4519⟩,⟨⟨(R u93 Z1281 93),Z6220,(R u93 Z1281 93),(R u93 Z1281 93)⟩,(R u109 Z2316 109),Z3458,Z5116⟩⟩,⟨⟨⟨(R u1 Z99 1),Z5331,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z1552 u126 126),(R Z6652 u64 64),(R Z1552 u126 126),(R Z1552 u126 126)⟩,(R u49 Z2530 49),Z3875⟩,⟨⟨(R u28 (R u12 Z581 12) 28),Z5520,(R u28 (R u12 Z581 12) 28),(R u28 (R u12 Z581 12) 28)⟩,⟨Z1821,(R (R (R Z7015 u64 64) u70 70) u104 104),Z1821,Z1821⟩,(R (R Z2786 u120 120) u126 126),Z4327⟩,⟨⟨Z993,Z5760,Z993,Z993⟩,⟨(R u106 Z2180 106),Z7734,(R u106 Z2180 106),(R u106 Z2180 106)⟩,(R u62 Z3176 62),Z4587⟩,⟨⟨(R Z1355 u92 92),(R Z6292 u64 64),(R Z1355 u92 92),(R Z1355 u92 92)⟩,(R u45 Z2338 45),Z3506,Z5147⟩⟩,⟨⟨⟨Z265,Z5373,Z265,Z265⟩,⟨(R u93 Z1591 93),Z6704,(R u93 Z1591 93),(R u93 Z1591 93)⟩,(R u49 Z2578 49),Z4138⟩,⟨⟨(R u80 (R u72 Z805 72) 80),Z5554,(R u80 (R u72 Z805 72) 80),(R u80 (R u72 Z805 72) 80)⟩,⟨Z1837,Z7274,Z1837,Z1837⟩,(R (R u56 (R Z2866 u24 24) 56) u64 64),Z4384⟩,⟨⟨(R u93 Z1082 93),(R Z5996 u68 68),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z2224,Z7776,Z2224,Z2224⟩,(R u124 Z3296 124),Z5060⟩,⟨⟨(R Z1408 u92 92),Z6424,(R Z1408 u92 92),(R Z1408 u92 92)⟩,(R u109 Z2411 109),Z3633,Z5202⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z5237,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u93 Z1484 93),(R Z6570 u104 104),(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R u49 Z2490 49),Z3761⟩,⟨⟨(R u106 Z492 106),Z5438,(R u106 Z492 106),(R u106 Z492 106)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6813 u68 68),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u56 Z2641 56),Z4203⟩,⟨⟨Z906,Z5624,Z906,Z906⟩,⟨Z1940,(R Z7493 u104 104),Z1940,Z1940⟩,(R u124 Z3030 124),Z4471⟩,⟨⟨(R u88 Z1183 88),(R Z6150 u71 71),(R u88 Z1183 88),(R u88 Z1183 88)⟩,⟨(R u106 Z2279 106),Z7846,(R u106 Z2279 106),(R u106 Z2279 106)⟩,Z3357,Z5093⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5268,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u29 Z1503 29),(R Z6612 u104 104),(R u29 Z1503 29),(R u29 Z1503 29)⟩,(R u113 Z2516 113),Z3842⟩,⟨⟨Z556,Z5475,Z556,Z556⟩,⟨(R Z1788 u39 39),(R Z6865 u68 68),(R Z1788 u39 39),(R Z1788 u39 39)⟩,(R u56 Z2747 56),Z4266⟩,⟨⟨Z967,Z5701,Z967,Z967⟩,⟨(R u56 Z2042 56),Z7559,(R u56 Z2042 56),(R u56 Z2042 56)⟩,(R u124 Z3086 124),Z4534⟩,⟨⟨(R u93 Z1299 93),Z6238,(R u93 Z1299 93),(R u93 Z1299 93)⟩,(R u109 Z2320 109),Z3465,Z5122⟩⟩,⟨⟨⟨(R u1 Z103 1),Z5342,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u29 Z1556 29),Z6664,(R u29 Z1556 29),(R u29 Z1556 29)⟩,(R u113 Z2550 113),Z3880⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z5526,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1825,(R Z7063 u71 71),Z1825,Z1825⟩,(R u103 Z2829 103),Z4336⟩,⟨⟨(R u28 Z1003 28),Z5806,(R u28 Z1003 28),(R u28 Z1003 28)⟩,⟨(R u106 Z2185 106),(R Z7742 u104 104),(R u106 Z2185 106),(R u106 Z2185 106)⟩,(R (R u62 (R Z3182 u61 61) 62) u64 64),Z4603⟩,⟨⟨(R Z1359 u92 92),Z6366,(R Z1359 u92 92),(R Z1359 u92 92)⟩,(R u109 (R u106 Z2360 106) 109),Z3536,Z5156⟩⟩,⟨⟨⟨(R Z270 u8 8),Z5384,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R u93 Z1595 93),(R Z6748 u68 68),(R u93 Z1595 93),(R u93 Z1595 93)⟩,(R u49 Z2588 49),Z4146⟩,⟨⟨(R u80 (R u72 Z817 72) 80),Z5587,(R u80 (R u72 Z817 72) 80),(R u80 (R u72 Z817 72) 80)⟩,⟨Z1847,Z7323,Z1847,Z1847⟩,Z2942,Z4402⟩,⟨⟨Z1114,(R Z6006 u68 68),Z1114,Z1114⟩,⟨Z2237,(R Z7790 u64 64),Z2237,Z2237⟩,Z3317,Z5064⟩,⟨⟨Z1412,Z6432,Z1412,Z1412⟩,(R u109 (R u103 Z2422 103) 109),Z3649,Z5210⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5246,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u93 Z1488 93),Z6580,(R u93 Z1488 93),(R u93 Z1488 93)⟩,(R u49 Z2500 49),Z3765⟩,⟨⟨(R u106 Z505 106),Z5448,(R u106 Z505 106),(R u106 Z505 106)⟩,⟨(R Z1736 u42 42),(R Z6841 u68 68),(R Z1736 u42 42),(R Z1736 u42 42)⟩,(R u124 Z2663 124),Z4212⟩,⟨⟨Z925,Z5654,Z925,Z925⟩,⟨(R Z1971 u104 104),(R Z7523 u104 104),(R Z1971 u104 104),(R Z1971 u104 104)⟩,(R u124 Z3034 124),Z4495⟩,⟨⟨(R u88 (R u72 Z1230 72) 88),Z6180,(R u88 (R u72 Z1230 72) 88),(R u88 (R u72 Z1230 72) 88)⟩,(R u45 Z2297 45),Z3375,Z5102⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5279,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u62 (R u29 Z1507 29) 62),Z6630,(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,(R u113 Z2521 113),Z3850⟩,⟨⟨(R Z561 u76 76),Z5498,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u103 Z1798 103),(R Z6876 u68 68),(R u103 Z1798 103),(R u103 Z1798 103)⟩,(R u62 Z2751 62),Z4278⟩,⟨⟨Z983,Z5716,Z983,Z983⟩,⟨(R u109 (R u106 Z2115 106) 109),(R Z7608 u104 104),(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,(R u124 Z3095 124),Z4551⟩,⟨⟨(R u28 Z1321 28),Z6260,(R u28 Z1321 28),(R u28 Z1321 28)⟩,(R u109 Z2324 109),Z3491,Z5129⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5353,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u29 Z1566 29),Z6674,(R u29 Z1566 29),(R u29 Z1566 29)⟩,(R u113 Z2554 113),Z3885⟩,⟨⟨Z671,Z5536,Z671,Z671⟩,⟨Z1829,(R (R (R Z7151 u64 64) u71 71) u104 104),Z1829,Z1829⟩,(R Z2835 u120 120),Z4351⟩,⟨⟨(R u88 Z1016 88),(R Z5964 u68 68),(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨Z2189,(R Z7753 u64 64),Z2189,Z2189⟩,(R (R Z3235 u61 61) u64 64),Z4620⟩,⟨⟨(R u28 Z1368 28),Z6380,(R u28 Z1368 28),(R u28 Z1368 28)⟩,(R u45 Z2383 45),Z3596,Z5182⟩⟩,⟨⟨⟨(R (R Z323 u8 8) u39 39),Z5411,(R (R Z323 u8 8) u39 39),(R (R Z323 u8 8) u39 39)⟩,⟨(R u88 (R u80 Z1640 80) 88),(R Z6766 u68 68),(R u88 (R u80 Z1640 80) 88),(R u88 (R u80 Z1640 80) 88)⟩,(R u113 Z2602 113),Z4166⟩,⟨⟨(R u80 (R Z826 u76 76) 80),Z5597,(R u80 (R Z826 u76 76) 80),(R u80 (R Z826 u76 76) 80)⟩,⟨(R (R Z1867 u68 68) u104 104),(R Z7370 u104 104),(R (R Z1867 u68 68) u104 104),(R (R Z1867 u68 68) u104 104)⟩,(R u124 (R u106 Z2975 106) 124),Z4427⟩,⟨⟨(R Z1121 u24 24),(R Z6016 u68 68),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z2241,(R Z7801 u104 104),Z2241,Z2241⟩,Z3321,Z5073⟩,⟨⟨(R u28 (R u12 Z1419 12) 28),Z6534,(R u28 (R u12 Z1419 12) 28),(R u28 (R u12 Z1419 12) 28)⟩,(R Z2456 u64 64),Z3677,Z5216⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z5252,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u93 Z1492 93),Z6592,(R u93 Z1492 93),(R u93 Z1492 93)⟩,(R u113 Z2506 113),Z3794⟩,⟨⟨(R u12 Z517 12),Z5455,(R u12 Z517 12),(R u12 Z517 12)⟩,⟨(R u106 Z1752 106),(R Z6849 u68 68),(R u106 Z1752 106),(R u106 Z1752 106)⟩,(R Z2677 u120 120),Z4232⟩,⟨⟨Z931,Z5666,Z931,Z931⟩,⟨(R (R Z1976 u70 70) u104 104),(R Z7540 u104 104),(R (R Z1976 u70 70) u104 104),(R (R Z1976 u70 70) u104 104)⟩,Z3044,Z4514⟩,⟨⟨(R u88 (R u72 Z1241 72) 88),Z6208,(R u88 (R u72 Z1241 72) 88),(R u88 (R u72 Z1241 72) 88)⟩,(R (R u45 Z2312 45) u61 61),Z3451,Z5106⟩⟩,⟨⟨⟨(R u1 Z89 1),Z5306,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u93 Z1527 93),Z6638,(R u93 Z1527 93),(R u93 Z1527 93)⟩,(R u49 Z2525 49),Z3866⟩,⟨⟨(R u12 Z569 12),Z5511,(R u12 Z569 12),(R u12 Z569 12)⟩,⟨Z1815,(R (R Z6951 u70 70) u104 104),Z1815,Z1815⟩,(R (R Z2781 u120 120) u126 126),Z4310⟩,⟨⟨Z988,Z5738,Z988,Z988⟩,⟨(R u106 Z2171 106),(R Z7622 u64 64),(R u106 Z2171 106),(R u106 Z2171 106)⟩,(R u124 (R Z3104 u92 92) 124),Z4568⟩,⟨⟨Z1341,Z6276,Z1341,Z1341⟩,(R u45 Z2331 45),Z3498,Z5138⟩⟩,⟨⟨⟨(R u65 Z239 65),Z5364,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u93 Z1580 93),Z6682,(R u93 Z1580 93),(R u93 Z1580 93)⟩,(R u113 Z2558 113),Z4124⟩,⟨⟨Z724,Z5545,Z724,Z724⟩,⟨Z1833,Z7181,Z1833,Z1833⟩,(R u56 Z2852 56),Z4370⟩,⟨⟨(R u29 Z1044 29),(R Z5976 u68 68),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z2209,(R Z7762 u64 64),Z2209,Z2209⟩,Z3259,Z4707⟩,⟨⟨Z1400,(R Z6400 u64 64),Z1400,Z1400⟩,(R u45 Z2395 45),Z3617,Z5195⟩⟩,⟨⟨⟨Z459,Z5422,Z459,Z459⟩,⟨(R u88 Z1647 88),(R (R Z6778 u64 64) u68 68),(R u88 Z1647 88),(R u88 Z1647 88)⟩,(R u113 Z2612 113),Z4172⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5603,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u109 Z1905 109),Z7378,(R u109 Z1905 109),(R u109 Z1905 109)⟩,(R u124 (R u106 Z2988 106) 124),Z4450⟩,⟨⟨(R Z1146 u70 70),(R (R Z6028 u64 64) u68 68),(R Z1146 u70 70),(R Z1146 u70 70)⟩,⟨(R u12 Z2251 12),(R (R Z7811 u64 64) u104 104),(R u12 Z2251 12),(R u12 Z2251 12)⟩,Z3333,Z5079⟩,⟨⟨(R u28 (R u12 Z1427 12) 28),Z6542,(R u28 (R u12 Z1427 12) 28),(R u28 (R u12 Z1427 12) 28)⟩,(R (R Z2460 u16 16) u64 64),Z3733,Z5223⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z5230,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u29 Z1474 29),Z6564,(R u29 Z1474 29),(R u29 Z1474 29)⟩,(R u80 Z2477 80),Z3758⟩,⟨⟨Z476,Z5433,Z476,Z476⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z6805 u64 64) u68 68),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u113 Z2617 113),Z4194⟩,⟨⟨Z883,Z5616,Z883,Z883⟩,⟨Z1936,Z7389,Z1936,Z1936⟩,(R u124 Z3026 124),Z4467⟩,⟨⟨(R Z1172 u24 24),(R Z6092 u70 70),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z2273,(R Z7826 u64 64),Z2273,Z2273⟩,Z3351,Z5089⟩⟩,⟨⟨⟨(R u1 Z38 1),Z5262,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u93 Z1498 93),(R Z6604 u104 104),(R u93 Z1498 93),(R u93 Z1498 93)⟩,(R u113 Z2513 113),Z3827⟩,⟨⟨Z550,Z5467,Z550,Z550⟩,⟨Z1761,(R (R (R Z6862 u64 64) u68 68) u104 104),Z1761,Z1761⟩,Z2731,Z4254⟩,⟨⟨Z957,Z5679,Z957,Z957⟩,⟨(R (R u103 (R Z2027 u71 71) 103) u104 104),(R Z7551 u64 64),(R (R u103 (R Z2027 u71 71) 103) u104 104),(R (R u103 (R Z2027 u71 71) 103) u104 104)⟩,(R u124 Z3081 124),Z4529⟩,⟨⟨(R u93 Z1286 93),Z6224,(R u93 Z1286 93),(R u93 Z1286 93)⟩,(R u109 Z2317 109),Z3460,Z5117⟩⟩,⟨⟨⟨(R u1 Z100 1),Z5335,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1553,Z6654,Z1553,Z1553⟩,(R u49 Z2531 49),Z3877⟩,⟨⟨(R u28 (R u12 Z585 12) 28),Z5521,(R u28 (R u12 Z585 12) 28),(R u28 (R u12 Z585 12) 28)⟩,⟨Z1822,(R Z7017 u70 70),Z1822,Z1822⟩,Z2787,Z4332⟩,⟨⟨(R u28 Z997 28),Z5774,(R u28 Z997 28),(R u28 Z997 28)⟩,⟨(R u106 Z2182 106),Z7735,(R u106 Z2182 106),(R u106 Z2182 106)⟩,(R (R u62 (R Z3179 u61 61) 62) u64 64),Z4588⟩,⟨⟨(R Z1356 u92 92),Z6350,(R Z1356 u92 92),(R Z1356 u92 92)⟩,(R u62 (R u45 Z2339 45) 62),Z3527,Z5148⟩⟩,⟨⟨⟨Z266,Z5376,Z266,Z266⟩,⟨(R u93 Z1592 93),(R Z6708 u64 64),(R u93 Z1592 93),(R u93 Z1592 93)⟩,(R u49 Z2579 49),Z4139⟩,⟨⟨(R u80 Z806 80),Z5558,(R u80 Z806 80),(R u80 Z806 80)⟩,⟨Z1838,Z7285,Z1838,Z1838⟩,(R u49 Z2895 49),Z4386⟩,⟨⟨Z1091,(R (R Z6000 u68 68) u104 104),Z1091,Z1091⟩,⟨Z2225,Z7777,Z2225,Z2225⟩,(R u124 Z3297 124),Z5061⟩,⟨⟨(R Z1409 u92 92),Z6426,(R Z1409 u92 92),(R Z1409 u92 92)⟩,(R u109 (R u103 Z2419 103) 109),Z3639,Z5203⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5238,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u93 Z1485 93),(R Z6572 u104 104),(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R u49 Z2493 49),Z3762⟩,⟨⟨Z502,Z5442,Z502,Z502⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z6817 u64 64) u68 68),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u56 Z2647 56),Z4207⟩,⟨⟨Z907,Z5642,Z907,Z907⟩,⟨Z1943,Z7495,Z1943,Z1943⟩,(R u124 Z3031 124),Z4475⟩,⟨⟨(R Z1200 u71 71),(R (R Z6168 u64 64) u71 71),(R Z1200 u71 71),(R Z1200 u71 71)⟩,⟨(R u124 (R u106 Z2280 106) 124),(R Z7847 u64 64),(R u124 (R u106 Z2280 106) 124),(R u124 (R u106 Z2280 106) 124)⟩,Z3359,Z5096⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5271,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u62 (R u29 Z1504 29) 62),(R Z6616 u104 104),(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,(R u113 Z2517 113),Z3845⟩,⟨⟨Z557,Z5476,Z557,Z557⟩,⟨Z1789,(R (R Z6868 u64 64) u68 68),Z1789,Z1789⟩,(R u62 (R u56 Z2748 56) 62),Z4270⟩,⟨⟨Z970,Z5708,Z970,Z970⟩,⟨(R u56 Z2044 56),(R Z7560 u64 64),(R u56 Z2044 56),(R u56 Z2044 56)⟩,(R u124 Z3089 124),Z4535⟩,⟨⟨Z1307,Z6240,Z1307,Z1307⟩,(R u109 Z2321 109),Z3467,Z5126⟩⟩,⟨⟨⟨(R u1 Z104 1),Z5343,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u29 Z1557 29),Z6668,(R u29 Z1557 29),(R u29 Z1557 29)⟩,(R u113 Z2551 113),Z3881⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z5527,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1826,(R (R Z7087 u71 71) u104 104),Z1826,Z1826⟩,(R u103 Z2830 103),Z4345⟩,⟨⟨(R u28 Z1004 28),Z5926,(R u28 Z1004 28),(R u28 Z1004 28)⟩,⟨(R u106 Z2186 106),(R (R Z7747 u64 64) u104 104),(R u106 Z2186 106),(R u106 Z2186 106)⟩,Z3211,Z4604⟩,⟨⟨Z1360,Z6368,Z1360,Z1360⟩,(R u109 (R u106 Z2362 106) 109),Z3540,Z5159⟩⟩,⟨⟨⟨Z314,Z5385,Z314,Z314⟩,⟨Z1604,(R Z6757 u68 68),Z1604,Z1604⟩,(R u49 Z2589 49),Z4147⟩,⟨⟨(R u80 (R u72 Z818 72) 80),Z5588,(R u80 (R u72 Z818 72) 80),(R u80 (R u72 Z818 72) 80)⟩,⟨Z1852,Z7325,Z1852,Z1852⟩,Z2946,Z4403⟩,⟨⟨(R Z1117 u24 24),(R Z6008 u68 68),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z2238,(R Z7797 u104 104),Z2238,Z2238⟩,Z3318,Z5067⟩,⟨⟨(R u28 Z1414 28),Z6436,(R u28 Z1414 28),(R u28 Z1414 28)⟩,(R u109 (R u103 Z2423 103) 109),Z3651,Z5211⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z5247,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u93 Z1489 93),Z6582,(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R u49 Z2502 49),Z3771⟩,⟨⟨(R Z506 u76 76),Z5449,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R Z1737 u42 42),(R Z6842 u68 68),(R Z1737 u42 42),(R Z1737 u42 42)⟩,(R u124 Z2668 124),Z4215⟩,⟨⟨Z926,Z5657,Z926,Z926⟩,⟨(R (R Z1972 u70 70) u104 104),(R Z7530 u64 64),(R (R Z1972 u70 70) u104 104),(R (R Z1972 u70 70) u104 104)⟩,(R u124 Z3035 124),Z4496⟩,⟨⟨(R u88 (R u72 Z1233 72) 88),Z6182,(R u88 (R u72 Z1233 72) 88),(R u88 (R u72 Z1233 72) 88)⟩,(R u45 Z2298 45),Z3382,Z5103⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5284,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u29 Z1508 29),Z6632,(R u29 Z1508 29),(R u29 Z1508 29)⟩,Z2522,Z3854⟩,⟨⟨(R Z562 u76 76),Z5502,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1800,(R (R Z6877 u64 64) u68 68),Z1800,Z1800⟩,(R u62 Z2754 62),Z4280⟩,⟨⟨Z984,Z5719,Z984,Z984⟩,⟨(R u109 (R u106 Z2116 106) 109),(R (R Z7611 u64 64) u104 104),(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,(R u124 (R Z3100 u92 92) 124),Z4552⟩,⟨⟨(R u28 Z1322 28),Z6268,(R u28 Z1322 28),(R u28 Z1322 28)⟩,(R u109 Z2325 109),Z3493,Z5132⟩⟩,⟨⟨⟨(R u12 Z161 12),Z5354,(R u12 Z161 12),(R u12 Z161 12)⟩,⟨(R u29 Z1567 29),Z6676,(R u29 Z1567 29),(R u29 Z1567 29)⟩,(R u113 Z2555 113),Z3886⟩,⟨⟨(R Z694 u16 16),Z5537,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1830,(R Z7153 u71 71),Z1830,Z1830⟩,(R u56 Z2841 56),Z4352⟩,⟨⟨(R u88 Z1022 88),(R Z5966 u68 68),(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨Z2197,(R Z7758 u64 64),Z2197,Z2197⟩,Z3242,Z4675⟩,⟨⟨(R u28 Z1369 28),Z6382,(R u28 Z1369 28),(R u28 Z1369 28)⟩,(R u45 Z2385 45),Z3613,Z5186⟩⟩,⟨⟨⟨(R u1 Z408 1),Z5418,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u88 Z1641 88),(R Z6770 u68 68),(R u88 Z1641 88),(R u88 Z1641 88)⟩,(R u113 Z2603 113),Z4167⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5598,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R Z1869 u68 68) u104 104),(R Z7372 u104 104),(R (R Z1869 u68 68) u104 104),(R (R Z1869 u68 68) u104 104)⟩,(R u124 Z2976 124),Z4435⟩,⟨⟨(R u88 Z1122 88),(R Z6020 u68 68),(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z2242,(R (R Z7802 u64 64) u104 104),Z2242,Z2242⟩,Z3325,Z5074⟩,⟨⟨(R u28 (R u12 Z1421 12) 28),Z6536,(R u28 (R u12 Z1421 12) 28),(R u28 (R u12 Z1421 12) 28)⟩,(R Z2457 u16 16),Z3718,Z5217⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5253,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u93 Z1493 93),Z6596,(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R u113 Z2507 113),Z3799⟩,⟨⟨(R u12 Z518 12),Z5458,(R u12 Z518 12),(R u12 Z518 12)⟩,⟨(R u106 Z1753 106),(R Z6850 u68 68),(R u106 Z1753 106),(R u106 Z1753 106)⟩,(R u113 Z2708 113),Z4235⟩,⟨⟨Z932,Z5667,Z932,Z932⟩,⟨(R u103 Z2015 103),(R Z7543 u104 104),(R u103 Z2015 103),(R u103 Z2015 103)⟩,Z3045,Z4515⟩,⟨⟨(R u88 (R u72 Z1244 72) 88),Z6212,(R u88 (R u72 Z1244 72) 88),(R u88 (R u72 Z1244 72) 88)⟩,(R u109 Z2313 109),Z3452,Z5109⟩⟩,⟨⟨⟨(R u1 Z90 1),Z5314,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u93 Z1531 93),Z6640,(R u93 Z1531 93),(R u93 Z1531 93)⟩,(R u49 Z2526 49),Z3868⟩,⟨⟨(R u28 (R u12 Z573 12) 28),Z5512,(R u28 (R u12 Z573 12) 28),(R u28 (R u12 Z573 12) 28)⟩,⟨Z1818,(R (R Z6958 u64 64) u70 70),Z1818,Z1818⟩,(R (R Z2782 u120 120) u126 126),Z4312⟩,⟨⟨Z989,Z5742,Z989,Z989⟩,⟨(R u106 Z2176 106),Z7625,(R u106 Z2176 106),(R u106 Z2176 106)⟩,(R u109 (R u93 Z3147 93) 109),Z4569⟩,⟨⟨Z1350,Z6280,Z1350,Z1350⟩,(R u62 (R u45 Z2332 45) 62),Z3500,Z5139⟩⟩,⟨⟨⟨(R (R Z244 u70 70) u71 71),Z5367,(R (R Z244 u70 70) u71 71),(R (R Z244 u70 70) u71 71)⟩,⟨(R u93 Z1582 93),(R Z6685 u64 64),(R u93 Z1582 93),(R u93 Z1582 93)⟩,Z2574,Z4126⟩,⟨⟨(R Z747 u16 16),Z5546,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1834,Z7183,Z1834,Z1834⟩,(R (R u56 (R Z2862 u24 24) 56) u64 64),Z4374⟩,⟨⟨(R u93 Z1070 93),(R Z5978 u68 68),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z2211,(R Z7769 u104 104),Z2211,Z2211⟩,Z3260,Z5057⟩,⟨⟨Z1403,Z6412,Z1403,Z1403⟩,(R u45 Z2398 45),Z3618,Z5197⟩⟩,⟨⟨⟨(R u12 Z460 12),Z5425,(R u12 Z460 12),(R u12 Z460 12)⟩,⟨(R u88 (R u80 Z1652 80) 88),(R Z6793 u68 68),(R u88 (R u80 Z1652 80) 88),(R u88 (R u80 Z1652 80) 88)⟩,(R u113 Z2613 113),Z4186⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5607,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u109 Z1906 109),Z7379,(R u109 Z1906 109),(R u109 Z1906 109)⟩,(R u106 Z2992 106),Z4451⟩,⟨⟨Z1148,(R (R Z6072 u70 70) u104 104),Z1148,Z1148⟩,⟨(R u12 Z2260 12),(R (R Z7817 u64 64) u104 104),(R u12 Z2260 12),(R u12 Z2260 12)⟩,Z3335,Z5082⟩,⟨⟨(R u28 (R u12 Z1430 12) 28),Z6544,(R u28 (R u12 Z1430 12) 28),(R u28 (R u12 Z1430 12) 28)⟩,(R (R Z2461 u16 16) u64 64),Z3735,Z5224⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z5234,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u29 Z1475 29),(R Z6566 u64 64),(R u29 Z1475 29),(R u29 Z1475 29)⟩,(R u80 Z2480 80),Z3759⟩,⟨⟨(R Z484 u42 42),Z5434,(R Z484 u42 42),(R Z484 u42 42)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6809 u68 68),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,Z2626,Z4198⟩,⟨⟨Z894,Z5619,Z894,Z894⟩,⟨Z1937,Z7390,Z1937,Z1937⟩,(R u124 Z3028 124),Z4469⟩,⟨⟨(R u88 Z1178 88),(R Z6116 u71 71),(R u88 Z1178 88),(R u88 Z1178 88)⟩,⟨(R u124 Z2274 124),Z7835,(R u124 Z2274 124),(R u124 Z2274 124)⟩,Z3352,Z5090⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5263,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u93 Z1499 93),(R Z6608 u104 104),(R u93 Z1499 93),(R u93 Z1499 93)⟩,(R u113 Z2514 113),Z3829⟩,⟨⟨Z551,Z5468,Z551,Z551⟩,⟨Z1765,(R Z6863 u68 68),Z1765,Z1765⟩,Z2734,Z4258⟩,⟨⟨Z959,Z5693,Z959,Z959⟩,⟨(R (R u103 (R Z2028 u71 71) 103) u104 104),Z7552,(R (R u103 (R Z2028 u71 71) 103) u104 104),(R (R u103 (R Z2028 u71 71) 103) u104 104)⟩,(R u124 Z3083 124),Z4530⟩,⟨⟨(R u93 Z1287 93),Z6228,(R u93 Z1287 93),(R u93 Z1287 93)⟩,(R u109 Z2318 109),Z3462,Z5118⟩⟩,⟨⟨⟨(R u1 Z101 1),Z5339,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u29 Z1554 29),Z6656,(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R u49 Z2532 49),Z3878⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z5522,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1823,(R Z7029 u70 70),Z1823,Z1823⟩,(R u56 Z2796 56),Z4334⟩,⟨⟨(R u28 Z998 28),Z5778,(R u28 Z998 28),(R u28 Z998 28)⟩,⟨(R u106 Z2183 106),(R Z7740 u64 64),(R u106 Z2183 106),(R u106 Z2183 106)⟩,(R (R u62 (R Z3180 u61 61) 62) u64 64),Z4599⟩,⟨⟨(R Z1357 u92 92),Z6352,(R Z1357 u92 92),(R Z1357 u92 92)⟩,(R u109 (R u106 Z2356 106) 109),Z3528,Z5151⟩⟩,⟨⟨⟨Z267,Z5377,Z267,Z267⟩,⟨(R u93 Z1593 93),(R Z6712 u64 64),(R u93 Z1593 93),(R u93 Z1593 93)⟩,(R u49 Z2586 49),Z4142⟩,⟨⟨(R u80 (R u72 Z811 72) 80),Z5576,(R u80 (R u72 Z811 72) 80),(R u80 (R u72 Z811 72) 80)⟩,⟨Z1841,Z7307,Z1841,Z1841⟩,(R u49 Z2902 49),Z4387⟩,⟨⟨Z1095,(R Z6002 u68 68),Z1095,Z1095⟩,⟨Z2235,(R Z7781 u64 64),Z2235,Z2235⟩,(R u124 Z3309 124),Z5062⟩,⟨⟨(R Z1410 u92 92),Z6428,(R Z1410 u92 92),(R Z1410 u92 92)⟩,(R u109 Z2420 109),Z3641,Z5208⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5241,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u93 Z1486 93),Z6574,(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R u49 Z2494 49),Z3763⟩,⟨⟨(R u106 Z503 106),Z5443,(R u106 Z503 106),(R u106 Z503 106)⟩,⟨Z1712,(R Z6839 u68 68),Z1712,Z1712⟩,(R Z2652 u60 60),Z4210⟩,⟨⟨Z920,Z5646,Z920,Z920⟩,⟨Z1945,Z7496,Z1945,Z1945⟩,(R u124 Z3032 124),Z4478⟩,⟨⟨(R u88 Z1228 88),Z6170,(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R u124 (R u106 Z2282 106) 124),(R Z7848 u64 64),(R u124 (R u106 Z2282 106) 124),(R u124 (R u106 Z2282 106) 124)⟩,Z3372,Z5097⟩⟩,⟨⟨⟨(R u1 Z43 1),Z5272,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u29 Z1505 29),(R (R Z6626 u64 64) u104 104),(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R u113 Z2518 113),Z3847⟩,⟨⟨(R Z559 u76 76),Z5480,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u103 Z1796 103),(R Z6869 u68 68),(R u103 Z1796 103),(R u103 Z1796 103)⟩,(R u62 (R u56 Z2749 56) 62),Z4271⟩,⟨⟨Z971,Z5711,Z971,Z971⟩,⟨(R u56 Z2047 56),(R Z7563 u64 64),(R u56 Z2047 56),(R u56 Z2047 56)⟩,(R u124 Z3090 124),Z4536⟩,⟨⟨(R u28 Z1309 28),Z6244,(R u28 Z1309 28),(R u28 Z1309 28)⟩,(R u109 Z2322 109),Z3488,Z5127⟩⟩,⟨⟨⟨(R u65 Z128 65),Z5347,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u29 Z1564 29),(R Z6670 u64 64),(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R u113 Z2552 113),Z3882⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z5531,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1827,(R (R Z7136 u64 64) u71 71),Z1827,Z1827⟩,(R u103 Z2832 103),Z4349⟩,⟨⟨Z1005,(R (R Z5960 u68 68) u71 71),Z1005,Z1005⟩,⟨(R u106 Z2187 106),Z7748,(R u106 Z2187 106),(R u106 Z2187 106)⟩,(R (R Z3232 u61 61) u64 64),Z4618⟩,⟨⟨(R u28 Z1363 28),Z6376,(R u28 Z1363 28),(R u28 Z1363 28)⟩,(R u109 Z2364 109),Z3589,Z5160⟩⟩,⟨⟨⟨Z317,Z5389,Z317,Z317⟩,⟨Z1606,(R Z6759 u68 68),Z1606,Z1606⟩,(R u49 Z2590 49),Z4151⟩,⟨⟨(R u80 Z819 80),Z5589,(R u80 Z819 80),(R u80 Z819 80)⟩,⟨(R Z1865 u104 104),(R Z7331 u64 64),(R Z1865 u104 104),(R Z1865 u104 104)⟩,(R u62 Z2953 62),Z4422⟩,⟨⟨(R Z1118 u24 24),(R Z6010 u68 68),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z2239,(R Z7798 u104 104),Z2239,Z2239⟩,Z3319,Z5068⟩,⟨⟨(R u28 (R u12 Z1416 12) 28),Z6440,(R u28 (R u12 Z1416 12) 28),(R u28 (R u12 Z1416 12) 28)⟩,(R u109 Z2424 109),Z3653,Z5212⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z5248,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u93 Z1490 93),Z6584,(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R u49 Z2504 49),Z3773⟩,⟨⟨Z512,Z5453,Z512,Z512⟩,⟨(R u106 Z1749 106),(R (R Z6847 u64 64) u68 68),(R u106 Z1749 106),(R u106 Z1749 106)⟩,(R u124 Z2669 124),Z4219⟩,⟨⟨Z927,Z5658,Z927,Z927⟩,⟨(R (R Z1974 u70 70) u104 104),(R Z7531 u104 104),(R (R Z1974 u70 70) u104 104),(R (R Z1974 u70 70) u104 104)⟩,Z3038,Z4510⟩,⟨⟨(R u88 (R u72 Z1235 72) 88),Z6184,(R u88 (R u72 Z1235 72) 88),(R u88 (R u72 Z1235 72) 88)⟩,(R u45 Z2301 45),Z3385,Z5104⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5298,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u62 (R u29 Z1509 29) 62),Z6634,(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,(R u49 Z2523 49),Z3855⟩,⟨⟨(R Z563 u76 76),Z5509,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u103 Z1808 103),(R (R Z6880 u64 64) u68 68),(R u103 Z1808 103),(R u103 Z1808 103)⟩,Z2770,Z4294⟩,⟨⟨Z985,Z5720,Z985,Z985⟩,⟨(R u109 Z2121 109),Z7613,(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R u124 (R Z3102 u92 92) 124),Z4556⟩,⟨⟨(R u28 Z1323 28),Z6272,(R u28 Z1323 28),(R u28 Z1323 28)⟩,(R u109 Z2326 109),Z3495,Z5133⟩⟩,⟨⟨⟨(R Z164 u8 8),Z5358,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u29 Z1568 29),Z6678,(R u29 Z1568 29),(R u29 Z1568 29)⟩,(R u113 Z2556 113),Z4122⟩,⟨⟨(R Z695 u16 16),Z5541,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1831,(R Z7165 u71 71),Z1831,Z1831⟩,(R u56 Z2843 56),Z4366⟩,⟨⟨(R u88 Z1028 88),(R Z5968 u68 68),(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨Z2198,Z7760,Z2198,Z2198⟩,Z3246,Z4691⟩,⟨⟨Z1375,Z6386,Z1375,Z1375⟩,(R u45 Z2386 45),Z3614,Z5193⟩⟩,⟨⟨⟨(R u65 Z434 65),Z5419,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u80 Z1642 80),(R Z6772 u68 68),(R u80 Z1642 80),(R u80 Z1642 80)⟩,(R u113 Z2604 113),Z4170⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5599,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R Z1870 u68 68) u104 104),(R (R Z7376 u64 64) u104 104),(R (R Z1870 u68 68) u104 104),(R (R Z1870 u68 68) u104 104)⟩,(R u124 (R u106 Z2986 106) 124),Z4436⟩,⟨⟨(R u88 Z1132 88),(R Z6024 u68 68),(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨Z2247,(R (R Z7807 u64 64) u104 104),Z2247,Z2247⟩,Z3328,Z5075⟩,⟨⟨(R u28 Z1424 28),(R Z6538 u104 104),(R u28 Z1424 28),(R u28 Z1424 28)⟩,(R (R Z2458 u16 16) u64 64),Z3719,Z5221⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z5257,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u93 Z1494 93),(R Z6598 u64 64),(R u93 Z1494 93),(R u93 Z1494 93)⟩,(R u113 Z2509 113),Z3800⟩,⟨⟨(R u12 Z519 12),Z5459,(R u12 Z519 12),(R u12 Z519 12)⟩,⟨(R u106 Z1755 106),(R (R Z6855 u64 64) u68 68),(R u106 Z1755 106),(R u106 Z1755 106)⟩,(R u113 Z2713 113),Z4250⟩,⟨⟨Z933,Z5671,Z933,Z933⟩,⟨(R (R u103 Z2024 103) u104 104),(R Z7544 u104 104),(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,Z3051,Z4517⟩,⟨⟨(R (R u88 Z1249 88) u120 120),Z6214,(R (R u88 Z1249 88) u120 120),(R (R u88 Z1249 88) u120 120)⟩,(R u109 Z2314 109),Z3455,Z5110⟩⟩,⟨⟨⟨(R u1 Z91 1),Z5318,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u93 Z1532 93),Z6644,(R u93 Z1532 93),(R u93 Z1532 93)⟩,(R u49 Z2528 49),Z3873⟩,⟨⟨(R u28 (R u12 Z575 12) 28),Z5515,(R u28 (R u12 Z575 12) 28),(R u28 (R u12 Z575 12) 28)⟩,⟨Z1819,(R (R Z6970 u64 64) u70 70),Z1819,Z1819⟩,(R Z2783 u120 120),Z4318⟩,⟨⟨(R u28 Z991 28),Z5746,(R u28 Z991 28),(R u28 Z991 28)⟩,⟨(R u106 Z2177 106),(R Z7626 u64 64),(R u106 Z2177 106),(R u106 Z2177 106)⟩,(R u109 (R u93 Z3150 93) 109),Z4571⟩,⟨⟨Z1353,Z6284,Z1353,Z1353⟩,(R u45 Z2333 45),Z3501,Z5142⟩⟩,⟨⟨⟨Z256,Z5368,Z256,Z256⟩,⟨(R u93 Z1583 93),Z6696,(R u93 Z1583 93),(R u93 Z1583 93)⟩,Z2575,Z4127⟩,⟨⟨(R Z748 u16 16),Z5550,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1835,(R Z7207 u104 104),Z1835,Z1835⟩,(R (R u56 (R Z2864 u24 24) 56) u64 64),Z4377⟩,⟨⟨(R u93 Z1076 93),(R Z5980 u68 68),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z2212,(R Z7770 u104 104),Z2212,Z2212⟩,Z3261,Z5058⟩,⟨⟨Z1406,Z6416,Z1406,Z1406⟩,(R u109 Z2409 109),Z3619,Z5198⟩⟩,⟨⟨⟨Z465,Z5426,Z465,Z465⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z6798 u68 68) u104 104),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u113 Z2614 113),Z4187⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5608,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u109 (R u103 Z1911 103) 109),(R Z7382 u64 64),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,Z2999,Z4452⟩,⟨⟨Z1160,(R Z6080 u70 70),Z1160,Z1160⟩,⟨(R u106 Z2269 106),Z7818,(R u106 Z2269 106),(R u106 Z2269 106)⟩,Z3337,Z5083⟩,⟨⟨(R u29 Z1468 29),Z6548,(R u29 Z1468 29),(R u29 Z1468 29)⟩,(R u80 Z2468 80),Z3739,Z5225⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20523 ok20523)
