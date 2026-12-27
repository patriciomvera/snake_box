import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s14679 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 7305577260705321746440) (lf 90117) (lf 90117)) (lf 35737416572945) (lf 16040927463) (lf 131952334995520)) (node (node (lf 92919001391241) (lf 82472901722126) (lf 92919001391241) (lf 92919001391241)) (lf 1026932878649893058) (lf 135805122822326) (lf 1008889885857513496)) (node (node (lf 47832447000599) (lf 135252279214136) (lf 47832447000599) (lf 47832447000599)) (lf 1974417) (lf 3391797) (lf 10603724830)) (node (node (lf 8486322024707295297670) (lf 140750776483888) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 6510338079) (lf 9664225296) (lf 1080959575597416494))) (node (node (node (lf 872488965) (lf 6125057697579801018376) (lf 872488965) (lf 872488965)) (lf 93696104730989123407855638) (lf 8855486620552901755048) (lf 14362001475)) (node (node (lf 81000834017446539126980612) (lf 118756785651726) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (lf 1477237857281671176) (lf 3449251) (lf 86864371630108)) (node (node (lf 31337759285257) (lf 16510550134) (lf 31337759285257) (lf 31337759285257)) (lf 12544308438262509764628) (lf 3342661) (lf 1008898681950699560)) (node (node (lf 57728185999397) (lf 1062968272603676742) (lf 57728185999397) (lf 57728185999397)) (lf 15101305049) (lf 100066497314844) (lf 112162400469046))) (node (node (node (lf 13221601413) (lf 140746615554056) (lf 13221601413) (lf 13221601413)) (lf 4362543145) (lf 13503521126143666995246) (lf 79168327221264)) (node (node (lf 11745222795) (lf 10066722838) (lf 11745222795) (lf 11745222795)) (lf 15638143177) (lf 3408145) (lf 11677319196)) (node (node (lf 1279038238836817932) (lf 118758262046756) (lf 1279038238836817932) (lf 1279038238836817932)) (lf 9076798002144061472918) (lf 3440993) (lf 131948911951916)) (node (lf 1044928033423917192) (lf 1925315) (lf 900812295390167080) (lf 117661166649416))) (node (node (node (lf 11208302727) (lf 82472767504396) (lf 11208302727) (lf 11208302727)) (lf 1441187619047669808) (lf 17248952557) (lf 918813493921579024)) (node (node (lf 10134659219) (lf 101166210285606) (lf 10134659219) (lf 10134659219)) (lf 1663175) (lf 3522847) (lf 688156)) (node (node (lf 88255274378863047984037892) (lf 1153029267886997542) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 1827037) (lf 3342703) (lf 14362001452)) (node (lf 11745411214) (lf 15638241477) (lf 11678277678) (lf 13288562758)))) (node (node (node (node (lf 1138821) (lf 8781325793804024987656) (lf 1138821) (lf 1138821)) (lf 3691421747) (lf 16577847527) (lf 13423370312)) (node (node (lf 7379454317793297612932) (lf 91268994875406) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 1026932878448541828) (lf 7852597305) (lf 10200973336)) (node (node (lf 100615985504407) (lf 127556503011396) (lf 100615985504407) (lf 100615985504407)) (lf 16175079569) (lf 3391803) (lf 1080950779504394270)) (node (node (lf 22542605918217) (lf 135254426697776) (lf 22542605918217) (lf 22542605918217)) (lf 15101321375) (lf 89620398571544) (lf 12214255668))) (node (node (node (lf 1409392645) (lf 8781388844198808289288) (lf 1409392645) (lf 1409392645)) (lf 1107986675685179542) (lf 1925227) (lf 16107724912)) (node (node (lf 112159850864778) (lf 1153030365788028942) (lf 112159850864778) (lf 112159850864778)) (lf 14564270279) (lf 3178761) (lf 1080950779503951900)) (node (node (lf 101715094462601) (lf 17181769832) (lf 101715094462601) (lf 101715094462601)) (lf 119311441748167) (lf 3293511) (lf 117659019165736)) (node (node (lf 101716168335525) (lf 140751985492038) (lf 101716168335525) (lf 101716168335525)) (lf 827459) (lf 13086916636) (lf 131953610063926))) (node (node (node (lf 1006706695) (lf 8707754990291166740488) (lf 1006706695) (lf 1006706695)) (lf 516147) (lf 1974385) (lf 1080943082922672144)) (node (node (lf 1187857) (lf 127553416003606) (lf 1187857) (lf 1187857)) (lf 1679563) (lf 3211543) (lf 426012)) (node (node (lf 10551960982613777399822) (lf 972886382169604132) (lf 10551960982613777399822) (lf 10551960982613777399822)) (lf 123709622395033) (lf 3539297) (lf 5637668908)) (node (lf 59926403964965) (lf 1876069) (lf 3490021411) (lf 117661435084876))) (node (node (node (lf 11208417415) (lf 101164465455116) (lf 11208417415) (lf 11208417415)) (lf 565315) (lf 7852679221) (lf 9664200720)) (node (node (lf 46731190542357) (lf 135251071254566) (lf 46731190542357) (lf 46731190542357)) (lf 1958031) (lf 3260709) (lf 86864908615710)) (node (node (lf 1026913085091496068) (lf 1153030367398641702) (lf 1026913085091496068) (lf 1026913085091496068)) (lf 1827019) (lf 3252619) (lf 11677368366)) (node (lf 35737416622125) (lf 16443547845) (lf 10939433012) (lf 5460875831733246869512)))) (node (node (node (node (lf 1138823) (lf 101164197019656) (lf 1138823) (lf 1138823)) (lf 11363716797751741530132) (lf 7584161895) (lf 13691543628)) (node (node (lf 1006739467) (lf 127552879132686) (lf 1006739467) (lf 1006739467)) (lf 98531217821732469624815622) (lf 17248919773) (lf 918817892505059352)) (node (node (lf 6715326495144419672198) (lf 17181474884) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 7718215763) (lf 3440961) (lf 131951999451166)) (node (node (lf 57727649128487) (lf 1153056756886061112) (lf 57727649128487) (lf 57727649128487)) (lf 1843297) (lf 1008895936929988632) (lf 13422362676))) (node (node (node (lf 4630683653) (lf 7305658325498614562824) (lf 4630683653) (lf 4630683653)) (lf 3825655861) (lf 13429734148749317144620) (lf 1008885487810871312)) (node (node (lf 25839664226315) (lf 91269397528596) (lf 25839664226315) (lf 25839664226315)) (lf 119310502125705) (lf 3326217) (lf 3490021404)) (node (node (lf 119307280490633) (lf 17181818990) (lf 119307280490633) (lf 119307280490633)) (lf 119311441649815) (lf 3391829) (lf 963865983540641836)) (node (node (lf 128105521160359) (lf 1153056757825585222) (lf 128105521160359) (lf 128105521160359)) (lf 1990885) (lf 548892) (lf 123151745450048))) (node (node (node (lf 1543626759) (lf 1044953869933412360) (lf 1543626759) (lf 1543626759)) (lf 11585104751532353863706) (lf 1657386792662138928) (lf 783705505637187600)) (node (node (lf 26939175837705) (lf 101166076067876) (lf 26939175837705) (lf 26939175837705)) (lf 12249052438445024641036) (lf 3375389) (lf 131948912050204)) (node (node (lf 14899470478) (lf 1153030367264423972) (lf 14899470478) (lf 14899470478)) (lf 119311374549144) (lf 3309929) (lf 524332)) (node (lf 59926403915789) (lf 7047258149) (lf 123156241842220) (lf 15033172052))) (node (node (node (lf 40133852274697) (lf 129751768203276) (lf 40133852274697) (lf 40133852274697)) (lf 1614019) (lf 7986667575) (lf 9664364560)) (node (node (lf 83418980840614172431630340) (lf 1769520) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (lf 1843405) (lf 3211559) (lf 10603560990)) (node (node (lf 88859811120685952419553314) (lf 118759604289584) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (lf 6510321741) (lf 3187075) (lf 963865983540789294)) (node (lf 62126769446959) (lf 7449944167) (lf 1597492) (lf 7305550239107557474312)))) (node (node (node (node (lf 1335435) (lf 129751499767816) (lf 1335435) (lf 1335435)) (lf 65424767508519) (lf 128108474212521) (lf 1335380)) (node (node (lf 42333143965709) (lf 17181032462) (lf 42333143965709) (lf 42333143965709)) (lf 57729259987013) (lf 17248944352) (lf 117657945423896)) (node (node (lf 1253401) (lf 15571026024) (lf 1253401) (lf 1253401)) (lf 12544308438262509879364) (lf 3547567) (lf 6715398561528040243240)) (node (node (lf 31339370061861) (lf 140751985475652) (lf 31339370061861) (lf 31339370061861)) (lf 23623114846) (lf 13087473688) (lf 16107044916))) (node (node (node (lf 11074084997) (lf 882780298319101960) (lf 11074084997) (lf 11074084997)) (lf 35737953542185) (lf 16175177933) (lf 711647911599128592)) (node (node (lf 96217938927759) (lf 129752305074196) (lf 96217938927759) (lf 96217938927759)) (lf 13490495625) (lf 3293453) (lf 360476)) (node (node (lf 7969822186296669536392) (lf 6789149506826970382372) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 135804116066455) (lf 3391835) (lf 4295393324)) (node (node (lf 128104447385737) (lf 1153055660595642472) (lf 128104447385737) (lf 128104447385737)) (lf 1990887) (lf 918823944785068062) (lf 15033172032))) (node (node (node (lf 4764917767) (lf 9003074032256896827400) (lf 4764917767) (lf 4764917767)) (lf 4228309039) (lf 16175194345) (lf 79169132593168)) (node (node (lf 9731956877) (lf 129753378816036) (lf 9731956877) (lf 9731956877)) (lf 13758931085) (lf 3490077) (lf 963882476215304220)) (node (node (lf 1351843) (lf 118758396264486) (lf 1351843) (lf 1351843)) (lf 761939) (lf 3162479) (lf 1008918473160097836)) (node (lf 61026184060967) (lf 7852564517) (lf 1597484) (lf 9396248588))) (node (node (node (lf 92919001325703) (lf 972867688861040652) (lf 92919001325703) (lf 92919001325703)) (lf 46734412161093) (lf 135805928259798) (lf 10200776728)) (node (node (lf 10000416900) (lf 2097200) (lf 10000416900) (lf 10000416900)) (lf 1974473) (lf 3457325) (lf 1080950779504132126)) (node (node (lf 100617059377319) (lf 1044942872669356080) (lf 100617059377319) (lf 100617059377319)) (lf 15101305037) (lf 89619861700624) (lf 109962840309806)) (node (lf 62125695672361) (lf 7449927751) (lf 1008906383028650038) (lf 9002650693891923230728))))) (node (node (node (node (node (lf 548871) (lf 8707529810309797806088) (lf 548871) (lf 548871)) (lf 62125695639569) (lf 16577798375) (lf 1335360)) (node (node (lf 110512261243017) (lf 7231799294908138962958) (lf 110512261243017) (lf 110512261243017)) (lf 918844288368394372) (lf 7986913385) (lf 10200907800)) (node (node (lf 47832447049751) (lf 17181376568) (lf 47832447049751) (lf 47832447049751)) (lf 13758963857) (lf 3424565) (lf 109961766567966)) (node (node (lf 1384489) (lf 129756868476976) (lf 1384489) (lf 1384489)) (lf 6376054815) (lf 13087408144) (lf 11677630510))) (node (node (node (lf 1409359877) (lf 738665108900970504) (lf 1409359877) (lf 1409359877)) (lf 101717107859607) (lf 1049465172316979368) (lf 14362894422)) (node (node (lf 79174300680324) (lf 1153029266276384782) (lf 79174300680324) (lf 79174300680324)) (lf 119310502125765) (lf 3482023) (lf 86864908501020)) (node (node (lf 1261038683667218452) (lf 2097368) (lf 1261038683667218452) (lf 1261038683667218452)) (lf 1761367) (lf 3162439) (lf 1080956277062369320)) (node (node (lf 57727112224777) (lf 1071975471858434118) (lf 57727112224777) (lf 57727112224777)) (lf 17248821469) (lf 10939269148) (lf 1008906378532257846))) (node (node (node (lf 11074183301) (lf 972885280778911752) (lf 11074183301) (lf 11074183301)) (lf 4362543129) (lf 16175194287) (lf 79169132527632)) (node (node (lf 10671480967) (lf 101165136543766) (lf 10671480967) (lf 10671480967)) (lf 14564270217) (lf 3457297) (lf 112155286732828)) (node (node (lf 1279072873654468628) (lf 1044925280483147812) (lf 1279072873654468628) (lf 1279072873654468628)) (lf 9076798001593970114710) (lf 3473761) (lf 426028)) (node (lf 1044936279962468488) (lf 1990851) (lf 1080956280485314600) (lf 123158724870216))) (node (node (node (lf 13355786375) (lf 90169349013516) (lf 13355786375) (lf 13355786375)) (lf 175926223028280) (lf 17248952553) (lf 79170474868752)) (node (node (lf 14161191059) (lf 107763280150566) (lf 14161191059) (lf 14161191059)) (lf 1958087) (lf 3178789) (lf 14362001436)) (node (node (lf 88255274414891845003001860) (lf 972886382303821862) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (lf 1810643) (lf 3457393) (lf 15033172012)) (node (lf 15973343398) (lf 15638241445) (lf 11677491246) (lf 1769595)))) (node (node (node (node (lf 1204357) (lf 90169080578056) (lf 1204357) (lf 1204357)) (lf 31339638464533) (lf 16040911015) (lf 112163272949836)) (node (node (lf 7379454317793767399558) (lf 101164599672846) (lf 7379454317793767399558) (lf 7379454317793767399558)) (lf 1630279) (lf 206716105818168) (lf 100065759117336)) (node (node (lf 118208171548823) (lf 129755526299716) (lf 118208171548823) (lf 118208171548823)) (lf 1080987069563076752) (lf 3350935) (lf 10603888670)) (node (node (lf 57727112241189) (lf 972886383511781432) (lf 57727112241189) (lf 57727112241189)) (lf 1827031) (lf 89620398637080) (lf 112155286831156))) (node (node (node (lf 2483134469) (lf 9002749773083725561864) (lf 2483134469) (lf 2483134469)) (lf 135252212498582) (lf 7449976939) (lf 83572547584016)) (node (node (lf 112159649513604) (lf 1071975468100337678) (lf 112159649513604) (lf 112159649513604)) (lf 15638012103) (lf 3211529) (lf 10603446300)) (node (node (lf 119307280507017) (lf 135255768875116) (lf 119307280507017) (lf 119307280507017)) (lf 119311441748119) (lf 3342663) (lf 123156577386536)) (node (node (lf 92919941079177) (lf 9003074066341757288518) (lf 92919941079177) (lf 92919941079177)) (lf 876647) (lf 117658683621404) (lf 13422362688))) (node (node (node (lf 1543577607) (lf 8781541966586139164680) (lf 1543577607) (lf 1543577607)) (lf 516139) (lf 62129856946225) (lf 9664036880)) (node (node (lf 9346855575561) (lf 135249997512726) (lf 9346855575561) (lf 9346855575561)) (lf 1663115) (lf 3293463) (lf 12214255644)) (node (node (lf 10671538318) (lf 8707755005684329529380) (lf 10671538318) (lf 10671538318)) (lf 123159866687688) (lf 3342691) (lf 117653516058668)) (node (lf 26941055082509) (lf 7315726437) (lf 10939170860) (lf 123158993305676))) (node (node (node (lf 13355901063) (lf 107761535320076) (lf 13355901063) (lf 13355901063)) (lf 581699) (lf 7852564533) (lf 109960827043856)) (node (node (lf 46732801155093) (lf 17181229094) (lf 46732801155093) (lf 46732801155093)) (lf 16040648847) (lf 3309861) (lf 86865713922078)) (node (node (lf 125355399856260) (lf 1071975469710950438) (lf 125355399856260) (lf 125355399856260)) (lf 1728715) (lf 3277175) (lf 8264961095818015064110)) (node (lf 26941189365777) (lf 16443547813) (lf 123156241842228) (lf 5534662808028219293704)))) (node (node (node (node (lf 1204359) (lf 107761266884616) (lf 1204359) (lf 1204359)) (lf 11363716797751741415444) (lf 7584161865) (lf 13690830915)) (node (node (lf 9597722763) (lf 129751902421006) (lf 9597722763) (lf 9597722763)) (lf 12027736550504384708614) (lf 2105581) (lf 112160387203096)) (node (node (lf 7896026205551489900690) (lf 14497136710) (lf 7896026205551489900690) (lf 7896026205551489900690)) (lf 16309215443) (lf 3473729) (lf 92363272060968)) (node (node (lf 31338833174537) (lf 972886384317087812) (lf 31338833174537) (lf 31338833174537)) (lf 193520556818524) (lf 1080953530968047640) (lf 1080976068271767604))) (node (node (node (lf 4630814725) (lf 972868788104249352) (lf 4630814725) (lf 4630814725)) (lf 35737953558553) (lf 110016382146554406048989228) (lf 9663905808)) (node (node (lf 25840603766799) (lf 9932505108) (lf 25840603766799) (lf 25840603766799)) (lf 128106595147913) (lf 3178765) (lf 4295327772)) (node (node (lf 119309428007061) (lf 135256305746036) (lf 119309428007061) (lf 119309428007061)) (lf 135804116164807) (lf 3424597) (lf 1008901980485435436)) (node (node (lf 128104447402121) (lf 140753059381352) (lf 128104447402121) (lf 128104447402121)) (lf 1876163) (lf 1597468) (lf 131948912214080))) (node (node (node (lf 2617368583) (lf 1062968268442927112) (lf 2617368583) (lf 2617368583)) (lf 4362592311) (lf 1657386792527921200) (lf 8264925050528321617936)) (node (node (lf 1225005488064806924) (lf 107763145932836) (lf 1225005488064806924) (lf 1225005488064806924)) (lf 13758980293) (lf 3391773) (lf 524316)) (node (node (lf 122056462221454) (lf 1062968270321975332) (lf 122056462221454) (lf 122056462221454)) (lf 1008925627905540248) (lf 3342697) (lf 1080973869248479276)) (node (lf 11068532859376786292748) (lf 7315693637) (lf 131952334995500) (lf 123159664394326))) (node (node (node (lf 79790579942186610048679940) (lf 134149814779916) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 1630403) (lf 13798700558169410289718) (lf 117657408552976)) (node (node (lf 83572884127876) (lf 15570108464) (lf 83572884127876) (lf 83572884127876)) (lf 1974477) (lf 3227943) (lf 95668115193886)) (node (node (lf 88859811084653856798556166) (lf 1044936275599491120) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 6510321693) (lf 3219847) (lf 1008901980485582894)) (node (lf 62125695688721) (lf 7047274567) (lf 100066497396790) (lf 972855593964519432)))) (node (node (node (node (lf 1597579) (lf 130851011411976) (lf 1597579) (lf 1597579)) (lf 65424767508503) (lf 132506789159081) (lf 688195)) (node (node (lf 42334217707533) (lf 7305649321597894688782) (lf 42334217707533) (lf 42334217707533)) (lf 40136939708425) (lf 3162371) (lf 8855446045267516456984)) (node (node (lf 13745439023113) (lf 15839461484) (lf 13745439023113) (lf 13745439023113)) (lf 12544200348022960848916) (lf 3178821) (lf 900812289283096616)) (node (node (lf 26940786647049) (lf 1153051260133146692) (lf 26940786647049) (lf 26940786647049)) (lf 23623114844) (lf 89620801110044) (lf 1008906378532094006))) (node (node (node (lf 13221568645) (lf 891787497708060680) (lf 13221568645) (lf 13221568645)) (lf 35737953542169) (lf 1080994218402152652) (lf 86871082516496)) (node (node (lf 10671497359) (lf 135249863294996) (lf 10671497359) (lf 10671497359)) (lf 128107668906181) (lf 3211535) (lf 95661806960668)) (node (node (lf 972878684850667656) (lf 7305658340891777351716) (lf 972878684850667656) (lf 972878684850667656)) (lf 8191327264458147414166) (lf 3318163) (lf 112155286732844)) (node (node (lf 128105521160329) (lf 1153056760107286632) (lf 128105521160329) (lf 128105521160329)) (lf 1892547) (lf 10940039198) (lf 16107044928))) (node (node (node (lf 4765048839) (lf 9003083039456151584776) (lf 4765048839) (lf 4765048839)) (lf 4228309023) (lf 17248952559) (lf 918813493921480720)) (node (node (lf 9731956873) (lf 135250937036836) (lf 9731956873) (lf 9731956873)) (lf 14832738445) (lf 3522845) (lf 1008918473160097820)) (node (node (lf 1368227) (lf 1044926379994775590) (lf 1368227) (lf 1368227)) (lf 1007711) (lf 3244399) (lf 13690830892)) (node (lf 61026184060943) (lf 6778560549) (lf 95668450885678) (lf 11006861348))) (node (node (node (lf 110511187370119) (lf 118756651433996) (lf 110511187370119) (lf 110511187370119)) (lf 97926681079912863791333380) (lf 135805928259766) (lf 86871619387416)) (node (node (lf 10201768068) (lf 108863999754296) (lf 10201768068) (lf 10201768068)) (lf 1646737) (lf 3178801) (lf 10603626526)) (node (node (lf 6715398561535624495238) (lf 140750642249776) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 1843421) (lf 89619861864464) (lf 8265060175009817395246)) (node (lf 35737416605713) (lf 7449927719) (lf 1080963977066709046) (lf 9076437670186895654920))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 8781316786604770230280) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 62126769446929) (lf 15638257863) (lf 548928)) (node (node (lf 7379382255801213173892) (lf 7305586271203111387150) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 8412634141899923931268) (lf 7986913337) (lf 95667712540696)) (node (node (lf 84023517546404981246148614) (lf 108864805060676) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 15101173905) (lf 3424567) (lf 918821191039942686)) (node (node (lf 26940786663461) (lf 130856380121136) (lf 26940786663461) (lf 26940786663461)) (lf 15101321431) (lf 89620398440472) (lf 117659421818926))) (node (node (node (lf 2483101701) (lf 7305649318299359805448) (lf 2483101701) (lf 2483101701)) (lf 101167352037526) (lf 1080992019110232232) (lf 15033172035)) (node (node (lf 918813498284261508) (lf 972886380693209102) (lf 918813498284261508) (lf 918813498284261508)) (lf 128106595147973) (lf 3514795) (lf 86865713807388)) (node (node (lf 1261038683667202056) (lf 130857453863016) (lf 1261038683667202056) (lf 1261038683667202056)) (lf 65426780905495) (lf 3211591) (lf 900812290088566824)) (node (node (lf 57728186064937) (lf 1098997069622706246) (lf 57728186064937) (lf 57728186064937)) (lf 17248821465) (lf 112161125400604) (lf 117659958689846))) (node (node (node (lf 13221666949) (lf 1153029265873731592) (lf 13221666949) (lf 13221666949)) (lf 101717107875993) (lf 16040911023) (lf 900799095143497744)) (node (node (lf 11745353871) (lf 107762206408726) (lf 11745353871) (lf 11745353871)) (lf 15638012041) (lf 3277077) (lf 5637570588)) (node (node (lf 1279072873654468620) (lf 8560118002699601379364) (lf 1279072873654468620) (lf 1279072873654468620)) (lf 123709622509721) (lf 3490145) (lf 12214255660)) (node (lf 1044936279962452104) (lf 1990819) (lf 11275624488) (lf 131954818023496))) (node (node (node (lf 10134610055) (lf 91268860657676) (lf 10134610055) (lf 10134610055)) (lf 175926223028272) (lf 16443662547) (lf 1008885487811166224)) (node (node (lf 14161207443) (lf 14496874534) (lf 14161207443) (lf 14161207443)) (lf 1630351) (lf 3195173) (lf 15033171996)) (node (node (lf 92370051022980) (lf 8707755006783841157158) (lf 92370051022980) (lf 92370051022980)) (lf 1810635) (lf 3482023) (lf 16107044908)) (node (lf 15973343374) (lf 16443613413) (lf 10939269172) (lf 16509788278)))) (node (node (node (node (lf 1335429) (lf 91268592222216) (lf 1335429) (lf 1335429)) (lf 64325255864357) (lf 16577781959) (lf 1008918477656555596)) (node (node (lf 7379454317793767399556) (lf 107761669537806) (lf 7379454317793767399556) (lf 7379454317793767399556)) (lf 47833655336967) (lf 206715971502136) (lf 10201071640)) (node (node (lf 118209782161559) (lf 130855037943876) (lf 118209782161559) (lf 118209782161559)) (lf 1728595) (lf 3375425) (lf 117658348077086)) (node (node (lf 31339370061863) (lf 1153049060304551992) (lf 31339370061863) (lf 31339370061863)) (lf 14967038111) (lf 918823944382414872) (lf 123151745286196))) (node (node (node (lf 4630618117) (lf 1153011673687425032) (lf 4630618117) (lf 4630618117)) (lf 1515577) (lf 16040960235) (lf 79168327090192)) (node (node (lf 112159850864772) (lf 140751985033230) (lf 112159850864772) (lf 112159850864772)) (lf 13490512009) (lf 3227913) (lf 11274616860)) (node (node (lf 119309428007063) (lf 17181802604) (lf 119309428007063) (lf 119309428007063)) (lf 122610110881991) (lf 3457353) (lf 95661806960684)) (node (node (lf 128104447402149) (lf 1153051260267364422) (lf 128104447402149) (lf 128104447402149)) (lf 106994141370981130044981282) (lf 123156241842204) (lf 112155823800384))) (node (node (node (lf 2617319431) (lf 9002902895471056437256) (lf 2617319431) (lf 2617319431)) (lf 516123) (lf 62129856913457) (lf 783705504295010320)) (node (node (lf 26939175854093) (lf 91270471270436) (lf 26939175854093) (lf 26939175854093)) (lf 1679437) (lf 3424537) (lf 112155286831132)) (node (node (lf 122056462221454) (lf 8781541981979301953572) (lf 122056462221454) (lf 122056462221454)) (lf 1008925627905540248) (lf 3178857) (lf 123151745286188)) (node (lf 59926672416805) (lf 7852597349) (lf 10939269164) (lf 131955086458956))) (node (node (node (lf 13356032135) (lf 14496661516) (lf 13356032135) (lf 13356032135)) (lf 614467) (lf 7852433461) (lf 8265060158517142978576)) (node (node (lf 46731190509573) (lf 12348489776) (lf 46731190509573) (lf 46731190509573)) (lf 1071978770662473870) (lf 3326245) (lf 918821190502809630)) (node (node (lf 1368103) (lf 140751985229862) (lf 1368103) (lf 1368103)) (lf 122060556353738) (lf 3424633) (lf 100067235512366)) (node (lf 62125695688749) (lf 15369543845) (lf 131952334995508) (lf 6051171642093026263048)))) (node (node (node (node (lf 1335431) (lf 14496628744) (lf 1335431) (lf 1335431)) (lf 1499191) (lf 108807456308923179341512744) (lf 13691805772)) (node (node (lf 13624254603) (lf 130851414065166) (lf 13624254603) (lf 13624254603)) (lf 8486466154191170060422) (lf 140753864851676) (lf 1008889885857841176)) (node (node (lf 7896026202252887867526) (lf 135253218738246) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 1089988771729391762) (lf 3506497) (lf 1008898681950535720)) (node (node (lf 57728185999399) (lf 1153030369411907652) (lf 57728185999399) (lf 57728185999399)) (lf 193520556818524) (lf 10939990040) (lf 14362001460))) (node (node (node (lf 9463472261) (lf 9002758780282980319240) (lf 9463472261) (lf 9463472261)) (lf 4362543159) (lf 16175177963) (lf 711647909451644944)) (node (node (lf 9961448974183116652550) (lf 101165002326036) (lf 9961448974183116652550) (lf 9961448974183116652550)) (lf 14564270277) (lf 3195149) (lf 112155286667292)) (node (node (lf 119309428007049) (lf 17181884534) (lf 119309428007049) (lf 119309428007049)) (lf 118211661586583) (lf 3539285) (lf 1080959575597105196)) (node (node (lf 101716168319113) (lf 140753327816812) (lf 101716168319113) (lf 101716168319113)) (lf 1876131) (lf 89620801224734) (lf 688192))) (node (node (node (lf 4764852231) (lf 1071975467697684488) (lf 4764852231) (lf 4764852231)) (lf 4362592303) (lf 132507192107241) (lf 8855220860888101011472)) (node (node (lf 1225005488064790536) (lf 14496858148) (lf 1225005488064790536) (lf 1225005488064790536)) (lf 14832738501) (lf 3440925) (lf 13422362652)) (node (node (lf 303139) (lf 140751985213476) (lf 303139) (lf 303139)) (lf 123159866572952) (lf 3195245) (lf 13422362668)) (node (lf 1433647) (lf 7315693605) (lf 1335340) (lf 131955757547606))) (node (node (node (lf 79791760605864921497911300) (lf 135249326424076) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 1663171) (lf 135805995245751) (lf 123154966773776)) (node (node (lf 10201768082) (lf 15838576688) (lf 10201768082) (lf 10201768082)) (lf 1679505) (lf 3309863) (lf 86865713987614)) (node (node (lf 88859811120682653817520134) (lf 891820483057057840) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 6241820701) (lf 3416479) (lf 1080959575597252654)) (node (lf 35737416605737) (lf 7047274535) (lf 918834390481076278) (lf 8707502788712033533960)))) (node (node (node (node (lf 1335443) (lf 135249057988616) (lf 1335443) (lf 1335443)) (lf 65424633258023) (lf 1080992019110461640) (lf 1597524)) (node (node (lf 42334217805837) (lf 7305658328797149446158) (lf 42334217805837) (lf 42334217805837)) (lf 57729259986953) (lf 3227907) (lf 123155503644696)) (node (node (lf 31337759301653) (lf 15973679214) (lf 31337759301653) (lf 31337759301653)) (lf 12544308438262509879316) (lf 3195205) (lf 11274715176)) (node (node (lf 57727649128485) (lf 1153052359644790852) (lf 57727649128485) (lf 57727649128485)) (lf 15101321433) (lf 10939105308) (lf 12214337590))) (node (node (node (lf 10000375941) (lf 118756382998536) (lf 10000375941) (lf 10000375941)) (lf 4362543157) (lf 62129856897071) (lf 756683906530738192)) (node (node (lf 11745239183) (lf 972886381095862292) (lf 11745239183) (lf 11745239183)) (lf 119310502109321) (lf 3244303) (lf 1008901980485435420)) (node (node (lf 237595) (lf 8560036937906308562980) (lf 237595) (lf 237595)) (lf 9076798002144061571222) (lf 3375457) (lf 5637570604)) (node (node (lf 828755251310133384) (lf 1153056760912593012) (lf 828755251310133384) (lf 828755251310133384)) (lf 1892515) (lf 10603749406) (lf 112163608428616))) (node (node (node (lf 9597689991) (lf 9076870015751124008968) (lf 9597689991) (lf 9597689991)) (lf 4228243487) (lf 141303419347177) (lf 9664102416)) (node (node (lf 9731940489) (lf 17181212708) (lf 9731940489) (lf 9731940489)) (lf 15906480269) (lf 3359007) (lf 13690830876)) (node (node (lf 1351717) (lf 8560118003799113007142) (lf 1351717) (lf 1351717)) (lf 778267) (lf 3285391) (lf 123151745450028)) (node (lf 61026049777679) (lf 15906709733) (lf 1008901984982138926) (lf 1007664))) (node (node (node (lf 92919001325701) (lf 1062968268711362572) (lf 92919001325701) (lf 92919001325701)) (lf 97926681115941660810297348) (lf 135805928128694) (lf 7379454317788934766616)) (node (node (lf 1237015) (lf 14497022008) (lf 1237015) (lf 1237015)) (lf 1974497) (lf 3211569) (lf 918821190502973470)) (node (node (lf 8486285992611741450374) (lf 118760543928368) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 1810637) (lf 1080953530431176720) (lf 112161863598126)) (node (lf 62126769446957) (lf 7986798631) (lf 12215148598) (lf 6051198663690790535176))))) (node (node (node (node (node (lf 1106053) (lf 6124994647185017716744) (lf 1106053) (lf 1106053)) (lf 91882494582086001678942224) (lf 15638257831) (lf 1597504)) (node (node (lf 7379454313395251101828) (lf 90169483231246) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 1026930679425286276) (lf 7986815033) (lf 1008889885857579032)) (node (node (lf 100615582834835) (lf 14497120324) (lf 100615582834835) (lf 100615582834835)) (lf 15101141137) (lf 3359035) (lf 112160789856286)) (node (node (lf 31338833174565) (lf 134154915053616) (lf 31338833174565) (lf 31338833174565)) (lf 1843423) (lf 756694357796782104) (lf 123156980039726))) (node (node (node (lf 4630585349) (lf 972867688592605192) (lf 4630585349) (lf 4630585349)) (lf 135252279746710) (lf 1080992018976014504) (lf 15033983072)) (node (node (lf 918813498284261508) (lf 8707754993589701623822) (lf 918813498284261508) (lf 918813498284261508)) (lf 110514274869385) (lf 3547567) (lf 918821190502694940)) (node (node (lf 84122774184073) (lf 135255500439656) (lf 84122774184073) (lf 84122774184073)) (lf 12618104422856248672326) (lf 3227975) (lf 1008898681950863400)) (node (node (lf 57727649128457) (lf 1108004268877463622) (lf 57727649128457) (lf 57727649128457)) (lf 1153045214564942040) (lf 10939432988) (lf 123157516910646))) (node (node (node (lf 13221798021) (lf 972886380290555912) (lf 13221798021) (lf 13221798021)) (lf 12416630936) (lf 1080995317913796782) (lf 1008885487811002384)) (node (node (lf 6420178585566483398790) (lf 14496743446) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 128107668906121) (lf 3162391) (lf 131948911951900)) (node (node (lf 10551960982613777399830) (lf 1153029267752779812) (lf 10551960982613777399830) (lf 10551960982613777399830)) (lf 119311441666201) (lf 3514795) (lf 112155286831148)) (node (lf 3154485291) (lf 8929278100447367282850) (lf 95668450738220) (lf 13690896460))) (node (node (node (lf 11208351879) (lf 9395634188) (lf 11208351879) (lf 11208351879)) (lf 175926222979120) (lf 16577880275) (lf 1080943082922835984)) (node (node (lf 29139004497941) (lf 127554489745446) (lf 29139004497941) (lf 29139004497941)) (lf 1958111) (lf 3227941) (lf 16107044892)) (node (node (lf 1026913085091496068) (lf 8781541983078813581350) (lf 1026913085091496068) (lf 1026913085091496068)) (lf 1827027) (lf 3506545) (lf 95661807009838)) (node (lf 130853629116558) (lf 15906676933) (lf 112161125400628) (lf 8707493781512778776584)))) (node (node (node (node (lf 1597573) (lf 9127198728) (lf 1597573) (lf 1597573)) (lf 64324987297813) (lf 15503777959) (lf 1008918479804039244)) (node (node (lf 1138699) (lf 14496677902) (lf 1138699) (lf 1138699)) (lf 12027736542807803314182) (lf 17248985325) (lf 109961363914776)) (node (node (lf 118209782210711) (lf 135253084520516) (lf 118209782210711) (lf 118209782210711)) (lf 5839167571) (lf 3408193) (lf 123155906297886)) (node (node (lf 26940786663433) (lf 1153055657374416952) (lf 26940786663433) (lf 26940786663433)) (lf 1826975) (lf 89620398899224) (lf 524340))) (node (node (node (lf 2483200005) (lf 747672308155727880) (lf 2483200005) (lf 2483200005)) (lf 35737953558581) (lf 62129722466349) (lf 918813493921284112)) (node (node (lf 1171471) (lf 90169885884436) (lf 1171471) (lf 1171471)) (lf 128107668906183) (lf 3293449) (lf 95660598984732)) (node (node (lf 101715094446217) (lf 135255903092846) (lf 101715094446217) (lf 101715094446217)) (lf 135804250415303) (lf 3457357) (lf 918829986595848236)) (node (node (lf 101716168335497) (lf 1153052359779008582) (lf 101716168335497) (lf 101716168335497)) (lf 1892581) (lf 1335324) (lf 13690830912))) (node (node (node (lf 4764803079) (lf 9076689871766028861448) (lf 4764803079) (lf 4764803079)) (lf 1007679) (lf 62129722695729) (lf 7527055287578597376016)) (node (node (lf 26939175854089) (lf 11006246948) (lf 26939175854089) (lf 26939175854089)) (lf 59928551661581) (lf 3490073) (lf 123151745286172)) (node (node (lf 14899470486) (lf 9002902910864219226148) (lf 14899470486) (lf 14899470486)) (lf 123159866687640) (lf 3211625) (lf 131948912050220)) (node (lf 59926672416781) (lf 7047258181) (lf 112161125400620) (lf 1080987063388209236))) (node (node (node (lf 1122313) (lf 127552744914956) (lf 1122313) (lf 1122313)) (lf 680003) (lf 16443654372) (lf 112159850332176)) (node (node (lf 46732801187861) (lf 13288128560) (lf 46732801187861) (lf 46732801187861)) (lf 1679561) (lf 3162407) (lf 86867056099358)) (node (node (lf 88858040197222780681601030) (lf 8781713119864653971494) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 6510321749) (lf 3449251) (lf 95663149285422)) (node (lf 35737416622097) (lf 1892455) (lf 1335348) (lf 6124958618387998687240)))) (node (node (node (node (lf 1204363) (lf 127552476479496) (lf 1204363) (lf 1204363)) (lf 31339772698647) (lf 132506789388457) (lf 123156241842260)) (node (node (lf 24740957921293) (lf 135249460641806) (lf 24740957921293) (lf 24740957921293)) (lf 1646665) (lf 17248952545) (lf 10201235480)) (node (node (lf 7896026205551489900678) (lf 17181491270) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 64327135043605) (lf 3522881) (lf 1080956277062205480)) (node (node (lf 57727112241161) (lf 1044953873959944260) (lf 57727112241161) (lf 57727112241161)) (lf 193520556818524) (lf 10201096216) (lf 15033172020))) (node (node (node (lf 10000343173) (lf 1153012773199069192) (lf 10000343173) (lf 10000343173)) (lf 3825655833) (lf 16175177957) (lf 711647910256951312)) (node (node (lf 9961448981879765196806) (lf 14496727060) (lf 9961448981879765196806) (lf 9961448981879765196806)) (lf 15638012101) (lf 3244301) (lf 117653515894812)) (node (node (lf 972878684850667668) (lf 747687701318516772) (lf 972878684850667668) (lf 972878684850667668)) (lf 135804653068487) (lf 3359063) (lf 11677319212)) (node (node (lf 128105521160357) (lf 140753462034542) (lf 128105521160357) (lf 128105521160357)) (lf 1925351) (lf 819744752982736926) (lf 14362001472))) (node (node (node (lf 2617434119) (lf 140751984984072) (lf 2617434119) (lf 2617434119)) (lf 4362592287) (lf 141303419363561) (lf 95667175669776)) (node (node (lf 79724190736521) (lf 127554355527716) (lf 79724190736521) (lf 79724190736521)) (lf 15906480325) (lf 3473693) (lf 112155823800348)) (node (node (lf 319523) (lf 828753594659766310) (lf 319523) (lf 319523)) (lf 778333) (lf 3244397) (lf 963882476215304236)) (node (lf 26941189316623) (lf 7852564549) (lf 548908) (lf 131956428636256))) (node (node (node (lf 79791760605869319544422404) (lf 17181016076) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (lf 1728707) (lf 135805189939383) (lf 131951059927056)) (node (node (lf 83572884127876) (lf 16509747248) (lf 83572884127876) (lf 83572884127876)) (lf 1843401) (lf 3326247) (lf 918821190502875166)) (node (node (lf 88859811120685952352403462) (lf 118760409694256) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 6241755165) (lf 3383707) (lf 11677466670)) (node (lf 26941055115281) (lf 7986864231) (lf 963870386754863158) (lf 8781289765007005958152)))) (node (node (node (node (lf 7158066364012550996100) (lf 17180983304) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 65424633159703) (lf 1080992019110461608) (lf 14362632278)) (node (node (lf 80999653353768227677749252) (lf 972868788506902542) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (lf 57729259970569) (lf 3350935) (lf 131951596797976)) (node (node (lf 31337759301641) (lf 16376332404) (lf 31337759301641) (lf 31337759301641)) (lf 12544308434414017740820) (lf 3260741) (lf 100066832859176)) (node (node (lf 31338833158153) (lf 1044953874094161990) (lf 31338833158153) (lf 31338833158153)) (lf 17248821471) (lf 10939170844) (lf 109963377180726))) (node (node (node (lf 11074117765) (lf 1044909887320358920) (lf 11074117765) (lf 11074117765)) (lf 3825639449) (lf 13503521126143666995246) (lf 783705503087034384)) (node (node (lf 10671480971) (lf 8707754996888236507156) (lf 10671480971) (lf 10671480971)) (lf 128106595131529) (lf 3326223) (lf 1080959575597105180)) (node (node (lf 253979) (lf 828752495148138532) (lf 253979) (lf 253979)) (lf 9076770979996205891734) (lf 3408225) (lf 123151745187884)) (node (lf 1044936279962468516) (lf 1990891) (lf 13087522846) (lf 13422461000))) (node (node (node (lf 10134560903) (lf 81373255860236) (lf 10134560903) (lf 10134560903)) (lf 1441187619047669808) (lf 16175177961) (lf 100065222246416)) (node (node (lf 1543675923) (lf 11140464678) (lf 1543675923) (lf 1543675923)) (lf 130305886822541) (lf 3440927) (lf 131948912214044)) (node (node (lf 88253503491431971867082756) (lf 972885282792177702) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 104576584825608356753915930) (lf 3309935) (lf 688172)) (node (lf 131403384938639) (lf 16443580645) (lf 1080959579020197934) (lf 13154345028))) (node (node (node (lf 110511187370117) (lf 81373390077966) (lf 110511187370117) (lf 110511187370117)) (lf 97926681115943859833552900) (lf 1112522164304265398) (lf 92369177608216)) (node (node (lf 47830836387863) (lf 129754720993336) (lf 47830836387863) (lf 47830836387863)) (lf 1843345) (lf 3244337) (lf 86867056263198)) (node (node (lf 8486322021408760414342) (lf 1044943972181000240) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 6510338135) (lf 10939924496) (lf 1008901980485746734)) (node (lf 62125695672337) (lf 6912794663) (lf 10939433024) (lf 6124985639985762959368))))))
set_option maxRecDepth 524288 in
private def p14679 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xacc2028422948313b42a7841486830f841a04a3f943a138a51dc03b0505059601c816489d313b40b144c5898a13a22aec2d90505152e1fa819702e5147e1ff805b03b215720efc1df0a9512d625a851e86bf0e541af853e885310a42204a35831a146222ac40107ba115420f4a2f86f6125250ec9f51411286e1eb827c820304041484a1783ae05ca002c0050169251601d83e1050915960eb8564927f085c50d4939836601840434195832a251449c8191127d001625e80048a8b018c2a249fd807627ae1f08a26927b014c0eb83f502e515d61e784148ad701542b5455d8aba28222b9c3e7050915c609583508ad728241ff81d70ab9159605a8a1702e5157629584f702e506560ca8943031a24f20cac195034a24da2a5c40b02f9151e20782948a8b101414a40b780a602da089c065022514ee1fa89fc884f109c48f4539889628ea297c04d1439146602d8a3484ff05544f54143827a050a0a4c13f0291057e0aa815e82c705540b14145827a05120a0c13d028105be134827e828f04fc0a3415782ae05ba148c26b052105ce0ab817282e3055c0b8429384d60a4a26dc51909b5142e2a38544899f151c26744b18a1612c2294c53b0a51132e29d84ca897314ec25c452d8aca14ba284c5650a59130e2b284c286bf15d41af42518aea094225ac55d0ad512762b984b4893715c424d43ad8a960eb21afc53906bd09462848250800b1274002449b89360012515c055145528560358a14941f04d45074a2180b62882240c2730901280e0ad8a0282c30f540b040e584ee0392504c05b141102b60d080ac93df09c44f749ed84e227b20bec15b02f905ae0ac816a82cf05640b3417b82b605ea141c27105050a261388288852b09cc14a431584ee0c520b2c15902c90a16138828493c709c44f149fd832227f2516c2b104e60cbc2404a1f87ce28ba27bc50b09ed27f60ab81d9089a27f2298c5750a61284e071836c93f3055c0ee817284fb09a413e417582ae05d24eec3f3051d15860ad85608ad3055c4fc4561844627722adc3cf07e2113420a455381a201d2293c4b10aa6105225fc12f143d0cde19b8a2c82ef01ac50940b783ae0ffc0ab826b147e156c2b085690a16149c27984bf052605dc08180b6947f10ac22584408aab15cc2aa4a3d8ad2156a51dc1cf07a60b3c51844ef89de081a51cc131143f00dc044457787c2287a143c27100820a1a283c5770a0e094251bc11906a128760ab818f143910b61ee842d08aa10ea51ac217144128ce09880370109286e02d8a21143613da513c271050d147614780b5097a149a27dc51d0ae6016c51344ef89f613ba1b3c3ff00b60d9a514c40703660afc51444c78ae2131a517c271008228ba505c157141528c621584329427101413982af142528be16f8284945b0ccc1b64a2b87f20a3a0bfc15b02fd28a61f08422944f14945044a0b87fa282a512c1d90881287e1388a1e94470ffc29149ff93fe147250fc045143d28860ab83ff02e9287e15d8286943b075c0b94a1b8a1614ac504436786ce13da4fcc1d902e50d9e285852b051d0d0613982a713f10cfe19f8367068128661f489fa939709c44e54115843e0452257c53b095d2846095805f0111120620680630529035e01a80d7090102b60aa80ac822b055c5084113822a044c00580bb0109285e27984bd8ad212f250ac3c30772284e198829494230fd402b8174941f06ec163808a93bb01b44ee4117856e0f8420e4113822e004c0894a0d84ae0e041c944f98aca13e205fc0bf003d154e285855282c3055401581d102c115be1c5836c8903024c053447d88fa0ee424045058ade1412291c04f0a45282e10c817494130ffc147c26b051d0a061388280940f09ac02d8290940b013402d884c8657271c25440e581ca0cac18a4a03835e102c030817c940301d4272c4e513ff15cc25544ff8ad213fa4fec41502e6271c2a644fb8ae213ea291c26b051e01d42918571095114ce2b7853293f709c415e89f980760a1a4fbc401083d15b612a8260894312842b6427b84d209ea4fac5710a4523ce47989f511ce061446b49f5833a064446648f3919e23cc0c588de93e705540b049f1896e139a056c20b07a200bc0b140a9815200240564393872e09940b4c5450a8e145207dc36f072503d607a800b01f502360ac803907d606d40b4408b811a001c04549ef808a0a0a266c56f099927b61f0828093d70f440b0489585c622524f4c04501ed279e16a836c8ab315c42ac49e589da153a4f1c3ed008e0a12276c57309c91386197847e893f127c27641e585ca0b8c0f244a789c20e5c253854889bb278c26e418182b606024f1c5770a7927861c780c502a112de2b484b6898b157426245578ad2155a4efc5730a392776207817e8a6f14f42bb853693b7134c29f45038a0615bc26a49d9880610722b1c3af08f5109e48c848911f9109621283af084d1026204847a8947128c2b149d7890a23f24eac4831231274e28784d38aea134a4e8c50f0a0315d428049cf84ea09dc1b6413b848a04ea4e6c109029d272e1f482869393138c4e3c57109dd145e2538516938b038400f49c38a1a27062bb84dc89b3095409e81e904ca025c28a8145094b129426c49bf827a025c0a280d30983134c2ba84c0873704f41b98142873304fc1c08257028d0d5e1cd83570731) (q (ReplayFast.packedGroup 6 0x18c01c8086828f0e0425381468d4f026c04b86a6961b0dfc1ca4b0b852a0ee418a4b09830e233a3b8c1eb0ee12bee1c0839692d7076c0eb896a95c707744c24aab90f607444a0425d84ba2aaa54bc38104ae2a5a387c37f07250c9e1bf8326829b02ec0a6456795d22a92296c2570e1d10f6236843c80cb019400bc0170026031a12dc1bf037a020c20e410384b6040a083c10715c511a61c78afa81ab026406a8adc88a31ee42b387d684a3071c128443d88d22bfa208c43d0822114212cc2590a592c1e11783828017005c00580a4960b03bc18e4a8783de2bca281c23b09822a1a235c15902b606fa234c0ef0a0505ae01a80a4807f00fc0b543ad88d211ac1d647338e661352581c23d04c52c0612b826495ff0dd426fc0ef02850e0e12982628443134c0a1410382060e0c11084df028d140e2818210888700fc1f5401b83f61d8a007c01b001e028a062c0c508851c860fb872092b7205c406818b10151cce26681228c1f2a8c1a744f98c1a183c00f41d38e661dcc0f781eb0e99044627c81d280cb01940884153871a054a4a1c41308a524de0d0895a905f08141334567840a23e2260c9d304c5035626080d48a6b159c4a18535107d159e2b38197034624da411c37501d2050a2b3c823031620ba221c44303cd0d96475821912050d861b0836505d91296252856695fb00d4042400980ba021c00480c695f703f40a74af980e2049257bc2530466098a57ac38b00d92bce5748adc95e302a44334aef86ea0512576c4d303f6143c132440d82161032061c05d010d02fe06180be95d709740a444f989f2135a574c9d304c929f6084840c94a3095c1218a5101fd106e20d8a7c899f133c28a4715840207ec38a473383de07ec399476b84aa1daa573c9d304cd1dae129876a95af0ec41d7847e955b01840bd4a7d82f2020c0e14a0183362802195c04d065529ee1b7831c94e3067453d43d987b22b5a324c1ef0c910a3e027828e94db008c556420b805e082a535c19d14d9296e0d18a70942f014c50b4a1b8066296a4a2c05b14f924f60188a1a80d701ac535443f832224f21fcc44b07f2076c21f440d871e10322a3c2bf128901b60368546954b0ddc5524ae586ee098c4e98aa495c705e41124ae186ea2a5256ec37715b91036062815286671034199829482970dfc1b98394821f043c0a540ff870603fc0a34adf83e215b24dfc1ff137d05461c780bb02a12b7604c814495b70dc41cb49e78592279a21fc42b087d152e026854a95b300cc1ed827c94c30f845304ad7841e058a55fc3e7157d2b560428087026a06fa569c03307b627ca568c3f914e928461ed8a10855710141ee845f05561072144c3e700820a22567c0cf00e92b36075816285130b7c1444acb879e09ea564c3ff0a5d2b1e16b89e2958b0f9c1404ac3821a04da078c3d9041e03c232dc1b7055d0cae0c781d7023e085c53f832b02ad1906320809d0cb50a3e14d828e956b037401a808694a3270c1314a2380da2942397ca7309fb13f41034667859e1cba277c1d909de15a22b2c0530ac919561f3803b05722ad2326caaf0415190e0c78a228c7f18fc324864303da199a324c1e903e2192231fc63f0caa07f432649f193e20282560c9c90ad12ae61f38ab8957f0ad455c4a71809e29c255ec05b0a75147602a851c94e706745394abb809e0a4255cc2d705012ade1f382b5156b0b5c1424ab3852e289a558c45f14a90b061ee845f05821072529c3e10576294a557c4e500e52ab6025811b00e5149e04880cd01410f2e027844f0796069c14e83f30a4d045e200811689fb13b427e455f8a52157a555c381152d2aa60ed80cd040d2a9e12b826294830674520827e954b02740a2443782f209140e1443586e62a1a1e3c437086a0f1a551c38d021e053a550c37f0f6d2a7e084814a829b0e34085814c953b0e34085814e95370dcc54a4a9986e62a541b4c9db072d0cf61b5836906792a5e2538148952b025c0a24a9387021c02130c50f04c12a460bc8228951f05e40f143e5806e021a1dfc3e5077e10ea233c467062902f605e81e08a0b0f9c51344df8a0a137a29ac18912b5136e26d8534951b0e141a283a695170e1c1d34a85836a2a12544c38913992a1e07381428a5b082428342d185a214b426b4a8580720222541c17903c12a061ed8a4c8a8b066452642b38566151253fc049019e01ca4e2c065138929f61ff8172940329340688a0094f700940688a0114e529e622c842094370c5c50d4a778192148a0efc3ed056a0a1a033c06703bd0efe1df846e8417082c0af411788b2045a52fc04314bd29d6067852294e70f445264a7187e60a7401283d10a4d29be013807694db0f441f8844d148229322b0c1a90ac129ae19882a30a8d149e293807494d30fb40238a2694cf0b4c16a832d865a0ca41b6455d80821572078c0f102c529961f082b7050d298e02289ca94c30a94513456987f615a252fc1b707c6059a52cc20d14b129761ef841c94b70f6c13d4a5987b2058a262c20b0e3503c626280f094af0fec0b94a5585821092157c405055e108a529c40708452946207817c898f131c2714a4780a6291a527c3230695293601581cb13e52846018820b02c50b1e163803903722842525c3230525292602b821702e9291e04880cd0ac90fae1f58166948b0d8419e4a4387c6) (ReplayFast.packedGroup 6 0x23b22c1c15b02b22c2446f456d8136026435c40118022001c052452386ee0264260451d84aa07a42b344df86e2283226ec1e90ad9136e1bf80fa863b11b418e416982d20e52267c38112fd124604b8aed0289120e09284cf04c5111e1ba80ef09b502860c785688127073c050400f812600f400743f783f62b9c54a427d805e277c2768acd04f9032e0248ace8043012401080ca84330fdc0c68218801f003c4e240bf801e02fa1e3c00f078d007e007801e8187036c06143d581c2049c01b80f687a72794056425184a2143a1e0c1af04f50da61f989fe8607113c1e98033039a290217cc46308490bb606e8afc8473033411c42c1875e11e213ac37306d20512139c23b10ad09c61028392847306740e5872e80031474000852283bb08e40fa826682170c94489400f821616fc5988627001e18741b781dd1662189c303827104e609d41c584dd05d9003e0078b310c4e0be41ab853f09a60f02007cb310c12003c303810b0b7e095c31388cd04e209cc13a83570a7a27040a480af07aa0bb20eec6230b66189c4d485b30b06189c54d85d8821707741c78303088e042c4e7837d0b522ccc2d983970a7e134c1608144860707742d98303162a0e6a223c38f088d116e11d8262888f09c4139827501760bb2181c59901d2187217cc3030c150776598862683330c94477419591d224bc0ee8896830f06540c38199033a06144ae418785f2061c49b43d587160d2a1e1c389029d0be64ab818b12e50b0630a85b30132160a138c27108b60be416043c189be18721ddc3bb078226ec242898c8783120c24489908777263c4de848713710b9e12a826484e30f0c173888f0c4e09c41778499058109c645683c107760b9c22382ff0c4e0bec17a89e104e10b061ea860884e318244e782c10c1609c41ea861d092218a430386150b7e09e45068909089e242a466c3810b7d0f0e0078b35166e189c1e182fb115b0f041dd844713c216fc2d986150b060e0456d853f09a62b7243ec09910ed215e07f89c3154d21461b98a0c87ab09c41ea89108b530dcc1b785a889bb02bc54b438d81ce048a13bc4dd06ad042e139838d02162a8c13b44db95fe136c18e483b920a0c94487452789321142081c209046211c408143d584e6245c160829912510c1e183841c8787003c30443b387aa2332007c9b3076620ec42b81b912aa21441e1805b001e26cc1d9887d030609c44cc89b5132e24fc27188ad138e15a429343c3936620ec1d98857036625b2007c3b31076215c0dd81b310a2060c4b8895900b6003c27189c713ea28845058215131225641ff805b07760f0c525847e801f0ecc41d88570372250443e89830306058443d80dd001d26ce5968856932f0734569493f839a276a42bc857123121f642b887d08be11844d9487d90ae2ce448c485790a20a64138890690a309cc48943b384e6244c14b83bb0766108c13889190532241a2f8c1cb10f9137e2f884df0b6520ee13882731076265c14b83bb0766107413882731076265c23188569077214449f8463107524fe138827310ad20ee1398271107521461d983bb052e09c41398b1d083a2142498c2e910a9240e49f890085830a5c1dd83b304e60b0459d891685832cf414b829b165a248c40f83b3077623e4211841d0582060c0dd81b903661164496890311ba23ac49883d315812cb614b83bb07662cea560c03300b62b045964b3d852e0eec1d9827112222cee231841c96730a5c1dd83b308392cc65988b37966e0e8c4914b37870e273a59ac2ef0c110b4604c82d086371354299831a96670dfc3114b31873a223e1d089ce897f0c5c0b743b7875e0edc21d4219843207640b8417580c212fa065c0cb00e5012e025888e8203271c4fa810102e927fe1e88414911f009408f819f00ed154e026855313fe00b241fc8f1102a033c4474839907e20e2016c3d300592cbe1ea8b2c84fb00cc13e4b2d839a06644f94b2b857629a2594c04d031e0b3a13dc135011100b6016827a94f3013c011812100ed13ee27d893c94df010c0b344ef880229e2167c44b09dd09ee167827a85630a7c537411385620cc4095811293b70ffc0c28a1713922b4a4dbc061035e021a466c1cd13e521e60e68878832f256c0d1819711991cce0748733104508d611a83829353276c0a5485790ae26a2293c2e9136d12de50b8527096e13ca42bc857053626622a9c021031e154a593c04d031e01d2503c3ff140d157e2af83f895c72ba41cd497583fa09924b5c26302d20d5a41fc83f053e0a744ba441b848a106a083c245020d0f6601783d891570954129876c913f25ac44f88ab03b222824b5c96b15c62562592c6d316371d4455287ae898313040a2425d87020dfc38640b381660972575c3810c7503fe12b80fe92ff02cc575497987160cea1b4c38106d1210e43688f1019a223a41fc979053625fa41dc8431636214241cc83f10720a6441d4b23875e0a52590c1eb0ea12c7e0f781fb0e6d2c661ab834382d2099a13bc27707860eec23d8342932f2c644cb829b133d2c7658c884316370a644234b19853a0a7c4c946b386e20dbc3d646af96321acc0f786ae963307ec0f586ba962f2a9458ac4d30a7e0d5a589c64b0cae07a433446d786e60dc41b786d68c170dc41b7860a961f05645874b1181321a8218cc53106312c3e0ad81bc894f))) (q (q (ReplayFast.packedGroup 6 0x245401088e900560a9446d402186822074067802300922984152804111b621d40cd81cb0122008405a81d5144606c4480815d0416139453f40218122008c25d84bd093a13b4256809f02be039c010417391ee061444b88bb14ca0adc43a8029055a23a416b89e302e6236a16bc2ad11d2299443a8091019a0adc1f082cd05ae24ac04984b30972156427583f9125e13bc0c181ad02c2236a156ca6510ea024406682b707c20ffc01588db158e278c49582cd039e024c25b84b30306156427783f9125d06160c288db1656248213dc27b12010a961528a68830b22ec0b188e911ee29941728875122a05ce49081cb005e28a440e819b01a2013c52981b112020574326416d851224aa0b1c02b11ed057609089210aee22ea045c08b1201029e4908a1901171224499402b811620740158915014e243c1a0892707a20b8c32a892f125611340e6842b076e225c21f84f10aaa10c2053c0a7076e225a053c03300562454045881d00c606140ae816d03ae014c0b18875006a029c06482ad05c624bc1fd856909e213cc2768a3d07662b4c49581ff05ba05cc56a892082e70f7422f84290875029e019808b103a058c43a803500a600ac48a818505c6037449783fb0ad213c427683b312560b74053808f0ac9058e029802b122a06140b18a808117022c4878025005624540b982aa84ff14ec08b408b809a00ac48a81850116249c1fa827f0ad210fc49782eb112d09fe01284f1138e13b413f8a7307660a5c43a8a1f12550ede01582cf85ca2452155c2e5112d05ce0eb802b122a06140b983b312560b3c1558926859f01340c283f5053e152c4e3827e855700ac155891482e701340b1c4e3138e15a408b408b805624541728897030a299443a808b022f0b8c497408b87f6291a015c18500b6058c045802b103a0a6c487892114ca21d40e580d1022e24bc1678abf125500ae045829702c60ffc02d818502e6243c01983db124200ac507890107aa13c42768a4d0766296443a892b1266117c16e83b714b90f562b48a17125e0ba444b417381160a5c4fe816282530ba4497408b82c60ffc02d818502ba151c40e802b058a022c487865514ca24ac43a81d102c2191427189c70ad205cc49781f308b21d4a045c1630a8e2074162802b051606142e083d5120206ec094808a8a8f00942a3887501a2190a2a3c02502c60614532890f143a12a428d80cb1436225c16680d882c7249c2a38163147e29ca2a3c92707fe06140ae816d052e0a7414c881d121e2484015816300762b54539805d09c6225c4e38a1682c7249c43a8163052e0a642ae890e82c70ffc02d818502c6207450e827f804a0f4425484e30a9a01d44f981ff0829058e1e883ff030a2874271851b0a9a1054227892b126a1954487803315b2058c236848f1265036e21f889680570ffc0c280dd01b621d444b81cb0056285c25b89db09e20b3448784ed0a8e09fc49343d587aa22ec50884e3124227d450383230ae1170648a85c1141e24822e0c8cb030a240a2ccc2e503cd036606c80a88b170dd4582458787be0f7424a434d86da0cb41ce834c8437037c10d811d0209161638e86ad0e561ca433f857d935210d227cc23d02d112fe01884be814301340504175835e05d2184c02b140100560068015003a0064260857d06e613e2183c3bd076a0c241834583805627c44f9411580ae15a44978115124915f61bb84c08a6b02142bf43a7845e0824108408581920e9c2be88f9010a12641d3c0c9001a006405182f3074e219c2ea81fb0c0511e61b984c0874f160c2cc436584aa17820c4c243047a162a042c189010a171c2d78099074a21b20c4c2f10c2102161bd8387074e02141a282f1077a171c1e28189025604d423c847f02b60d942d0887d0be9062600a83bd070e0dec17b83a7010a0d1414a800d05e20ed414282fd083a03242be8534810b0bf417b80c90b0a05640ad80c9001a005404283bd076a10740c485c30b82161c2098071102d171e064800d00320bc405245bb86ee050a2c1c0970132173a05ec15b0b8e02f42be436586ca24d20e8c1d10b06218a2cac50f09a6165441186188b5717440f485dc8b4b0e041b9816982d2098a2cec15b0b9516362d2858d086a179a2c7c5a108e216aa2c2c3bd076a056c006801502b2021420e81c0832f065c2c2858e832f16740cb85e88afb17342dd857903fa15f22e6c57b0c0207fc2e645c78ba6171c2ed81fd0bbd174e30385cd03e2174a303c1e903da18022f7c3bd076a107a2e5c0b903c114d60ad8159038214d441c85c08b0b162c0778584832f039c2d34189832e256c473818911ad16ee0fd82050ba516ce0408b0e8b3f095c2dd459d81d203ac2cf45998b3a026c2d24583839a219a107c5ef019205642d9820f0b0616a42cc4479877a056c1e28479045116a600c800d01451666431820d10d1160e2c183b5078a11ba2c1c5b30192003400c80a310e5083e064800d003216cc2c182450146056443183b5001a00741e280f310be16242cc820f08de21ca2ccc5d90bc916262e5858901ce16722c1c5d50b8a16a40fb85830b3117660fd88668b5303242e281f70b5116ce2d985d48b7f074446c81cb11e907460e881cf119d16ce04b85ae8213042423c822a8b53056c46f8159119e056c4798189101e283c478459982b6056446888e1030a) (ReplayFast.packedGroup 6 0x225a014c001121e003c49383cf00a609fa010c8f7001e249c1fa8001121e0f3c175892f0a76156c0ec80570a9a232c4e38171042a044c490400f801e23a40148043080224bc010881d0082290c48a803900560b140618425112e23dc22f8a2b0abe24aa021c021103a010452189150056003c4748001121e010c52f808d008e22ea021c0431201011e27d89328087008440e8041148624541f1802b001e23a420f893508ae24bc47b818d0a3d00ae020802b12410106010881d001e0104474402b801e23a40158901008e236c14b8043031a23da021c00f0042207401c80c307c613bc0ca88e912020b1c46582170452079c38c402b801e23a40148021103a283c0648297037604d400788e907c600e416382af0846022446589150802017447b892f112e02dc558892a8043003c4748001121e008448080430536245449088f70056236c1f1865a8087003c47480290086232c0108901001e23a40268001121e009c52f81b71176046c47b818f00ee12ac25489df138e24f40508933125e110c22a88750aa624aa021c0211202003c4748043008e236c1f181b711ee0284497845913ed010e4908177122a003c1b388e88043003c474804d0002243c01381930086008427a84af0a5201dc490811f119605dc03440438002243c013800f11d20a6c48a892102ee0b9446588f70656225a010c021122a003c4748193009a010c171804a80870b3c010c04711b6056400788e903260134000890f004e14644a28a211196075410a80210a5612c4049807700ea22ec08c80c90086038403580bf00c901ae44b80cf11ed0086007802080d3282448a404b91d224bc0ca8a56808f011c007c001121e101c0348183036606b40d8881d11b623dc4808027001e0a5c14d8915124205dc17288cb112e047c53f84ab09da29640358a5d1265003e04588bb0002243c03481ad11b60f6c0d9881d0362240447b818302b6027c48a804f061221d400784ab09da029a007c001121e009c065804b001d029e000890f00d206b446d83db11ee06cc40e809f122a013c1848875004e06c44808183165e24ac16e842d01b224bc5688896813f000448780690366207401381b1120223dc0d688db0306027c25584ed165e29644958045808a24ca04fc001121e01a40d9881d004e23dc0c180cb0555022e000890f00d206cc40e80270362240447b81ad11b6060c090808b09d612bc53f8897059e024e14d8a788117067c508406b8002243c22f88f71256066c4cb406980d2118c49a406994aa2482022c48f126901060dc802991ee00ac46d4001800200a449383e1008a0adc5134029808200a2007c8cb001e225a020c2b5124100a60008a63126612240148901008200045318933079a0114034806b02c623a40d788f7103a00944f78505059a24ac1d9844f039a139c27685570a9e10cc1d5841480d701a40238001035e024c40e4069800201a440e806b11d2022c049c29d1242245457a806d0652279c4f7408b8082000453189330e4a11b438d406b800201ac099892080d724840358069103a000402289ef144e0ebc045829d122a299c14a408b80020114282892b13de01a440e804d07ea010433e89e905b20b4c16a80e310ea0d340b0891509c6040407088ca80d7000400989e880d300040ba804782c623a2020c00103060104480804711b6068c0c5881d02ea23a2023c3ed14dd01060d0802994d2236a000c00111ed008e0c181a504f5000601488db07da00044fd89208043282447440018002225c167881d0042249c45d80230052236c020892b0796034443a81df124101060238ab7124100a600088970042249c45d802f005201a449580410a9e13b4539828910e9010640e8927033a0b9448a8041089a04a2034c81d124e0674017844f076613b42a782cf00830a741b44029805623a4493819d07a200ec01484e709da155c2a786551256113c0e68041122a0fcc05389ff12020a5c0d780c2808324ac01d82eb054e24bc51882cd050500a60ce8a73076621d449582df01ad0006014800105722072000c029052e000446d8021124e01240678a7100d205b443a40298002236c01588e90042249c45d802f005207540ed892f008224ac035881d019e01a2035c021124e280c053890080d30084493800111b6067445d802f076613ac257844f005623a45368a5b1196245403589208083000446d802b11d2008449388bb005e00a40ed892f081607540ce83d107ce287c43a80cd012229cc0e5858309d60b342578285000e00ec0be8181103a07145368223119500a6014881d0092033c020892b143e21d411c8a71089a0a7449782e3122901060ce844f0766073427e4029807601040148874808306741e880cd012208e40e58583089e0b342b9892a805300ec01588e9033a287c495844f0766073427384ff040e032414389b707d2022a000c8bb07da0004014802310ea207415c828680030fb40238001103a01040d581668083000440e83ed0042249c474843f09e2127415c865513c60a1c49582cd10ea0334048809280030fb40238021124e22ec06781a70082048408d890111960004474843f09ea12bc5598b268003088c0d4856100d205ec0bf891503aa0fbc14e8000808329a4020891505462482020ca69052e069c53f84a913ea01244ee40219176061444b88f702e6)) (q (ReplayFast.packedGroup 6 0xdcc1ca853f09a6050c0a280030752011c1c9821b098e1512022c0290c0a0114310402d805a16c2027c255150d003e03e810700f2003a025c26f04da04fc1c0835e808b186c1bf826904de0dbc07d8045008e14fc2428318808f09bc1368169049a093c1af404584de09ac193853709b500a60148624804703ac011402980520bc4309402388da008a021c47d0001001e1418281000e2c8a020c0eb090500a62d8802905fe160201cc20515e500d62368446805b09a4137837501d20c6c411402b86c625e2014c26904da2b741bb82d080470c7c1ac83208043142c07d401f80760afc4f5401d88be276200ccae9028900560eb805302ad003600683c6801f007c006c00f001a060c00a84630bdd0056006815b02b223ca007c8f9001a17540fa8602801b16bc3018029002a0064006859504c900360c4800d003a03cc2ea802302b2098c572850f09a6003c01085eb0bda0dcc21c85bf028900862ea802302b200ac0e585bf115e10e4010402b84c6143c26984c102820dcc07385908043039c2c94019801a007400c8021015600ac05e80f3032e22ca015c37b076a0f1424b843908de1252010c021001a00740ac80bd11f2219c07984930b7e162445940158b8a005401585348043125c01640158b8a00542d18021045a09142f985e5041210f42ff40218b6602142bd4015802a00a42e283bd076a056c0ac8021037e16cc12d8159010a16a42bc81d1005a010422e8870804308b4010859b0b5a0e0413185150a1603ec2d34021804208b401a85eb041210f430b4035845a02142bf85a50b6a2b9417a85b88043091411685a10b6e16942fc4015805217141de83b502b60f140ac801504b609143018a9d08fe0004010858f0bf217ec2fb837300461c3a010c4710c3d005601485c50c0616bc1de83c5004211ec00085d5005a04f40ad81590082005401a88cf0fba237c47a826503921434287850709a608740a283730bf100d60168041007200d2020c15908c216fa01ac00d02b2006401a8862807300b400680190396073400a8871006b028c2d9859d045a11e42d540158872117400a822d08d500b60068159003223e446e85d50396073443b892d087202aa015c15902b6020418381c0805300a430182530bf900a610786030b3e0d942ce857e804707f42ea4021877a056c1e28a9d0211003e2c6860c800b01440488004800323dc011800f124e00044878021053e207414c891500c6248414b802a8047003c4938001121e008414f881d05322454171892f052e010403180291202008c46d88f7089a00b427884f30aaa28f424489351266123c495842b0a7221d455a81ab144a23a2016c00f124e00044878021053e207414c89150046236c47b82e3124200b419888cb022a23a40d58164805b003c4938001121e008414c8915052e01b447482e501b5008e014890100420a5c000890f001e249c14c89150082248414f881d04d20554019802d025604c446588bb01be02b427189c7149223a403682e505c223dc44b832d0046014443a849b006a037416d808f014900b601082970002243c00789270532245414f881d00c60bb443a88f70047003c4938001121e008414c891505c624bc1e7844d004500a600789270002243c010829f103a0a6448a82e3125e018c4908297079e04d417688f710ea113454288db004729340e584e709fe2aa4155402191ee00044878023103a009c014800f124e00842a6855113ea12bc065889705d20b94497891507e20a3a010c029001e249c000890f0ab624bc174800f124e248401082a9122a0fcc000890f00462074013802914ea225a014c00f124e23dc0d3881d004700841618920804300a448a80410002243c0078927079e00e4010881d008e24cc01189df008a24ac0168875009610542a884af004e010a025c00f124e060c0d1844311b501160228047801e249c000890f0046277c244893d1242240449a88bb074a04cc1aa404385ca23dc06588968083003c49383f1022d00e6007892700522454171892f089a23da014c8f7001e249c1f98001121e008440e80270046277c56582cd034e24840148575089224d41d28a77061500a61f9804f0a9a15444fa84af15760ac41918a36804723dc2a78525095600044878021103a009c0078927034e156c065892f112e0bac48a804f07e6248414882b1064604641a983a512690086000890f001e249c01088e9005224541f9802311ee248402080390a4a153c2ad892f00ce24d444b83a500aa293c14840398002243c490802111d201840208a391176008c0078927079e277c276893d126600e44808135011a19f413e88da8073003c49380ad11b600e41f54041804223a4014891511ee003c49383f30002243c0d588db060624ac0d7890109120112011c00f124e008c46d819d11ed008e01088e900c2003c493803911ee008c4904029804223a4030800f124e23dc490802900570674011803911b500a6015802902ca236a014c921004223a4030802b147222ec47b802910ea00d41e084c5120100ae47b802111d206ac46d802910ea06bc480892100c2003c4938001121e0b8c06e892f1466156c1e988ba8053003c4938a6b022d008600789270042064447b402191ee008448a80290ad6225a014c00f124e000448783cf11ee008448a8abd0251008647b80290042) (ReplayFast.packedGroup 6 0xbd4010810700ba02141ab41078df2034c37480450ded03e637a809f0dfd021629f854909a6145c57f87090dde07f4042405d80421aa41ab80210d4207f402e40d780421aaa069c6c70d8a1ac40a686a2818b284c07c40bd823a19ba057c975154a1e4a02ec23d06850086010805d06e6278405787b50ebe13643c140af80420544338405d8dc200860a8802100ba031426b84d3098614fc26d89e1017a012c08787770cd21d4405781eb012e034a05ec0d70f1d0176010815113c2047c57f84d30a1e03bc08380bd163e017439b4107820e2c4c57140c595fe1974570874280431b4c1c789cd13c2047c010835b06ba1ae436580c50d8100864f0816302a218cc3578265004214520b1c2550d8105861228a9082bf11c4365415d83f6283209fc13f0d4e1bb20adc1fd03f218f20acc2210a7d055e0fd871681bb037419d4153870209dc4bf40a78dd6029c352414d83fa0dbc506414b8132025c39d411f823e1e3a094c4710cbd047e3b486c9023e052c0948301023d052e0a580750d1104a61b98255029a1e64094879482970bd408f414988fa00043b684710f09050e3e484710f4104a61bf81f10725047e3b4865d0d920dcc26c8742822b0dcc089c36f0dc104261b9839281db0c04084400381be03b4001410985ea04243e5401986ee0062084c7b90fae1b94022876281ff08f456f40f3861e00d2023c69d05fa011a062c255045e082412884dc808f1a7c34686930d0607f434180470cf1030e222840f0b3101d636b80750dba00b403a87c9161a14fc26980c3073502ee11d838c811303cc31f407780ee099c1c181fb0e8901d60448371005a02ec03a86e30d960dfc119825302d101d603a814b0a7e1524269851715ee04a203ac0750f4a04543b040bb805a0224089837101760dfc1ca85490a2e1ae408486c10a7a270407f853f09a6047c1c886c904760774133858503fa05e406286e6822700b405d837106fe0e5429f84d302b102ee3718b170ec102261b8802d1542022205cc4710e3d02260898394805b022434981490172022405d862f005a1ad205dc089029202ec0a189e10e0d052605c8089017619843a386cd06e62a54269853f13c22bec37e40b98176052405c815301fa02243d786dd04861ccc3e3414981121ebc36e87070287095c12185a4808b10bc0fe8044811b08dc104808c811302ec4f08088822b08cc5724045808a159a044c115011219ea08ac0bb070202243468adb04ae14f42a489c10a2e05245538235015e09043458a830cfd03de00580f6822714fc26981148113050c044853d0a7e15244e084d30a2e04541cc81130d72090c0ab4115822a1b4a0accaa510461d7a0abcaa5154e1b4a0a1cb15023d04fe04d8b1082531b2c55287448243112c478411f8de22a94355411d8ada18cc04e864a823707ac0f98764822f090c046410188da162a079c101019203ca00ec3dd003904461eb84be81e300bc078410784aa195a05dc107022e02ec12b81108177041c05d86f2822f041c3bb4113873604745534107820e046c35981170166044c1808668822702ec5498397022e1ebc0598543094619a43dd82fb0f56044c3a8411781761c02083c11f0d1a02ec33d8381072e152428b825516061a2205dc107022e02ec32b8737005a1a1205dc0bb021e22ac088c1110d09047e1b8836f0d21041e08b811b020e1a4a08dc2550221045e36983570a7e134c58d4115954a1d42089c42f03da250a088c24312d5042612a81e904c9041e341851d0cf10406080877503fe1cb2080c1f303d61d3a07dcb210eed03ce102864903f61cd2068c0d11021037606e833e81c70ffc14940e18762158a06ec31308f502b60e180ad0379036e067888c81b3004457e40d781221e7205bc0b71251032e202833e81871f1c0748692817f07bc35f40bd83de0b9a02ac37300a902de14c8916816b1ed43c78aff0da502b61f1841c814707bc3c0409f962a2bfa049c363148901de119823b0f11019e2a48517160501461b783710e09012e02582fd00a1017611e8ae1087a134c124826080a3012c17887d50f9219cc3db80510dc600e44f0806680a31f543e48673013e1eda025c7d300960bcc04987b70ce6028c03b80510dc61d8413a8491015a1c32028c67300a21f24371805d0ace1d82049c7b70ce61a6401687608097024c3ea804b0ce61edc3b082050dc60dcc42889bf09221c340578a9f00e902b653e80748157286c25a8472814f2c5454d406b88da03ac53d404b8ce601ac02540a386e60dc436c409f80ba00e437140938a4e19ca046c46d01d60842028c051011902461048231087901ae03587b6811b1cc40f7874a8117133c4e0853d01130e0456d4085847a099a040c46706d901de03b809b01321ada03bc757012e1b6203ac2530f4901ae10287d480cf095c386400580ce138a001c003000901a600183ac80cf000c24d4065922201861d28906805b07ec016405d84aa1e1202bc2550a05015613a8851019a2a5a028c1fb0ee1012e1a788f0808f159c2178045813a2a941258110805b090c58c402989a614fc07d4003800616c401483730c0a186c022802d0b2e053420685810bc613642eb40038b7a000c2d8802906e6093c0254003808a0c8c01483810b620dcc134826b0096051c3f187df0fc20cbc15187e514d21f6c30285b10052)))) (q (q (ReplayFast.packedGroup 6 0x2de0dd82f8815700e405b8910813f04a4339404384f200e63d58145013e19ac01c804301562a7405d8702813f1a3c074809f0cd600e4021811f15461c0a021c043015503a617880aa81770bc408f409f82161e7c3df879108da03ac04f40398f8200e434786d50f5603a405580bb0b7605043de83050cd6025c3aa40bb8f2202ac528870309aa133405d80fd078503a607487be828b0bfc0554039815600e4021c2fd0f8900e6057866b01561b540218a890e061eac12b803905e21ef208fc11f0f7904f6316856d0d8504ee0a58640810b25dc44f80850cce260a077c06b00ea03bc059411f84ae00e436a410b84a61e7a021c0430f8211c43cf4091816605a4035809100e9040607f809b85e6061403380c90135019e00d8066813f0e9c4e8845a8117027c045409b8152219c2b6809b029900b6016804a813b0ec4160409b813605c404e811e8137026c04b813a817b05fc05e40fb87f627e2073c1f3040a1dba011c05504aa008a016c02d016500d63b481ef02b100b607d818501ce025c0af814d06fa00b40a2830d0069039e07d8a9d0202057c0b9814d06fa039c016814102da0512080c1850192042c0ff8af1027a0df4016830d00d6039c0a084d50a66040403a413d86fa00b41868a9d030a05740b3837515c203bc26a85330639042e54e8151027a0bcc3cc837d01ce00b4085814102db0c3426a8533020104f607d80dc821f015c0c240fb80d605d40598aa3059a061406480a915ba134404c813d13c205b408781470fb203ea0baca9d059a011c0c289e1154605d4059823b0a450616001802082a3011c179815080cf056409f816d0122019a09cc9ef050600ec09c40b988fa000405c872883030cb458540f981f21eda0bfc11d012e1b720bec0f300cd03b602a823d00d5000e00180ec808f000c023417b800611420bbc0030a5905d6001876a82e7000c3404171800619b20b6c0030f3505a600187a682cf000c34a416580061e8a0b1c0030efd057e001873e82bb000c343415980061e320a9c0030d390546001869a829b000c3ac414780061d320a2c0030eb904fe00186ce8277000c36d411f800618c208dc0030e4d0456001877a8227000c35e410f80061dca085c0030f9d03fe00187d681bb000c3e540d7821e247a008c011156902b6056842481a323b4068886881a7018c14a40b582160002059c0030dc902be00182ff01d902ae00187c2813f000c38a401b8006006a03bc077011b000c0e9408b80061d34390866480ef000c332864703d2194a03ac0030fa101ae001879680cf000c3d840578006149a02ac0030f71008e0018786804319d4001c0210006008c32e86c90f1e01544f086fa80530d3c45b4003804204540358057000601d403384d30a1e2c1c014868a80eb008c4f0807480af01ac08a80570006012c551807500ce134c29f839507022bac33d86f104760fda03ac6330d720574355405780d60e4400180f500ae1b8433c80eb01ba08ec08940578afa015a035cb150169019e0018115086a03fc315405781e61a5a016c2c90add00a603b865e8047008c014811f01ae1b02014c02d00520464011811f01ea014405788b280a303ac07386e0805b00a4011811f022a00b401482f500e900b631980570cd100a600186790046047c04f86968047008401480230de500a6011863b0d560dcc37884d90e01008e01182f3000601d43498685011618aa011c0670e2200a4001802d059a02cc03386f30e161bec08d867b06ae150425084cd0a86128c29f85310a0203ac236806b0046023411f841115f2084c18880ab091500a6033837f0e161bec01486aa805b019c0598051005a09741cb853f09a61c1c56e86aa816718ec033c0d300ce02cc3c1876907020dbc1cb8541099a000c34280eb047e2be4177877881a7054c033c65d0ce2019c31940b381a602cc1c0877d15b614fc2698add0d8102ce36b80b281a719a433783710cae00b43398b0d0a9219740698676822722d445b860f048d00b6001802c821f27540004109880e08a2083c15f0dc503fe54a8aff0ebd03ee0e3825881f311c43ce40dd8afa1b4c13986aa80430bd400180750d1a000c03a80dd0d121a4c1b8802081bb000c03a81510cf5035e04f878281a7145c07f40af963e03ea03ac11900e9029e1c580dc80cf0dbc0778066810b021455581cf10f102164a985f11305019e1c0815907290176086813a8043095c0334005806205540028a10800702141b9805d0042000c375873907020e5c29f84d315fe1d22001c08500ba000c05383811532196404f8662814f01740108003014e18da042c6d300bb02bc02e805500420214374809f0ddd021602a837307ee08f437d405d800602141c080af06e6197402e8396810b02bc0018084815f000c01080d3015e02a406b86b903f6137c36e40d78d4204fc2ec40d385e6035c057811304ae0e0413886e6815f000c3194085804218d404f863880cf0e0427c405d84ae019a014c02915fd000e01082f50dae000c02e80f907020e5429f84d30109017600182f50dae008402e86a4810b02143a48aff0e710216552839b0f5a03bc3c5405d87020e5429f84d30169000e18082f50dae01741c08257152e0e540a385490a2e2c0c36b83950a92145c29f84d30192008406980af02120e6c0a2873d0b921d040f8800280bb) (q (ReplayFast.packedGroup 6 0x2272026c44b01fe0e944b44005807a1064018811d005e0f8c1ee818300b200141d289af014213c4276805a800b00c4026803d004e1064017818300d212ac0198119000a01ca034c41701fe00f40188419023a00bc1f183dd07be060c27680691356252c01983d9026622fa034c9970896253202cc03d0062009c20c811d005e0f8c0c182e900b213c427a84ed095e01a41d2808d132e01e444d408d807a00c40138419023a00bc1ee8183114e01e6019811914fd01a60188419023a00bc1f183dd0306016e4a8899713590166174841900620474017818300b2016c4d888a9002a0854070405b87fa14bc4544059807a105c01fc3a5093100f620c8031023a00bc0d881bb07c60f741d8818300f2258c4a4899709c6271c05089a305d2229400a8a17042a0ff420489a6806300bc0d881bb07c60f741d88183006220944188849015a265a019c41906a900c601881b10376106401e8033106604cc1aa81bb03620e9441b403d806206ec1f1841909c600f44138133012a0d5201ec02f03760f7420c83c90306265c52688530fce04cc1aa803d05fe0bc407b4033830610640dd802f07c2271c510821507fe285c02d856913ea00fc02c832306a224c43f94031805e06c40dd83e307ba0f7c20c8183006600c4034808d109a20d442c83b3127e281427187f9138e15a4174885a806720043ff87fd1006016c01983b3127e138c3f489c70ad20ba44024069805e06c40dd83e307c210640c18317016201a408c8245017e00fc4198821025a03c406f8806817f06ec1f184170832060c271851b07b2044441382cd015e0c2c1d083a50b0d00fe1ff805b138e27d45108569142e01641918ad7007e0ba442a885d025a087c404403f8fe61fec096821f007d02c601781b103760f8c1ee83b103062094418884907b202b627189c70ab2029442582e90fe2005450b821507fa102442740a5889610ac0ec83fb088101a618b8031005e06c40dd83e30792060c034816f0a3614844e3849f07b2208402d83ff142e15a43f682e9105101a620c8417059a02bc185806903760f8c4138095874a20b2034c2cd082e1064057830b005e06c40dd83e307ba060c1ec84e3138e27d403480791066073402d856912620252034c1b1037610641d28351064620dc02cc05b01c500be0dd83e1082e106403482e5005e126402c402f88320f840dd806905ca00bc1d28058805f00bc4be4069882e01a408740a382f60612034c069074a23e2034c3e3119e06c40dd83e107ba0f7c20c83c90306261c4ac8983107a25dc013811d12fa228403482e3130902563f98833104e276c4234085810a21ea047c3a306d901e603c8852811b253c08e882a8117120409e405d868a0172040c81f1222047448b4079823a268203bc14b0fa9019e07d892880b325ec4c0811d108100fe4428883023a1faa01ac04705e2054a017c83d023a25da00ec00113ae247a00dc00111fa121c48c401780360152006c005069202cc002834900d600141a480c9068e012c046800d0016081410080ff01e6046c385841b02060592006c035001607bc08980f302c5002e0be813e800b003417e80050016003406483450096005c0a6824502f210dc0568401151d005e00e8205002d00763cc80bf01e6028c3d9401783e6039c3b380f302a100360058005001e03fc064807701da0034080400f83fe08140a3400d848a05e421b80d1037a105c01f400b801a022a002c00b000a003617e81448017022c002c005001603b41918183026a04ac0988119118622d403380df042a003c23b832f08ea23ec02b8059001a041447f84c9099613b427a8a2111c206ac468802f0765003e064816100ed002e1a5800580fa01e409a812b026203241a2804b001e0e841d2839d002e0bc4002800b019a2262005c877014a002c04a891716160db2002c0c902160304066800510de2324052800b064a02540408000800b03340c180c9127206e400280a910c1001607e83250002007400288ff11c224fc4684005819a237400288b9127e22c2002c0df01920014508808f0162138c0b589c7128a2192060c10b0306220443f888b112224e40dc8889110e28d44e48a10802f01e4007839d074203241a2804b00fa04ac17880c91476223446280cd10d60294005809506da0604233883a801f0d1403c8135011a005c17e80c1001e053200bc0c9002e031c16582fd070e0e841d2836d062a119c23283b1077210741dd4155945a04f2046c08d05fa055207cc47d029200040f780f882ab032454e804b011a2a24191814c82a31b440f986ba811b2784046414d8192012c23e800101f208140a5c4710f5105160a28201040607dc3a74145828a07fc1028712828b055c391406982aa0fec029842b09e213dc03484e882830bd4010413d80da08a209dc003061504be21780fb08a503be09e8918802305040648135027604bc21280ef05e228ec0088919027a0b94421414181de04bc09a813b084a0bfc33b80fb123104f6489810b120d04ee17e80ee825f0bdc077c135025e03bc45b4039854200e2094c29f0071047e14e8038823b0a6c01c410b853200e207ec28d007103ee2098038817b047405e40e9857627b2045c0c9011502de16280b680a7014c07d40b5816a231a05fc0bf0da101c60388038817b02f43ad40bb827604f2028c0510d91) (ReplayFast.packedGroup 6 0x60298001002a006c01c89ed000a0134040400180a6002402b804d00920054014800d0002004403380768023015c029800900da0124115800d00510026026800500a6002440f400582560012006c3330026119a003c039103e03a400380099252047c48b4005809a00c401c800d000a248c00e80aa800b001400480c301a5003600282b3002a02bc0258021004a003405a4009815e00bc01e8015002e0014025804900120b8c05a8023006200ca004c017005600bc0248011026e00c41f2800900c60d82017c02f00b9008e162840300461082017c015002e00140298425005e28b404e89fb00a602aa017c0170022089c00a801700a610940088005155a02e40c384a7001b0034025402b809e053a00bc017000b015c0028065051600aa00bc083005e0914045802f002a020c0128017048a04dc0778a63084d00be00b804b0106052423e80b500da0b8c172889e802f04d4041806f005e00e40aa84810002005c07c810701aa050a017c083005e00dc055402f809600540108025005e03e400b403780720072019ca3b01dd00be0178000801b005c000800d005f0664460402d809a207a014c05505c20db2003c04700ae001a00fc04900b2285417080e506d9007615e8a3a80371014016400b880200b2001c04d002a002c562802f0006246409488148007006c170803f0006123c031833301ad006e56280ee801700b42028ab9009a002c05b80288017013424783dd13b20072002c0050016020c03e803905050016002800b00ae02bc00d8037003e0ce409b8015035e00cc04488f0803f00e402b80af006e0b8c00f81af036a005417280330152022406b83bf0109007e02b8137066a007a01bc07d00b600dc1b58363018900de02b801f80b60b84001892280370014005808300ae03ba002c015001600140418057083a10144c9800b0106001420e84050042100402b8069024e06cc0dd81b9030625f44b1898b129222f44d189a71422272410c400b8036007c02b805f00c601ec005806b01dd006e02b8011007600dc09b807f00e60ce400d8405002a00b2039c057122500ee0578031010d007e00f80af00e6004447d401f803e015c05780730076267c15c89cb09122692039c03b00c60a9c043406b867e100c0534069805a00840654003811e000a032ca8d00050186032800280bb2a2c001405b870a000a02cc39d0005015e1a2800280ab0e1c00140538692000a027c389000501361d2800280930e84001403f873e000a01ec379000500e6178800280670b8c2cc403185ee000a017c061000500b62128005083900a640a8913023a241a013c4a5025d002e0148003021a0bf4012800b005a0e8c01389288017000c086834505e2002c122813901dd00b617083368053000c005805d00fa0d141228ac30716043419e80930189009e0018027021a0d14178800b048a04e44834027821a002c12282250016000c17880af02f20bf407d86770f9a010c36f87b3009e1e02005c003015e0d1447882fd028a192c0ad86768007000c0054025884a0914002802102121072010c425000a2762005c0210016015a011c0050849005e23e809f0001005617e83010017002c035400f862e00e2005c00b02a601d404d800b002a03ac07a8aa30051002e048801500d6003c005802c801f008400b802501da008c059825f0a1e134c007402594fa0056059802101da005c02a817704be143c269806b15fe01d2007cadd05e60372002c417000a028c1ee83df145d001620b803f082e001401282ff05e202a401380bb001e0054017400f804e0f8420b841905fe0bc405d80a9001e00be044887a802b06cc00a4027882e0f7c1f182ff07c2106401780270112003e0f2800e805f105c1ef83e3036600540448027919e08344c34015802a078a012c4170931005617481e0800b001447e400f902a019408e8912800b0f740dd802f004e005400280cf1031001600a8027000a00bc0d883dd05c6003c0ed81d712dd003e00282e503620b8c0f3800f0832009405780430ca1009601282f105fe193a012c02105ea045200ac027001e001401781b103760f8c0c18031004a202c406899713920052012c031004e00bc1f184170832033c01288dd074a050409d4025804e00bc0678049001e00c40c18997004a138c08c89c7004e001401781b10306005447583a5006500561d783b1142e00541fe821509c20002018c027000a00bc0d883e30062033c46a88e5039a2ca4171891c80630014013800f005e06c40dd83e30306202c406899709c6271c02982e31035009e002803d0062009c172802f03620f8c4438889039a2ca444a403d85ca0f744494031801e0014172802f036206ec1f183dd03061fbc3f687f5132e138c2ac82e3014a1fda013c00505ca00bc0dd883f001a00cc1d28898801f0014172802f07c2003c06d800f000a00bc0d883e307c20f7448588d311c6073459482e3121900960128aaf0765003e0dd83e11025001601383e1000a0184017841701fe000c0078020804f00140dd83e1108a26541ee83e1000a266c00283e307c2251c20b83e1005e00140138183004a0ecc27189c701422b2445182e91339009e0d88961036200fc4af4005805e06c41f183dd082e10640c18031023a009c01e8005127625944cb84eb095e01344b38969074a00cc174811914fe))) (q (q (ReplayFast.packedGroup 3 0xac00a82570032001c3e340158f5e00843a8802716490026004801700361d42009c04700520134436802f1029002600a8008801b0034009400b802a002a019c82f002500be05780d8805702bc05e402980e2004a012c0970025008e04c8012804300543dd401f802a1c4200ec0150dcd006e0ff8012802f081400940038006013448d4013815e19a400a80af0c6600e43378677008a192a008c04300c1003e11d8040801302bc0048676801b090c13385130a22142426684a100e203ec092800f091900263b281fb0f75001e58089d315dd00164788001809a014c00080050232001c0028053010100060008053003d) (ReplayFast.packedGroup 2 0xe0188029002a046401c802f0026008c012875a800300c40008019000e03ec00580031251002e01c89ed0dc2004400580170d99002e00680110d99000e07d804d1231000600c8035006203ec00080391232248c00580030242247200cc007003900560168814800f00c401c80068027004c43b40078012)) (q (ReplayFast.packedGroup 1 0x90c001870b000e092408b801f0a02143c0194007801e00c401440038016000c23480068017000c36940078486001c0288122800f133428880330039) (ReplayFast.packedGroup 0 0x2400280350002000c37d80010016)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok14679 : (runProg 6 (evenMask 217) (s14679,get4 s14679 0) p14679).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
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
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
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
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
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
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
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
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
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
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6295 := (m.poolC false [15, 17] [60] 0 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [60] 0 0 (by decide))
  have Z6315 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6323 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h16 h44 h60 h63 h64 h80 h88 h94 h103 h104 h106 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u95 := (R u94 (R u93 Z1484 93) 94)
  have u89 := (R u94 (R u93 Z1485 93) 94)
  have u85 := (R u94 (R u93 Z1486 93) 94)
  have u77 := (R u94 (R u93 Z1487 93) 94)
  have u125 := (R u94 (R u93 Z1488 93) 94)
  have u30 := (R u94 Z1500 94)
  have u96 := (R u126 (R u94 (R u93 Z1530 93) 94) 126)
  have u90 := (R u126 (R u94 (R u93 Z1533 93) 94) 126)
  have u86 := (R u126 (R u94 (R u93 Z1535 93) 94) 126)
  have u78 := (R u126 (R u94 (R u93 Z1536 93) 94) 126)
  have u39 := (R u103 Z1977 103)
  have u40 := (R u104 Z2030 104)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u62 := (R u126 Z3158 126)
  have good : Claims4 f s14679 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z6755,(R u1 Z4 1),(R u1 Z4 1)⟩,Z1218,(R u113 Z2602 113),(R Z4538 u96 96)⟩,⟨⟨Z184,(R (R Z7053 u16 16) u80 80),Z184,Z184⟩,(R Z1759 u106 106),(R (R Z3050 u124 124) u127 127),(R Z4961 u86 86)⟩,⟨⟨Z522,(R (R Z7442 u16 16) u80 80),Z522,Z522⟩,(R u104 (R u103 Z2066 103) 104),Z3564,(R (R (R Z5267 u63 63) u96 96) u127 127)⟩,⟨⟨Z988,(R (R Z7659 u64 64) u88 88),Z988,Z988⟩,(R u45 Z2386 45),(R (R Z4047 u63 63) u127 127),(R Z5568 u106 106)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z6793,(R u1 Z36 1),(R u1 Z36 1)⟩,Z1383,Z2677,(R (R Z4691 u63 63) u127 127)⟩,⟨⟨Z270,(R (R Z7111 u44 44) u88 88),Z270,Z270⟩,(R (R Z1844 u40 40) u44 44),Z3333,(R (R Z5058 u78 78) u86 86)⟩,⟨⟨Z579,(R (R (R Z7472 u16 16) u44 44) u80 80),Z579,Z579⟩,(R Z2162 u44 44),Z3641,(R Z5368 u96 96)⟩,⟨⟨Z1004,(R Z7777 u44 44),Z1004,Z1004⟩,(R u104 Z2472 104),(R Z4142 u78 78),(R (R Z5679 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z6828 u64 64) u88 88),(R u65 Z68 65),(R u65 Z68 65)⟩,(R u60 Z1431 60),(R Z2810 u39 39),(R (R Z4800 u86 86) u90 90)⟩,⟨⟨(R u103 Z342 103),(R (R (R Z7295 u16 16) u80 80) u88 88),(R u103 Z342 103),(R u103 Z342 103)⟩,(R u104 Z1861 104),Z3393,(R (R (R Z5114 u63 63) u78 78) u127 127)⟩,⟨⟨(R (R Z692 u16 16) u30 30),(R (R Z7505 u44 44) u88 88),(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,Z2240,Z3760,(R (R Z5439 u86 86) u90 90)⟩,⟨(R Z1038 u88 88),(R u113 Z2516 113),Z4274,(R (R Z5778 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z6917 u16 16) u80 80),(R u65 Z117 65),(R u65 Z117 65)⟩,(R (R Z1628 u30 30) u64 64),(R u104 Z2880 104),(R Z4850 u96 96)⟩,⟨⟨(R u65 Z434 65),(R (R Z7412 u16 16) u80 80),(R u65 Z434 65),(R u65 Z434 65)⟩,(R u104 (R u103 Z2004 103) 104),Z3467,(R (R (R (R Z5177 u63 63) u78 78) u106 106) u127 127)⟩,⟨⟨Z906,(R Z7596 u64 64),Z906,Z906⟩,(R u109 Z2313 109),Z3825,(R (R (R Z5498 u63 63) u86 86) u127 127)⟩,⟨(R (R (R Z1195 u85 85) u88 88) u95 95),(R u113 Z2551 113),(R (R Z4418 u63 63) u127 127),(R (R Z6315 u16 16) u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z6775,(R u65 Z20 65),(R u65 Z20 65)⟩,(R u29 Z1255 29),(R u113 Z2612 113),(R (R Z4588 u63 63) u127 127)⟩,⟨⟨Z191,(R (R Z7069 u16 16) u80 80),Z191,Z191⟩,(R Z1763 u106 106),(R u60 Z3067 60),(R (R (R Z4990 u63 63) u90 90) u127 127)⟩,⟨⟨Z544,(R (R Z7447 u16 16) u80 80),Z544,Z544⟩,(R u104 Z2076 104),Z3591,(R Z5294 u106 106)⟩,⟨⟨Z992,(R (R Z7671 u44 44) u88 88),Z992,Z992⟩,(R u109 Z2412 109),(R Z4062 u86 86),(R (R (R Z5597 u63 63) u90 90) u127 127)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z6802,(R u1 Z40 1),(R u1 Z40 1)⟩,(R Z1410 u89 89),Z2681,(R (R Z4720 u63 63) u127 127)⟩,⟨⟨(R (R Z297 u78 78) u86 86),(R Z7144 u64 64),(R (R Z297 u78 78) u86 86),(R (R Z297 u78 78) u86 86)⟩,(R u104 Z1849 104),Z3351,(R Z5069 u78 78)⟩,⟨⟨Z599,(R (R (R Z7478 u16 16) u64 64) u80 80),Z599,Z599⟩,Z2217,Z3649,(R (R Z5407 u63 63) u127 127)⟩,⟨⟨Z1017,(R (R Z7781 u44 44) u64 64),Z1017,Z1017⟩,(R u49 Z2493 49),(R (R Z4164 u78 78) u106 106),(R (R Z5704 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z6851,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u29 Z1473 29),Z2840,(R Z4809 u86 86)⟩,⟨⟨Z353,(R (R Z7301 u16 16) u80 80),Z353,Z353⟩,(R u109 (R u103 Z1899 103) 109),Z3424,(R (R (R (R Z5126 u63 63) u78 78) u90 90) u127 127)⟩,⟨⟨(R Z748 u16 16),(R Z7532 u44 44),(R Z748 u16 16),(R Z748 u16 16)⟩,Z2286,Z3764,(R (R (R Z5457 u86 86) u96 96) u106 106)⟩,⟨Z1102,Z2522,(R (R Z4317 u86 86) u90 90),(R (R Z5806 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z6935 u16 16) u80 80),(R u65 Z128 65),(R u65 Z128 65)⟩,(R u49 (R u1 Z1669 1) 49),(R u60 Z2950 60),(R (R (R Z4858 u63 63) u96 96) u127 127)⟩,⟨⟨Z472,(R (R Z7421 u16 16) u80 80),Z472,Z472⟩,(R u104 (R u103 Z2013 103) 104),Z3493,(R (R Z5209 u86 86) u90 90)⟩,⟨⟨(R Z933 u90 90),(R Z7604 u64 64),(R Z933 u90 90),(R Z933 u90 90)⟩,(R u109 Z2319 109),Z3854,(R (R (R Z5520 u63 63) u90 90) u127 127)⟩,⟨Z1203,(R u113 Z2556 113),(R (R Z4442 u90 90) u106 106),Z6731⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z6782 u16 16) u80 80),(R u65 Z24 65),(R u65 Z24 65)⟩,(R Z1330 u30 30),(R u60 Z2633 60),(R (R Z4618 u63 63) u127 127)⟩,⟨⟨(R u1 Z195 1),(R (R Z7076 u16 16) u80 80),(R u1 Z195 1),(R u1 Z195 1)⟩,Z1789,(R u126 Z3198 126),(R Z5022 u106 106)⟩,⟨⟨Z559,(R (R (R Z7452 u16 16) u64 64) u80 80),Z559,Z559⟩,(R u45 Z2089 45),Z3616,(R (R Z5309 u63 63) u127 127)⟩,⟨⟨Z996,(R Z7732 u64 64),Z996,Z996⟩,Z2435,Z4102,(R (R (R Z5616 u63 63) u90 90) u127 127)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z6809,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u60 Z1417 60),(R Z2756 u62 62),(R Z4763 u78 78)⟩,⟨⟨Z303,(R (R Z7189 u16 16) u80 80),Z303,Z303⟩,Z1853,Z3359,(R (R (R Z5089 u78 78) u86 86) u90 90)⟩,⟨⟨Z606,(R (R (R Z7485 u16 16) u64 64) u80 80),Z606,Z606⟩,Z2224,Z3708,(R Z5425 u86 86)⟩,⟨⟨Z1024,(R Z7796 u64 64),Z1024,Z1024⟩,(R u113 Z2508 113),(R (R (R Z4187 u63 63) u78 78) u127 127),(R (R Z5733 u96 96) u106 106)⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z6863 u44 44),(R u1 Z99 1),(R u1 Z99 1)⟩,(R (R u29 Z1483 29) u30 30),(R (R Z2865 u40 40) u64 64),(R Z4819 u106 106)⟩,⟨⟨Z365,(R (R Z7400 u16 16) u80 80),Z365,Z365⟩,(R Z1946 u40 40),Z3451,(R (R Z5144 u78 78) u96 96)⟩,⟨⟨(R (R (R Z774 u77 77) u80 80) u95 95),(R Z7538 u64 64),(R (R (R Z774 u77 77) u80 80) u95 95),(R (R (R Z774 u77 77) u80 80) u95 95)⟩,(R (R Z2292 u106 106) u124 124),Z3799,(R (R (R (R Z5463 u63 63) u86 86) u96 96) u127 127)⟩,⟨Z1114,(R u49 Z2526 49),(R Z4350 u86 86),(R (R (R Z5846 u63 63) u106 106) u127 127)⟩⟩,⟨⟨⟨Z159,(R (R Z6941 u16 16) u80 80),Z159,Z159⟩,(R u113 (R u65 Z1695 65) 113),(R u60 Z3009 60),(R (R (R Z4888 u63 63) u106 106) u127 127)⟩,⟨⟨Z483,(R (R (R (R Z7427 u16 16) u44 44) u80 80) u88 88),Z483,Z483⟩,(R u104 (R u103 Z2058 103) 104),Z3500,(R (R (R Z5221 u63 63) u86 86) u127 127)⟩,⟨⟨Z958,(R (R Z7636 u44 44) u88 88),Z958,Z958⟩,(R u45 Z2331 45),Z3866,(R Z5536 u96 96)⟩,⟨Z1210,(R u49 Z2576 49),(R (R (R Z4468 u63 63) u90 90) u127 127),Z6739⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z6788 u16 16) u80 80),(R u65 Z29 65),(R u65 Z29 65)⟩,Z1369,Z2670,(R (R (R Z4670 u63 63) u106 106) u127 127)⟩,⟨⟨Z262,(R (R (R Z7081 u16 16) u64 64) u80 80),Z262,Z262⟩,Z1821,(R (R (R Z3315 u96 96) u124 124) u127 127),(R (R Z5046 u63 63) u127 127)⟩,⟨⟨Z565,(R (R (R Z7468 u16 16) u44 44) u80 80),Z565,Z565⟩,(R Z2157 u44 44),Z3620,Z5328⟩,⟨⟨Z1000,(R (R Z7753 u44 44) u64 64),Z1000,Z1000⟩,(R (R (R (R Z2460 u16 16) u40 40) u44 44) u64 64),(R (R Z4120 u63 63) u127 127),(R (R (R Z5649 u63 63) u90 90) u127 127)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z6819 u88 88),(R u65 Z64 65),(R u65 Z64 65)⟩,Z1424,(R u126 Z2774 126),(R Z4777 u106 106)⟩,⟨⟨Z334,(R (R Z7197 u16 16) u80 80),Z334,Z334⟩,(R u104 Z1857 104),Z3378,(R (R (R (R Z5101 u63 63) u78 78) u86 86) u127 127)⟩,⟨⟨Z615,Z7490,Z615,Z615⟩,Z2235,Z3735,(R (R (R Z5432 u86 86) u90 90) u96 96)⟩,⟨⟨Z1031,(R Z7841 u64 64),Z1031,Z1031⟩,(R u113 Z2512 113),Z4218,(R (R (R Z5746 u63 63) u96 96) u127 127)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z6875,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u29 Z1564 29),(R u104 Z2872 104),(R (R Z4827 u90 90) u96 96)⟩,⟨⟨(R u104 Z383 104),(R (R Z7406 u16 16) u80 80),(R u104 Z383 104),(R u104 Z383 104)⟩,(R u104 Z1963 104),Z3456,(R Z5159 u78 78)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z7571 u44 44) u88 88),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,(R u45 Z2298 45),Z3818,(R Z5476 u86 86)⟩,⟨Z1155,(R u49 Z2531 49),(R (R (R Z4368 u63 63) u86 86) u127 127),(R (R Z6043 u16 16) u80 80)⟩⟩,⟨⟨⟨Z175,(R Z6952 u44 44),Z175,Z175⟩,Z1723,(R (R Z3046 u124 124) u127 127),(R (R (R Z4920 u63 63) u78 78) u127 127)⟩,⟨⟨(R (R (R Z510 u78 78) u90 90) u106 106),(R (R (R (R Z7433 u16 16) u64 64) u80 80) u88 88),(R (R (R Z510 u78 78) u90 90) u106 106),(R (R (R Z510 u78 78) u90 90) u106 106)⟩,(R u104 (R u103 Z2062 103) 104),Z3531,(R Z5243 u90 90)⟩,⟨⟨Z967,(R Z7646 u88 88),Z967,Z967⟩,(R u109 Z2357 109),(R Z3990 u86 86),(R (R Z5550 u63 63) u127 127)⟩,⟨Z1214,(R u49 Z2587 49),Z4494,Z6745⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z6759,(R u1 Z11 1),(R u1 Z11 1)⟩,Z1220,(R u113 Z2603 113),(R (R (R Z4550 u63 63) u96 96) u127 127)⟩,⟨⟨Z187,Z7058,Z187,Z187⟩,(R Z1760 u106 106),(R u60 Z3054 60),(R (R (R Z4965 u63 63) u86 86) u127 127)⟩,⟨⟨Z531,(R (R (R Z7443 u16 16) u64 64) u80 80),Z531,Z531⟩,(R u104 Z2069 104),Z3566,(R (R Z5276 u63 63) u127 127)⟩,⟨⟨Z989,(R (R Z7668 u44 44) u88 88),Z989,Z989⟩,(R u45 Z2395 45),(R (R Z4048 u63 63) u127 127),(R (R (R Z5571 u63 63) u106 106) u127 127)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z6794 u88 88),(R u1 Z37 1),(R u1 Z37 1)⟩,Z1394,(R Z2678 u124 124),(R (R Z4692 u63 63) u127 127)⟩,⟨⟨(R (R Z294 u78 78) u86 86),(R Z7136 u64 64),(R (R Z294 u78 78) u86 86),(R (R Z294 u78 78) u86 86)⟩,Z1846,Z3335,(R (R Z5060 u78 78) u90 90)⟩,⟨⟨(R (R Z588 u16 16) u44 44),(R (R (R (R Z7473 u16 16) u44 44) u64 64) u80 80),(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,Z2189,Z3642,(R Z5369 u96 96)⟩,⟨⟨Z1005,(R Z7778 u44 44),Z1005,Z1005⟩,(R u104 Z2475 104),(R (R Z4146 u78 78) u96 96),(R Z5688 u106 106)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z6841 u44 44),(R u65 Z69 65),(R u65 Z69 65)⟩,(R u60 Z1432 60),(R u103 Z2823 103),(R (R Z4802 u86 86) u96 96)⟩,⟨⟨(R u103 Z344 103),(R (R Z7296 u16 16) u80 80),(R u103 Z344 103),(R u103 Z344 103)⟩,(R u104 Z1862 104),Z3395,(R (R Z5118 u78 78) u90 90)⟩,⟨⟨(R (R Z694 u16 16) u30 30),(R Z7506 u88 88),(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,Z2241,Z3761,(R (R (R (R Z5442 u63 63) u86 86) u90 90) u127 127)⟩,⟨(R Z1040 u88 88),(R u113 Z2518 113),Z4298,(R (R Z5782 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z6932 u16 16) u80 80),(R u65 Z118 65),(R u65 Z118 65)⟩,(R (R (R Z1629 u16 16) u30 30) u64 64),(R u104 Z2883 104),(R (R Z4852 u96 96) u106 106)⟩,⟨⟨(R u65 Z441 65),(R (R Z7413 u16 16) u80 80),(R u65 Z441 65),(R u65 Z441 65)⟩,(R u104 (R u103 Z2009 103) 104),Z3488,(R (R (R Z5182 u63 63) u78 78) u127 127)⟩,⟨⟨Z907,(R Z7598 u44 44),Z907,Z907⟩,(R u109 Z2314 109),Z3829,(R (R (R Z5502 u63 63) u86 86) u127 127)⟩,⟨(R (R (R Z1196 u85 85) u88 88) u95 95),(R u113 Z2552 113),(R (R Z4419 u63 63) u127 127),(R (R (R Z6323 u16 16) u44 44) u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z6779 u16 16) u80 80),(R u65 Z21 65),(R u65 Z21 65)⟩,Z1321,(R u113 Z2614 113),(R Z4596 u106 106)⟩,⟨⟨Z192,(R (R Z7071 u16 16) u80 80),Z192,Z192⟩,Z1765,(R (R u60 (R Z3075 u44 44) 60) u64 64),(R (R Z5001 u63 63) u127 127)⟩,⟨⟨Z545,(R (R Z7448 u16 16) u80 80),Z545,Z545⟩,(R u104 Z2082 104),Z3613,(R (R (R Z5297 u63 63) u106 106) u127 127)⟩,⟨⟨Z993,(R Z7698 u44 44),Z993,Z993⟩,(R u109 (R u103 Z2419 103) 109),(R Z4070 u90 90),(R (R Z5599 u90 90) u96 96)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z6803,(R u1 Z41 1),(R u1 Z41 1)⟩,(R (R Z1412 u89 89) u95 95),(R u49 Z2682 49),(R (R Z4750 u63 63) u127 127)⟩,⟨⟨(R (R Z298 u78 78) u86 86),(R Z7154 u44 44),(R (R Z298 u78 78) u86 86),(R (R Z298 u78 78) u86 86)⟩,(R u104 Z1850 104),Z3352,(R (R (R Z5072 u63 63) u78 78) u127 127)⟩,⟨⟨Z600,(R (R Z7481 u16 16) u80 80),Z600,Z600⟩,Z2219,Z3651,(R (R Z5411 u63 63) u127 127)⟩,⟨⟨Z1018,Z7788,Z1018,Z1018⟩,(R u49 Z2495 49),(R Z4166 u78 78),(R (R (R Z5716 u63 63) u96 96) u127 127)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z6852,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u29 Z1474 29),Z2844,(R (R (R Z4812 u63 63) u86 86) u127 127)⟩,⟨⟨Z354,(R (R Z7305 u16 16) u80 80),Z354,Z354⟩,(R u109 (R u103 Z1912 103) 109),Z3428,(R (R (R Z5137 u63 63) u78 78) u127 127)⟩,⟨⟨(R (R (R Z771 u77 77) u80 80) u95 95),Z7534,(R (R (R Z771 u77 77) u80 80) u95 95),(R (R (R Z771 u77 77) u80 80) u95 95)⟩,(R (R Z2289 u106 106) u124 124),Z3774,(R (R Z5458 u86 86) u96 96)⟩,⟨Z1107,(R u49 Z2523 49),(R (R Z4318 u86 86) u90 90),(R (R Z5810 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z6936 u16 16) u80 80),(R u65 Z129 65),(R u65 Z129 65)⟩,(R u49 (R u1 Z1675 1) 49),(R u60 Z2961 60),(R (R Z4867 u63 63) u127 127)⟩,⟨⟨Z475,(R (R (R Z7422 u16 16) u64 64) u80 80),Z475,Z475⟩,(R u103 Z2022 103),Z3495,(R (R Z5211 u86 86) u96 96)⟩,⟨⟨(R (R Z934 u86 86) u90 90),(R Z7614 u44 44),(R (R Z934 u86 86) u90 90),(R (R Z934 u86 86) u90 90)⟩,(R u109 Z2322 109),Z3855,Z5527⟩,⟨Z1204,(R u113 Z2557 113),(R Z4450 u90 90),Z6732⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z6783 u16 16) u80 80),(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z1333 u30 30),(R u60 Z2645 60),(R (R Z4619 u63 63) u127 127)⟩,⟨⟨(R u65 Z221 65),(R (R Z7077 u16 16) u80 80),(R u65 Z221 65),(R u65 Z221 65)⟩,(R Z1791 u39 39),(R u126 (R u94 Z3199 94) 126),(R (R Z5028 u63 63) u127 127)⟩,⟨⟨Z561,(R (R (R Z7454 u16 16) u44 44) u80 80),Z561,Z561⟩,(R u109 Z2121 109),Z3617,(R (R Z5316 u86 86) u96 96)⟩,⟨⟨Z997,(R Z7734 u44 44),Z997,Z997⟩,(R (R (R Z2456 u40 40) u44 44) u64 64),Z4106,(R Z5621 u90 90)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z6811 u44 44),(R u1 Z45 1),(R u1 Z45 1)⟩,Z1419,Z2757,(R (R (R Z4767 u63 63) u78 78) u127 127)⟩,⟨⟨Z308,(R (R (R Z7190 u16 16) u80 80) u88 88),Z308,Z308⟩,Z1854,Z3372,(R (R (R Z5091 u78 78) u86 86) u96 96)⟩,⟨⟨Z607,(R (R Z7486 u16 16) u80 80),Z607,Z607⟩,Z2229,Z3710,(R Z5426 u86 86)⟩,⟨⟨Z1025,(R (R Z7822 u44 44) u64 64),Z1025,Z1025⟩,(R u113 Z2509 113),(R (R (R Z4188 u63 63) u78 78) u127 127),(R (R Z5734 u96 96) u106 106)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z6864 u44 44),(R u1 Z100 1),(R u1 Z100 1)⟩,(R u29 Z1554 29),(R (R Z2866 u40 40) u64 64),Z4821⟩,⟨⟨(R (R Z377 u16 16) u40 40),(R (R Z7401 u16 16) u80 80),(R (R Z377 u16 16) u40 40),(R (R Z377 u16 16) u40 40)⟩,(R u104 Z1951 104),Z3452,(R (R (R (R Z5147 u63 63) u78 78) u96 96) u127 127)⟩,⟨⟨(R (R Z776 u77 77) u95 95),(R Z7547 u44 44),(R (R Z776 u77 77) u95 95),(R (R Z776 u77 77) u95 95)⟩,(R Z2293 u124 124),Z3800,(R Z5469 u86 86)⟩,⟨(R Z1119 u30 30),(R u49 Z2528 49),(R Z4354 u86 86),(R (R Z5856 u63 63) u127 127)⟩⟩,⟨⟨⟨Z162,(R (R Z6943 u16 16) u80 80),Z162,Z162⟩,(R u113 (R u65 Z1701 65) 113),(R Z3025 u63 63),(R (R Z4893 u63 63) u127 127)⟩,⟨⟨(R (R Z506 u78 78) u90 90),(R (R (R Z7428 u16 16) u80 80) u88 88),(R (R Z506 u78 78) u90 90),(R (R Z506 u78 78) u90 90)⟩,(R u104 (R u103 Z2059 103) 104),Z3501,(R (R Z5234 u63 63) u127 127)⟩,⟨⟨Z959,(R Z7637 u88 88),Z959,Z959⟩,(R u45 Z2333 45),Z3868,(R Z5537 u96 96)⟩,⟨Z1211,(R u49 Z2578 49),(R Z4470 u96 96),(R Z6741 u44 44)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z6789 u16 16) u80 80),(R u65 Z30 65),(R u65 Z30 65)⟩,Z1370,Z2673,(R (R (R Z4671 u63 63) u106 106) u127 127)⟩,⟨⟨Z263,Z7086,Z263,Z263⟩,Z1822,Z3317,Z5047⟩,⟨⟨Z567,(R (R (R Z7469 u16 16) u44 44) u80 80),Z567,Z567⟩,(R Z2158 u44 44),Z3632,(R Z5342 u90 90)⟩,⟨⟨Z1001,(R Z7762 u64 64),Z1001,Z1001⟩,(R (R (R (R Z2461 u16 16) u40 40) u44 44) u64 64),(R Z4122 u78 78),(R Z5658 u96 96)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z6820 u88 88),(R u65 Z65 65),(R u65 Z65 65)⟩,Z1425,(R Z2783 u86 86),(R (R Z4783 u63 63) u127 127)⟩,⟨⟨(R u103 Z335 103),(R (R Z7200 u16 16) u80 80),(R u103 Z335 103),(R u103 Z335 103)⟩,Z1858,Z3384,(R (R Z5104 u78 78) u96 96)⟩,⟨⟨(R Z616 u80 80),Z7492,(R Z616 u80 80),(R Z616 u80 80)⟩,Z2237,Z3756,(R (R Z5434 u86 86) u90 90)⟩,⟨⟨Z1035,(R Z7842 u64 64),Z1035,Z1035⟩,(R u113 Z2513 113),(R (R Z4250 u63 63) u127 127),(R (R (R Z5749 u63 63) u96 96) u127 127)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z6878,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u29 Z1565 29),(R u104 Z2874 104),(R Z4829 u90 90)⟩,⟨⟨(R u104 Z386 104),(R (R Z7409 u16 16) u80 80),(R u104 Z386 104),(R u104 Z386 104)⟩,(R u104 Z1965 104),Z3458,(R Z5160 u78 78)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z7572 u88 88),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,(R u45 Z2304 45),Z3821,(R (R (R Z5480 u63 63) u86 86) u127 127)⟩,⟨Z1158,(R u49 Z2532 49),(R Z4378 u96 96),(R (R Z6295 u16 16) u80 80)⟩⟩,⟨⟨⟨Z176,(R (R Z6975 u44 44) u88 88),Z176,Z176⟩,Z1735,(R (R Z3047 u124 124) u127 127),(R (R Z4936 u63 63) u127 127)⟩,⟨⟨(R (R (R Z511 u78 78) u90 90) u106 106),(R (R Z7435 u16 16) u80 80),(R (R (R Z511 u78 78) u90 90) u106 106),(R (R (R Z511 u78 78) u90 90) u106 106)⟩,(R u104 (R u103 Z2063 103) 104),Z3545,(R (R (R Z5246 u63 63) u90 90) u127 127)⟩,⟨⟨Z983,(R (R Z7651 u64 64) u88 88),Z983,Z983⟩,(R u126 (R u109 Z2358 109) 126),(R Z4006 u96 96),Z5554⟩,⟨Z1215,(R u49 Z2588 49),Z4498,Z6746⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z6760,(R u1 Z18 1),(R u1 Z18 1)⟩,Z1221,(R u113 Z2604 113),(R (R (R Z4551 u63 63) u96 96) u127 127)⟩,⟨⟨Z189,Z7059,Z189,Z189⟩,Z1761,(R u60 Z3056 60),(R (R Z4978 u63 63) u127 127)⟩,⟨⟨Z536,(R (R Z7444 u16 16) u80 80),Z536,Z536⟩,(R u104 Z2071 104),Z3575,(R Z5278 u106 106)⟩,⟨⟨Z990,(R (R Z7669 u44 44) u88 88),Z990,Z990⟩,(R u109 Z2409 109),(R Z4050 u78 78),(R (R Z5576 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z6797,(R u1 Z38 1),(R u1 Z38 1)⟩,(R (R Z1407 u89 89) u95 95),(R Z2679 u124 124),(R (R Z4707 u63 63) u127 127)⟩,⟨⟨(R Z295 u78 78),(R Z7138 u44 44),(R Z295 u78 78),(R Z295 u78 78)⟩,Z1847,Z3337,(R (R Z5062 u78 78) u96 96)⟩,⟨⟨(R (R Z591 u16 16) u44 44),(R (R Z7475 u16 16) u80 80),(R (R Z591 u16 16) u44 44),(R (R Z591 u16 16) u44 44)⟩,Z2209,Z3644,(R Z5375 u106 106)⟩,⟨⟨Z1007,(R Z7779 u44 44),Z1007,Z1007⟩,(R u104 Z2478 104),(R Z4154 u78 78),(R (R Z5697 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z6847 u64 64),(R u65 Z70 65),(R u65 Z70 65)⟩,Z1447,(R u103 Z2832 103),(R Z4803 u86 86)⟩,⟨⟨(R u103 Z346 103),(R (R Z7297 u16 16) u80 80),(R u103 Z346 103),(R u103 Z346 103)⟩,(R u104 Z1863 104),Z3417,(R (R (R Z5120 u78 78) u90 90) u106 106)⟩,⟨⟨(R (R Z695 u16 16) u30 30),Z7516,(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,Z2275,Z3762,(R (R (R Z5453 u63 63) u86 86) u127 127)⟩,⟨(R Z1041 u88 88),(R u113 Z2519 113),(R (R Z4310 u63 63) u127 127),(R (R Z5785 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z6933 u16 16) u80 80),(R u65 Z125 65),(R u65 Z125 65)⟩,(R (R (R Z1630 u16 16) u30 30) u64 64),(R u113 Z2927 113),(R Z4854 u96 96)⟩,⟨⟨(R u65 Z447 65),(R (R (R Z7416 u16 16) u44 44) u80 80),(R u65 Z447 65),(R u65 Z447 65)⟩,(R u104 (R u103 Z2010 103) 104),Z3489,(R (R (R Z5186 u63 63) u78 78) u127 127)⟩,⟨⟨(R (R Z930 u86 86) u90 90),Z7600,(R (R Z930 u86 86) u90 90),(R (R Z930 u86 86) u90 90)⟩,(R u109 Z2315 109),Z3830,(R (R (R Z5505 u63 63) u86 86) u127 127)⟩,⟨(R (R (R Z1198 u85 85) u88 88) u95 95),(R u113 Z2553 113),(R (R Z4426 u90 90) u96 96),(R (R Z6343 u16 16) u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z6780 u16 16) u80 80),(R u65 Z22 65),(R u65 Z22 65)⟩,Z1322,(R u113 Z2615 113),Z4602⟩,⟨⟨Z193,(R (R Z7072 u16 16) u80 80),Z193,Z193⟩,Z1774,(R (R u60 (R Z3078 u44 44) 60) u64 64),(R (R (R Z5011 u63 63) u96 96) u127 127)⟩,⟨⟨Z548,(R (R Z7449 u16 16) u80 80),Z548,Z548⟩,Z2083,Z3614,(R (R Z5302 u63 63) u127 127)⟩,⟨⟨Z994,(R Z7722 u64 64),Z994,Z994⟩,(R u109 Z2421 109),Z4086,(R (R Z5603 u90 90) u96 96)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z6805 u64 64),(R u1 Z42 1),(R u1 Z42 1)⟩,Z1413,(R u113 Z2708 113),(R (R Z4755 u78 78) u90 90)⟩,⟨⟨(R (R Z299 u78 78) u86 86),(R (R Z7157 u44 44) u64 64),(R (R Z299 u78 78) u86 86),(R (R Z299 u78 78) u86 86)⟩,(R u104 Z1851 104),Z3353,(R (R (R Z5087 u63 63) u78 78) u127 127)⟩,⟨⟨Z601,(R (R (R Z7482 u16 16) u64 64) u80 80),Z601,Z601⟩,Z2220,Z3656,(R (R Z5420 u86 86) u96 96)⟩,⟨⟨Z1019,(R Z7790 u64 64),Z1019,Z1019⟩,(R u49 Z2505 49),(R Z4170 u78 78),(R (R Z5718 u96 96) u106 106)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z6853,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u29 Z1475 29),Z2847,(R Z4815 u96 96)⟩,⟨⟨Z356,(R (R Z7398 u16 16) u80 80),Z356,Z356⟩,Z1924,Z3434,(R (R Z5139 u78 78) u96 96)⟩,⟨⟨(R (R Z772 u77 77) u80 80),Z7535,(R (R Z772 u77 77) u80 80),(R (R Z772 u77 77) u80 80)⟩,(R Z2290 u106 106),Z3793,(R (R Z5459 u86 86) u96 96)⟩,⟨Z1108,(R u49 Z2524 49),(R (R Z4326 u86 86) u96 96),(R (R Z5813 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R (R Z6939 u16 16) u44 44) u80 80),(R u65 Z130 65),(R u65 Z130 65)⟩,(R u49 (R u1 Z1678 1) 49),(R u60 Z2962 60),Z4871⟩,⟨⟨Z477,(R (R (R Z7423 u16 16) u80 80) u88 88),Z477,Z477⟩,(R u103 Z2029 103),Z3496,(R Z5213 u86 86)⟩,⟨⟨Z936,(R (R Z7617 u44 44) u64 64),Z936,Z936⟩,(R (R u109 (R Z2328 u77 77) 109) u125 125),Z3860,(R (R Z5531 u63 63) u127 127)⟩,⟨Z1205,(R u113 Z2558 113),(R Z4454 u90 90),Z6734⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R Z6786 u16 16) u44 44) u80 80),(R u65 Z26 65),(R u65 Z26 65)⟩,Z1360,Z2651,(R (R Z4620 u63 63) u127 127)⟩,⟨⟨(R u65 Z227 65),(R (R Z7078 u16 16) u80 80),(R u65 Z227 65),(R u65 Z227 65)⟩,Z1815,(R u126 (R Z3205 u125 125) 126),(R Z5037 u106 106)⟩,⟨⟨Z562,(R (R Z7459 u16 16) u80 80),Z562,Z562⟩,(R Z2133 u106 106),Z3618,(R Z5322 u86 86)⟩,⟨⟨Z998,(R Z7740 u64 64),Z998,Z998⟩,(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R Z4118 u63 63) u127 127),(R (R (R Z5642 u63 63) u90 90) u127 127)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z6815,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u60 Z1420 60),(R u126 Z2762 126),(R Z4771 u90 90)⟩,⟨⟨(R Z323 u39 39),(R (R Z7191 u16 16) u80 80),(R Z323 u39 39),(R Z323 u39 39)⟩,(R u104 Z1855 104),Z3373,(R (R Z5093 u78 78) u86 86)⟩,⟨⟨Z611,(R (R (R Z7488 u16 16) u64 64) u80 80),Z611,Z611⟩,Z2230,Z3715,(R Z5427 u86 86)⟩,⟨⟨Z1029,(R (R Z7826 u44 44) u64 64),Z1029,Z1029⟩,(R u113 Z2510 113),(R Z4194 u86 86),(R (R (R (R Z5737 u63 63) u96 96) u106 106) u127 127)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z6865 u44 44),(R u1 Z101 1),(R u1 Z101 1)⟩,(R u29 Z1555 29),Z2867,Z4822⟩,⟨⟨(R (R Z379 u16 16) u40 40),(R (R (R Z7404 u16 16) u44 44) u80 80),(R (R Z379 u16 16) u40 40),(R (R Z379 u16 16) u40 40)⟩,(R u104 Z1961 104),Z3454,(R (R (R Z5156 u63 63) u78 78) u127 127)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z7551 u44 44) u64 64),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,(R (R Z2294 u106 106) u124 124),Z3811,(R (R (R Z5472 u63 63) u86 86) u127 127)⟩,⟨Z1148,(R u49 Z2529 49),(R (R (R Z4366 u63 63) u86 86) u127 127),(R (R Z5859 u63 63) u127 127)⟩⟩,⟨⟨⟨Z164,(R (R Z6944 u16 16) u80 80),Z164,Z164⟩,(R u113 (R u65 Z1704 65) 113),Z3041,(R (R Z4897 u63 63) u127 127)⟩,⟨⟨(R (R (R Z508 u78 78) u90 90) u106 106),(R (R (R Z7429 u16 16) u80 80) u88 88),(R (R (R Z508 u78 78) u90 90) u106 106),(R (R (R Z508 u78 78) u90 90) u106 106)⟩,(R u104 (R u103 Z2060 103) 104),Z3505,(R (R Z5236 u90 90) u96 96)⟩,⟨⟨Z960,(R Z7643 u88 88),Z960,Z960⟩,(R u45 Z2336 45),Z3875,(R Z5538 u96 96)⟩,⟨Z1212,(R u49 Z2579 49),Z4478,Z6743⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z6791 u16 16) u80 80),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1375,(R Z2675 u124 124),(R (R (R Z4672 u63 63) u106 106) u127 127)⟩,⟨⟨Z267,Z7098,Z267,Z267⟩,Z1828,Z3321,(R (R Z5050 u63 63) u127 127)⟩,⟨⟨Z568,(R (R (R Z7470 u16 16) u44 44) u80 80),Z568,Z568⟩,(R Z2159 u44 44),Z3633,(R (R (R Z5351 u63 63) u90 90) u127 127)⟩,⟨⟨Z1002,(R Z7765 u64 64),Z1002,Z1002⟩,(R u104 Z2466 104),(R (R Z4130 u78 78) u86 86),(R (R (R Z5662 u63 63) u96 96) u127 127)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z6822 u44 44) u88 88),(R u65 Z66 65),(R u65 Z66 65)⟩,(R u60 Z1426 60),Z2794,(R Z4788 u96 96)⟩,⟨⟨(R u103 Z336 103),(R Z7258 u44 44),(R u103 Z336 103),(R u103 Z336 103)⟩,Z1859,Z3385,(R Z5110 u78 78)⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z7495,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,Z2238,Z3758,(R (R (R Z5436 u86 86) u90 90) u106 106)⟩,⟨⟨(R Z1036 u88 88),(R Z7852 u64 64),(R Z1036 u88 88),(R Z1036 u88 88)⟩,(R u113 Z2514 113),(R (R Z4251 u63 63) u127 127),(R (R Z5760 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z6879,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u29 Z1567 29),Z2877,(R (R (R Z4837 u63 63) u90 90) u127 127)⟩,⟨⟨(R u104 Z392 104),(R (R (R Z7410 u16 16) u64 64) u80 80),(R u104 Z392 104),(R u104 Z392 104)⟩,(R u104 Z1966 104),Z3460,(R (R (R Z5164 u63 63) u78 78) u127 127)⟩,⟨⟨Z883,Z7582,Z883,Z883⟩,(R u45 Z2305 45),Z3823,(R (R Z5489 u86 86) u106 106)⟩,⟨Z1167,(R u113 Z2549 113),Z4402,(R (R (R Z6303 u16 16) u80 80) u88 88)⟩⟩,⟨⟨⟨Z181,(R Z7017 u44 44),Z181,Z181⟩,Z1736,(R (R Z3048 u124 124) u127 127),Z4942⟩,⟨⟨Z512,(R (R (R Z7437 u16 16) u44 44) u80 80),Z512,Z512⟩,(R u104 (R u103 Z2064 103) 104),Z3546,(R Z5259 u96 96)⟩,⟨⟨Z985,(R (R Z7653 u44 44) u88 88),Z985,Z985⟩,(R u126 (R u109 Z2363 109) 126),Z4034,(R (R Z5558 u63 63) u127 127)⟩,⟨Z1216,(R u49 Z2590 49),(R (R Z4510 u63 63) u127 127),Z6750⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z6766,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1224,(R u113 Z2605 113),(R (R (R Z4552 u63 63) u96 96) u127 127)⟩,⟨⟨Z190,(R (R Z7068 u16 16) u80 80),Z190,Z190⟩,(R Z1762 u106 106),(R u60 Z3061 60),(R Z4986 u90 90)⟩,⟨⟨Z541,(R (R (R Z7446 u16 16) u44 44) u80 80),Z541,Z541⟩,(R u104 Z2074 104),Z3589,(R (R Z5284 u63 63) u127 127)⟩,⟨⟨Z991,(R (R Z7670 u44 44) u88 88),Z991,Z991⟩,(R u109 (R u103 Z2410 103) 109),Z4058,(R (R Z5580 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z6799 u44 44),(R u1 Z39 1),(R u1 Z39 1)⟩,(R (R Z1409 u89 89) u95 95),(R Z2680 u124 124),(R (R Z4708 u63 63) u127 127)⟩,⟨⟨(R Z296 u86 86),Z7140,(R Z296 u86 86),(R Z296 u86 86)⟩,Z1848,Z3339,(R Z5064 u78 78)⟩,⟨⟨Z593,(R (R Z7477 u16 16) u80 80),Z593,Z593⟩,(R Z2210 u44 44),Z3645,(R Z5398 u106 106)⟩,⟨⟨Z1008,(R Z7780 u44 44),Z1008,Z1008⟩,(R Z2484 u80 80),(R (R Z4162 u78 78) u106 106),(R (R Z5701 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z6849 u44 44),(R u65 Z71 65),(R u65 Z71 65)⟩,(R (R (R Z1462 u90 90) u96 96) u124 124),(R Z2835 u127 127),(R Z4808 u86 86)⟩,⟨⟨Z347,(R (R (R Z7300 u16 16) u44 44) u80 80),Z347,Z347⟩,Z1864,Z3422,(R (R Z5123 u78 78) u90 90)⟩,⟨⟨(R Z747 u16 16),(R Z7530 u64 64),(R Z747 u16 16),(R Z747 u16 16)⟩,Z2277,Z3763,(R (R Z5455 u86 86) u96 96)⟩,⟨(R u29 Z1044 29),(R u113 Z2521 113),(R Z4314 u86 86),(R (R (R Z5801 u63 63) u106 106) u127 127)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R (R Z6934 u16 16) u80 80) u88 88),(R u65 Z126 65),(R u65 Z126 65)⟩,(R (R (R Z1632 u16 16) u30 30) u64 64),(R u113 Z2933 113),(R Z4855 u96 96)⟩,⟨⟨Z471,(R (R Z7417 u16 16) u80 80),Z471,Z471⟩,(R u104 (R u103 Z2011 103) 104),Z3491,(R (R (R Z5189 u63 63) u78 78) u127 127)⟩,⟨⟨(R Z932 u86 86),Z7601,(R Z932 u86 86),(R Z932 u86 86)⟩,(R u109 Z2318 109),Z3831,(R (R Z5510 u90 90) u96 96)⟩,⟨(R (R Z1199 u88 88) u95 95),(R u113 Z2554 113),(R Z4434 u90 90),Z6726⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z6781 u16 16) u80 80) u88 88),(R u65 Z23 65),(R u65 Z23 65)⟩,Z1327,(R u113 Z2617 113),Z4604⟩,⟨⟨Z194,(R (R (R Z7075 u16 16) u44 44) u80 80),Z194,Z194⟩,(R Z1788 u39 39),(R u126 Z3195 126),(R (R Z5020 u63 63) u127 127)⟩,⟨⟨Z557,(R (R Z7451 u16 16) u80 80),Z557,Z557⟩,(R u45 Z2084 45),Z3615,(R (R Z5306 u63 63) u127 127)⟩,⟨⟨Z995,(R Z7731 u64 64),Z995,Z995⟩,(R u109 (R u103 Z2423 103) 109),(R Z4094 u106 106),(R (R (R (R Z5607 u63 63) u90 90) u96 96) u127 127)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z6806 u88 88),(R u1 Z43 1),(R u1 Z43 1)⟩,Z1414,Z2750,(R Z4759 u78 78)⟩,⟨⟨Z300,(R (R Z7188 u16 16) u80 80),Z300,Z300⟩,Z1852,Z3357,(R (R Z5088 u78 78) u86 86)⟩,⟨⟨Z605,(R (R Z7484 u16 16) u80 80),Z605,Z605⟩,Z2223,Z3675,(R Z5422 u86 86)⟩,⟨⟨Z1023,(R Z7793 u64 64),Z1023,Z1023⟩,(R u113 Z2506 113),(R (R (R Z4186 u63 63) u78 78) u127 127),(R (R (R Z5724 u63 63) u96 96) u127 127)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z6854,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u29 Z1476 29),Z2853,Z4817⟩,⟨⟨Z359,(R (R (R Z7399 u16 16) u80 80) u88 88),Z359,Z359⟩,Z1943,Z3437,(R (R Z5143 u78 78) u96 96)⟩,⟨⟨(R (R (R Z773 u77 77) u80 80) u95 95),Z7536,(R (R (R Z773 u77 77) u80 80) u95 95),(R (R (R Z773 u77 77) u80 80) u95 95)⟩,(R (R Z2291 u106 106) u124 124),Z3794,(R (R Z5460 u86 86) u96 96)⟩,⟨Z1111,(R u49 Z2525 49),(R Z4334 u86 86),(R Z5843 u106 106)⟩⟩,⟨⟨⟨Z141,(R (R Z6940 u16 16) u80 80),Z141,Z141⟩,(R u49 (R u1 Z1679 1) 49),(R (R (R Z2996 u90 90) u106 106) u124 124),(R (R Z4875 u63 63) u127 127)⟩,⟨⟨Z478,(R (R (R Z7425 u16 16) u80 80) u88 88),Z478,Z478⟩,(R u104 (R u103 Z2057 103) 104),Z3498,(R (R Z5215 u86 86) u106 106)⟩,⟨⟨Z957,Z7623,Z957,Z957⟩,(R u45 Z2330 45),Z3861,(R (R Z5535 u96 96) u106 106)⟩,⟨Z1209,Z2575,(R (R (R Z4466 u63 63) u90 90) u127 127),Z6735⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z6787 u16 16) u80 80),(R u65 Z28 65),(R u65 Z28 65)⟩,Z1368,Z2667,(R Z4654 u106 106)⟩,⟨⟨Z261,(R (R Z7080 u16 16) u80 80),Z261,Z261⟩,Z1818,(R u126 Z3304 126),(R (R (R Z5041 u63 63) u106 106) u127 127)⟩,⟨⟨Z563,(R (R (R Z7460 u16 16) u64 64) u80 80),Z563,Z563⟩,Z2156,Z3619,(R Z5323 u86 86)⟩,⟨⟨Z999,(R Z7748 u44 44),Z999,Z999⟩,(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R Z4119 u63 63) u127 127),(R (R (R Z5646 u63 63) u90 90) u127 127)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z6817 u64 64),(R u65 Z63 65),(R u65 Z63 65)⟩,(R u60 Z1423 60),(R u126 Z2771 126),(R Z4773 u96 96)⟩,⟨⟨(R Z325 u39 39),(R (R (R Z7195 u16 16) u44 44) u80 80),(R Z325 u39 39),(R Z325 u39 39)⟩,(R u104 Z1856 104),Z3375,(R (R Z5096 u78 78) u86 86)⟩,⟨⟨(R Z614 u80 80),(R Z7489 u88 88),(R Z614 u80 80),(R Z614 u80 80)⟩,Z2232,Z3716,(R (R (R Z5430 u63 63) u86 86) u127 127)⟩,⟨⟨Z1030,(R (R Z7829 u44 44) u64 64),Z1030,Z1030⟩,(R u113 Z2511 113),Z4206,(R (R (R Z5742 u63 63) u96 96) u127 127)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z6868 u44 44) u64 64),(R u1 Z102 1),(R u1 Z102 1)⟩,(R u29 Z1556 29),Z2871,(R (R Z4825 u63 63) u127 127)⟩,⟨⟨Z380,(R (R Z7405 u16 16) u80 80),Z380,Z380⟩,(R u104 Z1962 104),Z3455,(R (R Z5158 u78 78) u106 106)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z7567 u88 88),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,(R u45 Z2297 45),Z3813,(R Z5475 u86 86)⟩,⟨Z1154,(R u49 Z2530 49),(R (R (R Z4367 u63 63) u86 86) u127 127),(R (R Z5865 u63 63) u127 127)⟩⟩,⟨⟨⟨Z165,(R (R (R Z6945 u16 16) u64 64) u80 80),Z165,Z165⟩,(R u113 (R u65 Z1705 65) 113),Z3045,(R (R Z4900 u63 63) u127 127)⟩,⟨⟨(R (R Z509 u90 90) u106 106),(R (R (R Z7432 u16 16) u80 80) u88 88),(R (R Z509 u90 90) u106 106),(R (R Z509 u90 90) u106 106)⟩,(R u104 (R u103 Z2061 103) 104),Z3506,(R Z5238 u90 90)⟩,⟨⟨Z962,(R (R Z7645 u44 44) u88 88),Z962,Z962⟩,(R u45 Z2338 45),Z3881,(R (R (R Z5541 u63 63) u96 96) u127 127)⟩,⟨Z1213,(R u49 Z2586 49),Z4490,Z6744⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R (R (R Z6792 u16 16) u64 64) u80 80),(R u65 Z34 65),(R u65 Z34 65)⟩,Z1380,(R Z2676 u124 124),(R (R Z4690 u63 63) u127 127)⟩,⟨⟨Z268,(R Z7100 u44 44),Z268,Z268⟩,Z1834,Z3328,(R (R Z5053 u63 63) u127 127)⟩,⟨⟨Z573,(R (R (R Z7471 u16 16) u44 44) u80 80),Z573,Z573⟩,(R Z2160 u44 44),Z3637,(R (R Z5362 u63 63) u127 127)⟩,⟨⟨Z1003,(R Z7776 u44 44),Z1003,Z1003⟩,(R u104 Z2469 104),(R (R Z4138 u78 78) u90 90),(R (R Z5671 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z6823 u88 88),(R u65 Z67 65),(R u65 Z67 65)⟩,(R u60 Z1429 60),(R Z2809 u63 63),(R Z4799 u86 86)⟩,⟨⟨(R u103 Z341 103),Z7260,(R u103 Z341 103),(R u103 Z341 103)⟩,Z1860,Z3390,(R Z5111 u78 78)⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z7501 u88 88),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,Z2239,Z3759,(R (R Z5438 u86 86) u90 90)⟩,⟨(R Z1037 u88 88),(R u113 Z2515 113),(R (R Z4252 u63 63) u127 127),(R (R (R Z5773 u63 63) u106 106) u127 127)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z6902 u16 16) u80 80),(R u65 Z116 65),(R u65 Z116 65)⟩,(R (R Z1627 u16 16) u30 30),(R u104 Z2878 104),(R (R Z4848 u63 63) u127 127)⟩,⟨⟨(R u1 Z408 1),(R (R (R Z7411 u16 16) u80 80) u88 88),(R u1 Z408 1),(R u1 Z408 1)⟩,Z1969,Z3463,(R (R Z5174 u78 78) u106 106)⟩,⟨⟨Z904,(R Z7590 u44 44),Z904,Z904⟩,(R u45 Z2312 45),Z3824,(R (R (R (R Z5493 u63 63) u86 86) u106 106) u127 127)⟩,⟨Z1193,(R u113 Z2550 113),Z4406,(R (R Z6311 u16 16) u80 80)⟩⟩,⟨⟨⟨Z182,(R (R Z7038 u16 16) u80 80),Z182,Z182⟩,Z1737,(R Z3049 u124 124),(R (R Z4951 u63 63) u127 127)⟩,⟨⟨Z519,(R (R Z7439 u16 16) u80 80),Z519,Z519⟩,(R u104 (R u103 Z2065 103) 104),Z3547,(R (R Z5261 u96 96) u106 106)⟩,⟨⟨Z986,(R Z7654 u88 88),Z986,Z986⟩,(R u45 Z2383 45),(R (R Z4046 u63 63) u127 127),(R Z5567 u106 106)⟩,⟨Z1217,(R u49 Z2591 49),(R (R Z4526 u96 96) u106 106),Z6751⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p14679 ok14679)
