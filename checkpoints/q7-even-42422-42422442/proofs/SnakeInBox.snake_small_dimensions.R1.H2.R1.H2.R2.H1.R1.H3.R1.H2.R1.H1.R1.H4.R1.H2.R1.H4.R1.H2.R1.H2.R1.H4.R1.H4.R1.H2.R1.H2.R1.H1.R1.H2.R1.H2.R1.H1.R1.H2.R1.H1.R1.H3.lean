import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s21062 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 7084369463003828371480) (lf 57349) (lf 57349)) (node (lf 1315106069726666756) (lf 1071947981182058534) (lf 1315106069726666756) (lf 1315106069726666756)) (lf 117661167575174) (lf 7852679219)) (node (node (lf 110510650499207) (lf 7822194193255813709854) (lf 110510650499207) (lf 110510650499207)) (node (lf 91277957943850287122169870) (lf 114358605185036) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (lf 7449747527) (lf 3195139)) (node (node (lf 44531361882121) (lf 98967723868206) (lf 44531361882121) (lf 44531361882121)) (node (lf 1499191) (lf 127555697705016) (lf 1499191) (lf 1499191)) (lf 696345) (lf 3547567)) (node (node (lf 100615582834835) (lf 1107970729880502284) (lf 100615582834835) (lf 100615582834835)) (lf 4094074925) (lf 7047258181) (lf 9297870661063897497616))) (node (node (node (lf 1409392645) (lf 86871887822876) (lf 1409392645) (lf 1409392645)) (node (lf 100617059360903) (lf 936856485035114564) (lf 100617059360903) (lf 100617059360903)) (lf 57729796874309) (lf 139104664461525)) (node (node (lf 7453250302387237781643) (lf 9298059819944828796958) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 8781505959783715618958) (lf 130851414065166) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 16309199059) (lf 3195149)) (node (node (lf 936845489248239752) (lf 105565330604086) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 135802102669463) (lf 17181573200) (lf 135802102669463) (lf 135802102669463)) (lf 1728667) (lf 3318163)) (node (node (lf 1677910037) (lf 747682760227078164) (lf 1677910037) (lf 1677910037)) (lf 1564735) (lf 16443547813) (lf 7379562399781945344016))) (node (node (node (lf 7231862348606289805445) (lf 7895981168451274506268) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 33538393350181) (lf 1108016360619688046) (lf 33538393350181) (lf 33538393350181)) (lf 114912455598217) (lf 7986913385)) (node (node (lf 10537246853) (lf 116560312827956) (lf 10537246853) (lf 10537246853)) (node (lf 105564995944592) (lf 8560117993903508357140) (lf 105564995944592) (lf 105564995944592)) (lf 1098999269653364932) (lf 3408159)) (node (node (lf 83418980840616371656237074) (lf 117661971955796) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 4362543157) (lf 9076680890955053170744) (lf 4362543157) (lf 4362543157)) (lf 2072797) (lf 3285391)) (node (node (lf 101165338624136) (lf 1071941933532561430) (lf 101165338624136) (lf 101165338624136)) (lf 1564831) (lf 16040911047) (lf 7895909108658213191704))) (node (node (node (lf 11208351879) (lf 9298023790048298139676) (lf 11208351879) (lf 11208351879)) (node (lf 130304812884133) (lf 127552476479496) (lf 130304812884133) (lf 130304812884133)) (lf 13624713357) (lf 1139544861982818492)) (node (node (lf 96217938911371) (lf 2064508) (lf 96217938911371) (lf 96217938911371)) (node (lf 93091568025198314593337364) (lf 127554489745446) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 135804116066455) (lf 3244337)) (node (node (lf 117110136283269) (lf 1107970729612066824) (lf 117110136283269) (lf 117110136283269)) (lf 1564861) (lf 141302345474257) (lf 83572547584016)) (node (node (lf 990895282651873420) (lf 2097307) (lf 990895282651873420) (lf 990895282651873420)) (lf 1459221260487163973) (lf 1071986469458493610) (lf 1245208)))) (node (node (node (node (lf 1106053) (lf 7379562404179991855128) (lf 1106053) (lf 1106053)) (node (lf 125906229502117) (lf 882802294390292528) (lf 125906229502117) (lf 125906229502117)) (lf 1646665) (lf 16577880275)) (node (node (lf 110511187435657) (lf 7084333437505344225310) (lf 110511187435657) (lf 110511187435657)) (node (lf 105015240155303) (lf 7305793435686459179020) (lf 105015240155303) (lf 105015240155303)) (lf 12322848423588385046542) (lf 3350935)) (node (node (lf 79724190736521) (lf 7896161322331974303790) (lf 79724190736521) (lf 79724190736521)) (node (lf 30239992635415) (lf 108864805060676) (lf 30239992635415) (lf 30239992635415)) (lf 598041) (lf 3260741)) (node (node (lf 118207768879239) (lf 10403037198) (lf 118207768879239) (lf 118207768879239)) (lf 8389107757) (lf 7315693605) (lf 109960827043856))) (node (node (node (lf 4630683653) (lf 7084261378811794538524) (lf 4630683653) (lf 4630683653)) (node (lf 126456052375686) (lf 1107993270875504708) (lf 126456052375686) (lf 126456052375686)) (lf 57729259970569) (lf 1135041812513980628)) (node (node (lf 9887580933094851559428) (lf 138549069316126) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 26941189365777) (lf 7674674275065304383502) (lf 26941189365777) (lf 26941189365777)) (lf 1089988771796639890) (lf 3457297)) (node (node (lf 82814444134824463330082835) (lf 7822320312737077985344) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 135801968320663) (lf 135255768875116) (lf 135801968320663) (lf 135801968320663)) (lf 8389402717) (lf 3490145)) (node (node (lf 31337759285257) (lf 891797948303196180) (lf 31337759285257) (lf 31337759285257)) (lf 4228309039) (lf 7986815079) (lf 7896107262643771342864))) (node (node (node (lf 2617319431) (lf 95667980976156) (lf 2617319431) (lf 2617319431)) (node (lf 59927477723173) (lf 7305541231908302716936) (lf 59927477723173) (lf 59927477723173)) (lf 936859236700815496) (lf 958569)) (node (node (lf 1171471) (lf 109963377180726) (lf 1171471) (lf 1171471)) (node (lf 12148170899) (lf 127553416003606) (lf 12148170899) (lf 12148170899)) (lf 9003002017000365523092) (lf 3195173)) (node (node (lf 99516071190675) (lf 698136016694919176) (lf 99516071190675) (lf 99516071190675)) (node (lf 101717107974297) (lf 8560226106682844512324) (lf 101717107974297) (lf 101717107974297)) (lf 6510338079) (lf 3449251)) (node (node (lf 1286299) (lf 11141341222) (lf 1286299) (lf 1286299)) (lf 1441187619047669808) (lf 15503777959) (lf 6346391613663047041048))) (node (node (node (lf 13356032135) (lf 9298113862040845713436) (lf 13356032135) (lf 13356032135)) (node (lf 8707709976289488486564) (lf 7305793433487435923464) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 14027366541) (lf 17248936127)) (node (node (lf 783705509597364358) (lf 7084369473998944649260) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 134702322573461) (lf 17181229094) (lf 134702322573461) (lf 134702322573461)) (lf 1108003719927611542) (lf 3424567)) (node (node (lf 7822230218758660702340) (lf 698140415009931276) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 1564851) (lf 140752589652176) (lf 7379382255796850196496)) (node (node (lf 10551960982613777399830) (lf 882795697320525860) (lf 10551960982613777399830) (lf 10551960982613777399830)) (lf 1459221260487139332) (lf 16980484331) (lf 7822194189957278826520)))) (node (node (node (node (lf 1204359) (lf 9298023787849274884120) (lf 1204359) (lf 1204359)) (node (lf 125356406513796) (lf 1071953478740197424) (lf 125356406513796) (lf 125356406513796)) (lf 40136939708425) (lf 2007157)) (node (node (lf 900803498022609030) (lf 7822230222052832739358) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 131404458762415) (lf 90169483231246) (lf 131404458762415) (lf 131404458762415)) (lf 5436416017) (lf 3547567)) (node (node (lf 114908697059465) (lf 7084369478396991160372) (lf 114908697059465) (lf 114908697059465)) (node (lf 101717107957927) (lf 17181474884) (lf 101717107957927) (lf 101717107957927)) (lf 1827037) (lf 3211591)) (node (node (lf 118208171532423) (lf 891797947900542990) (lf 118208171532423) (lf 118208171532423)) (lf 12953559197) (lf 15906709733) (lf 94567664025616))) (node (node (node (lf 11074084997) (lf 9297870667660967264284) (lf 11074084997) (lf 11074084997)) (node (lf 11611234443) (lf 1071965573368102982) (lf 11611234443) (lf 11611234443)) (lf 7047028745) (lf 1135041811574325428)) (node (node (lf 95118293049483) (lf 1409068) (lf 95118293049483) (lf 95118293049483)) (node (lf 1369129474381430800) (lf 8560226076996030562318) (lf 1369129474381430800) (lf 1369129474381430800)) (lf 7852433429) (lf 3162391)) (node (node (lf 12013723795) (lf 116561118134336) (lf 12013723795) (lf 12013723795)) (node (lf 9076653869361651826838) (lf 1153018272636338212) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 8389369885) (lf 3309923)) (node (node (lf 84122774184073) (lf 10403102742) (lf 84122774184073) (lf 84122774184073)) (lf 12953575599) (lf 7449927719) (lf 9298113855443775946768))) (node (node (node (lf 2617434119) (lf 9297969746852769595420) (lf 2617434119) (lf 2617434119)) (node (lf 130304007577771) (lf 7305550239107557474312) (lf 130304007577771) (lf 130304007577771)) (lf 1663051) (lf 1693418338862825528)) (node (node (lf 25840603750411) (lf 138551351017536) (lf 25840603750411) (lf 25840603750411)) (node (lf 1089971177462849682) (lf 108862657576996) (lf 1089971177462849682) (lf 1089971177462849682)) (lf 7986667591) (lf 3162407)) (node (node (lf 99516339658901) (lf 747682759421771784) (lf 99516339658901) (lf 99516339658901)) (lf 105565532897460) (lf 1843423) (lf 3391869)) (node (node (lf 1286173) (lf 13288824902) (lf 1286173) (lf 1286173)) (lf 106115557171377) (lf 15638249700) (lf 86871619387416))) (node (node (node (lf 40133315338247) (lf 95668115193886) (lf 40133315338247) (lf 40133315338247)) (node (lf 8707709976289488437388) (lf 8560181037701221892104) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 15906414733) (lf 135255903944894)) (node (node (lf 1187857) (lf 105564659515436) (lf 1187857) (lf 1187857)) (node (lf 134702591025301) (lf 127555160834096) (lf 134702591025301) (lf 134702591025301)) (lf 794711) (lf 3506491)) (node (node (lf 47830836387863) (lf 792718755963994124) (lf 47830836387863) (lf 47830836387863)) (lf 1466523) (lf 1925349) (lf 7379400270195359711248)) (node (node (lf 855771350710796430) (lf 1098968479434702884) (lf 855771350710796430) (lf 855771350710796430)) (lf 15369674949) (lf 139104127590573) (lf 7084333434206809341976)))) (node (node (node (node (lf 872488965) (lf 9298113859841822457880) (lf 872488965) (lf 872488965)) (node (lf 56628540203047) (lf 1044936279022436408) (lf 56628540203047) (lf 56628540203047)) (lf 7047028807) (lf 68727329169461)) (node (node (lf 80396297311661228071944203) (lf 7379562407478526738462) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 7010555477762724118670) (lf 107761669537806) (lf 7010555477762724118670) (lf 7010555477762724118670)) (lf 14027399313) (lf 3260681)) (node (node (lf 114910844559497) (lf 105565196386356) (lf 114910844559497) (lf 114910844559497)) (node (lf 105015777091735) (lf 17181491270) (lf 105015777091735) (lf 105015777091735)) (lf 1827027) (lf 3359055)) (node (node (lf 7896026202252887867526) (lf 1098963530759962638) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 16980091061) (lf 16443613413) (lf 6715425569931664982032))) (node (node (node (lf 13221601413) (lf 105563585773596) (lf 13221601413) (lf 13221601413)) (node (lf 1053937981860438154) (lf 1071971070926241872) (lf 1053937981860438154) (lf 1053937981860438154)) (lf 128107132035271) (lf 16577781975)) (node (node (lf 9731940485) (lf 109962840309806) (lf 9731940485) (lf 9731940485)) (node (lf 106114751766673) (lf 135249863294996) (lf 106114751766673) (lf 106114751766673)) (lf 134705007206597) (lf 3391773)) (node (node (lf 46731190542357) (lf 138551351017536) (lf 46731190542357) (lf 46731190542357)) (node (lf 31339772813337) (lf 9076870031144286797860) (lf 31339772813337) (lf 31339772813337)) (lf 15101304989) (lf 3342697)) (node (node (lf 828746454143238280) (lf 882790749182656534) (lf 828746454143238280) (lf 828746454143238280)) (lf 12819292319) (lf 16577798375) (lf 6420169582758764707864))) (node (node (node (lf 10134560903) (lf 7379562406379015110684) (lf 10134560903) (lf 10134560903)) (node (lf 103915728511141) (lf 101164197019656) (lf 103915728511141) (lf 103915728511141)) (lf 14027415749) (lf 14020088513050138345532)) (node (node (lf 96216999387275) (lf 1736788) (lf 96216999387275) (lf 96216999387275)) (node (lf 64325255864357) (lf 17181212708) (lf 64325255864357) (lf 64325255864357)) (lf 135804116164807) (lf 3326247)) (node (node (lf 117110136316053) (lf 936833943771676680) (lf 117110136316053) (lf 117110136316053)) (lf 105565532881048) (lf 1826975) (lf 3539325)) (node (node (lf 121506572181645) (lf 15973179502) (lf 121506572181645) (lf 121506572181645)) (lf 1153027620231151792) (lf 7449976939) (lf 105563317338136))) (node (node (node (lf 9740205143286557491204) (lf 109961766567966) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 61026184060943) (lf 7305550241306580729868) (lf 61026184060943) (lf 61026184060943)) (lf 1062963874826322060) (lf 141304224555201)) (node (node (lf 26939175854089) (lf 9298113870836938735660) (lf 26939175854089) (lf 26939175854089)) (node (lf 9002857885867424759956) (lf 135251742343216) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 6510256201) (lf 3440961)) (node (node (lf 47832447049751) (lf 936833944040112140) (lf 47832447049751) (lf 47832447049751)) (lf 4362575925) (lf 133056612319460) (lf 6715326490739862650896)) (node (node (lf 8191210140077751713934) (lf 882796796832153638) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 12027736550504451858438) (lf 1957999) (lf 9297942723055982067736))))) (node (node (node (node (node (lf 155653) (lf 7822239225953552613400) (lf 155653) (lf 155653)) (node (lf 1315106070263537668) (lf 1098969578946330662) (lf 1315106070263537668) (lf 1315106070263537668)) (lf 126457260597382) (lf 16577896691)) (node (node (lf 110511187370119) (lf 94568603549726) (lf 110511187370119) (lf 110511187370119)) (node (lf 97318524510375) (lf 129751768203276) (lf 97318524510375) (lf 97318524510375)) (lf 5436399631) (lf 3219847)) (node (node (lf 44533509398541) (lf 100067235512366) (lf 44533509398541) (lf 44533509398541)) (node (lf 31339772796967) (lf 134152767569976) (lf 31339772796967) (lf 31339772796967)) (lf 794697) (lf 3178821)) (node (node (lf 118207768879251) (lf 140747891376140) (lf 118207768879251) (lf 118207768879251)) (lf 4094074909) (lf 7047258149) (lf 94567664025616))) (node (node (node (lf 2483134469) (lf 6346391615862070296604) (lf 2483134469) (lf 2483134469)) (node (lf 100067236438150) (lf 1044942876092203076) (lf 100067236438150) (lf 100067236438150)) (lf 44535120437257) (lf 139104664461493)) (node (node (lf 1155085) (lf 116558836432926) (lf 1155085) (lf 1155085)) (node (lf 8781505959233624260750) (lf 134149948997646) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 14295916691) (lf 3244301)) (node (node (lf 1204243) (lf 116560447045686) (lf 1204243) (lf 1204243)) (node (lf 100617327796375) (lf 134155988795496) (lf 100617327796375) (lf 100617327796375)) (lf 1663131) (lf 3375457)) (node (node (lf 31337759301641) (lf 792718756500865044) (lf 31337759301641) (lf 31337759301641)) (lf 4362592311) (lf 15369543845) (lf 7822284257551779889168))) (node (node (node (lf 1105927) (lf 94568469331996) (lf 1105927) (lf 1105927)) (node (lf 26941055082509) (lf 140753461534830) (lf 26941055082509) (lf 26941055082509)) (lf 128106595131529) (lf 974953)) (node (node (lf 11610988677) (lf 1474612) (lf 11610988677) (lf 11610988677)) (node (lf 1466419) (lf 91269531746326) (lf 1466419) (lf 1466419)) (lf 990909030104334484) (lf 3473695)) (node (node (lf 83418980840614172431630340) (lf 138552693194836) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 3825639449) (lf 8560181064089500958776) (lf 3825639449) (lf 3825639449)) (lf 1810589) (lf 3482023)) (node (node (lf 237595) (lf 1098963531296833558) (lf 237595) (lf 237595)) (lf 1581121) (lf 16040911015) (lf 85772107743256))) (node (node (node (lf 13355835527) (lf 109961632350236) (lf 13355835527) (lf 13355835527)) (node (lf 130303739076749) (lf 134149546344456) (lf 130303739076749) (lf 130303739076749)) (lf 15906463885) (lf 17249001711)) (node (node (lf 96217938911367) (lf 95669054717996) (lf 96217938911367) (lf 96217938911367)) (node (lf 101716973740197) (lf 130853024677926) (lf 101716973740197) (lf 101716973740197)) (lf 1108007568553951430) (lf 3391797)) (node (node (lf 6641530511650192507012) (lf 140747891343368) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 1548467) (lf 123709958095056) (lf 6420151563962208682000)) (node (node (lf 8117414155484147122316) (lf 747687708499165220) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 1459212463588810756) (lf 1941613) (lf 138548666662936)))) (node (node (node (node (lf 1138821) (lf 7822284261949826400280) (lf 1138821) (lf 1138821)) (node (lf 98967590576260) (lf 891809493645049904) (lf 98967590576260) (lf 98967590576260)) (lf 44535120453701) (lf 16577880243)) (node (node (lf 684626317392527492) (lf 7822203200455068467230) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 97318524477583) (lf 8560172032700990390284) (lf 97318524477583) (lf 97318524477583)) (lf 12322920488879407022094) (lf 3449251)) (node (node (lf 97316511015053) (lf 116559910174766) (lf 97316511015053) (lf 97316511015053)) (node (lf 34638307581975) (lf 127556503011396) (lf 34638307581975) (lf 34638307581975)) (lf 12691792315561036808216) (lf 3293509)) (node (node (lf 118209782161559) (lf 747682759824424974) (lf 118209782161559) (lf 118209782161559)) (lf 8389107741) (lf 7852564549) (lf 117657408552976))) (node (node (node (lf 4630814725) (lf 7379409283991684235292) (lf 4630814725) (lf 4630814725)) (node (lf 1035927981531652230) (lf 140750642962500) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 7047094345) (lf 1135041812513980596)) (node (node (lf 9887652990688889487364) (lf 95669054717996) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 35737416622097) (lf 7674728318260832927758) (lf 35737416622097) (lf 35737416622097)) (lf 1744981) (lf 3490067)) (node (node (lf 10134659219) (lf 7896107289032050409536) (lf 10134659219) (lf 10134659219)) (node (lf 7010591510958326464662) (lf 135255903092846) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 6510321693) (lf 3514795)) (node (node (lf 1677893641) (lf 936833944576983060) (lf 1677893641) (lf 1677893641)) (lf 4228309023) (lf 7047274567) (lf 109960827043856))) (node (node (node (lf 4764803079) (lf 7379508363183486566428) (lf 4764803079) (lf 4764803079)) (node (lf 59926403915789) (lf 9076428662987640897544) (lf 59926403915789) (lf 59926403915789)) (lf 1044945627757707400) (lf 7852597305)) (node (node (lf 25840603766799) (lf 117659958689846) (lf 25840603766799) (lf 25840603766799)) (node (lf 16308936883) (lf 135249997512726) (lf 16308936883) (lf 16308936883)) (lf 1098999269653250196) (lf 3227941)) (node (node (lf 117108257235091) (lf 698139315229851656) (lf 117108257235091) (lf 117108257235091)) (node (lf 106115288719513) (lf 8560226107782356140102) (lf 106115288719513) (lf 106115288719513)) (lf 6376054815) (lf 3187075)) (node (node (lf 1302683) (lf 11812429872) (lf 1302683) (lf 1302683)) (lf 1441187618913452080) (lf 1908841) (lf 6420178589958019465240))) (node (node (node (lf 7305658333200028598407) (lf 117658213859356) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 8707655931444491223180) (lf 7674728314962298044424) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 15906513037) (lf 16577847487)) (node (node (lf 783713206245908618) (lf 7379517379178834346028) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 103916265447589) (lf 101166881374256) (lf 103916265447589) (lf 103916265447589)) (lf 1108007568553853078) (lf 3359035)) (node (node (lf 7822230220957683957892) (lf 10403020812) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 1564843) (lf 843877) (lf 7822104113566684741648)) (node (node (lf 10551960982613777399822) (lf 891802896575283236) (lf 10551960982613777399822) (lf 10551960982613777399822)) (lf 14295834821) (lf 139104127639725) (lf 94568200896536)))) (node (node (node (node (lf 1204363) (lf 109961363914776) (lf 1204363) (lf 1204363)) (node (lf 1026919682631049348) (lf 882806692436803640) (lf 1026919682631049348) (lf 1026919682631049348)) (lf 5436416071) (lf 8389566549)) (node (node (lf 900803498022609028) (lf 98966650126366) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 131403519221903) (lf 91268994875406) (lf 131403519221903) (lf 131403519221903)) (lf 6510223377) (lf 3178761)) (node (node (lf 114910844559503) (lf 7822239241346715402292) (lf 114910844559503) (lf 114910844559503)) (node (lf 101717107957911) (lf 114362497499206) (lf 101717107957911) (lf 101717107957911)) (lf 1810643) (lf 3260743)) (node (node (lf 118209782210711) (lf 936833944174329870) (lf 118209782210711) (lf 118209782210711)) (lf 16980123837) (lf 16443580645) (lf 9297933711458680799248))) (node (node (node (lf 13221568645) (lf 94568469331996) (lf 13221568645) (lf 13221568645)) (node (lf 15772000427) (lf 1107994370387132486) (lf 15772000427) (lf 15772000427)) (lf 114912455614661) (lf 2023543)) (node (node (lf 10537246859) (lf 98967723868206) (lf 10537246859) (lf 10537246859)) (node (lf 106114751783085) (lf 107762072190996) (lf 106114751783085) (lf 106114751783085)) (lf 64327135043605) (lf 3211543)) (node (node (lf 7748434236364146507923) (lf 9298113881832055013440) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9076653868811560468630) (lf 8560172045895129923620) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 15101305045) (lf 3178857)) (node (node (lf 101715094462613) (lf 738675561106538518) (lf 101715094462613) (lf 101715094462613)) (lf 12953575583) (lf 7986798663) (lf 138548129792016))) (node (node (node (lf 4764917767) (lf 7084369465202851627036) (lf 4764917767) (lf 4764917767)) (node (lf 95119232770189) (lf 8559928836122088685576) (lf 95119232770189) (lf 95119232770189)) (lf 614411) (lf 1024123)) (node (node (lf 3154370575) (lf 117661166649416) (lf 3154370575) (lf 3154370575)) (node (lf 1482805) (lf 114360215797796) (lf 1482805) (lf 1482805)) (lf 5839052823) (lf 3211559)) (node (node (lf 117108525703317) (lf 828747552714588168) (lf 117108525703317) (lf 117108525703317)) (lf 864792845495992472) (lf 15101321375) (lf 3416479)) (node (node (lf 10478164998020038606868) (lf 13959913552) (lf 10478164998020038606868) (lf 10478164998020038606868)) (lf 141300197695665) (lf 128108541542600) (lf 95667712540696))) (node (node (node (lf 9739988966106397196292) (lf 98966650126366) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1433647) (lf 8560226073697495678984) (lf 1433647) (lf 1433647)) (lf 15906611341) (lf 17249050849)) (node (node (lf 9346855575561) (lf 9298023798844391161900) (lf 9346855575561) (lf 9346855575561)) (node (lf 134702859460757) (lf 129754184122416) (lf 134702859460757) (lf 134702859460757)) (lf 6510272537) (lf 3350935)) (node (node (lf 47832447000599) (lf 828747552983023628) (lf 47832447000599) (lf 47832447000599)) (lf 1400987) (lf 1990885) (lf 7822122127965194256400)) (node (node (lf 999886538786652302) (lf 1107975678689460260) (lf 999886538786652302) (lf 999886538786652302)) (lf 14295801989) (lf 15906676909) (lf 7822203197156533583896)))) (node (node (node (node (lf 1409359877) (lf 117657945423896) (lf 1409359877) (lf 1409359877)) (node (lf 1324087980348203014) (lf 1071957876786708536) (lf 1324087980348203014) (lf 1324087980348203014)) (lf 4899528713) (lf 139104664576213)) (node (node (lf 9597722763) (lf 7822284265248361283614) (lf 9597722763) (lf 9597722763)) (node (lf 8781505959783715651750) (lf 108861181181966) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 15101206673) (lf 3293449)) (node (node (lf 792713258540826760) (lf 9298023803242437673012) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 135802505339063) (lf 127557308317776) (lf 135802505339063) (lf 135802505339063)) (lf 1827019) (lf 3457359)) (node (node (lf 7896026205551422750854) (lf 1107970730014720014) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 12684992669) (lf 15906676933) (lf 7379508356586416799760))) (node (node (node (lf 11074183301) (lf 116558702215196) (lf 11074183301) (lf 11074183301)) (node (lf 1417261) (lf 1071984265065775208) (lf 1417261) (lf 1417261)) (lf 114912455614601) (lf 16577781943)) (node (node (lf 10537279629) (lf 116559910174766) (lf 10537279629) (lf 10537279629)) (node (lf 97318457409680) (lf 1153018271562596372) (lf 97318457409680) (lf 97318457409680)) (lf 121510330671253) (lf 3490077)) (node (node (lf 46732801155093) (lf 116561655005256) (lf 46732801155093) (lf 46732801155093)) (node (lf 3825655861) (lf 1153029268558086192) (lf 3825655861) (lf 3825655861)) (lf 1810645) (lf 3195245)) (node (node (lf 84122707067016) (lf 891797948437413910) (lf 84122707067016) (lf 84122707067016)) (lf 1564855) (lf 15638257863) (lf 6715317487938654404632))) (node (node (node (lf 11208302727) (lf 7822284264148849655836) (lf 11208302727) (lf 11208302727)) (node (lf 97318390243469) (lf 107761266884616) (lf 97318390243469) (lf 97318390243469)) (lf 15906513099) (lf 141304224719085)) (node (node (lf 87420906365063) (lf 138552693194836) (lf 87420906365063) (lf 87420906365063)) (node (lf 64325255864341) (lf 96768163708966) (lf 64325255864341) (lf 64325255864341)) (lf 118211661586583) (lf 3457325)) (node (node (lf 99516339626117) (lf 1044920334828765192) (lf 99516339626117) (lf 99516339626117)) (lf 516157) (lf 1843297) (lf 3383707)) (node (node (lf 846763051944411276) (lf 16509747227) (lf 846763051944411276) (lf 846763051944411276)) (lf 1153027620231119024) (lf 16040960235) (lf 109961363914776))) (node (node (node (lf 9740205143287027277830) (lf 116558836432926) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 61027123585063) (lf 90169349013516) (lf 61027123585063) (lf 61027123585063)) (lf 1062970472298791052) (lf 141304157438144)) (node (node (lf 44531361898505) (lf 117659287601196) (lf 44531361898505) (lf 44531361898505)) (node (lf 9002839869819446395028) (lf 17181311024) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 794709) (lf 3473729)) (node (node (lf 84023517438318590189256710) (lf 1044920335097200652) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 4362575917) (lf 1876069) (lf 7379409277394614468624)) (node (node (lf 1351717) (lf 891803996086911014) (lf 1351717) (lf 1351717)) (lf 127008023060679) (lf 16040943791) (lf 6715425574329711493144))))) (node (node (node (node (node (lf 155655) (lf 7896026202248525037592) (lf 155655) (lf 155655)) (node (lf 10773348927599370608644) (lf 1107976778201088038) (lf 10773348927599370608644) (lf 10773348927599370608644)) (lf 1035945575462789254) (lf 16443662547)) (node (node (lf 84122371432581) (lf 9297933719155262193694) (lf 84122371432581) (lf 84122371432581)) (node (lf 97318524510351) (lf 134149814779916) (lf 97318524510351) (lf 97318524510351)) (lf 7449747471) (lf 3260675)) (node (node (lf 44533509398537) (lf 105564793733166) (lf 44533509398537) (lf 44533509398537)) (node (lf 34638441930791) (lf 135252279214136) (lf 34638441930791) (lf 34638441930791)) (lf 6510157849) (lf 3195205)) (node (node (lf 118208171548823) (lf 698139315632504846) (lf 118208171548823) (lf 118208171548823)) (lf 8389107765) (lf 7852630117) (lf 95667175669776))) (node (node (node (lf 4630618117) (lf 6641539521041959993372) (lf 4630618117) (lf 4630618117)) (node (lf 126456052433063) (lf 1071964473856475204) (lf 126456052433063) (lf 126456052433063)) (lf 7047028805) (lf 139104664330421)) (node (node (lf 24740957888523) (lf 9298113863140357341214) (lf 24740957888523) (lf 24740957888523)) (node (lf 1450033) (lf 135249460641806) (lf 1450033) (lf 1450033)) (lf 16309215443) (lf 3293453)) (node (node (lf 1543675923) (lf 117659958689846) (lf 1543675923) (lf 1543675923)) (node (lf 135801968418983) (lf 135255500439656) (lf 135801968418983) (lf 135801968418983)) (lf 999920077649821850) (lf 3408225)) (node (node (lf 1677910025) (lf 828747553519894548) (lf 1677910025) (lf 1677910025)) (lf 4362592303) (lf 1892455) (lf 105562780467216))) (node (node (node (lf 1006706695) (lf 9297933718055750565916) (lf 1006706695) (lf 1006706695)) (node (lf 59926672416805) (lf 76974940848136) (lf 59926672416805) (lf 59926672416805)) (lf 128107132035209) (lf 7986815033)) (node (node (lf 11611119757) (lf 138550545711156) (lf 11611119757) (lf 11611119757)) (node (lf 3691421747) (lf 96767089967126) (lf 3691421747) (lf 3691421747)) (lf 1098999269653364884) (lf 3522847)) (node (node (lf 83418980840616371656237060) (lf 138552827412566) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 4362543129) (lf 9002947957855609290808) (lf 4362543129) (lf 4362543129)) (lf 16980353181) (lf 3252619)) (node (node (lf 253979) (lf 140747891458070) (lf 253979) (lf 253979)) (lf 1441187619047702584) (lf 16577781959) (lf 9297861658262689251352))) (node (node (node (lf 11208417415) (lf 9298059818845317169180) (lf 11208417415) (lf 11208417415)) (node (lf 130304812884109) (lf 135249057988616) (lf 130304812884109) (lf 130304812884109)) (lf 14832771269) (lf 17249001663)) (node (node (lf 6420178585566483398790) (lf 98967589650476) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 101716973740181) (lf 134151559610406) (lf 101716973740181) (lf 101716973740181)) (lf 999917328870719638) (lf 3424565)) (node (node (lf 7822122132367603810436) (lf 698136016963354636) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 1548459) (lf 140752589668572) (lf 6715299469142098378768)) (node (node (lf 1302559) (lf 792723704772952100) (lf 1302559) (lf 1302559)) (lf 1459221259681832964) (lf 68726792478765) (lf 6715389545532692463640)))) (node (node (node (node (lf 1204357) (lf 7896071238244798824472) (lf 1204357) (lf 1204357)) (node (lf 125356406571173) (lf 936845489918836784) (lf 125356406571173) (lf 125356406571173)) (lf 4899528773) (lf 16309182643)) (node (node (lf 900799099506311300) (lf 95668115193886) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 131403519221927) (lf 81373390077966) (lf 131403519221927) (lf 131403519221927)) (lf 1712209) (lf 3482023)) (node (node (lf 114908697059469) (lf 117659421818926) (lf 114908697059469) (lf 114908697059469)) (node (lf 65424633159703) (lf 134153572876356) (lf 65424633159703) (lf 65424633159703)) (lf 778333) (lf 3342661)) (node (node (lf 118208171532435) (lf 792718756098211854) (lf 118208171532435) (lf 118208171532435)) (lf 12953559221) (lf 7852564517) (lf 1179664))) (node (node (node (lf 9463472261) (lf 7822131141761518780444) (lf 9463472261) (lf 9463472261)) (node (lf 3154485291) (lf 936857584546742342) (lf 3154485291) (lf 3154485291)) (lf 5436416009) (lf 1135041812513849524)) (node (node (lf 86321394720907) (lf 105564659515436) (lf 86321394720907) (lf 86321394720907)) (node (lf 35737416605713) (lf 8560172033800502018062) (lf 35737416605713) (lf 35737416605713)) (lf 7852433477) (lf 3195157)) (node (node (lf 12013707411) (lf 109964048269376) (lf 12013707411) (lf 12013707411)) (node (lf 9076653869361651925142) (lf 135256305746036) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 8389369941) (lf 3539297)) (node (node (lf 3825410069) (lf 1044920335634071572) (lf 3825410069) (lf 3825410069)) (lf 4228243487) (lf 7047274535) (lf 9298059812248247402512))) (node (node (node (lf 1543626759) (lf 7822230220953321111580) (lf 1543626759) (lf 1543626759)) (node (lf 90673421238059478307651596) (lf 78074452492296) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (lf 1044949476249747592) (lf 958521)) (node (node (lf 2080514063) (lf 1490998) (lf 2080514063) (lf 2080514063)) (node (lf 12282388627) (lf 1153018271696814102) (lf 12282388627) (lf 12282388627)) (lf 1761367) (lf 3309861)) (node (node (lf 117108525670547) (lf 10402988040) (lf 117108525670547) (lf 117108525670547)) (lf 106115288703129) (lf 778271) (lf 3219847)) (node (node (lf 1269907) (lf 12349300792) (lf 1269907) (lf 1269907)) (lf 106115691389105) (lf 1621353597059760200) (lf 7379409281792660979736))) (node (node (node (lf 1122313) (lf 138548935098396) (lf 1122313) (lf 1122313)) (node (lf 8707709976289488486540) (lf 8560172030501967134728) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 15906611397) (lf 140753998954686)) (node (node (lf 783713206245908614) (lf 7822239236948668891180) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 101716973625493) (lf 108863462883376) (lf 101716973625493) (lf 101716973625493)) (lf 9076798001593970114710) (lf 3391803)) (node (node (lf 7822230220957885309060) (lf 738675560435449868) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 1564827) (lf 1594336947366314084) (lf 83572547584016)) (node (node (lf 105014031999119) (lf 1044925283906158628) (lf 105014031999119) (lf 105014031999119)) (lf 15369576645) (lf 15906726061) (lf 9297933715856727310360)))) (node (node (node (node (lf 80273610948740) (lf 9298059816646293913624) (lf 80273610948740) (lf 80273610948740)) (node (lf 1368103) (lf 891813891691561016) (lf 1368103) (lf 1368103)) (lf 57729796874311) (lf 8389566517)) (node (node (lf 1138699) (lf 9297969747952281223198) (lf 1138699) (lf 1138699)) (node (lf 96218744414351) (lf 96766553096206) (lf 96218744414351) (lf 96218744414351)) (lf 53331750363153) (lf 3211529)) (node (node (lf 97316510998665) (lf 100067638165556) (lf 97316510998665) (lf 97316510998665)) (node (lf 135802102669491) (lf 127556637229126) (lf 135802102669491) (lf 135802102669491)) (lf 1810635) (lf 3293511)) (node (node (lf 6715326495144419672198) (lf 1044920335231418382) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 12685058221) (lf 15638241477) (lf 7379481334988652527632))) (node (node (node (lf 10000375941) (lf 95667980976156) (lf 10000375941) (lf 10000375941)) (node (lf 11745452171) (lf 140750777180230) (lf 11745452171) (lf 11745452171)) (lf 128106595147973) (lf 16577880279)) (node (node (lf 11610988683) (lf 100067235512366) (lf 11610988683) (lf 11610988683)) (node (lf 97318524526737) (lf 108861583835156) (lf 97318524526737) (lf 97318524526737)) (lf 134704470319301) (lf 3277079)) (node (node (lf 1220629) (lf 117660629778496) (lf 1220629) (lf 1220629)) (node (lf 1515577) (lf 9076680879959936892964) (lf 1515577) (lf 1515577)) (lf 1843421) (lf 3211625)) (node (node (lf 101715094462601) (lf 747682760361295894) (lf 101715094462601) (lf 101715094462601)) (lf 1581247) (lf 6912794663) (lf 5829873772398985314328))) (node (node (node (lf 4765048839) (lf 7822239228152575868956) (lf 4765048839) (lf 4765048839)) (node (lf 130303739125925) (lf 8559955857719852957704) (lf 130303739125925) (lf 130303739125925)) (lf 1925323) (lf 2072701)) (node (node (lf 81604190059559036492267526) (lf 1638472) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 29140480991253) (lf 129753378816036) (lf 29140480991253) (lf 29140480991253)) (lf 7986667543) (lf 3227943)) (node (node (lf 99516071190661) (lf 882790748243132424) (lf 99516071190661) (lf 99516071190661)) (lf 101717040857240) (lf 1827031) (lf 3441021)) (node (node (lf 10478164998020038606860) (lf 15570526312) (lf 10478164998020038606860) (lf 10478164998020038606860)) (lf 869299194305118384) (lf 15638249672) (lf 98966247473176))) (node (node (node (lf 79791760533807327459983364) (lf 100066161770526) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 26941189316623) (lf 9003056017858387312648) (lf 26941189316623) (lf 26941189316623)) (lf 1062970472298791108) (lf 17249050817)) (node (node (lf 26939175854093) (lf 109962706092076) (lf 26939175854093) (lf 26939175854093)) (node (lf 134702322458773) (lf 130853695766576) (lf 134702322458773) (lf 134702322458773)) (lf 712777) (lf 3375425)) (node (node (lf 30238650327059) (lf 882790748511567884) (lf 30238650327059) (lf 30238650327059)) (lf 855787295240175770) (lf 1925351) (lf 85771570872336)) (node (node (lf 999903581552459926) (lf 140748495478820) (lf 999903581552459926) (lf 999903581552459926)) (lf 1026937276696404100) (lf 16980484269) (lf 7895990173451506008088)))) (node (node (node (node (lf 2483101701) (lf 9298122867041077215256) (lf 2483101701) (lf 2483101701)) (node (lf 1324114368627269638) (lf 1098979474550980664) (lf 1324114368627269638) (lf 1324114368627269638)) (lf 57729259986953) (lf 139104664576181)) (node (node (lf 11476787339) (lf 105563719991326) (lf 11476787339) (lf 11476787339)) (node (lf 8781442908838841073806) (lf 114358739402766) (lf 8781442908838841073806) (lf 8781442908838841073806)) (lf 123159329702032) (lf 3326217)) (node (node (lf 936828446616682632) (lf 7379562420672666271798) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 101717107859607) (lf 134154378182736) (lf 101717107859607) (lf 101717107859607)) (lf 1826971) (lf 3539279)) (node (node (lf 1253401) (lf 698140415546802196) (lf 1253401) (lf 1253401)) (lf 16980091053) (lf 15906676901) (lf 98965710602256))) (node (node (node (lf 13221666949) (lf 1277980) (lf 13221666949) (lf 13221666949)) (node (lf 26941055131685) (lf 1108013062084804712) (lf 26941055131685) (lf 26941055131685)) (lf 128106595147913) (lf 16577650871)) (node (node (lf 11611021453) (lf 117659421818926) (lf 11611021453) (lf 11611021453)) (node (lf 864788446912544912) (lf 7231952420594004721684) (lf 864788446912544912) (lf 864788446912544912)) (lf 134705007206549) (lf 3522845)) (node (node (lf 46732801187861) (lf 117661166649416) (lf 46732801187861) (lf 46732801187861)) (node (lf 4362543159) (lf 1153035865627951152) (lf 4362543159) (lf 4362543159)) (lf 16980353237) (lf 3244397)) (node (node (lf 101165338640532) (lf 936833944711200790) (lf 101165338640532) (lf 101165338640532)) (lf 12819226783) (lf 15638257831) (lf 7084252369413516525592))) (node (node (node (lf 13355786375) (lf 7896071240443822080028) (lf 13355786375) (lf 13355786375)) (node (lf 130304007577765) (lf 108860778528776) (lf 130304007577765) (lf 130304007577765)) (lf 14027415693) (lf 1153060609204125884)) (node (node (lf 96216999387271) (lf 1753174) (lf 96216999387271) (lf 96216999387271)) (node (lf 64324987297813) (lf 108862791794726) (lf 64324987297813) (lf 64324987297813)) (lf 135804116164759) (lf 3457327)) (node (node (lf 117108525670533) (lf 1071941932593037320) (lf 117108525670533) (lf 117108525670533)) (lf 516147) (lf 1585320401457348688) (lf 5756068777307456864272)) (node (node (lf 990878240020267148) (lf 16510050422) (lf 990878240020267148) (lf 990878240020267148)) (lf 1153027620096901296) (lf 15906726059) (lf 116558433779736))) (node (node (node (lf 9740205143287027277828) (lf 1294366) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 61026049777679) (lf 96766418878476) (lf 61026049777679) (lf 61026049777679)) (lf 1062970471896088716) (lf 3162371)) (node (node (lf 44533509398543) (lf 9298122878036193493036) (lf 44533509398543) (lf 44533509398543)) (node (lf 9002857884217955877012) (lf 108863999754296) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 6510256153) (lf 3506497)) (node (node (lf 84023517546404981246148614) (lf 1071941932861472780) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 4362575901) (lf 7315726437) (lf 7822131135164449013776)) (node (node (lf 1315079681447600132) (lf 936839992360697894) (lf 1315079681447600132) (lf 1315079681447600132)) (lf 118210990497927) (lf 16040911023) (lf 7084360455804573614104))))) (node (node (node (node (node (lf 1161938600137375748) (lf 9297978751853001097240) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 99517413499013) (lf 140748629696550) (lf 99517413499013) (lf 99517413499013)) (lf 126458200121478) (lf 16443662515)) (node (node (lf 110511187370117) (lf 6715398556030482104350) (lf 110511187370117) (lf 110511187370117)) (node (lf 131403519221931) (lf 135249326424076) (lf 131403519221931) (lf 131403519221931)) (lf 7449665551) (lf 3293443)) (node (node (lf 10035389090457605750796) (lf 109962840309806) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 31339772698647) (lf 17181376568) (lf 31339772698647) (lf 31339772698647)) (lf 794649) (lf 3227973)) (node (node (lf 100615582834823) (lf 698140415144149006) (lf 100615582834823) (lf 100615582834823)) (lf 4094009373) (lf 7315693637) (lf 105562780467216))) (node (node (node (lf 2483200005) (lf 6715326497336932417564) (lf 2483200005) (lf 2483200005)) (node (lf 126455515504774) (lf 1098986071620747332) (lf 126455515504774) (lf 126455515504774)) (lf 4899512329) (lf 134705544077493)) (node (node (lf 24740957921293) (lf 117658348077086) (lf 24740957921293) (lf 24740957921293)) (node (lf 35737416622125) (lf 17181032462) (lf 35737416622125) (lf 35737416622125)) (lf 14430134419) (lf 3162383)) (node (node (lf 3422724115) (lf 138550679928886) (lf 3422724115) (lf 3422724115)) (node (lf 135802505322663) (lf 17181769832) (lf 135802505322663) (lf 135802505322663)) (lf 6510321749) (lf 3473761)) (node (node (lf 3825410071) (lf 882790749048438804) (lf 3825410071) (lf 3825410071)) (lf 4362592287) (lf 7449944167) (lf 7822320286348798918672))) (node (node (node (lf 1543577607) (lf 7822203199355556839452) (lf 1543577607) (lf 1543577607)) (node (lf 59926672416781) (lf 7231754255613330292744) (lf 59926672416781) (lf 59926672416781)) (lf 1044949476249747652) (lf 974905)) (node (node (lf 6346382602072256233604) (lf 105565330604086) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 12282405043) (lf 108861718052886) (lf 12282405043) (lf 12282405043)) (lf 1098995421161226388) (lf 3178789)) (node (node (lf 86321931657363) (lf 698134917183275016) (lf 86321931657363) (lf 86321931657363)) (node (lf 106115288719541) (lf 8560181070686570725444) (lf 106115288719541) (lf 106115288719541)) (lf 794719) (lf 3424633)) (node (node (lf 221203) (lf 11007123492) (lf 221203) (lf 221203)) (lf 1441187619047702576) (lf 16577781927) (lf 86871619387416))) (node (node (node (lf 13355901063) (lf 116558702215196) (lf 13355901063) (lf 13355901063)) (node (lf 6936768500368374268044) (lf 1153018270757289992) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 15906513093) (lf 17248936159)) (node (node (lf 711647915559436422) (lf 9297969755648862617644) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 134702591025331) (lf 135251071254566) (lf 134702591025331) (lf 134702591025331)) (lf 1108007568553951382) (lf 3408183)) (node (node (lf 7822230220957885309074) (lf 698139315498287116) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 1548443) (lf 140752589668560) (lf 7084234350616960499728)) (node (node (lf 10551960965571011592206) (lf 828752501791981604) (lf 10551960965571011592206) (lf 10551960965571011592206)) (lf 11953940565910847266820) (lf 1639370194860933164) (lf 7084324427007554584600)))) (node (node (node (node (lf 1138823) (lf 105563317338136) (lf 1138823) (lf 1138823)) (node (lf 125355869642884) (lf 1044931880975925296) (lf 125355869642884) (lf 125355869642884)) (lf 57729259987013) (lf 1108019665060905138)) (node (node (lf 900803497552822404) (lf 7084360459103108497438) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 105015240155279) (lf 82472901722126) (lf 105015240155279) (lf 105015240155279)) (lf 6510223433) (lf 3514795)) (node (node (lf 97316511015049) (lf 138550143057966) (lf 97316511015049) (lf 97316511015049)) (node (lf 93696104730989123407855638) (lf 135253084520516) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 761931) (lf 3162439)) (node (node (lf 100615985488007) (lf 882790748645785614) (lf 100615985488007) (lf 100615985488007)) (lf 12953559213) (lf 6778560549) (lf 7379472327789397770256))) (node (node (node (lf 10000343173) (lf 86871887822876) (lf 10000343173) (lf 10000343173)) (node (lf 11745468587) (lf 1044943975603830854) (lf 11745468587) (lf 11745468587)) (lf 57729796874249) (lf 1103514964915290292)) (node (node (lf 9731940491) (lf 109962706092076) (lf 9731940491) (lf 9731940491)) (node (lf 1369121227842879504) (lf 7674737325460087685134) (lf 1369121227842879504) (lf 1369121227842879504)) (lf 5704818709) (lf 3277077)) (node (node (lf 14161191059) (lf 7896161332227578953792) (lf 14161191059) (lf 14161191059)) (node (lf 9076626847213796245654) (lf 17181884534) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 6241820701) (lf 3162467)) (node (node (lf 3825410057) (lf 1071941933398343700) (lf 3825410057) (lf 3825410057)) (lf 12953575607) (lf 7449927751) (lf 116557896908816))) (node (node (node (lf 2617368583) (lf 98966515908636) (lf 2617368583) (lf 2617368583)) (node (lf 97318390292645) (lf 7231763262812585050120) (lf 97318390292645) (lf 97318390292645)) (lf 1044949476249731208) (lf 860217)) (node (node (lf 3154255887) (lf 1572928) (lf 3154255887) (lf 3154255887)) (node (lf 16308953267) (lf 96768029491236) (lf 16308953267) (lf 16308953267)) (lf 5839151175) (lf 3326245)) (node (node (lf 86321931657349) (lf 738675560167014408) (lf 86321931657349) (lf 86321931657349)) (lf 864792845495992472) (lf 15101321431) (lf 3375485)) (node (node (lf 1269899) (lf 13154607172) (lf 1269899) (lf 1269899)) (lf 141300197744817) (lf 128108541542600) (lf 7895918115857467949080))) (node (node (node (lf 13745036271623) (lf 94568603549726) (lf 13745036271623) (lf 13745036271623)) (node (lf 8707709974640019669132) (lf 7674737322161552801800) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 14832672909) (lf 140753462083774)) (node (node (lf 783713206178758790) (lf 9297978762848117375020) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 134702591025317) (lf 114361021104176) (lf 134702591025317) (lf 134702591025317)) (lf 712789) (lf 3473723)) (node (node (lf 1237015) (lf 747682759690207244) (lf 1237015) (lf 1237015)) (lf 1466539) (lf 1892581) (lf 9297843639466133225488)) (node (node (lf 122606218043535) (lf 1071946881670430756) (lf 122606218043535) (lf 122606218043535)) (lf 13490495621) (lf 16980484325) (lf 6715398552731947221016)))) (node (node (node (node (lf 1089541) (lf 116558433779736) (lf 1089541) (lf 1089541)) (node (lf 30239724199943) (lf 936849887965347896) (lf 30239724199943) (lf 30239724199943)) (lf 44535120453641) (lf 7852433461)) (node (node (lf 1006739467) (lf 100066161770526) (lf 1006739467) (lf 1006739467)) (node (lf 131403384938639) (lf 101164599672846) (lf 131403384938639) (lf 131403384938639)) (lf 15101206729) (lf 3227913)) (node (node (lf 114908697043081) (lf 7822284277342989189172) (lf 114908697043081) (lf 114908697043081)) (node (lf 105015777091751) (lf 135253218738246) (lf 105015777091751) (lf 105015777091751)) (lf 1810587) (lf 3342663)) (node (node (lf 7895918115861830975622) (lf 1071941932995690510) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 12685058205) (lf 15638241445) (lf 95667175669776))) (node (node (node (lf 11074117765) (lf 98966515908636) (lf 11074117765) (lf 11074117765)) (node (lf 15772016811) (lf 1044949473161969744) (lf 15772016811) (lf 15772016811)) (lf 110514274869385) (lf 16577880247)) (node (node (lf 86321394720901) (lf 105564793733166) (lf 86321394720901) (lf 86321394720901)) (node (lf 106114751783057) (lf 127553281785876) (lf 106114751783057) (lf 106114751783057)) (lf 117112149942421) (lf 3375389)) (node (node (lf 29139004497941) (lf 9298122889031309770816) (lf 29139004497941) (lf 29139004497941)) (node (lf 35737953558581) (lf 8781695104366632828964) (lf 35737953558581) (lf 35737953558581)) (lf 16980386013) (lf 3309929)) (node (node (lf 101715094446217) (lf 792718756635082774) (lf 101715094446217) (lf 101715094446217)) (lf 12819292335) (lf 16040927463) (lf 85772107743256))) (node (node (node (lf 9597689991) (lf 9297978754052024352796) (lf 9597689991) (lf 9597689991)) (node (lf 130303739125901) (lf 96766150443016) (lf 130303739125901) (lf 130303739125901)) (lf 1663115) (lf 14020088513050675216444)) (node (node (lf 87420906365067) (lf 123159530176596) (lf 87420906365067) (lf 87420906365067)) (node (lf 31339638464533) (lf 135250937036836) (lf 31339638464533) (lf 31339638464533)) (lf 65426780905495) (lf 3309863)) (node (node (lf 117108257235077) (lf 891797947497889800) (lf 117108257235077) (lf 117108257235077)) (lf 105565532897432) (lf 14967038111) (lf 3506557)) (node (node (lf 103914386137229) (lf 15838961772) (lf 103914386137229) (lf 103914386137229)) (lf 1153027620231151800) (lf 15638233288) (lf 100065759117336))) (node (node (node (lf 9740205138888510980100) (lf 105563719991326) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 61026184060967) (lf 78074720927756) (lf 61026184060967) (lf 61026184060967)) (lf 990906280788394124) (lf 17248821441)) (node (node (lf 44531361898509) (lf 116559775957036) (lf 44531361898509) (lf 44531361898509)) (node (lf 6936804533563976614036) (lf 134152230699056) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 712729) (lf 3408193)) (node (node (lf 47832446984211) (lf 891797947766325260) (lf 47832446984211) (lf 47832446984211)) (lf 1548349) (lf 1990887) (lf 86871082516496)) (node (node (lf 999903581552459918) (lf 792724804284579878) (lf 999903581552459918) (lf 999903581552459918)) (lf 1630279) (lf 1135037413930598572) (lf 95667712540696)))) (node (node (node (node (lf 4630585349) (lf 138548666662936) (lf 4630585349) (lf 4630585349)) (node (lf 1324114369164140550) (lf 891820488761327684) (lf 1324114369164140550) (lf 1324114369164140550)) (lf 5436416069) (lf 134706483601589)) (node (node (lf 13624270987) (lf 109961766567966) (lf 13624270987) (lf 13624270987)) (node (lf 8781505959783715651726) (lf 127552879132686) (lf 8781505959783715651726) (lf 8781505959783715651726)) (lf 14430150867) (lf 3457291)) (node (node (lf 7674638247921714299016) (lf 7822284278442500816950) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 135802102669479) (lf 135253889826896) (lf 135802102669479) (lf 135802102669479)) (lf 1728715) (lf 3211609)) (node (node (lf 13745439023113) (lf 10403086356) (lf 13745439023113) (lf 13745439023113)) (lf 16980091037) (lf 16443547845) (lf 7084369458605781860368))) (node (node (node (lf 13221798021) (lf 6715389547731715719196) (lf 13221798021) (lf 13221798021)) (node (lf 59926403964965) (lf 1099009161364930670) (lf 59926403964965) (lf 59926403964965)) (lf 128107132035269) (lf 1112522164304265398)) (node (node (lf 95118293049477) (lf 1425454) (lf 95118293049477) (lf 95118293049477)) (node (lf 105564995960976) (lf 7305739396888977145876) (lf 105564995960976) (lf 105564995960976)) (lf 134704470204565) (lf 3359007)) (node (node (lf 83417800140907063963435012) (lf 138551887888456) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 3825655833) (lf 7305793459875714990136) (lf 3825655833) (lf 3825655833)) (lf 14832803997) (lf 3309933)) (node (node (lf 101165338640520) (lf 1044920335768289302) (lf 101165338640520) (lf 101165338640520)) (lf 1564847) (lf 16577847527) (lf 7822122132363240767512))) (node (node (node (lf 10134610055) (lf 105563585773596) (lf 10134610055) (lf 10134610055)) (node (lf 130304007577741) (lf 114358336749576) (lf 130304007577741) (lf 130304007577741)) (lf 15906463941) (lf 1153060608667254972)) (node (node (lf 96217938927759) (lf 1835104) (lf 96217938927759) (lf 96217938927759)) (node (lf 93091568025198314593337380) (lf 114360350015526) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 135804653068487) (lf 3211569)) (node (node (lf 117110136348821) (lf 1098963530357309448) (lf 117110136348821) (lf 117110136348821)) (lf 94905178124558540946620442) (lf 141302345490641) (lf 5829855753602429288464)) (node (node (lf 990895282651873428) (lf 16509788278) (lf 990895282651873428) (lf 990895282651873428)) (lf 1613893) (lf 16040943819) (lf 117657945423896))) (node (node (node (lf 84122371432583) (lf 7084324430306089467934) (lf 84122371432583) (lf 84122371432583)) (node (lf 91276186993368266130636814) (lf 101164465455116) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (lf 1062970472298741900) (lf 3187075)) (node (node (lf 26939175837705) (lf 138550008840236) (lf 26939175837705) (lf 26939175837705)) (node (lf 9002857885867424645268) (lf 114361557975096) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 696393) (lf 3522881)) (node (node (lf 87421443301523) (lf 1098963530625744908) (lf 87421443301523) (lf 87421443301523)) (lf 8389140541) (lf 7852597349) (lf 86871082516496)) (node (node (lf 1315106070263595045) (lf 1044926383417786406) (lf 1315106070263595045) (lf 1315106070263595045)) (lf 126458200129735) (lf 131407344877742) (lf 98966247473176))))))
set_option maxRecDepth 524288 in
private def p21062 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x167c315431b8a6a30da18ac31b062a0dd261cc3b9077a08aa61bc5510ac530d61db832a986704ac0cb4c318de61ce2617c02304960802616c09b01d12f8e2e3822a8ad30ec45f145678ad214442b346e98e921ba20f0c1c903c130ae2a985629853026c07342e585ca058a118c2310029309e1d883d4984b01541fc4c23858e0dd2610c5c30af1307e10f8c1d8da21a4a525c103020a292a60dc0770d931b243a2c74d0d291b863a286e09833173410e8c158da21cca387c70f0e961a4a609c0110026039a333c3bf096b08bc14c42578b32196c12b846d0bee12d43338562896b11c432d85990cf60ed41c78663096a0dcc60a83d504ce304c01f8210982b0f4c60a4c178b6e174260ac9dd0c8e2732609c38f05de0f4c1334c0d976608123a3c37d07891a2e345874698131d2c38748d78a2e148c23b46058e6a1732239cb0f08462352231c761068a1e1a173c2990bfd09962db85ce84af166432d85f70cce198c33482570a2e148c2b184770cf6097c17382650c550b9e1b383d50a42145c17884c30c5209962bb85d113ba190c4ea42578cd2199c2cc865b0bee235c12f846308e6095c13285630a4a0dd433d860507aa0b9c31548d78cd2198c33385990cb617dc60485770c0e303429a853b0cf618c41c7837504a20f545cb82f10ba2235a608c58108420f92607c6a30d95235e46b8b0f0c862c2a46bc8d70c862ae425788d891af2adc25787dd0a0e235a606c6690cce158c33d838f181717fc11783749813196c2cc86290c5614ec1ca856308ee19ec28f84c305e20ba41ea825106e912d632d859908be11b433385250c0a12d43144c078c0a1492602c2d70b06009c1014c039806040c07a8a9c980729dc07e8a809803189432e4165825605925ffc3c103e92ff62ac83c10cdd2fee29d83eb08ed2fe62aa863d0cd92fde0e283ad01a607aa5f6c6210c3615e25f2c55d078e1ca439586fc83eb072c0fa4be3845e0acc14f4b99876a19ba578c1c30962074a576c5410cbd05b632e865f0c0616642bc416782ce00340b643dd80620f6e2d082ef0421024e1ee836107b50246049800901212b7602c8090958b004c008855701cd1a0e34a8681800e1a0c3404a8f80ce2a3a561c2b317312a3e2708bc68c8b0efc33840ed8b2e174a037c0470092012c022804301fe01bc54d8ac715da2b741458bf3162a03b42e38b170c8a2bf418e822281db2fcc58a8bf504562bf41948645162d01c62c1820080df03fc078804700920114021806f13622a3c5618ac50516172407684071786155c1dc81f480df03fc0808049008a010c0378aef153a2b7c14585c917e62f0c5fa8b1b06522bfc3228b1e80df03fc037807101e20124022804315e22f8c2e48bf517ca2fdc5f98bed153d2f962e48bf505162f945f6c64f152d2bc656d85c915e12f962e4828b153e10e45f28bec97ef2f0c2e480ed0326101a5fac31d04512f965f28228897312d425c852497e716f41134bf18b2617425f7c2cf06e92fb621c8beb8b7610125f4c23b05792f9e095819897cb062c3ed4be380861b3c5708be5080e17145f14be580861b3c57084e117c7190c5734af18d9e101c57884e10c862be25f0c03f00292f7e24f852497bb10d434446ad8e9a1ab24cbc9970a491c2e390870a97b71d343644bd985a60d4a367c4390d1316ec20142898d121b3a050c1cf01410a0e144828306e92ee604f80e68d7f2ee435f4bd78b920a6a362cbad13191a46362855d0d221cb20aec15d0d7d2f56244868d0d852f4e2e4840297a304ac0ca4bcf892e158a5aac53916a905763ad8722829b05740a68014979b052c0ab8014979708bc14f41df8a7e077a5e4c53b09852f1e2e28406978b17242034bb783922eda5e1c5c904552f0629a849708ed1a8e3a286a2976b07245da47198eb61c62357c7410d5d1cf63a2873c977f1d343824bbd8b9208a238dc6b90e491a36346871a97771d443924bb98eb61d3a5d5c1c917552ede2a18bb5872207825d9c70b0e421b325d8c38f17251c7e382874d0e3d2d5e2a18b56975715145d54baf8e0a1d3439a4bad8396073c0734bab873e07825d4c615070a195a5d3c22f05352e96324864d1601175e5808647164917562ea856f0bad2e8e581864f16452e863478756973f028c2f18b92973b05841f984ca97371d445c54b99871e0f525c5c38317152e5e1a68b58972b0dbc1514b93845e09b25c8c4570a492e3e1ce85f50cc12dae3298b6a971b015c046800b01cd2e2e32985310c2a195a5b6c3a316d92e265b983c4970f125c46a4b858d1a1aa40834b838dee1ae63a986b897030e5413346e38ea61b8a5bfc0c3040e09ba5bec3f300292dee09a861109892de61638b77845e0e541ba4b75838614c40e94b738ea21bda5b8c39702a20f2a5b7c1e103ba0e5c0b44b6d858a0c3a5b5c5310cad2da60ac81c096cf164c2e74b658b3e0fd2397c6c70da31d2c36840eb81d6003c07646ff8d221bfa33fc67f0e5e15b236ec7430db92d8e095801483ef072c0fb4b61893e13123a8c7530ea12d7e37a8b5d8eb61afa5adc0a304d92d661c683d496af07240628b558736078235dc3a506fa070c15383c7014e1bf40ea868f8d1e1aea5a9c5470ab9077e0e4815303bd0f2e0e481de87930f2c1ad83c896a3070c295837d03a52d3e0e28549074e07a25a6c45508e9) (q (ReplayFast.packedGroup 6 0x11040464d1780b206d40454cc7998e2f1a68ac5830c0b2f6c3024d1380660232688cbdb0676080a687c05d087a0232686c05d1941342e01984430119232e19a832f060e232a684c0570115341e0a883970a860f2a682c02b0b06340e2e68d018e6a33fe5df83e4999f00ac1f382030956333a60ac5ad18290b5634a869317b61b441018201043a087c1c082d5045a0ea434286e7061d11fe0248cbc88f311e428a847e99ef1b4426b8c6d002633da1f1c02907c5135e2da80550da2135c10e4cfd852e170c1154cf58256317c6194af1852e2bc25d7cbaf19e9324639a8bbf18212f1e0298c90974b0d2c1ea4b39858e0bda59bc2370af12cd62c98c6e9667141c278881a95a316dc63b4a918b22305a223ca9115a6120c5d28447087a2b42223cb3516662b4c5d283df088e01742428b37080e190c2e285c116712cd62418ad296672e9467e8447166601743218bc7166933f65d2843715a133ee1dd837499170f4c160431386260662028c0511915305660a8c8c99f30f042ac81f6966f121420385c1166d33de180819899eb00946084cf38b160f9a0b9c17307f121e63ed88d302e221e2678c361066533be1c883ca99db00a42754c9b895e326a675c05b011933a62a181dc98c331841fc4ce78986147c23b41f38ab207ca672c05b16d92e965488cdf1749338e2a981f2974b2e945694ce1897e2d9266fc05d0801336602e8bea99ab115c0504ccb93d6149265cc7350bb92ebe5d785dc982b30542ee4c9b8bba16040148735177e0f9a646c04f197131762d6821c98a731746364ba98b22173a5d2c48315a10bce17984c087c712bc1f14ba3815a00525cec55303ed024e33b809296df14e40ee4b6d851a2bc62e18226800f1abc00344058b9210123a9c1a119191d362958af08e970124629474983922dba3a1c5ad19951cc602a8c9a84af176c12b472b974a2e8a394c05719b11c860228cb88e2b0124634430d80aa0c32172c12d05c91c0629d8b9c83a7070c0e941eb838a07aa0eac1c303a91bce19b8b6c83d307140f441e7838a079a378c6531751195e32986568cb3194c32c46ef884a335235ec7010d7904a639581288ddb1cac394469d8de61a72343c7210d0d1b9639087148d4b1c8435240998e860262354c7430d511aae3a486e48d0b1d4c34246a18e9a1a8233ec74b0cf915b6398856c86bf1bc41af469f8dde0d7a342c6ed06bd04a6355812881331a7c04c40078d0a001a33ec67d000d1a1e34380069933072464c4c6d80aa31b2617c589185d2fde2a68bf695870ec45614b5583922d52099c1cd0265076e0e481da83bb07240ee41e38392078a0f9c1cb03e507e60e581f883e3072c0f84b6b87162daa5fac06517e932160308c8497f30eec5fc4bc380d22f0a5c7c541171d337624f84e298bf035c00a4add836a2b72138c12b18bd09ae135836504e1336e21b840299b3043c0454cc3884a330a66bc5c5080533560148cc299a70174668c5c108052de61db8b78999f0b4c0b446d98de61b62666c31106e9332e13b8c189993022c00580e8998f1a043884cc58452089c1888282998716046284bc580d22f1225dc12f0a4912de25d84b6991716b464545dd8b021732128c5dd04a1330618e8356997f03cc03b46298b3218a234cc047197a1a643a04cbd803606ac03c4cbb863a2ef265cc5ad18d132de2c08cb58b4e1732659c0ff00ed31f6301859f18f930c6618869c99631c1403c4741824a06840be44df836e1d0226cc4df09b132be2dd85ce995b14ec2624cab8b7632a602e84028e771d3439d46a78e961a9a653c4090ba93296123858719111d6e00980ee8e8300bc04746eb8b7a173a35ac75b0dd60d7a34cc6b50e821a62651c3d3057d326e26985b519360c1c6364ca18b7610f42014c9f8362023a265c02f0115131e2638513099532762c98c16993731741fc4c998a7e077264bc51f0a36138a64ac36f0531324e2dc8bf09923134c1fc4c8f8b7a110c6214c8d805212bc09283e702fa1c0c358c74b0d61322e183821e991317642f34c8785e2059a642c28b17e5320e189837489af09cc074430d861a135c6368c5d98ba1c52640c46f08c2149226cc4d90a490a162aa866e84a30a14128809d04710c9e3038374864b0c94193837498ff16ec21a8c4298fb12fc178862e98f7026c08580e880fb16442e8407b877e0dd2000c07b000201f263cc01f07cd31de2ed85fe97cf06cc5f34c758b721742639c59118dd18a6301865b0c511d1635c86c08e0b1d143824c71803e13aa637c5bd0ba131b62da821e97eb16f45fa4c6b878215643364c1f83460c1c60f807a98d309d410e4c67806a0592632c7330b99318e1e0855903e91ce634e86f30e721732630cbbf0e21317e178816898bb1c8436b4c5b84ee0872275c58b095a0f9a274c4e90a3213aa5e9c06917a5316624f84e698af180c2cf857898a312bc1f345b3861a314226bc5b309ae0fe234dc07906631c8434d432f865e0da41984c55801a00240ca4c53843a307403c4c518b5a014410f4c4f8e821ad217fc06308050bee17f836305f531362998c4b8a9e158a5dec069177931260c2855709cd311e0a9853f0989311621f8c438b2a173a620c37f06f20dec47346318256058a316c6310ae618b236dc7430db530fe30a8617126512de25b8524987b026c0634c3b8c06) (ReplayFast.packedGroup 6 0x13ac5188a330cc628d24e2c695177e160452149c380960fe2275c51d0a42073c20384eb140a139c52089811b2e32fc4cd44eb951e13ac331897d1c7a2702275c9c51c7a260a0b3c01f0b021bbc1f384eb095627340b380ff00de01dc0ce89c3009207245018c871341270e4e181678392259c4bf82f102ce06740d98079008e25a24e1c1c9039603fc0378077033a06940258e4317a2059c17889c29c8726a465d899c9c830bd40b54a43803e0f92503c5990c0618a45218a071c7f176c6104e3d834a01ba71dc20704cd38e60258e37835e01e2715ce2b185d388e4e58e2313ad326e2d38c9a80e7011c0cf80729c6b06ac0004e33812e03d40554e239c4625aa718c04b039e072c077829712de16d47094e2f809615f420e85ab0e7138b6204842f1b2628ba715c6cd066201ba714c41b085a28b2713c3e51c4b1c1403b4e23848e0d9c1b9826d116138860e781cb052e03ba36fcbdb0dbd279e18e8c54936707340e5819d0352067c4f389b3063a065270fce150235387613c80f5055d386e03b8e199862177270bce1704f209d45004e178a46147428b8521131609dc4cb4e15839e072c07742e786e60db41734e13839e072c0778bad04e603c46ab4e11983a01da707c3a7078938360e681cf0029300629e8399180136162e480691b09382e177820c8df313ec3d746e98dd21be22efc5df0a49382629f809f0a49381e2958db0832306340c880149c0b127c261421385ea084a701c235053d380630e86230af137fe1dc8557032607d20f8c557030a07d20c7c3b9031e07c238dc4930a8e14ac053871b0ab937f606081e2814f0e1c05381d49bf7127423c4df9873e197261ac545186937b62a28dec849b0dec153824c842716841094df18a8a37c2150c5550cd90a76150836b053932660a98c989bab0e5c6ea424d845a09326efc63d1bbd37de0a984c29beb06240df4df3877e19ba6f8c1511bd937be05d8baa9bdb0e7c1e54deb817607726f4c5290de1379e1c983b50cea0f626f2c3930cbd377629c86778cee37726f1c38d069a0f5a6f0c0610445377e0c5832c9bbb15442b24ddb876a19d41eb4dd98cea19726ebc555173137560a881da9ba716741074db7826a36da6e8c3b11ba11826178862a825f04bc254c60909512f4618e806517a12ede05d8bb69ba30adc5cb4c35873e197a5d2c39f03bd1a1e1108c348adb1a1c2b643af875e2e926e7c7591b4d370e29b839d0aa219cc1dd865f0cda19bc2f58dc29b9b126c29a85629b97115c23d84771b93166c1fa4dc78a6e154433985649b8b05bc0dd4dbd870a36f26e1c5bf02d9159e33985669b83128c0994dbf84ce16741084dbd85c21aac3aa86569b770e2c29885e30cb136961c782b31b4936e624f84e49b6f184417c4db582b20be26d9c061002936ae1c78daa8a5b14b43784db1826e074a6d7c7510de136b624f84c09b570ed433b83d89b5314b430986569b4f184c5b5415f82be0f2a6d2c3b107b11ad616286b49b47153c2b24d478b8a32a25acc3af068e2d6266cc597041930ce29c8bb48ec7019c200469f8092106c2da80790e1e0fe2340c58f1a8d114e0d88c3286171d8c069875e861300c4107408f848210f40c5808e848310f466c423d808a03e4039417783523514364800081331a543498bdb0da230241008c6d07f2090411e830b061205dc34f868108a602625b1c05f16c536862da821c9b3f351c07f8c1a825b04b41684d9d80c233f23adc05f0eb6066a6cdc583003a1a543498bdb0da201c41018c5d070208b41404d99803a03fc60d8d809b2f33f414b819301dd01be03c806f00010a062d6804918ba087c16283a905021b7434f4d958b0617326c9c06319a103b62db80ec9b23007c0d78d8f996213aa661c01b197a1c146614cf3896633ca578c06115e1314600d842718a10b5e2d1803f041d07f616b81fc9aef168c6bb4d8d8b1a0b740398d8b8d92080a6b3c03b1acd333e2c78cce9b13155c0fb46078c0e0b426c3c597182d36162d1803f1a3d360e2d58bc69b03160c6a34d7f8b56107400e8d7d8b061ce26bdc01f00f132d62c18cb48c0b160c2d386051a8d32fe00c8045197d35e601d82f51a8535de01f83f49aeb00642d381010e731ce403b4d73851631ea6b8c301177935be0d780009adb00fc6904ce1807a33826b5c17d099a101a62dc5b118b535a612180aa9acf165c176c2ed042135962d88714998b16ec6624d598b6200640798d589ac7163c1f24d618b2e17426afc4550bc135762d8821c91931c3c5e34307865e0c1c4644d5b8b62012407d8d5984fa355e03b8c1d0439355634a8bbf18a1331621c82fe85070194690420b841633142b78211041e0b8c127828306ea0c5c111420b84b20bac1054d538872174a6a8c5c9044d353e1278374879b096412782e306ea0a3c1e682be9a9b01846904d4b8b2e31ba20ac4150b99352602b81090136135a6a3c023048608026a2c02905ae080a6a1c5a10421350628884e69a7f0e545c94d3d82b22d8269dc183026534e602c81b5011d34de018805b1a4134d62cb820e9a67172466d4d318a32158a697c02b0b1e314416b8d2d8e1a0a241014d2b895e090c694c4251a49349e2d68d049a4b163c1008bb307cd348e30280709a4316f42cb8d1f8452089c1088b79041d34762d182109a3716f46214d198066))) (q (ReplayFast.packedGroup 6 0x25b65068481141525965af83c492c7256c2428961890628c24aec0691aa11bee21785831ae91b6e36d86fa92b7148c28e85170a42264c4cb8481132125660e587770a460dcc28e836d0a2e148414f878501a626344c989971c2e1204034899092af360436fc6df055d2556331816c92a7001c0a149478b8231da484c1a509a61a7a23bc167139625ac07a80ff1312015c4a641679c4611dc23381668d0300ac34048af921210944574909943e106451148af881a28ba0b3c1671c1a00bc00b88af139624244b589cf1a56267a484c031138d22be4ea847702ce1e0e22285d48dd734546c04699943e120451246978b7a2ea2314c4371b2516e64ca827513fd13ae241898e88ef059c291851708ee00cc70641fd86e60db44a3416786e60db40e781cb0b7207f42758a2d12b228e40b3829b01de121c4c94167939616e40b381fd0d2e16f44ac837306da089c314829e89d713ac0fe895712b212044ae44eb8b7207f471489cb0b7227cc0b381fd0d2e13ac4bb81cd039e1a644b68be10f2a12044be84831c62259234cc04b1c46164400e80770d2a2efc6b1897509021e0c4be44eb8b721a64375836706e607ec13381cd039e22bc27588d68dd7272c2dc816703fa1a5c71185230a3a145c29086eb1996164424089088dd716e4375494b8356268234cc9cb048616e4711816703fa1a5c2c8869909021bac484c9ef11ae1e0e2db81cd039e00541f785ce8dd7148c0e68517039e242234cc2430a46073428b81cf121227aa34bc523039a145c0e7897b0d2e090c34c469792f6256c51b8a2f13e6148c0e68517039e1a5c34cc90913d91a5e02584170032073c0e5848100ee367c51d86950ad61a8471989951c2603bc14b89fe83fb16e40b389cb039a073c3758015002e252c4bd895b146e27cc3c18be1007a27b44d68243085a06ac4a986950d2e2f6c37081fd055e28641398bc306020c7418f89bf147a135434c47839396059c2dc894b146e256c4f9897b039e07343758015002e1724511842312aa27b401d89ad0f0626fc6b889608f07073c0e68015002e25ec51b895513da00ec4d68423197628640d4878312a525860238125033e01d434986b11ad52556211868092a306bc4d246eb8dd6252e2dc85230a2e31fc23b490997c211da45dc077183a316a3c1c695177e0f8a340c6811766358a375c3f70b72059c4e58373039a0d9c0e7897b12b628dc4ff801901fe01243758a3b1176288c5f0826713da090c3c1811f1c5a367c2b58e129177012407f8019084601dc34a8693177e1b441f2856b0e2a08744fa89948dd7012407f8019039a073c13b8c5b0daa1b5c3708331055e01dc121842313da2f8451146cf82361e122dcc16713aa25644e58e2306e60d9c2c886cf04ce1bac2e8895d039e07345f0837306da16f42dd85b91c1a254414d803b04ee252c4b0895712aa147428b852109c6130c25784d112111bae4ac836d0a3a1bac459c5b90ce11bae65389cb0dd626641b9895906da0a7c0e781cd06ce1b3c1338be10f2a388c2c881c90a2e14846a982271c2e0054103803b0986257c0248835116601dc45d8693027a1b444d78d651309257e50089fb1293121c4c54947853638523cac019003e25d2375ce230b2225640e7837306da072c0778c6f05351b3e71189cb08ce1b3c4f889591c46119c36789490b220dcc1b687950dd60a6a3cac9591c46119c36789490b22272c70f8e15128e1e546578a3e929312644af8948929f0a9c3c84949939626641b9836d053e1e5c4a3cbf31c2d1b3e4ac895d06e60db44a3829b1c2a252424386cf12ad251e4e589591c4616444a3894f0bee15d41b9836d12c52a3e60780aa92c7258c521c29f044d258e2e9895f89322eb24a7c95512ba16441b9836d0a2e14844a78c6f12a20a6c13b89631c16359c4af894b099212cc485496392c6196c1b3837119b2383401d82f8929f25742c885d1129e16942de85bb12a2255c13b80550d021cbc10e49599c462a444ac4a3f8836109c50f4a35803a00644b64a2b89de270a503c59104c925660b389d4842700ec10941679c46059c503895908ce1024668843112ae103c4aa495982ce28ac2158958945710c40b34a1d943a10a42178a20943b25642108954940f059c2188a0702ce10244e5894712ba253c1218d810d961b8470e8949143a10644ab4a0782ce07340e78be1140e10944aa4a07839e07345f08409139610a420e8a1f140e28761b9836d039e072c0778bd705fd281e512837306da0a7c4c78279117d27d61398e1493e7041407f897893e303fc4b549c5809635fa4ccc0f901fe2592314c1211759181602a874289d70fbc00a41679396388c1b981cd06ce073c0b384eb128e25542cd8be104ce253c302895d0bb619244af89630cb617da304c03d0c6113ae4e58e23039a073c32786490c8613ac5f086290c1225fc50e89f11b3218140248045147e280c4cc831f19f918a64c089f31b321814024804514822814710899a8c13073c0e68be10c1218a44c189f51b3218140248a0692a70004037810512f118260e681cf16f913ae28b85211426289c51584eb1451059e71183df0c9e192432181670a2e14844a9895f12c62584275c5990c52180c32d86090985059e4e5864f138a059c5df87350bba272c32789c502ce2efc39a8cb7003e190c2d285ab0b5a) (q (ReplayFast.packedGroup 6 0xc34039896900e615fc18689d7063e0ac4021806308d628341ef89fc85630c7c039857f061a275c15885b313fa012419445b386e60db44a385b305310ca62d6832887bf264c07c8e110e410ca64eb837306da251c709829885630c7c2c083df00e60c34158832914190ac62ee8e1705620114301860581f201da301c69306621b4439b8c5d12d50ac64c582b100921d0a2eec06d01922eb415880f1021a169c4fe804913490c7e039857f061a01a433e8035063e03c44e580f90bba2eb44c245dd8bba01a407c8c9b056117760348e21065228342d4c0f913250ca623589d6863f0c342bf867d006a01cc4eb831f08d626aa18fce350d2a2efc37742b18a46147428b8521132e16cc51c4073861a181434c8009007200d401b86c50d9e272c1948e2100e616043018cb70bba27bc4d785a902ee290450d831f17c609cc37787070e1a1b8434e82890562000410183c3033a2f62301c00903961cd439b8bbf17b60cc41f380770002011c0ce8603133a279c4a84603929626ca039c1cb13d2269c2c18a250b4e173439a873717b60cc4602800100e6284c0ce89e713710ca600480390d9e00dc01a89d7065227a44d3898f0b06011403b869506622f6c39b82030b9a0b742d485a7144e28a43018a24865300243678c1103961c345df869d0e6a01dc00085dd008a011c0ce85a9130e266c1948c54929704ec10146038bb6180c2cc8c208d9f072c078810501f630a44c646c58d32002436780f1020a03ec36246cf861a1a6401a86050d9e01dc000804912951b3e1868699006e00d401c86050afe0cc439b86cf12de01244e0496f86621cdc34a8bbf13ae27e44b589a10bb6170467985dd140616a42cc8a050c0615e2367c9e913c616042d685cc8d3318142bf830d13ae07340e7867d08e21b3c4b780770d2a1a4c5df86d112e230444fc8721002a018c34c496f839a073c02180148d9f275c0e481cf01e20414063896f176625c2302c30d12da275a2bfc30d13ae15fc30286cf12db007c23889ce92d325544eb46cf93ae07240e7896912f61b3c078846b018e25f411d82630e1a25b456946cf92f6275c367804b00ee1a545df897d99fa25524bdc10512f61a5403b804b13a125ee5df897b1822273a4bdc47113ad25a64eb8009007200d401b80b912d22efc67e8a1f12aa27a44bcc105138925a64b481cd03961a54388807700f203e40ce89d10b560fe42668bad032e26140cf898692d3073c0e5804b009201144fd8991052e0392302c9d71416012c4b4860500ee1a545df897188d611c45068c11141125be4eb823b04c601c44f2496993ae181407889d70392073c4b4846b018e11c4506823b04c6282460889e50e1a25b6144807092d300e450485ab13ae11ac5068c910bb915fe18689d70afe25a4508846b12d925a64eb810512d211ac51c496993ae255400f88c9996e22ee2c08d008d9f275c2358a2c8aff0c340e681c9039615fc46486cf146222ec65b85810e6a1cdc5df833107ce01dc00084ab0086011c0ce89bb032a0c7450a81a918ce26a245dc8bb13ad1b3e4eb804b00ee1a541988bbf0e6e25a467e86ce92d3275c2408cb712ab11ac2388a209193275c0e681cf002e007c36788bb090e36cc34c48bb88e2287a367c47114491a66238898e8b6704345d6457f861a0dcc1b6829b0afe282c50884870b662632302c01f08e228222d9c1cb12da0434075457f8afe0c344ec804913ae1d0c2c0846b08e21a64510457f861a275c4fd89c5181e278a186c16708ee010c367897900c2017c1868a230b6615fc4b789fb136a00642d588c900ed15fe0b3897900c20c343678a230b66017c02184770b5a22ec3ca8019003625c44bb896912aa25f44b38605183e15fc4b98c7d12fd22ee0b3805f008611dc03b86930da2317445d8277141624244db48bb82ce018402f89988b67059c0218477141e25ec4ff8a3b003222ea186c6cf144625e44eb85db02ce017c03086cf008611dc186898112ee27ec4dd801900ee1a4c3688c5d0b6609cc5e18a32930311dc0b380430d9e25e4030805f13ae176c186898112aa198c4c14981803201dc3498c091b0626c2186ca2f12f627fc4df80190b6a0c3403b8a3d0d2627b45e1495592f625a44b78981083a0c321b8c9550a3a0db41b885210c1e196c3364cfd8b020f9238ac5b50e29288e20d8431145d25e623b806d02361e324b5c9ff140232dc4fc4959884e288a06ac993137a25e44fe89590032025c13a80d492b332fc4b546cf82ce018c23b806d0d9e283c68a811f19fa256268ac97102ce018c4c6806913ee010c4eb8d151ab233f45084d158852119c50446cf82ce0db4031837300d20a6423b806d19fa385c3674cfd86da059c031837300d20a644a389d699b327f413a8992981f00dc6074ccb8b222a4463a8670995f00d408e4c87831606f260dc1b10115303e2ce8263041d2f86084810f02cd28760188a1c97af16446574bc38b7e17fa5bec4430ba9287612e8dd294331c1465e49f587ee112a4f9c70313db09cc4f649f1897e39024f6c6d10439035606a86928e5f1cbc10049eb822e1a9e016808c8cfb07340e78069002905d660d820081ab1a9c368821b01aa05d433e49c1885e16b46be49ad8afa17324d2ca1d1c3628824cfca0d1472316c4fe4999946226564e08909140125d6298838b0cb1) (ReplayFast.packedGroup 6 0x1cf43654971872a25c24c0c1f503ee017c074497f872a0b8c6a7497d80b6088a4bdc0cd0a9a07aa4bbc3fd1b7125ce1f584c692e309a44b7c2e306e925b62ac83c10ce125ae2fe857892d30b8c13746378c6e15e24b3c2331abd258e1d18b8892c31bfc1e2495f8bf6357a2f0c2330bc1057e1cb815e92b705e42a581e888eb147c23a49598a62029a4aac26b04de08bc15f495382a20e5c0f1440f804e3632173c40f05cd050e013814292a316b44d6494b839238224a4c0491c6d235e20d8e38917b008c71548b9884a330a457c02b1a5110562d5841490f310845d747a9884230523cac04f1ab11d861dd8dde8e43127c6fb46cf870636c2037c01900dd11fe218847e8d8b008c6b1431380563492098c1310625071e0278c688253071c09443df87160f7a34dc0611ae5098e02e82628d3300ac6b1460380aa36822fbc3931bb517762138c708b7306cc5e8445380b2114a0afc53f02bd077e1c881de8b6715146fc440580d210122d4c3b303e115fe1c585310d721d440e98db716d5147605d8c9889ef0e5c0ef44eb812e00844a944b185360a7c04d8db2888f0dfc6d443df8a6207521b8c54303c10db62fa8aec861b117c236852485cf007c2c085ab05ce01e434a8693177e302451583e685cf16ac00f85810a0213dc63083e685bb15345ea81e6828712c416e81428563012462e4263887627aa0b8cbbf17b6333a0b3c44319550206015858f07cd01f602c812b0362066200bc017129a01f4040805717c102064eb808102e2016c02c805d04c6119c0b342638a3a1484272836d06e60a641318a2d07be26f426988bc84c710244eb8413085626445178a07090a28c20b3c9cf081a2742040c07d02e20dcc28e836d0a42072c02e808100b6016403f829909ca22e443c816682e315fc706407d8afe383403e84090afe275c28e852100ba016c041805700b213940b884770562098c23884eb088d05c61b683730532072c3c287610eee1e2c0b8816786e226da03ec9d706e614741b6852105ce059c23b805d00b6015c02c829909ca01f43c285a9141e282c4db830d09a61ea22d4c2e702ce11dc1b6805b06e6015c14c878500fa01744eb85b9061a1e221b8c9b504ea261a186c8af08ce10ac1ef407d85ce059c4eb8a07061a017403e430d82ce015c1b6805b06e60a6470b837085cf15fc4eb851d0a4211ac131847105ce383402e805b00ae0164272844709d622bc2db830c89d7073c0e480c7047607f427542e78afe0b9c04641fd8b1e07f2173c57f13ae073c0e480c70bda11ac02e805b00ae0b9c18645238b1e00ac291457f801200b40b342638392073c13180c689d7287c2758a2083fb00ac0fe452399e60b7469643df99b228321b8c4770f090c3618685230a3a145c2908a391462120c4cb430d86e60db414d830c865300ac2c7820080fb282c50880570b65005e4eb801700fa28fc2338e28861b072c075896312b6121c51642b188d611da039c0631759005e4eb80730b22005c15885bb1aa5005e00b82b18562274206ac56b07c9005e00b81cf039a005406a807313ae11c400b867d13960dcc1b6804300c60a641948c0f06190ca62dd8c76861b0dc418683291442267c00f8e10861b27bc1868a2486530ca462d86d7066201dc242801f131d0ca64f189f9061b00747128d6281ab005c4e582b102ce11dc1868043145a19f4033806301a90c3646b8073065231fc0b3804308ee0ac44e5807313ae25dc503801900ee1a4c368830c8653235c0b3804308ee0ac44e5807313ae10d44bb801900ee1a4c3688a91061b010c5188c5b13f601844b142b1802e01cc0e681c90562006400d830d146a259c6b3897307be05ac17a832887bf01cc18682b10032006c4b38795146a359c4b984bf065319344bf430d93ae25b4158c9d7061a11ac19489cb00e60ac463989d68563012c1b9836d03960a6c1ef80eb01e201dc34986d105610f7e1fb895b12c615fc4fe4371820a16a2194c9d7152201ca186c9d700e62a44025847700ee1a4c36889cb13ae01cc2c8832918de0c32194c04b08ee01dc3498c090da2059c030805f06520fe41b88c5b09a626d21b8c16700c2017c4ca43298b5e16d4500430d87ee257c70b8da08563276462d89c883fb0f945d98200802f00240b3803906522824213807313ae31cc19481fd141600240b38039141200dc4f2858f006a268c00b807313ae0c344fb8a0d00920dc45088d5b131a2eb407882b086e316ec00483df02cd07f600481670652275c039859118e60dc450881fd0b67121c4c64329801201cc1b9836d0b6616f419485dd14850c7e18f81a90d361b322eec00902ce01f419485dd039630a22eec10d13a2274c24089d8865301cc2d985bd0012059c4eb85910bb60ca461045b38b6601f4004816713ae01cc2c88371001227ec50081fd129116ce03e800902ce00e403989d7042a012451f85b303fa385c2ee86930da2316c10e85b51461177600b807701f226222d9c00902ce16441b8c5db0b6e15e4194c3290bb60d9c28b83708aff012410a80f900ee1a4c3688c5b12c2267a1efc59106ce145c2ed857906e20ca606185f680fb01cc2dd807d13ad05de2c78176863f163c6a2430d8b7616446a9407380e610c4039830d13ae11c44ac407380e62752158cd5500ed01ce18689d700e60ac400f89548563)))) (q (q (ReplayFast.packedGroup 6 0xf661c9867907b1336616383491b69333e2958774999317a46af4cc78bde18843304aed86f22bb2661c38303a5326e0308bf292e705644b942e780960b9a46bc01d11ad23ce1be88f294530454514495f846e257a648c3831c0d0dce1b980170bc60d9c136409980aa026216ac02705a931f602f8cf698e7014c66348cb82de232a638c05f19e9307e1be8c1e98df0e2432b4c69870e0752479c38711e5319e27d882c983f28340ea42c982920b225adc57f07be0dbc5ad4747874e1d1a4d7c0cb135d2e860078009018d29de2a486b70d722d7439281eb01fa1572522cba1148a293407f8a76945b28b460f8a4d020a2a72630c51f0a2a131262ec3990cc1309e1c68c2691e70e2c47947698a06141c3b4486f86fa07523bbc87710de1dda164c4a70591282e1cc8a0a98ab14a42938932988f2d7c17c4c3d87323804330494f95c6253a610cc111c1d079e2a4869103cd24ae281892a817302e400a43098b3a0c22164c2c91a75307e51680f901fa297a60ac705129121a6294852b0a4e21a243ac877067a21d25d7cbaf10ed01060aa8040948b03e407a8a4498230df41bd837f1089303e02e8031011928b654a8a2d15dd30161d3899897c718dc338496f85d625ba3ecc2c719f51f5e3eb833d0fb12f8628385030fb52b8e52b8a8101fe297a52bc103020a29124c3c36f06ca0bf24a7caef130e295a497c4f109f624ba455c18509c90cae02f8061065521be156886e8f0f22ac3c348ad93220dd213cc27904ea2b8a3d3c4fb0a061e9a3c3c8b70f0e22b2455c8ab129d2f6627d88a494230dfc50889e290e30aac438437181760dc25c4c44706fe2e225eac549074e2f462ae815d03d52ece2838bb2979725940f549298a0613ec494478785521e1a3c5c4f10f152ece27d880a975f21c45d6c2a710dd253e4a7878491570ab415588aa8e4313c428188d28d930044004816a86230dd418882988a7f14fc390431f803e0c7a0cac0790d920802009c01303290c8619083528adb015c2b680e6974329f452b80f31529284e0058a12973f002c00480e681cb28c40cc40138026004407241dd8aaa37ca0a7c543029e07720edc39b03b52e6e0f18d7904cd2e162ab8c5885c30de417041dd818207721c0c22d07021a12379c6c10dc60b821b6c39d06d91ba637983370dd228fa57ac38315e92e0e5cd86f706820f2235acb8f0bea198c31c896717d90ce6009801101d10c3e19c830e87530ea435a4b758c7a3162306c60d094e0b4259bc39d0bea28bc5c74afb94fe2bfc0818aea93b31274590409d813a09b2296c13d174214b2297c5310a5d1d2e20d85b50e95269e1dd89d887730ee44d34af597361bdc576c34107890b6e1c582da95cb00d461e4ae184420a6256dc22f172609a401b8ad38b2e0842521c59704d5290631f851f17f528ce5cd86c08a5f28cc5c542db8d721d445ba82db16d504f61c1852f027a074a51fc3a3078928ee1c585310d721d4451d495b8756256a51ec61512b128ee1ef8b9f0cb128e635c81d2946b00fc68e462b8b2618aa519c7570d1e1b3a518c00d0022022a517c26d04d200dc6a142f7806e00d417b4a2d81f6295a4b5c5fb12d50a6e14f829b00c230a2515c3990c4a14f43304a29805a33aa0b0c3f302c22f2223ec53b08fa147c2644239847200c417b4a2785822baa2bbc5770ba1289624f863f87d62f222e3c5c70c7d288e2aa867084730bdc11c820e9443127c29d83eb0981287e1d5897a84530a7c14c85c30451286e15d83d893cb0af44f24a158a762f7a509c00901d115b6005808a849b093417c415b8a860e5c0ad42f986f60f1a11cc2f70b420be210cc23906e9085e10c82170ad9065602f819494232dcc1e34a0f96e62daa4fdc13913f5269e2ab819303f11a0e341807892b3269c4ac48b38b6e22ca506cb830789281e2978a06941715146f682f10cc12826297837d140f04e40e9468780ae016c14c4187830e1a1a4f6c395040e27b2502c38b16e90cae163832a937b0e2c29889bc93df028c4f74a0383ea017c0fb4a0195b62a5413e8af493ff09dc59549fd805a022a4fdc38b16ea1af46e749f980ae023400580e493ef015c66449ef8d1e0f7a0ccc059033127b6016826693d30a7c14c85c313cf016c114463b877e18ea4f2c67b15f5278e1bf865693b318f433849d78692321a4eac5fd0c89274e24e8a9c8c7717f42fd863a8db703344db424d8db609324b9c62512e52726137865b05f527161b5826e9383015c02f81ba828b0e9c4bd414183120ff42744003828a000c0a049bf8a26147c23e417f82b20b240bf49bd8cb22e841ef423384660dd24ddc0570119076e06281da93731bdc1e349b7970a1b0a0bfc17f1b8126d60e081bd1367016404649b1893e311a4d7c3ad03d526b60e682c916ed26ae298838b134e074a4c9c0e3132526a633d8c6a82b7056c6fe49a797422daa4d2c1f701362602113c065044d268e5c183c693432d7c1e3499f874e2676066854d13320f1a4cdc2fb05ae131a4cccb5f03d5265e5ae8bf6932b0dd411985fe9327038400a460f8596183a4c8c2c9002918ee5bb82cb0af111d629d83eb08ea130231bc63b0c6d08e622a84570471263e59b8374931b00dc69a498b97060f22320cae115ce19045724987820229f24c2c37505c6099a4c1c3bf17951cf616583748d97) (q (ReplayFast.packedGroup 6 0x2c942db868118862c3a011c5b5022e04445438aa50486008c67b4cab9bee01f62da80551b1a1b4c388821f00fa2e824d9ccab136637e627484d111a537de6978ab89b5b01746cfc437011930765f48c1d173136463258b049ac70f4c6b18aa519ca363e5958d7f890e2c5a6b1c10f05160afa194c31306522b9c27786c718122e826acc64f160932c603184d0990306ac0d28ab90cbe2b2a0b8c1c90aaa127c640853e8247007c6584005803e048c00281710d2a01e2669c01f084e363a663c4271b211b2e2c48c2f0d96179a17bc39505ed2e6e2aa8b9a99670df437a86f716ba1ae45a781a103a50936153824c862f00a418b483b883620ea60dc04919652e6e0c58b749733012462d4ad5805e306a567c5331b592b1e1cc8ac69543150466349678bda259a465c43b19a50c461db83108d6b1ad41b6464587362e6a126c3a50499085610a88ca8a1b008c6cf42378aaa191411b8d88873f15546c4866c83b715541c983b502d9031628384f111ba03c4500852b03b620f46b880c483b714ac0ed883c82db19d40b68b9883b722c45008aa10a1a1f844d881df019a189446788c3055a0d0456a40c5873e2e3c2fa80c503b635e44aa4aa18a4e2362549c3a71afd2a3e33d8bf8940314a447045378ce614da4dbc023151e080213cc27914022a8413b8a9285c30cdc16282e093330df41d385491ac60f1c07b899893470df44d140cb9bb6032c4db4a8381962b5251cc135147129f629486f186fe0d046ac86f094f72b3c5418247848e29ec1228a7c9bd7090c4574ddf8a52278a507ca0f0789047e2a4852b078a307c37a86fd01462d7437681eb0aba0324246811e9aaf15146ab4ddb8a9226ba69ec4211a052bce204894895ab30141e44acf848e2b541218af2848f092c1238ace861f0b141874cc98c4a34f23d5c48f0f550a7e249876c85330a7c71f829894d320ec534496592ca07a25e0c53307d62f0428f84c293432c143218b00933f0e9c15589a1135d08de11b8cc88db725ec24986da86f70ab41bd899e96f70ef45bd4dd389f6248a6e7c15d137105b60b6866c9b1318e431a8578972708bc14c8b931b12099a304c4c50c1213026e0c37f1c1d2e765ae8b4e96f7154c5ce8b6303e919be35c8751140a2dec32b45378aa214dc336816d0cdd28361be8345141a281a397c01d00921cbc10f4dbd810e020c00a43e7804a0f9a6dbc01f084601247134d6f848e02aa32fc09b006a2d8a2dfc4271add11f617d82d708f9029e156898b014d05b62df865f0bb605b26a1c58f095e350a302c0450c0936d60318400847b323460e823c9b67176c2e085789b632c7c55280fb14c913ae50284eb07bd33762a78cdc9b5f108c34c4d118b5a012400e8daf043e344419f80789a23160c68886949b5f01242c1801d0da61b5c5ed833104060d0c03c4d9b8092366c5f44d3b8c9e2c52690c3dd1a75336e08889ba98a3017466d403b8076348250cca1918a136866d08a5d081a296a6d0c42708362c226cbc01d008e01e26c6c12b036200bc0b84d239a8e139267ac62d1876130a3a5c1af0e9532be2de89e68e0b1b143828d1497d3012467a4b79809200741588cf500e209cc0788be896a716ac6ca4ae18b0e00ac1228d2294ef03d44ab49b989262d4a195c3a706fa14ac0ea86b914ee26e217bc3b7045e0b1c5bc89ad039e0dcc17b801506562b82511c3b51445255e1218956817302bc05c4ba3816e2e8a09cccaf002a02b40b14137826e04e26c4c59d1c7d360e09a8b509aff0ab417c4d7d86fa28fa6bdc5551b7109e606482789aeb15645cc4ba787620acc5d3427d95ce2cac13e8aa484f309e45004b998cea2e620fec24503f935ce1d283c69ae319d41b64d6b870e091c0ea44b5856612d26b2c39107a9358e295837d19f5357e6d7872492c30d0430a837f0de236f43ac835d12c135665b98e0e9aaf0e7c0f14d55878207c26a9c5431bd522ae2ab88aa9aa302240e04bb185662ec26a7c54f09c933361d98d88984f0d3461344b5876212d212ec58904b92d861228328968f106c2188427168d26f62aa85249077103420c8a6c906f00ac5b047d5884a29c2259c611026a26aa1f4c0a313790c5e25983e8832b16240ca413b862e333209bc13b026e20ea09cc8c1106e04e43ea4d2580b6137a66cc04501f610bc03b41738da230240b9821e82eb012c00e8174958f189466c44d58b0e3492268c4d1158e135458b44d189a613445654d458b0610526a1c02b07cd19f601f867d1b090fee1fd84e29a770bb46564c318b5a04146184c1b80b2306a60cc049183134ae13982b09a5303fc0248d569a4b00941f2407d8602133403e42ed80760bb2679c119012131e62c0842918f130c62e68c3119e534764d2894e98a7314c5d04cb1996231e24f8c03f13e1345600c810100ed34062148d7a8b2f125c6bb425d848a0802106c59704ba08322f3c5d90496179a60cc5ad183132be0178cae99f70e9c2a48be496ef03342498bd48e9b1d345b54a3f867a28fa5b0c58f16c106561228194932b0e545bb8994993f01640178c9e99ef071c71986a30da932ce00c8cb299eb007403b4cf3809201da4c6c25b131930962668ba18b6a30924d1c9a316a1145628f851509811a9e5d086a6981b14ec2604b61981a0fa24b4c53316c11d161ca836f12d119e6502874503d1) (ReplayFast.packedGroup 6 0x93e1528c510b820a7445f423d80722c9455c81ab13ba08f4573824f1b0a2c5a127c0f91c5e120c5948467163d01ae2418aa4807300e4552859500d629940b3844304ca363a123caa502ce2c5c2ca8443048d08fe2438aa480d700e40358aa50b2a08fc21f826518fe363a11fcaa5163e120c11f406b80722a940358acb00ce2c5c04ec09d0b2a10fc123c26503db121c595406b957206ac01c806d02de06ec03681ed00d616ec21a87db188a10b458f41ed954a16f40348c4501af2c5c04ec483163d00e655c803900be015c03180611596299458b8ae70036242201cc9dd00722b5c5ee8b171ada2b9c01f8ab916fa299400d81ab0836027457c898d1a6a2b4c543823b04b2093c06b86950d261a846048ba109a2091c58f810109022cac0558293012a03bc0f688ac848f10fc2ea40d7809227744a48075160a03c41e6409d80722b5c5be8a6513ba35b45738ab90356006c024859512121a7c20d8acb099a01e434986d117322cac04e8b1f087e099204ec04900f21a4c3688c6d0602180c139875b03de07b456882a5007e1234368860304e634d4569839501ae135c4d2809c81af0e5409080d704a622b201ccab900722b9c6428af9048e2c7c2348cc5087e2a1c58b840f14ca00cc66d440f81fe06ac025840f08432cd45964247957200e45738247190a2be4210842f1a262992217c105085a1e22210c435162e105e24082af95e22caa123c48d190a2be40138d1b0812110c21a8a6502422c5c0d5804b032a091a01cc02315f20abc58b84351b2633145958b1f0072042c54386cb17ae2ca2157c02315f202645328281163e11a454381ab083622f42338b288503008c57c809914ca00e420b80f102162fa42408a870d2a2cac5ed829315a230bc594423f97ba2c5a01cc02315f201c4592809914ca01242168039086a2c5c11f84cd17421c5c36c869d0c0634541398c7b150d08fe0118af900e22c9404c8a65003a10b4024823f0d26345403c824999022a1a11fc02315f201c4592809914ca007401c8435162e2424565842d0da2135c63e8603013606741398481150e2cac45e8ad1165100e60388b2500462be404c8a65085a0074024859513ba1e240808a870072026c23783f5002a11842518525158a2fac58b84d70d26320403c409980ae043c685407181322a1c0388a650856015c0118af9021600e42d685830b9a1ccc6a48d9f162d01c604c8a8700462be408584711652160c06489db13be0074217895118321cd4399827317b61b440388203049208fc1408481162e018c61640998192008c4ed89df01322994024842f02021bec6cd409980462be40878099162e1204595829300462be43278b0519462cba13bc64b16590266019802315f2043c02b8d9e8047008c58b809914ca10845878167164a0abc5528629165609dc34480f10212255c543468988422c3c04c8a6500462c5c214c0331b590abe04c8a6500462c5c2108b0f02ce2c942148b1f04ea323453b80fd0daa2a1c3708471055e09145944429813229940118b1708422c3c0b38b250b06232c2338b2b165209142148aa5191a1b4c39d8c88885302645328023162e10845878033086e336a210c421136e2c7a210c429154a02645328023162e10845958d93081210f46938b24884310a4552809914ca008c58b85b108421a04543802d02123414592843d136510860118b170132299402e840908421a2459249b788522a94015809914ca008c58b8cc511962c9459589b700e22f6c39a8425196d26de1228243165214362358a8688530264532802b00462c5c02e8429163e1ea46508b24885302645328429150e013c0118b1711962cac62d86d317b609742358b288853163c0e3c24301ea025c4db417391962caa04cc1c7161e109c0b98b25038e2c3c2c7801d0092008c58b850d150e02645528cc5163e04146db409981f202620b9c1c7161e163c0248023162e16b42148ae102e61d0c5948273128e2caa0e3c01d0092008c58b81c7164a160c60e8c5b191a2cac5528d93081210cc6188b1e983b00743698bdb15bb360412e8715950e091e2388b28838f008c086cc7f162d02662c7809904ba043459441738b5a10a415886d118c904362358db7163d02663668331084e1812011c023013210345874099804602642098b1e813302642ca802308120154233846916522a1c61786c70da2316c1328b2a8047026415281fb021a29946218b1f088a008c587846708d22ca4135824711e9008e04c810d14ca310c58f844500460fdc6fc8cab15ba2c12086c0990b6a015400e8173163e0434543850d01fe34a42c48c1d04e62ca45688b2a82e7007404c85b500aa12040828b2b17d216dc34a869317b61b4412e821d165209cc63b410d88d22c3c08687030d3104362da80550da208740e38273154a043404d80eb09ae017c631409980aa2c942c1871502e6299400e8c310a1a026458f4173964a1c542da8c43163e1bac0b9471588322c920b9cb250832026654385830b6a01544ed89df1b1a299400e8c650da21c541588aa504e6043404d80e900be2b2c0b9809900f131962c18c649b1b160c2da8c6519ef1b446a48c8d1549310e2da8483154a310c5928583082a1bac3998d49150d310e2418aa500ae310c5438d4902121c0c34c8d0b161d310e2408b2b0d022c3c22185b50dd6))) (q (ReplayFast.packedGroup 6 0x299400e8b250026323c5734013803a2c940008a6500262be404c82468027004c01c801d164a00045328443193e13442748acb00462b5c6b382151609007611e8ad700262c5c0008a650342110458f801d0dca1cdc6a2401d847a2b5c0008a650342110458f840900262c5c2d58039178e120c5658aa515aa043c0848af90dd62a1a009c00114ca059c21b81a1164900060008b25003a2b2c0098b1700ce2f72009c03900022c940098ad71ace2c144ee803d003a2b2c1418ae7009204ac0d7813513b6277c20d803f154a017c32f8b63150e025404f801900de1a0c3a5869f0d2a1a4c26684cf0d421b446368301060a0c0c0cd812903de12dc6bb843f163e040405480ab070e08b41af403f80020274592401d80720004592801315ae359c58281af00da05bc0df801d09d213443ef401d80720004592801315ae359c582843519c21934596401380022c940868001164a106c025801d00262b9c01f8acb034a01e434a869317b630245e385af1656014404e8aa480a3321414b8af915a20974594403f80262b9c01c8001164a0074036803d02562fd40328b05002a235c01f80950d2a2cb43508ce1087e2c7c0358c850cbe2be45438a4b1ad1004e01c8001164a106c00e8595007a277448485b51596014458f8469087e119c22c8a8707ea2ca425b8589185e092c45e86c70e5e05d40ce86d1060203c40798603154a09cc0f7801280a300740008b2512122b2c2418aa500be0a0201fc58d003a235c16c8d8a8003014458f8259007e2b9c0008b1709062a9403081c712f22be2028c1a1081200e42348467150e2ca411e8ad7117a0674105403f83420fb40288039007e0bb456b403f807e0cc439b85ad034210246ca403f80920684204806d007200fc56b801d17d201e40ce807104170694565812b007a0fac23484650e920592038cb1f00e236c201fc051007e00e2028c1a1081200e4582820b1a222be456b805104462a1c12d821304ed014601c86930da201443258acb165a04ac1098b5713e1088e00c8af2841706842048b050072082c5438223034210240008b170096366412c420b8342102401c822b04160006034800084572c14111cae71a222b5c6bc8276841701b40d085cb08d211320e3c1c716da2caa0e3c001162e16ac0d08409007200f44ee864f160a082c56b81c7159606945e3870f1b2d071e01c803d025616e418e8223132608fa000c1a1081227742198b1f038e2cac2d3800115f2361456b801d1b2a1cdc1988cd9154a0a2c4ae42058cbe2a1a000c1a108662c7c0e38b2b0b4e17242048039054a041410280010c9e19241988b05165a2cbc39b82f1097e18b42e6865b0afa2ca2102c039007a06bc0d28b05159604ac2dc831d002a30e411589931c05071e1328b6d15f206842198b1f0b9200e44ee859f038e2ca471f846d08be301c2aa8406838f04146bc895d15ae09cc00e8252834300e46708264807f168c176403980722c941e68b05007e00e459281c715f2081458b83cd160a103c0d08a651572006c4ed89df0b061074573804908fe0b5434a869302de2f6c36881bb0406087c169830106a60f4c597441d80722c940d08a650b06071c57c8205162e0f34582840f157206ac218801b19762b2c0dd87db12ba011c219828b1b621ce2207c5ad0b4e2b9c595806916d90f3601c864f1649081601c8b251ab200e45928ab9034229940e38af9040a00fe56b803f07b60992102c335009616ac1fb81ab0862006c4ed89df0b0601e434a8693165e2f6c60483d30406270c5e382d309a20b54573831d06a106860e38af900722c9455c8033079a2b5c2c1841d081e2c5c2d5864f160a2cbc23783d30e221c4c38b86ad17b6313c36c848503422b2c0da8cc106ae2b9c1808c6c8343009c09280530342134c3a08c73060202541ab835101120b4c102813f047602940e880c7150d121620e840f00722c943278b05006634e46fc447189d2234a237c039164a16ac01981c715f22f1c5658d391a2e1104087806b163d11865e98ae6881f071c57c8033086e103c58f805d011a314408785c1154a10be2428b2a883b00cc0e38af900722c94204841908562c5c58f840f80ba046404643cd80722c94157cd5907ba09963248b2c84af2cbc12b8b2c838f00e459281c704b32b5c11ec03f0c92193c59683db1609071e0e38aa500722c9455c8027047a0abc59482590e6a2f6c6c08471150d09665328b2504ca096458b426580462b9c59285c904ca0f342e4829718ed0abe532802315ce2c94013825d17b61cd412c8b170b9209946ca85a7055d099620482fe84b310745a9423d80462b9c5928add17b61cd411e8265162d08f60308d32838f071c11e8a65086e110406b423d838e102411e8ad700722c940228d9904b21c521e6ccb51655071e11e8ad700462b9c55c8027038e2ca412e8bdb0e6a00e4592824f04cb16ac20c8d9484b300e4592823d15ae2ae4013825d0d9a0cc42188604838f08f456b8039164a160c23881c7150d094e12e82450dbd093e5e98b16847b032455c823d0042006c5438a6504a62b9c13a824f162e120c2348b1e84a7168c01f89dd04b108f62d1803f13ba08f4532825304b3016c33e8d1f162e170c0f64253847a29940648039164a2b9c13a8c8d0da61a841278b1709062c7c233846916522a1c07a80971add) (q (ReplayFast.packedGroup 6 0x2be401c803b1ace164c56b8b2d095a177466983130e06069412586d115962a1c32f803e80970074582800515ce01240008b0f0046286456b8d67157100ee5958037165217640008b0f0b0e001457385b1003a2c14024801f13b6277c01c8d6715ae00ec59684ad0bba334c18987030e1a0694368867f0512087410f8601040609ec1c086e7061d00ee0028ae7003a2c1401c8037165200045878587009215dc178862b0c5e12ac25e8123033a0d641e98de4807300dc5948001161e161c0028ae70092286455c403796560074582800515ce01240008b0f006e2b5c6b38ab9143232f42c58693165a1b441778b99041a2be201bc00515ce2cac2d8801d160a01240008b0f003e2774011858f15f2286455c8037163e11ac5438795154a33141288113162e242456581b3007608ec10086c7181200e201dc05f05760b04139828f07a208741ba86d702621b946124037800a2b9c0248001161e008c57c85b1003e1c146ad8a87154a097c085803b13e60aea00ec00515ce0004587801f006e007436b8331129100760028ae700022c3c00f8c15003900e65d084cd18f9007600e8ad7000a2b9c0248001161e007c2ee8b2d009615ac2c3821d165200e417a83e31571012e00083e5161d00e6139800515ce083456889ff15f100760008b0f006e00e400e8694807f2b9c595827d1ab900ee0008699161d00e60028ae700022c3c01b801f129100de0008427161d00160008b0f000a2ae401c8a65006e2b5c01f8af9190a2a94022803b160a329c18f403b806e2b5c01d803914ca001455c8bf500d22cd45658709165a04943578142807f00dc56b803f00a200e45328001161e001455c80f9154a331458b84110a46108201bc03f007229944ee804b15f203fc07c8a87154a00dc6a6404b807e00e45328c85131a2a940798a86807f00ec01c8a6500022c3c0028ab9005200fc552804500961c3434e842700e9012e01c806914c900fe028803b007229940008b0f000a2ae40148cc5162e1044025803e80a32c7c01c805300a22c14532800515720004587842302ee352c56b4053963e29940828db1190a2be2028c03914ca2fd4565804700022c3c211803b000a2ae4014803f80ea1a545df8ced084100ee01c8a65000a2ae40d4819f160a2fd4565403980022c3c0028ab90052277469b8ad700722a1c01d8aa5012e1e0c58f80f7007e2be46728b2b00a202ac1258b290d2e10f46bf40518b1e1a94351873f0e0e179c3628b2908121a5a01fcaa5150e2c7c0008b0f048638cc3518707083e1b1201dc039150e000458789dd1a6e2b5c2c7805b0b7a001455c8c8515e22be4595803b163e11145d48b29194a1cfc3858b67062e2cb201dc48100a100e60008b0f13ba34dc56b858f00b62fcc2de89e7076e0c040028ab9005a00fc01c8c8515e20a5408484b11a1e33ac0458b17081206045658053007500fe22289ea80732a9402d8b1f007200fc028cca1162d00fe565804d00022c3c4ee8d3715ae163c2de89e70602001455c83f7081600ee2688752807300b40008b0f13ba34dc56b85bd13ce016c0028ab917ea2c140478b17081634ba009cce5165500162de800113ba001426680130072299402d89e7005e09045f983b709a204ac0d88ad508a60c8c00a8c7103ee08d428c85110a360dd405081d702720bcc0b2403980262c7c0008b0f13ba01b400f842300722b2c023803f15ae359c01d8d79160a018459681a31b62162c0388074807f00140098b1f00722b2c02384cd007e2a945788b2b09022f1458b403f80022c3c211801f01f6014403b4039800a13342de80650072101c58b40398002004c03683f7089200e2009c0050b7a0004587803f14ca004c21c8b1709a2012c5fa8b05198e2fc45964013807e29940008b0f000a13342028b17082216f45d48b2913ba13445fa8065044e2c1401d8013035e2b5c55288bd040900fe00284cd088a090464f84d0800b00146b38ad7007e01ac53284451a4901ae0008b0f00562fd4565804700d21c3434e8427034a01e2034c001161e2cd42ee8b2c807f2c7c0348c9b12ba00fa034cb1f000a01a45328d25087a2c5c20b806a80d32c7c0008b0f000a359c56b858f00562fd45658047084601a45528c8515f20414713406980022c3c58f84230b1e00ac0348af90c0a01c667f869480d30a342174039963e00042394005800a1752009c24f0b7a2ea4594801315f20a340f6401380022c3c208801f0c0a1a545ed8b61090e2b5c0768b2a800b004c5328b0500022c3c4ee840900722c5c21c8069177a2c7c01d8301035e2b5c0388c8515f21a040828a870b7e197c01a8693159606fc3588047000a05f2038c001161e299458f8db10b7e014634a8bbf1b5d00e60098a65160a16f41fb803919362fcc1138225154a2b2c0c781a3037e13a43fa80d30f9d00e60098a65009610240008b0f13ba01440308af100762cac56b85af00720fe2028caa5002629942048b0500022c3c00f848716560a3457c80f90b7e1a543498bbf181203544e1401380b600bc5f98013193e04ac56a8445087a005406c8b1f007f01ac58b401380b62fcc2de89e7076e277469b8ad7005e0004587832d059a00540098409088a10f458f8b1709062a94642809b15f21a0454340398e2200765df869880270004587824f07ee103423840018002) (ReplayFast.packedGroup 6 0x153c62c407d979a00541f984c280f318945c7407789ca171417f407587362d5405883cb017e2dea038c3bf0a6d01be0c9863d170901b616383490ec1012e1f5804b0c2211d428a85e307d22fea035c55100d314d45e740658c7a13a202dc3bb0a6d01560678053819a2232028c6630545013e4c981f8809714ec4d58b6b026a1d5c4f78ce680930cf419f833b0ff900de1bf896313c500ae0158036808f195416986150c5a2c0a022c67b164100fe1da83930a8205b201dc369172900e608489fc806f02042c78d2c806b0c9c32e403190021f9415387ee804b126409040238a72312a00fc39706e1007629489b880270e543ec400b8a821982002c207132100060028b2500022c3c21280050002004c012844f0026002c000800508960092005c01d15f20014592840f00022c3c0098a65003e0014592800b0da61b5c5df833118f2193c2808b05007201e2005c005164a004c5328649165a007457c8023154a044c0318031006a2a1c037819d035e06940d58b0515962ae401c82f1197604ac57382b1043e09cc18080e901d62f9c00581ef09b605a44a58630806b007457c801314ca0014592869b18f634ac573403180022c3c0028e191649008e0028b2500022c3c0098a650c922cb40118c79095638640098a65000a2c940008b0f008a22e455c8cbf1a022a1c0ce81af034a00d458282711595008e0098a65000a2c940008b0f008a22e455c8649165a007457c870d0d3a0a2465f8d01150e06bc0d28035160a2b2c59783db19760f4c56b8b7915cd00760098a6500022c3c00f801d000a22ec592401d800a2c940008b0f196e2cac0118ae70026299400e8b290c9e2c140188045008e2a94565831d1b3900c60028b250c922cb43278b05002629940008b0f11722ae40188ad70b420bb2018c01f048a065428088ae803b00140008013004a112c0118ae7161e299400f8b25128e0a5c5528605003a1a52011c001161e004c5328005164a16044ee804900461d0c56b8b2b00622c5c45c864915722cb410985a1006e25445948b2f1b66098412a8669064d00de0098a6500022c3c0028b2500921ccc39b86d1066232346808c1b04922a92018c013000a00044fa802480270014592801315f200c45738023055e2b5a018c01315f200145928001161e277402d80370b4a00c401d8b2903fa2b5c68f85a104c900ee0028b25004a00dc2d58b170876169c5958005164a192412b403780022c3c0028b25006e16046814037800a2c940008b0f005200ac55c8ad71af22cb401b8d90802700045878005164a160401d8b1f0026173469e88790e6a00a40158a87177e2ae456b825b07c2084c2568b2c8027001459285ad0b4e004c573403b804a00145928001161e046421d8b170c9e19245828b2d165e0f4c1ee82c115ae08ec6b18328806f0f7459680050c922c92012c005164a0004587802514ca007c00e803715f21b4c34a802514ca00045878005164a160417386490c9e2c5c5968b05165e103c1e980391a0228640ce81a515722b2c1788cbb06a62b9c180821e807301240238ae719762b2a01bc7350d2a0004587802514ca007c0028b25196e18145958aa51b260b9c58b4025804a2be40188005164a00e46fc8d391ab100960028b25006e2b9c0008b0f19ca28a45958a87004a2322018c005164a0004587802d005e00c45438ab915ae12bc6f5403988c200de01b8ad700022c3c0028b2500722ca450e8af900762c5c01f8b1f00962a942868581191a01542d686d70dca0fe43698bbf09de0f9a025c039165200dc56b8a1d15f200ec58b803f163e00c466d403f800a2c942d68001161e160420a873310f233dc543403b806e2b5c01c8b29143a2be40188005164a16b40008b0f007e2a9401d8cdb150e21e458f403f80022c3c0028b250b021ea40278b1f0e8605ca01cc03715ae001459285ad00022c3c2c085cd0e6a2efc26a8a8700722c5c01dc005164a00045878c0f04c604540848b1f15f21ea4552403980022c3c0028b250b5a16042e68735177e135454387330da2180c6a48cf7154a2be406781150f1100de0028b250b5a00045878cb900022c3c0158005164a00765df8cfc800b0014573801d14ca00dc56b802315f200e455c802f007606dc3948aa5007e137c679805d01ad00fe0028ae7006e2b5c0118af9003a299401c8ab9005e00ec0db8729154a111421e80d6807700e455c803715ae329c00e8a65000a2b9c0008b0f160a00ec21e8b170e6201f4565403b800a2b9c58280391572329c00e8a65193e0c1c5654039806e2b5c6538001161e00e46978b0480730014573803715ae008c57c8ca7003a29940008b0f1a861c0c60485d5088a10f458f8b1709062e8455284cd09a2120402b810f036a2cac68b8a3101ca065c149800b063207bc4c04037803a299401b8783163d00de6b085b7165600745328d0d09022c5a00ec001161e109c0028ae700022c3c01b801d157200e46c38ad6807301242c78a18803b00dc00e8b05000a2b9c6b38ad7193a00e45488b288073008c57c8001161e163c024801f13ba2cb425685dd19a60c4c381870d033a069411d824b0da21a741448acb150e2fa4101812b006a03c4169816302d20aec0eb81d904e60a4414384c104360dd42508301025900de00e8b05000a2b9c0248001161e00dc59485870096))))) (q (q (q (ReplayFast.packedGroup 6 0x1dc0718231078e222c1d18191110e01b43e540e3848e14ac0b686fc81c3228c22388a8800b091c249852b13721c9435c8b5110de028c1278077026a156c11781cb072a33e403d80c901c603840028267054a0a4c5fe81070cf5093e123837d0a5626e439686ff046237fc51f8902848f2d5c11ec4fb10cd041e39686ff0e4e1aa41ca83c9020e0cd405189c8844b2e3c311861d04b9063627d882d1bb6211a09ec541187903b64b38d888157140c432407781561e94055823d027a0de40c6824700ee1c9439686b90dfe324407682250682383c5cd875e80ef01dc0558b57199e08f41238547093e157424682410f660e7429e8a2107d62a842fa861b169a155435a8254831b0634123823d015601dc12087b2848f02ac5ab8774831b08f424f853d073a2d5c0c6423d81561be20f3c4fb0ee504f63ce80ab80ee02ac12382510a5626e439286b904b6330a055c24701562d5c12b85470926096429589b90e461c945ae87190d7204f412780cd143e079c11e891e84b3151c249885b1052149c06689b90436079c39183ab02de155438c821310a5095e12380ab0aae124c2a382510a560e0c4dc87230e4a1c6435c86e30ea204f464881d51016028c5c5818512660e745c785f50c2233e40648213123e0b1419d82df03f62552128cb570156217a11ec16f0479091e0558918847b155410940ab892602aa118c2ab1ae502ae03b8b57046202ac295823d048e26e412c8724848f14ac4dc87250d7204f4123423d8a56040c43940ab81560de41a08257047a1bd437b8b5d0dc6141c0a282510f6a2e3c5128b9b0c2204d4170882684bf186c12ec96b046d08f61bc8341047a095e707882e847b1bd45ae84fb028a20b2055c825074e2ddc066897b0a1e14a429386c310a22134346849f01560fdc2aa86b509c508c6118852b13721c9435c823d04ae01da12dc135144908f6118825b0a5626e439686ff01da1c9435c813d192208f40c287230e32151c2ab8cf90192084c491425b846214ac4dc87250d721cb437f87230e32151c1be855719f203246be825b030a084c48a425b9bfe244c50387fa842718f44d3821309d1096635c82579b062892118c259093e2d5c118839d0a7a06360c686b51891063667c8557093e072c292809f00de0f046318981031a1824303807a8463156c5ab825900de127c12b854704b619ec67c80c904622ff410988aa84b71c7434686ff0e4e03b400e885684b3095c5ab88670a4e26e439686ff01da37fc466425796ae213a12ac3fb0af1090651084b3144908f66ff8802842717e41fb848a80ef08f4119823d0f562d5c11e8ccf00ee15241d3855d0e5a1bfc576824080ef08f403b85030ef501de11e82130f4e127c03b42138ab6127410942418a061e6a11ec493047a2d5c12a82410a92095c295855d0e461c945ae86b904b21b3c2818809143e2e6c48e4259848215245ab823d04aa095c295855d0e462d740668a1f03ce24440b7855516e9095e281885884ab2d5c120824b074e140c425897b16be2bb2120c24104a7140c44f4251906220946f48bbb003908f6249823c849714ac081423d96ae090411e824b1251093e44d888f027a20a2125c24b0a56149c433424b96ee156c1ce824b0bea26e439286b910de028c6fd8d7712a9092e41684f910550926294852b10c1091e5bb887a848b030c0eb424389ce138c0c48cd080ef33e40c2855700ee3122120c55b093a124c6aa82139bfe084a11fc493047b156c022c49d008908ce28187a0846337fc1a98049160d08ae392872d0dfe05f2113c033007a06ea0ebc1d7016a005203dc22f00f508963cf87990ef2088e1d38aec843f18d410e82d10466362210ec56f0ae615c41688c0a843715245e8421380920d4c57f420d80aa2a72024c2130092083210ac4fb11b1084e024834506821fea106c80106862442105cc3f1236184c48b4205867e231a101c5131a81080627d87a283fb13ec3be41f989f6141c3b541f78be617b42bc41d783ae00520f7c5290a4e1ec2027c3bd009d07b62ef896683b30fc460641d7846233520d1c1890345071e0c484e500ba06ea0d8c36b140608c20d5c557077a07dc0fa818d132506a627d889a834b332c56d41a3830600520d0c4fb1145067e00a8dbd1be9065e1fe84e4832b13ec3b5419392d60a6a080c54502020acc11785450c8906461a2898b1411063e1558a82830317c42f5857882fb0dfc16d8e0e82f30c9430585c682ef00cc0e041758bc626fa0b9c5350ced05b637689b882d313ec4a041678566309a0b2cd5f137105764dc815d143d050e35c8b5a8273373c6ed41318a921a446ed412d8266005203ac53900e904ae31b8c6a82531d144ca412387620e3c1178c831585040e195899901ea040c5ea4115873a14da089c6f50e9e0f14087c64d1bbd04361d382a7188e2fda085c0eb154d042629886b70e9e35ac4ba40d79b12035a080c3931bb103ee1be81790a96259207bc4a50c1d03561d9855701aa3332079c49f07d618fc224815702960ff400a80b908ae2fea076c379147d03a60c48bab018302cc060801481cb0cdc01b40db82e2054c6ab40d783222e1206ac65f03e902fe2aa803e81630dfc51f40ab8a8e1222054c0db18bd02762ac803e813304d46a940978a6619da04ac49b1855023e0b88c98811714d45c385628103) (q (ReplayFast.packedGroup 6 0x170427141f7832e100a05cc0b903ed04f624f81d70aaa08dc12e86350c3604f2104c6251441081e0448499023907de23c847b07e6115c00a413d9442090a07bc13d0bd217bc12e8d890c3a03da09ec54118ba257c09e86230bfa08da0ecc49f0a82131400c825e83af18840ec41d58baa2c020d9cc95066506c61b782cb0531055603f8014829305240aa8014835f25ac6f940e9867a03a2067c0cf019a1f2a0d6c207002906ae1c5866e834b06941ff41a79692109c53941a59b6a065a0cfcb4714d1065e2e08bd30539064e22785bb0891063609284ea83030cd46e041678bfa0a6a0a1c2350285058e37a810905f1052e6ba82931bcd050e1db8c228277036406e801481c70df409d80e31c1e1adc0d38b9c82772d441be80e3035a383a09bc4fb128504c60b78678825315140ed41238a0e207a029c50700a503ee28387f681db140c28387cc81d30eac07d40e38a5632ca062c4930f55030e0c180e880ef0de403b40578002237201cc057007102d61be8a0e813f0e9c4b24073874a0e9c4464005872a0012030c3a5054e0be2029c4fb0fd100d607f8a58801f23cc0ea40058ea20012000c0010f1900166dd8142800300140008da5001d005e61a8545002d006629d83f10985003e0028001001e375a00bc0350301003e00b800501d60ecc2ab81cb067200041c7800f17f219b431c85db043e0ecc0e5838f07ae26940944017800a0004666824e801f2f0c1504001800a000400780170b520acc117838f00322e9c0308c2903fe03b45114019800200140078017052e059c2d483b1045e0e3c2aa8663173e091c05a81a309ce1484071834b065d005e25a856907620acc1c78017069608843b082cf059a09145c9401785660ec42b484b50b8608bc00c81f7094a08a45de8189002d00661598569096a059c1d8822f071e2ec413480c3016a068c1148bbd0422004400b85210439005e2aa866309d9003e0028001056608bc1c7801916b22d5c00785210a2e073400b84770bc6030c1348a2f02c628d4264823a801f001400082b3003215544d3863d0bfa2d641d8838f158606945ab8dff060219d411784cd00f62fbc0078311027625ac0fb8409173e07fc51782e5185228841fe886913721c943a8864100a6314c09b8ab480331554002800107620acc117838f1586006404f81cf0a4207344e584770536030c33180150d0e253407c898900e6017c276409f871e0acc1d88ac3003208bc04f897112de1cf42f9819304cd027e1aa8ac2803308bc0e581ab018626141aa400f95860acc117838f062a048c188813b09d2364c5d34001800a027c2d480eb041a00041c78555076a19d45ab800f07aa031443489b90e461c945ae86b90262052c21d8018829706ec09a818c826306240c181b503ae030c52240c5893e28940ab814b0366065c0eb400f87a6085451281570296067c00781d6813f00141c7809f018a03ac19c8a130396155c1d989a504ca06c44c283d4818b00146668001091a19d45008208813f000400283cf091a031407581cb0aae260404f8a150475031666680c5026101960c5806480a71edc3f18da70fb90066041808709ca129c0eb4001800a014c0758557076616a44fb89a503ea37fc4a78de107a6124c52f8aff15022b7c00c84cd035e1a7c3238b1309c20002138c5911485014e2498005199a03141c78a9d04e228b45778131075e25f456f827500a509c61e98aff0c9e19343238b1b163a324c00040c596ae0312098c507026109be2aa89a684c711342248595182d09862ca8c74841b156c24e8005041a03ac1d9855704c2098c68e4265876616a46ff835507a908362ad849d000a099404885a909260832132c2630ab6127451640c58a5603144104263800a156c1e985d5093a124c57f864f163509864fc85a90121096e019802f0985096602c805d1b710636434818d03a628141ad897b17b1095e5e98d47065d09565518af701f2298a128c7c309fa219a127c055154d091e159822f071e36fc5d8423b8fc213f446c42258d821ae43a8874c82631f4c09887c6841322fc098887c83ff09b42ce826681c718341ba4077870a0e0c4304041886210945354005800a1e94020807703fe300407141ff800a061627d8930809f155c0c2804e8083089400280410f49011629e8cc88083156c1048d550cf6001403b8b8f0c4603b402081ff00890106164814101d60102022cd55000a156c075804513a508262ad867b00ee01e40028bb283ff12544964045819a033c4444005849e01140ee8005008a093c03b89e1048e18ec1178395047615ec10485f304d2094413780b515b210244f082d3099a0a4414688ad15d20ff458c8ba10e222f6c0ff4251872a2dfa127c045044b01dc2ad82250cf5091e2ad87ab13b108fe0ac8a24808b08fc2ad800500ee091c1b6824f02b228943d58044849f001437c42479aaa0b242ad867b0bea2e3c515862301da03ac3d381410083075c10380c307de021c020423f800a091c5fc823e848f001403b855b0cf617d451581f8847f0d5c2318b0681db198c07641078c4e0762081c49f09c6019c62c4005800a01dc03c80e3893e12ac03b82d30476156c33d823f14420fac58888370c7e0bd456c40e1855622fa002c0e3000a091c295810300ee26e43928751044a0382071c2470a56040c002887106fa) (ReplayFast.packedGroup 6 0xa405381fc8247124c066821a823313ec48f410f858e061c06c8148820f00ac5b4821481b3073c0a1404f8056085410b817f016e013a015c02b05a6000c05c81a7005502e61df89ad072a0ad405e80b906e601ea05cc395045e0ad405e80a1017209b40ff8107002902be0c9844f0ba2164c2c88474814308d406c8457015e0282083c0dd036100ae169800304760efc01584f111ba0a1424f85fb020e0e7a015c2d3000608ec2ad8217093e03dc05b81070cf6083c5f0838d093e041c1df84ab05a610240878a2107d6187c4b58a230c72263c4e7802b138d03b62aa84e709c626f40b783f708a20b72071c19f168e20ec3ea40d78eda1fac38d87c2819f0e1c29581d2817f127c0e5853b137a115406b40b9856a08bc1ca8e3a816f127c0b040b5853e1572029c0cf06150086294852b0f89000e27888dd0006008405f80fb00a60d342fb80b7016a0d341d68549107a13ec4a18503026224ea05bc2c902a2375405680b71746068c03f81b880a7000c05f80211a0e03ec2aa803f00020d342ad80b9093e14ec0ac823f098a041c0298bc9018a12742ba84550972173c50b864f146d02e643480b909f61ebc38d88f6817304e43ba4021800602fc07180fb176e008415c80bd06e6034c0768555023215241d681eb04a202e410e40ed8aaa03b408cc49f0a7607b4029c49f0aaa041c6c4820d144500860298555007e008429d849f01a614a41d6854903d61b040d5824480a7155401f812280430884029886901a60e241168653075a15240e2838d03d61b043618b5d0d721a1436e82c304a215fc50280b918d20d1c010892281c7000c07d821f0aaa038c1da838d0002156c07580d31312285410c810f018a274a087ca2505d22882071c0e301db155401f813681c714a41d680d30436124c0fc40bf8006087c05f80ed01c5042632f81be81db068405ac3b5172e378c0ac81190169038e6838555007e038c0768079018a151c0d0855d0e4a127c29d81ab105d03b611f81a081c70004065c78101da221205fc003043e032c5db80bf0211032e06580e302131f44454882f13f6228c1208505113d03b638d883081c7000413240cb82be068205cc38b044902d62aa82c9093e14ec0ac8bc9038e01f405c81cf061902960ac89d680431d445b589750b0a194c01083ad038a08b405281090d0a179413f8601024d01e6294852b106100a627d8880803f14a42938942800f14a429388a48007000c07d801f000e15241d68029126a21ac29580e306fa01e4087894480f3038c40d837d0a9213ec2818941127a05645638089124a0cf46e2809e805303ec0038003003e00a405a80cb06fa14ac1d68bf701a61b045ae8bd50d72123c5a88135022601e4068ca25127d01e607184fb00f1032e1d6886d06fe265c08940b59272217c27d89310a0609044964029800e03ec001801f0052010c07184fb0a0601e40228209102501e640b8bf716ba01b437a8d7d1245010e28384fb0f86011443340298a0e13ec40780451261001e10f88a7043e03ec001801f0ab6001c33d889d074a20bc4548bf9112e0cf46be80b517121bdc30888a30d72127c50281351959009e09a863e800f087c07d8003003e09ec0038079113a0e943e888a3141a20ba003c007113a009c10480ec804f1f440c888a2800f2eb444e4003843e03ec12688dd00021e1c2ad800313ca011400380010f0e0af407580d31529001e000877f113a220c451882f0a4e1aea001c21f01f6093446e80010f0e0af40018151072e074446e82c90ab6150c0ad81e3016603040d1817b0cf6001c29f8a2508d2031459e40078ab619ec5668abb0086067446e8001000e123401387a70282020c1fe844d04c21122003c12501460eb40658b3d03de11a410d8b3b01a200a4003813e82f7000402286f9004f15244d78b5d0dea0614549801b89f623da001c21f01f609340a8839703a22374164819d00021e1c15e855b0a86056c0f180b30182068c021827b0cf62aec566812502f61acc3568003027e12ac014801b004e2cec5338b31010635da13dc0450341093646e80010f0e0af42ad89e50aaa093413e827b09f6219c3d7824b126109f64e58a2b142a082422d80c515dd09ee46e80010f0e228c3e8889d03230644417424d91ba00043c3855b13ca2eac051824d04f6141c3b6427b875a1b6a126c55b11ba00043c389e51756028c15e87d1113a220c1a2824d15d6178c50540fb81f6240213ac6b9009900960448024826335440448135026206fa0c6c135134503ee13a80fa821f044c27d8b5d169e07ac02686b90d7a1bdc3ac810f1b810136026818d03a509d6278850309f62374485823f120d09961da867504c904661e981190381087e10f827484ef140c43142758a0e1f82134c53b0d721d4450283df16d625d409a80a30c22178c630847a82eb0f7c4ba80a302e9099e4ac87ea84cb0e3450d425f89e224aa06ac54319de03540f0425d8ea21ae41c583df140a196405181350bc611f2127c5070ffd035e1f983f101ad083610685fe848f13c43fa42458a0e1f0a11bc499009508864a184fd103d087e2788d5511b908762838816842f13c446e4127824e085a0d3c4f100ad01f629d807c825b02140db812c83370d8c678400d801a00240cd4041843a01040d3421d883e10ac2168a6c842329cc20c8a6e841b))) (q (ReplayFast.packedGroup 6 0xee576803a805300a402680ab11e21c6c3d240ab90be0136014804d016e092c3c8801b049604343cb879d09f61ebc53e80ab0f6502de10f88830e361dfa026c04d10860dec3ba40ab827a085a052cbf70d7e37a2014c0b7015600a410a885f120a13c429589350196029449640b78052085405084f1126a02dc281892c8157087c44e8029842a02ac01480cf01a2238c29584f111f6032c05288f481a30854055802909e2140c06880cb021a2432068c10d120d033e424810d1085032e044849901e5010e0e780428053085401480a109e223ec05b80a38a0623d2014c0d10156085402780a309e2032c4a282370051032e1df853b0ab6127c2aa8b9b0cf6077433685fb1b120fc400c84c1026a184406789ab0d721bdc0654029927a14ac2a480291289028e1be852b074e04f4390808909320d0460f811f01460a940c68a40805308ac01440d181420854278886b04ee02de04483eb0932289422483fd179902ae10a821f01562ebc4178073134604d427888a7144a094a055c215043e20bc05588a9046e094a055c4f1027a229a052c3ad01a6123c10d404f8036230a026c21f105d01160b581cd0975010e29d852508ae01f201dc8e500370b4c001804d009e006c0214029891e157200dc03b00520f0c2ad867b0036127c0158159015632b201dc02b0036011401d4029809a00ac02780291ba22272026c01b005613dc41e801b05a600ac27b80a501a201345638349016e3044255819d01ba048c09340dd89e2251205bc843029230441d3854905a600ac0ac84ab033a266c30880b70cae048c092874e816f13c447e404d81a20294169802b003613dc255819d01ee304402680dd0dea1bdc5ae86b9016e23344ad886a816f049c49380e91289013606882d30056006c27b80f718220e9c05284ab033a052447f80b7169e048c02684f1108101361d38549009a044a07bc0a50056006c01dc02902b214f41cc8625007628aa06ec83d1afa233201dc3bf098e131416b859b0a321484250898705fa25ac33881790076028438080dd13210346052802b003600a427b8dd10a920344563824901ee1574083825f0232123402540f7803600ac0148dd109ee0344563834911e209243928751127231bc308825d10bd0346052802b003600a427b8dd10a92046429580d101ee1574083848d0096097a08cc4f110b9034601580291ba2006c052897304bd0296169802b003613dc0ac84ab033a01140528119182222c40688123024e140c5128862824f14a41d3854902c604960268b9c824700ac0ac86b90d7a1bdc3ac8c211bbe0cd409840d18a06034208cc2d30056006c01484f71ba20114124849f0a920564255819d11e224e41c481190e9e1d5c5ae868f1242217c1d581e9009b2d7402681ea82330494637410789e224da07bc72316ba24844ad8934819721b46be8926816f2d7437a8c11022621146be88ee8157189c30f8555035d006e015801b02a2354c01440798a52149c47c404389e2229a00dc01b09f613c407b89408037006c0bf823d008621a405b802b00da1be46e881371ba60e1c2a482d3005606741d5818502c62d740f481eb147e13ec13a86f6808703c40834029805600a403c83990156010c0ac8c011456189418482fb130e0bf46458369098e27a401989731375010e37c802b00f237c4015802900f20e64055817f016e010c27d88f70a56064a05bc4f102d102ae163834902b501e603c815f015501e603c802b0156056427888dd016e140c51287ac816f00ac0558159016e01e427888dd02460d344cd8611009e032c08c8549199e31bc3ab86ed0aba140c0158159024e28943b84127891a012c0624123944a08ca08cc02b0a06049a065c02b015601e4278850311ba08fc3c740ab8df201e6083815f0056041c0ac80b7023201e4065834d1336184427888dd024600ac38d823f0155048e294813e819700ac0ac821713ae09240a14079823200ac0838159016e013c091834d1336184403c80cb027f31bc0b6875682471c6c41441198056041c0ac80b7023204fc1a6816102460526294852b1089048e091815d11dd048e09189b9075605ec392413f8056092427888dd13ae04fa08cc107016e013c015807910fe208c442834d02921c944dc4107820e05fc08c8161032221a427d819382461c6c1d58854832321a40ae84fb11d905860158161005104660bf8869016e06440ae8118832324bc036802a82ff013c0d0417b8ea220fc0bd8b6a82931d440a4817b8c2209720b0c34d071a0b1c0adc10f047105265b58c6f1045049e11f877a816f02dc083cd07005502de014802b020e085c37c8159093e02dc11f808d0aaa071a083cc11024e0e9c1258107133904e637a8b5d0289049e1e1804f00561ddc10b81a102b2127c4eb8875024d04c6308899a820f0ab44194029842e03dc0158d07042e00ac0838349069a0cd40148549026205640dd816f0272052411f82328293092409f814382ba1c6c429413f82ba23a209ccc11013d04c6014802b020e0d241a6833510d204c408c83ab02460802098c8690a923044610809f0dee05bc35c81bb026a2d445bb81e68053085c0158107069a0cd402780790a0600a4098823f113104c6015804f020e0cd41a680790052056410b849f0eee049e1e486f70ea2032c6ef81258c2232b2014cc670352) (q (ReplayFast.packedGroup 6 0xde403c80070446013437b86b909f6008406987f710361f0c2958cc3026a0762010c079102d00760008def000d005e001800100f2203a000c001002e2d5c00f801d0fa20de4013401d8002001c00b834116ae007c5d580b31bda0de43af8549013e05bc27d876b029a13c446e87690aaa25da00bc00116ae005a000c00f0682007401482170002007c01084fb0f7d00a62788057003e065200ec00f06820de400e82170002007c01087b5004f03340264021803e14ac12580a70f91007666784f111ba015c24f801f0ebe1d7411186f70d72009c3b4400f8006085c000801f101d001e283800716ae00740078021005213c400380bd070a14a4001855b0c2a37a43788061068203943aa875907420d7435586ff05be0f240fd82a504d619ec2f985ed073e1f3c09588048053000c01887bc804301e400ec1a7000d003e00380c5103d001e00780bb0a52001c00b809912c1005e00f8003101d003e05d8529003e000c2ad84f10c2a37a446e87590dfe003c1a080e507922a3c3f282ad0ec9003e05d8de90eae1bb400f8003003a1d9a003c01f0006156c010800f0f7a13c43e280070f8218541a089a90c7a00dc3dd400f802e09cc00f8021000601dc2ad803b135218cc01f802901e200c430a8de906822bd45c187550eae0d74355868b0d1e0b7c3288957001d00a601f855b000600ec4d4801f00420b4c631832100520b4c27886150682258402388dd160604d424f853b19e900a601487e6807f005c2ad8003007626a4319801f004201dc40887ed0682029c3b784f101be20740f983b902de1ba4403403b8006007c05d803114fa02ba018c52d101613c4281880d04822022014ca3d0ecd005e00f8003002e1ef43dc80730f89005e014800300ee007c278803b007e194c0e1801f1bd21d3c3ac86ff0062005c3f340319afa00c45c1403f8a5a000c01f8af5074a091c03787f2807f202c037880c807713c400f800310221fb405b87f9103a0e9415389a30a0604d451288148053000c00f80ab000d005e3f880891001001e03e87bc8007000c0038079005202e41278507000e01e45db80291ae2005a014c00700060adc6f3800700f200a428380c28053001c5db80790a0e005e278881b103e1f0c2968503102e09044094007834e013c00180070076141c0d38017000e007c27888dd0052028401f801f0c2a099a01fc01f0e361fb200bc007000600ec003801709e6237401480530f65005e0d3801f0ed9001e2838003076a001c01f8675013a0acc11780170201027601f8007003e04a4599403f834e007c40f87d10a5215246f487570dda02d2003c1a701ae069c00f40038a0e000c04e8003000e00fc2aa80791665001e001867506da001c05140038a0e000a029c52f0ee9000e10f80530fee032402980030ffe02943e840c9903e014e02980c580f2069a029c21f00a502ee00f881e80a7007c05780bb075a207c29480c501561f0c5db829f00a6086a062c01f0187006c3ff40ab815e02ac05dc01f0fed02de27d8818815f007c3e840ab803e2fdc519881e8147014c08540a180421d740b287c4811308b41d4401782ce005a013c027198501f63da8a7d0f8901362a483a7009901ce1d2806195da2dcc6f4404d86822f2a021c04300f9012e1a4810e802f0e6c00b403b829633e2014c39101a9000e1698002802f072400b401f800e13c446e8029009a140c039852b042a007c00d8b9b009609045108a2511ce23bc3088135070600ea025c15d11d500a60268549000e140c03080730a56085429d801f0f261e3c02583eb091a157439286b90ea200a2003c007042a14ec00f84f10111018610a8061003e028a044c1db11f50136026801f811201e40398215003e1c6c3d98241042d022603c8073042a001c38d853b03b61e2a03cc21500c2007a039c215000e077c41e4061811212641f580ae80770cec16286f3143d00a60ba81aa803f140c46a401982120702003c01f000e00a42a181c9043e085c2aa87a50076054c512849f142a031400c8455113a03346c480ec8077001c00f80610f4a00ec62a89b880c3007c014821701b6061201dc723003e087c10b806100762d742ad889d143e2a3c490403b80c2085c00f8029043e030c2aa87230e322d742498547113a033450f82131241007e00f807300f20e9c09c803a80f3007c0264073803e001c3c8401f803e0dec030c0290a86006c0308153042e155406d81711362289424f853f03c630ec1b082430ce1018600386f8804b36a444a401f800e00a410f801b0efe0ab400f889309f60d0427883c911ba1bdc3a88de9114a140c0a98a251141007e10f802909f613c446e80db1145001e014851d030a00a41b8836506ee354c0a3814f1bde02ec28e8543043e001c2a483a7003e01e405080c9027607ac10d8b5d091a1bd41e382a5004a048403f8dcb01dd007e1b8836506ee354c0a3814f1bde02ec28e83a70a92007c29480a1019204ec0f586c116ba1d4437a865700c2242c30c80fa803f0e9c2a48073003e028406481eb16ba1bd4030890e814333540558015091a01fc5f282a5023501ce050813b002a02ac03f848d02360a9400f8cfa800f087c014851d1bde001c6a98147029e02ec05b8baf1152006c45188930c3201cc50840b7843e04ec103889f09f2228a055ccd502aa0472026c21f1105) (ReplayFast.packedGroup 6 0x3fc5454097814202d452d40938126293c05a8a5280e701ec011802d00ce0a940788b8d016e02ec03980ac80cf019c152809908ce09aa033c2a505ae28d42338d3f016d002604b802d0012028c03380f90181028e0518009195e02e2060c067015603fc53c40a3812e008c15280990cce02da033c0c101ea29440518a4e8013025c016801b004602dc29982a508ee07dc0d280670a9e2b3c08180091af2136422d826b0131025e00d8533054a00b423b807b01e2025c03184011772153c5ef40c1948e028c524409780f603c45c685d5011d00b6078809700f630a4031802d017f11a4037c5d5017100b604b807b01e200b461480630baa01ba016c02d1375025e00d8023010203c404b86a7054a02dc11780bd877e27a204bc09700f602ee066887c813b29740518a5a812f2934082809700fa02ac0508aab155e31fc558409788d2024e03e80a10baa2ab2011c09d00360a9404982a5003636ac00d809700460044152801b07620f645cb862d017601ec07882a514c6095407f89c118522a12011c01100460a9400d83b107b22e5c07880bd017e18b4531825501fe2b9454240bf812e006a05ec01b0762025c05dc2a500360f645cb802880470a9400d83b107b22e5c0ef8c33003e35943168023002200a4531846900fa2c32054c235045e031a03dc07b015202de07088ce815301ec04ec09d117e0aa4458409d80360a946d5409991620ab44674085817200f40bb407b877a07c400fc01f11b901de24b801a800b1b045ae80050dea060202bc56d13d1001e1db800680a718444b4802880230044028c1730035004600d81b5036e009c0088ce3010a02a44dd4011802221f2015c29d0cd627a2008c01b00220c6a012c5510035004600d803f0aa201442338027004a337c00d81b51a322374008853508d21164268802b0b2e12a403b852506ce2552015c0270036009402885350aca06d466f88dd09a21164234803319d6336c233802b07e2014c2928d2106ce255403b405387e2198c46e852100a60d24332805705ae0bac171897f00f609e445b883501d222d202bc077072a2552029ca3506a201dc2f0805680a3014401385d480a300940138cdf01710096013801b0a9e06d401d80b71b460094019846719b600fc23484591a3233ac02e825909d2165c03b809912aa014c04e836500a101de1608a7b1161009601f80270baa02e46548bd300ba334426681e5066a2e3403b8025017502e605c8b1501462c2a05dc09d04f201543c240b9814e02d458440b78a26080c6a38d4e815b2a6c0518a9880d714cc702403b8a9e01ac691804c8057006c01581b70a720f2c1b18b6f022e02b4035803a815306dc0da801b010a154c0fa83bd1426338a042c55303ea0da46718085022202a40358132806300c4564407d884e01f205ac42500f902ce248807c815f13fc03e40ab883601f2053c41900f90296209807c8147103403e40a1886201f204fc42b00f9022e4a9808a810303c401540358b2a00d2012c555004901e6035863e801314cc2a78081093e25a42e284c30806002403c409d807e0afa021c49f020631640c18042813314d4135859708f5025629a8c4a808301f42ea804080c301843eb406f80de01f2047c0e300f9022e5da80028113142403e4007935a001a03fcddd003501f600d8551011501e65b28c5708aa12e203bc19d152e2a6454f81b700022a32039c197195100ee03f803a800312bc000406f80de10b4215841314e101be108843108362d2a035c5131a6101861a2820480af0eec5f1405386c22712027c54f1b9900fe01f801a801737245b2800a809b080c625404b8a6a006a01bc037113d011e1be83a7013e07a419a86c11472070201fc5511b9900ee0da812c806b110c01983f480031094377871f000100c62698b1480030004285402b8a722dc400140258c72275200ec03514fd005629a8094801f00046e388de8007007c46e8d55003e2374047801f11ba006c29c8c4b0006003c00a802706a21754316872a802b09bc46580648007007c46e801b002a000c007854f0a72312c5ab802b011603ac1df80310416007401d8c410c5a1cac19a83c90dea1bdc5ae8751007e011c0128890808f04e41e4403f8c2a185c0a288a48063003c00d801f11ba153c29c800301d60efc04580150c5a312c018803b998a22cc6228da0806f13fc451402b803e237400d854f002a022c27f87ae804f01ac00d40218a9e01a200ec0270039000e00f88dd029e00840018189037e00ac1a8403194c610c4591402b803e237400d814f0042000c0c4800f0a9e01a400a862d16ae0eec31e84e9058200ac5e981b280571e1c0148af6801f003c00d401582a6053c0dd8ce90166068a001c5430182005400181e08053009c46d86151181009e3098617118900860a381830375007e00d855109ea022a00dc00111bd005e2a5899e801f19cc5d58ba50b6630d42cc8545039215442b3862f08ba301a000c001003603140154007872a0d2406c804b058e2ce40c381ac80030004461400386ca3352000c00700020854001850700f213c440d85590396127c50a81d708aa115c6c480bf12da325c28a85c117d9000e283821500020b4c001800f0682069c00f801709e223740378353144d00763d782ad11ed005e3b682ad0fd50006283800100f2005c278801d0fa2)))) (q (q (ReplayFast.packedGroup 5 0x1a400d404f99ba006a026cc4d003501262a7801a808b14cc00d40418aca006a01ec561003500e62af801a805b373400d402b9626027c58a400b814a029c58d400380362fe4005818b0a9e158402780030022095c6438db91a9e00bc036851f008a02fc0454003809e2fe40058561031606fc1a4834b0baa000c5cd802b0376153c6a7808f0a3e089c022402b831606ec0df83490696013c0018b9b0d923344137400b97f201940c5800b0022095a005c18b17a618f4197834b033601340dd8041007a2e6c005867a8053341c00140238ec606ea010cc3700350076339801a803302243f04015814e2972009cc050e8d002600980090f19004e00a801a801b116425b40098036003400480991b862382006c07b0fc2006c05b81cb001202641178075107a14bc00988c28013002403b801b0042026400c83bf022a08bc00680f1054a27a43438d09099600cc4f6802300a601ac0068049069e18b400e8b448047006404c822f054a00341df80f100ae28c42a8819917fd006600680f1004227dc67c8055001a0d5c030801915510086006806106ae01f200cc00d00c20d5c00e8018801b03c403d800d01d60084006807b001203c41528099077e08bc0148c130046026c14d8dbd00c6098a011c07b01e2019a010c01b092e0022006c01b0012125c016800d054a026405b8023045e00aa006c05f0072006c004800d00b2125c016400d80360024010802900be02dc01c801b010201ec07882a5001a02a41df822880bf00e403d80f100be019e61480288073006c004849700f600a400480f100ce00e46148cb111b9019e04c80b7045e0a9405e802c807301ec0788039013600a201cc14101cd006652b8039091a00640164039820a018452c401d81fa019c00e848d0071019e01480fd152e0024041807b01e230a201cc2a515f5007601c8a968013006c039806700120d5c00e807d95fe041452c401d80120d5c2ea80b70a6a01cc03382a5003a11a422e80b9139a268426c81a480e70024030406781e20024048402d854a28b2011c023016e02640048bbd054a08bc1df898313d2098a014c07b0036008c0408009092e0a9404c80b7005a00a4466883d10fa238450f86c10d721d4450281351782111c46c4029816e0264152883910ee231c4688a1f0a620e2c36087510cae28ec1348395005100b61178b370bea34fa004c067001200b403d80f1171a300a033c02d15c60026039807b0036008c040802d00ce00240498099054a09c42e985bb013a03fc03e80ab1511024e07880bb00ce024c6098b9f013202dc11788d9054a025c051807d095e12b452a8a7502d635e45c040a394da) (q (ReplayFast.packedGroup 4 0xec2ea800a8043012c020400b99be002a00dc04900be0fcc0154011802206f200ac01502b2006a00ac015005e007a00ac1590376008c2ea805307e601140108039002a00ae0168042802b1d8c00a8034804717540ac804500b200ac0088023164e029c58c4041804a0102015c05302b200aa029c15900be007a00dc077003500ce01f878c805700fc0e080331369002e005802a809f01242728cd709cd013605389d0806b29840558b14802b028400a402f80020fdc024804b00a600bc24f825b1af600b4027402f8baa00bc00083f7017100be008803316ca00d4395402d8092068c26e8060805301fc0144001805a000402d402d809a0174041806e80030134008819d005a021c01781bd00d2000455f8abd1a1a02d45604001899a07542e5806709c200043218b4080d30044016802f037a0134266819d00d21384686806b00e200042eb40718c9e2c2a035cab7016a2aca034c0870baa00440424067967e2d0c0008abe805b0124016808d08760044033864f15f9019e024802d011a10ec2228b14809b01240168067009a096468c406780ce0124016842900222bf2033c035009200b42148d3a80cb02cc3c640618096073c5c8405f893e2f2200dc079003500ee01d801a80b7025400d40599b46006a02bc05b00350156038801a80a7) (ReplayFast.packedGroup 3 0x13c6bd83f700c6122422889890019001e01980890fc2014442f802d108600945ae86f50446230c1ca802b119a015c036800700222372015c03300a2217c0168843004a2d7437a822311860e542a6833d016200ac43680551091005e00b87e08067005c00c4031807e0192016c37b006500ae0c78032805308c40194025828a00ca011ca1f0065006e0668032802300cc43680111091005e01f8028800b2d7437a86c102fa00144614001800206fa008c37f002d003601285248017006c0ab804900550006013800b07ee000466f400b8042002c01c803d005e23742ea803109a202e4026801108b21494006812e8017))) (q (ReplayFast.packedGroup 2 0xdf41d383c7054a006c2a68013066a28fc014802d0d821d440008003088e001413488f6800723fc48782f7124d000600587e100ee007c003801b0a9a004c19a800102de00945ae86f506fa28fc001802f124e14c4023400b804e1f84028801f0062006c2a680031242008c361868d009602bc498849f0016) (q (ReplayFast.packedGroup 1 0x5c000882f004e0144000800f115200144618003170500160008019002a00da001c001001221f2000c08900420074005802516ba1bd400382231186) (ReplayFast.packedGroup 0 0x200646aa801e80030004028889d0112))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21062 : (runProg 6 (evenMask 217) (s21062,get4 s21062 0) p21062).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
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
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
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
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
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
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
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
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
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
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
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
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4297 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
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
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  intro h16 h20 h44 h56 h60 h64 h80 h84 h102 h103 h108 h120 h124 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u38 := (R u102 Z1924 102)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u17 := (R (R (R (R Z4297 u20 20) u56 56) u84 84) u120 120)
  have u81 := (R (R (R (R Z4298 u20 20) u56 56) u84 84) u120 120)
  have u33 := (R (R (R (R Z4299 u20 20) u56 56) u84 84) u120 120)
  have u97 := (R (R (R (R Z4300 u20 20) u56 56) u84 84) u120 120)
  have u39 := (R (R (R (R (R Z5393 u20 20) u56 56) u84 84) u103 103) u120 120)
  have good : Claims4 f s21062 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4991,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R Z906 u17 17) u20 20),Z6434,(R (R Z906 u17 17) u20 20),(R (R Z906 u17 17) u20 20)⟩,(R (R Z1813 u97 97) u103 103),(R u49 Z2902 49)⟩,⟨⟨Z174,Z5215,Z174,Z174⟩,⟨Z1172,(R (R Z6938 u16 16) u80 80),Z1172,Z1172⟩,(R u39 Z1983 39),Z3319⟩,⟨⟨Z366,(R (R Z5517 u56 56) u120 120),Z366,Z366⟩,⟨Z1360,(R (R Z7438 u16 16) u80 80),Z1360,Z1360⟩,(R u60 (R u44 Z2258 44) 60),Z3620⟩,⟨⟨Z541,Z6094,Z541,Z541⟩,(R u29 Z1505 29),(R u49 Z2525 49),Z4782⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5057 u20 20) u84 84),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z979,Z6538,Z979,Z979⟩,Z1830,Z2989⟩,⟨⟨Z244,Z5275,Z244,Z244⟩,⟨Z1199,(R (R Z7078 u16 16) u80 80),Z1199,Z1199⟩,(R u109 Z2115 109),Z3373⟩,⟨⟨(R Z405 u80 80),(R (R Z5659 u56 56) u120 120),(R Z405 u80 80),(R Z405 u80 80)⟩,⟨Z1396,(R (R (R Z7467 u16 16) u64 64) u80 80),Z1396,Z1396⟩,(R u109 Z2324 109),Z3756⟩,⟨⟨(R u44 Z569 44),Z6182,(R u44 Z569 44),(R u44 Z569 44)⟩,Z1553,(R u113 Z2557 113),Z4849⟩⟩,⟨⟨⟨Z87,Z5096,Z87,Z87⟩,⟨Z1106,Z6694,Z1106,Z1106⟩,Z1857,(R u60 Z3054 60)⟩,⟨⟨(R u102 Z291 102),(R (R Z5345 u20 20) u84 84),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R (R Z1253 u84 84) u120 120),Z7242,(R (R Z1253 u84 84) u120 120),(R (R Z1253 u84 84) u120 120)⟩,(R Z2183 u108 108),Z3462⟩,⟨⟨Z482,(R (R Z5839 u56 56) u120 120),Z482,Z482⟩,⟨(R u60 Z1426 60),Z7695,(R u60 Z1426 60),(R u60 Z1426 60)⟩,(R u109 (R u102 Z2363 102) 109),Z3823⟩,⟨⟨(R (R Z617 u80 80) u108 108),Z6278,(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,(R u127 (R u93 Z1595 93) 127),(R u113 Z2613 113),Z4915⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5146,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1139,(R (R Z6787 u16 16) u80 80),Z1139,Z1139⟩,(R u102 Z1957 102),(R Z3209 u125 125)⟩,⟨⟨Z340,(R (R (R (R Z5413 u20 20) u56 56) u84 84) u120 120),Z340,Z340⟩,⟨Z1330,(R (R Z7417 u16 16) u80 80),Z1330,Z1330⟩,Z2235,Z3547⟩,⟨⟨Z505,Z6022,Z505,Z505⟩,(R u93 Z1484 93),Z2475,(R (R Z4735 u20 20) u84 84)⟩,⟨⟨(R Z721 u80 80),(R (R (R Z6346 u16 16) u64 64) u80 80),(R Z721 u80 80),(R Z721 u80 80)⟩,(R (R Z1733 u33 33) u38 38),(R Z2731 u125 125),(R (R (R (R Z4948 u20 20) u56 56) u84 84) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z5002,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z927,Z6454,Z927,Z927⟩,Z1818,(R u113 Z2933 113)⟩,⟨⟨Z185,Z5224,Z185,Z185⟩,⟨Z1179,Z6992,Z1179,Z1179⟩,(R u39 Z1999 39),Z3328⟩,⟨⟨Z380,Z5566,Z380,Z380⟩,⟨Z1374,(R (R Z7444 u16 16) u80 80),Z1374,Z1374⟩,(R u60 (R u44 Z2262 44) 60),Z3637⟩,⟨⟨Z547,(R (R Z6110 u16 16) u80 80),Z547,Z547⟩,(R u29 Z1509 29),(R u49 Z2529 49),(R (R Z4789 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5062,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z986 u81 81) u84 84),Z6562,(R (R Z986 u81 81) u84 84),(R (R Z986 u81 81) u84 84)⟩,Z1834,(R Z2993 u124 124)⟩,⟨⟨(R Z269 u38 38),(R (R Z5308 u56 56) u120 120),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1204,Z7120,Z1204,Z1204⟩,(R Z2133 u97 97),Z3395⟩,⟨⟨Z429,Z5710,Z429,Z429⟩,⟨Z1406,(R (R Z7481 u16 16) u80 80),Z1406,Z1406⟩,(R u45 Z2332 45),Z3762⟩,⟨⟨Z579,Z6198,Z579,Z579⟩,(R u29 Z1564 29),(R u49 Z2577 49),Z4862⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z5111 u56 56) u120 120),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1113,Z6722,Z1113,Z1113⟩,(R Z1866 u108 108),(R u60 (R u44 Z3066 44) 60)⟩,⟨⟨Z300,(R (R Z5353 u20 20) u84 84),Z300,Z300⟩,⟨(R u93 Z1286 93),(R (R Z7301 u16 16) u80 80),(R u93 Z1286 93),(R u93 Z1286 93)⟩,Z2187,Z3489⟩,⟨⟨Z488,Z5958,Z488,Z488⟩,⟨Z1442,Z7742,Z1442,Z1442⟩,(R u45 Z2386 45),Z3861⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z6298 u16 16) u80 80),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,(R (R Z1631 u16 16) u64 64),(R u113 Z2617 113),Z4922⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5176,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1143,Z6839,Z1143,Z1143⟩,(R u102 Z1963 102),(R u127 Z3246 127)⟩,⟨⟨(R Z349 u103 103),Z5443,(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1343,(R (R (R Z7422 u16 16) u64 64) u80 80),Z1343,Z1343⟩,(R Z2239 u108 108),Z3575⟩,⟨⟨Z509,Z6038,Z509,Z509⟩,(R u93 Z1489 93),(R (R Z2487 u80 80) u108 108),Z4741⟩,⟨⟨(R Z747 u16 16),Z6362,(R Z747 u16 16),(R Z747 u16 16)⟩,(R (R Z1737 u33 33) u38 38),(R u102 Z2768 102),Z4959⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5010,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z933 u81 81) u84 84),Z6478,(R (R Z933 u81 81) u84 84),(R (R Z933 u81 81) u84 84)⟩,Z1822,Z2946⟩,⟨⟨(R Z192 u84 84),Z5240,(R Z192 u84 84),(R Z192 u84 84)⟩,⟨Z1183,(R (R Z7068 u16 16) u80 80),Z1183,Z1183⟩,(R u39 Z2037 39),Z3339⟩,⟨⟨Z386,Z5587,Z386,Z386⟩,⟨Z1388,(R (R (R Z7452 u16 16) u64 64) u80 80),Z1388,Z1388⟩,(R u109 Z2313 109),Z3644⟩,⟨⟨Z556,Z6134,Z556,Z556⟩,(R u93 Z1529 93),(R u113 Z2549 113),(R (R Z4809 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5071,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u93 Z1076 93),Z6586,(R u93 Z1076 93),(R u93 Z1076 93)⟩,(R u44 Z1838 44),(R Z2998 u124 124)⟩,⟨⟨Z281,(R (R (R (R Z5323 u20 20) u56 56) u84 84) u120 120),Z281,Z281⟩,⟨(R (R Z1226 u20 20) u56 56),Z7146,(R (R Z1226 u20 20) u56 56),(R (R Z1226 u20 20) u56 56)⟩,(R u44 Z2152 44),Z3422⟩,⟨⟨(R u65 Z446 65),(R (R Z5734 u56 56) u120 120),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1411,(R Z7511 u64 64),Z1411,Z1411⟩,(R u45 Z2339 45),Z3773⟩,⟨⟨Z593,(R (R Z6234 u16 16) u80 80),Z593,Z593⟩,(R u93 Z1581 93),(R u49 Z2588 49),Z4887⟩⟩,⟨⟨⟨(R u1 Z102 1),Z5125,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1125,Z6739,Z1125,Z1125⟩,Z1871,(R (R u60 Z3074 60) u64 64)⟩,⟨⟨Z314,(R (R Z5371 u20 20) u84 84),Z314,Z314⟩,⟨(R Z1304 u81 81),(R (R Z7402 u16 16) u80 80),(R Z1304 u81 81),(R Z1304 u81 81)⟩,(R u44 Z2197 44),Z3498⟩,⟨⟨Z497,Z5978,Z497,Z497⟩,(R (R Z1461 u84 84) u124 124),(R u127 (R u109 Z2411 109) 127),Z3874⟩,⟨⟨Z671,(R (R Z6314 u16 16) u80 80),Z671,Z671⟩,Z1643,(R (R (R Z2676 u84 84) u120 120) u124 124),(R (R Z4933 u56 56) u120 120)⟩⟩,⟨⟨⟨Z148,(R (R Z5194 u20 20) u84 84),Z148,Z148⟩,⟨Z1147,Z6850,Z1147,Z1147⟩,(R u102 Z1969 102),(R u127 (R Z3263 u125 125) 127)⟩,⟨⟨Z353,(R (R Z5460 u56 56) u120 120),Z353,Z353⟩,⟨Z1349,(R (R Z7428 u16 16) u80 80),Z1349,Z1349⟩,(R u60 (R u44 Z2248 44) 60),Z3595⟩,⟨⟨Z519,Z6054,Z519,Z519⟩,(R u93 Z1494 93),(R u113 Z2507 113),Z4758⟩,⟨⟨(R Z771 u80 80),Z6390,(R Z771 u80 80),(R Z771 u80 80)⟩,(R u102 Z1755 102),Z2778,Z4968⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z5040,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z954,Z6510,Z954,Z954⟩,(R u44 Z1826 44),Z2965⟩,⟨⟨Z218,Z5258,Z218,Z218⟩,⟨Z1195,(R (R Z7072 u16 16) u80 80),Z1195,Z1195⟩,(R u102 Z2069 102),Z3355⟩,⟨⟨Z398,(R (R Z5604 u56 56) u120 120),Z398,Z398⟩,⟨Z1392,(R (R (R Z7460 u16 16) u64 64) u80 80),Z1392,Z1392⟩,(R u109 Z2318 109),Z3680⟩,⟨⟨Z562,Z6158,Z562,Z562⟩,(R u93 Z1533 93),(R u113 Z2553 113),Z4826⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5077 u20 20) u84 84),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1091 u81 81),Z6614,(R Z1091 u81 81),(R Z1091 u81 81)⟩,Z1850,(R u127 Z3042 127)⟩,⟨⟨(R u102 Z286 102),(R (R Z5330 u20 20) u84 84),(R u102 Z286 102),(R u102 Z286 102)⟩,⟨Z1241,(R (R Z7200 u16 16) u80 80),Z1241,Z1241⟩,Z2179,Z3452⟩,⟨⟨Z472,(R (R Z5748 u56 56) u120 120),Z472,Z472⟩,⟨Z1416,Z7562,Z1416,Z1416⟩,(R u109 Z2359 109),Z3800⟩,⟨⟨(R Z612 u80 80),Z6254,(R Z612 u80 80),(R Z612 u80 80)⟩,(R u93 Z1591 93),(R u113 Z2603 113),Z4907⟩⟩,⟨⟨⟨(R u65 Z116 65),Z5138,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1132,(R (R Z6782 u16 16) u80 80),Z1132,Z1132⟩,(R u102 Z1951 102),(R Z3182 u64 64)⟩,⟨⟨Z329,(R (R (R (R Z5399 u20 20) u56 56) u84 84) u120 120),Z329,Z329⟩,⟨Z1322,(R (R (R Z7410 u16 16) u64 64) u80 80),Z1322,Z1322⟩,Z2229,Z3506⟩,⟨⟨Z501,Z5998,Z501,Z501⟩,(R (R Z1465 u84 84) u124 124),(R u127 (R u109 Z2424 109) 127),Z3879⟩,⟨⟨Z715,(R (R Z6334 u16 16) u80 80),Z715,Z715⟩,(R Z1656 u80 80),(R u49 Z2682 49),(R (R Z4941 u20 20) u84 84)⟩⟩,⟨⟨⟨(R Z165 u20 20),(R (R Z5198 u20 20) u84 84),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1158,Z6892,Z1158,Z1158⟩,(R u102 Z1973 102),Z3306⟩,⟨⟨Z359,Z5492,Z359,Z359⟩,⟨Z1356,(R (R Z7432 u16 16) u80 80),Z1356,Z1356⟩,(R u44 Z2253 44),Z3616⟩,⟨⟨Z531,Z6070,Z531,Z531⟩,(R u29 Z1501 29),(R u113 (R (R Z2521 u81 81) u97 97) 113),Z4772⟩,⟨⟨Z776,Z6410,Z776,Z776⟩,(R Z1789 u33 33),Z2787,Z4977⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4995,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z907 u17 17) u20 20),Z6438,(R (R Z907 u17 17) u20 20),(R (R Z907 u17 17) u20 20)⟩,(R (R Z1814 u97 97) u103 103),(R u113 Z2921 113)⟩,⟨⟨Z176,(R (R Z5218 u56 56) u120 120),Z176,Z176⟩,⟨Z1175,(R (R Z6941 u16 16) u80 80),Z1175,Z1175⟩,(R u39 Z1984 39),Z3320⟩,⟨⟨Z369,(R (R Z5528 u56 56) u120 120),Z369,Z369⟩,⟨Z1362,(R (R Z7441 u16 16) u80 80),Z1362,Z1362⟩,(R u60 (R u44 Z2259 44) 60),Z3632⟩,⟨⟨Z542,(R Z6098 u64 64),Z542,Z542⟩,(R u29 Z1506 29),(R u49 Z2526 49),(R (R Z4784 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5058,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z983 u81 81) u84 84),Z6546,(R (R Z983 u81 81) u84 84),(R (R Z983 u81 81) u84 84)⟩,Z1831,Z2990⟩,⟨⟨Z247,(R (R Z5294 u56 56) u120 120),Z247,Z247⟩,⟨Z1200,(R (R Z7079 u16 16) u80 80),Z1200,Z1200⟩,(R u109 Z2116 109),Z3375⟩,⟨⟨Z406,(R (R Z5689 u56 56) u120 120),Z406,Z406⟩,⟨Z1400,(R (R Z7476 u16 16) u80 80),Z1400,Z1400⟩,(R u109 Z2326 109),Z3758⟩,⟨⟨Z573,Z6186,Z573,Z573⟩,(R u29 Z1554 29),(R u113 Z2558 113),Z4852⟩⟩,⟨⟨⟨Z88,(R (R Z5098 u56 56) u120 120),Z88,Z88⟩,⟨Z1107,(R Z6698 u64 64),Z1107,Z1107⟩,Z1860,(R u60 (R u44 Z3060 44) 60)⟩,⟨⟨(R u102 Z292 102),(R (R (R (R Z5348 u20 20) u56 56) u84 84) u120 120),(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z1254,(R (R Z7294 u16 16) u80 80),Z1254,Z1254⟩,(R Z2184 u108 108),Z3464⟩,⟨⟨Z483,(R (R Z5848 u56 56) u120 120),Z483,Z483⟩,⟨(R u60 Z1429 60),Z7699,(R u60 Z1429 60),(R u60 Z1429 60)⟩,(R u109 (R u102 Z2364 102) 109),Z3830⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z6282,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,Z1606,(R u113 Z2614 113),(R (R Z4917 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z5153 u56 56) u120 120),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1140,(R (R Z6790 u16 16) u80 80),Z1140,Z1140⟩,(R u102 Z1960 102),(R u127 Z3242 127)⟩,⟨⟨Z343,(R (R Z5427 u56 56) u120 120),Z343,Z343⟩,⟨Z1335,(R (R Z7419 u16 16) u80 80),Z1335,Z1335⟩,(R Z2236 u108 108),Z3564⟩,⟨⟨Z506,(R Z6026 u64 64),Z506,Z506⟩,(R u93 Z1485 93),(R (R Z2483 u80 80) u108 108),Z4737⟩,⟨⟨Z722,Z6350,Z722,Z722⟩,(R (R Z1734 u33 33) u38 38),Z2734,(R (R Z4950 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z5005,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z930 u81 81) u84 84),Z6458,(R (R Z930 u81 81) u84 84),(R (R Z930 u81 81) u84 84)⟩,Z1819,(R u113 Z2934 113)⟩,⟨⟨(R Z188 u84 84),Z5228,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1180,Z6995,Z1180,Z1180⟩,(R u39 Z2002 39),Z3333⟩,⟨⟨Z382,(R (R Z5568 u56 56) u120 120),Z382,Z382⟩,⟨Z1377,(R (R Z7447 u16 16) u80 80),Z1377,Z1377⟩,(R u44 Z2264 44),Z3639⟩,⟨⟨Z548,Z6118,Z548,Z548⟩,(R u29 Z1510 29),(R u49 Z2530 49),(R (R Z4793 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5063,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z988 u81 81),(R Z6566 u64 64),(R Z988 u81 81),(R Z988 u81 81)⟩,(R u44 Z1835 44),(R Z2994 u124 124)⟩,⟨⟨(R Z270 u38 38),(R (R Z5313 u20 20) u84 84),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1209,Z7129,Z1209,Z1209⟩,Z2136,Z3408⟩,⟨⟨(R u65 Z434 65),Z5711,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1407,(R (R Z7484 u16 16) u80 80),Z1407,Z1407⟩,(R u45 Z2333 45),Z3763⟩,⟨⟨(R u44 Z580 44),Z6202,(R u44 Z580 44),(R u44 Z580 44)⟩,(R u29 Z1565 29),(R u49 Z2578 49),(R (R Z4864 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z5117,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1114,Z6729,Z1114,Z1114⟩,(R Z1868 u108 108),(R u60 Z3067 60)⟩,⟨⟨Z308,(R (R Z5357 u20 20) u84 84),Z308,Z308⟩,⟨(R u93 Z1287 93),(R (R Z7305 u16 16) u80 80),(R u93 Z1287 93),(R u93 Z1287 93)⟩,(R Z2188 u108 108),Z3491⟩,⟨⟨Z489,Z5962,Z489,Z489⟩,⟨Z1445,Z7770,Z1445,Z1445⟩,(R u45 Z2395 45),Z3866⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z6302 u16 16) u80 80),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,(R (R Z1632 u16 16) u64 64),Z2628,Z4923⟩⟩,⟨⟨⟨Z139,(R (R Z5179 u56 56) u120 120),Z139,Z139⟩,⟨Z1144,Z6840,Z1144,Z1144⟩,(R u102 Z1966 102),(R u127 Z3255 127)⟩,⟨⟨(R Z350 u103 103),Z5444,(R Z350 u103 103),(R Z350 u103 103)⟩,⟨Z1344,(R (R Z7423 u16 16) u80 80),Z1344,Z1344⟩,(R Z2240 u108 108),Z3589⟩,⟨⟨Z510,(R (R Z6042 u16 16) u80 80),Z510,Z510⟩,(R u93 Z1490 93),(R u49 Z2490 49),Z4744⟩,⟨⟨(R Z748 u16 16),Z6366,(R Z748 u16 16),(R Z748 u16 16)⟩,(R u102 Z1749 102),Z2769,(R (R Z4962 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5017 u56 56) u120 120),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z934 u81 81),Z6494,(R Z934 u81 81),(R Z934 u81 81)⟩,(R u44 Z1823 44),(R u60 Z2958 60)⟩,⟨⟨(R Z193 u84 84),(R (R Z5243 u56 56) u120 120),(R Z193 u84 84),(R Z193 u84 84)⟩,⟨Z1184,(R (R Z7069 u16 16) u80 80),Z1184,Z1184⟩,(R u39 Z2039 39),Z3351⟩,⟨⟨Z389,Z5591,Z389,Z389⟩,⟨Z1389,(R (R Z7453 u16 16) u80 80),Z1389,Z1389⟩,(R u109 Z2314 109),Z3647⟩,⟨⟨Z557,Z6138,Z557,Z557⟩,(R u93 Z1530 93),(R u113 Z2550 113),Z4811⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5073 u20 20) u84 84),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u93 Z1077 93),Z6594,(R u93 Z1077 93),(R u93 Z1077 93)⟩,Z1845,Z2999⟩,⟨⟨(R u102 Z282 102),(R (R Z5327 u20 20) u84 84),(R u102 Z282 102),(R u102 Z282 102)⟩,⟨Z1229,(R (R Z7192 u16 16) u80 80),Z1229,Z1229⟩,Z2156,Z3424⟩,⟨⟨Z455,Z5736,Z455,Z455⟩,⟨Z1412,Z7525,Z1412,Z1412⟩,(R u109 Z2356 109),Z3793⟩,⟨⟨Z594,Z6238,Z594,Z594⟩,(R u93 Z1582 93),(R u49 Z2589 49),(R (R Z4899 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z5127,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1127,Z6742,Z1127,Z1127⟩,(R u45 (R u39 Z1886 39) 45),(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨(R u39 Z320 39),(R (R Z5376 u20 20) u84 84),(R u39 Z320 39),(R u39 Z320 39)⟩,⟨Z1307,(R (R Z7403 u16 16) u80 80),Z1307,Z1307⟩,(R u44 Z2198 44),Z3500⟩,⟨⟨Z498,Z5986,Z498,Z498⟩,(R Z1462 u124 124),(R u109 Z2412 109),Z3875⟩,⟨⟨(R Z694 u16 16),(R (R Z6318 u16 16) u80 80),(R Z694 u16 16),(R Z694 u16 16)⟩,Z1650,(R (R Z2677 u84 84) u120 120),(R (R Z4938 u20 20) u84 84)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z5195 u20 20) u84 84),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1148,Z6857,Z1148,Z1148⟩,(R u102 Z1970 102),(R u127 Z3293 127)⟩,⟨⟨Z354,Z5462,Z354,Z354⟩,⟨Z1352,(R (R Z7429 u16 16) u80 80),Z1352,Z1352⟩,(R u44 Z2249 44),Z3613⟩,⟨⟨Z522,Z6058,Z522,Z522⟩,(R u93 Z1496 93),(R u113 Z2508 113),Z4761⟩,⟨⟨(R Z772 u80 80),Z6394,(R Z772 u80 80),(R Z772 u80 80)⟩,(R u102 Z1756 102),(R u102 Z2779 102),Z4972⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R Z5043 u56 56) u120 120),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z957 u17 17) u20 20),Z6518,(R (R Z957 u17 17) u20 20),(R (R Z957 u17 17) u20 20)⟩,(R u44 Z1827 44),Z2978⟩,⟨⟨(R u65 Z221 65),Z5261,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1196,(R (R Z7073 u16 16) u80 80),Z1196,Z1196⟩,(R u102 Z2071 102),Z3357⟩,⟨⟨(R Z400 u80 80),Z5606,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨Z1393,(R (R Z7462 u16 16) u80 80),Z1393,Z1393⟩,(R u109 Z2319 109),Z3684⟩,⟨⟨Z564,Z6162,Z564,Z564⟩,(R u93 Z1534 93),(R u113 Z2554 113),Z4828⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5081 u20 20) u84 84),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1095,Z6658,Z1095,Z1095⟩,Z1851,(R u127 Z3043 127)⟩,⟨⟨(R u102 Z288 102),(R (R Z5333 u20 20) u84 84),(R u102 Z288 102),(R u102 Z288 102)⟩,⟨(R (R Z1250 u84 84) u120 120),(R Z7237 u64 64),(R (R Z1250 u84 84) u120 120),(R (R Z1250 u84 84) u120 120)⟩,Z2180,Z3456⟩,⟨⟨Z475,(R (R Z5770 u56 56) u120 120),Z475,Z475⟩,⟨(R u60 Z1417 60),(R Z7651 u64 64),(R u60 Z1417 60),(R u60 Z1417 60)⟩,(R u109 (R u102 Z2360 102) 109),Z3811⟩,⟨⟨(R (R Z613 u80 80) u108 108),Z6258,(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,(R u127 (R u93 Z1592 93) 127),(R u113 Z2604 113),Z4909⟩⟩,⟨⟨⟨(R u65 Z117 65),Z5141,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1133,(R (R Z6783 u16 16) u80 80),Z1133,Z1133⟩,(R u102 Z1953 102),Z3195⟩,⟨⟨Z331,(R (R Z5401 u20 20) u84 84),Z331,Z331⟩,⟨Z1323,(R (R Z7411 u16 16) u80 80),Z1323,Z1323⟩,Z2230,Z3531⟩,⟨⟨Z502,Z6006,Z502,Z502⟩,(R u29 Z1468 29),Z2435,Z3881⟩,⟨⟨(R Z718 u80 80),(R (R Z6341 u16 16) u80 80),(R Z718 u80 80),(R Z718 u80 80)⟩,(R Z1657 u80 80),(R u113 Z2708 113),(R (R Z4942 u20 20) u84 84)⟩⟩,⟨⟨⟨(R Z166 u20 20),(R (R Z5201 u20 20) u84 84),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1166,(R (R Z6932 u16 16) u80 80),Z1166,Z1166⟩,(R u102 Z1974 102),(R (R Z3316 u120 120) u124 124)⟩,⟨⟨Z360,(R (R Z5495 u56 56) u120 120),Z360,Z360⟩,⟨Z1357,(R (R (R Z7433 u16 16) u64 64) u80 80),Z1357,Z1357⟩,(R u60 (R u44 Z2254 44) 60),Z3617⟩,⟨⟨Z534,Z6078,Z534,Z534⟩,(R u29 Z1502 29),Z2522,Z4774⟩,⟨⟨Z883,Z6414,Z883,Z883⟩,Z1799,(R u127 Z2828 127),Z4979⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4996,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z908 u17 17),Z6442,(R Z908 u17 17),(R Z908 u17 17)⟩,(R Z1815 u97 97),(R u113 Z2927 113)⟩,⟨⟨Z178,Z5220,Z178,Z178⟩,⟨Z1177,(R (R Z6943 u16 16) u80 80),Z1177,Z1177⟩,(R u39 Z1987 39),Z3323⟩,⟨⟨Z372,(R (R Z5538 u56 56) u120 120),Z372,Z372⟩,⟨Z1365,(R (R Z7442 u16 16) u80 80),Z1365,Z1365⟩,(R u44 Z2260 44),Z3633⟩,⟨⟨Z545,Z6102,Z545,Z545⟩,(R u29 Z1507 29),(R u49 Z2527 49),(R (R Z4785 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5060,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z984 u81 81) u84 84),Z6554,(R (R Z984 u81 81) u84 84),(R (R Z984 u81 81) u84 84)⟩,(R u44 Z1832 44),Z2991⟩,⟨⟨Z255,Z5296,Z255,Z255⟩,⟨Z1201,(R (R Z7080 u16 16) u80 80),Z1201,Z1201⟩,(R u109 Z2121 109),Z3378⟩,⟨⟨(R u1 Z408 1),(R (R Z5694 u56 56) u120 120),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1401,(R (R Z7477 u16 16) u80 80),Z1401,Z1401⟩,(R (R u109 Z2328 109) u125 125),Z3759⟩,⟨⟨(R u44 Z574 44),Z6190,(R u44 Z574 44),(R u44 Z574 44)⟩,(R u29 Z1555 29),Z2575,(R (R Z4855 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z5100,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1108,(R (R Z6716 u16 16) u80 80),Z1108,Z1108⟩,Z1863,(R u60 Z3061 60)⟩,⟨⟨(R u102 Z293 102),(R (R Z5350 u20 20) u84 84),(R u102 Z293 102),(R u102 Z293 102)⟩,⟨(R u29 Z1255 29),(R (R Z7295 u16 16) u80 80),(R u29 Z1255 29),(R u29 Z1255 29)⟩,(R Z2185 u108 108),Z3467⟩,⟨⟨Z485,(R (R Z5858 u56 56) u120 120),Z485,Z485⟩,⟨(R u60 Z1432 60),Z7709,(R u60 Z1432 60),(R u60 Z1432 60)⟩,(R u109 Z2365 109),Z3854⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z6290 u64 64),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,(R (R Z1629 u16 16) u64 64),(R u113 Z2615 113),Z4919⟩⟩,⟨⟨⟨(R u65 Z128 65),Z5155,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1141,(R (R Z6791 u16 16) u80 80),Z1141,Z1141⟩,(R u102 Z1961 102),(R u127 Z3244 127)⟩,⟨⟨Z347,(R (R Z5439 u56 56) u120 120),Z347,Z347⟩,⟨Z1336,(R (R Z7420 u16 16) u80 80),Z1336,Z1336⟩,(R Z2237 u108 108),Z3566⟩,⟨⟨Z507,Z6030,Z507,Z507⟩,(R u93 Z1486 93),(R (R Z2484 u80 80) u108 108),Z4739⟩,⟨⟨Z724,Z6354,Z724,Z724⟩,(R (R Z1735 u33 33) u38 38),Z2743,Z4954⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5006,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z931 u81 81) u84 84),Z6462,(R (R Z931 u81 81) u84 84),(R (R Z931 u81 81) u84 84)⟩,(R u44 Z1820 44),(R u113 Z2939 113)⟩,⟨⟨(R Z190 u84 84),(R (R Z5231 u56 56) u120 120),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1181,(R (R Z7038 u16 16) u80 80),Z1181,Z1181⟩,Z2030,Z3335⟩,⟨⟨Z383,(R (R Z5573 u56 56) u120 120),Z383,Z383⟩,⟨Z1380,(R (R Z7450 u16 16) u80 80),Z1380,Z1380⟩,(R u45 Z2297 45),Z3641⟩,⟨⟨Z551,Z6122,Z551,Z551⟩,(R u93 Z1527 93),(R u49 Z2531 49),(R (R (R (R Z4795 u20 20) u56 56) u84 84) u120 120)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5066,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u29 Z1044 29),Z6570,(R u29 Z1044 29),(R u29 Z1044 29)⟩,(R u44 Z1836 44),(R Z2995 u124 124)⟩,⟨⟨Z275,(R (R Z5316 u20 20) u84 84),Z275,Z275⟩,⟨Z1215,Z7131,Z1215,Z1215⟩,(R u44 Z2150 44),Z3413⟩,⟨⟨(R u65 Z440 65),(R (R Z5713 u56 56) u120 120),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1409,(R (R Z7486 u16 16) u80 80),Z1409,Z1409⟩,(R u45 Z2335 45),Z3764⟩,⟨⟨(R u44 Z581 44),Z6210,(R u44 Z581 44),(R u44 Z581 44)⟩,(R u29 Z1567 29),(R u49 Z2579 49),Z4866⟩⟩,⟨⟨⟨(R u1 Z99 1),Z5120,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1119,(R (R Z6733 u16 16) u80 80),Z1119,Z1119⟩,(R Z1869 u108 108),(R u60 (R u44 Z3068 44) 60)⟩,⟨⟨(R u39 Z309 39),(R (R (R (R Z5359 u20 20) u56 56) u84 84) u120 120),(R u39 Z309 39),(R u39 Z309 39)⟩,⟨(R u93 Z1292 93),(R Z7342 u64 64),(R u93 Z1292 93),(R u93 Z1292 93)⟩,Z2189,Z3495⟩,⟨⟨Z492,(R (R Z5970 u16 16) u80 80),Z492,Z492⟩,Z1451,(R u45 (R u39 Z2397 39) 45),Z3868⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z6306 u16 16) u80 80),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,Z1637,(R (R Z2651 u20 20) u56 56),Z4927⟩⟩,⟨⟨⟨Z141,(R (R Z5188 u56 56) u120 120),Z141,Z141⟩,⟨Z1145,Z6842,Z1145,Z1145⟩,(R u102 Z1967 102),(R u127 (R Z3260 u125 125) 127)⟩,⟨⟨(R Z351 u103 103),Z5447,(R Z351 u103 103),(R Z351 u103 103)⟩,⟨Z1347,(R (R Z7425 u16 16) u80 80),Z1347,Z1347⟩,Z2241,Z3591⟩,⟨⟨Z511,Z6046,Z511,Z511⟩,(R u93 Z1491 93),(R u49 (R (R Z2505 u17 17) u33 33) 49),(R (R Z4747 u56 56) u120 120)⟩,⟨⟨Z767,Z6378,Z767,Z767⟩,(R u102 Z1750 102),(R u102 Z2770 102),Z4964⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z5019,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨Z936,Z6498,Z936,Z936⟩,Z1824,(R u60 Z2959 60)⟩,⟨⟨Z194,Z5245,Z194,Z194⟩,⟨Z1186,(R (R Z7070 u16 16) u80 80),Z1186,Z1186⟩,Z2048,Z3352⟩,⟨⟨Z391,(R (R Z5594 u56 56) u120 120),Z391,Z391⟩,⟨Z1390,(R (R Z7455 u16 16) u80 80),Z1390,Z1390⟩,(R u109 Z2315 109),Z3649⟩,⟨⟨Z559,Z6146,Z559,Z559⟩,(R u93 Z1531 93),(R u113 Z2551 113),Z4816⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5074 u20 20) u84 84),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u93 Z1082 93),(R Z6598 u64 64),(R u93 Z1082 93),(R u93 Z1082 93)⟩,Z1847,(R u127 Z3037 127)⟩,⟨⟨(R u102 Z283 102),(R (R Z5328 u20 20) u84 84),(R u102 Z283 102),(R u102 Z283 102)⟩,⟨Z1230,(R (R Z7193 u16 16) u80 80),Z1230,Z1230⟩,Z2170,Z3427⟩,⟨⟨Z459,(R (R Z5739 u56 56) u120 120),Z459,Z459⟩,⟨Z1413,Z7529,Z1413,Z1413⟩,(R u109 (R u102 Z2357 102) 109),Z3794⟩,⟨⟨Z599,Z6242,Z599,Z599⟩,(R u127 (R u93 Z1583 93) 127),(R u49 Z2591 49),Z4904⟩⟩,⟨⟨⟨(R u1 Z104 1),Z5131,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1128,Z6758,Z1128,Z1128⟩,(R u109 (R u102 Z1905 102) 109),Z3158⟩,⟨⟨Z321,(R (R (R (R Z5378 u20 20) u56 56) u84 84) u120 120),Z321,Z321⟩,⟨Z1315,(R (R Z7406 u16 16) u80 80),Z1315,Z1315⟩,(R u44 Z2199 44),Z3501⟩,⟨⟨Z499,Z5990,Z499,Z499⟩,(R (R Z1463 u84 84) u124 124),(R u127 (R u109 Z2420 109) 127),Z3876⟩,⟨⟨(R Z695 u16 16),(R (R Z6326 u16 16) u80 80),(R Z695 u16 16),(R Z695 u16 16)⟩,(R Z1653 u80 80),(R (R (R Z2679 u84 84) u120 120) u124 124),(R (R Z4939 u20 20) u84 84)⟩⟩,⟨⟨⟨Z163,(R (R Z5196 u20 20) u84 84),Z163,Z163⟩,⟨Z1154,Z6871,Z1154,Z1154⟩,(R u102 Z1971 102),(R u127 Z3294 127)⟩,⟨⟨Z356,(R (R Z5469 u56 56) u120 120),Z356,Z356⟩,⟨Z1353,(R (R Z7430 u16 16) u80 80),Z1353,Z1353⟩,(R u60 (R u44 Z2250 44) 60),Z3614⟩,⟨⟨Z524,Z6062,Z524,Z524⟩,(R (R u93 Z1499 93) u125 125),(R u113 Z2511 113),(R (R Z4764 u56 56) u120 120)⟩,⟨⟨(R Z773 u80 80),(R Z6398 u64 64),(R Z773 u80 80),(R Z773 u80 80)⟩,(R Z1762 u97 97),(R u102 Z2780 102),Z4973⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z5045,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z959 u17 17) u20 20),Z6522,(R (R Z959 u17 17) u20 20),(R (R Z959 u17 17) u20 20)⟩,Z1828,Z2979⟩,⟨⟨(R u65 Z232 65),(R (R Z5264 u56 56) u120 120),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1197,(R (R Z7074 u16 16) u80 80),Z1197,Z1197⟩,(R (R Z2081 u103 103) u120 120),Z3359⟩,⟨⟨(R Z401 u80 80),Z5653,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1394,(R (R Z7465 u16 16) u80 80),Z1394,Z1394⟩,(R u109 Z2321 109),Z3688⟩,⟨⟨Z565,Z6170,Z565,Z565⟩,(R u93 Z1535 93),(R u113 Z2555 113),(R (R Z4834 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R (R Z5084 u20 20) u56 56) u84 84) u120 120),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1096,Z6666,Z1096,Z1096⟩,Z1854,(R u127 Z3044 127)⟩,⟨⟨(R u102 Z289 102),(R (R Z5334 u20 20) u84 84),(R u102 Z289 102),(R u102 Z289 102)⟩,⟨(R Z1251 u120 120),Z7238,(R Z1251 u120 120),(R Z1251 u120 120)⟩,Z2181,Z3458⟩,⟨⟨Z478,(R (R Z5775 u56 56) u120 120),Z478,Z478⟩,⟨(R u60 Z1420 60),(R Z7666 u64 64),(R u60 Z1420 60),(R u60 Z1420 60)⟩,(R u109 Z2361 109),Z3813⟩,⟨⟨(R (R Z614 u80 80) u108 108),Z6262,(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,(R u93 Z1593 93),(R u113 Z2605 113),Z4910⟩⟩,⟨⟨⟨(R u65 Z118 65),Z5142,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1134,(R (R Z6784 u16 16) u80 80),Z1134,Z1134⟩,(R u102 Z1954 102),(R Z3207 u125 125)⟩,⟨⟨Z332,(R (R (R (R Z5404 u20 20) u56 56) u84 84) u120 120),Z332,Z332⟩,⟨Z1327,(R (R Z7414 u16 16) u80 80),Z1327,Z1327⟩,Z2231,Z3540⟩,⟨⟨Z503,Z6014,Z503,Z503⟩,(R u29 Z1473 29),(R (R Z2459 u16 16) u64 64),Z4733⟩,⟨⟨(R Z719 u80 80),(R (R Z6342 u16 16) u80 80),(R Z719 u80 80),(R Z719 u80 80)⟩,(R Z1658 u80 80),(R u113 Z2714 113),(R (R Z4945 u20 20) u84 84)⟩⟩,⟨⟨⟨(R Z167 u20 20),(R (R (R (R Z5204 u20 20) u56 56) u84 84) u120 120),(R Z167 u20 20),(R Z167 u20 20)⟩,⟨Z1167,(R (R Z6934 u16 16) u80 80),Z1167,Z1167⟩,(R u102 Z1975 102),Z3317⟩,⟨⟨Z363,Z5497,Z363,Z363⟩,⟨Z1358,(R (R Z7435 u16 16) u80 80),Z1358,Z1358⟩,(R u44 Z2255 44),Z3618⟩,⟨⟨Z536,Z6086,Z536,Z536⟩,(R u29 Z1503 29),(R u49 Z2523 49),Z4777⟩,⟨⟨(R (R Z904 u17 17) u20 20),Z6418,(R (R Z904 u17 17) u20 20),(R (R Z904 u17 17) u20 20)⟩,Z1800,(R u127 Z2831 127),Z4980⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z5000,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨Z926,(R Z6446 u64 64),Z926,Z926⟩,(R (R Z1817 u97 97) u103 103),(R u113 Z2928 113)⟩,⟨⟨Z182,Z5223,Z182,Z182⟩,⟨Z1178,(R (R Z6944 u16 16) u80 80),Z1178,Z1178⟩,(R u39 Z1996 39),Z3325⟩,⟨⟨(R Z377 u16 16),(R (R Z5547 u56 56) u120 120),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1368,(R (R (R Z7443 u16 16) u64 64) u80 80),Z1368,Z1368⟩,(R u60 (R u44 Z2261 44) 60),Z3635⟩,⟨⟨Z546,Z6106,Z546,Z546⟩,(R u29 Z1508 29),(R u49 Z2528 49),(R (R Z4788 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z5061,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z985 u81 81) u84 84),Z6558,(R (R Z985 u81 81) u84 84),(R (R Z985 u81 81) u84 84)⟩,(R u44 Z1833 44),Z2992⟩,⟨⟨Z261,(R (R Z5299 u56 56) u120 120),Z261,Z261⟩,⟨Z1203,(R (R (R Z7081 u16 16) u64 64) u80 80),Z1203,Z1203⟩,(R u109 Z2122 109),Z3382⟩,⟨⟨(R u1 Z414 1),(R (R Z5703 u56 56) u120 120),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1404,(R (R (R Z7478 u16 16) u64 64) u80 80),Z1404,Z1404⟩,(R u45 Z2330 45),Z3761⟩,⟨⟨(R u44 Z575 44),Z6194,(R u44 Z575 44),(R u44 Z575 44)⟩,(R u29 Z1556 29),(R u49 Z2576 49),Z4861⟩⟩,⟨⟨⟨(R u1 Z90 1),Z5108,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1111,Z6721,Z1111,Z1111⟩,(R Z1865 u108 108),(R u60 (R u44 Z3062 44) 60)⟩,⟨⟨Z294,(R (R Z5352 u20 20) u84 84),Z294,Z294⟩,⟨(R u93 Z1281 93),(R (R Z7298 u16 16) u80 80),(R u93 Z1281 93),(R u93 Z1281 93)⟩,(R Z2186 u108 108),Z3488⟩,⟨⟨Z486,Z5954,Z486,Z486⟩,⟨Z1440,Z7735,Z1440,Z1440⟩,(R u45 (R u39 Z2384 39) 45),Z3860⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R (R Z6294 u16 16) u80 80),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,(R (R Z1630 u16 16) u64 64),(R u113 Z2616 113),(R (R Z4921 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z5174 u56 56) u120 120),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1142,(R Z6828 u64 64),Z1142,Z1142⟩,(R u102 Z1962 102),(R u127 Z3245 127)⟩,⟨⟨(R Z348 u103 103),Z5441,(R Z348 u103 103),(R Z348 u103 103)⟩,⟨Z1337,(R (R Z7421 u16 16) u80 80),Z1337,Z1337⟩,(R Z2238 u108 108),Z3574⟩,⟨⟨Z508,Z6034,Z508,Z508⟩,(R u93 Z1487 93),(R (R Z2486 u80 80) u108 108),Z4740⟩,⟨⟨(R Z746 u16 16),Z6358,(R Z746 u16 16),(R Z746 u16 16)⟩,(R Z1736 u33 33),(R (R Z2757 u38 38) u56 56),Z4955⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5008 u56 56) u120 120),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R Z932 u81 81) u84 84),Z6470,(R (R Z932 u81 81) u84 84),(R (R Z932 u81 81) u84 84)⟩,Z1821,(R Z2942 u125 125)⟩,⟨⟨(R Z191 u84 84),Z5236,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1182,(R (R Z7053 u16 16) u80 80),Z1182,Z1182⟩,(R u39 Z2035 39),Z3337⟩,⟨⟨Z385,(R (R Z5582 u56 56) u120 120),Z385,Z385⟩,⟨Z1383,(R (R Z7451 u16 16) u80 80),Z1383,Z1383⟩,(R u45 Z2299 45),Z3642⟩,⟨⟨Z555,Z6130,Z555,Z555⟩,(R u93 Z1528 93),(R u49 Z2532 49),Z4803⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5069 u56 56) u120 120),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u93 Z1070 93),Z6578,(R u93 Z1070 93),(R u93 Z1070 93)⟩,Z1837,(R Z2996 u124 124)⟩,⟨⟨(R u102 Z277 102),(R (R Z5317 u20 20) u84 84),(R u102 Z277 102),(R u102 Z277 102)⟩,⟨(R (R Z1224 u20 20) u56 56),Z7137,(R (R Z1224 u20 20) u56 56),(R (R Z1224 u20 20) u56 56)⟩,(R u44 Z2151 44),Z3417⟩,⟨⟨(R u65 Z441 65),Z5732,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1410,(R (R (R Z7488 u16 16) u64 64) u80 80),Z1410,Z1410⟩,(R u45 Z2336 45),Z3765⟩,⟨⟨(R u44 Z585 44),Z6218,(R u44 Z585 44),(R u44 Z585 44)⟩,(R u93 Z1580 93),(R u49 Z2587 49),(R (R Z4885 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z5123 u56 56) u120 120),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1122,Z6738,Z1122,Z1122⟩,(R Z1870 u108 108),(R u60 (R u44 Z3072 44) 60)⟩,⟨⟨(R u39 Z310 39),(R (R (R (R Z5369 u20 20) u56 56) u84 84) u120 120),(R u39 Z310 39),(R u39 Z310 39)⟩,⟨(R u93 Z1293 93),(R (R Z7399 u16 16) u80 80),(R u93 Z1293 93),(R u93 Z1293 93)⟩,(R u44 Z2191 44),Z3496⟩,⟨⟨Z496,Z5974,Z496,Z496⟩,(R Z1460 u84 84),(R u109 Z2409 109),Z3873⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z6310 u16 16) u80 80),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,Z1641,(R (R Z2675 u120 120) u124 124),Z4931⟩⟩,⟨⟨⟨Z146,(R (R Z5193 u20 20) u84 84),Z146,Z146⟩,⟨Z1146,Z6848,Z1146,Z1146⟩,(R u102 Z1968 102),(R u127 (R Z3261 u125 125) 127)⟩,⟨⟨(R Z352 u103 103),Z5452,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1348,(R (R Z7426 u16 16) u80 80),Z1348,Z1348⟩,(R u60 (R u44 Z2245 44) 60),Z3594⟩,⟨⟨Z512,Z6050,Z512,Z512⟩,(R u93 Z1493 93),(R u113 Z2506 113),Z4749⟩,⟨⟨Z768,Z6386,Z768,Z768⟩,(R u102 Z1751 102),(R u102 Z2777 102),Z4967⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z5038 u56 56) u120 120),Z35,Z35⟩,⟨Z953,Z6502,Z953,Z953⟩,Z1825,(R u60 Z2962 60)⟩,⟨⟨(R u1 Z195 1),(R (R Z5254 u56 56) u120 120),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1193,(R (R Z7071 u16 16) u80 80),Z1193,Z1193⟩,(R u102 Z2067 102),Z3353⟩,⟨⟨Z392,Z5601,Z392,Z392⟩,⟨Z1391,(R (R Z7459 u16 16) u80 80),Z1391,Z1391⟩,(R u109 Z2317 109),Z3651⟩,⟨⟨Z560,Z6154,Z560,Z560⟩,(R u93 Z1532 93),(R u113 Z2552 113),(R (R Z4822 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5075 u20 20) u84 84),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u93 Z1083 93),Z6606,(R u93 Z1083 93),(R u93 Z1083 93)⟩,Z1848,(R u127 Z3038 127)⟩,⟨⟨Z284,(R (R Z5329 u20 20) u84 84),Z284,Z284⟩,⟨Z1235,(R (R Z7196 u16 16) u80 80),Z1235,Z1235⟩,Z2171,Z3451⟩,⟨⟨Z471,Z5741,Z471,Z471⟩,⟨Z1414,Z7553,Z1414,Z1414⟩,(R u109 Z2358 109),Z3799⟩,⟨⟨Z605,Z6246,Z605,Z605⟩,(R u93 Z1590 93),(R u113 Z2602 113),(R (R Z4905 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z5136,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1131,(R (R Z6781 u16 16) u80 80),Z1131,Z1131⟩,(R u109 (R u102 Z1906 102) 109),(R Z3181 u64 64)⟩,⟨⟨Z328,(R (R Z5398 u20 20) u84 84),Z328,Z328⟩,⟨Z1321,(R (R Z7409 u16 16) u80 80),Z1321,Z1321⟩,Z2209,Z3505⟩,⟨⟨Z500,Z5994,Z500,Z500⟩,(R (R Z1464 u84 84) u124 124),(R u109 Z2421 109),Z3878⟩,⟨⟨Z714,(R (R Z6330 u16 16) u80 80),Z714,Z714⟩,(R Z1655 u80 80),(R (R (R Z2680 u84 84) u120 120) u124 124),(R (R Z4940 u20 20) u84 84)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z5197 u20 20) u84 84),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1155,(R (R Z6886 u16 16) u80 80),Z1155,Z1155⟩,(R u102 Z1972 102),(R u127 Z3300 127)⟩,⟨⟨Z357,(R (R Z5490 u56 56) u120 120),Z357,Z357⟩,⟨Z1354,(R (R Z7431 u16 16) u80 80),Z1354,Z1354⟩,(R u60 (R u44 Z2252 44) 60),Z3615⟩,⟨⟨Z528,Z6066,Z528,Z528⟩,Z1500,(R u113 Z2512 113),(R (R Z4768 u20 20) u84 84)⟩,⟨⟨(R Z774 u80 80),Z6402,(R Z774 u80 80),(R Z774 u80 80)⟩,Z1765,(R Z2782 u120 120),(R (R Z4975 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R (R Z5052 u56 56) u120 120),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z960 u17 17) u20 20),Z6534,(R (R Z960 u17 17) u20 20),(R (R Z960 u17 17) u20 20)⟩,(R u44 Z1829 44),Z2982⟩,⟨⟨(R u65 Z233 65),(R (R Z5273 u56 56) u120 120),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1198,(R (R Z7076 u16 16) u80 80),Z1198,Z1198⟩,(R u109 Z2110 109),Z3366⟩,⟨⟨Z402,Z5656,Z402,Z402⟩,⟨Z1395,(R (R Z7466 u16 16) u80 80),Z1395,Z1395⟩,(R u109 Z2322 109),Z3726⟩,⟨⟨Z567,(R (R Z6174 u16 16) u80 80),Z567,Z567⟩,(R u93 Z1536 93),(R u113 Z2556 113),Z4838⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5090,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1102,Z6690,Z1102,Z1102⟩,Z1856,(R Z3049 u124 124)⟩,⟨⟨Z290,(R (R (R (R Z5336 u20 20) u56 56) u84 84) u120 120),Z290,Z290⟩,⟨(R (R Z1252 u84 84) u120 120),Z7239,(R (R Z1252 u84 84) u120 120),(R (R Z1252 u84 84) u120 120)⟩,Z2182,Z3460⟩,⟨⟨Z480,(R (R Z5784 u56 56) u120 120),Z480,Z480⟩,⟨(R u60 Z1423 60),Z7688,(R u60 Z1423 60),(R u60 Z1423 60)⟩,(R u109 Z2362 109),Z3816⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z6270,(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,(R u127 (R u93 Z1594 93) 127),(R u113 Z2612 113),Z4914⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z5144 u56 56) u120 120),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1137,(R (R Z6785 u16 16) u80 80),Z1137,Z1137⟩,(R u102 Z1956 102),(R Z3208 u125 125)⟩,⟨⟨Z334,(R (R (R (R Z5408 u20 20) u56 56) u84 84) u120 120),Z334,Z334⟩,⟨Z1329,(R (R Z7415 u16 16) u80 80),Z1329,Z1329⟩,Z2232,Z3546⟩,⟨⟨Z504,Z6018,Z504,Z504⟩,(R u29 Z1483 29),Z2469,Z4734⟩,⟨⟨(R Z720 u80 80),(R (R Z6343 u16 16) u80 80),(R Z720 u80 80),(R Z720 u80 80)⟩,Z1712,(R u113 Z2719 113),(R (R Z4946 u20 20) u84 84)⟩⟩,⟨⟨⟨Z172,Z5211,Z172,Z172⟩,⟨Z1169,(R (R Z6935 u16 16) u80 80),Z1169,Z1169⟩,(R u102 Z1976 102),Z3318⟩,⟨⟨Z365,(R (R Z5504 u56 56) u120 120),Z365,Z365⟩,⟨Z1359,(R (R Z7436 u16 16) u80 80),Z1359,Z1359⟩,(R u60 (R u44 Z2256 44) 60),Z3619⟩,⟨⟨Z539,Z6090,Z539,Z539⟩,(R u29 Z1504 29),(R u49 Z2524 49),(R (R Z4780 u56 56) u120 120)⟩,⟨⟨(R (R Z905 u17 17) u20 20),Z6426,(R (R Z905 u17 17) u20 20),(R (R Z905 u17 17) u20 20)⟩,(R (R Z1812 u97 97) u103 103),(R (R Z2836 u103 103) u120 120),(R (R Z4987 u56 56) u120 120)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21062 ok21062)
