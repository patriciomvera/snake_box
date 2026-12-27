import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1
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
private def s36213 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3326231) (lf 9003074058645175894072) (lf 57349)) (node (lf 253979) (lf 109962102161480) (lf 253979) (lf 253979)) (node (lf 1515577) (lf 954863182198259742) (lf 1515577) (lf 1515577)) (node (lf 1810643) (lf 1098963531296833558) (lf 1810643) (lf 1810643))) (node (node (lf 1188989885655097348) (lf 3293511) (lf 1188989885655097348) (lf 1188989885655097348)) (node (lf 30239724199943) (lf 112159850332190) (lf 30239724199943) (lf 30239724199943)) (node (lf 4362592287) (lf 117659287601196) (lf 4362592287) (lf 4362592287)) (node (lf 1925349) (lf 1098987171132375110) (lf 1925349) (lf 1925349))) (node (node (lf 96216999387271) (lf 109962102702152) (lf 96216999387271) (lf 96216999387271)) (node (lf 90673421238059478307651596) (lf 6715317487938654404632) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 5436416009) (lf 117659958689846) (lf 5436416009) (lf 5436416009)) (node (lf 13429788191944845590572) (lf 1153055654421626892) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 7822122132367603810436) (lf 783720904101576748) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 16308936883) (lf 138548666662936) (lf 16308936883) (lf 16308936883)) (node (lf 123159329734800) (lf 747682759421771784) (lf 123159329734800) (lf 123159329734800)) (node (lf 860217) (lf 936839987327189024) (lf 860217) (lf 860217)))) (node (node (node (lf 1335435) (lf 3227941) (lf 1153056760375722092) (lf 1335435)) (node (lf 846763051944411276) (lf 138549404860494) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 12416639129) (lf 13690830878) (lf 12416639129) (lf 12416639129)) (node (lf 8389369941) (lf 129750627352608) (lf 8389369941) (lf 8389369941))) (node (node (lf 7379382255801213173892) (lf 3539291) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 12416508069) (lf 819750799357165614) (lf 12416508069) (lf 12416508069)) (node (lf 11806208975238779502624) (lf 11677581358) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 7852564517) (lf 1108015261108060268) (lf 7852564517) (lf 7852564517))) (node (node (lf 114910844559497) (lf 810731500307120152) (lf 114910844559497) (lf 114910844559497)) (node (lf 26941189349391) (lf 954846689523646488) (lf 26941189349391) (lf 26941189349391)) (node (lf 5302214667) (lf 8265096213702441074752) (lf 5302214667) (lf 5302214667)) (node (lf 1648378493627318318) (lf 9002686729286012026900) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 84023517438318590189256710) (lf 11543273516) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 93091568025198314593337380) (lf 7084333436405832597532) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14832803989) (lf 76974068596748) (lf 14832803989) (lf 14832803989)) (node (lf 1139544861982818492) (lf 1107986671322202144) (lf 1139544861982818492) (lf 1139544861982818492)))) (node (node (node (lf 1155205) (lf 3506479) (lf 1155205) (lf 1155205)) (node (lf 53330676293663) (lf 16912449603) (lf 53330676293663) (lf 53330676293663)) (node (lf 1564851) (lf 95669054717996) (lf 1564851) (lf 1564851)) (node (lf 6510338135) (lf 1071946879522947108) (lf 6510338135) (lf 6510338135))) (node (node (lf 9887652997285959254020) (lf 3162479) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 15637815433) (lf 864791193677463606) (lf 15637815433) (lf 15637815433)) (node (lf 13758963845) (lf 8265006135112823734324) (lf 13758963845) (lf 13758963845)) (node (lf 7449927751) (lf 792708304429383688) (lf 7449927751) (lf 7449927751))) (node (node (lf 12013723795) (lf 1134996726496591896) (lf 12013723795) (lf 12013723795)) (node (lf 131403384971431) (lf 9297969744653746339864) (lf 131403384971431) (lf 131403384971431)) (node (lf 114912724082829) (lf 9298113886230101524552) (lf 114912724082829) (lf 114912724082829)) (node (lf 8389566517) (lf 9002839851673342902292) (lf 8389566517) (lf 8389566517))) (node (node (lf 1253401) (lf 864790095440904244) (lf 1253401) (lf 1253401)) (node (lf 9002839869819446395028) (lf 10469621788) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 135804116066455) (lf 738675560569667598) (lf 135804116066455) (lf 135804116066455)) (node (lf 3162371) (lf 140753326932000) (lf 3162371) (lf 3162371)))) (node (node (node (lf 10134560903) (lf 3359035) (lf 10134560903) (lf 10134560903)) (node (lf 1351717) (lf 85771570888732) (lf 1351717) (lf 1351717)) (node (lf 8389107757) (lf 105564659515436) (lf 8389107757) (lf 8389107757)) (node (lf 141302345490641) (lf 1044931880975925296) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 112710479093893) (lf 3506557) (lf 112710479093893) (lf 112710479093893)) (node (lf 15771984011) (lf 112159850348620) (lf 15771984011) (lf 15771984011)) (node (lf 98531217821735768159698950) (lf 138550545711156) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1621353597059760200) (lf 8560226073697495678984) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 99516071190675) (lf 94568939094046) (lf 99516071190675) (lf 99516071190675)) (node (lf 106114751783085) (lf 109961363914776) (lf 106114751783085) (lf 106114751783085)) (node (lf 61028197523471) (lf 16912449614) (lf 61028197523471) (lf 61028197523471)) (node (lf 2023543) (lf 7674584207470803320854) (lf 2023543) (lf 2023543))) (node (node (lf 31338296188937) (lf 1135007172595253302) (lf 31338296188937) (lf 31338296188937)) (node (lf 93696104730989123407757334) (lf 864786790262095902) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 794709) (lf 936833944576983060) (lf 794709) (lf 794709)) (node (lf 3457291) (lf 9076734923155465437220) (lf 3457291) (lf 3457291))))) (node (node (node (node (lf 90119) (lf 3473693) (lf 8560226107782356140102) (lf 90119)) (node (lf 1286173) (lf 1135017065582231619) (lf 1286173) (lf 1286173)) (node (lf 35737953558553) (lf 918839882200645662) (lf 35737953558553) (lf 35737953558553)) (node (lf 1827019) (lf 91269867290656) (lf 1827019) (lf 1827019))) (node (node (lf 10268778631) (lf 3457357) (lf 10268778631) (lf 10268778631)) (node (lf 10847144912192639614982) (lf 123154966773790) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 12953575607) (lf 7379517380278345973806) (lf 12953575607) (lf 12953575607)) (node (lf 1990887) (lf 1062963871671484496) (lf 1990887) (lf 1990887))) (node (node (lf 95667176464522) (lf 117657408553027) (lf 95667176464522) (lf 95667176464522)) (node (lf 97318390243469) (lf 702645109988229144) (lf 97318390243469) (lf 97318390243469)) (node (lf 15638012103) (lf 7822320312737077985344) (lf 15638012103) (lf 15638012103)) (node (lf 130307900154029) (lf 1062927584633028622) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 7822230220957885309060) (lf 864785697394393132) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 8929043885775664726162) (lf 900805692213149724) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 14430150867) (lf 936833943771676680) (lf 14430150867) (lf 14430150867)) (node (lf 2072701) (lf 140748628738080) (lf 2072701) (lf 2072701)))) (node (node (node (lf 872488965) (lf 3211559) (lf 872488965) (lf 872488965)) (node (lf 8117414155484147122316) (lf 14227767331) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12953526425) (lf 639006) (lf 12953526425) (lf 12953526425)) (node (lf 8389369885) (lf 135250333057056) (lf 8389369885) (lf 8389369885))) (node (node (lf 9597722763) (lf 3490145) (lf 9597722763) (lf 9597722763)) (node (lf 11879637129) (lf 95667175931950) (lf 11879637129) (lf 11879637129)) (node (lf 141300197728441) (lf 117659421818926) (lf 141300197728441) (lf 141300197728441)) (node (lf 15638241445) (lf 1108016360619688046) (lf 15638241445) (lf 15638241445))) (node (node (lf 936845489248256140) (lf 864774695835664408) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 61026184060943) (lf 1134990677302820888) (lf 61026184060943) (lf 61026184060943)) (node (lf 128656552321162) (lf 9298122889031309770816) (lf 128656552321162) (lf 128656552321162)) (node (lf 16040911023) (lf 828743699054985236) (lf 16040911023) (lf 16040911023))) (node (node (lf 118207768879251) (lf 864786796906020910) (lf 118207768879251) (lf 118207768879251)) (node (lf 101716973740181) (lf 8264961085922410414108) (lf 101716973740181) (lf 101716973740181)) (node (lf 5839151175) (lf 828747552983023628) (lf 5839151175) (lf 5839151175)) (node (lf 17248936127) (lf 1107994367903711264) (lf 17248936127) (lf 17248936127)))) (node (node (node (lf 1105927) (lf 3309873) (lf 1105927) (lf 1105927)) (node (lf 53330676293657) (lf 783709907710230552) (lf 53330676293657) (lf 53330676293657)) (node (lf 1466523) (lf 810742496161595436) (lf 1466523) (lf 1466523)) (node (lf 6376054815) (lf 792724804284579878) (lf 6376054815) (lf 6376054815))) (node (node (lf 95117487743115) (lf 3252619) (lf 95117487743115) (lf 95117487743115)) (node (lf 1044931881714614408) (lf 918839886764146752) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 15369674957) (lf 109963242962996) (lf 15369674957) (lf 15369674957)) (node (lf 6912794663) (lf 1044909887320227848) (lf 6912794663) (lf 6912794663))) (node (node (lf 15944596496403) (lf 783715955829489692) (lf 15944596496403) (lf 15944596496403)) (node (lf 8781505959783715651750) (lf 9297978751853001097240) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 15906513101) (lf 138551887888456) (lf 15906513101) (lf 15906513101)) (node (lf 139104664576181) (lf 1153055654958497812) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1677910037) (lf 954862082686738484) (lf 1677910037) (lf 1677910037)) (node (lf 31339772796951) (lf 8265105201110486532124) (lf 31339772796951) (lf 31339772796951)) (node (lf 1108003719927611542) (lf 936833944174329870) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3227907) (lf 140753863868448) (lf 3227907) (lf 3227907)))) (node (node (node (lf 11208351879) (lf 3506491) (lf 11208351879) (lf 11208351879)) (node (lf 10773348923200854310916) (lf 900805697045331996) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 12953559197) (lf 8265042159511796252716) (lf 12953559197) (lf 12953559197)) (node (lf 140752589668572) (lf 1107982275759226928) (lf 140752589668572) (lf 140752589668572))) (node (node (lf 7526974222789667537028) (lf 109962102112323) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 26941055131661) (lf 116557896908878) (lf 26941055131661) (lf 26941055131661)) (node (lf 117661167575174) (lf 8265006136212335362102) (lf 117661167575174) (lf 117661167575174)) (node (lf 7449976939) (lf 1153051256106614792) (lf 7449976939) (lf 7449976939))) (node (node (lf 117110136283283) (lf 100066497314846) (lf 117110136283283) (lf 117110136283283)) (node (lf 106114751783057) (lf 112160387203096) (lf 106114751783057) (lf 106114751783057)) (node (lf 44535523156041) (lf 138552693194836) (lf 44535523156041) (lf 44535523156041)) (node (lf 16577880247) (lf 8560226081394077073430) (lf 16577880247) (lf 16577880247))) (node (node (lf 84122774184073) (lf 918839882200670272) (lf 84122774184073) (lf 84122774184073)) (node (lf 135802102669479) (lf 1008901980485435422) (lf 135802102669479) (lf 135802102669479)) (node (lf 794697) (lf 1098963531162615828) (lf 794697) (lf 794697)) (node (lf 3195149) (lf 1153055656032239652) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 1106053) (lf 3408159) (lf 9003074071839315427408) (lf 1106053)) (node (lf 51129505521677) (lf 13691543628) (lf 51129505521677) (lf 51129505521677)) (node (lf 4362543157) (lf 12885426206) (lf 4362543157) (lf 4362543157)) (node (lf 1663131) (lf 108862053597216) (lf 1663131) (lf 1663131))) (node (node (lf 9731907717) (lf 3178833) (lf 9731907717) (lf 9731907717)) (node (lf 12282290311) (lf 810742500590780460) (lf 12282290311) (lf 12282290311)) (node (lf 1564855) (lf 7822284274044454305838) (lf 1564855) (lf 1564855)) (node (lf 1990819) (lf 1071984265065775208) (lf 1990819) (lf 1990819))) (node (node (lf 97316511015053) (lf 1179715) (lf 97316511015053) (lf 97316511015053)) (node (lf 6936768500368374268044) (lf 85772107743256) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 128106595147913) (lf 9298059838636526469184) (lf 128106595147913) (lf 128106595147913)) (node (lf 139104127393965) (lf 7674584203072756809742) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 47830836387863) (lf 94568939372588) (lf 47830836387863) (lf 47830836387863)) (node (lf 64325255864371) (lf 1008892084880654364) (lf 64325255864371) (lf 64325255864371)) (node (lf 14430134419) (lf 1071931486360158216) (lf 14430134419) (lf 14430134419)) (node (lf 114852565098911132447113276) (lf 1071953475719790624) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 2483134469) (lf 3326247) (lf 2483134469) (lf 2483134469)) (node (lf 86441664369572614550798358) (lf 14362001443) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 516139) (lf 14227767326) (lf 516139) (lf 516139)) (node (lf 15101304989) (lf 747687708499165220) (lf 15101304989) (lf 15101304989))) (node (node (lf 13624270987) (lf 3309923) (lf 13624270987) (lf 13624270987)) (node (lf 15637733513) (lf 864790094165835828) (lf 15637733513) (lf 15637733513)) (node (lf 1153027620231151800) (lf 7379517383576880857140) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 2007269) (lf 6493920521460625080328) (lf 2007269) (lf 2007269))) (node (node (lf 1543675923) (lf 954852741401444376) (lf 1543675923) (lf 1543675923)) (node (lf 91276186993368266130636814) (lf 94568200896536) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 12249124504285802504266) (lf 112163608428616) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 16577896691) (lf 140747420729364) (lf 16577896691) (lf 16577896691))) (node (node (lf 118209782145171) (lf 954858789453594670) (lf 118209782145171) (lf 118209782145171)) (node (lf 134702859493557) (lf 7822284264148849655836) (lf 134702859493557) (lf 134702859493557)) (node (lf 47834326425623) (lf 1062934733606715404) (lf 47834326425623) (lf 47834326425623)) (node (lf 140753998954686) (lf 1071971067906097184) (lf 140753998954686) (lf 140753998954686)))) (node (node (node (lf 4764803079) (lf 3391797) (lf 4764803079) (lf 4764803079)) (node (lf 303139) (lf 900803498022076440) (lf 303139) (lf 303139)) (node (lf 4362575925) (lf 9297969755648862617644) (lf 4362575925) (lf 4362575925)) (node (lf 1827031) (lf 1062940781927301158) (lf 1827031) (lf 1827031))) (node (node (lf 112711552835723) (lf 3539321) (lf 112711552835723) (lf 112711552835723)) (node (lf 1400875) (lf 12886081600) (lf 1400875) (lf 1400875)) (node (lf 125358017413252) (lf 112162266251316) (lf 125358017413252) (lf 125358017413252)) (node (lf 15638257831) (lf 7674584199774221926408) (lf 15638257831) (lf 15638257831))) (node (node (lf 46731190542357) (lf 864776894858919964) (lf 46731190542357) (lf 46731190542357)) (node (lf 8781505959233624260750) (lf 7822284261949826400280) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14832738445) (lf 117661435084876) (lf 14832738445) (lf 14832738445)) (node (lf 139104664330421) (lf 828744798566613014) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 1677910025) (lf 1135006073083625524) (lf 1677910025) (lf 1677910025)) (node (lf 65424767508503) (lf 810742494416699422) (lf 65424767508503) (lf 65424767508503)) (node (lf 5839167513) (lf 1098963530759962638) (lf 5839167513) (lf 5839167513)) (node (lf 3514795) (lf 9002803831672416895012) (lf 3514795) (lf 3514795)))) (node (node (node (lf 13356032135) (lf 3408193) (lf 13356032135) (lf 13356032135)) (node (lf 15369347237) (lf 10470162460) (lf 15369347237) (lf 15369347237)) (node (lf 16980091061) (lf 112161729380396) (lf 16980091061) (lf 16980091061)) (node (lf 843877) (lf 1044936279022436408) (lf 843877) (lf 843877))) (node (node (lf 7527046286980976582788) (lf 10939924510) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 33538393350181) (lf 1008922874427998292) (lf 33538393350181) (lf 33538393350181)) (node (lf 1646665) (lf 109963377180726) (lf 1646665) (lf 1646665)) (node (lf 15906726091) (lf 1062926485121400844) (lf 15906726091) (lf 15906726091))) (node (node (lf 99516071190661) (lf 10939383838) (lf 99516071190661) (lf 99516071190661)) (node (lf 12953460881) (lf 1134990677303214104) (lf 12953460881) (lf 12953460881)) (node (lf 1513254010252525640) (lf 129752774959212) (lf 1513254010252525640) (lf 1513254010252525640)) (node (lf 1112522164304265398) (lf 792723697592205344) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 828746454143238280) (lf 963875884313002048) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 105015642742935) (lf 864790088797028382) (lf 105015642742935) (lf 105015642742935)) (node (lf 12691792315561036808216) (lf 747682760361295894) (lf 12691792315561036808216) (lf 12691792315561036808216)) (node (lf 3244303) (lf 8707691961886615994416) (lf 3244303) (lf 3244303))))) (node (node (node (node (lf 1138823) (lf 3522847) (lf 9003083094431732973676) (lf 1138823)) (node (lf 85837127663781805736280084) (lf 116553870327875) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 12416639157) (lf 13422362654) (lf 12416639157) (lf 12416639157)) (node (lf 6510321741) (lf 114357464334368) (lf 6510321741) (lf 6510321741))) (node (node (lf 10268844169) (lf 3277145) (lf 10268844169) (lf 10268844169)) (node (lf 127005875364007) (lf 94567664304172) (lf 127005875364007) (lf 127005875364007)) (node (lf 35737953509409) (lf 9298059828740921819182) (lf 35737953509409) (lf 35737953509409)) (node (lf 7852597349) (lf 1071986464089030764) (lf 7852597349) (lf 7852597349))) (node (node (lf 114910844559503) (lf 83567380250648) (lf 114910844559503) (lf 114910844559503)) (node (lf 8707709974640019669132) (lf 819738698689265688) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 128107132035209) (lf 112163071557696) (lf 128107132035209) (lf 128107132035209)) (node (lf 1135037413930401964) (lf 8560226076996030562318) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 30238650327047) (lf 963864889196724268) (lf 30238650327047) (lf 30238650327047)) (node (lf 64325255864357) (lf 7379472334386467536924) (lf 64325255864357) (lf 64325255864357)) (node (lf 12544308438262509879316) (lf 698136016963354636) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 1153060609204256988) (lf 936849882931986464) (lf 1153060609204256988) (lf 1153060609204256988)))) (node (node (node (lf 11074084997) (lf 3440941) (lf 11074084997) (lf 11074084997)) (node (lf 35736342749213) (lf 15033720928) (lf 35736342749213) (lf 35736342749213)) (node (lf 1564861) (lf 1135024762163740702) (lf 1564861) (lf 1564861)) (node (lf 16980353229) (lf 1044925283906158628) (lf 16980353229) (lf 16980353229))) (node (node (lf 24740957888523) (lf 3342697) (lf 24740957888523) (lf 24740957888523)) (node (lf 15637880997) (lf 954862086713409588) (lf 15637880997) (lf 15637880997)) (node (lf 581699) (lf 7527136372163099492404) (lf 581699) (lf 581699)) (node (lf 7449944167) (lf 675614713043927048) (lf 7449944167) (lf 7449944167))) (node (node (lf 82814444134824463330082835) (lf 1008895936929988632) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 131403519221927) (lf 7084360455804573614104) (lf 131403519221927) (lf 131403519221927)) (node (lf 12249124504285601153036) (lf 1135017065582280776) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 1108019665060905138) (lf 1153011674492731412) (lf 1108019665060905138) (lf 1108019665060905138))) (node (node (lf 963870386017198226) (lf 11678277678) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 134702322458773) (lf 9298023790048298139676) (lf 134702322458773) (lf 134702322458773)) (node (lf 135804116164759) (lf 140747891376140) (lf 135804116164759) (lf 135804116164759)) (node (lf 17249050817) (lf 1099005860212703264) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 2617434119) (lf 3359031) (lf 2617434119) (lf 2617434119)) (node (lf 1351843) (lf 963853892805378072) (lf 1351843) (lf 1351843)) (node (lf 4094074925) (lf 7527136367765052981292) (lf 4094074925) (lf 4094074925)) (node (lf 6510321745) (lf 140748629696550) (lf 6510321745) (lf 6510321745))) (node (node (lf 95118293082253) (lf 3391869) (lf 95118293082253) (lf 95118293082253)) (node (lf 11611234443) (lf 963880281084444744) (lf 11611234443) (lf 11611234443)) (node (lf 47834058006599) (lf 116560312827956) (lf 47834058006599) (lf 47834058006599)) (node (lf 16577781959) (lf 1153018270757289992) (lf 16577781959) (lf 16577781959))) (node (node (lf 83418980732527781374738436) (lf 1008895937198424092) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1369129474381430828) (lf 9298023787849274884120) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 52232238784583) (lf 14227767374) (lf 52232238784583) (lf 52232238784583)) (node (lf 1135041812513849524) (lf 1062931982679539734) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 2214797333) (lf 918834384642531382) (lf 2214797333) (lf 2214797333)) (node (lf 93694038668630720082395158) (lf 94563234840606) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 712777) (lf 738675560972320788) (lf 712777) (lf 712777)) (node (lf 3227913) (lf 8560226089090658467876) (lf 3227913) (lf 3227913)))) (node (node (node (lf 9740205143286557491204) (lf 3547567) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 125906229502117) (lf 98965710602270) (lf 125906229502117) (lf 125906229502117)) (node (lf 9298023808193998979228) (lf 1135001672419491884) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 843843) (lf 936857584546742342) (lf 843843) (lf 843843))) (node (node (lf 43433863667727) (lf 95668451541038) (lf 43433863667727) (lf 43433863667727)) (node (lf 33538124849165) (lf 15033565280) (lf 33538124849165) (lf 33538124849165)) (node (lf 7047028807) (lf 8265096208204882935862) (lf 7047028807) (lf 7047028807)) (node (lf 1071986469458493610) (lf 9002749775282748817420) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 117108525670533) (lf 123156241842206) (lf 117108525670533) (lf 117108525670533)) (node (lf 3691405331) (lf 8265105198911463276568) (lf 3691405331) (lf 3691405331)) (node (lf 114912724066449) (lf 698139315229851656) (lf 114912724066449) (lf 114912724066449)) (node (lf 974905) (lf 1098968476816801824) (lf 974905) (lf 974905))) (node (node (lf 101165338640520) (lf 12885450816) (lf 101165338640520) (lf 101165338640520)) (node (lf 9076653869361651925142) (lf 954862082686615582) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 761883) (lf 936833944711200790) (lf 761883) (lf 761883)) (node (lf 3277077) (lf 9076861030542101807152) (lf 3277077) (lf 3277077)))))) (node (node (node (node (node (lf 90117) (lf 3375389) (lf 9076861034940148318264) (lf 90117)) (node (lf 1286299) (lf 13423108168) (lf 1286299) (lf 1286299)) (node (lf 35737953558581) (lf 1008906378532012062) (lf 35737953558581) (lf 35737953558581)) (node (lf 1810635) (lf 1107970730551590934) (lf 1810635) (lf 1810635))) (node (node (lf 84122371432583) (lf 3342663) (lf 84122371432583) (lf 84122371432583)) (node (lf 56628540203047) (lf 9664315422) (lf 56628540203047) (lf 56628540203047)) (node (lf 4228309039) (lf 123156845821996) (lf 4228309039) (lf 4228309039)) (node (lf 1990885) (lf 1107994370387132486) (lf 1990885) (lf 1990885))) (node (node (lf 783705509597364358) (lf 109960827043907) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 90673421238057828838834188) (lf 7084252369413516525592) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 57729796874249) (lf 123157516910646) (lf 57729796874249) (lf 57729796874249)) (node (lf 13429720636300764741676) (lf 747675606019473422) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 7822230220957885309074) (lf 810742501865848876) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 12282388627) (lf 783712100156686364) (lf 12282388627) (lf 12282388627)) (node (lf 123159329702032) (lf 792718755695558664) (lf 123159329702032) (lf 123159329702032)) (node (lf 1693418338862825528) (lf 1062940778772611104) (lf 1693418338862825528) (lf 1693418338862825528)))) (node (node (node (lf 1335443) (lf 3260709) (lf 1335443) (lf 1335443)) (node (lf 990878240020267148) (lf 138546787237955) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 12953526453) (lf 1135019264605519902) (lf 12953526453) (lf 12953526453)) (node (lf 6241820701) (lf 130852286480416) (lf 6241820701) (lf 6241820701))) (node (node (lf 1138699) (lf 3318163) (lf 1138699) (lf 1138699)) (node (lf 11208532105) (lf 864786795630952494) (lf 11208532105) (lf 11208532105)) (node (lf 11806208975238511067168) (lf 8265096203806836424750) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 15906709733) (lf 1108015258960576620) (lf 15906709733) (lf 15906709733))) (node (node (lf 792713258540826760) (lf 819744752580083736) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 34637904994343) (lf 963853888912605208) (lf 34637904994343) (lf 34637904994343)) (node (lf 15772262603) (lf 116561118134336) (lf 15772262603) (lf 15772262603)) (node (lf 1648378493627121710) (lf 738671705165398036) (lf 1648378493627121710) (lf 1648378493627121710))) (node (node (lf 84023517546404981246148614) (lf 1135001675037114412) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 93091568025198314593337364) (lf 95667980976156) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 16443416725) (lf 738675560435449868) (lf 16443416725) (lf 16443416725)) (node (lf 17249001711) (lf 140749836845088) (lf 17249001711) (lf 17249001711)))) (node (node (node (lf 11074183301) (lf 3178801) (lf 11074183301) (lf 11074183301)) (node (lf 35736342732825) (lf 702645114417414168) (lf 35736342732825) (lf 35736342732825)) (node (lf 1564843) (lf 7084360466799689891884) (lf 1564843) (lf 1564843)) (node (lf 6510338127) (lf 1098968479434702884) (lf 6510338127) (lf 6510338127))) (node (node (lf 9887797112474035109892) (lf 3285391) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 15637880969) (lf 954863186225037366) (lf 15637880969) (lf 15637880969)) (node (lf 15369674953) (lf 105565196386356) (lf 15369674953) (lf 15369674953)) (node (lf 7449927719) (lf 828737101985218568) (lf 7449927719) (lf 7449927719))) (node (node (lf 14161207443) (lf 1134990677303123992) (lf 14161207443) (lf 14161207443)) (node (lf 131403384938639) (lf 7084369463003828371480) (lf 131403384938639) (lf 131403384938639)) (node (lf 15906480331) (lf 117661166649416) (lf 15906480331) (lf 15906480331)) (node (lf 7852433461) (lf 9003074038853966594068) (lf 7852433461) (lf 7852433461))) (node (node (lf 18143619768341) (lf 864790088998453300) (lf 18143619768341) (lf 18143619768341)) (node (lf 9002857884217955877012) (lf 8265096193911231774748) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1108007568553951430) (lf 747682759824424974) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 3187075) (lf 1108016358136594464) (lf 3187075) (lf 3187075)))) (node (node (node (lf 11208302727) (lf 3391803) (lf 11208302727) (lf 11208302727)) (node (lf 29140078338053) (lf 774704907478728732) (lf 29140078338053) (lf 29140078338053)) (node (lf 8389107741) (lf 7527172396562072010796) (lf 8389107741) (lf 8389107741)) (node (lf 141302345474257) (lf 1062946279485440048) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 112711552835717) (lf 3539325) (lf 112711552835717) (lf 112711552835717)) (node (lf 8633859947400709554314) (lf 954875280852942924) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 127008023060679) (lf 7379562420672666271798) (lf 127008023060679) (lf 127008023060679)) (node (lf 15638257865) (lf 8707908112678497615880) (lf 15638257865) (lf 15638257865))) (node (node (lf 117108257235091) (lf 94562496643102) (lf 117108257235091) (lf 117108257235091)) (node (lf 97318524526737) (lf 9298059816646293913624) (lf 97318524526737) (lf 97318524526737)) (node (lf 100948774286038799349235726) (lf 8265105231896812109908) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 7986667575) (lf 9002803823975835500566) (lf 7986667575) (lf 7986667575))) (node (node (lf 2214797321) (lf 1135007169977540662) (lf 2214797321) (lf 2214797321)) (node (lf 135802102669491) (lf 95662746484766) (lf 135802102669491) (lf 135802102669491)) (node (lf 6510256153) (lf 1044920335634071572) (lf 6510256153) (lf 6510256153)) (node (lf 3490059) (lf 1153035864822644772) (lf 3490059) (lf 3490059))))) (node (node (node (node (lf 548871) (lf 3490077) (lf 8707908146763358076998) (lf 548871)) (node (lf 18143888187405) (lf 112161125417036) (lf 18143888187405) (lf 18143888187405)) (node (lf 4362543159) (lf 105558351282206) (lf 4362543159) (lf 4362543159)) (node (lf 1826971) (lf 96767425511456) (lf 1826971) (lf 1826971))) (node (node (lf 110511187370119) (lf 3359055) (lf 110511187370119) (lf 110511187370119)) (node (lf 12282355879) (lf 1179678) (lf 12282355879) (lf 12282355879)) (node (lf 12953575599) (lf 819750794927980590) (lf 12953575599) (lf 12953575599)) (node (lf 1892515) (lf 1071971070926241872) (lf 1892515) (lf 1892515))) (node (node (lf 95667176464518) (lf 123156242235488) (lf 95667176464518) (lf 95667176464518)) (node (lf 130304007577741) (lf 7822122132363240767512) (lf 130304007577741) (lf 130304007577741)) (node (lf 13490512009) (lf 7896107289032050409536) (lf 13490512009) (lf 13490512009)) (node (lf 139104127590605) (lf 1071934784021987342) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 1237015) (lf 900814494413422636) (lf 1237015) (lf 1237015)) (node (lf 1482805) (lf 85767141703708) (lf 1482805) (lf 1482805)) (node (lf 16309199059) (lf 1044920334828765192) (lf 16309199059) (lf 16309199059)) (node (lf 14020088513050675347516) (lf 891809487940616224) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 1409359877) (lf 3227943) (lf 1409359877) (lf 1409359877)) (node (lf 18144022421519) (lf 14228414548) (lf 18144022421519) (lf 18144022421519)) (node (lf 864792845495992472) (lf 138546787237918) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 15101305045) (lf 135248185573408) (lf 15101305045) (lf 15101305045))) (node (node (lf 11476770955) (lf 3514795) (lf 11476770955) (lf 11476770955)) (node (lf 15637815463) (lf 963865987433283630) (lf 15637815463) (lf 15637815463)) (node (lf 141300197695665) (lf 123156980039726) (lf 141300197695665) (lf 141300197695665)) (node (lf 16443613413) (lf 140753461534830) (lf 16443613413) (lf 16443613413))) (node (node (lf 936845489248256136) (lf 900809545872900120) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 25841409253391) (lf 7379472332187444281368) (lf 25841409253391) (lf 25841409253391)) (node (lf 1679437) (lf 123158187999296) (lf 1679437) (lf 1679437)) (node (lf 131407344877742) (lf 1062930883167911956) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 100615582834823) (lf 900815593925050414) (lf 100615582834823) (lf 100615582834823)) (node (lf 134702591025331) (lf 100066027552796) (lf 134702591025331) (lf 134702591025331)) (node (lf 7986667591) (lf 891797947766325260) (lf 7986667591) (lf 7986667591)) (node (lf 17248805055) (lf 140750776483872) (lf 17248805055) (lf 17248805055)))) (node (node (node (lf 1006706695) (lf 3195187) (lf 1006706695) (lf 1006706695)) (node (lf 10625756967207516225560) (lf 810731505474502680) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 1400987) (lf 7822230229749414133804) (lf 1400987) (lf 1400987)) (node (lf 6375989279) (lf 891803996086911014) (lf 6375989279) (lf 6375989279))) (node (node (lf 112709673787531) (lf 3342711) (lf 112709673787531) (lf 112709673787531)) (node (lf 1044936279761125512) (lf 105562780581952) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 14295867525) (lf 9298059832039456702516) (lf 14295867525) (lf 14295867525)) (node (lf 16040927463) (lf 1062924286098145288) (lf 16040927463) (lf 16040927463))) (node (node (lf 46731190509587) (lf 810737553593761820) (lf 46731190509587) (lf 46731190509587)) (node (lf 8781442908838841073806) (lf 7379562404179991855128) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 14027432077) (lf 13690847308) (lf 14027432077) (lf 14027432077)) (node (lf 134706483601589) (lf 738672804677025814) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 18143619768329) (lf 1008905283517022260) (lf 18143619768329) (lf 18143619768329)) (node (lf 34638441930791) (lf 117658213859356) (lf 34638441930791) (lf 34638441930791)) (node (lf 1108007568553853078) (lf 1044920335231418382) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 3260675) (lf 140753998102560) (lf 3260675) (lf 3260675)))) (node (node (node (lf 13355835527) (lf 3522875) (lf 13355835527) (lf 13355835527)) (node (lf 10773348927598900822020) (lf 85771571281948) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 16980123837) (lf 109962706092076) (lf 16980123837) (lf 16980123837)) (node (lf 1153045214564942032) (lf 140749300785200) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 7527046280383705464964) (lf 89620399390744) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 24741897609229) (lf 117657408553038) (lf 24741897609229) (lf 24741897609229)) (node (lf 126457260597382) (lf 105565330604086) (lf 126457260597382) (lf 126457260597382)) (node (lf 7315742763) (lf 9002677717688710758412) (lf 7315742763) (lf 7315742763))) (node (node (lf 86321931657349) (lf 105564055535646) (lf 86321931657349) (lf 86321931657349)) (node (lf 12953460909) (lf 954846689524039704) (lf 12953460909) (lf 12953460909)) (node (lf 53331750412365) (lf 123159664394326) (lf 53331750412365) (lf 53331750412365)) (node (lf 16577781975) (lf 9003074039953478221846) (lf 16577781975) (lf 16577781975))) (node (node (lf 101715094462613) (lf 105558351306816) (lf 101715094462613) (lf 101715094462613)) (node (lf 135802102669463) (lf 11677319198) (lf 135802102669463) (lf 135802102669463)) (node (lf 6510157849) (lf 85222217744406) (lf 6510157849) (lf 6510157849)) (node (lf 3244301) (lf 9002803832771928522790) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 1138821) (lf 3440927) (lf 9076861048134287851600) (lf 1138821)) (node (lf 51129237020685) (lf 13690830915) (lf 51129237020685) (lf 51129237020685)) (node (lf 3825639449) (lf 1135012667535654942) (lf 3825639449) (lf 3825639449)) (node (lf 999920077649821850) (lf 108859906113568) (lf 999920077649821850) (lf 999920077649821850))) (node (node (lf 110510650499205) (lf 3244369) (lf 110510650499205) (lf 110510650499205)) (node (lf 15503646887) (lf 864785696119324716) (lf 15503646887) (lf 15503646887)) (node (lf 1564847) (lf 105564793733166) (lf 1564847) (lf 1564847)) (node (lf 1089999768121016482) (lf 1099005862830047336) (lf 1089999768121016482) (lf 1089999768121016482))) (node (node (lf 114908697059469) (lf 138549405024380) (lf 114908697059469) (lf 114908697059469)) (node (lf 8707709976289488486564) (lf 9297861658262689251352) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 15638077641) (lf 918839882334961728) (lf 15638077641) (lf 15638077641)) (node (lf 1135037413930598604) (lf 8781388847497343172622) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 47832447000599) (lf 94563235029036) (lf 47832447000599) (lf 47832447000599)) (node (lf 29140480991253) (lf 10469228572) (lf 29140480991253) (lf 29140480991253)) (node (lf 1744981) (lf 1098963530357309448) (lf 1744981) (lf 1744981)) (node (lf 141304224719085) (lf 1098975073886666784) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 2483200005) (lf 3244331) (lf 2483200005) (lf 2483200005)) (node (lf 86441664369572614550798350) (lf 14362632278) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 1007679) (lf 1135023662652096542) (lf 1007679) (lf 1007679)) (node (lf 14832804045) (lf 792723704772952100) (lf 14832804045) (lf 14832804045))) (node (node (lf 13624500363) (lf 3178857) (lf 13624500363) (lf 13624500363)) (node (lf 12416589989) (lf 900818891184865332) (lf 12416589989) (lf 12416589989)) (node (lf 1153027620231151792) (lf 8264961099116549947444) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 16443547813) (lf 6789068426640514777096) (lf 16443547813) (lf 16443547813))) (node (node (lf 3422724115) (lf 954846689523949592) (lf 3422724115) (lf 3422724115)) (node (lf 91277957943850287122169894) (lf 783709903281045528) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 12249052440094493458444) (lf 954873077803106376) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 16443662547) (lf 7674584206371291693076) (lf 16443662547) (lf 16443662547))) (node (node (lf 118209782145159) (lf 1008901980485435427) (lf 118209782145159) (lf 118209782145159)) (node (lf 101716973625493) (lf 7896071240443822080028) (lf 101716973625493) (lf 101716973625493)) (node (lf 65426780905495) (lf 1071941932861472780) (lf 65426780905495) (lf 65426780905495)) (node (lf 140753462083774) (lf 1107999865461932064) (lf 140753462083774) (lf 140753462083774)))) (node (node (node (lf 1543626759) (lf 3424565) (lf 1543626759) (lf 1543626759)) (node (lf 319523) (lf 918817896531591192) (lf 319523) (lf 319523)) (node (lf 4362575917) (lf 7084369473998944649260) (lf 4362575917) (lf 4362575917)) (node (lf 1843297) (lf 1071947981182058534) (lf 1843297) (lf 1843297))) (node (node (lf 86321394720901) (lf 3187075) (lf 86321394720901) (lf 86321394720901)) (node (lf 3154485291) (lf 1135012668878323776) (lf 3154485291) (lf 3154485291)) (node (lf 125358554284164) (lf 9298077846437966217268) (lf 125358554284164) (lf 125358554284164)) (node (lf 16577847527) (lf 1153011673687425032) (lf 16577847527) (lf 16577847527))) (node (node (lf 46732801155093) (lf 900809546141335580) (lf 46732801155093) (lf 46732801155093)) (node (lf 1450033) (lf 7896071238244798824472) (lf 1450033) (lf 1450033)) (node (lf 15906480269) (lf 9298122895628379537484) (lf 15906480269) (lf 15906480269)) (node (lf 134705544077493) (lf 891795194289324054) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 3825410071) (lf 1135006070465912884) (lf 3825410071) (lf 3825410071)) (node (lf 30239992635415) (lf 819749693805658142) (lf 30239992635415) (lf 30239992635415)) (node (lf 6510272585) (lf 1107970730014720014) (lf 6510272585) (lf 6510272585)) (node (lf 3547567) (lf 7674674287159932289060) (lf 3547567) (lf 3547567)))) (node (node (node (lf 7305658333200028598407) (lf 3440961) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 12148056197) (lf 1134992877669023772) (lf 12148056197) (lf 12148056197)) (node (lf 12684992669) (lf 9298077842039919706156) (lf 12684992669) (lf 12684992669)) (node (lf 876645) (lf 1062950677531951160) (lf 876645) (lf 876645))) (node (node (lf 1171471) (lf 9664225310) (lf 1171471) (lf 1171471)) (node (lf 26941055082509) (lf 14228258900) (lf 26941055082509) (lf 26941055082509)) (node (lf 5436416071) (lf 8265060179407863906358) (lf 5436416071) (lf 5436416071)) (node (lf 15906726059) (lf 1098955282677235724) (lf 15906726059) (lf 15906726059))) (node (node (lf 117108257235077) (lf 116559171977246) (lf 117108257235077) (lf 117108257235077)) (node (lf 864788446912544912) (lf 7896161310237346398232) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1513262256791076936) (lf 130852286586990) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 7986913385) (lf 891802890870751264) (lf 7986913385) (lf 7986913385))) (node (node (lf 84122707067016) (lf 963875879145463872) (lf 84122707067016) (lf 84122707067016)) (node (lf 135801968320663) (lf 900818886352863262) (lf 135801968320663) (lf 135801968320663)) (node (lf 778333) (lf 792718756635082774) (lf 778333) (lf 778333)) (node (lf 3293455) (lf 1153022671488221232) (lf 3293455) (lf 3293455))))) (node (node (node (node (lf 1204359) (lf 3244321) (lf 9076870070726705397868) (lf 1204359)) (node (lf 85837127663781805736280076) (lf 123156241842254) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 101717107974297) (lf 1135017065582231582) (lf 101717107974297) (lf 101717107974297)) (node (lf 8389402717) (lf 127553751547936) (lf 8389402717) (lf 8389402717))) (node (node (lf 110511187435657) (lf 3359067) (lf 110511187435657) (lf 110511187435657)) (node (lf 127005875298439) (lf 954857688666898476) (lf 127005875298439) (lf 127005875298439)) (node (lf 96716463925156082222497824) (lf 112161863598126) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 7047258149) (lf 1071986461941547116) (lf 7047258149) (lf 7047258149))) (node (node (lf 97316510998665) (lf 774708756306296856) (lf 97316510998665) (lf 97316510998665)) (node (lf 8707709976289488437388) (lf 864774695634059288) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1044949476249747592) (lf 963875879145553984) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 9298226494919463764140) (lf 9003074035555431710734) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 47830836371463) (lf 963864884029186092) (lf 47830836371463) (lf 47830836371463)) (node (lf 64325255864341) (lf 7527046286976412385308) (lf 64325255864341) (lf 64325255864341)) (node (lf 16443416787) (lf 698139315498287116) (lf 16443416787) (lf 16443416787)) (node (lf 1153060609204256956) (lf 1044936275599491104) (lf 1153060609204256956) (lf 1153060609204256956)))) (node (node (node (lf 1122437) (lf 3457325) (lf 1122437) (lf 1122437)) (node (lf 53328528793629) (lf 15033172035) (lf 53328528793629) (lf 53328528793629)) (node (lf 1548467) (lf 15033171998) (lf 1548467) (lf 1548467)) (node (lf 14832738461) (lf 1062939682415673380) (lf 14832738461) (lf 14832738461))) (node (node (lf 42333143932939) (lf 3178861) (lf 42333143932939) (lf 42333143932939)) (node (lf 15637717129) (lf 1008905282241953844) (lf 15637717129) (lf 15637717129)) (node (lf 614467) (lf 864790089736650804) (lf 614467) (lf 614467)) (node (lf 7047274567) (lf 8559964864919107715080) (lf 7047274567) (lf 7047274567))) (node (node (lf 10134659219) (lf 10200834072) (lf 10134659219) (lf 10134659219)) (node (lf 131404458762415) (lf 7379508360984463310872) (lf 131404458762415) (lf 131404458762415)) (node (lf 12249124504285802504204) (lf 7896161336625625464904) (lf 12249124504285802504204) (lf 12249124504285802504204)) (node (lf 2007157) (lf 9002803822876323872788) (lf 2007157) (lf 2007157))) (node (node (lf 7896026202252887867526) (lf 1135002774548742190) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 6936804533563976614036) (lf 109961632350236) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 135804653068487) (lf 698139315632504846) (lf 135804653068487) (lf 135804653068487)) (node (lf 17248821441) (lf 1108013059601661984) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 4764917767) (lf 3408183) (lf 4764917767) (lf 4764917767)) (node (lf 1368227) (lf 1008889889079164952) (lf 1368227) (lf 1368227)) (node (lf 4094074909) (lf 864785691690139692) (lf 4094074909) (lf 4094074909)) (node (lf 53332555735073) (lf 828759098861748272) (lf 53332555735073) (lf 53332555735073))) (node (node (lf 112710479126669) (lf 3416479) (lf 112710479126669) (lf 112710479126669)) (node (lf 15772000427) (lf 1008916277358231624) (lf 15772000427) (lf 15772000427)) (node (lf 98530627489893313900199942) (lf 117659824472116) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16577781927) (lf 7674737322161552801800) (lf 16577781927) (lf 16577781927))) (node (node (lf 83418980840614172431630340) (lf 10940022812) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 167129056133164) (lf 900803493592891416) (lf 167129056133164) (lf 167129056133164)) (node (lf 61028331806791) (lf 1008923970718318670) (lf 61028331806791) (lf 61028331806791)) (node (lf 1103514964915290292) (lf 1071939182068498454) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 31337759285257) (lf 954863182198366262) (lf 31337759285257) (lf 31337759285257)) (node (lf 93696104730989123407855654) (lf 963864884028997662) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 5839069209) (lf 747682760227078164) (lf 5839069209) (lf 5839069209)) (node (lf 3260681) (lf 8707800041680603316260) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1188989884648439812) (lf 3162439) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 125905692565637) (lf 100065222246430) (lf 125905692565637) (lf 125905692565637)) (node (lf 1564735) (lf 7896161321232462676012) (lf 1564735) (lf 1564735)) (node (lf 942147) (lf 1044943975603830854) (lf 942147) (lf 942147))) (node (node (lf 9961448981879698046982) (lf 98966986424372) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 59927477723173) (lf 16912613500) (lf 59927477723173) (lf 59927477723173)) (node (lf 4899528713) (lf 116560447045686) (lf 4899528713) (lf 4899528713)) (node (lf 1941613) (lf 9002803818478277361676) (lf 1941613) (lf 1941613))) (node (node (lf 117110136348821) (lf 1335326) (lf 117110136348821) (lf 117110136348821)) (node (lf 92487031301390908245950482) (lf 117657945423896) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 123709085556881) (lf 698140414741495816) (lf 123709085556881) (lf 123709085556881)) (node (lf 958569) (lf 1107975676205760544) (lf 958569) (lf 958569))) (node (node (lf 101165338624136) (lf 1135012670153392192) (lf 101165338624136) (lf 101165338624136)) (node (lf 9076626847213796245654) (lf 963869282075574302) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1007699) (lf 1044920335768289302) (lf 1007699) (lf 1007699)) (node (lf 3162391) (lf 1153051258790969392) (lf 3162391) (lf 3162391)))))) (node (node (node (node (node (lf 286725) (lf 3391773) (lf 1153051259327840312) (lf 286725)) (node (lf 1269907) (lf 13422362691) (lf 1269907) (lf 1269907)) (node (lf 31339772813337) (lf 12214255646) (lf 31339772813337) (lf 31339772813337)) (node (lf 1810587) (lf 90170355646496) (lf 1810587) (lf 1810587))) (node (node (lf 9731907719) (lf 3375437) (lf 9731907719) (lf 9731907719)) (node (lf 10846928735012479320070) (lf 116557896908830) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 4228309023) (lf 138550008840236) (lf 4228309023) (lf 4228309023)) (node (lf 1876131) (lf 140750777180230) (lf 1876131) (lf 1876131))) (node (node (lf 79174434898054) (lf 10939924558) (lf 79174434898054) (lf 79174434898054)) (node (lf 130303739125925) (lf 7379400274593406222360) (lf 130303739125925) (lf 130303739125925)) (node (lf 7047028745) (lf 138550679928886) (lf 7047028745) (lf 7047028745)) (node (lf 139104127639757) (lf 792711602964267022) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 7822230218758660702340) (lf 810742495423397932) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 16308953267) (lf 819740897712521244) (lf 16308953267) (lf 16308953267)) (node (lf 5839167571) (lf 828747552714588168) (lf 5839167571) (lf 5839167571)) (node (lf 1024123) (lf 1071947978161569824) (lf 1024123) (lf 1024123)))) (node (node (node (lf 729663413244969092) (lf 3309861) (lf 729663413244969092) (lf 729663413244969092)) (node (lf 990895282651873428) (lf 963886874261880899) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 106115288703129) (lf 116553870327838) (lf 106115288703129) (lf 106115288703129)) (node (lf 8389369933) (lf 134148203479067) (lf 8389369933) (lf 8389369933))) (node (node (lf 1006739467) (lf 3375457) (lf 1006739467) (lf 1006739467)) (node (lf 15637733541) (lf 900815592649981998) (lf 15637733541) (lf 15637733541)) (node (lf 11806208974138999439392) (lf 116559910174766) (lf 11806208974138999439392) (lf 11806208974138999439392)) (node (lf 16443580645) (lf 140753327317100) (lf 16443580645) (lf 16443580645))) (node (node (lf 936828446616682632) (lf 819738699561877528) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 26941189316623) (lf 1008889885857398808) (lf 26941189316623) (lf 26941189316623)) (node (lf 13758980235) (lf 9298113881832055013440) (lf 13758980235) (lf 13758980235)) (node (lf 1648378493358686254) (lf 747678904554356756) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 84023517546408279848181766) (lf 810743601377476654) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 93091568025198314593222676) (lf 98966515908636) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1098999269653364884) (lf 747682759690207244) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 17249001663) (lf 936857579513495584) (lf 17249001663) (lf 17249001663)))) (node (node (node (lf 1220741) (lf 3211569) (lf 1220741) (lf 1220741)) (node (lf 53328528777241) (lf 83572547633176) (lf 53328528777241) (lf 53328528777241)) (node (lf 1564827) (lf 7379508371979579588652) (lf 1564827) (lf 1564827)) (node (lf 6510338079) (lf 1107975678689460260) (lf 6510338079) (lf 6510338079))) (node (node (lf 9887797121270128132100) (lf 3342703) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 828759099600830600) (lf 12214992950) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 14295834757) (lf 9298023803242437673012) (lf 14295834757) (lf 14295834757)) (node (lf 7986798663) (lf 891787497707929608) (lf 7986798663) (lf 7986798663))) (node (node (lf 7748434236364146507923) (lf 89620666892316) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 131404458745999) (lf 8264961083723387158552) (lf 131404458745999) (lf 131404458745999)) (node (lf 13758980237) (lf 9298122893429356281928) (lf 13758980237) (lf 13758980237)) (node (lf 68727329169461) (lf 9076861015148939018260) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 13745439023113) (lf 918833285130903604) (lf 13745439023113) (lf 13745439023113)) (node (lf 9002857885867424645268) (lf 116558702215196) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 999917328870719638) (lf 792718756098211854) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 3195139) (lf 140753461166112) (lf 3195139) (lf 3195139)))) (node (node (node (lf 13355786375) (lf 3440955) (lf 13355786375) (lf 13355786375)) (node (lf 10773132750418740527108) (lf 810733704497758236) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 12953559221) (lf 7822320301741961707564) (lf 12953559221) (lf 12953559221)) (node (lf 1153045214564942032) (lf 1071953478740197424) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 112711552966797) (lf 3383707) (lf 112711552966797) (lf 112711552966797)) (node (lf 1417261) (lf 13691387980) (lf 1417261) (lf 1417261)) (node (lf 118210990497927) (lf 864791189248278582) (lf 118210990497927) (lf 118210990497927)) (node (lf 15638241481) (lf 9003074032256896827400) (lf 15638241481) (lf 15638241481))) (node (node (lf 99516339626131) (lf 95668450738206) (lf 99516339626131) (lf 99516339626131)) (node (lf 12953460911) (lf 7822338305145354944536) (lf 12953460911) (lf 12953460911)) (node (lf 100949364644900102929465358) (lf 117661971955796) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 13798700558169410289718) (lf 7674737329858134196246) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 3825475609) (lf 900825489529700416) (lf 3825475609) (lf 3825475609)) (node (lf 135802505339063) (lf 954858784151683102) (lf 135802505339063) (lf 135802505339063)) (node (lf 696393) (lf 1062934734143586324) (lf 696393) (lf 696393)) (node (lf 3522827) (lf 9003074047650059616292) (lf 3522827) (lf 3522827))))) (node (node (node (node (lf 548883) (lf 3522845) (lf 9003074066341757288518) (lf 548883)) (node (lf 51129505521685) (lf 954875276826345539) (lf 51129505521685) (lf 51129505521685)) (node (lf 3825655833) (lf 963875879145439262) (lf 3825655833) (lf 3825655833)) (node (lf 1728715) (lf 101165472088096) (lf 1728715) (lf 1728715))) (node (node (lf 13490004103) (lf 3457359) (lf 13490004103) (lf 13490004103)) (node (lf 11745419399) (lf 138548129792030) (lf 11745419399) (lf 11745419399)) (node (lf 1581247) (lf 8264961095818015064110) (lf 1581247) (lf 1581247)) (node (lf 1990891) (lf 1098992668690514000) (lf 1990891) (lf 1990891))) (node (node (lf 95667109314694) (lf 1179683) (lf 95667109314694) (lf 95667109314694)) (node (lf 130304812884133) (lf 7895909108658213191704) (lf 130304812884133) (lf 130304812884133)) (node (lf 128107132035271) (lf 8265042170506912530496) (lf 128107132035271) (lf 128107132035271)) (node (lf 139104127590573) (lf 1107963581577822222) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 17044108140563) (lf 900814488306475052) (lf 17044108140563) (lf 17044108140563)) (node (lf 31339638579237) (lf 954848888546902044) (lf 31339638579237) (lf 31339638579237)) (node (lf 14295916691) (lf 1062934733338279944) (lf 14295916691) (lf 14295916691)) (node (lf 14020088513050675216444) (lf 936845484885409824) (lf 14020088513050675216444) (lf 14020088513050675216444)))) (node (node (node (lf 2483101701) (lf 3260711) (lf 2483101701) (lf 2483101701)) (node (lf 86440483642843358226989070) (lf 14227767363) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 516157) (lf 963886874261880862) (lf 516157) (lf 516157)) (node (lf 15101305037) (lf 17181138976) (lf 15101305037) (lf 15101305037))) (node (node (lf 13624254603) (lf 3539297) (lf 13624254603) (lf 13624254603)) (node (lf 12416508041) (lf 11678122030) (lf 12416508041) (lf 12416508041)) (node (lf 869299194305118384) (lf 138550143057966) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1941733) (lf 5534689829625983565832) (lf 1941733) (lf 1941733))) (node (node (lf 936845489248239752) (lf 900803493190197272) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 34637770711055) (lf 7527046284777389129752) (lf 34637770711055) (lf 34637770711055)) (node (lf 59928551710733) (lf 138551351017536) (lf 59928551710733) (lf 59928551710733)) (node (lf 1990771) (lf 1098959680723746836) (lf 1990771) (lf 1990771))) (node (node (lf 118207768879239) (lf 918829992434565166) (lf 118207768879239) (lf 118207768879239)) (node (lf 134702322573477) (lf 7379562406379015110684) (lf 134702322573477) (lf 134702322573477)) (node (lf 5839052823) (lf 936833944040112140) (lf 5839052823) (lf 5839052823)) (node (lf 140753999085790) (lf 1044949469739221024) (lf 140753999085790) (lf 140753999085790)))) (node (node (node (lf 1543577607) (lf 3309875) (lf 1543577607) (lf 1543577607)) (node (lf 10625756967207516209176) (lf 819738704729260056) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 855787295240175770) (lf 7896017206044386557996) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 15101321431) (lf 936839992360697894) (lf 15101321431) (lf 15101321431))) (node (node (lf 95118293049483) (lf 3408249) (lf 95118293049483) (lf 95118293049483)) (node (lf 1044936280432230536) (lf 954868683783176256) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 125358554317000) (lf 7822338320538517733428) (lf 125358554317000) (lf 125358554317000)) (node (lf 16577798375) (lf 1107960283042938888) (lf 16577798375) (lf 16577798375))) (node (node (lf 15944596496389) (lf 819744752848519196) (lf 15944596496389) (lf 15944596496389)) (node (lf 8781505959783715651726) (lf 7527136356769936703512) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 130306155323533) (lf 116561923440716) (lf 130306155323533) (lf 130306155323533)) (node (lf 139104664461525) (lf 747680004065984534) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 2214797335) (lf 12080930868) (lf 2214797335) (lf 2214797335)) (node (lf 31339772698647) (lf 123155772080156) (lf 31339772698647) (lf 31339772698647)) (node (lf 6510272597) (lf 1062934733740933134) (lf 6510272597) (lf 6510272597)) (node (lf 3293443) (lf 7674593222366639472676) (lf 3293443) (lf 3293443)))) (node (node (node (lf 11208417415) (lf 3350935) (lf 11208417415) (lf 11208417415)) (node (lf 12148121765) (lf 954848892573876252) (lf 12148121765) (lf 12148121765)) (node (lf 12685058221) (lf 9298059827641410191404) (lf 12685058221) (lf 12685058221)) (node (lf 140752589668560) (lf 891813891691561016) (lf 140752589668560) (lf 140752589668560))) (node (node (lf 7527046286980976582794) (lf 83572547936280) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 59926403964965) (lf 1179726) (lf 59926403964965) (lf 59926403964965)) (node (lf 1035945575462789254) (lf 900819986267308086) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 7181262891) (lf 738667307118886924) (lf 7181262891) (lf 7181262891))) (node (node (lf 99516339658901) (lf 109962102112286) (lf 99516339658901) (lf 99516339658901)) (node (lf 11879686289) (lf 963853888912998424) (lf 11879686289) (lf 11879686289)) (node (lf 53331750412361) (lf 138552827412566) (lf 53331750412361) (lf 53331750412361)) (node (lf 16577781943) (lf 9076861016248450646038) (lf 16577781943) (lf 16577781943))) (node (node (lf 101715094462601) (lf 954868685058244672) (lf 101715094462601) (lf 101715094462601)) (node (lf 100617327796375) (lf 1135002771930857502) (lf 100617327796375) (lf 100617327796375)) (node (lf 794649) (lf 82471626735638) (lf 794649) (lf 794649)) (node (lf 3293453) (lf 9003074048749571244070) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 1204357) (lf 3473695) (lf 9003074085033454960744) (lf 1204357)) (node (lf 85835946946058649289785356) (lf 1135019267223158860) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 4362543129) (lf 109956397858846) (lf 4362543129) (lf 4362543129)) (node (lf 1810525) (lf 114354578259995) (lf 1810525) (lf 1810525))) (node (node (lf 10268778629) (lf 3277139) (lf 10268778629) (lf 10268778629)) (node (lf 15503515783) (lf 900814493138354220) (lf 15503515783) (lf 15503515783)) (node (lf 1581121) (lf 900815588220796974) (lf 1581121) (lf 1581121)) (node (lf 1876069) (lf 1108013062084804712) (lf 1876069) (lf 1876069))) (node (node (lf 97316511015049) (lf 734172511369134104) (lf 97316511015049) (lf 97316511015049)) (node (lf 8707655931444491223180) (lf 774702701744472088) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14027399305) (lf 7822338327135587500096) (lf 14027399305) (lf 14027399305)) (node (lf 1135037413930598572) (lf 7674737325460087685134) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 30238650327059) (lf 954857689941966892) (lf 30238650327059) (lf 30238650327059)) (node (lf 64324987412517) (lf 1134992876326076444) (lf 64324987412517) (lf 64324987412517)) (node (lf 5704933397) (lf 1107970729612066824) (lf 5704933397) (lf 5704933397)) (node (lf 141304224653533) (lf 1107982273275625504) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 9463472261) (lf 3375405) (lf 9463472261) (lf 9463472261)) (node (lf 86441664369572064459407374) (lf 14362001475) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 417835) (lf 1008923970718318622) (lf 417835) (lf 417835)) (node (lf 16980353237) (lf 828752501791981604) (lf 16980353237) (lf 16980353237))) (node (node (lf 7453250302387237781643) (lf 3211625) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 15637815461) (lf 918833289694380084) (lf 15637815461) (lf 15637815461)) (node (lf 1153027620231119024) (lf 100067638165556) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1876133) (lf 7305577260705321746440) (lf 1876133) (lf 1876133))) (node (node (lf 5570207763) (lf 963859940656201752) (lf 5570207763) (lf 5570207763)) (node (lf 91277957943850287122169870) (lf 95667712540696) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 12249124497688531386380) (lf 963880277192065096) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 16577880243) (lf 8707601874500905631764) (lf 16577880243) (lf 16577880243))) (node (node (lf 819738705199775878) (lf 1008901984982138926) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 134702591025317) (lf 8265006121918684200988) (lf 134702591025317) (lf 134702591025317)) (node (lf 135804116164807) (lf 1098963530625744908) (lf 135804116164807) (lf 135804116164807)) (node (lf 135255903944894) (lf 140751447654432) (lf 135255903944894) (lf 135255903944894)))) (node (node (node (lf 2617368583) (lf 3473717) (lf 2617368583) (lf 2617368583)) (node (lf 352291) (lf 83572548026392) (lf 352291) (lf 352291)) (node (lf 4362575901) (lf 8264961094718503436332) (lf 4362575901) (lf 4362575901)) (node (lf 6510338129) (lf 1098969578946330662) (lf 6510338129) (lf 6510338129))) (node (node (lf 95117487743109) (lf 3219847) (lf 95117487743109) (lf 95117487743109)) (node (lf 90068884478223274941366282) (lf 918844284810657864) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 125358554316932) (lf 12080234548) (lf 125358554316932) (lf 125358554316932)) (node (lf 16040911047) (lf 7305703361494888349704) (lf 16040911047) (lf 16040911047))) (node (node (lf 46731190509573) (lf 89620667285532) (lf 46731190509573) (lf 46731190509573)) (node (lf 35737416622125) (lf 8265006119719660945432) (lf 35737416622125) (lf 35737416622125)) (node (lf 8707854109071898132620) (lf 123158993305676) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1135041812513980628) (lf 936831191234117654) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 18143619751945) (lf 864791194952532022) (lf 18143619751945) (lf 18143619751945)) (node (lf 34638307581975) (lf 900814488306286622) (lf 34638307581975) (lf 34638307581975)) (node (lf 794711) (lf 140747891392526) (lf 794711) (lf 794711)) (node (lf 3178761) (lf 8707691955289546227748) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1122313) (lf 3506497) (lf 1122313) (lf 1122313)) (node (lf 15369412773) (lf 94567664025630) (lf 15369412773) (lf 15369412773)) (node (lf 16980091053) (lf 1008900880974069804) (lf 16980091053) (lf 16980091053)) (node (lf 827459) (lf 1098979474550980664) (lf 827459) (lf 827459))) (node (node (lf 25840603750411) (lf 94568939913260) (lf 25840603750411) (lf 25840603750411)) (node (lf 59926672416805) (lf 1135023663994601556) (lf 59926672416805) (lf 59926672416805)) (node (lf 57729796874311) (lf 112162400469046) (lf 57729796874311) (lf 57729796874311)) (node (lf 16040943819) (lf 1107962482066194444) (lf 16040943819) (lf 16040943819))) (node (node (lf 117110136316053) (lf 116553870237726) (lf 117110136316053) (lf 117110136316053)) (node (lf 1466419) (lf 8265096191712208519192) (lf 1466419) (lf 1466419)) (node (lf 1513262256791060552) (lf 698134917183275016) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 974965) (lf 936838887815544864) (lf 974965) (lf 974965))) (node (node (lf 101165338640532) (lf 1008911880586788928) (lf 101165338640532) (lf 101165338640532)) (node (lf 7010591510958326464662) (lf 918833285130780702) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 761931) (lf 828747553654112278) (lf 761931) (lf 761931)) (node (lf 3424531) (lf 8560181059691454447664) (lf 3424531) (lf 3424531))))) (node (node (node (node (lf 1335431) (lf 3178789) (lf 9076897092324469669996) (lf 1335431)) (node (lf 85837127663780156267462668) (lf 1335374) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 12953526455) (lf 963882476215304222) (lf 12953526455) (lf 12953526455)) (node (lf 6510321693) (lf 127551604064288) (lf 6510321693) (lf 6510321693))) (node (node (lf 13490069641) (lf 3391835) (lf 13490069641) (lf 13490069641)) (node (lf 8486322024707295297670) (lf 11543904300) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 11806208975238779568176) (lf 963865983540903982) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 7852630117) (lf 1099008061853302892) (lf 7852630117) (lf 7852630117))) (node (node (lf 114908697043081) (lf 783715955561054232) (lf 114908697043081) (lf 114908697043081)) (node (lf 1433647) (lf 900803493189894168) (lf 1433647) (lf 1433647)) (node (lf 1663051) (lf 12885540928) (lf 1663051) (lf 1663051)) (node (lf 1135037413527748780) (lf 9076861011850404134926) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 47832447049751) (lf 11543085091) (lf 47832447049751) (lf 47832447049751)) (node (lf 64324987297813) (lf 94568469331996) (lf 64324987297813) (lf 64324987297813)) (node (lf 14295916693) (lf 698140415009931276) (lf 14295916693) (lf 14295916693)) (node (lf 1153060609204125884) (lf 1062950674377408544) (lf 1153060609204125884) (lf 1153060609204125884)))) (node (node (node (lf 10000375941) (lf 3506477) (lf 10000375941) (lf 10000375941)) (node (lf 35736342749209) (lf 1135030262339436640) (lf 35736342749209) (lf 35736342749209)) (node (lf 1548459) (lf 16912449566) (lf 1548459) (lf 1548459)) (node (lf 16980353181) (lf 1062939680268189732) (lf 16980353181) (lf 16980353181))) (node (node (lf 42333143932933) (lf 3195245) (lf 42333143932933) (lf 42333143932933)) (node (lf 12416589961) (lf 12080775220) (lf 12416589961) (lf 12416589961)) (node (lf 680003) (lf 7822284277342989189172) (lf 680003) (lf 680003)) (node (lf 7047274535) (lf 9002686722688942260232) (lf 7047274535) (lf 7047274535))) (node (node (lf 12013707411) (lf 10939990040) (lf 12013707411) (lf 12013707411)) (node (lf 131403519221903) (lf 8264952076524132401176) (lf 131403519221903) (lf 131403519221903)) (node (lf 14027432139) (lf 8265096218100487585864) (lf 14027432139) (lf 14027432139)) (node (lf 8389566579) (lf 1153018271562596372) (lf 8389566579) (lf 8389566579))) (node (node (lf 963870386017198214) (lf 819754099167117364) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 9002857885867424759972) (lf 9298059818845317169180) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 122609976533143) (lf 698140415144149006) (lf 122609976533143) (lf 122609976533143)) (node (lf 141304224555201) (lf 1099008059235991584) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 4765048839) (lf 3424567) (lf 4765048839) (lf 4765048839)) (node (lf 1400995) (lf 10201727000) (lf 1400995) (lf 1400995)) (node (lf 8389107765) (lf 7822284272944942678060) (lf 8389107765) (lf 8389107765)) (node (lf 6510223393) (lf 891809493645049904) (lf 6510223393) (lf 6510223393))) (node (node (lf 112711552868493) (lf 3441021) (lf 112711552868493) (lf 112711552868493)) (node (lf 11745452171) (lf 13422952520) (lf 11745452171) (lf 11745452171)) (node (lf 98531217785703672605851654) (lf 9298122882434240004148) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15503777959) (lf 8560181037701221892104) (lf 15503777959) (lf 15503777959))) (node (node (lf 83418980840616371656237060) (lf 10469531676) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 167130062790700) (lf 7896107267041817853976) (lf 167130062790700) (lf 167130062790700)) (node (lf 44535523106831) (lf 14362001486) (lf 44535523106831) (lf 44535523106831)) (node (lf 9298262528114529304756) (lf 1098960780235374614) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 1677893641) (lf 1008906383028650038) (lf 1677893641) (lf 1677893641)) (node (lf 93696104730989123407855638) (lf 11543085086) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 712729) (lf 792718756500865044) (lf 712729) (lf 712729)) (node (lf 3293449) (lf 8781587017975575740452) (lf 3293449) (lf 3293449)))) (node (node (node (lf 9740205143286557491204) (lf 3211591) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 8412526040113556504708) (lf 105562780467230) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 4362592311) (lf 116559775957036) (lf 4362592311) (lf 4362592311)) (node (lf 106994141370981130044981282) (lf 1062958374113345606) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 9961593105863866925062) (lf 105564056191040) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 59926403915789) (lf 702645106767003672) (lf 59926403915789) (lf 59926403915789)) (node (lf 57729259986953) (lf 9298113876334496874550) (lf 57729259986953) (lf 57729259986953)) (node (lf 68726792478765) (lf 8707691942095406694412) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 117110136283269) (lf 548894) (lf 117110136283269) (lf 117110136283269)) (node (lf 12282405043) (lf 9298122867041077215256) (lf 12282405043) (lf 12282405043)) (node (lf 123709085524113) (lf 85221278220296) (lf 123709085524113) (lf 123709085524113)) (node (lf 7852597305) (lf 140748494503968) (lf 7852597305) (lf 7852597305))) (node (node (lf 1269787) (lf 1135012667535679552) (lf 1269787) (lf 1269787)) (node (lf 9076653869361651826838) (lf 12080021534) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 104576584825608356753915930) (lf 1062934734277804054) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3211543) (lf 9076897059339120836656) (lf 3211543) (lf 3211543)))))) (node (node (node (node (node (lf 548869) (lf 3440925) (lf 9076897063737167347768) (lf 548869)) (node (lf 1269899) (lf 1135017068199903304) (lf 1269899) (lf 1269899)) (node (lf 3825655861) (lf 900825483422728222) (lf 3825655861) (lf 3825655861)) (node (lf 1827027) (lf 90168208162848) (lf 1827027) (lf 1827027))) (node (node (lf 110510650499207) (lf 3391821) (lf 110510650499207) (lf 110510650499207)) (node (lf 10847144907794593103878) (lf 117657408552990) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 4228243487) (lf 98967723868206) (lf 4228243487) (lf 4228243487)) (node (lf 1925351) (lf 1044949473161969744) (lf 1925351) (lf 1925351))) (node (node (lf 783705509597364358) (lf 116557896908867) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 130303739125901) (lf 7526974227183351070744) (lf 130303739125901) (lf 130303739125901)) (node (lf 14027399367) (lf 900825483825446976) (lf 14027399367) (lf 14027399367)) (node (lf 139104127639725) (lf 936826793187606542) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 7822230220957683957892) (lf 819749701120606252) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 16308920467) (lf 864776894657314844) (lf 16308920467) (lf 16308920467)) (node (lf 102158438002440724053245970) (lf 891797947497889800) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 1007731) (lf 1107976775717404704) (lf 1007731) (lf 1007731)))) (node (node (node (lf 1089541) (lf 3162407) (lf 1089541) (lf 1089541)) (node (lf 990895282651873420) (lf 1008922875703066708) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 12416622745) (lf 117653516173342) (lf 12416622745) (lf 12416622745)) (node (lf 6241755165) (lf 135247849324571) (lf 6241755165) (lf 6241755165))) (node (node (lf 80396297311661228071944203) (lf 3408225) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 12416589991) (lf 918829991159496750) (lf 12416589991) (lf 12416589991)) (node (lf 141300197744825) (lf 8265105211006091182126) (lf 141300197744825) (lf 141300197744825)) (node (lf 1908965) (lf 1099009161364930670) (lf 1908965) (lf 1908965))) (node (node (lf 7674638247921714299016) (lf 864780748853870616) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 61026184060967) (lf 10200793112) (lf 61026184060967) (lf 61026184060967)) (node (lf 15772246155) (lf 117660629778496) (lf 15772246155) (lf 15772246155)) (node (lf 16040943791) (lf 792714901499150356) (lf 16040943791) (lf 16040943791))) (node (node (lf 100615582834835) (lf 819750800632234030) (lf 100615582834835) (lf 100615582834835)) (node (lf 101716973740197) (lf 9297969746852769595420) (lf 101716973740197) (lf 101716973740197)) (node (lf 1761367) (lf 792718755963994124) (lf 1761367) (lf 1761367)) (node (lf 17248936159) (lf 1044943972181000224) (lf 17248936159) (lf 17248936159)))) (node (node (node (lf 1351813) (lf 3244337) (lf 1351813) (lf 1351813)) (node (lf 53330676293661) (lf 774702708455473176) (lf 53330676293661) (lf 53330676293661)) (node (lf 1466539) (lf 7527082324569524437036) (lf 1466539) (lf 1466539)) (node (lf 6376054863) (lf 140748495478820) (lf 6376054863) (lf 6376054863))) (node (node (lf 86321394720907) (lf 3482023) (lf 86321394720907) (lf 86321394720907)) (node (lf 1044936280432230564) (lf 900825488254632000) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 15369576581) (lf 8265042163909842763828) (lf 15369576581) (lf 15369576581)) (node (lf 7986798631) (lf 936823494652723208) (lf 7986798631) (lf 7986798631))) (node (node (lf 1220629) (lf 774708756574732316) (lf 1220629) (lf 1220629)) (node (lf 7010555477762724118670) (lf 100065759117336) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 130305886871693) (lf 123158724870216) (lf 130305886871693) (lf 130305886871693)) (node (lf 139104664576213) (lf 1153051256911921172) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 31337759301653) (lf 954862087988478004) (lf 31337759301653) (lf 31337759301653)) (node (lf 1499191) (lf 9298113862040845713436) (lf 1499191) (lf 1499191)) (node (lf 1108007568553951382) (lf 891797947900542990) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3219847) (lf 1108019656671526944) (lf 3219847) (lf 3219847)))) (node (node (node (lf 10134610055) (lf 3473723) (lf 10134610055) (lf 10134610055)) (node (lf 10773348927599370608674) (lf 864776900026302492) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 12953559213) (lf 7896107278036934131756) (lf 12953559213) (lf 12953559213)) (node (lf 123709958095056) (lf 1098975076504469552) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 6346382602072256233604) (lf 98966985793588) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 26941055131685) (lf 1135019265948090444) (lf 26941055131685) (lf 26941055131685)) (node (lf 126458200129735) (lf 7896071254737473241142) (lf 126458200129735) (lf 126458200129735)) (node (lf 128108541542600) (lf 9076861008551869251592) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 117108525670547) (lf 98966985670686) (lf 117108525670547) (lf 117108525670547)) (node (lf 11879702673) (lf 7896125281440327368728) (lf 11879702673) (lf 11879702673)) (node (lf 1712209) (lf 123159530176596) (lf 1712209) (lf 1712209)) (node (lf 16577880279) (lf 8560181045397803286550) (lf 16577880279) (lf 16577880279))) (node (node (lf 3825410057) (lf 900825483422752832) (lf 3825410057) (lf 3825410057)) (node (lf 101717107859607) (lf 963865983540641822) (lf 101717107859607) (lf 101717107859607)) (node (lf 696345) (lf 1071941933398343700) (lf 696345) (lf 696345)) (node (lf 3178765) (lf 9076861023945032040484) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359007) (lf 9076861042636729712710) (lf 77978150488493595035746308)) (node (lf 33537319477261) (lf 1008918477656555596) (lf 33537319477261) (lf 33537319477261)) (node (lf 35737953542169) (lf 1008911876090232862) (lf 35737953542169) (lf 35737953542169)) (node (lf 1728667) (lf 101163324604448) (lf 1728667) (lf 1728667))) (node (node (lf 84122371432581) (lf 3539279) (lf 84122371432581) (lf 84122371432581)) (node (lf 15503581351) (lf 783720902826508332) (lf 15503581351) (lf 15503581351)) (node (lf 12819292335) (lf 7379562416274619760686) (lf 12819292335) (lf 12819292335)) (node (lf 1925283) (lf 1062977065811017832) (lf 1925283) (lf 1925283))) (node (node (lf 79724190736521) (lf 1335440) (lf 79724190736521) (lf 79724190736521)) (node (lf 130303739076749) (lf 8264843990133075312664) (lf 130303739076749) (lf 130303739076749)) (node (lf 114912455614601) (lf 109964048269376) (lf 114912455614601) (lf 114912455614601)) (node (lf 130307497500845) (lf 140747018076174) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 30238650343447) (lf 918828892922937388) (lf 30238650343447) (lf 30238650343447)) (node (lf 31339638579221) (lf 963856087935860764) (lf 31339638579221) (lf 31339638579221)) (node (lf 16309215443) (lf 1071941932593037320) (lf 16309215443) (lf 16309215443)) (node (lf 14020088513050138345532) (lf 1062946276330831904) (lf 14020088513050138345532) (lf 14020088513050138345532)))) (node (node (node (lf 1409392645) (lf 3309863) (lf 1409392645) (lf 1409392645)) (node (lf 86441664234464075638292494) (lf 1135023665269669972) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 516147) (lf 1008922871206674462) (lf 516147) (lf 516147)) (node (lf 16980386013) (lf 17180876832) (lf 16980386013) (lf 16980386013))) (node (node (lf 11476787339) (lf 3162467) (lf 11476787339) (lf 11476787339)) (node (lf 15637880999) (lf 819754097892048948) (lf 15637880999) (lf 15637880999)) (node (lf 9445602264933595545776) (lf 7084369478396991160372) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 15906676901) (lf 666607513789169672) (lf 15906676901) (lf 15906676901))) (node (node (lf 1204243) (lf 918817891968114712) (lf 1204243) (lf 1204243)) (node (lf 61026049777679) (lf 7822194189957278826520) (lf 61026049777679) (lf 61026049777679)) (node (lf 59928820162573) (lf 7822338331533634011208) (lf 59928820162573) (lf 59928820162573)) (node (lf 7852679219) (lf 1107966880112705556) (lf 7852679219) (lf 7852679219))) (node (node (lf 118209782161559) (lf 95668451000366) (lf 118209782161559) (lf 118209782161559)) (node (lf 103916265447573) (lf 864776895597117468) (lf 103916265447573) (lf 103916265447573)) (node (lf 7986667543) (lf 1044920335097200652) (lf 7986667543) (lf 7986667543)) (node (lf 140753999085758) (lf 1062963868517138464) (lf 140753999085758) (lf 140753999085758)))) (node (node (node (lf 2617319431) (lf 3375413) (lf 2617319431) (lf 2617319431)) (node (lf 1335331) (lf 864774701003046936) (lf 1335331) (lf 1335331)) (node (lf 1548349) (lf 98967589650476) (lf 1548349) (lf 1548349)) (node (lf 1843423) (lf 1044926383417786406) (lf 1843423) (lf 1843423))) (node (node (lf 112710479093899) (lf 3449251) (lf 112710479093899) (lf 112710479093899)) (node (lf 1044936280432214152) (lf 1008911879311720512) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 116561924391044) (lf 7896125296833490157620) (lf 116561924391044) (lf 116561924391044)) (node (lf 15638257863) (lf 140746615422984) (lf 15638257863) (lf 15638257863))) (node (node (lf 29139004497941) (lf 864780749122306076) (lf 29139004497941) (lf 29139004497941)) (node (lf 8781505959783715618958) (lf 864774696573861912) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 15906611405) (lf 9298113888429124780108) (lf 15906611405) (lf 15906611405)) (node (lf 139104664461493) (lf 792716001010778134) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 31337759301641) (lf 12080144436) (lf 31337759301641) (lf 31337759301641)) (node (lf 65424767508519) (lf 138548935098396) (lf 65424767508519) (lf 65424767508519)) (node (lf 712789) (lf 1071941932995690510) (lf 712789) (lf 712789)) (node (lf 3482023) (lf 7674638258362913259556) (lf 3482023) (lf 3482023)))) (node (node (node (lf 13355901063) (lf 3375425) (lf 13355901063) (lf 13355901063)) (node (lf 11611185285) (lf 1008892088102420508) (lf 11611185285) (lf 11611185285)) (node (lf 12685058205) (lf 7822338316140471222316) (lf 12685058205) (lf 12685058205)) (node (lf 140752589652176) (lf 936849887965347896) (lf 140752589652176) (lf 140752589652176))) (node (node (lf 7527046286980775231620) (lf 89620667826204) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 59926403964941) (lf 138548129792078) (lf 59926403964941) (lf 59926403964941)) (node (lf 126458200121478) (lf 8265042165009354391606) (lf 126458200121478) (lf 126458200121478)) (node (lf 16040960235) (lf 792710503452639244) (lf 16040960235) (lf 16040960235))) (node (node (lf 117108525703317) (lf 112155286855710) (lf 117108525703317) (lf 117108525703317)) (node (lf 106114751766673) (lf 10201186328) (lf 106114751766673) (lf 106114751766673)) (node (lf 53331750395977) (lf 138553498501216) (lf 53331750395977) (lf 53331750395977)) (node (lf 16577650871) (lf 747687700647411744) (lf 16577650871) (lf 16577650871))) (node (node (lf 101715094446217) (lf 954868679756505152) (lf 101715094446217) (lf 101715094446217)) (node (lf 135801968418967) (lf 819754091852234782) (lf 135801968418967) (lf 135801968418967)) (node (lf 598041) (lf 738675561106538518) (lf 598041) (lf 598041)) (node (lf 3162383) (lf 9076861025044543668262) (lf 3162383) (lf 3162383))))) (node (node (node (node (lf 1335429) (lf 3490079) (lf 9076861061328427384936) (lf 1335429)) (node (lf 85837127537679366701088780) (lf 1135019264605519939) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 106115288719541) (lf 954873077803057182) (lf 106115288719541) (lf 106115288719541)) (node (lf 6510321749) (lf 114359611818016) (lf 6510321749) (lf 6510321749))) (node (node (lf 110511187370117) (lf 3490133) (lf 110511187370117) (lf 110511187370117)) (node (lf 100617059360903) (lf 918828891647868972) (lf 100617059360903) (lf 100617059360903)) (node (lf 35738221944865) (lf 109962840309806) (lf 35738221944865) (lf 35738221944865)) (node (lf 7315726437) (lf 140753058881640) (lf 7315726437) (lf 7315726437))) (node (node (lf 114908697059465) (lf 89620398456856) (lf 114908697059465) (lf 114908697059465)) (node (lf 8707709976289488486540) (lf 810731499300306968) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 15638012041) (lf 8265060184905422045248) (lf 15638012041) (lf 15638012041)) (node (lf 1067481769849749676) (lf 8560181040999756775438) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 47832446984211) (lf 954857684640227372) (lf 47832446984211) (lf 47832446984211)) (node (lf 31339638464533) (lf 6641602571436743295004) (lf 31339638464533) (lf 31339638464533)) (node (lf 7852433429) (lf 140747891343368) (lf 7852433429) (lf 7852433429)) (node (lf 141304224653501) (lf 140749299908640) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 10000343173) (lf 3391789) (lf 10000343173) (lf 10000343173)) (node (lf 18144022470681) (lf 1135024762163740739) (lf 18144022470681) (lf 18144022470681)) (node (lf 94905178124558540946620442) (lf 14362001438) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 14832803997) (lf 891802896575283236) (lf 14832803997) (lf 14832803997))) (node (node (lf 1155085) (lf 3309929) (lf 1155085) (lf 1155085)) (node (lf 12416491657) (lf 98965710815284) (lf 12416491657) (lf 12416491657)) (node (lf 1153027620096901296) (lf 7379562419573154644020) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 1892455) (lf 8559955857719852957704) (lf 1892455) (lf 1892455))) (node (node (lf 3422740499) (lf 963853888912908312) (lf 3422740499) (lf 3422740499)) (node (lf 97318524477583) (lf 6715425574329711493144) (lf 97318524477583) (lf 97318524477583)) (node (lf 100344827939109294114947084) (lf 13422411848) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16309182643) (lf 9002749779680795328532) (lf 16309182643) (lf 16309182643))) (node (node (lf 963853893275631750) (lf 11677319203) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 134702591025301) (lf 105563585773596) (lf 134702591025301) (lf 134702591025301)) (node (lf 118211661586583) (lf 1107970729880502284) (lf 118211661586583) (lf 118211661586583)) (node (lf 17249050849) (lf 1071984262045827104) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 4764852231) (lf 3506485) (lf 4764852231) (lf 4764852231)) (node (lf 417827) (lf 954846693550620696) (lf 417827) (lf 417827)) (node (lf 8389140541) (lf 100067101294636) (lf 8389140541) (lf 8389140541)) (node (lf 6510338081) (lf 1107976778201088038) (lf 6510338081) (lf 6510338081))) (node (node (lf 112709673787525) (lf 3375485) (lf 112709673787525) (lf 112709673787525)) (node (lf 11745468587) (lf 954873081829687368) (lf 11745468587) (lf 11745468587)) (node (lf 1630279) (lf 1135006070466002996) (lf 1630279) (lf 1630279)) (node (lf 16040911015) (lf 8560081958509419560968) (lf 16040911015) (lf 16040911015))) (node (node (lf 46732801187861) (lf 954852741669879836) (lf 46732801187861) (lf 46732801187861)) (node (lf 1369129474381430828) (lf 105563317338136) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 44535523139655) (lf 138552156323916) (lf 44535523139655) (lf 44535523139655)) (node (lf 1135041812513980596) (lf 1044917583901622294) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 31338296188949) (lf 918834390481076278) (lf 31338296188949) (lf 31338296188949)) (node (lf 65424633159703) (lf 918828887084204062) (lf 65424633159703) (lf 65424633159703)) (node (lf 6510272537) (lf 698140415546802196) (lf 6510272537) (lf 6510272537)) (node (lf 3211529) (lf 7674737337554715590692) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1188963496369373188) (lf 3522881) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 99517413499013) (lf 95667175669790) (lf 99517413499013) (lf 99517413499013)) (node (lf 16980091037) (lf 11543363628) (lf 16980091037) (lf 16980091037)) (node (lf 876647) (lf 140749837656120) (lf 876647) (lf 876647))) (node (node (lf 43432789794827) (lf 94567664214060) (lf 43432789794827) (lf 43432789794827)) (node (lf 59926672416781) (lf 14362476630) (lf 59926672416781) (lf 59926672416781)) (node (lf 44535120453641) (lf 12214452278) (lf 44535120453641) (lf 44535120453641)) (node (lf 16040943787) (lf 140746883858444) (lf 16040943787) (lf 16040943787))) (node (node (lf 99516339626117) (lf 117653516083230) (lf 99516339626117) (lf 99516339626117)) (node (lf 3691421747) (lf 116558433779736) (lf 3691421747) (lf 3691421747)) (node (lf 123709085556937) (lf 698136016694919176) (lf 123709085556937) (lf 123709085556937)) (node (lf 974953) (lf 1062939679260966944) (lf 974953) (lf 974953))) (node (node (lf 828746454143238280) (lf 12886237248) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 9076653869361651925158) (lf 98961281417246) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1007709) (lf 891797948437413910) (lf 1007709) (lf 1007709)) (node (lf 3195157) (lf 9003074054247129382960) (lf 3195157) (lf 3195157))))) (node (node (node (node (lf 1204363) (lf 3195173) (lf 1153055660864077932) (lf 1204363)) (node (lf 103914386137229) (lf 639043) (lf 103914386137229) (lf 103914386137229)) (node (lf 106115288719513) (lf 1008918473160097822) (lf 106115288719513) (lf 106115288719513)) (node (lf 6241820749) (lf 129752774836256) (lf 6241820749) (lf 6241820749))) (node (node (lf 13490135177) (lf 3490139) (lf 13490135177) (lf 13490135177)) (node (lf 11879637157) (lf 1135001673762045996) (lf 11879637157) (lf 11879637157)) (node (lf 11806208975238779568160) (lf 1008901980485697582) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 7315693605) (lf 1108015258624950299) (lf 7315693605) (lf 7315693605))) (node (node (lf 114910844559501) (lf 810737553325326360) (lf 114910844559501) (lf 114910844559501)) (node (lf 26941189349415) (lf 83568118448152) (lf 26941189349415) (lf 26941189349415)) (node (lf 5302231115) (lf 7896161332227578953792) (lf 5302231115) (lf 5302231115)) (node (lf 1957999) (lf 675621310113693716) (lf 1957999) (lf 1957999))) (node (node (lf 84022336846697872777953286) (lf 11544059948) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 93089501971846011145191444) (lf 9297933718055750565916) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 16443482325) (lf 85221546655756) (lf 16443482325) (lf 16443482325)) (node (lf 1153060608667254972) (lf 1098979471933243424) (lf 1153060608667254972) (lf 1153060608667254972)))) (node (node (node (lf 11074117765) (lf 3457327) (lf 11074117765) (lf 11074117765)) (node (lf 53328528793625) (lf 16912769148) (lf 53328528793625) (lf 53328528793625)) (node (lf 1548443) (lf 6641611587432091074604) (lf 1548443) (lf 1548443)) (node (lf 1826911) (lf 1071946881670430756) (lf 1826911) (lf 1826911))) (node (node (lf 42334217805837) (lf 3244397) (lf 42334217805837) (lf 42334217805837)) (node (lf 15637881009) (lf 1135006071808557108) (lf 15637881009) (lf 15637881009)) (node (lf 14295867593) (lf 7896071253637961613364) (lf 14295867593) (lf 14295867593)) (node (lf 7986864231) (lf 738665108095631368) (lf 7986864231) (lf 7986864231))) (node (node (lf 14161191059) (lf 10201096216) (lf 14161191059) (lf 14161191059)) (node (lf 96218744414351) (lf 98966247473176) (lf 96218744414351) (lf 96218744414351)) (node (lf 130306155323595) (lf 116561655005256) (lf 130306155323595) (lf 130306155323595)) (node (lf 8389566549) (lf 8707691946493453205524) (lf 8389566549) (lf 8389566549))) (node (node (lf 963870385950048390) (lf 819754092724666420) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 9002857885867424759956) (lf 112160655638556) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 135804653068439) (lf 85221680873486) (lf 135804653068439) (lf 135804653068439)) (node (lf 141304157438144) (lf 1108015258624950304) (lf 141304157438144) (lf 141304157438144)))) (node (node (node (lf 9597689991) (lf 3506487) (lf 9597689991) (lf 9597689991)) (node (lf 1466531) (lf 1134990678645768216) (lf 1466531) (lf 1466531)) (node (lf 4094009373) (lf 7896071249239915102252) (lf 4094009373) (lf 4094009373)) (node (lf 12986944728738600452128) (lf 936845489918836784) (lf 12986944728738600452128) (lf 12986944728738600452128))) (node (node (lf 95118293049477) (lf 3473789) (lf 95118293049477) (lf 95118293049477)) (node (lf 15772016811) (lf 1135017066924834888) (lf 15772016811) (lf 15772016811)) (node (lf 98531217821732469624815622) (lf 123157382692916) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1908841) (lf 8707754990291166740488) (lf 1908841) (lf 1908841))) (node (node (lf 86321931657363) (lf 1134996726765027356) (lf 86321931657363) (lf 86321931657363)) (node (lf 11879702701) (lf 8265042148516679974936) (lf 11879702701) (lf 11879702701)) (node (lf 61028331806735) (lf 15033172046) (lf 61028331806735) (lf 61028331806735)) (node (lf 1135041811574325428) (lf 1107967979624333334) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 3825410069) (lf 12215148598) (lf 3825410069) (lf 3825410069)) (node (lf 93696104703966975552176150) (lf 1135001672419213342) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 6510256201) (lf 891797948303196180) (lf 6510256201) (lf 6510256201)) (node (lf 3326217) (lf 9002947946860493013028) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1188989885655097350) (lf 3227975) (lf 1188989885655097350) (lf 1188989885655097350)) (node (lf 1368103) (lf 109960827043870) (lf 1368103) (lf 1368103)) (node (lf 4362592303) (lf 9298113870836938735660) (lf 4362592303) (lf 4362592303)) (node (lf 1892581) (lf 1071965573368102982) (lf 1892581) (lf 1892581))) (node (node (lf 96216999387275) (lf 105562780491840) (lf 96216999387275) (lf 96216999387275)) (node (lf 90673421238059478307651620) (lf 6641530511643681980440) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 7047094345) (lf 8265105215404137693238) (lf 7047094345) (lf 7047094345)) (node (lf 68726792233005) (lf 9076861010750892507148) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 6641530511650192507012) (lf 138549404860446) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 12148170899) (lf 123155503644696) (lf 12148170899) (lf 12148170899)) (node (lf 114912656949392) (lf 738675560167014408) (lf 114912656949392) (lf 114912656949392)) (node (lf 958521) (lf 792724797103849504) (lf 958521) (lf 958521))) (node (node (lf 237595) (lf 918844280247222339) (lf 237595) (lf 237595)) (node (lf 9076653868811560468630) (lf 1135006070465789982) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1827037) (lf 1071941933532561430) (lf 1827037) (lf 1827037)) (node (lf 3277079) (lf 1153055656837546032) (lf 3277079) (lf 3277079)))))))
set_option maxRecDepth 524288 in
private def p36213 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x10ec1e051a78c5646963268666a34705bc31b85a4a343144c8cfc6a70dcd46768cd8cc508c2310a8cdc45708a2114c6284f298bfe12443d841bd83ce077479441b9837a006c0dc51999f923df41ce8f308ebf04ec0bf47598c56199a38ec75f0d061d6238cc71d0d021c628cbc8df1077231c41d51958e821d0c69251938d6a09f28c8c59d0c25463e39886b10ead0f968be918a87c70f941f1844ca31b18c48c5c64f0ccd462624783f4a30f04ec0db518590da22e2134c25100620bf413451838152040a8c0c0a901d5059e0b39176a2ff096c14ec6db053914ee245853aa2fb18ac31684d4a2f70dac337c467091a12ca336c66f0bfe19b2435c43710f221aa42ec8cf10b945e635884d50c6e168c25251778c6e1292113c203044d45d6103820301d1162e2c58738a2e702a4082517184ba0b640124a5b948a290c11d8a5aa2df13748b6d14f00fd454e0289152a24740cc891516b879e0a228b4c48b0959459e18e872aa2cb1b2426ec4b909b9401e3bd8781200d458e25c805d09bd458612d86d70d25457e144915d82161f52890c4f72241456e1928aa8957f456c55f873f1571456e3a0874315e9456603d881f903e23543eb48479192211a8abc6e1050e453608588b29087234c4215121a242453403d5155a26e22428a9c4b909ba454603d914f90f6453646987d4a297006c00f8104a2930b5c1a3514785ae1caa8a2c03b09a5450e5688a7104722a2a890c4b904a6209c43d82890ec6137a399c6ab0f261c4c2a787150e661e9c33347338aa640b43c987bf091a119c3d1873308960dac2568311056e04b415c912122832be489fca7104762a2a89ec47f093944ee22a849ea273115c3c5513791a621ea89acd0f183208f45b0513384a209a2898cbad171208f4582512f916a1b823c5c7850f1544b61a3872aa2570a343955129a25235ec0e18d78a25307540e58dd6a24f1e1422e878aa24b1b2c3735123885205fa890ce290eee386a88fc7eb10411cce3c986ab0a86153c3d386130e66166c3aa511d8e66184a88dc3970d3600cc13540af85ae02bc08151198ea21e7288bc13b030103c628f86190a6503b6076801301e14456328876f0f61444e1008485031e08c2888c201090e03e411950e388fe438a887c74d0e8e1a4a886c4610dfe1e3a885c65f0942442645488ab10e9441e246864f0f761ec4369846b0c5e44163cf86ef031117d632791048a770b5c1b0834c8a6b14d42fa853aa20b1eec881c48d0f6544060ff8597043112de31c879e83131e743cf87310d561a4a0c1c183002a062225ac4b7087212d23e3c045099d1f1600787c70f8943fe37a8528a1fb02b42a080eaa1f301bc87c50fb86c241fa87cc5c1215943de24987b4a1eb1a9c26650f38d3609a2878c4910f5d43be2cd859f0c2543b636c90eb8e620fac3b850e9870a1132873c6330aa943961be83f6a1c7115c25050e1827606ea86fc50709d5437612c80470049436e2c48612a1b3142486450d78d5a153c26a50d591aa1fda460c8d31181434e6e78612a1a31ad402384d0a19f235440f50cd8e621dc2865c50d21931b3c27550c780860ee40c240b5840e02d244cc8c31131427e0588104901f427c40750c58dba0d223e9c8190cbe1f4c4564c758c8a192c63a50b3a166203a3e7c7cf1029430e14e86d70db61ed2860c6dd09d542fe12d829ca17b05040da50bb827606d285cc5770ccd202e318880aa16f0b5c1af834ca16b11cc11250b391ca2292858c17902ce0092857c16302e60092112c637044942b636c84eea15710a4233836b095942a636e84eea13b080c84e50a784b61b7414e47eb91921faa852cd550f6e355a445c8e511151fe646187f8917f232445f50a38e621d52446c805114d1f3e3e7888c906f236c41b50a191b2229a84fc8e511ad424e1019092a13b18ec2348226a1370d94257509988ce41da816c63b2059425e42988cf100d424e31e9092a12b081c082509388ee089a848c74108ba1e32847c36520f9423642988cf11b9422e16b8348a1130b5c387827106253e6e3bd877f1f35421e7cf87811f7142163e888e0a10702dc37d9076a1032364838507f88ce12b2838c45b20e141f621484aca0f71094818507984ba097c226507785ae0c5a83ac0f306a141ce23a87110f4141263c29048a0e31e1431487410f1941be828849ea0db21c4402c8db100941ae828849ca0d309b42368310a0cf179c69f506590e2214646d885092032404012506381c609dc18c50618996009282fc3a720ad41760a3873b0b49416e1be9056a0b3115c22a8bbca0af0b5c236844ca0ab07fc3148218a0a71e142088741093a1e2c828c8d910e12cee20a84111675413e237816d094941361bb83dca09710840fc50498c521e32823c17503f5411636590438d4a1b9a820c6b109a5042e46988268213042400c810aa07f15ec2bb8adc915f21bc24e48778fa621da3e1c7c3115e19f241fc8c7107d40f609d8024a07716242d248d991b6236281cc86f206f239440748179156205a81ac0b7062d40ce211903188ca12b2817c46d062540b610180e5101711cc11347d18fa2202a815c68d0d0211dc31e84a5044a1e840b6875a844b080c0b78224894b080c11244a3894a10b4251502983fe187422a82470431409e1008645090208c2812c09f03f5408e37c844b0c25) (ReplayFast.packedGroup 6 0x7c0834801a4760ab439047f7919620023eed1cf0dc11c8676880050a0a3b443908fcd009e21ec91d87dd1da200143bb877b1fc23f7c7f185c11ec21fdc91e4721a4761c841538fce8fef0744002802b237a04c43eb87df11aa21b43d187f711723f7435c8f331fb647be34b86e09e671ac48f787930b26463c1c5815a90f748ec3ee85a71da200147eb84b90d76014426f887b11a61f543bd8fdf237a3ccc002877724663f82788d06d09351f7691d8ed1000a1b7c3bb877b1fc23f7c7f191911f9a1af402787dd1ec20fac86687a30db23f747eb851b21c23c4403391ed1e6607748de87df10da22e437086971fb61e4c5b08427231d1f7600287771fc21dec7ef91911f9a013c3ee91bd247b48cc79947dd800a46447e686bd0fbe1f7443688a3110620bc8d683c7219a1b647eb9215897248528c8c6db07d243322d0c5a123210a261298288a427094c35e9212a3bb11c422650e184a6488c19791dc9eeb1b4c8f8429d80da096c1f9829c918b1aac8f74721a4763b4487085a71eea3f5c00283530dbe0b243908f610b822312917c0450049231691880048e43001428281d10002001491885a71eea3f5c03880050a0a1f7c436922f214e0c7446288b9000a3f8c3d18fdd0d721c8433986e0a45f48f4002522b809a46f43ff922e9eeb001428284b90d76014426f8f75245548f61f492318eee3f82870d0e1000a0d4c36f82c9215301c485451bd8056077403e50e1800a3b441a986df1fae146c91d82c900a2001435d850521c23ccc01581dd00fa48ac3ef91d910da3f8445c9230a1c30014282923d237a3d8403683e721c148f602880050d7612e428281c103d648ac90a8f60a47700143c08fd2a397094c8e552398d7a470291bc06b09dd48d635c86e0a4671cc48fcc6b123f148c636d83e9219a3f7c34c86e0a30b46143ef522b800a13f4915522f826207240d145bba2ba01da2dac5bb0b6948b63ee835b114621227ecc4f109d500167ec86a7000947d603785c109d9476e31985a4a39b1b3c03284ea800b476c7ec86cf239a00128edcfd923ea3b4416191daa3eb3f5c27d8004917b235445e47ef91a61fba8f9c82706b5478e086831d06b5478600f810ca3b73f4c7ec91f5000a3f6435391cd89e21b9a8d7c64f0cd521864728861086d1ffe3ff88c30fb500167ec800510871b3c8f94005a39a3f6442182c31fb247347688f75000945b637b872a800b45b48ed8fd723c23f343648ed11086001415f8fce800b019c7888049000a46bc8e0c25323c545b67688f61238247847b08fd71f9a1b2476880490b5a12e48b6522b90f6234c3ea8000a3b707047eb8ed110860124915806703d63c44799802b00f21f7c436888323b2476a915cfd723c23f343648ed1097201247b085ad09be21ec46987d5245307040005227906221b44628720a3c30abc421cfd723c201844218f60a43b16b490e51e19fae3b448f08fd2a3b7488c8ed8fe0a44b1a8c04052238d82158426e52218d1a1caa90ec4b90d92487490bc3cd23c947368e68ed11fb20b0c90b521f8d9a433290ed1d109bd21fe07e87f110fd486e31b8222a4331a0439551ff8c1a18242e151f58d9a47d2421c05b1fa612e41588fcd04a61b241e691ff0511209e4218826a42f145c7e987790efe3f847ef86cd208548562d684de8ff7234c3fd5213879a0a22902c041240948461f581b8a2d7094c8b5520f8dd21c0a906c68b0049482e18e8106a41312e41eb85b323ca47468e88880a40f1a8c0208509240b154c26852038aa248062a28612a3e71a9c8f945b58b6a184a8ffc8310b5a21b444184dea3fb19443d951fb80a24762465c86d119547e62d183b70eb547de0548111020d47367ec90d9239945ae363916aa3eb1de47f040818dde1c5a03fc4930899000603f8001010147ce28486e6a3e31bbc39551ed83d643828e6cfd91fae01448f08fd3055e3f3412986c923e20a1c8e68fe30f4647b28f8c051097220c4413886d11a6220c3ea84df0bba01fa8e4d1c90e2547be39887930ea947b67ee82bf064e3f3a8f5c805102147a610f8186a3cf094c36383d70511479612986c90511457e12981cf079a457c03f51e3864a0a1a8f0c0510972079c3bc877f00fe3f8c7f08fdf0fbe1f74366873110da228c441882f23c23f348f183f31ec216b426f86c10f463f728f1c4b90ee21e8c2d38fdd0d82137a8f0c4b904a61b2414484df078e169c3b8516da2da137a8efc31d021947367eb80511fc2476443d88d30faa47328eec88123a20a1a8edcfdd0f463f8a8ecc4b90d8a16ac26f51d791661b828eac7df10da22e437051d38ee21b4c2fa51d1914620ba185c30b0aa603aa8e7d137116500160368fcd00de3f5c36480671e2200040028007064a0a1c418886d1106137c2d385ab03720fac7f051cd80fe3dd60f18f74a3970c9c14351c98d1a1d528e3c7270d25172e28591448b93172430385caa18301c486051c58b12171a8e1c7310d621a4a8e0c1cb1ee946fe1eb91aca37b07442d68b5c8b671b142d984de87fb228c3ee43fb87f611041fe51bb806a043c8c041a180a608ac0d0511b84a2446a8d6c253235946e6246907aa36f20ac3f8c8c90fe146d600a8011036946ce00881b6a363094c14391afa2ba01f28d6c6bd00b20a228d5c8c30ffd46a603584ea878b09cc0be83c1878a)) (q (ReplayFast.packedGroup 6 0x29661588fee949b3db452c8f1d149a3d84947c2b7057649f27b0c05f016e49d47fc8fe7062a00c41798a95007602840e08f6120060b0c0f790171f7e3d1444b820b0bca04c441187f902b13d860e0803b1ec241043bf901c9ec310047f38f4502620e5c54882650782208c35887f909a6164c0ad4a4d813e13c47b692751ff23d847f78a4d20060adc1618fe7202e00c4179869b0d7a44bc44b4a4d8802074c1e683fb14993d8605b92751ff20ab415190031fce0c540e982f3148d29667b0809f1ec23db4285900f0b9216b452c81cd1f7d3d8693a8ff9016e3db47b0928f0b9201940508039006e3f9c18a8f4505e60724523528f9eda4a342f785d914b14a3656c8a51032229fa7b0d2751ff202dc7b68f611e8a00dc0f78fbf200612641158a7d251a119c2568443062d4a3693a8ff91eda3efc115849914fa4a347f3848d20f6429a946c0b704c20bcc18a8a749ec349d47fc80a51eda014c05b8131005e3d847df820b056e3f9c18a825105e623dc06087eb0f914a2e1158fbea51312ac81052878d3644be867912ea50b416c80d528389fe13cc80b9281a39a403a93fd0cf080e09aa93ed273202d2bae0c584d70aba16b42e48aeaa4f71e0480b5275858249d480b5007a082401a93cc16d08de18ec2525277867a47da93ac2bd24e71e0480152718ef64072937c7d70faa433c085826b22660a1c144845907260b4c24187e510b60f72936c04f237906ee085926921f6007c0dd526b8d920174193855b220149a6364805d0216499e9058286a42b0d0c36b90be833f04c40e3819e80b7016c90a5265883e12b292bc3070de6495a257c489095d21fe02b9111065221fa926c5ad2499498e2f685d516d949861c2858aa4bf0b7c349525d8b46135292dc3291551496637b925781560b8a92ac5ed24a717545bd52518d9647c20d0c1310341493e32e8572a49b074c52c524b8b5a2baa924c4910899491e3178798a4270164909524590c6200a848c05521211f763ee84dca4871bbc8e141bb878e06ea920c169028948fe0c984dea43b487407e523d807648ee35384d0a4730c947cd510d879a443264ed0d50ff9322e64e819d191548c6562819d15ed489e55b84111595488e31d8222a43b1fc43e4521b8c12199a90bc8190bf941062d19040a413019427452058a4a02d28fdce370c2547d622383fea3a30a243e6882ea2431aec2ae9120a38f02b42a290fe96bb17542f68b5ca36f1aec26e51b180aa48e28aac6bd050d448626e91550ae5443683991d121f5441e35186e6a2032c3c83950f38d5a1342870c48f07ed430e0638024a12347943649089864a2c3a843c63108de089a7e7c63104453c4e2ae855b1e253e6e07e91b7050d2c3e4418831050d23963fc800e91b72d545928239161d13b636e84ec91ab1b3c27640f581ea1f12469c1e91f9d233e36391209197187488048c98da6471a463c04f2361230e35e88ca91631b0487048ab80ba4872399c6ef0e6522a612d90c291473e6c84348a1809648e244fc04f2381227602e92088b6712e42d9489b80ba485a44bc25121e522563c2910c9127441c2fa40f18ad603c210cc1ff043108b6100822c8467080411947918f0a1e42133c25104cd0996128826484d70944135421b83fe086a10ec1ff043908560ff8214842f07fc10b4235840208d2118c201046108be100822e850b094c14244df8972137a143c253050d22261af908890f31e14848478d8f0a1e3226dc4b909b5138625c84e08f1f1e143c740a790f2029a40cc8791031203643c880c909b22ac42647e191561f82443c8ab115121b645588968fbf21b43ef47cd91461f32440c8a311011fce45187f28fdb228c3f647cb918e1f2a434c8c7111104e6467813890a7233c429484b91b6212a3f2c8db0fc9219e46d888690c72394431485991ca21622c3c8c30b0d0b5646482d490cb2324449481b9192206a3f1c8d50fc51fa646a87e88f83234c3e0467d916219f22fec8a10bf9218e44d85fc909b227c2fe484b913a17f22c3c8950b0d10de43484369067219421b47f590ce10da3f2c863086d0dee426837a8fc7212c1bd42d590660b5209cc7f50271029e3f280a68fc31f8c05347cb8fc2029a007c7cb001d1f263e4800e8f831f0400747cd8f9a003a8f2c6c900ba464e2ae84dca2cb080c90d51158daa139a888c057244543ee02e91e4a1db13ec8fd50a784b2464a134c69f04d141ce02e9164a093192c8885027891643ea405c20310150516102814485c709741714fe18482409a110c2030441088e10182228453080c114427d84b209f21c4c25f07113f7e23190489faf1b648fa4fd3892244527e6c071214d200631c90728e43152c2684673888e110c1fb4005800a3f5c339805d10023f3218dc5890b85001618d80050f021ddc3bd8fd31fc23f7c2e090ec86371c8491d4315862a10f418d4f61828e07d2390c721055a3d828abc50b09d53d867b08fcd00b219cc390850b00b219cc390806509d6001436c9230a29b019482dc6d509d53f8e37787129fbb1ab49024fdb891e416a418c86d10613f3e01b8061014204ec88b802501b618ec799c5250aa919ce0028fd7247620047e684f90eee3f847f18721000a1e8c7ee8673057a3f3a339c2530d760c9c46582870ce6489a768c1150209232e129832722ad22e68a686e090f7) (q (ReplayFast.packedGroup 6 0xb47f386a903ce4a143ea800109e214043909012a50b0574773810b226e23049428fef201e4a6e03890d88e474a0c77f815d1dce406c025928b0faa44dc9428723201d4a16634911091831b0c44f472587324a7a391c15d1dce012c8fb8ff925161f5480d8329250a230439186770e494a1680d855f250a1434809528382ba3b9c8fb8ff920360ca40258029014a4a2c3ea87ef01fa157c2b092852506404a945c15d1dce079c03b528582ba3b9c8fb8ff90096406c2b09285201e3db486481cf00e201dc7f787d50d86042c44f52858ac24a8480751f7a0360574773928523ee3bfc01482bf0556400c7f786c3251613c494d8f1d014a0cbc143882b105e1fc41fe80fd00ee15840e7900f1eda4a8603790c8a5370574773929b201e44842809012a537057427d8ee6a517406c1558fef02ba3b9c8fb8eff00524a14945901324ce3c7408c901b0d860574773807b0faa042c1439297863a0422890c6cf2241499e361802924cd4a2e80d82ab1fde1b0c0ae8ee723ee3bfc014929b24ea4a5c945529f8d4209aa94ed27d00f94a6e278815d1dce47dc77f901b0a12403c94cc6c1252f00a494ac55b22a54a4e29186f8a51f0df41fc528ba01e3c7436791a8a50b0574773804f05563fba941c50d201d4a068a7805aa4fb078c7df51f7857e400c93d901b05563fbc361815d1dce013c15a8fe7057e400c93e828710620c741978f6d23ee3c7293ec15d1dce00b42dd4c69808231a28fbc06723ed49ee0ae81e71dcd440618e9100a4eb1b0c0279267865e482e03d91aba2ba0a1a890c50d235142260ae8ee709ee4684809500798ce3db27b0c50909a1305636080510052156c60a84dc98d3057477384f109ee2c3a633c1cb1f7d30568a78078962b13d43704aeb8fce031252cc05f021e02a49344a4d80620bcc89948d3872e09aa418c059079a0a22411c5ff0b8d1fe623690768ae705d481d4511835205120aec15d251e3f9a0aec15d24ea3fe41308511022e043c8098eff062a00c41798573201e13cc3fc8517202e1a6c44b86bb225d1fe60ae8511022e404c087927504c20c547fc8eff05e615cc80784f31f7e197402f803b1046262c6348f6d01321fe40ec8f45230e469c46984ce8ae7017c28590c92026405c27f8c6a8a23057493a8ff91e3a14447b680610ae6404c08e8eff1f7e00c41798a4d201e296480b8897103a2084085884723620d747f784991061296628a90c8949b3c740ae85732026047477f80a524ea3fe4179803104c20c5428a8057149a405c91e852b018a1f9c3f6810b104a44cc33891c114b1293644b86bb09f2207489b809909be177459545738a223db478e8573112319747df457380c215cc02a80571fde403c416c6dd22ad15ce030882d0ae615742af9285201d15ce416806124ea3fe42b990172192403c279909114b115ce93a8ff909fe15cc448810b23622baa418c2ad2005144678e80530a22404c7df865d105a20c480b8a4d162a13cc9404b1584563052526c55d250120c678e80530a22404c7df865d105a08ac27f9121201e019460a855f250920b6278850b0a2e403c89090169047062c80785c90b5a13cc63347f9a0264a0c59545119e3a09840ae92751ff2047477f83151f7e0bcc0e6822b01322c520ddc6070ccd06860ec8fbe82bb00ec0d08511201e4a3c0dd90171fce018493a8ff902ba13c427980a1202607a435384d31e8a3efc3908eff062a4594179820b14c505760d08511201e4a3c0dd90171fce018493a8ff9106219c434a86a1203a145c416904101420ac42698f4503823fbc2c980331f7e01745268265103a208c08587f92382057478e820b24d202a477f4a4d85e63bfc3909013212245cc78e48318376405c7f388310376405c7f392751ff20e2c52681e903da3d141e080330d4a09ac40e810b0a2e0ac48928fef2036017436491ca949b018428b80a09063145c559882d80c2145c05082c303d2400c1cb8f4483773f9c01d927303da1a6c27c86bb00c249d47fc80a1055a3fbc02e8515202642443708f1d116644dc0dd85a709bd144601d81a10a16018405081ed200649ec03090c8834349d47fc8f6d149a3bfc01a8f611e3a014c418900f00ca068480b8511056223540508fef0b4e0704161832520060f34142882d23564a2c0d241a183421af4575d20b1fdd0686418900f0342169c2859208834320c480780651eda3d8478e8053149a3bfc01a92751ff2482c7f78325050e20b48d5850b014207040d081ef200d20c67b68f611e3a293477f883124ce16b4029803524ea3fe419286c915d6405c844927c83433efc0d08f44a4fb4a44587d0130d4e1c82575c6c909f22c3c26f48319eda16b478e805324ea3fe42788aeb202e1aec26f8883106249f48e08feea4fb2bac80b920b855a49ca575cf6d1e3a146457590129ec3293477f8f6d1ec2482c933cfef055a0ac493e520b89e2482c285900ea4170164054805f0b5a1b2426f88831062499a7b0cf6d149a3bfc9478fe700be00d493a8ff91ec2400c15682c31fde405c02c869b2416403c2e484f915b316b456c520ba416230c942520b89fe404c390867f23513d8602f8035014207040548f6d0f021dfc80b901d05621a947f78059079a3d8441691ab24161b9a948c5ad09e6137a905c68b0d9e0094807812f0b5a068a7b0d20b0509) (ReplayFast.packedGroup 6 0x1544810413981ea011409c901707e241049385167a2ce0a1a1f8c12f1fde05747738139202e1af478e84f125821f54085804b050e0c7407a81a10f02400c3bd901d23f2067e344922082733c740ae8ee7005204bc7f7819f201e1b2427d81390a26404c1bcc55d22a504e607a815d1dce067c80784fb025e3fbc36484b90d4e3c740528029008a051c129804b1d3e3a8c268852b25821f5c3ea87e90f8a042c89b80c501860a1c87d805b09be117c195832d06f216a409c8832833f1a9c07a81a10d96011428484d30b3a067c30490c909ce01bc2e3419f81ea1a9c022850909a606843658ea10b42194427340f5825e3fbc0ae8ee71e3a012c7a2802b07e2400c0ed807701ea3db40cf86c90d7a403c80b916d80de43620cfcf45025e3fbc0ae8ee700563c741f890030096076c03b87d5021647047fc9193202e0ad47f386a703421b2c3ea9137251645b207ac7d50ff6042c3eb825310620f340988679050a03d40cf528b8fae433c0d0911b202e4a2636591a0a3d30e5c1325193a4e60fc60ae8ee71e8a00ac1f8901723263fe40978fef0a0a49b43eb90cf1e3a012c3ea810b0d7a0a241e384011d3e3a8c8f482b31fce1a6c135926f0716062c0f9842aa3d30fc480b919325123fe28c9c12f1fde0574773802b1e3a012c8d8882f07fa077403b43f182ba3b9c0ee815d1dce00ac78e804b00ee04bc7f7815d1dce0ae47f3802b1e3a012c3ea810b057e3fe48e08a470d92407480786a503420d5e2849124825f04bc80b835707e1291e350839d00ee224640f826a86af04bc80b815d1dce3c7495c8ff903421b5c4488fe706ae3db40e792a486af057477381e700da04bc80b815d1dce4ae47fc88911fce00b478e804b25161f5c8678725203a1a941ab81a10dae096c8c9838b072e3d1409d86e723d23bfc18a82f3148e144c0934891825e0a9480b4357825e405c78e92b91ff2068436b81c106ae3db4157900311224a960ae8ee70d4e012c0169193072e4a2c1cc8f450faa40742d18045226e134c27885090a26403c80985ad0aba136a1f8c2af20050d5e0e0812f202e05747738f1d25723fe40d086d704b6012c03682af20060fc485f82a5063a3f9c01680770fae1f6486788470e4a4074352919307160e5c7a2813b1f7e12641ab82f31dfe47a601e85a3004a13540678186a3270574773802d009601dc3eb90cf0e4a407435287d5226e09ac132867105e63bfc8fb916da0261b9c0ae8ee7009613c42849193201d0fc6097901703823c740d086d707e222440ae8ee7009600b403b87d70faa433c89b826b0ce21a5437385090a2613c4956900e87e30fb41f881a10dae3a848f4844d068245b28f4c1a7087a0e2c0979017055e400c036825b0d4e0a947f38399072e40747a280450b4647a4012920509a947a601e91e8a3db1aec02d415996de15ac5bf412f825e403c0ae8ee71e3a4ae47fc804b02b1151602084ce82b3068436b80711fb2057477391ed00f60ff445b87d7219e3a843c0877b2006407481082a11fce094434d889704d64b4c37082e507163bfc33c8041254a3d140ee85450b26167c2cd92a702b212fc27552a783421b5c038825b1d424b522a2c0410d6213542a2875aa54b01042a8c6b123f2168c26a85458a8a15443d3911ca3db0574773802d254e3f9a097c15d1dce13f435d8f1d00964ae47fc92a50faa44dc02d8f6d00da13742ae901309be169c3eb90cf09721e0480182a107ce3f9c8f68251005a225c9698f4505ca3bfc0ee85cf0082152c0ac812f037d4b560978131004a3db4056861321ab16f42774159a1aa1f140ac80a3041203ba952c15d1dce01ec000802d03ce4a947f352d38d362932968c6b5008e1352967c0ad21fd4b36438849ea597211c1ad52c98d7613f401692c78d364aba962c6f705c54ae693e82ab202d4ab68c99012a4fb0a9c939501b8d1a1a043ad41a1a036068480b92ad25723f9c93e92358d3648d293ed2ad02ba3b9c45b83fd24f94b0e34d86b9225e2932960c029257f012c03d52bd82760ecc0c252b9a5721f54085901b0342405c0ae8ee7257a3fbc027872325674acc7fc52bd83424aee9539016a5734ab495bc15d1dce49f693e8000a56b00a403d52b38f020acc8014c6798ce01f2958c0290d724abe8ea807aa55b057477381a10a0a405a29ec53d0c254aae1fe8000a553013c7f792a78f024a961509002a547079c000529f8a0e2c3a94ac5a324e11f7635c855b0fb947de3538513161d06860ae8ee70342403c27d901b0342403c360815d1dce01448fb8ff90d4e4a547f7832724d60a1c809882f0a260ff4587807b00523bfa94ad01b0342403c360815d1dce01448fb82a51fce4a7c016929520254a7e3538513161e3bfc7fc815d1dce3f9c016807b0fae433c1798a4d04ca1a84157901d20060e5c7a291cb808a4102587c0410e4123060ae85011dcd06860d0806b21b122461528fe68fcf1a9c7b047238d86472a2bac8910ae906868fb8ff9203605747738f1d0e46400c0d0810b11820abc7f741a18e46400c941815d1dce47dc7fc804b0faa1f9c03d8077161e3bfc052929f03423d1294fcb0f1dfe13c494186a7008a0ae42688fe70a564a1617980c4961f13c40ae8ee703423d1401e8501161d4a0e0ae8ee7005a0ae47f3472382ba3b9c8fb8ff920364a0c77f8723004e)))) (q (q (ReplayFast.packedGroup 6 0xdc425a4c699fce3bfc2b38fbf0a3e2e94670862718d13efe28f8fe70f763bfc2b384591f7e2f3c31380bf06e212d42148b81029e087440488690a653f9e3dd848d0c6211a4113811f09653efe37f862508b21d043c88f6d91be21a42984f458c5619a277fc57d0f7631ac32786690c56179463e4ee78a6e3a8e4348808883f0dc42be87bb096a107c32786690c561f2a74fc5290c2531a637f8895017e319e46f88690a6d295606c822691830c4444dc2db0e251fd602290f28f971f2c5b085e516ed1f2e2f790668f4f1aac3ab868d0e2519d624484172061196e5ee80bf1725191e14583468b5331dc6a580bf1781167e11b8bba8a4318c411343d5809e13ec364807d229e137a19ac1e9230d0be652a8a4901f229120d0c04b00ed057640f800081eb068407a82f9049a04e4807815d0d923fbc15582af1ff2167c44d415d8f4e19d432385a9034203d41268139201e196c17c80f302ba3b9c74f8ea3066a3db41e58ff91fb2226c1578fef18ce0bc612884b90fae1f54867810b226e44cc87d84dd09be0bc417383d507a6065c3fa87c50a421f2a44dc0f502ba3b9c32d86750b521e9c3238f6d07963fe47ec8eff015209840d082c500d23c721e5c1a101ea093409c900f05f20aac15f88c11fde400c3ea810b11350cd63d386470b52068407a824d0272403c32d82f901e61c7c74f8ea300ce31a43eb87d5219e042c899826b0b3e11647fc82ab057e49dc7f790031dfe43ec143838d05d60f2c19a459f834203d41268139201e31a43ea810b0b3e019c3d386750c8e16a432d815d1dce3f6477f80a9021931a633a92b6918319d42d482f9057e401c80147a7849a068417c86cb0d2a1b9a33ac1a101ea093409c900f05f21b2c84446479fce068412682f90d5244922d4c1a101ea093409c900f05f205747738027005a00ac01492831fce3d1477f900304b20a940548c691fde22ac7b6859b80ce40f2126c4f10cb6093446082f909e2057477392832546400a126c2f90a12403c07a815d1dce1f54085824d005a00ac01492831fce3d1477f9003054a02a47f7889b1eda019c09d90dc849b0be4284900f0faa042c2cf91370a26404c278865b01ea093480182af1fde1b2487d92910b35167e32d80f503420c741a18fef0aaf1b24143424d85f209343ea91370216142480784f10cb6068436580f50e561a3437a86f70aae3f9c1528fef0d92226c87d859b89be19d47b6455782ba0be420087d7219e1b9407a81a11d42098439282c5203a092c24885570b3e166c30987a72041155e3ad875506fa4772126c7d910361f5489b810b05f2144c8098509201e13c432d80f501e606840ae8ee71d3e3a8c15582bf1fde400c364889b21f641cc26f8f6d0796191c2ab85a900ce49dc77f8fbf0cba102c12650078cb60574773927b00f93f668ac8a4c8ceb0f1c2d391e08cb7068417c80f502ba3b9c028900f0aeb142409c42f982ba3b9c80b82f91fce4aa417c8fe7202e4acc80b865b201e15d47a2900706a60be47f381a10daa03d40358fd902ba3b9c01588c107fa22dc3ec88470faa042c3eb84ef0ef61e04023901d20060a841da8fef214e094c35e915505120b94370831d078e0d7433a84950856431c7b681310f8a028c08650c78352437408480a90259401e0d080f50a0e04e22bad01724e615d417c8fe7202e196c80782a107663fbc35e90071166042c8fc5007a02e0be47f382a11fde1af42ba865b201e49c41fe901703421b5407a806b1fb20be47f3815d1dce1b8434c901d0b46431c09d9007000149c680b82f91fce0a847f786bd076615d432d900f105e47e68aa8289063a0f1c21581a10daa3a8439590210f521a3437b84a9089a223e09e83888aeb196c80782f91fce405c94a92d10a56057477381a101ea01ac36a8fd9038200043ec88650272141c2ba90128cb70be47f3901702ba3b9c26b865b004e00ac0148f451dfe1ad494a84d325a2152c28d47e184fa03940c1465b82ba3b9c80b84fd0d7623043ea913700b647e224bd2c50899092e0349214814f148405387e1111e17f421b85650cb6125c12551f981ea405c35d815d1dce13f446087d5226e137c2d38f6d021647e47f790fb078e455490bc31d23c3019c8f081bea3f30be495d8fe6a3271a6c01687d70faa433c085889704d6455422c82d30aa14106016915925a50be60ae8ee705f2403c02892c9202d0be613080f50342057403582f91dfe02a493b82c91e3b0d0c08648c182ba4a7477342f9a02e068436a80f500d63f640ae8ee7005a098417c835325a60b3c1648825242a0ff41f3807b009a3db217cc1a10daa03d40358fd902ba3b9c0168ff905f220941fe800124f6400c1538fef106b013c03d42f9834203d47fc90170daa01ac7ec82f924fa3fba17cd01702ba3b9c016889705d60be434d826b034203d4079871f1d3e3a8c0278551105e0ff403d45518d7a013c8aa828906ee120c19ac335107e1fd21f8c6bd06af1a6c370424d83c6092c12682350422485a09cc06b20b504be34d802d0d7a012c3eb87d5219e042c44b826b11424554144837708b20cac1968861106a0c0207ac1391dfe03d480b91f72026230495b812f01ea405a097c7d5226e04e477f812f1fde3c740d086a723ee404c46091e506ae403a07ac1391dfe03d402281a11d421e043bd9003203a) (ReplayFast.packedGroup 6 0xc9c8695393840e04329c8c43f08960c5c10282072726398c6d393971c660bf4012825b0d162584724939104d2397440e86c900ba042c143831d021a264407c8dc4a72f081410390dca7274e4c1028207272e0bd417b939ba1ba368a9ccc207021a0c749055397887e112c18b8205040e267c01253958902127a4c7c205040e263c0125393840a081c6d8802504b238ec179843f08960c5c4cf539189d64e3e285850905914e3617a8da2a23318d42389118a71702fc10d53898516108416653878bc22bca9c2c61b20de1e3a439c47d07b2127c42ec85d10e51bd637a8612a707097412d8346a7031874810537387724dca9bfc2dd06994c6630c9318a6fb1d243a78692a6f71a2433f875aa6f3223432f46098c1a18242e3537794ce08ec53e5325a0a60bcc1d252b7810a44d61b3812a98cf11dc3ce4adb8c4a319c992459f8b3e44d42cf8c1915b64ada991c63d26454d6631e9358a56f4adc687537582da0f029b4c45306aa4da229ec6510a794dce359827ca6bb18f49ae5371851a0b129b7c42105220b121a7c6510f610d2e1a7844306954d860b79164a66f11bc99b4adb8b3e30649b08adaa6d30b4c18053658a3e14e2773c51f1dcd0fee14583fa95b72eec8c693690af618c456d936502de1f1a1fcc76f07f132c6208840b19614db6327936b8c6219a29b4d03f0afd4d9e145867306914d960fd811d04454d8e0d681f8a553124c3d94adb8b3e306456d935f25514d8611c8d0ea6bf18c4827535d82da4d6256dd2e115b54d6e06d9092a6b311dc2524adb88422b6c60c859f2552343c8cd84810c6210041008add18d633246a48cf10f0a0ddc9a88d3126af15ec8c5535581b6088a9a9c34d054e0d42954d2a91a1d4d463a086ff264a414c46b88dd10c2214c98f534f891a1eec99f53398f7647722cfcc192672167a9a6c61b10f14d2e235848d0f7212ca9a4c24b02554ce699c87bb1f7e2b729a1c74507454ce66a3934308524ce456e534782be4d162c88144a68708ec2348bbaa11f122c84753418c621eec99e533f88ca109425843f9835e0fe299ec64f0cd14cee24687b909614ce61b89300a66f05b411051f9828e47e2993c48b264d3fbe22f8fef0e8a20344719324a66b0f9c03690baa6671cd4447532d88ca12c22cfcc19265a167c5b0532d98324cb456e93318c62107c8d7c7bb235d4cbe07c92d4a65b351c11f8b60a6570e4c10e508da11a0e8277fc62b1dfd45de2349176a65310f421c843b05160d243d183f6907b20f43e8821ca13b036c84e532786d241ea992c6ff0c4a1e42991c4770f3d22563128894a62311dc112483988a64c44438849d086210bc18083a310a620e2988c83710a24c42990c42105894c7e21a82e707414c7624e842f07454c6e43493198a3e14da98bc099084e07ea98ac64d0cd54c4e355875b0d1a1c5a988c301086a0e8a987c64f0f694c3614b91888cfb1f3433e530b8e763f7a932c48924c94c2647185f4a60f1d0496b4adb95b63062982c41d09594c0e136837f07754c0624684aca56718bc23a864f0f6e12443cf87b10f661c1c95952ff8af618b433352f981aa4be297ec2d706c6124c1a652fb84da0eea97cc0c900494bde1b6826d05894bd63048554a5e714942aa92f18d5a134a977c84d11c14bb61bb92eb8e8a4a2a974c49d25cf41443c752e18c5e4b82972c0dd02594b8e28f8530a5b318c496c52e18c9e4b7e3db8668a5bb051c96dc18b03e54b6640584a5007a03340af8024a5af0ddc945c45d25154b562428649033a1d8c11a83dd1027217440952c58d62134295dc64f1e894ae6249834695b72b7456d8d0f04724adc5dd907d88e641f295bc2411a8d4ace3698188a55b1edc33652a984722eea953c11323154a962c68144a53b23643c6507d8c62295256dc46715b62b741b7848d20f94a5632580f904694a2e1d1885311ba1e32941c429011207e293ec4630c521bec3c7527b84da49cc93bc793062549ce13683bc9ff3119c1b08ff8a4e316242e2522181b2424a8fcc73b077d477620f866ca3a7486c2aa50c782ea0efa818c06900492b6e56d8b608f97119c3e54c0780be043256dc1c1047a08fc8638adb2062301a8a7c0dd062d44c63108878a06340c46a34c07980e44c43188d0c95b708f4563836b047e2b6c0e090c7047a1f2c56347cf8f9e1592898d0c7180e29545638a7f047a2942863c46708e6301e8988c07048608e458e4c07969608dc6035089a32e0bfa801c46b2005419e36c84e6883f107c81ec46720630dbc3e55021829e086280ed08d0745405e1e19013888e0c4a807c44306251f2e24687bb0965107e3dd841e8f7b188439f878c8beb1cfc7ef441f8f7a119420f90030f9617d43158eff091a193c3d891d30da64882803c17b09491f2e3e587bc90671bfc5e747cb88ca15f441984250f9520ce24684b08f7b15ec419862f0f7a11ac3ce879f0d561c5c3478892a0070da47fcc48b09653f9e245834c9dff193433448339dfe15ec2b3864f0f763f9c4198d4b178216a466a8d610dfe3fe47a28d589ff33fbc75185349fdf116430f80bf18d3055c10e48339fce1eec3278eff083e15ec6348cf5177e33446ab837703fe117c31484070f0a1d047f7885710a61f4446e87911ff208741778833090a30827fcc1571e8a35327f7c45f0746053c5b48fbf8852)) (q (ReplayFast.packedGroup 6 0x9dc18850458a921342263c205040e131c8228024a41b01448eac1e700f941166d382591c6600c412d84c71b760d7488384f1271e145c72e8d8300a241143ea807aa25f25e411c89f4a08b096c724805d0d920814085913700b6137c6f985a71e3b06fc1e390fa9b770814103920c982b0d2408644c786ba369c225843f008e0c4426347ff8ffe068a263c0451bba00ec6c1802703ba305426386d10d9e1b347248e5d1cd216ac1ea4c158076360c35184f10982144c2848e5f1cba30540408e64898f00ec6c191a11cbe14042cf8e0a86bb4e441ae8e631b4e00ec6c18dbb09e213ec28284c69d1b207c03b4dbb8076360c0228ddd03ba011c719898582ba09a2263ce61219239721aed391087e112c18b835d098d15d62cf8e1e898f36c40138047007601149c68e3b1b1a379426385751309298e02681c500ed26160ee8001034213ec28085051b9a39f474491211d1d15d66d887d70faa433c89b913325a647a433886a11d1e39cc74e8575108639f22bac05109f6077487684df16563a8421085a7243d131e01d8d8d008e38ec0228de5004e131c26285750fae1f5486791372266099496986a107163a3c74e85091cfa43b43ad87311d4115d627881dd000113b621f820308922e6c637815709da311c21383ba86bb4e4401d835c89db4e7c5cd435da72213b41ae8dbb0aea298c82d8d87130a1a7c13490cf116a4a246c586bb09f21b82596c0a50189298e9c8835d1b7615d427889850d3e144c2838d8b1b0e1aec89782688aeb0bdc21f844b062e184430285551b1214bc596435d89da15d478e8dab0daa4e5c86f857500ea4e44013843f08960c5c101938d1b461a7c7468821104a211c1fe835d06b60c749c98d99024e068453182431b3d3c762ba939109f6009c028807b0fae433c9cb8da30d3e3a369c691331b4523de36493988aeb13b49c880270aea23dc74680511e3a41146e59393063a0d0c72786c9050e20a48678269008e38e2822c0510d2e13f435d92ae9e3b014425c82f7004e029478e8047008a38e46f1825104d2207441088250f821fac1fe80c1029201da78ec69709fa1aec8ea92c09d1b009c74682f71cf63c743eb8829108a0d6c18e80451bbe4e4c6e391b10342392c0e281db0dae42fc6fb83e71cd93c7630882050c1618143078207219e09a486e91fa9d1b1b5486f48f78aea0bdc03a9391004e10fc22583170c2218142aa8e8d0a5e3a1c023800504a24b4c40e8821104a211c1fe835b063a4e4c0938dc9009623dc0d04e8d8c2218142aa82f700ea10fc225831716593a062788503027239ea596c12d152d15d617b84ed2722009c21f844b062e1844101860508922cb413082510d3e293440e882507fa411478e85550aea12e40288fd900ee13dc7468045078637841ce8b97188e02ec0a487c08aeb18443028555208a1a7c526882507fa20843f5881d04a20bdc03a8027087e112c18b857509e24a8c03b88f7024e04e474048f7804e080c54b8a6311ee14bc05d80450f8205246f052a38012012c062852f254515d634f8a4d104a0ff441087eb05ee3f649608009018a14bc6e485751cf13c76596869f149a20941fe84ed2722009c10390cb27423f649608051009e371c78e8e4aa743411427d8e81887e0bdc22583171d02098421f86050892183c02283c31bbe16941ce85971895411634f8a4d10421fac17b8027274203140048fd909e241129d3c4fb0a0239e29d0c69f004e14bc02293a109e2144c2848fd900a239e29d0c52f0d3e293441283fd251237840ee8001034213ec951cdc9027239e2596c4ed040a081c86e82f7087e112c18b86110c0a2cb4944855518e12cb6365852f2342001235fc2071e3913b6276831d27221afc5968dbb807635d2596c2f706b621148678269130b011c01d8d7e8d7f112c22284ed06920d3418e9391004e4e5c9c686bf0d3e44cc3e1d2cb10411afe01386110c161814307938d130a0d6c42483fd008a376435f800100ee13c40288dba8d7f08140e081db038a38d46f783e7036913b69c89397271a4e849d387c31afe13b44138e3089db4e5c9d387c30d7e35fc21f844b062e4e449d0938d004e261485f93a9055e38d427687d9108e0d7424c8e0489db4a8c9c680270c22182c302860f09e2079c0d080771b82014402691fb1bde448427681af0aaa00142978b2ca753009c6bf8985059e38e41f38def009a4ea403b81c5008a37629d4c6b90d2e184430586050c1e1f641fe8847116e4e943708dc109e213f46ddd1a923f5261635b86dd0da238dc71c80510d2e13f495747c38d7e4e449cb93a1271a09a44108847274a4e9c9c69391008a081c086843f08960c5c1018dbb0246298c1058dbe8d7f4e9c21f844b062e4e449cb93a1271a181430586110c1e408c0138da31aea1a7c899881d02161afc6d2872d809e1c8a35fc6e91b461a7c0139133219e22d440e93a91b5e1b4415790bf1b52368c1288017087e112402286a71b360eec34983970e5a26143e186bf0ed236da9d4c6b90a0a1b829d3c03b27214e96194835aa74338fc6d9802704d220941fe803b008a363c6f386110c1618143078207274206849d1c10d21a54e860ea8e22a73f05445964827864e1b0c027835b104e0a1a9c6d39f271a36c29cfc2f305ee38ea9ced39d06520c94729539d8c22182c302860f1b86) (q (ReplayFast.packedGroup 6 0x1814307820721ba0c449128995149a47ec73f82f3131e157c42288491b8e1fa486783fd021a099403d80010692002412d80c1004a053c0228dde949b184430586050c1e081c028855b0aba38fc86982f3021a01ec18e922c932b2e646d546c5840a081c86e92c28b53165c12885a91b5613dc0c680bb09da14ac1ae815d07d21a8c21f860522a61adc36086c90d8a36cc6d28db70dde096c3d181890e2516a6276852b0896081421f8203040e437418885a88b2f13b4295818d02ba02ec12883e906ba112c102843f040e35d46c390dd062235fc91282f31b1e156c63b44ed840a081c276859721ba35fa2cbc43f0896098418884ed1aea0634179835d02ba02ec12883e90d46081410185971af2265436592251d2e011437384bf0302061c21382c4932b361c10282071b1e156c4c8922e8b2f10fc2258261062235d40c682f304a2361c0ae80bb07d2111410381470b2e363c2ad8a99149a30540934597887e112c13083111aea0634179835d02ba02ec12883e90d46081410386ef0d96489438a86e7097e130401289950b2e365c3c98d9289db02ec12893a709d9263e10393a506b6477c6e344ed831a02ec0ae825107d213b44c78daa9733156c6d9498f840a081c9cd805106ba1a8c225843f04c200b4188807b0faa1f6489b88651ce236cc9128e971b4a479436493991b3113b605d8de3031a386c21f844b04c20c44128820317322e6c54b898f18c6049c02284c518de13b46ed8dde973310fc2258261062202ec10282071732009409688f4973310fc22582610622063401480bb04a2080c02284c109962a545cc8c65024e376c6ef815102ae000440f82649bb700a4103805125323f6403d86710fae433c132810d2732055c6ed8de70516485270dc18d0176057412883e906ba1844225843f0c1618143079397062247ec02880290d464a6403d8e3f0faa489489b8e971c353a9e308844b0c161114302860f040e0d249d14e718ab615c270dc0511d4d378e70d87d5226e063417982e5005202ec1ae815d04a20fa43518de31ce24a649cb8e3f244a3a5c753ce3123ca1b249cc8dc09d2f1b2c102820704b6009426086e69ce30bcc102820721ba38da6f1c18d017605741288de307d1386e0c682f30176057412883e9256a378e028804f1c960a9471b43e99b5e362c7438e7b00a213dc0148205040e437471c82f300f63f643ec8671108e454c2ae91e31b95094605d815d031a0814103825104b6009401390d91b5e362c74390dd008a38e46f182f30a02077400087d70fb2433c42391e906b639c418e8fcd078e0f9c1f48dfb1d2a16bc9154b978b3e367a526cd79087e11241578d8507760e5c62748c580f6457439141db9bc2076c73745bb809e16ec3914251a1b2081410390dd059102ee05d815d1d5606346d790611d22112c102843f088a081c2838ea7069a372c19490dd062238e41798123151d02ee0ae8eab1b1606346d7802920c20d742258205087e11141038e7b04a20d2412d90dd0a9200941888045017613ec8768e1b1d2a13144628e9684a305747558d8b20c23a440c68daf040e13ec474810d1b9502ee6f18e3905e6094402884b9005210fc10184491d260f0c350839d148e29346238b970292207405d87c0a7531b343da52c99b4a394c72588e91b853aae21f844b1d564b229c8c34927254e365568ad106aa2a72964d2c906b94dce3609152a5931a8c2a487170d0e468288fd11f018941861ae906101014b0e01680291b4547463519124a2a3010c9b94e1b8b3e386a876c05122a243b2862c7a31d2d418621f844b1d574e5c188492b925636520aec35d0896081421f82071d56057486e8311010105760ae906109fe3622830c50502b93aae0ae8505272e0574278818d1aea363c6bf82f325a6208442393a51aee3a9c754c4f91b0d3a9e2258445040e043486291a89cef04340914e7582162282040c6ad0101396e1f382ce9c8f01449644dd780ba230a474c0a50ebf158443f415d831a0d742258205087e081c0ae8d750d5a43741888d7f2586363c377877b1b26365c3c987148d7f01143af40818a9202020aec18d06ba112c102843f040e1e043bd877721ba0c4435f815d1b6a39d472190412586013c0258ea71caa37441f492148d7f36dc72290412586013c0258ea91cae1afc6e9415d840e081486e815d118a36e472390412586013c474415d840e081486e85a31cb639dc6dc8e471bae05749694e5b8f26396a6ebc205038207440ee8dd707d606d272dc6ad040a081c38a87190d1e418236dc6db0dae1b4c72b46db9d521b6c7294dd59baa1e8c6e9496d80a2137a4a9c3b9030d24ae3d18d9691d31aac39888c51d563964263c6ef22c106362638e61031a1e0472d418d898e39841ae818d27224ea4705859f013e4e441028207004a131c12d8259059106362638e61040a06340da83eb27190636102820727220634012825b1c9106366f984c71cc21af413f835d27224ea46d3844b040a10fc10390dd004a0c4471980310eee39a40c688e903923774919877b1ccd23a6164809d11d5063602c8253040624ac4748953131625b405c818d031e47429d4c4f109fe4e8672f939f8d5a41129c8c4c71cc20d74225843f0eee39a43bd8e671cd61aac3988793118a1d5c1da831109961c629c6c7771cd14a8e3438716a43f) (ReplayFast.packedGroup 6 0x169c90b429f849a373405b820700be3b441ae4039840a081c01c424d8ace184430280b70aaa09346c6829f0aba39f4032803b07d2142c34284d0853f09346c685670c22181405b85550c16183c14f806500c239f46fe87f10b8a492a3f8c0651cfa021c70f859f247a0f2e27a8e8e853f09346c685670c22181405b8555016e112c102843f0406081c1f490dd12aa282c18c80bf1321093607985670c22181405b8555089610fc1018075049a0a7c0048317024e01c45358e7c853f0f2c739824d005208141018501053e0aac9608e3b1d1e1f5c34d90cf04d61c9488d838b1d3a379402285a3030d0f2e153824d8a024b048ae80a5009639446dd8e99049a37f4129802925821f5c3ea913701f647941928e7d1cc60f2c14491ad0cf23a3c3e281311bca159c3088605016e155435380451ec10f2e1eb83cb0f463a92126ce510a024b043ec8865049a493c70f424d849a01d407980b70ace182c30280f9024a387c333865d15110936052804b1b763a643f880fd0aba39f403790f90daa13ac12684f10d8e46ac96047f180961fcc3f8882f0fb20a1c96086c90d8e13c473e8fd71d4136ee19786c30abe3e6a07dc2530fde042c143828501f619e40ca87c09b4736ec2754b1f963e302c11b8b4e963f090c11c8b1e94d715745354d9780d64e4a6c9c4f71d013616008810c9aff081c4d7c0690219076e10189af0406076a6bcce5f1d161c8c7264d759cfe31be6ff80bb1ca5318e31484630f1d305672f855b1cb92e6681c849e972f398427e8e5c95ab2934567c55f0aba39fa54ac927046e25aa543c5030d364ac2537c6290f1d29ae5358a99017e2b82534c4450c161eca526c6110c1618143078dc921a6156c6e349af935e29841208a6e935f091c11c8a8893171f0c96948f79ca237f473e8e731d121b2427b915e915700244558d7700d236040338d7b11ee26bc15c8d85079a35d46c1898b1b1a0bdc21f844b062e112422283f518ad26be0048d83115635dc034898b009236346ba82f7135e01ac6c38d8100ce35ec6bf8269103a042c87d83d7125526be6c08d83131e363a4cac7a30311262e47b8009115635dc0358d8700d236040338d7b1aea360c30584450892183c4c582f31afe0ae46c283f5079a17142d68d00931723dc00488ab1aee019c6bd80691b0201ac6c38d830092182c307898f1b1e1b2c37785c50b5a262c57b498f864e47cc391498b82021caa47bc009115635dc0358d8700d236040338d7b1b06362c47b83271b1e262c6c484f5113a24aa4c5c009115635dc0348d811b0635d447b83271b1e0c746c580671af601ac6c3844b087e04246be898b062e363417b898f09f2167a4c7c2030afa2f745ce823b1905262e6c38ea90dde227439586d31b2923de6bb80691b02362c0358d870d92019c6bd8049050e20bc4408ea900b52396472815a915700244558d8700de35ec6c180711b020c9422280f308960d1c07981231afa08ac53b48ab81e600240918d7d11ee01b44558d8091ef135c305860f1af6171411585ad150d22ae0048d830d9235d40528049238248e4417855d0ac222046c48d8f1156476449548ab89f24a246c5484989f622aa05dc1d10b5a0f52004c35d0012063405d41dba6ee2b3a0c6c6ad0076145482240bb801202ec12d83e882bb4a1c96940bb83b609440ed909503b602ec21f844b272e0c44004818d0d8a38442cb815c8d8b142c09c45978c22182c302860f1b560bcc8fd415d87d202640ae41db817610fc2259397062200240c6835d088a0d1c0ed8597273a4944362803105e6211496988210fd61ab401d83e911ea0274268852b165a371c01d8dbb22ad21166e583251c9d1b1671883251b81165e0c681db088a112c1a380bb087e4e5c18880090b2e1a2c4c082f322ae38da2d4ce31236238e22cbc00907d30814103803b0049076e222844b068e02ec004818d1b5636946cc8325040a081c01d8dbb004a13ac04e88f8817702ec004818d08960814222820703b60d1c1f48da51b32157419289af1552024401243e98896076c21f9397062202ec004818d088a112c1a38205040e00ec6dd80250d1e1cac9ce8981135e0bcc78941db887e112c9cb8311017600240c683e903b513b656a8a69017e2a521f4c205040e00ec01284f307d2027484a43e98b3e262c1798e0484a3112c222939083b736946d181db1b5e145c2798b9683b71b2402e820709ea0fc4459810b23be0a1a01cc2590072009205dc0bb040a081c70b90dd1b5a00240c6844b040a10fc1038311000a0bcc0488099004a05761018961128e08dc48d40bba12a39346d68009031a112c102843f088a081c1a38dc9064a23e40128039062200141798a8e801306342258445040e02ec12880091cf213b4745815d069239340868327024e37242b08aa882bb02ec0048d8904a239e402886c5031a36b40ae83e9040a081c12d8597000a0bcc157922f1cde37840ed8e8d23d1165e0c680bb02ba094415283e889db13b41ae86ef031a057405d825107d21b2c39580091b1239e402886c5089611142cb834711ee39322cbc35d031a057405d825107d2112c21f8597054a0c422cbc6a31d2e4892276c0bb04a206340ae83e906ba13c48e840c18d92454a004c4ed0b2e1b142d48569031a02ec295815d04a20fa41ae86110896081421f860b088a))))) (q (q (q (ReplayFast.packedGroup 6 0x44dc8d8805b1ca201b46fe40fb80723a2406185151b1a082c6f281dd01f638ec103820521ba00a42838e7d00a2144c74786bb09e201f43ea810b226e25b402d85a71bfa019c0368dcd1ca246c487d8e63078e0acc0fd81b8841703ec71d804700723a2406185131d1e0814101877b1d3a06962d1895281f700e474480c30a2a363401480fb1bca011401c8e89018614546c680290a263a3c0d2877b1d39069607d8de500723a2406185131d1e081410185a3030e0edc3c08e7281f700e474480c30a2a36342898e8f0d36141c73e80510d7613c46b881fd237a1f543bd87810eee44dc74e8e731d4225b402d85a724de464472840c3818615d407d8dcd00d6017c14f40fb8aea030c07d8dfd00c201bc14f40fb8186004401c8e8901f606946c6802d005238ec6d886b50e41069606180850186019473e80fb031600e4744860b0c1e07846d88089006238ec15b8e730b8a493207dc35d1ca2094c061804900723a246b881fd087e080c30281a503c236c40528e1f045623cc530820f041608446f291cb0f422a341e680891b1a0f2c3eb87d50f8a03ec09b832d065621ac471878e879b073452243cb818601241e641a586ba030c00880391d1202141e581a4879b29ac03b43cba3ee1c8408f86b5059106960618049010a363470f81cb00ee1f543fd822b06ba062c07980731ca215d46d88123014a03ec1978e990daa139c2d381a5079a39cc15f85051d1d0d762ba80c300e2018c14fce7d09f63632142c10b050d093601492c1014a073e07d87d482070c940e783cd0342457414240c3853e040c7478205040e030c012824d06ba416c73e84f912010d766e6825b1ca2112c2228e9906a20cbc47c424d853e4252061c24d1b62081c10290dd1c7600c414f803b008a36346f2835d0a5642546e680a50096387c0ea820b00ee030c3f587d886bb00ec6c6844b049a10fc103820521ba0c6414f8db102063a3c101850509d90a7e126835d02063a3c01c8e890242363470f85050b3d093601c8e890896081421f8203040e093408f90dd0082152c1f8424d80723a240f0c0410a9645d2081c0391d12040c6c690cb1cfa387c27d859e8207112c21f8203040e0aec16080090626047401a80e680730814103824d1b62040c6e680410fe6220c73e855d0072078414f802514020b041e5429f8fe600e414f82c11d1d0a7e3f980611bfa018c7288039020637344418e7d0aba13d488682bd1ce507863f981e1011a0fa20f0c1031b9a220c73e855d0fe609346d880390236241201cc7f3049a36c401c844b087e0c4c0f08e1f053e02742cf429f853e220e1268db100821fcc28580651b451fce1268db10082040c6e680391c7635c40fe8d8d005a012c3f987f11ca2255403d812f10863a3a3f9cd8d1cfa13dc0818dcd0aba1fcc01c8e3b005a454c35d86c91d1e0aac72847f3820600e41268db10ace112c21f8313025607823f8c205040e096c038802487e30c4c0774337a2b244ca081c103049a36c419b8e63022242540348e51066e398c1268db102220fc419e810887e339f4364805d066e398c1268db10222425402f8d8d09ee3a642ad91010211040e1268db1066e398c08881e1040e01ac1af8102866f00e41268db10896081421f820706a60c4c0f0810f1b1a387c19b806b0fe2009412d8e510a02013c01c8e3b005a167c03d850907fa3a3c45b83f08fe309340208db0866f09346d88205040e39f419b8e5104b601a43efc04100490cde1268db1089600e421f8353062607840878d8d09ee387c2cf8e3b005a017403d87d507fa042c89b88b70fe20fc474741e18406081c02080e68073081410390dd066e00e472887f31cfa23dc6fe806700c226446e68d8d1cc6479444187df0566387c00081e11ce523de3f98e7d066e00e4728824d1b62112c222818b14163734039855d1512398c1a388f722b52a2601f8203040e0c2408d80e6941709346d8803f0406081c5058e6302220c240734a0b80be363401c8e510fe639f419b889d1d422a24505857495130004535c1cb1c3d282e01c8e510fe639f419b926b1d321b4c36480490faa0ff40859137116e0a2426f87f1078e169c74790cd0dc21a6474e49918fe639f419b80391ca2019c8488dcc91ef112c22280f30aba0c940398347010e32523f9c06f00d601946c680491b9a37f419b80391ca209346d8803f0fe63a3c35e915f1ce60acc7318325114220ac417884707fa0d6c03d82e50056429c1d98de48fe737f46e68e51089611142248509056a0ae473183471ce60fd419283cd19110cde4aa939700ca0a7e2798e7c80730a7c6c6806300710a7e14f8205040e13dc73e807121b90a7e9cb804900d2018c038806d1b9a363473e8dfd0aba0a841528e731d1e073c35d916e849b02dc1268dcd053e0cdc728429f8fe60a7c6c6824d1b9a159c05b89911d1e23dc15a835c91ef013c13f806b00ce0ae447b4991853e1fcc1268dcd0ace184430280b70aaa081410386df21ba4344035851a8fe70a7c6c68029049a35c40fe8e3b0fe63a3c281869b1322394402792b100f641048c94991849a373405b833780d20d7419b8d7e8fe709346e680b70fe63944155806900111fce3f9829f12ab14046c647f3853e36340278029049a373403d87d5021644dc2ba87f18a1239f436490fb2522137c14383c71bfa) (ReplayFast.packedGroup 6 0xa1601c8203040e3974028812f00f61f5c86782850aa60104077428580720b9418788971c6504be1018207050903f606180fd04b604bc3af87731cfe1ae401c8205040e0104012861100924b1a3b9c0390406081c02886bb22a601ec3eb90cf0f4e01043b98553112e0b9407747a7807215842ad8e47008203a62a98203040e13b407480ef02260c3c002475f84b600e41028207004e000c01687730c221d7c81884ec8c231844101860b0c0a183c10386c323f51dce10182070ee513b610182070d863702097c0fd018600e410182071cba399435d812f09da0a1601387ee825f397412d8069025e454c60a8113212904be1028207004e009207ec0c30072112c1018445040e0d2407e804f0d7a04bc72e8e651162371414287a722a61fbe01686c31c651e9e60a811302110a160278011004e4e62097c0fd009e030c05b81fd050a35cc3d38011004e00fc03d8e3f025e3a9a3d3c2851cfe00e410182071c8e1dce71f86c3861e076a142c04f0072080c1038723131e20bc17283fd00f6009c0edc55301dd03f606180750072080c1038e4b1ca601447238e310d5e0c3c01f82cd04fa03bc1da854d1caa393434c87dc8187002402481db01fa01a403380c30d861dcc1428da51c9637c401486bb250201ea142c00901fa01a406181db0d861dcc03380490d7a1e9c014802b1b4e36ac6ce82851b66366c6eb915f0d3236a49198db48f4f0024033804900f61f5408591550f4e0c9c72e80bb1be51e9e004806900ce35d23b9c009009239846d78e4f1d2200a446240c383b61b0c07e80390dde0024033806903b6012406187731b56392c6fb802900f61f540859155237e0c7407d8e828ee7002402481db01fa01a403380390dde1fbc0618773050a1e8c6dc477380721bbc3058445005201ec3ea810b226e47b46f98df1208245546f7831d021203ec70187b11bd61dcc8b5859f1c0237d42bc8793076a1e9a3f9ce570f463962061ce7b1b5e393c6fd80290d92227403d8e950faa030c07d47ef80721bbc00480fd00ce01a40ed87f30ff61fbc73d8e4f1bf6227407d8e948fdf076c07e87f30012019c02487ef105e0ff4440807b005236ac8f68d9c8fdf076c07e87f30ff600e4377800900ce01a48f880fb0fde392c6fb91bf1d051fbe00480fd00ce01a402487ee8ff7002408080750a362b723f9cd931d0e13f473c47ef850a00a43f784fb1c9e37ec44e8e948fdf13f403d87d5226e1fbc6f88df9119e380a3f7c6b700b50a166d78d9d1b4a36dc27e889c81fb076c004804900721fcc1428e7b1cba371c6d580a511424b043ea810b0fde46c472587fb01fa0c7419482111cfd11264ca860b088a112430787390f261ec23fdcdc71cba36ac01c88a125821f5408591b11c96002402488f70ff5228628188a11cf11fee6d58dc7007239fc5678e791142499c3fd92c8914313c41e647fb85421e04736428583b6002402487fb09fa1aec450806d050a00a403d91530faa44dc47c805b1b7923e6004806d007215848f68dff11ef1bbc36b912a850b1aec27e8d991b3a4a0414248a18d7613f400480490072112c222834711ee00a46d38d991b4a2284458882f1b66220437784df01f616ac6db48f7801213f402486110c161814307807b0faa042c47b8dc51b861c8c86990ed1ba923de27e8009009201ec3ea91370216111422583470072444447b8e650dde03ec8768e6891ef13f401c91b125921bbc39590ed0db51fee00480491cc236bc6e5802909f601ec3ea810b0ff637ec0368e4f11d31b2444f47fb9cc2372c6d7800909f623a47488049005201ec3ea91370b66431474a47f383b60024024844b088a4b0c361807b0fae433c3fd87f311070a341a347fb9cf639742cb88971c6d1fce004807505920a5402492c303b61b0c03d87d5226e1fcc3fd8e470ae91fee8f880388fe7002403a82c9052a01b402492c30072076c361807b0faa44dc00e8e611c7236bc6e58dfb1fb223a42d986a11d223a54390d2431d251b0e27d85051cf515d66e091111c7d13b65cb8e5d1b8a398473286b90ac2454a0edc00900ea01c40ed82c887e3141c9cf424d8d861c8c143832f1b89076e01c81db0a0e0f320edc075001201c4166844500d6112c1a3812707e2076c28285011d0d076e035806f00e201240ed8daf1bf6372c72788450499076e024807100de01ac0e781db273a29dc5528aa909ca2aac2768dc31b7a373c6cc8191005216ea276c2850abe1f5473a8e52839f37246fc8dad1c9a0a1401480a5064a073a0edc01d00721bbc35786d50d2601ac03780710092076c6e18dbd1b321af4014807b0faa0ff408588b7237e1b846e986990e6237420edc06f00e2182c30282850faa042c8d88df11c1208ac0e58a450cce10a40ed428580024b0414243f1801201ac038806f1c9237147308da71be6397c014850324ea4b0473287d5021646fc1f4ce690f4639aa1e6c54921a10f2e72683251b910d769648e48865b1ab402287f1053e4bc426a85490a350a7e2d1877b1c850a166cf81cb1b39084636b91f0841f06bc0fa420b8a9a45d208ac10f022a00220f0c20314b503ee369872a81870c741424039818613c401c8e890896081421f8203040e144c28385151d1e39f46c686bb01f636c42a581e1008203bc089811f1b9a387c731831303c6437400087d50216)) (q (ReplayFast.packedGroup 6 0x17c1a380a7000a0194305860f00c2171401c8845025e076c044928c83b737c41928dbc825f063427f812e814f0194305860f00c217145528aab0112176c5244005839e0024032860b0c1e01842e2803923a2001415d80a6800b1114031844b00be0d1c0328e5d1c920fc400240a78012019402f844500c6112c1a3939d014e2a945558aa909b2165a0e7cfdd0071072e06e8712806b004401a8008825f0f2c72f40c38d9201740859166814f112c21f8a8f05760c42002ce5d00ba399402f80611b8a09346f98561065e20bc5f18881011213840c88b32800700e43d38003000a030c3fd93a6800b000c278803901861b3c88340038072030c3d387fb000604bc3d380c3000a072c05382a51c6e00b40e78e7f04b600e41028203040e154c01280ef009201a4172807b1b8e1f6419492ca839f00e40618005014e1b4412d86a30dde154c34984490e25029e00181cb000a1e9c01c80a704c21842053c1cb0006392c027812f000a00e406186a31c6e00b403d87d502161c8c73f86ef0d96154c38984490d26384473c87a70072030c35180750406182c2a984d50eb2029a0e5c0050186481c01c419781de0b941ad40a783c6197449c895912f20b1411c842913e90016001812f0f4e00e406186a30012029c0028f610f4e04bc0018009014e0014024801d0072030c35180751b5600a403d87d50216065c0348e4b0e4639fc37786cb03b5065e22584451b8e049c2ba8e7f15aa0d3492d40a7809239e43f8806f00d6073a002c52b0186029c42180090092000c09780c3007236ac8e8802900f61f543ec810b10ca0012053c52b00120124001812f018600e42848dab005201ec3ea87d902162194002857500d2019c7258df71d0a1e8c8f38e82800b012473f87230ae2392c0348ad480071e9c06182050406029c014802b00064b0c6cd82b91b52065c0c383b90009065e0618003014e00a40158d9b25860ae46d485a3000b1dfc6da40038072030c3d380a70ff600ac0168003025e1a8c0cb80051bb2154c26a85930b46390c0e584ed2122157443f8e311c7e096c36886ef03b71c4c2d98692839701441028e0503c6197400087d50fb644dc44c91d90be239143bf85a70b5a38d46f7806707d606fa0cbc0390f4e080c10386c2814f1e9c06180390ff61fbc1ae805109ae04bc3d380c3014e0a940cb807b0faa44dc0e58a4d15aa444474541cb80a201ec01c8203040e1dcc17281da832f096c10282072061029e05b8051097207f41f8832d01e60944033807b22a61f5c3ea87d9021644dc40d83e91af2137c2ad85591ae6394c6ff82530aae43ec0e585b106460c7c1e98197033a029c3e2432d87e2135c8a98a4d15aa0cb472647ef86ba00e406186a30dde1fbc2a987128fdf030c36580390dde0d7402886a308961114224807b0fae1f54867810b0e560c742ab87ef22c20d1a3f7c0390f4e0d0c3f782e5061e38c48998e590d421e4c72a47ef8406081c0ed44498d961bbc34884488b671bbc224435d801200e4061835d0aea019c03486cb0dde014403d87d5226e042c395831d0aae37c42d987f28aeb1b2c377844b088a44b436586ef225600221aec05100f61f5489b810b001204bc06187ef06ba01b444f86710d8236cc7ec82a50ae9227e028807b0faa44dc8a984df113e16b46ff489f8ac216b46de47ef80a201ec3ea913702160024034806707e2137c3f787230b5a37c23f7c00900d2019c63743f18d821b24729435d89ae0d749ce855687d3388c3918e08825f227c72f80390f4e0fc472e87ef025e369c014929921da0fa4732412f913e397c01c87a707e239743f7805101861a8c03a8203040e04bc2a980ef05ca0c3c719807b21da1f5c3ea8e69219e44dc36691330ce21a84948915309be399c6f98c150b4e1cc473290eb0dde4584162489f80721e9c06187fb8a264e7a3f7c4f109ee4e821f8c7a700721fbc28083f11cbd1fbe3f7806b1b8a11143d387f108960d1c724804f01861b3c01c889f1b4e499c3fd489f8fde01bc6f981d1088a1e9c3f8844b00d60d1c724804f01861b3c01c812f00fa1f54085824d0ff747c473247ef818600e490380088f4f004402080088ee71f5c3ea90cf226e137433886c1226638fa390c55b26e51b6e123824115f916a611d8b02889310fc3028448865b013c13f807b0faa042c89b87231af2479473f40e981d2292c0a88a6481d3055c0a98a42818703a40618039050b13c47ee40e9818603a41428e60853f096401f8024850b00e41028203040e01042a98fdd01de45d4172830f1c7200b41428e4f04b61fc40128e7b009201a4036807b1b9637ec3eb87d5219e44dc89991110b661a847488e950db61c82142c02d00ea013c03d87d70faa433c08591330ce2227c1438dcb063a044c6cb851a81fb1ab494f40e98186010406180390aa603a43f880c300ea00e4101820701de0c3c16440e9818603f414280e9004e00b401580390406081c2a980ef061e3764356829f09a903a63b980410072080c10387a700a201ec3eb90cf0aa603bc19682e5112e03a2196c05100f61f5408587d7219e00e4377807504061814307820701de0b9418788970b52096c36b86ad09aa1c4c196910f0b491e9e01c8203040e39e42a6820b022603bc6e382e5061e012c71b807b103e225a3b9c56700ea00e43afc51b1fb9) (q (ReplayFast.packedGroup 6 0x5dc1e0803f044119f623087bc85071bfc7e0428185060a0433e4ddfa0a212826edd0511fbd375e0a88db89bab1b2c9d44dd3876e4d626e8d06d093d373e16b835f0625373631e9359076e1e826e5c62308aa054410c4dc983564c321d6c447075a0c4a6e3c46d14860c4c30283b50f413716236874f0e1a1e6a3e4c46320a90b5616a87c89b870df41fa4d9388c618a46c94dc191c61e426dfcf7f1e0a0cbc7c84dbd8eaa0ef2030c061036936ee22383109b73118c82a880d261136de42c88029b6b10345aa4db386d612d26d8c14707852c562498b14941718dc5054daf8c4a14bc3c74dad88fa102424f4da3828e368a6d5c7bf1f2d36a622b878c9b4f1dbc3da4da590de128a6d1c0b70429367e0ba83c09b3b106c1074d9b8b063c1a58ac7290e4e2c526ccc2730775365e0d684e50b91365612f8b329b271e3c842832c9b1f17fc97a4d8d85b61132554c4571552128256ac40b1fe503960728ad49ae319246b84d898b12468a6c1c20506fe415a6bfc62908c635fc10c4d8184c20eea6bfd0851fbd35f63aa83be9af705940bb80249af3192c8894d77888e0d226bad06d094135ce2408415173211226b8c4a1207208ca67fc47f09022fa264ac6ef0625322e4378c89a06e41246af4c6f8cfe4862633c0b70659305622682db0e552b3e223843d08962b3a592cb79033a2c925f3c447087a0ef25f1c275013e0b3a5a2cb4519fe0644601473987021ce25cbcd0308122dfa5aeca390d252cce1bf8024962b11b482b907907021a4a56cc803206e08ca56ac63b045126ae3b689aa954b12945528226959f41e492f844c9557120423e8c02955321c446c835c954b00f40754a8fa0da128a544c65114b50e9e22683a7062129ae1c0844c94cb1a0c33f877091cb23941e14a63889a41e416d8692948711b45214a5b80da22a252acb992225293602084d494970b5c236800320be0c42524c18b09ca49c2523ce2d1fb5290e18983a70899282e0bd822894031ca434949ab8ed21a4a4cac2db2525264623e906e92db21dc24f49558c9208ca4a9c481046524ae3939292920b062c0fa47a788de1e9a480c19d11f3192411848f785ae40ba472c4470631233e23784a48fc300f43f048c58066291a08ac4f50229040e027810291731af48f748b188ae4e12455c04f23a9228627d920c913f116498f489d8d762c52097c6a1025d0fe624883f8913302249b7488382024ada440c56b263121fe1229380908b00ac531481b88b640823f9c46d24e51fc6282926c8fdf00cc8f4430b80820c2a3f1c5e916b9015602a91c08b0f12f42c3437b84ae0dea3efc2570fc50b5612a82d4851f0d7c147460b88be182a196c4630659155e02e85568fbb11ac99d47db8daa43523e7c1eb26690cd603083348f8b11cc52a47a78c6e401a3b9c45720a51d7e234822483fb1ac40fe46c38c7a319a323c5172479184602390a6851f124c394828f2115182e313938a8be3189c788938a8b67189c24f906d271505e60bc82288b2f118c314880511b208648fc8fde8aeb11c40ba8751077d158614591888ab311cc96c454f81b24cda2a6c0db26c113b6221843906da0c4a270c46f044912de052802f11c91126324819104610fc61b784b287d703cc11943e9891e191a1f0d1090cbd0f7e223843b04da0c4a1e9c349069a02a481843cb88da404c1de435d88ae1ef2196c62904350c8e31d8226853f1c4425b42858c961ec43d6847b0e3e1f3c11942518a86153c309424d8d56131a108c3e1085e0f7a105c04f22a907f6022925c83b7145c8e641cf840a081c14f41978d564722097c39d04d5045602e87dc81fb0044275404985660efa01ac8b9050d0016033810c800700e40018005115603f401a92071b0d00d600280030092362401a8d771b0622ac01c82050c16183c10384d70aba13cc8488d8104b60104012806d1af617142d68c2705220a3408a8c8a81fb00140018049115600e43af8003000a362c6c180351aee22ac01c8203040e03f43f88d81064a46c44158553108e065a07ec041115501260018005006a111407e9383009204ba07ec0fd04b601240018005025f22ac10282070fbd03f60018005006a35dc6c180391b020c9402a80fd1b0e155c4178881025e362c27c88b123b2363c7ba8d94825f000c00291f7115503f607e88aa8093000c00288ab00720a140028003115600e40088d7d040e153410180ef061e167c0248d870fe214341644049806a112c22288830072000c0028d83006a35dc08a8049025e01b46c088b10aae363c41786ef110203ec8ec8d94825f135c305860f1af617142d6822b17cd045618e8329064a363c1088d80806b000c00288ab007200d400881150226082a08ac003000a00d40358d8700ce35ec0348d811b063624279926b113a24ac6c7403580060014455917300060014455860b0c0a044c6c48d7d0cce197401a40a788520b1201ac2050406081c02090dd004a096c4ac8979058a08e411b89f5085224e2002c005006a018e02f8114806b001401c8035010a13c47ee8008806b001401a8205040e021404e80250b3e382c6df844504b64e0c4d583251c11001601a8039000a00242a99174800b023401c844b0c16111430781cf00120194031805f00c20d1c2e28005014e076c7308e5d1be604bc56c41db839e002422280630896) (ReplayFast.packedGroup 6 0x39162108e4492570b7c495412f806604ba43fc45b10fd1f6e03787daa403112c00186fb087e0c5a178c05d05e147ee019926ea3f311849a851f38c3e4d921e9cdf907a547be236927aa30f019c8c345f188be17c28f3c45523cd0e1e1028386970b2c641228b84a3db092448b506184824182875c45f0435437686e90eaa3d3006400880ee9b4b36947f051e79ba2086a288c1610a21478e35884d4a3bf421444a51d9890211228eac805065a02dc2368317088e165a81ac597065a111c81a513b890244ea859d0b30cbd47462d28753239b01042684a4d8aa62932170c2e10df1472630686030b49470623887a0a35b05b40fd51ab803e005407551978702162a8c8c13f0301459e12c9166a2df18f43d0516988ca45a2505c46f141544362f4916e8b1b163488651758b1a06fa8b7c5ed14a116ce22f85b2a2d7115410d516784ba0c4a8afc6fb000514462c88510a2b706bc6e14d1fa07237825a9cb5316a2175c68f4b538bc617345a94c2d8baa178461643ad88da0eb28acc47126fa1e828aac46f1b2a0efc1de82591af529d612c825b059529865308a74970f09645c34a6194c2182c54047d38c8a1f4c1175153884e05d481251358bd2342a896c5e91a8944ae5ed8c390dfe307206bc0d7004944461be849107e944361bf92408a230dfc288510783720512880c481094143e63a983bca1db11b453150eb92d608ec4a750dd8482091c4a250178c36187430b8bc6970f096c16246db88da405a2d4c6db0b521b6c58d8245170d1b6e12486da8b5308fc2d450db8d5a1332526c6ad1499435622084390785434e200849e870b12443b48384973f11542298457173d2dce2f68b72a16742cc1184b738baa17845b950cd86fa4922862c5d50bc2347a6d2d0371b49429e03380691b85425e9bb82470482298284ac46f04062cce83c8b3308993e1619483251f092b5e2f085e915ad420e32288629b7b096412f8dbc964317b42f08b209bbf115c6ef8da88647036c1914dbd8d221a146de5061847e249a82fc35d08ae41ba82ac8d91129414e3228481208b197c8598232a02717b48095031973208ca810c40b17a540762f485e11a1135f66be823f049229f2809c5e116a135f65228241149d05de1df873102ee35f256dc6ff08c22b6a803c6370f893f2600d8011030d0cae243820106553e6e324819d04693e46305906d1bc13dd604c913487e3123423383f09ec301b42e24e758c6a443c3ce4a6f88c6201446c832d14de02dc73a4e818e863a026dac7411b690cae81b885910c208b419583d89e2717746b54ed7a66611325a2c2250eb52c965928b449dab18f40c44ed1891a3a72755c07d103e44ca61ac637044d0e2620e842307112d56357827c964b30d45924497803e0e0c24b43ef81be05ac110414187de050242ecb5510ba3302082c01300220412754c2c7058a027c37342738ca24aa20a0c1410e6902562138273012a0b1239ac73507113a9e1bb8813890a204a634c45b0c4631a26d9c4291b653a961108745028e4a2a070c63b02d60382722c1a71c893a86828913c9d3b108c99640e588e60392728c18f1ca13a660c5918882f318dc23980df02f13a5e03690bc9d2b05447984e9386ee3a0242ec49510b93a462088cde9d1f11441d1422390de3782070c0e104453a3622b878e9d1740741ca4dfd9dae13e476a48378e3a3f221cac45d0f210bfe41b87e5072a0bfa59ecd6f1bfa320a14fc475053d21765aa841516790f6e1bb847d1c2221741ed40e384de038a744c4750899392e22d8e4a9d0b050c3094e8382ae3cb2740c45b1bfe388a73fc8010e221e8c3b58995221d39f62f982189cf71c1c38689aa9cab12341b08e5487bb10141ee4e798c66480273ac6fb062939ce3b791c481c7038c1884e719c0621c239bc7370b220e22729ce711ca63302738c411080e33a21c2c38507ed39b61bb83a09cd70d7c1458e69891e422a439c37710e539962c18fb490e7100c4394387870e1132731c7450c42054c9454e6189124c1272fce23210a44c272ec40f1ba2206a72cc25904b60b1a6ffc1571bfd395e13780e30629395623393049ba718a46e94b558822104c5aa4da78922369a729c40b196537c614583e90696111c6f84e4d9c9a0fa26bbc22f03160fec2b087a31aed39462428859206e0f641168e4f84fe03cc1a34e4d888e1582725d08110e23926208849e9c67118c7194e458706158271fc2e7086d38ee14b83469c730e0c2264e37901a238c43c4e35a10220426e9cdd320e138ce40288d920aa0e6c7ef4e3182ae4d0a711c45b0c46055c10c4e1f8c52055c9754e1b90e2384623e849e9c07118c314880511b2380a480c4851201382633f87569c070cb4841878e9c03201410c4813833a19241ee881304611a9635287569bff425c1d14dd391c21f4440d4db58c524a2a258c4711ba612c269ec4250fb9012602483c294031c9c5004b9788e21d4431a87a096eb2e5c6ff4b5f96be17bc2f38d3c96bf2dd42f28b5e972f2e5c6da4dff972e33a26fec6ff1aa937ee271851a8f170bb43c54c358326063c61a4df18f4637c26fcc25d04b60d226fbc6510f6937d68cb83029be30d041fb4d99807a36626f3c3731b55379631990da9ba7374c3614de38bce358a6f0c4530941283e50780248d67235c3de417787761acc1df403f88de)))) (q (q (ReplayFast.packedGroup 6 0x3a4e2018e928ae71d442b946cf8d9e48da9edcadd0ada2bb29ecc28b21c94f5e3bc87752001493e9278a9c82b3194c0ac8b68869b0d34263834695032a0c2b58a80a7ab2be49e0c56b15d941360ce84070ec612148264b99973208c29dec17524594ee61be841b077d485e23f83551f210b7e16f9216a6632b149dc8d03266233ac9de824118094ef69de93c1168e4cdc65a936119f6424c682913111c621dc47088872772340c30d933119d6114467b86430cbe177c2b38cf1013604b41a984a127a7120460253c1a7724f029ded3bd18094f4630c824109024f3e37f92e6a77b2b1406d8cf52772340c05b93bd114e219c0788cf6a77b4ee468186190c8a4cc4675824127794ee69dc8ac4a79b062c11653cba072412289ec35522794ee69dc8b470c62462c2be85ef19e14ee683e8c57277233ec11293610a9a11dc05b8cf51a0a33dc31288950dfe147c9e4c8df10d214e29dcd35f196a4ee49b653c38bc233ea998d3310ebe33ec9a093c2a6634cc45a353c789160d9481953318bda340c9988ac4a78b1f7c3d853c38bc2340a8aac01f003645529e0c5ed1a054e463b587670d254b9e22b92e709414e0616b938106c60d1c83b939106214efe32787bb091a1ec29dec65f0ad633da9ddc147100a1f2235fc6bf0b494ee63db87bb0c9e341467591310822237c471886910ee301422b939504722eac562863120fa315c31086670ace15ec67b8cf50a3e1bfc29853b7a06e3f823d6c6510f594ed612184510c5239729b5c64d26d54ece20a8457276308f4996505d900a23643e4905d0f194ebe04c81faa75b1edc238879ca73b193c31787b10fbe1eca1dac57d0cd90c3630883b505990c16182830d0899441604b808b0049031617b80c48ffb02a401e859a8fbf1b4c882471b85ae422c21c8312849b093437787470e3507160e2939c834346c48ae81a087931bbc36a8692826f04dc1e487df0ffa068a9d5c8d711c240dc3e88233096f1f2425b832c9c7708f471d53a988ae1ef48288daca74f193418d466b8c5a15ec33553a5822646029d1c041149a135435887a0a7431bc40568528a4ff1af4027802d27420a2493f840d00f949fe34d927f0fad4e86027869b005a20a441790cf07fa09ac209807ca327013c8c99242a2af157469b4c3f80ca455a5e8cc3f189203e45e8539f8076133a9cec02d009a01f29cdcce1189e1bfc66853998d461c52921c04f2485415682a8870a14f1aec1ab4e3b881e4cb20e7c2d707d2123c22685610006019c37d81cf0625366624782d706fa3f6c6c182072402366401290a71c754e5e2468df68b5f0bd42d75393888e10f41dd498b85e6262a06bc0cb01ad430e06990c2a7231abc26341cf839e00228d9c01523653c5678a8d30870b0e14500538b8ade15ac69b531988224c629c2c8772707115460a538185ae0d8c1a6537788a2103c24f53758c9e1eb29b9c65124e136fe0798dbea6df122c1b0908a865f3e1c7e1832f1e193e16233908e9b7f3e146df536581b20c429aac7b922054d4621293748f5f12343d7509b8916426a257c465095d4d0e3dc829e842f051c05b8216a677117c17b821aa2930d848a4533588d212b2996d1d920724e5298fc61d08aa492298cd109093d4c3632193098ad6197a982c48d08994b061919221258125b6208874108ae21e494588e3085e25b297dc7570e823e4a97ac0db14154bae179821ca5b31ee425a52cb88ce4c02964c7b922314b1e8289394a58718ec06d8228a5831c5c99152bd88ee08a2257c417095d4a7e232929ea56f02640f852b18c764d52409c377080e1d8c409506b88ba41ac89852a3813607ea94fc37d082e0efa6d6c4571b594a6645388d922614a4e0c58fe0a52315f4373509986c24262946d0010f024052943c3771c3d452624591489be312446f852818ca2184a859c645090a42ca93dc73f1f79198e3318612a4eb0df423692faa3bf477c30552738836456a937c3690ce949b61b6826d062949760a387c8a47f119425950c78e76051c6bf4b2d8d3e2cb27d6c23f1f4b08ec5884f69977e308411c8d188de71bbc379834c9ecf19fc9514f65821644dc91f8288866f014401683368b5f1a7c45e90cf0e02099c3c4838b0ead16b63a890c6845708ac7d245ab8b563d4c2d78fa88b5716b42d58f5e9e334b142d24f178d3e497278ac56f0ada352a115cf1509e613fc7b3822b1e2d3c567b2822b1e3213e478a4f659ed213e47b24fa5a4da3eb427c8fa4a4db13fc2798fa6a4cf1a6c44e520b8db2470a837c46320de318a41ac6bd106900d60278034a36f013c905518580ae15748db404380864af241ac6e1230a20d20d2ccb119c6101c65b4047808e069246dc5a911b6497e92f823d046e2ed292fcc0f04862e4292ec2f52265496e358922ca49f2bec37f8ae4a49b11a4110524b8d961b5c16440358d7a00d2924c4810c8a442a755c8cb1fbd30562058e10965b0bd475547eb88da415c60a405580aa2cb43f5882aa48700b403d51638d92458a920d029048e35d291ec469186948e663e86ff1a9948ce5bb8b7f0bbe2d82917c46b0f3548b6315903a91cb11b413688e4a4571f248f5d1eb0461431e1be841b218d4896201849ca433187453852178e0a4a4a90ac70b0e9a1e82906c4511c91481e22d8218914300b445051d9847a47627cdc4851f35) (ReplayFast.packedGroup 6 0x9044d2c45708224b1c43c4969813a1b9a4afc64f0eb1256612c868b0d0a096c754494b9296091c4e549578046005c0bf82591efa3e5c79893fd1ded25364ef84091279251e9f38eed05ea3bba4a2d401085e398a49ac3771cc5248e30d8da8923b0d5424d491b9bb6127a48ac4551ba2372a47dc6450c3a127c8f3886f10ea02dc81b88870466197c0798567024d23d6240847d12d121ae3e48791828e48b20a9c153281e24c20a9c15312ae271a1cec63d257908ae9fc89bd13aa103c49141d79372267c0eac35513ed00262468008838708344cf40a78afa1d62004c0a708d6002421184ac8013029c9fa80170042007412e825f08d6113400480ef0c0a000c37d87a10d161a14348875b038612fc82141c3814e4fd400b8021003a097412f846b089a00240779419133e096c12c82c904b2000c475846b095a181437d87a10d0a1a443ad801d00124fd4345810f023a1e4425f859f09d610a412c800311d60074011841d036a070c1158916814f1a1434880a703aa075c2328469095221ac3ab8791282a24f47a4839d139921ae21481d483af267c0ea80a703ae1a1400b825d003a1a4412f8021089a183c1018009283203bc21187910eae21ac04d91db09a521ae12c88eb0d0a1a443ab82030f220074011886b083a06d40e193ee91d7381417a8e0a838723ac17a8dd9038637ba475cddd038637ca3c8c017004607bc0bf41d5933e0754256420d947e1bfc50841d5814e075c23284690d223964352868b0d0a005c12c8021282a1b9c0ea809d01cd07560ea82fd05ee3f420eacef905ea3bea053c1d7041a23ac25a846908ca1a1400b80230d22096405391230eae1e449f893ef03aa3ce417a8f3c83ab23d417a8f7d03aa3b4a47acf9703aa3b623c8c2591ffe3fa43c88f4891df3c9c17a8f2291d70834259486b8046080c00b817f04b2399c6f48e430f230bd49f6420d83ae097412f820d089a083425687910406005c00e8023014e107489181b5225224f23c8c25904061a1400b80230d22381470582f52066029c89193f10eae4fb4796439ba7c607963a093e083af000c83c81d703ca08362548b8683cb029c48d84b508d21194342801700461a440bf875703ca252c4af841d129a245400e8023036a25140c78ebd03aa3c820f2c46503ca008c234801702fe246c25a8401089e10741cd820d12824fbc49186290f220ddc46b88dd10b2214c71889311dfe24d48268916841b1a3c3428715029e1a14348875710d63d0a0f2c91b096a10042348465089e1a143488757083a23ac0f2820d0d1e1a1438a901e91d7272c49c941312b228f44ee814f0c520ddc74541e583ca252a106d3ef048a257a0f2c245123d075e001907908ca11a448d844f03ae12a40f28401002e008c04c841d2246273434286910eae000c83c844f11de083447582591fd123be4a389a327da261c31483770e823a2a106c20d11d74fbc4af886b846e1d044bf420d8d0a1a443ab800320f2113c347820d0e2a3fda106c6850d221d5c12d825d05ce0bcc780810f068e3d241c9839d122a2504491891d03fe08343c2848310d637021cec14f12b50796342801700461a4412c802101ce23bc47d88f50852448c47587572822053c7758f3705e63cea0ebc0170042075c07388ef1226318c47087d10c5223d447d868f0d0a1a4412c8e590e2a1a941ce941103c90e767ea8ff105e63bf20ebc68f0d0a005c011869104b2075c72c80990e2a1a940bf90011faa3cfc1ce894b0737247c11b896683af075c72c41e59fee3f941cb92ea83af1a3c34286910e2a1a9404c8017004605fc0f2825903ae247c1cb839b1fc9079612c8ef103ca247a48dc9a512353bc679f8f4307323cd24d2c46908ca1a1400b80230d222694254912323321d5c9f549a58d1e096c00b825d0d2209640108e591de21a949cc80e7021e3e3c7ce8f771f063ef41a38f0907320c944d2519988d2119400b80230952448c8cc89d11306506c6c951998d0a1a443ab82592331246e234846504b6005c0118259283e260c4a382c5014e448ca0e891aa83f11a4232868504b6005c011869104b20b1405384a922461d5c9f5941b283d4fae12c93eaa83f364c4a0941d13a1506e347868504b2506aa0ec68f0d0a053c38a8f2aa8371c549f440a784b609640534ef18d1e4e6434882591de23e747bb93e90d4a260c1cc8fbc92bf1d044af5419802e0074010820301ce0022a0bc25d04be119c8b3915f089950564e68741147d504e4e5874114795046489874111f544be388847522cd437686e912f12b1503e48f815712293ace0ec81e303ca3aca756c1d903c607347564957829e255aa06c9fb0486257aa05c6ff203d474e31691d2a813100c70d54078d1e1a1481684730e26459a870c25b04be4382a02c099170d500e4cf88951421386e5378e1aa1bf1a2c00e90dea80344c4828937682a705440a9894aa7ff23f411c88eea7fb0bcc9f653fb88b6090c72e53f9a7f210142018926a7f3247c20489c0a7ef18744e541cf86be073a9fac20308ee41e2455c4f111554fce2489078a7e3260c3a089a2a7df247c3a08940a7db260c48d814f128d4fae8cc894aa7d34f9c7bb82f31f1d4f9e17e82f71ee14f964a089d1081e27ea9f1c9d10e8628ba9f0c73f138d0f761bb83dca7bf10f437c50f1935643c29eec76b0f59)) (q (ReplayFast.packedGroup 6 0x253210ec99f06a6243c10e825904ba25a44ad494988ea459c37d800300fd08761a9890f043a25242109404929325cc20588f508aa096412e89690132252489783b111f625fa4a4c68f0d0a097412c8949016e0c5418884750e25252612d825901320b2447a8455093e21c440291e7130218544b289489303005c00e80230042479c2dd861d141d25ce47a825d04b2278423a912f280a109c18889d7130225ca10ec35304b2097448789690f12072c236821d133225664ef842112b1266622a9408930f109c6de496988e64d924b2c68b0d0a4a420e5c68f0d0a097412c83110396459a38bc031223e44ca259c62f121e1a3c34287b70c9e1e7c335871681870f3c06184390966243c347868509221edc86e922106461c5c4b0863d0f421a143488dcd168a10aa4a4c01d004602648d2812d037e368c0f943cf92ca030c23d84390966243c12d825d003a096401084930f5204344b48dbf079e25240eb496988f610e4259890f04b6097412c8f051e163c0c0eb8327129344bc910831112d225244d68973816e16ea4b2c4b313ed0f3e12d8f7f092612443d287b712ca269c7ca89b5079e0f5c6d24969880225824b3c0590e463f0c8df8fb68187243c25980c31f2e2584200825b1f1210e4498847b0d1e1a2c12e825909261cac0eb8fc5053e0c444ad8327135a02dc4d485bb8c4e479a061c0c3087224c41dac4b3068b259c718895a818710e448780c3126212cc487868b0d0a096c12c90dd01320b241da86e681870704347868b04b6007412c8f891efa3e5c04c82c91d9e013c01680770b761f547e280c31f56432c09583450e55259e54a894e89671ee425949618d161a1472c8969170d252ea0b8008896711ac487848d06e212ca498c90f0d1e1a14960491f88060ddc7474917892626e23aec25d04b21d72485c9792092286a478c48b06c2505a473c4552481228e20a8411123d21ae24783fe8ebb1c4418c475591e2242c12088fc877b07b42e343bb88aa189c10c43b182a628f21d7c21d1381093e56c821a843b054c4e589d112b6252c0f28593282a239c1278d7f1246235c81b8967090219142f682331fc2014c09893aa83cb054c0f289cb0bc2271a0f2c023002e061c0a9895b03ca28f45138e5f047225e20f2c39b0d0a1a443ae82471d0628bc4ee897282a7228c10e895b03ca0ebc0a98e3104b6097c1dd8ddd076209644ef845508fa38441de891a8777253412d825f1c6237741d8c4390ea9054e1d788a3043a256c342801700461a443ab817f245a0e6c0a98e311afd0ebe0f288a3043a256c24a825f04b225044d8940d082a0ec41d783bb028e115412d825f093e21bc4389037100a08642f98a2112fe444c8248b9913c23a644dd43af92b6087445181e5128210541d8846d075e268a3aac76f07ed0ec64a08685002e008c348875702fe2744916814f07363d021d7c8a31282105424a940d1362256c2d98915142a28bc25f85ef140d079620088a3043a256c342801700461a4471883af0eae05fc91681e5130e25021d7c95b043a228c718840108aa0ebc4a0891709024e5482f891b10e224c439d886a875f256c10e88a3076238c43b0864d075e25849d343af8802228c10e895b0d0a005c011869104be09640c0875507860ebc4c3c9b1122a28ba1d8c8a312b638c44c388a3043a256c342801700461a444cc895b043a228c4c389bd08f60ec41d78e2920f126f6200845504be096424f891b10e21cec40287c9028e48b40f283af0785261e1d888a3043a256c4c389b1890225fa4c3c9410802193422a849f122a21c451788050b12171c0c5897f173217cc4c382190f231cec3c843b19146256c71888a3043a256c1d88401128211543b789e111ea25fc0c78b990c9628821d8c8a3043a256c342801700461a441d889998eae05fc91681e48763100422a825f04b21dbc1d788f5093e246c438873b100a49741e143af875e0ec4916893d1bae28aa4c3c455123628fa451c21d1146256c47c842708021a14348875713060e6c22a8987145e246c2408972930f11544c389d11c463a04402842f2599261e22a891b1cbe12044b349838c9a48b40f5927112c3437c3ac48a392c2087447c89590c9a1a2c00b802311460b040fd818723421d62451c6850d221d5c45149818822102c4de486b900a21aa4b0c25b043a36f421c915b11ea23e44ad868b0d0a096451f896106a63aa24b0c62908aa12841de8dde91f323e44ad421d92b6087447cc23912f508767008a3f12b6087422a8a3312f612043248b991236062c0ce94151b82277a10ec4010816104472188f905ca273424a81d708aa1a2c342825b04b23aa41b9809914ea1b9c8a99025043a051c4388db921c626c247cce430d161a1412d82591d520d4c73189811332260c4c3847f21c64444437818b12c240dc47c4e63939a11b46ee4e43921e1a2c342825b04b20d9c7544e0192b63804718c2430472245a700ce01082a24f2702c48112f5380622a893d14664cb44bd41e583ca054c6bf4df3a2be459a6f7c41927b10ef639d887127760f0210ec62904be096440288d90f1a318c39d86fb07820ef40a3846d043a02dca018de98af6474a6eec25f04b2376e1de8dd9a18e0eea6e8c1471c0136f612f82591b7935ce11e8d729b83096c12f82590836370c21c8dbd877605d46de49dd8c36) (q (ReplayFast.packedGroup 6 0x29342a9910f0e2504461558f95022204561588ecc8223159c01980750a02077409680011fba1f5c07a90cf1e2d01760188f9505823b340888fa90a1223548908fb3057e3e84280805c822300c47ca82c11d9a00cc02c8fb3023247dc77a81dd09f6013c03e89850faa03d493480130ff501660188f9505823b3402c84f70222490c3908ef50fae3f0c867833d24a209a407a40a180623e541608ecd005a019c0358f5f01763ea202cc0311f2a00d47dd82c11d9a140401a8fbb00623e541608ecd057e3e840f3802d009e01f43eb87d5219e042c89b87251f8e028479791cb0a123ea4934855720e602a402c40a1806a3eec0188f95057e3e841608ecd005a013c0f3807d0faa44dc3eb90cf072e09ac338869f118e03d418e88431f5241cc2ad8a6e80bb00c47ca82c11d9a00b402781e700fa1f5489b85a722c643647d44059863a156c77a8fc3130a494407a403580ba3bd401a8ecd09fe017c0188f950222010435e869b0dc222d445990cf021629647d4850b01420af47d0911b1062016201ac05d1dea00c47ca811101520c2c07a869b01e6389c715802d0a0622e401a88b511660c74867810b112e09ac17d82ed0aa204547d4806b2305017607980311c4e38ac02e8ecd009e140c543919283d31df47e3405d8062289c7ca40599e5e07a47af403180623ea402e8ecd03b63eec1638f0d0d8a3f0c1938059021e06364c58ef480b3017476680311f520b1c78686c51f8606347d981db1f7600ec27f8058858f017476680311f52076c7dd850b064a46c44c5882b1dea211c7ee835b05ea03d20c6c05d1d9a00c47d481db1f761a6c17f818d1f8603d419382f50dd20b1c78691b1105220ac45e90cf108e483c3808f1704ce0d64312803312d90b1e02e8ecd00623ea417f8fc3031a03d437481db0076142c032835304c209fc08b91a9058e028490486890cfe07bc0f685cb09a23d7c2c4896723b616bc414405d805a013c0188fa900ba3eec34d86bd05e21c8c8d88fc31e1a04e4278883485e300b4414810b219e28f49698f1709e23bd4083cfdd01e9017601888431f5100c602e810700620bc476684f71f6647dc77a82f32512263c7e142f180620bc42798fb285e3041c353803109e201740c691f701ea3bd4134881d02161c8c8928fc28063041c1a9826100623b344618fb30a3206348fb80f5062a251c6354031820e1b2402e802d14663ecc1788ef5006246dc34f872d063a03d4537d2511f8528ce01681070d9201749358fc324861b2c3eb87d5219e042c78b828701ea0c748f842f1a3ee041e7dd869b05e2041c766802d1069041e7dd82f10d92230c7d9815d020d0bc627c8fba820f3eec27c8ef50d361b2402e8e271c5628cc766802d147a042c474820b1e1a0c7408980a9020e019c7af8f6505e201f251ec69b23ad28ce34d86c923ae042c52c91b11e19230e36490911e1a230c7dd869b113a05744598a591de9230e8488f0d11863bd452c881d0a2e3f7407a82c30d3e3c5c17a8fa10066099c797839923963f1a461d26b1f86145c364815d1f761b2c8cf405980ca0d4c130827f03b6142c7dd80a10d36230c16381ed00b23d7a396d24322ba1cb2517c6b904b6140c95786e1009a22dc7af83fd0ffa00040ee8f2e944f0af4510c7811f412856312851f0bf9283e056854121fd281e10186510b12480a4f0c47722dd071e09883d1038e068a4ebc36d25c9274610292f92401272e1b182d707d10a5e24782d7068e0a5c23a89cb25f2081471c49cb88ea123c16b920121d24e024d4c6511351271e22a824110de21c481b88051fc2072410c43db88a20f6a475c8eb000526f610e94069377114471d49b1a7163c524d6c04f256926a60d78e7292931b944a4475d88ea1d724d3c01522a9268e1218dca8b5b11c42d6404383d6010a27ac4f52309266631c9214932b110c5674981a6622eaa4bfc5472741143e384899485ff143c8a6428188b20bfa129c253050125ce3c291f8892f081424b49599cfe0a7a1edc40307b52536120905290e711444394949884e2f8a018c0311fb1250632890f705be4e42489c65127221ec2478c6510b7f11ac24683cf8f724f149aa40e582de03921d8c7bf1fa50c7e3db939c83cb11d4388914e80c7018c4cf825d04b20d4c0f2890f12d223e44fb421d88ea37cc10e422b8eaa4ffc0a9896a843b097412f80c31d11018e4cf806303cb119c1a981cfa2ce1bec00181cb84ba097c982406380c6267c12e825906a6072c8b38315205e113c23a8473016e0ebc0e781e513f5073e1d780b706a6256c0a981cf08fe087406e8981080208aca0293e4845707fc05b825b04b21e141968803101a238c7ef83910732218418f8f6e843b256c48986290822479a0e7c95b039e26ea0e5c063133e0d4c4fb821d079e072a10ec3530df6000c12e825f1d12072e487835304b209744b481cb12b6113c23683af137211fc51f8629133239744ac893c83cb253c0e7c6291c6e0cb2031c063133e23c44fb4063933e0874487825d04b20d4c4b4895b06a6096412e896908aa018c4bd939510de21c481b880514de073c4a083b11fc2072481441cf84ba097c4a4406386a6100412c825d12d2125412d801d0046097c72c8b87129a08ac1f481cf21c2462423a81e5021e018c0db8589062a16fc1288646929b100412f846d039e) (ReplayFast.packedGroup 6 0xaac3fe8f95250a3bd202ac02b00863eec27d804500aa3ecc8fb87fb1dea03d434f82fd066d0156016804300aa3eea025c02d0056010c7dd86a7008a1f9c2688fa90a263ecc0258f8700ab02ec3648f5f020e3c340338058809700ac0218fbb008a1f9c7d481fd1f8e0464023c6a1005a22841cc88908087010c7c3805700863e1c0258e471f51010e01984f100561af4023805d0fae1f54867913700aa12fc03885070a9615247d48ef501ea016c1348f5f00863dea038c03300aa12fc02e87d50216082c18e804700ea00ac02280711ef60ecc15986111f2a40b44eb91b1030e3f2443d8f0c80e301741fe88b70d7a00cc278835680bb00cc278805d24863dea02ec047006613c401586b5076626b477a8055097e48a43f0405580aa00aa023c03309e200ac7d0805d24fe3e547bd804700e23bd4184915103d1011e01587d50216484c3be8f5f1f8e04ec0fe9151205a011a038c0291155017636f807506a6017477a82cd006613c40258fa900a2410402b405d81020174025c071009502061a986df00ea0b3202ecfa100ea00cc36f802b0a36152c0fe81e880ab07f402e404b8066012c7e186b909e200ac02a80010f021dec1fe8fa11f8e3f2c45b83b70b461c7437087930d2e03d202ac02b03ce07447d087cf1ebd012e015804b0b460172025c05d0f023e841538f9500661b74278802b008a38a435881fd0a56012c07a84c721ae150c88e865109dd012e34b82a11ef600b478b82f51042433c45f88b50e0619dc37040338056472c02e402b80663e5408a8fa1018a01547dd80331f2a04547d0808100963b34797802b1c4e38ac34d812f1f0e013c3f891fb0fae1f540c590cf021607cc135828907160f1c21584ab1f9504be0198f95022a0a9c7d040818d7a020208ac0550f023eea062c2b31ef502061538f86809700cc7ca8055144e3eea019c055009600cc0408f7a80bb1dec7e3404b80663dec0258f0d00aa3eec7978ecd0056017408a8fa90a0a3e1c7668fbb031a031409786d51f8506367668f87009e3eec1a988350d321a5c03d8fc701ea1f54186810b061e082c0969296822b3b3402e8f8700aa3eec797802b09fa04547d9926b106a3f0c34c86971f8e03d43998fca822b01547dd84fd00ba3e1c0278f2f005600cc7bd812f1f86063407a81151171063635a80551f76152437787130ef63f2c3c98fc6825f1af419391b6822b22dc1fe91bc818b141c8d4405d80aa3eec019805780ae3dea019c04b1e1a01547dd8f2f006600c434d8f8700ba3b340d080f50d5a031445a90cf25a6225c0978ef505ca3f1c0208553149a4e941268fb3145e3f0a062cecd1f7604540628fa8822b00c47c38fbb0dba063408a86dd068647c20d0cecd00623e1c7dd803304c20d4c78b8825219e0ff445a80c51f521b740c68357038a1ae47af8fc31cb6092a0c6c4f12351031627e90a680bb00c47c38fbb00ba433c45a80c503423ea2062c0691059017696988971e2e3bd417280f50aa646ea025c0551f7601747bd869b018a012c766850b0a2a3ea47d984f5239e2272025c0c509e201747bd80311f0e01547dd8f2f0066012c95f9041031a1f5c1fe8ef501ea433c45b86ad0aa6293444b812f05ca3f1c1268115a46a3f0a062c05d1ef600c47c38f2f0066045407a8f17219e22d402a8fbb018a068635d84f906ad063602a8fbb00ba3dec79780331e2e20941fe8505257d045602e8f7b00623e1c02a8fbb1e5e00cc08a83291f861b5c18e869b06a61ab47ee8ef5014a4b4c1798717104a14ac1fe84d1002200ec85f8ecd059e21141f38f5e822b040c07a8fdd0319040e78b82f50f8503168608fa880bb3cbc02e802b0189017602e80c59d9a0154040cfbb056e288202ec0551f763cbc0ee81a11f0e015e1508a2080ab3cbc02e8f0d01023e5402a8fa903b63b34015929b1f0e00c47bd90d900de3d7c08182b91f4101560408f9500ba3c3479780571f6647dc2898ef5005e01547c380c10c8e434476682ed1ef5030602a8f8723ee3bd4052852b0a9203d406287ed104a0a941348f7a80ab47dc77a85130d9200c47bd83cd21a203d429582f700a9015e0408f9500ae0ac47c3803105763dea02bcf2f00ba3c3402b855d022a3b3401584f701823e1c02e80810ace04ac76682c71e5d045627885171d9a00ac06081dd1f0e01e43eb87d5219e44dc26e8671055e0a947d088d31ef5041e27b8378810302041608ecc810301747868f2f00ea012c01581dd057e0ad41558fa103f63dec1cb80771f66140403c81150fae3ea4867850904d6294434f8107024901de7c38f0d009647dc77a80770fae1f54867810b04ca09ac13482e50ce203d41438081065d045602580790faa44dc8f282ab1f0d0176797805d00ce017c03580691ebe3b347d48f87005602ea02ed0d900ba3ea2088c2b51f29017602e8f7b05763b341528f871e5e0774015804f01760f5427d8f5f0b4e01f43ea810b0aae43ec18e83c723c10176797805d1f0e0aac7ca81111f6647dc8908ef51f520454176c2f30066077402880770fae433c3f78119855e3e82088cf2f00ba3e1c0888119022a0b1e03a850103ba294415781fa82333cbc08885171d9a0774157902514b904462b382ab1f2a1b4412d80330d4e044427885170a123b340968fa903ba01443908b2d118a3f0c07a8fc70dde)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x382c0a981971145054e097807d1f2e382c10e8017004609640e2817f1e4e4fb40c693e923ce054c9fb418d80fa1e5c0c641c580fa04bc7058196825f01f412c806311d604bc0cbc471031b030c83c412f9146005c011817f139a018c12c815305e604bc791415388aa127c438880523ce085430e814f1271020600480e7004201f412c87bf1f2e3df40318081147d04be0a7893c804327dc03e80170042054c10e890f025e065c077412f82a601f410e87b7096611c44ab40e7831a04bc073890f034301f412d825901320b244b2812c81cf01f40a9821d002e008407780e7032f15ec956412f831a04bc4a7800904b227ec2318197016e0cb440688e320e23f7c3de83af0e7627b42138d9e832f01f40cb8427280a23f20cbc9fb00fa1a14348825913821d5c3a08f931ef23bcc1798062831b070400480c100fa06344a7896b032e1004210842713aa27041bb88131d0227c44f685890342087431a88fd131202640e2825900fa096c1648f711efe3b0413183d510863e2a0e2c25900fa096c10e8989129e27d430e8009018207147be8f6f1d7e013c2f480010faa030c0ea81d7021637e414387a30d8e00a20e2c25900fa26244758377129e116c0ff801700420bcc17382f50436200c43086511b423884309854701dd06864e0845b03fe01f4342869104b227ec3ab878520e21d0446b8f931ef221841738062832f27d403e825b04b20b1404f85e913c9063600480c100fa1a2c342825b04b23aa44ad8401031a25e422a807d04b6097424f886f206e242c50d89b50c9608cc07992b8831b10044878455093e21d4443861d23ce02dc03e8099025a23ec2b3865f0c8625c2040c2f305ea364a004c07d11f2020410e8009076a4374097c07d043a002447e94050842275421389c106ee096412d80990592100431789650256469407989f125aa25aa040c081031a08aa040c8f900fa096c3488259031a253c4fd896b21ba02041a2812f058a0b2421389d508021a944b289c102560ddc07992d513e2260c70f89ec831b01f40aec00908ce073a097c07d0319030648780c102ba04bc03e8009031b096c12c808126420d120aec15d025f23d403e8009025d057603e800904b238144c488eb27e601f400488fd129e262400b802304b225842108419124e270423c817f029e23bc79887971e5503060c6815d031a030403e821d13f60b9423d868b0d0a1a4412f80631c1643b497d83ae831b01f423d894a82bb0d1403e821d04b609640ae842104560204162415d818204be4ea848512d5030603e821d092a054c86e807d043a054c24a82e500c636aa051c0a312f20284830823d127102ee237832280fb243c1b8890f0d1e1a2c342869100fa02ec5ae80c120fa11dc25940c193ee243c4ad845506ce04bc50e89f706a626e423f84a110de40dc824897a817704bc03e8a1d13ee243c1a9864302ba256c22a861d031a26e423f910b017615ac0608a10831b0d9c48740bb92b6187422a86430176442c508856d140612fc2f08a2a82bb01f49fa8917121e2874097807d27ea25ec23d863d13ee0d4c824903710de37843e2899e825f27dc0978a39048225ea097d2e100fb243c1b389b90d0a1a3c1b68715147e28744fb83530d160074348802112f6043407c8119047a090411c807d127a2d744ad935f0eae505478d4119a796438a03ec1c312f61a143478715047201f4088895a822b1864859411181b637a2083c23d2225031623b8930818303743ae40bb92b63e444cf40a3a0c247b2050c96b20c227d2040c099068901f64cf8a39041a25ec120823b13ee42744ad407788c2225437f908880e311b4866405d91ba238c42988772639016e234820303950166237898680af186c973405584e2373a025c2771b29011e3ba802880871e1c3b240358262014c3e0403380a6029490e40318f26065a015c383268900a60148ecd00563eec01882b11f0d00c60158fbb00523b3416082bb1f2a00c47bd402b808e3dec0148ecd006614547d984f100863ea435d802b009622cc89b805b09ea3d7c78680351f0e096c15487fd1f2a057477a404b808e3dec0148ecd006614547d9804324ce3ea2023c03300523b34015877b1f8e168c0fe9151077240b404f8182808700a476681db0a1600cc7dd402980863eec0258f5f005245b47d440298056010c7dd80471ef60ae47d0804b1ebe0a947c3813b03ce096427d80551e1a019c3fe8ef5005200041ea87d50b4e042c78e4055808e3dec0218fbb054a3e1c27d82b91f42079c08888e9255620ba025c0431f76011c7bd82b91f42012c7d48849054a3e1a025c02b00863eec0238f7b05723e8428491cb0efe3f1a023c0431f76011c7d4850925363e1c9508f5f03a2012c05090c8809700ac0218fbb008e3ea494d8f8700623e5428491cb1f8e00b40258fb300ee0afc1cc8fa0809700ac0218fbb008e3ea494d8f8700623e54027850923963f1c016850100fa1f5c8678725057e3e82023c0431f7613ec02884d7009600b402a8f87008e3d7c2d581d100fa1f5c3ea90cf226e016c26d86c11f86015c786855d1f6603041558f9480af0aac1a18f9524a23c5c07a404780aa3e1c12d802b00863eec27d804b0a5600b4022813b055e01b47d080251142011c05187d70fb23f1c3f488652396144c7d980571e1a15742b8405784b6) (ReplayFast.packedGroup 6 0x28427384c5079a06b40d480170b1218dc10186510c2602b49b044e7814217a46c486b102de28241ce84f723990f360b78651238a49c417a81f2814317b43d386370406250c4909359212617a42ea892d126e1624328825f0c2624a448c80ad09fa11443228241090202845248b9881e303c42f683c90f4e186c3c284bd0976248443c88d71232080484143c98bda144a1a2c741057503c630d8785097a12ec07886570792235c43182010a6203c430d84bb097a1e1432b83c911ae218c100834503824d844b78a070a9a150a1e4c3450c360f243af8225089e1e3439d8d89079a27a44f984bf0ba6279a1e6c3c90c360894227878d0e7636241a2824112de153425f855087930f341a2c65d0cae186c3c284bd09760f2443188850a6602dc1a243c98cba0f2410085470a610d162f09361145903c62f080f10f4e05b423784e72772276c1a2852b0c364b449a883c113de100422b8e1110ea2864443930c89cf1784078933708de0d14295854881e3139c39d83450c361e2425d871d216a08949b0844f016e1e3446f88690a7203c437f899289cf0d1430d8785097a12ec2ea84e7139221e43a088e11c4a25d4322884c89cf42d43af93611b1202dc4f9899b0dfe139a2a4c04122f10d161a283cd879a1914298c5e112e90f3e2f089ee879b070430d8785097a12ec2f08a0d079e27244ba853110f10d163af89f9044a113c0b7861b0f0a12f425d834504021914240833d10c6062c43790d303e90d169b080b7216a186c2a483cd0689154648485d3120515262ea89768a8f42d44b145438a8623b43af88ff048223ca2a1c9090b9a241a298c20125dd14660b68511266e07540d68515810607ca1e4c6ff0791144e2f089328a0718dc81d44fd8822105449044f7940e05bc1ce44f5912a0d5475044ef941a28944f784e98ca20992273c4bb27923a3226ec1a7035607521a2c4bb12c60d144b742638c6a098a26dc4770c7a4e8c1ce804503fa135435689e089af051c95844b3861228ea222c5d90b3d0ff6291801c87bb1f243149244879312ec3128f6d11290c2618487bb23ba2442184c30913f10e1625c838486130f241848a1287ab375437343cfa4f21e9c49943cd940e4d821e4c62d0c9e199c2bd8910877318b481f8666876b236440287c90f223f7a1d7c64d23890e6e265801687331d44400430d82721722184c30d231a159c1848a0509764b8452086250bde24fc9af89cf10f2237c43485310a661bfc05b880b13410c361848a050bb20c321cbc4e709d219fc00884d0861b0c244ae83990f6e29041cd893f143e0e5c31381ff061a192c4be439b8bde28121ccd2bb072f28b418485e51409068e64e81a2870b384c4218e1c86f3111421f81da86b7124c0ed4359848624521abc37d08360fe2184c30912f90d1644a86ff27910d0e23b81da80130d8c0044309a5c20c2219ec201097a12ec2fe8819046105ee0bd922c861f115c9ca430b8c62199a184ca41061e24442be830b0cda080432787bb0cce1d644f78631067a118c184430b8afa0c2c336430f861e290422b82010c9e0cf451687590afa244219ec785097a12ec310833790c61aca197c62d21710c9e04d81f2863f115c3c28201097a12ec431886f11ae4e543bf8da8861f192c50f430d8f0a12f425d884d11c236a443c873b146a4ef44e7430b8c961eec4f543098f76254217fc6310afa199a17dc49103b50bd636c8c3e85e310444a242ed903636dc1ee42e7897612f442542d584aa0ba416a42c7891e4d9a160c40b081a101c59c42bb88ae26446d442b582be0752158c54921b50aae3c4838b0e821c747cf42a99aea086a152c7bf1f690996246846b0c72099214bc01702fe06140668c34851311cc113428789260d8c845426ba4424d6c7b393228013002414b426980122742132c009079d098e00485be84bf0024478425d8012244a12dc0091281096600487fc849b0024878422b8012441210ec00907910836004939083d300243ef41db80120c7a0ebc0091b31075600490c281af002406b41cf80120e120e5c00924150716004859a838700248ac41a1801239d20cbc0091af506360048ed48313002473d415d801225620a9c009140104be00489aa818b00240c440c1801242ba051c00926f9028600490b08103002497c407d80124aca031c0090ab1016e00488c880b300248e140258012443a011c009112500760048692802f0094004c90f0d0a005c00e80090afa15ec26840098012463400ec01d0012016c050807d04ba0964487896900b61a3c34280810e2a1efc060401d8012018c02d807d0d161a1412d825d0d2209644de80811d521efc02c84210c621d5c051839b003a075c487849303424a9c1a3401d8d0a1a3c38a807d002e3fdc0e189df003a46942bb84d2803b096c03e8feb0d1600740118691037e1dc47b183d71ff9018e0628063216a1a1434880590eae36240b7805b00fa1a3c345825b003a008c12c8ea90e2a108406080a3037e1d54073c09903e5018e342869100b21d5c03e868f04b20e6c4de8715203e3fa40318ffe814718c4342801d00464d840b78d890b4a06fc30381f30cce027c58740a181460282061c5790259030603e82591f823e5c7be806385ea018a040c07d01864fd2010c6312349002603e815d12b627dc060800901ce008403e8081025e)) (q (ReplayFast.packedGroup 6 0x2f9a29fc53f0b01172e5b98de316f116fe14c886a8b5f105454789a28b57051c48f45a38bc231ea154c4550551037e06f80168b370a2c888458b851e15de3868707003915c65928f508abf102c70d455d86ee101c740455b902240dc437855988ae38cc9ca455788b6086a2a9c9dd199d0fbe23983ee8aa310a41b593348a1717846b243bd8c8a0ef2277c61b0cbe428444a44bd900a40d225dc80f209112e60b580df249912de0a2801685ab192c1e44007800e0b5201ac007006900ce00380328967001c25b4253800e094a007c007001d10de00387cc885b15143e38fce87bb18a440d43d191b21e1474691390bf20a021e7c64316d90f262048a54877b190c6134385a4aa35aa1a8c14722ed0cf61458df101e635da18fd35904b2424a184c489083a4cd2173c47503b50ace20a8358843b11b4136837d1bb507a681b81cb90de235c24f81c78efe248a0d1c48106aa347c184415b82123c3a062c6291006235c99d8c628143200c45288d7065a36bc32f4007800e25f2021d3851159001e25986450aae028430e81ff097a12ec02180070f0a118c2fe884d101a23847ef88cb1459010e0218785000f001c5204043800e02840ff84bb097a12cc30e8645109a238406280430e763f7c17388a70aae17a450484bf02b5031605081ff0966191430e84bb097a17f440680070aae051c1ee920713a605d42f6894280870284259861d0c8a12ec25e81ff0bfa20640038557008610b422a845b08c60cf44fe89d303164a7c4f191131202250c51b84250b1219448e281f705ea1712021c0a103fe12ec25e84b30c3a191442688e1000e010c37d8c63018a285c25f91db141216242e98a36818b02840ff84bb097a12cc30e8645109a238437d8c630aae0b9c45380070189010e2ab80a10966187432284bb097a07fc2fe880d043602dc8e482e7114e197c2b3884d11c2001c873804318c6056e50b80c5a612288a021c557014212cc30e8645097612f40ff85fd101a086c17388a70cbe213447080070a5e285c02189e902b612144ec929f0189056e0038a170aae0284259861d0c8a12ec25e81ff0bfa203410c884d11c20cf40c581c9125e07d421280c5a0e22712021c0a1096618743228557063d001e2a980430b1218d40038651001a1ab4005879d0e8e01e43d693dd018901e60f4821d0b85002e328800a801b19442c486350f321e7c3a6800b887210fc12e86f50f65001e0e384810aa6010c03c84b30c8a155c050861d03fe12f425d85ed0bd2001c4089037109621bc24f87810709001e2598645014218742ab80070cbe154c32884810086162431a81ff097a12ec7f082330316471493887a30ede002c2088e4923ce21c44028219028e16943c981cb2046148c17a8159122207dc47d815b10960acc0068e4082b7157c50f400d9b22261474d400b8b1218d42ab80a109661874005938310e2201410c81470b4a1d444e7400b8c6a26fc2b98924800f120402185930aa6169c2ab80a109661874006800b000e229445388ad206e201443b8fe10432392460a81a302b5071e2a980430c6a097c4fc4137932a0d4203cc4b30142115422d85ed0f7218d449485731385010e0508079038e010c22a8136838f01e42408136808701e409b8553096619142ab80a10c3a12e40218b99067a37b470985c10ef200a2021c079026e12cc3228557014218740ff84bd097212ec0c58043038e10042ad81f503f2051c10c880310c60bd470941c7896619142ab80a10c3a07fc25e84b90976127c437887110c6201470982190db2051c1e4855103e6020c04d84ea808701e409b84b30c8a155c050861d03fe12f425d80290ef2127c437887110c6201410c85570052062c03c81370aa6169c2598645014218740a380431c1e127c43a88870cbe479c2b380b70c1212cc1e4855103e6194404783bd01364bc426786010aa904de25987b9079d010e005867907a2071c3fb804280f3155c25c8fab09661914050861d0aae07fc2ac82e7114e197c2b384bb097a17f440c81370a1610dc03c842d08aa116c19e823309de062c079855b0aa207e40959003084a0dbc5e8455b879212ca03cc557014212cc30e8645097612f40ff85590bfa203410d80b7043204dc28584f105ce229c32f85671032154c2d3807889df0f3c2594437826e142c27884b30c8a028430e855703fe156417388a70cbe159c25d84bd0bfa203440c85530b4e117c8758219016e01e62a88125096619142ab800d0016001c0798233045e3b3c24281c90ffe01e209bc0a10966187432284bb097a07fc2ac85fd101a21dc40c884d0aa6169c2ab867b001615742ad845f0c16086427790eb0902127c7f0857103be0ba421b838f026d13be2d384b30aee177c277457793ce13a44ff45718aae44022aec475053e133486d86b10f35156e25989970bbe26322acce2f0aaf0284259823b12f9154e51a85d50965154625985e1120d152631a80250f310f7605081ff097a12ec1ee45478c6a1e743cc843b0e161c14097824d0b16054a2a1c455047206743248b988a7312443b487b48a6308e424091e68a27163c39c430984724122062c7b314d210e406286130de21e7a050c309014228ea27ed065123d0286050895c89cf114460a40a18142178451643cd83aa424a078c7a303d1028607880a1079a4c442ea8a36879b) (q (ReplayFast.packedGroup 6 0xd3c00e47f78d560f0a057c0af23060c421a7c2db192903ee07d834e81bf452414680de8fe3222428743898ece0e223f7c06721791fb63a18c328e4747c439147e98ca2369a3f3c7411afd1f669c990688f9f43cc8e587a08e471c8c39547c18c3618743e04737853a17121e0c26d07811cd627280728e4b0c5c19d8712850b146c02086e509a900ae0d8802a828b0c5418b826d04e2111c8b8828502890f5e16683d705891bce164924b217d1bb632888a91f9a3d821cac5ed07291b2658885e317891abe22683190e6a171a34ad2a10b85191e61e8c63172506f60de8eaf03be3b0a307c60f063115ce408880511b23aaa271c48b05ae119c84c833b0de61c4a1e3c8c106290e56329923286770c5c3578310867343a436443198e6e1132144c2d90c8d0a162c7873714c5099e22e845b17710666846839482f3147c07c8284800f001c568414b8bc2348a068c0f90f2d029631a8572800f001c0bc82730cee05e400383c71c5a02941528b1505ae11b4172869504f21c3c189814b063203447be84f11c5a0e2c2d3833b06722ccc7c484e51f56458c43e90cf04cd052e2369062814b1fa4003c179078e194c3df87d9000d022e32887070e1a2c5410690f6800f1b1c04592190cee0f1c23681790cf6197c4568877114e201445290370ca61efc24982d70b02385c7448375219a386470a831d09c61f3c14486e90e4a1cb422a916b20524c7c2ca814b09023f844a6819910c2029405e88630dda001a260d38314e10a9632993db1cc905e63f386530cee05e41e384c1053e1fb425f93db05491fb608483c70fce14440bc8ad7084e409404f817103f206b406f44c18a22194c3df871110022e5c3a7850f02122b5c6cb84c101bd1f9e0bc910d097e1b72194c47d08fe2a820c3d1b5222d05e633b87e7078e022c33b865309c605e43d185810cf604247d887cf0dd23c1c98f8329155905e63f683c70ca60d5c271808b243219dc01485810cf61ba43968187031605e42e447ed8dba0f1c33b86530fce138e2c487bf0ea22e5c31a86510e0e1c342d2820d0fea170c28984e28fd319dc3f3c6530b0219ec7da450f8f46143a3f0c5890b8601bc8e247df8bc22f123ecc8010e9e1d243c847d78c72070a287c50f04191f062f48bbc878f2b4433b9387157a11443eb83c7114e22b4402887710fe139c3e08411272a26a452243c7878e022c90c938715da190c33b9309097e2b922b1c6430a3e15ac2b147d7811629c23e7c5e114d91f363a3879182a6096a1e3c3c727b61e423e1cab30ada2ada3c8c08b243219dc3e186450902197c4568877241a1e423e1c5e914fd1e462f48ab28ed3194473946bda0724832352c5e918311a8e30d861d17711a6630e8617176116462e385c3035a416a28ec4750c02163c3ce86a30f3d0f5e35486e6854b160c15243c78bd22b1a17ac8a7115a21dc2ac4289959a29b49c18ac2830f191432f90b3114a4edc5604179878e0f5c7e68f8081d300ec02281f281cb01140c340df8d7a034400b40cd81d229b452b814f1571022e33b820308e61944144808b0b1218dc0bc80e502de184c37a82290a3a02dc066868f238a171417a84e5238e07dc35280df22e610049a28441216e164430c8ae48b2319ec3638a8b0cbe164445290370d31164632f88a7115a219c43b8533272a114455a408b8512022c7e9876f0ca61efc2c88ad68e2f115c0e546c78c8a190c541469995464124565408b8ca60a2434c902d0b022b5c36387170d4a0044272808b0e67146c35384d48e2f144432886010b8a139438b472385b60c5a363c511035a1c5a34cc28915ae1a643b485910ece1dac2bb805913c116463c886511b2e171c2c887328d3319dc36387230d3101fe16b807e8f832b045578a7b0e73120490640df88e6005c06f816b04511a6653e869915190a2632986dd040619442c486370c2619dc81687a7051216049678da7058210ac39c93d51f311eb633f84d48f2f19148224791835a06a439947878f6a3a2436b91468efb0b042158f988ed31c1c80d89e08ecb2c541e9475d9fa61da4160c76505821d723bdd2d105951de62f08c908ecb0b043b247699fa610ac7d14765882a104459b475d9686104c6574757a32a331439f8cbc8eab17b452247398bda294a399c0df21251cb62f08ac28e4b17845714699950a29ec34c8a788e4717845668af513ba2ae2352c47302da144435247218c02208a38bc0df266d1c562f08acc8e031be400e4503a31e140a37ad2c51b111bbe5428a7d06ba2a32374c5e115091b762f085ed14ad1b461be83fe8d931c3c384801c8d7b1af400b46c78c36185c57a46c58bc232920c2c01303091b0637a850e8d7b45c490244e389c6007235dd0c10272422a359c01f0b223a7a044c42706be09b404493708d6322b443b920c8d1f06b434746a58452037e06680de8d471c343ad4065835a171403281f28d43114498c865e8d3f17b42f08b6a8d370e0c744469988061d1415d46778cee44fa349c1ad25051a4639f874117f11a3e0d480168cef19dc345ca8b0d0b08fc52e46778cee1d7c9c3467ba7822b9233cc5e1186108ae00b822b26c519de568867184822a2a333c56b1595197618883150d46226a32bc5e114ad191e06680b50c060a22304c405126917f62f08d2487834e4c93b83c08bf309b483483150f26) (ReplayFast.packedGroup 6 0xa5c21582c10c1e48843be8e0d1d12044c39387290f4605040a28b031602139c57f4145858244ec5a18b390aba2d420a0c635004a1afc8e2411388ea022c1b184930ca243dc97e87670ed64ccc0a08101022615dc0a242e181f617b408a86530f7e125a08ac1590c8a186408a865f05c2229c33784e3900a228a170c61904df197c45388d910f5045607d81150f72015208ac64501f60564137836905c2045430c86450cbe229c402846711562d245898b41090a155c271879685c318640ac865f114e2014452888b08ce03ec3f481850e3e22ac58982e11682147c2b2855709c703cc05b84e29157380c58848a39662182c58848a197023a345ab44238846426a426cbdd0dfe30f23fcd24f1f5d1c4e23980d906c641dc389847305ae036419d47a18ad630a23b2c0ff0ebb040400b434b82020a341a546f7851647d41f441df88aa077c42693951006074c9db41dfa052115442681df27290156249865125521c9c12e87b10ece1ca423a857700a9022e23a849306c60b5c6c1808b0c0a000c90086fb01aa40bc3d083d304f21d240a9408b89260d8c16b808b0ff240bc06a82790ec9125e328836305ae38b43ae92a908da2c5413c86ad06250a5e247836305ae3f4c3f487bf0e5211d4004810104d201fc874838304f509be910826e82cf0da410185890c6e48f40b39281018e0a3408090ff069509be234820306d20b5c06c83a700fe25a4271924d027a09bc080829682cf11a491e816703a90e9e06c83a686a3360c6e386fb0e1a000c5258a6b010204041a640a188c618640504185882e20d207dc18516d2061407d823f1841061607d81850d150c962f08d6885c70dc49a5418581f6061459a823f17d5061619280fb06a2061412f863d114106161a88b2706a203ec45081850f4e228a0c2c32501f60d444508185090e08045c086190f0a2d1c59f845d06ee101c43c87412516235c0a38861249a0b4c06c8b30830b12343f4886b170218643c28487040211a41018b3f08ba21e446b88ab092e2cc4169886106ea113492c86f705c6493491e81849157401c451c5e116ed22867d68b26912f1d0456d4351864a03ec122823f06a2097c31e8b9286a303ec11f8c3d064a03ec11f889706120d4444ec48d10d50d4630c8c0517fa103430483770e8230c41a8928a91370dc433a430986e20c2244bc23f112709145c9489184762c4a254c4a9089920762b58bc08eab062c915466f8c7a097a07dc319103a03ec3378754911b17b45c043898bda0e223aac88d15f613bc3228754911b001c54e488995f6225454e48858c8621f644688488ed330f444a8bdc8cdf1fc433786ed8bda2cd2337c0fb064a0dc430c86450cbe229481b9049090e08c40c587690d3e19442468589238a1bb48198619090e1e5c322865f114a40dc82488a711b236fc3d188850cde21f463c47698ed21a7a442c8a711b222546b0487f8bd217b458e487d912a4d346244145a4020c54137814490f72cc444a8b8090d70dc481947379302182c62b427b810215dc18b831505b645c413d801c88d71cdc2e143f194e2182c54e43ab8c862122131c7b907e103ee19286510f7212343d8876704be181488186d304c611ac07d91f10d021bdc917875b089a0eac3ee47cf808a1f3a28ec5890a3916be12185ae834708e40d14543890a150a432c7851429213630e89c69093186498441bd9d6606f2423c46d26050fb61f68e96908b001c57b4843891e37ba41ac36122d10e9e81382d709160d849008467074d20c612388fa905f10444b9482d88aa246a415c481173120a6120924883af11b40eb482584764c7a0c6c4770319208e23f848117d520869c18afc864b0c9440ec5ed02b112f620484bc8fff182c62d47fd9a321fee2b58d1c864b0c642f68b35064a1fc430c894d01f22dba02bc47f00ad1fc62f68b268daf0b6416d8528864b324c19285ed0dad1fbe321864518151b5e5a68b4f1636186435dc48701a10f861f0849e8cef0d54598405786aa1bfc02b40af88da02ba333c47f06aa378229dc5ed16dd13d62298c14897b115470844a788060ddc752439d88a644f2192c3250482092459343898bc22cba1c3c45709e90d3e0409068864b17b45ab43198bda2da2170c5ed16e1099e3338ac8832f149c17040df832e0e7202fcb9f04ce4672003c00700be3fe4003805f1f0a037a150c319250104561b0842322d1037e06f80071caa017a06fc1150dba001c02f848b06c2119c33b8653204e037c3f884bf27b6160c35d8e170b921fbc03f41158dba001c02f86770ca619ec2c084670ca2409c70b807f022a452c3f7838923890456328853b22921e8c74b91c4815f236405740e381e6062c3e940cd80761352057d27d0979017e003917b00be02bc003836b091a1ee48559033019a12fc38e40cda05a19dc25f80cd03060a82057c00706d6119c98080070852443202fc00706d6119c730805f000e0dac965405f800e0dac2338115056e038c02f80ae81c70454156800708520dac33b86530b0219ec7838f8d1f020be41928a771542063c07141158212001c21486770ca604542c0867b1e0e3b1c7aa81d105f10a8655f8f2c822b001c253836b0cee194c0c585810cf63c1c7c680e3064a2a247c040e3954e29dc08a8aa081bf119c1b082d701c62224245853b2292037c36b82a1070e)))) (q (q (ReplayFast.packedGroup 6 0xa1e7e98d6b200e173c6b3421788e6153c38985d701b21a344478220839f0a3c210828b271239ac1eb86e5039d01de03c8b3d0e3204d46418077187635bc3df8fc106ce3fec24c90050842109c68188a119bd01de61d8c83195601e46b78b3d026a0804169835508fe18943c28453070e4b9c74680770472235c46f8bcd10c220ec1c69369042e337a01fd337134e46b401f80c70507020c00b4217816e4cda0bbc4e106fa413c0b6846f02ee3ca203cc135063e48845e68079187608e46af864b04f6340c249834f042d01e661d9221179a04d411c807881130d8c16b808884f7124c1b182d708ea00240808269050643a413d82990e520a1a18fc1351abe166461d864b0902124c6418453063e2f3431380bf0472182c2cd8803100a40dc4388f9123ce30541a9840111710c7e61d863d21264d6406980c7209e4c4405b8147056a337c6b3808302021d0c3ec831f1a06247c427885510b221a482685331ad6351c3478734863f108418f45999956357c6418599179a068c61d4599990632ac169847f08a618f49ac904f262230ec0a38cdf1ace080430f87431072340c48f8377109e215c430886d0bf6166241cc63d209e337c9888d670e8610449ac8147212602dc6418cab06aa20e437d89e12056173c9bd872b0fd235aa39ac28d0e69230e04c83670245230607993cd03e51fde0b08171002d1f6699193130d851e762498d6f06c60d3c4d287f708da337a2accd5f1ade189c824903710de204446c8e8d023244ec2ac86fb06a610048ea8cde8a3b062c07985c70f464bf210bc36305ae120423a8455093e16ec415858510e202dc0c58d6b100a41dc19d865101161c1c66f820d1c4647146b34079987612046af84750c4e32ac82480f9102240dc402886f0d360eec05b8147042e1f6466f84111c4623046b38d030c6a0ddc96a879f0f3a35ac383870d0e8e0094328851d00f1230623a84550822388c24d8d6706a618d43cf879d01321084383870d0e8e09348b092510599085e61d848108ea1154250834106a61004208821719bd01e603c93dc869f0d8c16b8e531b060226044834e84af0db412b459b8c16200c81b90491956124c32584810462062c11980f3101221a405f859b1a0624042058d6b0be209cc1a9872704ba044c6b3855d0a66337c4a48d468b37230420084110b36337a460c5f106a622fe2108e4c917b054c95448b9867a340a3ecc36d04da109c3ec48b7881616ca455cc8d17d21616205854286834e5424f847f17d1095e1a0837d05b647ba12ac25504ae218209ac13514b90cde31591ae826b04d499c8b7e84ef161419b4227862a09dc00b4135826a2dfc4558226916b0d4c09648ab94ba41f445a8b268ad303bc092422796d215a45bf813516622c9c45a863116ae120437f84570c4a225446e88df10a621a45b7851f231a159c29b80b7044e3f3c2378147167e1d0420893248ad322ac5bf45338c3e147c2b485328cef19dc5ab48b596ae08e458848aba5c22e020edc47103b52286240820106ee20ba3bec7b90ef90c7e9ac909306ce37c4080831f03aa04f42b0487b8c4a4c1a431c62b0b491fde738830e8f97118c82e47bd887a0b74552416588de233c0b281d5044d085e2fc821707811dd61b19076826b2dfc970813487d30d9c1f4469b8c4e45aa1b5c0290eea1ddc7dc428385ae123c34d413596fe2da409a836b0e322e043dd828289671c7493d428385062cc21b5c36b0f950a5e8248b6e826b04d45c0419b878e111c3fb413596fe04d45b44131826212ca09acb57052e2c9c3128a5d090204d438c819b166a2cc41aa93ce833712043128457166221ec4d286ff23be238c59f92e7162221dc1be83530c6211bc467849f1f8214842008df104b2158209ac4810402189422b878520fa24ec58889a5167e0df4455886f10e240dc40288d90432086c45087bd0a5a2ddc1da8b7b0c92218c1188233026a066c25948ab88da115c24f84010fe609b46ec429796ae29745a3847d052e41f4588840b0b7620b483780b70e821bec9368b3e852f21ec47088e30fa221dc14b48a383161dbc1d745d7840611cc03f42c183720b021c2c1150ca6175c1c247ff881e114424d47afa072114c23f891c8efb1234258826a8edb1ffc5d742c1858210ac7a846bf90760c0a35dc4191b851ace37d92e28cdf045457b45658bae21121f1c11516e509ae234848d04061ee499193592126400c3ee826b23e2495c3d7844d07c64cca271c56b0d75125e08a9254830b3f6c0c2836304d2040400487be86830df424884190fe6028c3b6829321c90c66223843d077d0b86549860b14cd09be14c936e83c3225464041679c0634b20a2c86f018a37820a0c5892501045607d831882271ab400640fb8fe2044c2f680fb04822d5a07dc1130bda194c07d800703c244fc23486dd0b1218dc91e8aa5015a4a0207dc5ed022a03ec2f0816716ed04562f68fa5022717b452e85ed022a056407d81130282051413780df0c32191432f88ad10ee229c402829796ae2cc427a873681bf18f423b8203092619443b787e9219a1c9c16e83410d661b440d981d501bd09be0ac81150c32191432f88ad10ee2d5c240920d167d051630c86450cbe138c45341418c32191413741138c3217b40ac86450cbe22b443b811501f6124c328865305ae0b8402a808b08ea) (ReplayFast.packedGroup 6 0x20474487ab0f4a1f8478941418706037c1b68b970df6000c31a80f720d21b5c0a08f1282fb2e5c3a8836d0bf21fcc0408381010a15dc14a92f680c303dc0e0839f11b600245ba80df06da0e0c1368475030e1e4c1d687490e9e49b42768313016e0354225806121da063c0be83b70362011c3718b5e83630a5445491710c0e1944883418781ee07041cf88db00122dd406f836d070609b417280370796470493683df09da1b6c2ff8605016e03540c38181003622a402382c31baa01840c78f4f1e9a3ae441387eb1eb501866748aab042d011e06f836d070609b407b81c1059202745af403781be0db41c1826d001203dc0e084750e0e1c3401b80470372061c328820d0a260f0c2bb844106fe0fb46ea80610591011e07b8047031217746b140479eba037c3868707041a011a0c4c1c10ba2172a0bec4750782061c7a84037801203dc0c78d0280130e0c06f803706c600247ed810104d100de07b80371fa63c4a01bc0f7038212441c1837d01be11d41e4825708960b6401b8751172e0624183830524c20f0c2bb817d02d2005c14d86d103660cd48c38122806f03dc1c1849101be0e7c1e4825708960b6416d837d006e3c4c328876f0f0e1b440d981b10102089a01bc0df0dae0b6422580f703820e0c23a8307060a1e543c98f1307864a048c88011006e39da12bc49101be01c400186fb1b8e095a1e4c36d01bd05fe008817e8707037c13183830792345c1cf8bb50c4e03dc0e0885d19820fac6748377073e2ed406f836305ae03dc249925f1036200c7288c0e87930e0c1cf83eb01ee0fec92f8cdf06ee11f41c1849301ee070442e80df06c60b5c9bb83c91ca221ba1fdc0f719662ea46798aab0b310fae13d80de8793307c2cc8b90870734ac6aa8cab19be11fc07b859907910d3e2998ea30d35085e5d48cf3047216ea07bc21701ee037c14f87b91a55085e06f826300ed05561b7926481ef0d3c1c18c3b07f608e422a80df08ea037438887750a562aac17283eb193e26cc64688ab0c96102c9c18217105621bc438818b206e201411980f70892328c311916b0432055401a8aea889319440ae43eb81be0374388926d07d50d061a08d5e87d708e406f847501ba1c443ba83ea82bb05748e243fba6b62f321a7c3c907060d3c61d80df04f632ac06f827b0e22037493683eb88aa357c748834087932f341cfd22101bd0e0e24a807685fb0c8c92f42eb81fe4dfa171c38302c64a92160cb2505810b7e06b82ea81bf037c1718d2a85030264825425b8f46465c0a940f18b121324328825b0f221d9c16f40df873e320c22980df1aaa03c468182811875085623e8453093608544384281881611f49ad8bcd047244ec4378871206e20144808d6b059a0a0466f855d1acd0b1623e823d079103c661d80df1aaa0e7c6af8c8308a6192c17e935b01e20b145e68cdf031608e4208882a85fb320c17e8353073e357c325845316fe10549d88415047a12046b5876f272a20ac437818b206e0fac2eb42fd81be35541cf8d5f0c961204641845307f64d6c0788bcd19be08e4208849b10de40dc118818b0589093617e85470e0a1c2c3a3815304990fee24080df1aaa0e7c641845316fe08f420a849b10de40dc2248d6b059a1dbc2fd8cde873f30ec6418cab0ab211fc06f8d5526b62f3411c822301be35549ad8bcd04723224655421583fe053c1bb8214820f026c2bc812481e318e420d80f12382041c42140f188e2124c3a780f085fb24ac2a385490e9a1ca4126419f833e14e2175c5550996149400b42df897e1642166c2cd0e0a1c2c3c8820d0e92144a166c639238224ac3eb874f0e52096a140c6510532051c10c85f30462062c14042998b1218e42d284c90f990a068e2876709921e4210ac851100a086410a839f074617dc17e82eb050103c63a480f102a6439416f829901450b16210856108760264145836707f60b3416286a901e318e407882df025d0b5667c85851ac5041e382870b025d037e61d84950a5601dc06f8481047a320c681845305aa357a06fc107090212542958077047a320c6af8cdf08a6105424f8d730b6621bc6b58bcd206e037c8248caa842f329c1a08d5a820f1254295807703820e2c253842b08a2103c240823d0402166c313814f1036383c4019037020e085c681459b894e114424a852b00ee103c240823d093e21bc81b89811af2357a083cc75020e3152253c4a7092a14ac03b840f047a166c3b785fb8902114424f886f206e357c325882b0466062c07983670baf123c37b459b892a14ac03b89bb1ad5166631393fa894f125429580771956129c2acc3551905129e240823d19161ffa24cc09b03f10d069e5834087a711041c6c44707020d3218fcbc30b9e2f22154c7af209105de20d817680ef01dc6aa428f86ce22fa0b0c42702c10a1e23983ef01b20884461815f0ec905860448161108d09e631382a8842f189c05f90eb100e214c3e8840306ee0e7c71f85f080ef01dc69541c388ea0b5c18990770926360c13c83d30e521c9c58a8605038501e622d8c690e8637fa03bc13500f201dc1438c3b1ade18940e78216850f30ec1438d031ade189418f8bcd051e32aa143ccab050e30ea1a7c2391875085e10b8bcd04721e720e7c09906da073a18fd00708e6153c06c8d67094e337a143c7bf050e2f34147c2390ab1)) (q (ReplayFast.packedGroup 6 0x2e406287e50dfa0cc43978132879f186c30e8b94878704a4603812c8783187430b8b8c876f24147f04383903a2efa160d037252607da159c61b0c2e35a212bc0f915d9077e05d81de8447186c30b8c3283bf35f493c9096838f0f040e38223048230dc11182470482077c5c942239822349c11d8bb703bf11bc19185190229071e1e083ad04460acc322848704ae349c5e58a310c3a077c22a82c1038e35b2160c1df16f6115432285e10bd235946a181750b5a026c680840b25b620aa12bc3ad05660f0411183b707860fac22a84870c8a0fec29d8d610bd20f3c69b82c106ae026c6a58cf704ae102c1c143fb88aa1874243904901f240dc4a6856b0ada072c1e78d49097e355a1e7c1df0bc20f3a1f5c487179e115c0e583dfa06e41245e043c3875a121c696861b0bc2348c2f48d0f097e03463fe80d11a390ede15983ad0782088c1db83c303be17841ef83cf014a04521efc1df0bc217a41e780a507a312fc5b043cf9ab22ddc824903706ae21bc9c18cfa878717b42f08b11014a2f121dbc5ed0bc22d5c0528d22856730dc1d683c10446194c15987bf182211fc5c98c3d1fa630142059383105a417c43888750e7630c440288870b121f240a391db073330841d58c2885670eb41e08223078604541db8399182211fc5938c3105662e4a1dbc115079230441db84bf10fd0ede59383b71861088e11183cf0176153c1f5422387a2088c1ef8d2707da49e46b68c8100ae35421f6c5ed16f50f7e9ae83df07d70e145bd43dfa6ba4bd45b942238a320f7c243811525ea14ec824903710de088c33386770bc631f21efc519022a4bd480943d187a230da1e7c54f079d0f4628c87a716410f3e05d8114879330441aa8bdc8783194c57b800706e64e341e083cf212e4d7493c83c8879f0eb41e08af7000e4e343298de7014a2a2c003938d06e6042478285e101f22ba21e5c5e118f90f2638c87bf249e3fea1e1c0a50cf10f0657b8007271a0dcc3298d7d0cde379c32893871c16194c5cb8de5097e14fc9ed8f8c876f16bc5c9422384460e221d6c359190d0ea640281308187026c06143a3a546026c0a3875503f10e7e0b6933709ba4ada1acc6ed06b20e7c5568beb04762e8c212816d249a123499a811b823646b21cfc6ed06b20e7c362842502ea4a8c2f48c96873f07bc376839f06b21b143af8c411746477c2f48c9b097e325a1acc6ed07460ea41208247170613841ac43a997c208ec5d087a70ef10e8e376839f17d6191430d81c1074626dc6498ba30902115c0e3c1cb0bc240dc7f0823302622014406887111c6071c187413180a604c410c43a3955a1e2432987bf08de05b427092c30a9e1c647e085e124710e7e1cf85d519510e7e65686ed014a1b121c1c35310610d662f08be4868312343dc8e9c866b02ec46d431f8d123822183cc4f19a222546704305895604840fd42fd8bd22eea172c27521f10b6e25f87e285ab35646eb8d608587175489a42c1897e34da15ec5ed167d0186030872a856f17545e5429b8bda2c4214ac11516f50a4e1aa8b9c84f335a42f18b8084e319041e7425788aa187413c92e70a5e442a129c5ed16ed089e2ea8af6842f1e9c32b41338266094a0f7c5d5108906c611b83dc833f0e8c0a381fa830f18a43c28459017e061c44a88d711c221843e8932a8313121c94a40df86ee116443880df10a239b20c3c6ff017e37d444a40df8f0a21bc438886111b21e2a047c08f03de12da023c23d093500961b88d2b19be00940048d6e804b00941a983670822011c67f906b01bd011e67f8451094221c446c9131030e011c2078d670a9a2dfa0c3c45119fe128443880471c662f32023c451008d037e61d8d6701be08e45bf854d179905f687384c907f905061e88870825f005400881be804b0dc401240f79d960774795402586da009206fcd2b047a30ea051cf1f03a23aba049cee109f23b6a03bc04509a100960048b3d00ee070401280930f7e2174802409380122cf403b8025057a1efc77481e31f81022e0098d84810f024c0438016808f32ac1a08c3a806f0db438c402586da1c64004c0df00124d0c06f800901ba1c4493680f70382037c004829f08ea0bf438880dd10020db472b81e5062a110c16d8271008e00dc01282c10a1e162432887b500c31b542e1403781ba1dd49bd875b0e461cc401b87b4808f037c00480dd0e220db418a827103ca0b6416d8443088e395c23a88010eea04bc0238025052619cc1ff82b7000a048a023c75b033e00de6c7857909a50026004826301bd00261c18009006e0e7c07b81c111b6037c1b182d708ea124c0458b7503722c940238deb148629ac2c54047837215c201bc0df07060024030922101ee07045ba836d008e00dc0a040479b8a0db413684750f3e1e6c1ef84ed0bfe18143a48d8d0f661ec4369801c806f03dc0e080df07060024030922111b644646e28707006e1d24051817d27ba131c928804682fb0c7c0c482d51a41018600480f703822dd406f836d07060e7c03081418382236c1368475181e2e4460f8c03155612f41ac85bb10e230bc05b88050ea241a41dd84471b61018606f836d070609b423a80610c6a1d445cb814107861104223838106fe41a42bb8081052a02141648dd50dc6181c8e8414181be0db41c18061172e1bec00180f702d205f41d48141060e) (q (ReplayFast.packedGroup 6 0x109c7d1902109ea4cc2170c02b02da4ac443888d90ed230820bbc6e9007f00ac0a2865309260b6c24a825b0f7e0b84827851902ee17fc3d88a652146109c01f42e18056051416d8325044e00ac213816d06ae0b82192c24f0a320cc2170c4530c8a2b5c04f81f7031620ac205872c85bf146486242dba78e052a166c41b073d09c630d861718fd096e015935d028b05141e5424f8baa168a0a2c1450cf106162ea8c3682d3229c402860b1841056668c860b100a229c3fd865e81af123c06b41458fbe05140158159090217842ea8d6506ae0b3467d88b71a9905660a2814b0f720b7a0a2c3cb0cf21f7c80b80c500560d5c9c39327064a4f0c22f8645071600ac0e084850296051481b8231046630542f0887114520ea206bc28b24e503162ea850a810f238444383aa810b0104962406585c22b22015c02b071600bc043865300ca0614523406580560e2c017808706c6021416b807f022a0564138806501b241a2032c295018a02141f680650cbd03160158087071600bc1d38085018a071c1b1846d00fe04540ac82710cbe2294453903702d2035c593416996fa380c58640c5906a122c1b1846d05ae0d42032c8a5115a40dc43b8065018a035e4808b46818b208458c408783de00aa042c02b071600bc1c2856500ff124c6c1846d06c60374042920100fd021623682d706c60374065829b062e0cec1c680168057125c1c5802f08460d9c04380d70fc6108c1c5802f0196105c1ca887f0c6644642c48645018a02141cd858d02d200ac0c5824f04b603cc117903710de17a46788d0f1a9236b45b0425b9f6a38b47878129240616f47d584f322ad093e716853c818b035c21180bb010e0e5488c87c110fe19147cb838b005e032c767824f1f6a04ac441850101e60e6c2c6816903163cc411781dd206e2c1459580c516c5093e0658567049e03cc08087d30736062c2c6424f8a96048a06bc38b005e108c1b38087084615e47da80bb071600bc20b84bf16420e2480984530902027432c8655025604b407980b7049e1b22043c423071600bc32983fd010e49bc3df82cd05b5021e1fe838b005e108c32980870f7e124c238875113320b3412d8367037216341c5834b005d021e1fe838b005e108c065836907e206e42c680870fc5032e16e80ff0a4a032c05a40878af2021c095812d0202035a1c6c10107190d2e175834b07350ef632083bc87e30e2c017865307e1111e394876b272d108e1c5802f0dba124c21185d515ee47f439384c904b9064e0c981911809108e1c5802f0ca60fc41134417891648fa1fec38b005e194c5b983f1859a4f1c3df4073810a0a3403943ed8c3a18645834295870a0a52172c44705ca26521d1c45f0c3a0862046c28d011a01ca1a0c6e30dca007216fc46508450a6e1b182d708da487a0e3c61b0c3a2c4a032cb1b12022d0a017c5d5000f001c0e383ad186e00bc11f8af700ca0dbc8dc8b7a80cb30dc11d823f090e08042328b7b084a01946408d6d17961e1493c816d266e354405b834080cb30dc11f8d3d16f500be0e38007005e21141b791b907d900be1d681c7000e30dc243820108ca00bc1f684251a7a32046b682d30f0a477c5e5816d266e02dc16f402f875a071c0038c37005e354421284870c8a019469e8af7179635b41d180fb8bd2350a017c007005d019684e8af6805f11ac32982db0b95001e0e383ad005e019444e829b047629c429580fb084a1f740038487040211940b69337016e2bec54e878506830b4c16fc89508c21bfc18142799ac2477c63b4065805e071c246827900ca21ac0038889210a0fc216ac52b249e201446c8a710c16318c54f4065838e00bc13c852b01f6109416f820700c90a6e44e8a8a84f314ac69e80fa805f071c44e802e84af1784129c5e91a7d081e288816d266e031c06981d50d1e020c0f8402f805e2b92030c131046100be0e3802f0ca2109432993870b1218cc0ba84bf0b4a132403093db0b061a1c29190ef0dce39bc3c08e8680cb1c64329867b0b021fe2017c065038e095c0178115213a3eb2017c1c700ca095c1d68115213a1944017836f01ba480410380f904f21a7a103c29b0ca2045413c8645090e08cc364820704a50a6e08a8651068209e62c486330d8201862c48651099208340309396805f09e408a865104ca00bc3198589053603e429d429b8c36121c322823310221f2c14d4279822a1944132888c805f09e41c49017005e03e45b782d5178100be23082d30f0a121c322820108ca08cc4088815206e20143f2883f06ea1b242cb87c9040e43ac20b802f19f5095e0e383ad0d0a1b741fe861b022a121c12b8797097e4f6a1fec1150ca2099436e865302120ff425f93db1b350d0608a865104ca0c92032c1c706822a2c0328c20860b09640fc40658cf2123483d933f02ea0c1403243418682071a122cb29048a2e521a0c341096e045484e84a6896f045484e84b709d20452253c893164d0d062538341227e045425bcb27187a2e4c6eb8c31097e17ac60c44a78f4e19e2181c8d711be218441d83751b020c0a235c38516cd11267e6846a85bf153c422420788c615ca032c6510a221624319817500ca0e6c16f820704a10ffe0ba8d9c87fb03e457743fb8bd234e21f5c5e118fd0cc62f08a9a826717a4688402f91b23f7c631869d0f0a00bc243820105a6) (ReplayFast.packedGroup 6 0x1204322861d05eb19ec35042df8c3a1b1c540937914c10b765708a99244e16ca10bc01d15222ad42b58216834700cc568803314e22a2c54e801d15da068c5568abd0bc22bcc4ee8afb01e2089a152c4e3075900fe01f8c8f2092203c9a6403f8c3a0c9401f428f8c32138a139cbf507562fda10dc9dd18d905664ee8c98817b0d5408c40a5831620aa01fc5e9191d00ce052803f0c8a00cc10d80bd0c3a31840ac8195897e17a468741378c16346205ec033176d029601f8033054900fe60880338436046c1a58033007e18740528c41017a31c42718c76817b187425f8c77064a31aa052c21b02360d2c019803f014a016c0d192171a9502962f484bf192e068c69b405b9942326c442860a807f2e8c5ce83310ccd00ce1a584810c8a046c10d801d063a029401f845500b6313c4ce8c710baa32044d48c570806139c41585bb10de21d40ca80bd206e221c11983ab0065016e24085d5051e016c13989a905ba354202dc49308aa12043228403105616cc0c58d510b12194493885c70bd21b643b087671a620f6c261827f00b604da147c01d19a20b7c147427399ea33dc4428736807f02941a5811b003a2e745d28bbf007e0eac5e040fb8bd231aa052c34d0696046c10d835901f6175413984bf014909ce24986530ca21efc13987b10e4e132410640a59a8618743228d6d014a357207dc0f1097e175407d40a585ea02921acc61d0c8a007416f865f097e33242b68cd486a327745e7434d843612fc17e434b8236086c5ee8b93069230843058805114e0e621a4c4bf0d490cee4d48c3686630f7c4374325890e03e42b687968437086c0a543198ab64122147c3ab19a9086e1e5811b0cf21f7c17285e11ab2120435e81a3194a11542408fe10316086c1a98099051e20c42018cfa843712040d18ca508aa187441284a10ace15b44388d3f100a026c10d80b706ce049a172c01d05c3178466c42df88aa187445288a7115a40dc40288771fc208649ca818b028e100495b403f89022294456903710ee3f842738de1031600fa16ec4110b650b6e1d58c2082af2e4c41188e702ae30c2166c5e117f10b061e48bea85770aec62e8e2318850aee30583a31a2a055c65c42a584762eda149c40b196909d600e8bfc807f00fc147898084a31db468942178c3a2ad455880bf048e4de434d41df8a3e225a0c3c2d303fe061a0a2c2470c16334206bc24709cd00fe1498ba2803b007406b861d0c2e186401f814503be1e9c05d8a57047e2a120efc01d01ae00fc0ef8217038e08fc1e742178ca64b2446d41df8c2e18741e0823f161505161c28b070f4e2d9201fc01d01ae1854827861d0c36051401f81df25922f3a0efc0d70c2a413c30e8bb6807f405c01f8698828b007406b8615209e125408dc24102a5035e00e811b028a35f40a281df070a035c59341df828a046c00e86530669051606b814503be1e9c28c8c2c83bf046c00e80d702a72e4c1238c10812f05c404b81fa8237046c06b87f08237007406b842507160514993811b000d051606b8a8a8237169c2e98c2d208e026c2cf40d7803a08ec11f82410236035c58181df0f4e04545a940d7803a090406b87a702360b7c3d3871481af007406b811b803a08fc08d8fad0f4e085c84e83e282371234212907b028a054c0b6811b2499054e0a2815307164c9c0038425003a08ec5e281752546174c2cf41538716051499385cd000d05160a9927902da493405b8145249e123483d835304a22a74230878f11be20ec180838b05a64f1c1ac4251828a2bea0a9c01d047629c20a2c01d048208fc01f814526ba2d5a0a2c01d007e035e11d8241176d00fe1c5848d0f7212c40179003227d00761c5802f01ae00ac01f84e1172600ac01f801d07fe035c0c240a58ada197a00ec0a502a6051400e849501ae00fc32987bf0c3a00ac270842706ce30149c1840b10e23fcc40288d92676191a052c153003a00ac01f80d702ea2f7c5ec825107fe0292128c64308aa18748108bd3014a384415d858910ea1cec8ed888710922f5a0a9c02b007e054c0a240a58baa2f6a00ec0d7005600749938c10803b089c015803f014a035c00e8c1082ef235c47090370fa205da0f4c80501fd05de11880ffa06e1e14100823304aa04c206bc02b007e0514270932702ea109c04c80d702a602540bb8481173e03fc0fb818b03d23f8207fc251058221ba04ac367084e0df41458e451b92025400b80ff05ba0fa20bbc64502ee0b0c0fb818b04b609d446b9037046212142ea8ce684eb225425f8d1884b7175469441778baa317a0a9c367084e05d43a88b970aea0f146cf831908820e041bf827502a60d34175875c81af00ac0a28099084e00fc2708175014a035c0fb818b02ee12045cf8fe1206e21bc0e58251979e4e0c682417780560514993803f09c202940bb86530f7e162432281750d46197c12891db0ff909463a9874b0ca222f20bbc645114a40dc7f08231090a33aa0a2c02b028a00fc32981770f7e00741134177807e0944015401d803a05dc38c4251a2a60a920bbc3650b12194400e86fb0006094200ec42702ea11942238177003a367c1df91c904ea0e040a98700803b0d9424987530e96054c00e83491fce1be4146909e82ef0b943a58318828b00fc01580a5044d00fe015814502ee096c16d8495007e194c3df82e1059a))))) (q (q (q (ReplayFast.packedGroup 6 0x38e11d861d0c8a197c4538805074643ac0a380b703e2038c091419f806603143af82fc82a7054c54541698f723efa0a9c27508b200cc062875f1f7e10a404c87b9079e30f43a0887911ba214c0638c0513520612099d3d701e903161e580c5270d02960528bf2820f0c140fd40c5806610a401980c5213a007412b826b0e321c7404d81f90bc235a466c92390e8217548008d65080e06bc99840c580660b9406286790bc204a45e282530852026c11d84992546041c0d78147090a1f9c67e4129806610a43ee8032820f08ec32281fb03f2051c0c591eb0745032e3a18d68818f101c1bb819e814b2e2460d8c170b3e397a02bc13b037d00ce02b8c6100ae2b4402b80cb0066007432980a50f12041c37f81330252031c38e875703e904a6094901c8267015c05281070586026c44a88df10d2235c42c86ff00660074862816f22ca07cc05b84dd110233946058cbb209a346a052c057006602941338133018e17f2099c05704ce04ca094c16f22ca034c37a410780ae032c68c40a580ae088c12d408f8dfe34b202bc153011e041c1208057014a04a424082410d61029604780570149054e047805701962a5a094c3ab1531029600e8a90811f041c02b80cb006600741338129011e029413889dd07d502960478619003a466c120864502a621d4443865f0ade093c052821a82a7054c047c01d233612041208c510bc2072c62590371fc2062c04785d5189904a662389dd18e5029604d816f254607cc20080a4820f015c5ee40c782de023c8b284c5018e1a3a02bc283020e186402b80cb003a04a455e41538902090490641298902090432282f4820f015c5454083835e412a02bc2830066007413381530c8a09042408057025222549e8810709de235c1a98567206e08cc0798083025504a6229824108224e5443a88870756358202bc2410c8a015c67040838252020c15a4057820e015c277815f02d60eb42b387651ee9054e019828302d20754152889511ba214c04c8153011e0acc3a0828103e616ac60042b384ce0074019816902a6023c38e8283054a1bfc06586530e7e07d638c87bf203d023e0b78589044a45940fa81f30876031c041808e854b099c61e41d5806600740a9809903e605bc16641538506099c00e803302d2032c32981a9035a07549b081528507032c00e826718420a0c57389dd15690a0e0b480cb006609c400e80cb04ce308414185e113ba353a141c5e1199909c60b791650082031c37a868f064d099e01980cb2622136a128c4fd026d05a622980cb00660074062816f02d2088c2ea8af722ca02dc12886450482041c66e84111056062c193912c84a330e4895889511be21a44408c26820f12041208106845311fc5f641698196007411185d502d230720abc15702de459426e851503a9088e01993110189065630c82a519ad05a62a98d5282a71c7438c8c3d0f7e30c439f940a826f11f49124107912a1bfc46b88b1206e10041db40f18eae20da065c0330c760074078816f0196194427b8a071b1212fc2c48229231e10e42c887b48197032c11340f1a70e032e019854d029600cc191843d089e4ac40af80e126b6036c2a6863b01e2041c3228481019609c409b80f30eca08cc3cb90370ace21bc2508353018604b404192f30219032e191843d089e4ac40af80e126b6036c2a684810c8a032c30d813701e61d941198811206e2364437878d0cce32943a283ac8197120432280cb056604dc0798233206e21bc3338cac826f481409b80170ace020c88583530245032e0658765002e04dc041856702460d4c1598828820f00cc2a6935b044603c4958815f01c2036c08382c1187a00746188bfd0e8a208c6ef41078eca041c0a98c1881e300cc2a6935b0482088c191844f2562057c0a380e101b600740b48765058206540788c3117fa1d14208805c832b090461e41698482041c2cf81538bbe30c209bd20505060492078c01d0d221e32032c5d5197d00ce0a980f10c3a07fc032803301e600743f78169032a1ff43cb865f0fa610cc24288a5114e222c4028251057604dc62c8c530a3e158c4d4884b0b62317a0cac0650fde054c078801d198634740ca856d1a1e17840d1c4bf1a45065630e865f114e201471181951a4505a60328c1082a703c40a2c23b02a503c65db806582d2019412380f10c8a00cc0798481046640dc4378145003a4834548416981e20514032861d048e191401980f3090208cc81b886f22762044402902922d61154250894d03fe007499d82e905e610040a3810502d20e3c3f281a316aa381a0b4d0250f850516032803301e205a4123864501e61204119903710de204430e894d003a05149068c470ad6312210bcc710ad631da0a2c805048e120400e920d028905a612384810c8a03cc119903710de05a20d1c6111c7905a61238481241a091c00e835905c103c603280f118522f74123816905b5055e0d382e281e3019407882c101e209d41a4815681e3091c30e801d17fa085c4388875100a23644438e230346309483885d5185603c46134217803a2ff406b8c050baa0cec33c41a38c86197c2b68c31097e3062032c11b1726191401980f3090208cc81b886f003a48345d240338066425c0d1821704ce1fbc533861d0cbe229c4028064842f068c0199097003a29c416f848105ba425c16f8645042e) (ReplayFast.packedGroup 6 0x11d40f28493033e09ec02e87fd011232bc03284852166194402a860f0a3a1e5a044c11b008608ec30e8645000e00cc1b182d703ca01743fe865f114e219c40284750aae02dc10d877480bb00cc003827b007e0d8c0cf80430236026c02cc48101fe0a4c02e40438066001c7c28033000e0164021816117e1010e02c8033000e0d8c08d82470112010c166846d010e02849c188711c0630f2050c5e11801010e08d824700b200cc00382d706c6079413d819f04e6010c5f7408980b200cc003803f0236124c0508089048e2fbc25f9383221209ca050c0331352021c2ea8bfa810f0d8c0e140599822046c30e8653048e10442f080870f7e061402c8c33068a300202cc0870ca61efc0c2803f023612fc02c4087823600cc00382d706c6079413d8059848e30a460280d705b5001e04383ad0142121c08d823b007e026c019800706de1234061934b20f6031c02c86450476187411987971022159c4028c670259031e0ca8cd2800f00cc1b6800680b303e466a4007810e17540038cc3010e0eb405085d5000e121c322811b047600fc04d8033018e334406e8579024e03cc02c8233206e1c5c6704059807e15e401980dd0142021c1d680d10e2220040f28d8f20364dec22180590e561ed2068c0c7097e3342063c11b047607c2050c0870baa001c5fe40878236051401f809b0066021c068836f08ce031c24680c3269612b4200814b0c8a08ec22d8d6119ee352c3c2874106ee02846bf92dd0655052e11d9049051e20448408d5681a30514043803f00660db408d85e1013603fc69184bf0236026c07f8487047618740684087807e051408d823b0066052c1b780c32696328465680871935052e01f81450236026c0a5836d0065052e64980ff890203fa0a2c03302960512061c36f01ba030a0a2cc11028a2fac01f803306da046c30e847f241a21c44029207028e21d4443841123ce02dc2f0809b0066057409192010186197c0ea82db077a309426281f30b1218d434780b1250107560ea8c1318163024043c08720e1075623f81f51c9630ac1d58c2282bb159c3d0812d01ba308207fc41100b900fe2f4803f02ba00cc7c280fe83971e8c2e340ff9832072c68786450b3e046c30e81c108aa12046a485e10e2e05dc81b8fdf1fc21dfc07f906d0251072e60c8d0f023600cc1b184810822026402e415d8bd200fc60c86450066167c16b83630236187413d819f03ca26c432f88ad10ee4d2c0d281291a1d0566322848103a900fe352811b0bd200cc0ae814b045e08ec1c58159045206940e5803f1a21072e243845b0c8a27740e580f907f5057601982630bd20574117c5d5000e33220aec5e9192e343c35284870236178422d80330c8a08ec2f4861d0e7210442ea88751056072c443818b01f2197c69a86511a6605744d841e983d221c201fc03f1a0d08a62f082291a1217544d48d0a845327742ea8d41135235120acc159191d089e3d185908447330c9c18cb4843734643598d1c830b3f4c0c24217914e23648388d2c828b051408d41f5915a21dc45388d920e208a490641458412051206bd10901ad075e90690512699075620881cb848240c20e1c41b03ad046e019811b02971234855411b8066070c85a814b038600cc06c87c50c2a40b485a9221050e153c04c811b039607d4240821704360a3c6b08d5903aa1d142b388b51bbd086e6508cad194a4a641d542179936355c6a68d4b097644c20fac3ad19a207c61478cd48397070c01980d908e608840a387c50c2a48842a7811b17fa25b461e41c3976e070c5c981cb06a1075630d8785090219141008451129a20a432f8321114e22b43f288d910ee36a41c8939483972e4c0e1811b006611d40e58619177e0374388877503a9072e01981cb03ab2e8c2408bc10d7a41220e5c4810c8a11441b182d703ca10441c183e08387046c5c981cb177e070c5d28161006502266c1808883972e94019807f005d070e1d6828f1781046e019811b216a052c08d8033216a090433c411b82362eda0cfc3630926038c6c181c30eca1bec38683d30006415a0b4cfad094d028e75680a2808f120402341558c424bb209bc451026d01ce0808072825308e489d40fb872a2d7a071c0d50535031e2338154805f0e2c01740078716001a062c4930679017622a883080b7114402e403381c6191406280c700b600cc3af80fb02d200740948c4f10f2238444382170cbd04a6094805b190905a630e86191735054e01980c50c66016c2ea815281f7031425f805b01f5054e12f8c8081c7016c5ee40c780b6031c11d8bdc818f016c01980c50ebe2e7202dc033018a1d7c0a98645018e08ec02d80e302d2117c30e867b0cbe493c45388d905aa1e3c5734169818a18d402d81690065038e06284bf01c505a612f822680b705a40a980c70476191402d860b10fa09e202dc03302a6031407180c70136007425f8169047618743228d4b19a2355c43c88d711c240dc3e88887209243ac32f805b016e159c1b4812c82d305a401940c7818e00cc062875f14e1031e0cf80c501c600cc3af801d01362e949a688dd10a60adc3a084611352260421480c6833f00cc062875f179e0314019875f0c6a097c15b40e381c617a456e40e38066054c3228371085202640cf861d0476038c2b3812d025602dc07990eb100640dc117818b03f1)) (q (ReplayFast.packedGroup 6 0x4d4c3d180eb8e3a1c6455f924f202a1ddc07a40c78c6200fc57b91a500ba080c0b5821f21fa0a82046c03f15ee017401986310c9a022430881af035a0dcc16781eb094a1bcc1648439053a1ed2044c0cf006600fc57b864d0c6219a4044805d03e607e40b5816f01d6148421c843d028a02349a98017018e183405a40eb807e2bdc01981f302de05ac067864d01120174101821f01d602ac82586af092605169c68373024f1c7438c8abf249e3fda08dc57f234903861a98e4d2719033e0158032810b05bc6c49361010a03840f99223019e1a3a08ac7a50ede3b5a07fc54b0a89018e8d580eb01561aba02ec05d08e6423c03140c78ca2072a044c15f035207ca031c05d097200fc57b85510d26110404481090511017602e82d7006600fc57b864d0c62018c81691a508e600fc57b81ad0036080c24980c70d5d02360d684e50119031e3b78d970afd0176019803f15ee18c40638473094a051c031801b003246941f7902d044a15fc6cb822b0ede100407f8329157a2bec02e8af281ff2ac45698acd02aa2b02063c03308e618c481682252746202a02dc45104a100fe01f935f0b9e031a01fcabd007e4d04019403f807e00cc015864f00b642d407f8a8b0e824cc4826885b0bb223641dc924f224d03fe019802b15f503e631289a4807f2a2c019936d15a21924228803f082203e4112805a81f310f421d848108424ca407c8353206e22ba07cc48f051610841fa83f703161e8c83a823481e3001c64140d7800e35ba068cf9b1c9e0f62050c007187500fe050935f007e2af2050c5cf007e0284063c0070f4e2bc2050c007157501960038cde80bb44c446e88530e8a247c22e906b074a0d4c1308899158901662e78c30807f2a2c019864f00b200fc02d90b5092a4e3424087890ee6493c2ec83b880b7173c579405980664d045684055800e340a01fc03f15f5010e0038caa807f00cc1c5802b8f6e00aa019c00715f100be1bb8407265d00ae84993110d864c8c355863d0406193c956937b20361d6c0c6911d141e4dd200ecd2b000f0074015802f0ca6049c0038335007d00ae01580070066010c1208249162d010e0158007006600bc5f8823f167100ae019802f1562090453c401d8086007408a802a808700cc02180331579010e2f68007167d00ce0198043005e015400385a880ab00bc0219097006700cc0218059005e35f423b863d094a05bc338802f0e29010e2f680c7000e010c2ea8055164e1044228803f000e00cc3228739090205644158871031620142f0805d00b603e459a8b7b1622187490381470531016e0038b090c3a479c05b805a80bb001c5bb405b8bd200fc003926316b619448e285790ed61d9c050817c80ab031c02c8032808700bc063800716ad00ce2f6802f0066016c0218169205a00fc6be40438066010c02a902d007d010e02a804300b601742ea8033007e037422e861b005e194c3a0934d134a075c20888dd11c611ec217885310ee0e84251826106a60c543df870f0e120974591405d807e00bc0328b0280b7001c02ac1ef0065010e0198115170100ce01786530066015402180d1007e017446d85e901b64ac43a0934d0822167c0a3857900b60d4c04e812c81a300cc3458054808700bc021405581fe00fc06b861b00aa017426b896c80bb00cc0178b5680ab00cc0178055005e0174019803f01ae01944ee80f080cb397c5a885e9097e2d2a02ec03314be293c4ee8a4480ab0154581402f805e049c003803f023601fc15e85ed005e049c01f811b01ba03441b4920108ce123416b844d06ea0c4413083170df64d0c84e8007038e052c22d814500ba01943a084070331052e5898b01080e11740a54145824e001c01f909d02364d0c0a2414b8e820662068c48d01a21ca4137411b824e00bc1b4934b024e001c0a585ed0235052e093803f213a001c0b48127007e427400385ed028b2e045888e5f0bd20f445bb41278bda031a07fc03314b9031e0638a5c81a30b5c1b084672132480419c40c783de00ca017c5ed018e034401780070efa2c42068c5d5108a00cc14a802f04ca194457b40c78bda00bc063803f04ca19440039254818f082432991410412031c5568ae515160a3c57640c7805e1ee4329829f02a64504063402f8bda00bc07f80d114b900be0688b35024e03440178b3f164e05a49a688d7206e0a5a093cb8101a3034408ac00703dd035e0198b8081a3034409380ff00661a2a068c033028a034406b81151622427452e41458066046e00e8b3e81af03c406b811a824f00cc0b4411b80662cd207fd09d007d03c60198b2681af00cc5b790491c6a2e02068c03324a5031e17c815a81872bcc2ae8ac481431c2c382820c81131a3c9a38016810f173c5bb406584762e1202ec05d1122091202ec23f048901669ad803e80ab2bf44ee8b1280872d641208b28807f125c003c033000e3e140218645023608ec019800706c6187402a8059007e11b403f87fd0cbe059c453403f80aa017402c8043023600fc69685e10346191411d861d0ffa197c45388ad11b221dc838822280bb0164003803300aa010c08d823b007e194c04387bf00ba12fc078405d998608ec30e86450ffa085c32f40598066001c02e8161023600fc04d80430066001c1b1805880bb00cc0e7800680ab046c021823b0066001c16b83630c3a) (q (ReplayFast.packedGroup 6 0x4a42008061006603140e7ceff15ed031624082310316164c012862908c6169c8ec923114ba05dc0ba8fdf03ee1cec6cf82a322210186314846300661eec56889a5004a01841a981d5102221c460a8129158a100420a837d14ba0fe457b8649018a4e340e7927502ea2bca0eac06106a600cc31487bb15a226940128463100a2364196878f0bea0bdc5798a9d076a02bc57b84011ae619240464061806618a43dd8ad1134a1204231890d15521284579886f10e20ed481b880515ee25546b9864900c1073e72f802500661eec5688db90902417c0a38401081649d456241cb9bfa13ec2828ff4838f18a42c986070c7e16940bb930a838712046b84107821e041a0d1c14702a9068622f883d060106761b28371155906664268c20832f2e744198bbe831b17cc94e40d5882a0072025c46d089a2ccc02580d50319065605080c7047200720c6c43b1b75056e22b92e8828b010c824815c8227145c8a240658ec24efa012cbfd00562e94012823919862af4032815b23b900960128145031900362c4862f0c9a0de400681130c261bc4005820d03424dd436a831a831b2af40128cc30056063459f819519b600ac5d284551ae5065659f8ba500ca3bfc66c81831d2906360128cc300562e9410080650076193477f866b19b219b43348cd119aa15f4317864b199233841a780b7032a0eec2ca8865103233543258025198612040c6419599aa192c0128cc30902200c81b818da09208cc64380f3118500960ad8025157a019420f864f004646bc3358ce10c561c649cd84b319b10096032903d1579001e00380248013001c0044135800e04d20c2c007167905f600390a482d3001c6774167800e35aa0b0c0071a19057e0038b7e82bb001c6af4159800e35520a9c0071acd052e0038d468213001c663402b800e337c970800719be4d046618ce10902193c0158b3f0296105482f8cd902a62af2015c00719be4d04327802b028a0564084414b800e337c318815d19b619340a5866882bb001c0af8b3f19be00fc0ae864f005605667a2815882bf001c66f823d2682330a0aec00719be052c5fe415b800e1eec66f414b8f760512084c0070212337a0a2c00719be052c0a2802b000e051455e8cdf029618c43e28ce10c9e05649b0854d0eb202dc66883072736159c31288df263633520acc00719c2337c31887c5189e336433e88df10d205642e78cda82b3001c670862119be469497f856719aa33449cd92e2828b052c55e8cc3167e08f40a280070f6e337a0a5c0071986337c5d284550472056466c814b167e10546b9939519b621c41da87b719c1052e003815919b2330c5d28239157a337c01d87b71352052c6704159800e330c5d28239157a120466f87b719c2052c5d28cc320be36e46eb8401028e2cfc107803a828b001c66f864f0902338431887c5189e054c66c905f06ba2aa4200840b11ae0d4c1aa8cb5206e321c0a280c482a7001c66f86310f8a33840ac8cb502b62cfc20a8153061d056e9b0816f0eb2137408e81f282b3001c66f86310f8a338422b8c1502a721c446c92ff060d052e0038cc30902337c65a82230b0a102c4388cdb20be0ed466c41458c963352093c5dd15ed046e08d8243046e304208dcbb7047a2e4a084c631209e0002082c64d065d03d6096812506ce0012075c4551e22268a068c19d206e216406840c7800e2f32044c239063100ee044803b018e35b42088bcb20e2238c43b8129186d031e003803b018e35bc063803b0c9e173c6b48759019f15f42ec8d48818f022406380cf000e104483888e310ee04a461d40cf8822031c83888e310ee04a42e78c310c56462c2be85d91831031e0038bcd015702ac2e78bc48157257c2be809f8bb22eea044ccdb000e022466f408d847212043148455025220ac0f4886e8113193c04487590afa176466440898b9e3362034c57d2315018e6188239178900ee00392e1001100060318001007e2bdc03493610076281c37a4069807e2bdc019864d011a00cc01f8af70c62046c031c09f000101360268bf90e7e2ffa000c03f15ee00cc000864d010a0234216405d835e1fa43b7830c800300cc044803f15ee193419786310212124c101800100c606b484f92810b1e16e43da8727068101363a087ec800300cc044805d020a00fc57b864d065e46047e780cf0c6219a4084831d234a031c38e871909e2080c0e08abf249e03ac07a90151dca1e8c0f590191ed61ae402680010faa042c89b820b09be3fb48068069213e16d2044c03f15ee00cc044864d065e0214046c3b90bca2bca044c033007e2bdc31891a50afe00cc318803f15ee46943268089019e01740638063011a0abc0f584a5057e10e421e8347271a049a046c03f15ee022403181af0066193431891a5019e143402e866903f605ac347808d0a4210f405a852723fe1b94106408d8e32080c10f90fd01564a04150858f0f52065c1a04063806618c401f8af7234a1434067805d0c9a19a438c85c50b9218342c787a30f4a1dbc031852127be0d02044c033011200fc57b86310235018e01f8af70c9a01740f9816b0406087c0314089819e00cc01f8af70c9a18c48d2805d0112031c0468fcf03d603d638e8719157e493c94640c782de162428185070b85023601f8af700ba00cc31880cf0c9a19a404481af011a124c3de80c703f6) (ReplayFast.packedGroup 6 0x5120d5c429275d041e3a18bc681971d04065409b82ea026c083812a834f10741b48e61265212d20c8c19109a1066e75881e31e4d0646022922c831b090c075414188fe0b4c0a0839c82fb11b418a819b062105ee1b6907e82eb026c2be812c8127024c28084ff09e63b72049c0930a0a13ec804416d971608f45d741598c0206ea051cead014607740e48eb8829f01646b24131890245ac10c80b7028e2304092412780b2350a067c6032435032639091a4816b0b6406480b50a4e1c92062c0230f0a0024038933702da153c05b818501e20b4c44a84610605027e11b80c5024e033c04f8001047a08dc20f8bb726d6349a093c237019e08f404f8ed1176e007469386312629033e04f823d046e01c40678bb7003a349c2378521016e1edc11e8001003a08dc5db907d18c218c4696808f112a237c43481270ace14d2093d1a50039033e11b87bb018b031c3d385e702a5027e000823d046e03142e8809e818b1e9c0638bb7083e0cda04fc1531a464d045e24097829e08dc9154071800200360ac80710afa0032038c15900e2257c6a6400d801a04d42f78d3080e300342f38134801b0564038802526be025c7b4809f018a355c04b8d1919ea11f40ac8071004a4d7c006840b20be3532062d2e102b1027e03880250836025c0008d1906ae354402c8099208d025e0ac8071269e0092038c0711841021601d820900c901c61c5809700e208e4000808500ca3542042c097071601c424a8f6902b2000431891a50afa34c404c80850bca353204bc1591a32021e99c800080e300940ac8451000201c45df863120fa31c420880651aa2193404386691842352c325882b0316025c1408cf4812f1ce4100841102fa1d0406f4071804a01c4043c481184101c60ac8e4b25c2355a006cd1919ea2efc03880251ed211f4725817d08fa392c6ab81591842204c0068d5080e333d468c840b08fa2efc0ac8f69010e01c488c8c211aae20b42c2873b277a2bda038cd1900e2454c698408788160564315847d08aa021c0388e111a6221bc2be91a5206e30844808d50810f05d41c581590c5611540e091191e8a30840e38d5680e3102c22a8e1110e205f40ac83b50bb23542032c5dd00ca01c409a935b01562c9a032c0cf0142033c02c862b00ca4c442a690070f4e4d846148c3d231630845ee8025016e159c0ef406580b2169c01d8427013d016603285d900b101c62ee8b1080b301642ee808680b301642e78d3e80b301640e08127018a08e42d3803b0c9e19242be809b065e4ab48c586050c2a16140388097031607cc0fc8147083636e4682409788aa08e4240882b046210044088dd103f501c667d8d4d1ad2106c8ef81f9012e31f40d581a722e201c2093c5cf18620824067c5dd018b031497080ab818a02ac5e78631019e462a055c0c5024e02aa04fc1752546027a093c0c50c6203840128411024e04c40ab898123161d8c753857d088904c683e802502621c6438e85cf0e8210446a68c7d247222848008421130104c63189356824f18c49ab813481c34d7c05d8134818b192410080c702be002406b878508ae030c827927909c218540ac815304ee147c0ae40c3801212543df802500c201962e7815280c3002406b8457090208042a6900702de4d840ac81850e3203c47a380b7112a20bc46f843507261afa01fc64f25fd008e00480d680032a2c0198001018a019452e803300020184061802315f60384316862b15ca00fc579402380460002070c0c3267a00ca061c0010f7600ca01fcfef1b662a72000c03f15ee2b44240806514ba01841c58033000229c48a18e4b15f61edc7e9800d018500fe019864f15a212040328a5d00c200fc53891431c962bec31792de80cb049c01980e115a20194062d34114e101960988ac5031e12140708ad1018a2bec0308033046e18a403282ec826300cc0708ad10f763f4a070c033018a2bec030823d081e04c456282f115e61dbc1d7818b01c104c6030840f047a031457d8129831e03863a0817a818b4b840194023804600ca030c02502620094019806114ba4d3c9af8ad114e20314019802500c229749a78ad101c2193c31787b708e20d6c3cf87510e9e0bec5568af3158a173c2058af70cca159c0948a9d05522bb2094c0330f6e193c14f870715ca08340bc8aec80c3038439d802500660184538934108de2b4420a812902f62bec3a885e715e505ee22b830f105606344384129882a1204019818b031e06445628af70ede0bec1d78afb20be2bca030c12701c2009401985e715e61d4477f806115f503160628afa81c30094070817b15a10386019802503862bec24a812901c1070e31793ac81c31204012803308ae0314538935f14ba10546b9905f01c22bda0bdc033269e297432787bb0bce3d145794131806604c456887bb1da104c60198495025304a452e935f228504a611e8a8a81c305ec57940c58902118c07080c5094221c4402886f206e18a4486812915ee19248ec81c304622aa4098412988c612844388033076a2aa457940e18902392a062c62908c60094062880511b20cb43e48fdf0f1e02dc17b81470e761bec4728a9c818b0094240849500c208244088871018a04a45798401039e08c4119818b01e607549188db9028e49d407041d59fa6130456241cf8c962bb2062c0610066031432481ce818b)))) (q (q (ReplayFast.packedGroup 6 0x89c0d292fd05d620ac080811701824b6a042c59f0c5200046358c1900122694664407f88320872032d07d0f4e03840328cf108ae4ea460a8c6520aa34ba032c065090218c40b287a701c24ecc82f8d3b0366124414886ba80cb10540704061814604d202acc0d046e2eca025c6ef1b52012611c8a728067134492d84ce8047008c1f3804900960ab4019404b8ca201b42248143036900ce15380550926012c02483e700da06d46c18143040a007c85d90bd236a008c32882a7055e092c19f90f7212a1704049851b006604b407783b91cf203ea019c493089a415c238859f00660ee438c8135249e03da025c0490046194402582a707ce123452d806d217a06d4102805504960cfc25487b2809701241f3842a8093008c32882af07ce01b413f818b080207b402482a70852109c02585c121ee092c02a405995822b345698a67250e2ac202ac12b0001012e049851b0b3e194402591a5234e4ab40ac8631014a170c3b0805519c634245d6855d196d015682c8481093e20ac437864b10b20844676404b82d2058443981088093194413f90bf1f9a112421484271bf6024c0ac81610212167c4398168804742a415782ad0a36008c1f3827f031610046a18cf10ec6084442f881719e2350c2cf89011831010e249930e80470abc1568092803b032c012400d80d61fdc36d400b8afa026a004c0e30926360c3b282d706da0d1c0cf807f08da02d414682690095001e00380230001001e004805900aa0284005800702be10143048153001a08dc00080c7213a11a431b84a500e2051c43d400d8f0a002400680f108b2016402a800702be02840c7840506ee00741958048803b1e14004800d01e2116402c8055000e057c050800b080a0ddc021819d09160074024c00702be028400488030362031c005800d01e2235c44a8071213a000200ec485040221841688e50801b016402a800702be02840c7848500121014000815d0046192c04b80c2801700040118009003a016402a800702be1014050823d02510026003815f0012002c00e823d0141002e003815f004a00040048095014100260128009113a0002004c025001a059c0008023003a115c02c8055000e057c204847d0f0a002403080c703fe18a43df93a9182a41bc41691e702a621c437d873b016e1624402926d0f9203c40c2814705ee0bbc31987e509920dd400580491f2d018602c8055000e057c00e840908fa0004011806101b2282c82f815280c300040508023003a115c004800702be016402a93a9182a0b140a988710be64bd446c81851d19003605e80078002001c0558065004a016402a80a1090a008c24a800d018e0654725400d801212543df8065004a02240508023000e100402c8055050e018407881531142055426b800c80cb016402a80650142121401180070802109400e808520be14640ca4085800e109400e838b014205743258023080207040a9808d09c2031a032c00700b201540b38085084a007403280a0810b059c0038085015710a400e40898086001c055805900aa008c00384010e8210a400e80a1040202bc078815d0112030e0a280c6815f120c06f839c8157109c01240078156000400383670085001e02c8055015e007423e80010156001c05082010186031c23780bb0189030e00080ab015e0db4078805900aa0074205823905520572032c40b0a860192057c1cf0157035400080090156007402c80550f7e2b52055c0230156031c31480c3004a035400e845700b2015423e819501a2305483791e710e20bdc05780f081a3035400e805908160152055c0c3004a002406a801d03820824103816701560282061c0d5003a008c22b878500b2015423e83770806035c063814501e2030c46b88dd11c6214c43b8137073a010c24980a104022184168889f01a21cec3a281671b12054a0a2c02300b2015406c900708e608840d1815281af007401182090c5202840ca89a481ab016402a848d25b24cd406b80c7000241ec0128377080e36d40a381aa8187008c44a9131001a15340a940598002016405040bd8bba057a02cc02301aa031c0618059017a12240bd80f1034e010c243823702be05140128007095a10ec1fc818702ce01c42e78153097e17640a54145913602f206ac309017b002402c801d0f7e028411e82390156075204ac237013e427406340598002016404a814502bd025605e80c7012a028402c80250186008c004801d0f7e104403082aa817b008c0508095003a120402c8e4b0049025602c80250002008c0618489000e4cd406380a1034e071c838405980b2000400480d480b3000401180c302be0e7c063862901420d5c0b3864903760074240845706fa0e2c02c859302ee3f7c39d80950fe6010c07880bd02b906ee1be80230012030c0d384650392057c1cf80a10376031a0a2c0230186009400380a103ae122499a81a7018e0f740a2880283af028401180250012007420781de8187030c20e801c818700040508009092a075c0f2815f0f7e3f4c0b380c3007507960508023001210040efc457092a4ec41d8816683af028401184570012125420d87bf02be35cc0ea40d581ae072400e84570f7e035405093b103ab3f4c0b341c98392009433a81cf86e200020e4c48901ae0e2c6e980c708d2107425680070001071e46b8145a06e05120ddc5971022) (ReplayFast.packedGroup 6 0x6404c8083005e057401b84910c9e1084052804d0072031c05e404d8132001c2be80a706160392017c0070c9e00ec17f8007026a006401d8157085900660038135003200bc2be811f1f9e4d843e34039a22a419c3da402f80324634003401986a60db400c8401000e00bc01c857d026a469430a862f0166017c038804d02b611f49e9405f826a00640178039000e15f48d2862f01660db430a864d014e04dc69681170f1e237c4348071176e318405f80711a4647cc68e404d824e321201cc00725c2001c017864d0032100409a813706da0d4c01c91a7234a1854059871901320afc21380bd00be1c743e3854503e604940c58fd701e604e43da847b018601343ab849d02b621bc06b9037047208b206bc107174d030e80880d7202902ce00391a50c2a10041b6835302ba06640cb80c3021e128c4378871206e201404c81308073001c0178019080204d409b836d06a6048438c82bf084e11e402f803902ba06640cb80c30902126c4378871206e201407a8147016607ca07ac3bb00e102ce0c582310c9605e201cc039017a03d405981ad09d619fc18f8191099902ce32681f30b8e01dc3e38eff0b420454059815e81eb16242db87c703e502f605e80df01b23b7a061c36d02d100be00c8135026e0d9c213802e817b3b8c071900a80df257c003405ba316001a02bc3e5000d0066003813506da026402d80c30afa40940fc8057027604bc04481bf0d4e07f400c8067017a15a202bc1f9014a01bc02b40c380b604d404c800706da07e4052813b037e006406180f5231a47a2061c1350132016c1b3811f014a04dc3e3904726c200be01d8d27182234746758c93005e009202dc00725c204d404c8007014a016c77f80c18cda15f43e3405b826a0d9c04c805b06da1c6401c800703f202940b581ad0c9a04dc0bb862b208e029c06081730b12184c23c8449016604549d380c309d60b2c33f827c82ef04d41b38099000e07e40d680a502ee1f1c09a83670132001c326857d02b211242e1817ba5a214241654177814a45fc3e3857d0ef61b9402283e482d7001c010816f02d615f4267405b814a051c0fc81a9035a0db41a981770a3205bc1e6939b02ba4cc400e805a82f301c46b086ff18ed05de00380a5028e07e40c592e102cf0db41a9815d0332065c0878167090212844378871206e201473e823082db001c318806882d305740b3c1990472065a072c1f9014a04ec072406580ca31f20b0c08702a1057e34084c90a51057609b836d011f31840478070821f11542298b9c8157037c7624053963e05b201ac10f0155003e0298213093e21c443781ff0f0a41bc41682550d3a1cf401a8437001e22ec1bd858710c2212c37582ef0a5a1c0a0a9c2051d0905460038135007e00020a7cf330785052e916917510c505161578144827f02b409f414585721c6a0a1c42105164e241eb86cd0d960b1a09fc5410a51042e082800681e3042c45980f0822701c46188b930332196c0894137a672001a094cec303a23d42093cc3d179e120411c8f908233268c1218a8e822f118c2308b9c822705440d041098f6e4db2080c64f000d03ee3158f1881f300fc003407b89e201ea078c4f10dc100ae2f2802a81d7176c01540e389f600aa06fc4f900550366282802a81af13fc015406584860192068c24301a103560e1800681a3102410a40cb97961f246b640c78d4e01da00dc01b02fd031601590f50395007e045801f0301030e8e285890d2902f62be8159234605ac26a40b5a2fa4692057c62d000d02ae12c81bc814b07ec0de8134814304fc0a181f300c1026e4bf85290162048a00fc01f0036043204bc14f1a450256317800681271364015408d8226135406d812c8113146c049802a810f17bc015c02b1a1e0216043800680ff3bfc003407d8f76001a015c00100560176970800680570174015859f1a92325c60c81191a6d019620a80ea80bb00ac2cf800706a6019464b8d4908fe0d5422b8c6b20fa01745dd4065811a0d4c015859f000e159c2bd8c9700e234dc1aa864f18d601943db862f08ea01f43cf8cf118321c343838179041a049c6a1911910260092032c00720fa2eec22a802b192e11fc2cf8d4900bb021403f826d0abe33c2015c59f000e3064249802b00ba0d0c56e857b1a92019403880f9004901760008d37177600ac003805d0af6022405f80708113001c015857b17760224313807081132eec60c864b0b3e01748758803206e254c079880910d2001c015857b0112159c249864f1a9201c43db862f06b6076c28f85370f661ec421e80250df61b4c39387990a921cec69f83e91d2633c2044c02b0ace001c02e859f0c5200042bd80711a6e1bfc30580bf1dcd00ae000802b00e2001c32783b880570174003859f255a220c6a486250112001c9568d491832167c3188165134a00aa046d2ad000d02268ef8bba810b167c6a48e4b1991017602e8c6b000e41f4000405d8926001c327859f177601743db82e703b62f54622808510e220147118f4518c902162cf873880bb0214438800118322eec22a859f272a31ac0048b3b001200ec658805d139502165dd84550b3e001c402808515be31b460d8009199634e4711864b1a8202245b182c5081e26ec678882b11463512044c00906da2eec22a8493000e193c2cf84951e8a00ec3ac89a90b12)) (q (ReplayFast.packedGroup 6 0x39c0018099003200bc00780cb004203e401c40218042000c04c80190076039c00780cb007a04ac06e86cf0e65008600c800f019600ec073803d000602640178013014a04ac005810b0042032401380ef0f4601ac026810c8077026400780030032004c01d80650d1d00ee0018019001e032c04c812b01f21b3c142400b801e002c00c40378006026c06d80c3006d009e0448045004d00e6076803d001e004c07740378f5a48da019c1931a02063c61b402d8006003c2109348805700b478b881f0071006e3538056803303e4001806f00550046001805a800f0294001c047000600fc0088006800700fc001809902c1000e001800f0246011c01f805f011648ea003c06902a1000e01f801901b200fc58780470a8a47dc00780070006054408e801900661a0409f80c1007e037c07581d91b0e3ad42d080a7006d006608e803f008e47dc00780070a8a2c3c340813f000605440248edd1d92362c07581d9039a3adc75d85a10276029c04f81b9036e006401d84af0035012607181e31f4d001e5878681027e19fc7ee90d10a8a13ac1cb80a700fe16240038203087e112c18991e88007011c01f8002807701540498052806f006402a403381b202aa018c0e700c100ae87a84cd273e133c33f80fd0111009e35380b48043030c05d80270042030c05780bb00f5008606180af012a02ec0f981fb035e008c96886ad005602242e08021014a02ec0188fe321aa37da010c0bb0186435c03280af012a185401087190d5a02ec52690db25a2029437d8fe3006612ac23383c6806702ec04492d1080237dc9c7847b06a61c7402c815b06d60124546402b8176030c86b8065149a02bc86d92d103f610040f981af012a18540678021014e1b7c28485c30e321d8415f817d0852197402c8abf089e1e0c46688d111b221dc377804b2729009e02290d68027032c054812a80230264001800f2182434416440038132003c04490d1059e109c2108429000602f400887c700ee07ac038816f02c61a0c33f937300761dc40478315006e02040398c6f02021ed2008c0990112003c86882cf084210a4001842701ce003c86882c900da009c01980130082048c4d7831d0021009e09781bf099e028406a401180da02f4868800f0066009c02080bf00220314081802b1ee6038c75f402b805600560318d228023034c063805d231d000e04c800f0df643cc15887f50122000c00a801101d2034c0df80a721dd01c604a800f0f8e472c3e780450b3a035c21f809f00e2184c05880ad0245001e331800681af491c00340198032001a06ac0fb000d034e0a58006806700cc00340218042001a005c00b000d0326064800681a30c2c00340b5816a001a067c159000d03360678006819705d400340c7a74e001a061d1a5000d030620f8006817f3f3c00340bba34e001a05cd17d000d02ce3ac8006814f193400340a58cda001a04fc661000d026e318800681231bc404d40438086001a02fc0070c9e124c02f408d83c63d5a043c2c91f9a0222032c00f01220192041c1e31e9d01d60f1807503ce04a203dc6ad019901c63e384d102be1682032c0410259017e35383d4809b0d7c0a2402f801e04b4069812b03e60ad4035802e808f15ec003403f8afa001a01cc02d00f500de21c900e805f0224353808c80334d0408486310f8a003c6938c81186e35b400c802501c202ec3d3809f210e020c03887190dfe3e3c1aa8ca9110615f407f4019a682349c61b81091ada18c43e28c810c9e003c00c92ff00e2189445089a5266208f45bd80990842002c0a14019882218c43e28c81001e32a41aa8141070e1bec038857b01b6053a007c0a7007e017c01c8019005e019409b803700aa001c1a98bcb186e12042f88071001e1edc02680251aba03441548d01049a32a2007c01906da029c01b810f007e017c1a9802f00ca30dc0238871100a21bc81b813700aa2f2c01c84810b2635b406593b5065a05240a680b91aba192c1189113001e08ca01cc36d00ca00bc6404037814e0064032802f006e08f461b4037814e017c1a980a7094621c446c8037000e00fc3d38065005e0db46b68c37004a07842408773007201c201fc03f0149015602a823d04862e3a01fc08702da029c01f8065005e00641a981191795029e032802f026e349a043c065005e3592032c007014e469c0438064814f0064034c069000d021e003864d061615f405240698afa021a032c019026e046c1b68007014a15f4053807100ca31845db92ad23be34b2032c0a7000e02942be8019026e046c01f836d06a601945c98bc5090201a431791a480cb01c43138065086212045ee92ad022501962f88064814f001c08280a5810e0062034caa9031a2f3a01fc0190826009400c8415005e04dc6938019081a105409b8ceb09220df41b38019082a10043b787e907ee4a3c13f803f00d1020e318816480d304dc1b68c60807f062c00c8415026e1c7c1a98c111926121c16983331082205c01f405f882a0062026c75101a900fe0c48d1c80731bec08840378212001a017c5dd0033001c01f8019005e001c07081350132108498b8281208e051c0b8818b009a15f401c862f006e059c3998135084207f40bd83f30265013604c93170842411c3e3403980d2001a017c007026a006404c84210c9e00bc7a280c1014900be00387b7026a) (q (ReplayFast.packedGroup 4 0x42c05d80d101de060c96888f68027003c001802d025a008400280a3007a04ac054801900163ae40e98ec3002601ac0868017027a0054053810b017603440778183076623da00ac06b246e42b42df8032802700b40108005001e000c09680a3007a004a002c02d00060194002801380360222002c02d00060084013800f025a04ac12c80f7000a077400580150052006428487771d9100160078003005a04ac09680a9000a008c0338259001a033400c800b1d5e3c94027802b00ca3c8c35a80b50372009400987db1cd2106413e400d801e002c001802d025604b476080a90082054400681dd038a066a016c09d0031009e001800f025600d40964025a36606dc05c81528043002c0a8401d8d5a015a00ac5c12421004e15c8088801b0744041400b80260a0400980e7028e0214001805d00b602bc00680990042009c96886150032003c06580410256022401b800b080202dc9c7808704fe00b40218761004a0074017803907b64b5c1bb8bcf00f2005201ccc050a622602017c0850006017402d80af001a009c00580250026039c0a384011a4634b40aa8cea8027000c02d80af0132008401392d1001e002c01182c8801b006400780cb0132000c0958021011201040138037002603bc8f192d1149a0032013c00300dd0086001806f0076) (ReplayFast.packedGroup 3 0x1000e01f400581510006026c0084003823600140058003000e0544080807d0166179c04b40058006006405380d10176042c002800b001e0024016812b001a007c0184009800a0064004809d0019002600c810b0012027401840098032000c05d80050186025408587190016029c0688009030500360078003025a003405d8a4c801b000c00591b300390016016800d0032000c01080050026074403a8f59002a02247a982b900a200ac7a54015800a00b4010801303a23d64051800f000604b409580a9003201ac284810d011a0c7434b8015215248dc7a686b701e2082a00ac03d0032002c001800f014e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36213 : (runProg 6 (evenMask 217) (s36213,get4 s36213 0) p36213).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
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
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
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
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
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
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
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
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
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
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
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
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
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
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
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
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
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
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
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
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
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
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3368 := (m.bitC 4 4 (by decide))
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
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
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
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
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3923 := (m.poolC true [25] [16, 32] 1 0 (by decide))
  have Z3935 := (m.poolC true [35] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4353 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4657 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4677 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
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
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5939 := (m.poolC false [54] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 54] [60] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6235 := (m.poolC false [10, 15] [60] 0 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6295 := (m.poolC false [15, 17] [60] 0 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6307 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6315 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6317 := (m.poolC false [15, 39] [12] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [60] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6327 := (m.poolC false [15, 51] [60] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6331 := (m.poolC false [15, 53] [60] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6337 := (m.poolC false [15, 57] [12] 0 0 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6347 := (m.poolC false [15, 63] [60] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6383 := (m.poolC false [17, 53] [60] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6387 := (m.poolC false [17, 54] [60] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6675 := (m.poolC false [53, 54] [60] 0 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h8 h44 h56 h60 h64 h79 h80 h84 h98 h103 h108 h120 h124 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u34 := (R u98 Z1712 98)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u63 := (R u127 Z3211 127)
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s36213 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3430,Z7724,(R u1 Z3 1)⟩,⟨(R u45 (R u29 Z634 29) 45),(R Z4558 u103 103),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1413,(R Z5251 u79 79),Z1413,Z1413⟩,⟨(R u109 Z2314 109),Z6282,(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨(R (R Z167 u8 8) u20 20),Z3649,(R (R Z167 u8 8) u20 20),(R (R Z167 u8 8) u20 20)⟩,⟨Z953,(R (R Z4775 u8 8) u79 79),Z953,Z953⟩,⟨(R u29 Z1556 29),(R (R Z5495 u56 56) u120 120),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2507 113),Z6590,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z332,(R Z4010 u8 8),Z332,Z332⟩,⟨Z1119,Z4909,Z1119,Z1119⟩,⟨(R u44 Z1836 44),(R (R Z5694 u56 56) u120 120),(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨(R Z2756 u56 56),(R Z7035 u64 64),(R Z2756 u56 56),(R Z2756 u56 56)⟩⟩,⟨⟨Z507,Z4314,Z507,Z507⟩,⟨(R u93 Z1287 93),(R (R Z5052 u56 56) u120 120),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R (R Z2080 u103 103) u120 120),Z5978,(R (R Z2080 u103 103) u120 120),(R (R Z2080 u103 103) u120 120)⟩,⟨(R u60 (R u44 Z3072 44) 60),(R Z7415 u80 80),(R u60 (R u44 Z3072 44) 60),(R u60 (R u44 Z3072 44) 60)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3491,(R Z7848 u64 64),(R u65 Z29 65)⟩,⟨(R Z718 u80 80),(R Z4642 u103 103),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u84 Z1447 84),(R (R (R Z5281 u56 56) u79 79) u120 120),(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨(R u45 Z2335 45),(R Z6331 u80 80),(R u45 Z2335 45),(R u45 Z2335 45)⟩⟩,⟨⟨Z189,Z3741,Z189,Z189⟩,⟨(R u84 Z1017 84),(R Z4814 u8 8),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R Z1630 u64 64),(R (R (R Z5562 u56 56) u103 103) u120 120),(R Z1630 u64 64),(R Z1630 u64 64)⟩,⟨(R u49 Z2531 49),Z6682,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z398,Z4071,Z398,Z398⟩,⟨Z1151,(R Z4930 u79 79),Z1151,Z1151⟩,⟨(R u45 Z1886 45),Z5733,(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨(R (R Z2809 u56 56) u63 63),Z7185,(R (R Z2809 u56 56) u63 63),(R (R Z2809 u56 56) u63 63)⟩⟩,⟨⟨Z534,(R (R Z4355 u56 56) u120 120),Z534,Z534⟩,⟨Z1329,Z5104,Z1329,Z1329⟩,⟨(R u98 Z2180 98),(R Z6043 u80 80),(R u98 Z2180 98),(R u98 Z2180 98)⟩,⟨(R Z3209 u125 125),(R Z7442 u80 80),(R Z3209 u125 125),(R Z3209 u125 125)⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z3542,(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨Z787,(R (R Z4715 u56 56) u120 120),Z787,Z787⟩,⟨(R u93 Z1489 93),(R (R Z5427 u56 56) u120 120),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2383 45),Z6387,(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨(R Z268 u8 8),Z3818,(R Z268 u8 8),(R Z268 u8 8)⟩,⟨(R u84 Z1034 84),(R Z4838 u8 8),(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨(R u98 Z1751 98),Z5603,(R u98 Z1751 98),(R u98 Z1751 98)⟩,⟨(R u49 Z2587 49),(R Z6781 u80 80),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u65 Z446 65),Z4114,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1187,Z4989,Z1187,Z1187⟩,⟨Z1954,Z5772,Z1954,Z1954⟩,⟨(R u60 Z2959 60),Z7245,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨Z565,Z4426,Z565,Z565⟩,⟨Z1357,(R (R (R Z5168 u56 56) u103 103) u120 120),Z1357,Z1357⟩,⟨Z2235,Z6114,Z2235,Z2235⟩,⟨Z3317,(R (R Z7482 u64 64) u80 80),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3589,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z883,(R (R Z4751 u8 8) u79 79),Z883,Z883⟩,⟨(R u29 Z1509 29),(R (R Z5460 u56 56) u120 120),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨Z2469,Z6470,Z2469,Z2469⟩⟩,⟨⟨Z291,Z3878,Z291,Z291⟩,⟨(R u93 Z1088 93),(R (R Z4868 u8 8) u103 103),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1791,(R (R Z5648 u56 56) u120 120),Z1791,Z1791⟩,⟨(R (R Z2651 u20 20) u56 56),Z6857,(R (R Z2651 u20 20) u56 56),(R (R Z2651 u20 20) u56 56)⟩⟩,⟨⟨Z488,(R Z4194 u79 79),Z488,Z488⟩,⟨Z1229,(R (R Z5017 u56 56) u120 120),Z1229,Z1229⟩,⟨Z1996,(R (R (R Z5833 u56 56) u103 103) u120 120),Z1996,Z1996⟩,⟨Z2999,Z7312,Z2999,Z2999⟩⟩,⟨⟨Z582,Z4506,Z582,Z582⟩,⟨Z1385,(R Z5224 u79 79),Z1385,Z1385⟩,⟨(R u60 (R u44 Z2254 44) 60),Z6202,(R u60 (R u44 Z2254 44) 60),(R u60 (R u44 Z2254 44) 60)⟩,⟨Z3366,Z7544,Z3366,Z3366⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3455,Z7770,(R u1 Z8 1)⟩,⟨Z671,Z4583,Z671,Z671⟩,⟨Z1419,(R Z5259 u79 79),Z1419,Z1419⟩,⟨(R u109 Z2319 109),(R Z6298 u80 80),(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨(R u84 Z175 84),Z3675,(R u84 Z175 84),(R u84 Z175 84)⟩,⟨(R Z960 u20 20),(R (R Z4779 u8 8) u79 79),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u93 Z1580 93),Z5522,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2512 113),Z6610,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R (R Z350 u79 79) u103 103),(R Z4027 u8 8),(R (R Z350 u79 79) u103 103),(R (R Z350 u79 79) u103 103)⟩,⟨Z1133,(R Z4913 u103 103),Z1133,Z1133⟩,⟨(R u98 Z1847 98),Z5710,(R u98 Z1847 98),(R u98 Z1847 98)⟩,⟨Z2770,(R Z7077 u80 80),Z2770,Z2770⟩⟩,⟨⟨Z511,Z4326,Z511,Z511⟩,⟨Z1304,(R Z5063 u79 79),Z1304,Z1304⟩,⟨(R u109 Z2110 109),Z5998,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z3158,(R (R Z7422 u64 64) u80 80),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3500,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z722,(R (R Z4657 u56 56) u120 120),Z722,Z722⟩,⟨(R u84 Z1456 84),(R (R (R (R Z5288 u56 56) u79 79) u103 103) u120 120),(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨(R u45 Z2339 45),(R Z6342 u80 80),(R u45 Z2339 45),(R u45 Z2339 45)⟩⟩,⟨⟨(R u65 Z221 65),Z3762,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u84 Z1021 84),(R (R Z4818 u8 8) u103 103),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1645,(R (R Z5573 u56 56) u120 120),Z1645,Z1645⟩,⟨(R u113 Z2552 113),Z6694,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R Z403 u80 80),Z4079,(R Z403 u80 80),(R Z403 u80 80)⟩,⟨Z1158,(R Z4935 u79 79),Z1158,Z1158⟩,⟨(R (R Z1920 u97 97) u103 103),Z5741,(R (R Z1920 u97 97) u103 103),(R (R Z1920 u97 97) u103 103)⟩,⟨(R u127 Z2831 127),(R Z7191 u80 80),(R u127 Z2831 127),(R u127 Z2831 127)⟩⟩,⟨⟨Z542,Z4378,Z542,Z542⟩,⟨Z1336,Z5133,Z1336,Z1336⟩,⟨(R u44 Z2191 44),Z6058,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R u127 Z3246 127),(R Z7459 u80 80),(R u127 Z3246 127),(R u127 Z3246 127)⟩⟩⟩,⟨⟨⟨Z88,Z3550,Z88,Z88⟩,⟨Z796,(R Z4737 u8 8),Z796,Z796⟩,⟨(R u93 Z1494 93),(R Z5435 u103 103),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2395 45),Z6402,(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨Z276,Z3854,Z276,Z276⟩,⟨(R u84 Z1038 84),(R Z4850 u8 8),(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨(R u98 Z1755 98),(R (R Z5613 u56 56) u120 120),(R u98 Z1755 98),(R u98 Z1755 98)⟩,⟨(R u49 Z2591 49),(R Z6787 u80 80),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z460,Z4134,Z460,Z460⟩,⟨Z1196,Z5000,Z1196,Z1196⟩,⟨(R u98 Z1962 98),(R (R Z5784 u56 56) u120 120),(R u98 Z1962 98),(R u98 Z1962 98)⟩,⟨Z2979,(R Z7291 u64 64),Z2979,Z2979⟩⟩,⟨⟨(R u44 Z569 44),Z4443,(R u44 Z569 44),(R u44 Z569 44)⟩,⟨Z1363,Z5178,Z1363,Z1363⟩,⟨(R Z2239 u108 108),Z6138,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3321,(R (R Z7487 u64 64) u80 80),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3595,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z906 u20 20),(R Z4758 u8 8),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u93 Z1529 93),Z5468,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R (R Z2484 u80 80) u108 108),Z6486,(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩⟩,⟨⟨Z295,Z3935,Z295,Z295⟩,⟨Z1098,(R (R Z4876 u8 8) u103 103),Z1098,Z1098⟩,⟨(R (R Z1813 u97 97) u103 103),Z5658,(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,⟨(R u49 Z2682 49),(R Z6877 u64 64),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z495,(R Z4206 u79 79),Z495,Z495⟩,⟨Z1235,(R (R Z5025 u56 56) u120 120),Z1235,Z1235⟩,⟨Z2031,(R (R Z5848 u56 56) u120 120),Z2031,Z2031⟩,⟨(R u127 Z3038 127),Z7371,(R u127 Z3038 127),(R u127 Z3038 127)⟩⟩,⟨⟨Z593,Z4519,Z593,Z593⟩,⟨Z1395,(R Z5230 u79 79),Z1395,Z1395⟩,⟨(R u60 (R u44 Z2259 44) 60),Z6222,(R u60 (R u44 Z2259 44) 60),(R u60 (R u44 Z2259 44) 60)⟩,⟨Z3373,(R Z7565 u64 64),Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3462,Z7809,(R u65 Z19 65)⟩,⟨Z686,(R (R Z4606 u56 56) u120 120),Z686,Z686⟩,⟨(R u60 Z1426 60),(R (R (R Z5264 u56 56) u79 79) u120 120),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u109 Z2326 109),(R Z6314 u80 80),(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨(R u84 Z179 84),Z3689,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u84 Z970 84),(R Z4800 u8 8),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨(R u127 (R u93 Z1592 93) 127),Z5535,(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,⟨(R u113 Z2519 113),Z6658,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z382,(R (R (R Z4035 u8 8) u56 56) u120 120),Z382,Z382⟩,⟨Z1142,(R (R Z4917 u56 56) u120 120),Z1142,Z1142⟩,⟨Z1854,Z5715,Z1854,Z1854⟩,⟨Z2780,Z7087,Z2780,Z2780⟩⟩,⟨⟨Z519,(R Z4338 u103 103),Z519,Z519⟩,⟨Z1311,(R Z5068 u79 79),Z1311,Z1311⟩,⟨(R u109 Z2122 109),Z6015,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z3183,(R Z7430 u80 80),Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3506,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z747,(R (R Z4677 u56 56) u120 120),Z747,Z747⟩,⟨(R u29 Z1474 29),(R (R (R Z5294 u56 56) u79 79) u120 120),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2359 109),Z6350,(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨(R u65 Z233 65),Z3773,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u84 Z1025 84),(R Z4827 u8 8),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨(R Z1655 u80 80),Z5588,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 (R u98 Z2556 98) 113),Z6752,(R u113 (R u98 Z2556 98) 113),(R u113 (R u98 Z2556 98) 113)⟩⟩,⟨⟨(R u1 Z408 1),Z4094,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1169,(R (R Z4962 u56 56) u120 120),Z1169,Z1169⟩,⟨(R Z1945 u34 34),(R (R Z5757 u56 56) u120 120),(R Z1945 u34 34),(R Z1945 u34 34)⟩,⟨(R u113 Z2921 113),(R (R Z7201 u64 64) u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z554,Z4394,Z554,Z554⟩,⟨Z1346,Z5141,Z1346,Z1346⟩,⟨Z2204,Z6082,Z2204,Z2204⟩,⟨(R u127 (R Z3260 u125 125) 127),(R Z7464 u80 80),(R u127 (R Z3260 u125 125) 127),(R u127 (R Z3260 u125 125) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3564,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z4741 u8 8),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1501 29),Z5441,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u127 (R u109 Z2420 109) 127),Z6430,(R u127 (R u109 Z2420 109) 127),(R u127 (R u109 Z2420 109) 127)⟩⟩,⟨⟨Z283,Z3864,Z283,Z283⟩,⟨Z1042,(R (R (R Z4855 u8 8) u56 56) u120 120),Z1042,Z1042⟩,⟨(R u98 (R Z1761 u97 97) 98),(R (R Z5621 u56 56) u120 120),(R u98 (R Z1761 u97 97) 98),(R u98 (R Z1761 u97 97) 98)⟩,⟨(R u113 Z2605 113),Z6798,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z472,Z4147,Z472,Z472⟩,⟨Z1200,Z5005,Z1200,Z1200⟩,⟨(R u98 Z1968 98),(R (R Z5803 u56 56) u120 120),(R u98 Z1968 98),(R u98 Z1968 98)⟩,⟨Z2991,(R Z7296 u80 80),Z2991,Z2991⟩⟩,⟨⟨(R u44 Z574 44),Z4462,(R u44 Z574 44),(R u44 Z574 44)⟩,⟨Z1370,(R Z5209 u79 79),Z1370,Z1370⟩,⟨(R u44 Z2246 44),Z6158,(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨Z3337,Z7509,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3615,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u84 Z922 84),(R (R (R Z4764 u8 8) u56 56) u120 120),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R u93 Z1533 93),(R (R Z5477 u56 56) u120 120),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u49 Z2490 49),Z6510,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z299,(R (R Z3982 u8 8) u79 79),Z299,Z299⟩,⟨Z1106,(R Z4884 u8 8),Z1106,Z1106⟩,⟨Z1818,(R (R Z5668 u56 56) u120 120),Z1818,Z1818⟩,⟨(R u113 Z2713 113),(R Z6941 u80 80),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z499,(R (R Z4222 u79 79) u103 103),Z499,Z499⟩,⟨(R u84 Z1244 84),(R Z5034 u103 103),(R u84 Z1244 84),(R u84 Z1244 84)⟩,⟨(R (R Z2053 u8 8) u56 56),Z5935,(R (R Z2053 u8 8) u56 56),(R (R Z2053 u8 8) u56 56)⟩,⟨(R Z3049 u124 124),(R Z7399 u80 80),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R Z612 u80 80),Z4530,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1403,(R Z5236 u79 79),Z1403,Z1403⟩,⟨(R u44 Z2264 44),Z6242,(R u44 Z2264 44),(R u44 Z2264 44)⟩,⟨Z3385,Z7638,Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3467,Z7843,(R u65 Z24 65)⟩,⟨Z694,(R Z4623 u103 103),Z694,Z694⟩,⟨(R u84 Z1441 84),(R (R (R Z5273 u56 56) u79 79) u120 120),(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u45 Z2331 45),(R Z6319 u80 80),(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨(R u84 Z184 84),Z3729,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨Z980,(R (R Z4805 u8 8) u103 103),Z980,Z980⟩,⟨Z1623,Z5549,Z1623,Z1623⟩,⟨(R u49 Z2524 49),Z6674,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z389,(R Z4055 u79 79),Z389,Z389⟩,⟨Z1146,(R Z4925 u79 79),Z1146,Z1146⟩,⟨Z1863,(R (R Z5721 u56 56) u120 120),Z1863,Z1863⟩,⟨(R Z2784 u120 120),Z7146,(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨Z529,Z4346,Z529,Z529⟩,⟨Z1322,Z5092,Z1322,Z1322⟩,⟨(R Z2161 u34 34),Z6030,(R Z2161 u34 34),(R Z2161 u34 34)⟩,⟨(R Z3205 u125 125),(R Z7436 u80 80),(R Z3205 u125 125),(R Z3205 u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3530,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z780,(R (R Z4694 u56 56) u120 120),Z780,Z780⟩,⟨(R u93 Z1484 93),(R Z5301 u79 79),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2363 109),Z6378,(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨Z255,Z3800,Z255,Z255⟩,⟨(R u84 Z1030 84),(R Z4831 u8 8),(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5599,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2576 49),(R Z6764 u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z429,Z4102,Z429,Z429⟩,⟨Z1181,Z4980,Z1181,Z1181⟩,⟨(R Z1949 u34 34),(R Z5766 u103 103),(R Z1949 u34 34),(R Z1949 u34 34)⟩,⟨(R Z2942 u125 125),(R Z7214 u64 64),(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩,⟨⟨(R Z561 u79 79),(R (R Z4406 u56 56) u120 120),(R Z561 u79 79),(R Z561 u79 79)⟩,⟨Z1353,Z5146,Z1353,Z1353⟩,⟨Z2231,(R Z6098 u64 64),Z2231,Z2231⟩,⟨(R u127 Z3294 127),(R Z7476 u80 80),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3572,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z4745 u8 8),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1505 29),Z5455,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u44 Z2446 44),(R Z6446 u64 64),(R u44 Z2446 44),(R u44 Z2446 44)⟩⟩,⟨⟨Z287,Z3874,Z287,Z287⟩,⟨(R u93 Z1076 93),(R Z4862 u8 8),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1770,(R (R Z5634 u56 56) u120 120),Z1770,Z1770⟩,⟨(R u113 Z2615 113),(R Z6828 u64 64),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z481,Z4170,Z481,Z481⟩,⟨(R (R Z1223 u20 20) u56 56),Z5010,(R (R Z1223 u20 20) u56 56),(R (R Z1223 u20 20) u56 56)⟩,⟨Z1982,(R (R (R Z5819 u56 56) u103 103) u120 120),Z1982,Z1982⟩,⟨(R Z2995 u124 124),(R Z7302 u80 80),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R u44 Z578 44),Z4479,(R u44 Z578 44),(R u44 Z578 44)⟩,⟨Z1381,(R (R Z5214 u79 79) u103 103),Z1381,Z1381⟩,⟨(R u60 (R u44 Z2250 44) 60),Z6178,(R u60 (R u44 Z2250 44) 60),(R u60 (R u44 Z2250 44) 60)⟩,⟨Z3353,Z7540,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3620,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z927,(R (R Z4771 u8 8) u79 79),Z927,Z927⟩,⟨Z1552,(R Z5486 u103 103),Z1552,Z1552⟩,⟨(R u49 Z2497 49),Z6570,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨Z320,(R Z3994 u8 8),Z320,Z320⟩,⟨Z1112,(R (R (R Z4894 u8 8) u56 56) u120 120),Z1112,Z1112⟩,⟨(R u44 Z1826 44),Z5688,(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R Z2731 u125 125),Z6956,(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨Z503,(R Z4234 u79 79),Z503,Z503⟩,⟨(R u29 Z1266 29),Z5042,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z2069,Z5962,Z2069,Z2069⟩,⟨(R u60 (R u44 Z3062 44) 60),(R Z7408 u80 80),(R u60 (R u44 Z3062 44) 60),(R u60 (R u44 Z3062 44) 60)⟩⟩,⟨⟨(R (R Z616 u80 80) u108 108),(R (R Z4539 u56 56) u120 120),(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨Z1409,(R Z5240 u79 79),Z1409,Z1409⟩,⟨(R u45 Z2301 45),Z6262,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3417,Z7680,Z3417,Z3417⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3451,Z7725,(R u1 Z4 1)⟩,⟨(R u109 (R u93 Z654 93) 109),(R (R Z4574 u56 56) u120 120),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1414,(R Z5253 u79 79),Z1414,Z1414⟩,⟨(R u109 Z2315 109),Z6286,(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨Z172,Z3651,Z172,Z172⟩,⟨Z954,(R (R (R Z4776 u8 8) u79 79) u103 103),Z954,Z954⟩,⟨(R u29 Z1564 29),(R (R Z5499 u56 56) u120 120),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2508 113),Z6594,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R Z347 u79 79),(R Z4011 u8 8),(R Z347 u79 79),(R Z347 u79 79)⟩,⟨Z1120,Z4910,Z1120,Z1120⟩,⟨Z1837,(R (R Z5698 u56 56) u120 120),Z1837,Z1837⟩,⟨(R Z2757 u56 56),(R Z7069 u80 80),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z508,Z4318,Z508,Z508⟩,⟨(R u93 Z1292 93),(R Z5059 u79 79),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R (R Z2081 u103 103) u120 120),Z5982,(R (R Z2081 u103 103) u120 120),(R (R Z2081 u103 103) u120 120)⟩,⟨(R (R u60 Z3074 60) u64 64),(R Z7418 u80 80),(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3493,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z719 u80 80),(R Z4643 u103 103),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u84 Z1450 84),(R Z5283 u79 79),(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u45 Z2336 45),(R Z6334 u80 80),(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨Z194,Z3756,Z194,Z194⟩,⟨(R u84 Z1018 84),(R Z4815 u8 8),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R Z1631 u64 64),Z5567,(R Z1631 u64 64),(R Z1631 u64 64)⟩,⟨(R u113 Z2549 113),Z6683,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R Z400 u80 80),Z4074,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨Z1153,(R Z4931 u79 79),Z1153,Z1153⟩,⟨(R u109 Z1905 109),(R (R Z5734 u56 56) u120 120),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R (R Z2811 u56 56) u63 63),(R Z7188 u80 80),(R (R Z2811 u56 56) u63 63),(R (R Z2811 u56 56) u63 63)⟩⟩,⟨⟨Z536,Z4362,Z536,Z536⟩,⟨Z1330,(R (R Z5111 u56 56) u120 120),Z1330,Z1330⟩,⟨(R u98 Z2182 98),Z6046,(R u98 Z2182 98),(R u98 Z2182 98)⟩,⟨(R u127 Z3242 127),(R (R Z7443 u64 64) u80 80),(R u127 Z3242 127),(R u127 Z3242 127)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3545,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z789,(R Z4733 u8 8),Z789,Z789⟩,⟨(R u93 Z1490 93),Z5432,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2384 45),Z6390,(R u45 Z2384 45),(R u45 Z2384 45)⟩⟩,⟨⟨(R Z269 u8 8),Z3823,(R Z269 u8 8),(R Z269 u8 8)⟩,⟨(R u84 Z1035 84),(R Z4842 u8 8),(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨(R u98 Z1752 98),(R (R Z5604 u56 56) u120 120),(R u98 Z1752 98),(R u98 Z1752 98)⟩,⟨(R u49 Z2588 49),(R Z6782 u80 80),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u65 Z447 65),Z4115,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1193,Z4991,Z1193,Z1193⟩,⟨(R u98 Z1956 98),(R (R Z5775 u56 56) u120 120),(R u98 Z1956 98),(R u98 Z1956 98)⟩,⟨(R u60 Z2962 60),Z7284,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z566,Z4427,Z566,Z566⟩,⟨Z1358,Z5173,Z1358,Z1358⟩,⟨(R Z2236 u108 108),Z6118,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3318,(R Z7484 u80 80),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3591,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z900,(R Z4753 u8 8),Z900,Z900⟩,⟨(R u29 Z1510 29),Z5464,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨Z2475,Z6474,Z2475,Z2475⟩⟩,⟨⟨Z292,Z3879,Z292,Z292⟩,⟨Z1091,(R Z4869 u8 8),Z1091,Z1091⟩,⟨Z1799,Z5653,Z1799,Z1799⟩,⟨(R u84 Z2664 84),Z6869,(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨Z489,(R Z4195 u79 79),Z489,Z489⟩,⟨Z1230,Z5019,Z1230,Z1230⟩,⟨Z1999,Z5838,Z1999,Z1999⟩,⟨(R u60 Z3009 60),Z7340,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨(R u44 Z583 44),Z4507,(R u44 Z583 44),(R u44 Z583 44)⟩,⟨Z1390,(R (R Z5227 u79 79) u103 103),Z1390,Z1390⟩,⟨(R u44 Z2255 44),Z6210,(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨Z3368,(R Z7545 u64 64),Z3368,Z3368⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3456,Z7782,(R u1 Z11 1)⟩,⟨Z682,(R Z4590 u103 103),Z682,Z682⟩,⟨(R u60 Z1420 60),(R (R Z5260 u79 79) u103 103),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u109 Z2321 109),(R Z6302 u80 80),(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨Z176,Z3680,Z176,Z176⟩,⟨(R u84 Z967 84),(R (R (R (R Z4780 u8 8) u56 56) u79 79) u120 120),(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R u93 Z1581 93),(R Z5524 u103 103),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2514 113),Z6614,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R (R Z351 u79 79) u103 103),(R Z4030 u8 8),(R (R Z351 u79 79) u103 103),(R (R Z351 u79 79) u103 103)⟩,⟨Z1137,Z4914,Z1137,Z1137⟩,⟨(R u98 Z1848 98),Z5711,(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨Z2777,(R Z7078 u80 80),Z2777,Z2777⟩⟩,⟨⟨Z512,Z4330,Z512,Z512⟩,⟨Z1307,(R (R Z5065 u79 79) u103 103),Z1307,Z1307⟩,⟨(R u109 Z2115 109),Z6006,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R Z3180 u64 64),(R Z7425 u80 80),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3501,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z729,(R (R Z4658 u56 56) u120 120),Z729,Z729⟩,⟨(R Z1462 u124 124),(R (R Z5290 u79 79) u103 103),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u109 Z2356 109),(R Z6343 u80 80),(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨(R u65 Z226 65),Z3763,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u84 Z1022 84),(R Z4820 u8 8),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1650,(R (R Z5577 u56 56) u120 120),Z1650,Z1650⟩,⟨(R u113 Z2553 113),(R Z6698 u64 64),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R Z404 u80 80),Z4082,(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1160,Z4956,Z1160,Z1160⟩,⟨Z1924,(R (R Z5743 u56 56) u120 120),Z1924,Z1924⟩,⟨(R (R Z2836 u103 103) u120 120),(R Z7197 u80 80),(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨Z546,Z4382,Z546,Z546⟩,⟨Z1337,(R (R Z5134 u56 56) u120 120),Z1337,Z1337⟩,⟨(R u44 Z2197 44),Z6066,(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨(R u127 Z3247 127),(R (R Z7460 u64 64) u80 80),(R u127 Z3247 127),(R u127 Z3247 127)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3555,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z802 u8 8),(R Z4738 u8 8),(R Z802 u8 8),(R Z802 u8 8)⟩,⟨(R u93 Z1496 93),Z5436,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2397 45),Z6414,(R u45 Z2397 45),(R u45 Z2397 45)⟩⟩,⟨⟨Z277,Z3857,Z277,Z277⟩,⟨(R u84 Z1039 84),(R (R Z4851 u8 8) u103 103),(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨(R u98 Z1756 98),Z5615,(R u98 Z1756 98),(R u98 Z1756 98)⟩,⟨(R u113 Z2602 113),(R Z6788 u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z466,Z4138,Z466,Z466⟩,⟨Z1197,Z5002,Z1197,Z1197⟩,⟨(R u98 Z1963 98),(R (R (R Z5792 u56 56) u103 103) u120 120),(R u98 Z1963 98),(R u98 Z1963 98)⟩,⟨Z2982,(R Z7293 u80 80),Z2982,Z2982⟩⟩,⟨⟨Z570,Z4450,Z570,Z570⟩,⟨Z1365,(R (R Z5179 u56 56) u120 120),Z1365,Z1365⟩,⟨(R Z2240 u108 108),Z6146,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3323,(R (R Z7488 u64 64) u80 80),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3596,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z907 u20 20),(R (R Z4760 u8 8) u103 103),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u93 Z1530 93),(R (R Z5469 u56 56) u120 120),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R Z2485 u80 80),(R Z6490 u64 64),(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨Z296,(R Z3974 u8 8),Z296,Z296⟩,⟨Z1101,(R (R Z4877 u8 8) u103 103),Z1101,Z1101⟩,⟨(R (R Z1814 u97 97) u103 103),(R (R Z5659 u56 56) u120 120),(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,⟨(R u49 Z2688 49),Z6914,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z496,(R Z4210 u79 79),Z496,Z496⟩,⟨(R u84 Z1238 84),(R Z5029 u103 103),(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨Z2032,(R (R Z5853 u56 56) u120 120),Z2032,Z2032⟩,⟨(R u127 Z3042 127),Z7389,(R u127 Z3042 127),(R u127 Z3042 127)⟩⟩,⟨⟨Z594,(R Z4523 u103 103),Z594,Z594⟩,⟨Z1396,(R (R (R Z5231 u56 56) u79 79) u120 120),Z1396,Z1396⟩,⟨(R u44 Z2260 44),(R Z6234 u80 80),(R u44 Z2260 44),(R u44 Z2260 44)⟩,⟨Z3375,Z7575,Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3463,Z7810,(R u65 Z20 65)⟩,⟨Z689,(R (R Z4607 u56 56) u120 120),Z689,Z689⟩,⟨(R u60 Z1429 60),(R Z5266 u79 79),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R (R u109 Z2328 109) u125 125),(R Z6315 u80 80),(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩⟩,⟨⟨Z180,Z3691,Z180,Z180⟩,⟨(R u84 Z971 84),(R Z4802 u8 8),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨(R u127 (R u93 Z1594 93) 127),(R (R Z5538 u56 56) u120 120),(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,⟨(R u113 (R Z2521 u97 97) 113),Z6662,(R u113 (R Z2521 u97 97) 113),(R u113 (R Z2521 u97 97) 113)⟩⟩,⟨⟨Z383,(R Z4042 u8 8),Z383,Z383⟩,⟨Z1143,Z4919,Z1143,Z1143⟩,⟨(R u98 Z1856 98),(R Z5717 u103 103),(R u98 Z1856 98),(R u98 Z1856 98)⟩,⟨(R Z2781 u120 120),Z7091,(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨Z522,(R Z4339 u103 103),Z522,Z522⟩,⟨Z1315,(R (R (R Z5069 u56 56) u79 79) u120 120),Z1315,Z1315⟩,⟨Z2136,Z6018,Z2136,Z2136⟩,⟨Z3195,(R Z7431 u80 80),Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3521,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z748,(R (R Z4678 u56 56) u120 120),Z748,Z748⟩,⟨(R u29 Z1476 29),(R Z5296 u79 79),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 Z2360 109),Z6354,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨(R u65 Z239 65),Z3793,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u84 Z1026 84),(R Z4828 u8 8),(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨(R Z1656 u80 80),Z5593,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u113 Z2557 113),Z6753,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u1 Z414 1),Z4095,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1170,(R Z4971 u103 103),Z1170,Z1170⟩,⟨(R Z1946 u34 34),(R Z5761 u103 103),(R Z1946 u34 34),(R Z1946 u34 34)⟩,⟨(R u113 Z2927 113),Z7207,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z558,Z4401,Z558,Z558⟩,⟨Z1347,Z5142,Z1347,Z1347⟩,⟨Z2209,Z6086,Z2209,Z2209⟩,⟨(R u127 (R Z3261 u125 125) 127),(R Z7466 u80 80),(R u127 (R Z3261 u125 125) 127),(R u127 (R Z3261 u125 125) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3566,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z4742 u8 8),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1502 29),Z5443,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2435,Z6434,Z2435,Z2435⟩⟩,⟨⟨Z284,Z3866,Z284,Z284⟩,⟨(R u29 Z1044 29),(R Z4857 u8 8),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u98 (R Z1762 u97 97) 98),Z5623,(R u98 (R Z1762 u97 97) 98),(R u98 (R Z1762 u97 97) 98)⟩,⟨(R u113 Z2612 113),(R Z6805 u64 64),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z475,Z4150,Z475,Z475⟩,⟨Z1201,Z5006,Z1201,Z1201⟩,⟨(R u98 Z1969 98),Z5805,(R u98 Z1969 98),(R u98 Z1969 98)⟩,⟨Z2992,(R Z7298 u80 80),Z2992,Z2992⟩⟩,⟨⟨(R u44 Z575 44),Z4463,(R u44 Z575 44),(R u44 Z575 44)⟩,⟨Z1374,(R Z5210 u79 79),Z1374,Z1374⟩,⟨(R u44 Z2247 44),Z6162,(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨Z3339,Z7514,Z3339,Z3339⟩⟩⟩,⟨⟨⟨Z139,Z3616,Z139,Z139⟩,⟨(R u84 Z923 84),(R Z4766 u8 8),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R u93 Z1534 93),Z5479,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u49 Z2491 49),Z6514,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z300,(R (R Z3983 u8 8) u79 79),Z300,Z300⟩,⟨Z1107,(R (R (R Z4885 u8 8) u56 56) u120 120),Z1107,Z1107⟩,⟨(R u44 Z1823 44),Z5675,(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨(R u113 Z2714 113),(R Z6943 u80 80),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z500,(R Z4226 u79 79),Z500,Z500⟩,⟨(R Z1251 u120 120),Z5036,(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨(R (R Z2055 u8 8) u56 56),Z5939,(R (R Z2055 u8 8) u56 56),(R (R Z2055 u8 8) u56 56)⟩,⟨(R u60 Z3054 60),(R Z7402 u80 80),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨(R (R Z613 u80 80) u108 108),Z4531,(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨Z1406,(R Z5237 u79 79),Z1406,Z1406⟩,⟨(R u45 Z2297 45),Z6246,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3388,(R Z7642 u64 64),Z3388,Z3388⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3471,Z7844,(R u65 Z25 65)⟩,⟨Z695,(R Z4630 u103 103),Z695,Z695⟩,⟨Z1442,(R Z5275 u79 79),Z1442,Z1442⟩,⟨(R u45 Z2332 45),(R Z6326 u80 80),(R u45 Z2332 45),(R u45 Z2332 45)⟩⟩,⟨⟨Z185,Z3733,Z185,Z185⟩,⟨Z982,(R Z4806 u8 8),Z982,Z982⟩,⟨Z1627,(R (R Z5555 u56 56) u120 120),Z1627,Z1627⟩,⟨(R u49 Z2526 49),Z6675,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z391,Z4062,Z391,Z391⟩,⟨Z1147,(R Z4926 u79 79),Z1147,Z1147⟩,⟨(R Z1869 u108 108),(R Z5726 u103 103),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨Z2785,Z7164,Z2785,Z2785⟩⟩,⟨⟨Z530,Z4347,Z530,Z530⟩,⟨Z1323,Z5093,Z1323,Z1323⟩,⟨(R u98 Z2170 98),Z6034,(R u98 Z2170 98),(R u98 Z2170 98)⟩,⟨(R Z3206 u125 125),(R Z7438 u80 80),(R Z3206 u125 125),(R Z3206 u125 125)⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z3531,(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨Z781,(R (R Z4695 u56 56) u120 120),Z781,Z781⟩,⟨(R u93 Z1485 93),(R (R (R Z5303 u56 56) u79 79) u120 120),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2364 109),Z6382,(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨Z256,Z3810,Z256,Z256⟩,⟨(R u84 Z1031 84),(R Z4833 u8 8),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5600 u103 103),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2578 49),Z6773,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4105 u56 56) u120 120),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1183,Z4981,Z1183,Z1183⟩,⟨(R Z1950 u34 34),Z5768,(R Z1950 u34 34),(R Z1950 u34 34)⟩,⟨Z2946,Z7235,Z2946,Z2946⟩⟩,⟨⟨Z562,Z4414,Z562,Z562⟩,⟨Z1354,(R (R Z5153 u56 56) u120 120),Z1354,Z1354⟩,⟨Z2232,Z6102,Z2232,Z2232⟩,⟨(R u127 Z3300 127),(R Z7477 u80 80),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3574,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z4746 u8 8),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1506 29),(R Z5456 u103 103),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨Z2450,Z6450,Z2450,Z2450⟩⟩,⟨⟨Z288,Z3875,Z288,Z288⟩,⟨(R u93 Z1077 93),(R Z4863 u8 8),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1787,(R (R Z5639 u56 56) u120 120),Z1787,Z1787⟩,⟨(R u113 Z2616 113),Z6848,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z483,(R (R Z4174 u56 56) u120 120),Z483,Z483⟩,⟨(R (R (R Z1224 u8 8) u20 20) u56 56),(R Z5013 u103 103),(R (R (R Z1224 u8 8) u20 20) u56 56),(R (R (R Z1224 u8 8) u20 20) u56 56)⟩,⟨Z1983,(R Z5823 u103 103),Z1983,Z1983⟩,⟨(R Z2996 u124 124),(R Z7303 u80 80),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z579,Z4487,Z579,Z579⟩,⟨Z1382,(R Z5216 u79 79),Z1382,Z1382⟩,⟨(R u44 Z2251 44),Z6182,(R u44 Z2251 44),(R u44 Z2251 44)⟩,⟨Z3355,Z7541,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),Z3642,(R (R Z164 u8 8) u20 20),(R (R Z164 u8 8) u20 20)⟩,⟨Z928,(R (R Z4772 u8 8) u79 79),Z928,Z928⟩,⟨Z1553,Z5488,Z1553,Z1553⟩,⟨(R u49 Z2502 49),Z6578,(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨(R Z321 u8 8),(R Z3998 u8 8),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1113,(R (R (R Z4899 u8 8) u56 56) u120 120),Z1113,Z1113⟩,⟨(R u44 Z1827 44),(R (R Z5689 u56 56) u120 120),(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨Z2734,Z6979,Z2734,Z2734⟩⟩,⟨⟨Z504,(R (R (R Z4238 u56 56) u79 79) u120 120),Z504,Z504⟩,⟨Z1278,(R (R Z5043 u56 56) u120 120),Z1278,Z1278⟩,⟨Z2071,Z5966,Z2071,Z2071⟩,⟨(R u60 (R u44 Z3066 44) 60),(R Z7409 u80 80),(R u60 (R u44 Z3066 44) 60),(R u60 (R u44 Z3066 44) 60)⟩⟩,⟨⟨(R (R Z617 u80 80) u108 108),Z4546,(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨Z1410,(R Z5241 u79 79),Z1410,Z1410⟩,⟨(R u45 Z2307 45),Z6270,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3422,(R Z7681 u64 64),Z3422,Z3422⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3452,(R Z7726 u64 64),(R u1 Z6 1)⟩,⟨(R u109 (R u93 Z663 93) 109),(R (R Z4575 u56 56) u120 120),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1416,(R (R (R Z5254 u56 56) u79 79) u120 120),Z1416,Z1416⟩,⟨(R u109 Z2317 109),(R Z6294 u80 80),(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨(R u84 Z173 84),Z3671,(R u84 Z173 84),(R u84 Z173 84)⟩,⟨(R Z957 u20 20),(R (R Z4777 u8 8) u79 79),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R u29 Z1565 29),(R (R Z5504 u56 56) u120 120),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2510 113),(R Z6598 u64 64),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R (R Z348 u79 79) u103 103),(R (R Z4018 u8 8) u103 103),(R (R Z348 u79 79) u103 103),(R (R Z348 u79 79) u103 103)⟩,⟨Z1128,Z4911,Z1128,Z1128⟩,⟨(R u44 Z1838 44),(R (R Z5703 u56 56) u120 120),(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨Z2768,(R Z7070 u80 80),Z2768,Z2768⟩⟩,⟨⟨Z509,Z4319,Z509,Z509⟩,⟨(R u93 Z1293 93),(R Z5061 u79 79),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u45 Z2084 45),Z5986,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z7419 u80 80),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),Z3495,(R (R u65 Z34 65) u97 97),(R (R u65 Z34 65) u97 97)⟩,⟨(R Z720 u80 80),Z4651,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨Z1451,(R (R Z5285 u79 79) u103 103),Z1451,Z1451⟩,⟨(R u45 Z2337 45),(R Z6337 u80 80),(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨(R u1 Z195 1),Z3758,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u84 Z1019 84),(R Z4816 u8 8),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R Z1632 u64 64),(R (R Z5568 u56 56) u120 120),(R Z1632 u64 64),(R Z1632 u64 64)⟩,⟨(R u113 Z2550 113),(R Z6686 u64 64),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R Z401 u80 80),Z4075,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1154,(R Z4932 u79 79),Z1154,Z1154⟩,⟨(R u109 Z1906 109),Z5736,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R (R Z2812 u56 56) u63 63),(R Z7189 u80 80),(R (R Z2812 u56 56) u63 63),(R (R Z2812 u56 56) u63 63)⟩⟩,⟨⟨Z537,Z4370,Z537,Z537⟩,⟨Z1333,(R (R Z5123 u56 56) u120 120),Z1333,Z1333⟩,⟨(R Z2185 u108 108),Z6050,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u127 Z3244 127),(R Z7453 u80 80),(R u127 Z3244 127),(R u127 Z3244 127)⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z3546,(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,⟨Z790,(R (R Z4734 u8 8) u79 79),Z790,Z790⟩,⟨(R u93 Z1491 93),Z5433,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2386 45),Z6394,(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨(R Z270 u8 8),Z3825,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R u84 Z1036 84),(R (R (R Z4845 u8 8) u56 56) u120 120),(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨(R u98 Z1753 98),Z5606,(R u98 Z1753 98),(R u98 Z1753 98)⟩,⟨(R u49 Z2589 49),(R Z6784 u80 80),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z455,(R Z4122 u79 79),Z455,Z455⟩,⟨Z1194,Z4997,Z1194,Z1194⟩,⟨(R u98 Z1957 98),Z5777,(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨Z2965,Z7285,Z2965,Z2965⟩⟩,⟨⟨Z567,Z4435,Z567,Z567⟩,⟨Z1359,(R (R Z5174 u56 56) u120 120),Z1359,Z1359⟩,⟨(R Z2237 u108 108),Z6122,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3319,(R (R Z7485 u64 64) u80 80),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3593,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z904 u20 20),(R Z4755 u8 8),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R u93 Z1527 93),Z5466,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R Z2482 u108 108),Z6478,(R Z2482 u108 108),(R Z2482 u108 108)⟩⟩,⟨⟨Z293,Z3881,Z293,Z293⟩,⟨Z1095,(R (R (R Z4872 u8 8) u56 56) u120 120),Z1095,Z1095⟩,⟨Z1800,(R Z5655 u103 103),Z1800,Z1800⟩,⟨(R u84 Z2670 84),Z6875,(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨Z491,(R Z4198 u79 79),Z491,Z491⟩,⟨(R u84 Z1232 84),Z5022,(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨Z2001,(R (R Z5839 u56 56) u120 120),Z2001,Z2001⟩,⟨(R Z3025 u63 63),Z7362,(R Z3025 u63 63),(R Z3025 u63 63)⟩⟩,⟨⟨(R u44 Z584 44),Z4514,(R u44 Z584 44),(R u44 Z584 44)⟩,⟨Z1393,(R Z5228 u79 79),Z1393,Z1393⟩,⟨(R u60 (R u44 Z2256 44) 60),Z6214,(R u60 (R u44 Z2256 44) 60),(R u60 (R u44 Z2256 44) 60)⟩,⟨Z3370,Z7558,Z3370,Z3370⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3458,Z7788,(R u1 Z16 1)⟩,⟨Z684,Z4595,Z684,Z684⟩,⟨(R u60 Z1423 60),(R Z5262 u79 79),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u109 Z2322 109),(R Z6306 u80 80),(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨(R u84 Z177 84),Z3684,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨(R u84 Z968 84),(R (R Z4782 u8 8) u79 79),(R u84 Z968 84),(R u84 Z968 84)⟩,⟨(R u127 (R u93 Z1583 93) 127),Z5527,(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,⟨(R u113 Z2515 113),Z6618,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),(R (R (R Z4033 u8 8) u56 56) u120 120),(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,⟨Z1139,Z4915,Z1139,Z1139⟩,⟨Z1850,Z5712,Z1850,Z1850⟩,⟨Z2778,(R Z7080 u80 80),Z2778,Z2778⟩⟩,⟨⟨Z513,Z4331,Z513,Z513⟩,⟨Z1309,(R Z5066 u79 79),Z1309,Z1309⟩,⟨(R u109 Z2116 109),Z6010,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R Z3181 u64 64),(R Z7426 u80 80),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3503,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z745,(R (R Z4659 u56 56) u120 120),Z745,Z745⟩,⟨(R u29 Z1468 29),(R Z5292 u79 79),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2357 109),(R (R Z6346 u64 64) u80 80),(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨(R u65 Z227 65),Z3764,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u84 Z1023 84),(R (R (R Z4822 u8 8) u56 56) u120 120),(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨(R Z1653 u80 80),(R (R Z5582 u56 56) u120 120),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u113 (R u98 Z2554 98) 113),Z6748,(R u113 (R u98 Z2554 98) 113),(R u113 (R u98 Z2554 98) 113)⟩⟩,⟨⟨(R Z405 u80 80),Z4083,(R Z405 u80 80),(R Z405 u80 80)⟩,⟨Z1165,Z4957,Z1165,Z1165⟩,⟨Z1934,(R (R Z5748 u56 56) u120 120),Z1934,Z1934⟩,⟨Z2893,(R Z7199 u80 80),Z2893,Z2893⟩⟩,⟨⟨Z547,Z4386,Z547,Z547⟩,⟨Z1342,Z5138,Z1342,Z1342⟩,⟨(R u44 Z2198 44),Z6070,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R u127 (R Z3258 u125 125) 127),(R Z7462 u80 80),(R u127 (R Z3258 u125 125) 127),(R u127 (R Z3258 u125 125) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3560,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z803 u8 8),(R Z4739 u8 8),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R (R u93 Z1499 93) u125 125),Z5437,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u109 Z2409 109),Z6418,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨Z281,Z3859,Z281,Z281⟩,⟨(R u84 Z1040 84),(R Z4852 u8 8),(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨(R u98 (R Z1759 u97 97) 98),Z5618,(R u98 (R Z1759 u97 97) 98),(R u98 (R Z1759 u97 97) 98)⟩,⟨(R u113 Z2603 113),(R Z6791 u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z470,Z4142,Z470,Z470⟩,⟨Z1198,Z5003,Z1198,Z1198⟩,⟨Z1966,(R (R Z5798 u56 56) u120 120),Z1966,Z1966⟩,⟨Z2989,(R Z7294 u80 80),Z2989,Z2989⟩⟩,⟨⟨(R u44 Z572 44),(R (R Z4454 u56 56) u120 120),(R u44 Z572 44),(R u44 Z572 44)⟩,⟨Z1368,(R (R Z5183 u56 56) u120 120),Z1368,Z1368⟩,⟨(R u44 Z2243 44),Z6150,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z3325,Z7493,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3613,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u84 Z920 84),(R Z4761 u8 8),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R u93 Z1531 93),Z5471,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R (R Z2486 u80 80) u108 108),Z6498,(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩⟩,⟨⟨Z297,(R Z3975 u8 8),Z297,Z297⟩,⟨Z1102,(R (R (R (R Z4879 u8 8) u56 56) u103 103) u120 120),Z1102,Z1102⟩,⟨(R Z1815 u97 97),(R Z5664 u103 103),(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R u49 Z2700 49),(R Z6932 u80 80),(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨Z497,(R Z4214 u79 79),Z497,Z497⟩,⟨(R u84 Z1239 84),(R Z5030 u103 103),(R u84 Z1239 84),(R u84 Z1239 84)⟩,⟨Z2035,(R (R Z5858 u56 56) u120 120),Z2035,Z2035⟩,⟨(R u127 Z3043 127),Z7390,(R u127 Z3043 127),(R u127 Z3043 127)⟩⟩,⟨⟨Z599,Z4526,Z599,Z599⟩,⟨Z1400,(R Z5233 u79 79),Z1400,Z1400⟩,⟨(R u60 (R u44 Z2261 44) 60),(R Z6235 u80 80),(R u60 (R u44 Z2261 44) 60),(R u60 (R u44 Z2261 44) 60)⟩,⟨Z3378,Z7624,Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3464,Z7834,(R u65 Z21 65)⟩,⟨Z692,Z4614,Z692,Z692⟩,⟨(R u60 Z1432 60),(R (R Z5269 u79 79) u103 103),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨Z2329,(R Z6317 u80 80),Z2329,Z2329⟩⟩,⟨⟨(R u84 Z181 84),Z3703,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u84 Z972 84),(R Z4803 u8 8),(R u84 Z972 84),(R u84 Z972 84)⟩,⟨Z1606,(R Z5543 u103 103),Z1606,Z1606⟩,⟨Z2522,Z6666,Z2522,Z2522⟩⟩,⟨⟨Z385,Z4050,Z385,Z385⟩,⟨Z1144,(R Z4922 u79 79),Z1144,Z1144⟩,⟨(R u98 Z1857 98),Z5718,(R u98 Z1857 98),(R u98 Z1857 98)⟩,⟨(R Z2782 u120 120),Z7137,(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨Z524,Z4342,Z524,Z524⟩,⟨Z1316,(R Z5071 u79 79),Z1316,Z1316⟩,⟨(R u44 Z2140 44),Z6022,(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨Z3198,(R Z7432 u80 80),Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3527,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z750,(R (R Z4679 u56 56) u120 120),Z750,Z750⟩,⟨(R u29 Z1477 29),(R Z5298 u79 79),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2361 109),Z6358,(R u109 Z2361 109),(R u109 Z2361 109)⟩⟩,⟨⟨Z244,Z3794,Z244,Z244⟩,⟨(R u84 Z1028 84),(R Z4829 u8 8),(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨(R Z1657 u80 80),(R (R Z5594 u56 56) u120 120),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u113 (R u98 Z2558 98) 113),Z6755,(R u113 (R u98 Z2558 98) 113),(R u113 (R u98 Z2558 98) 113)⟩⟩,⟨⟨(R u1 Z415 1),Z4098,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1172,(R (R Z4975 u56 56) u120 120),Z1172,Z1172⟩,⟨(R Z1947 u34 34),(R Z5762 u103 103),(R Z1947 u34 34),(R Z1947 u34 34)⟩,⟨(R u113 Z2934 113),Z7210,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z559 u79 79),Z4402,(R Z559 u79 79),(R Z559 u79 79)⟩,⟨Z1348,Z5143,Z1348,Z1348⟩,⟨Z2229,Z6090,Z2229,Z2229⟩,⟨(R u127 (R Z3263 u125 125) 127),(R (R Z7467 u64 64) u80 80),(R u127 (R Z3263 u125 125) 127),(R u127 (R Z3263 u125 125) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3568,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u49 (R u1 Z849 1) 49),(R (R Z4743 u8 8) u103 103),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 Z1503 29),Z5449,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u44 Z2440 44),Z6438,(R u44 Z2440 44),(R u44 Z2440 44)⟩⟩,⟨⟨Z285,Z3868,Z285,Z285⟩,⟨Z1065,(R Z4859 u8 8),Z1065,Z1065⟩,⟨(R u98 (R Z1763 u97 97) 98),(R (R (R Z5628 u56 56) u103 103) u120 120),(R u98 (R Z1763 u97 97) 98),(R u98 (R Z1763 u97 97) 98)⟩,⟨(R u113 Z2613 113),Z6820,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z477,(R Z4158 u103 103),Z477,Z477⟩,⟨Z1203,Z5007,Z1203,Z1203⟩,⟨Z1974,(R (R Z5807 u56 56) u120 120),Z1974,Z1974⟩,⟨(R Z2993 u124 124),(R Z7299 u80 80),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨Z576,Z4470,Z576,Z576⟩,⟨Z1377,(R Z5212 u79 79),Z1377,Z1377⟩,⟨(R u60 (R u44 Z2248 44) 60),(R Z6166 u64 64),(R u60 (R u44 Z2248 44) 60),(R u60 (R u44 Z2248 44) 60)⟩,⟨Z3351,Z7517,Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z141,Z3618,Z141,Z141⟩,⟨(R u84 Z924 84),(R (R Z4769 u8 8) u79 79),(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R u93 Z1535 93),(R Z5483 u103 103),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2493 49),Z6522,(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨Z314,(R Z3990 u8 8),Z314,Z314⟩,⟨Z1108,(R Z4887 u8 8),Z1108,Z1108⟩,⟨Z1824,(R (R Z5676 u56 56) u120 120),Z1824,Z1824⟩,⟨(R u113 Z2719 113),(R Z6944 u80 80),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z501,(R Z4227 u79 79),Z501,Z501⟩,⟨Z1254,Z5037,Z1254,Z1254⟩,⟨(R (R Z2056 u8 8) u56 56),Z5954,(R (R Z2056 u8 8) u56 56),(R (R Z2056 u8 8) u56 56)⟩,⟨(R u60 (R u44 Z3055 44) 60),(R Z7403 u80 80),(R u60 (R u44 Z3055 44) 60),(R u60 (R u44 Z3055 44) 60)⟩⟩,⟨⟨(R (R Z614 u80 80) u108 108),Z4534,(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨Z1407,(R Z5238 u79 79),Z1407,Z1407⟩,⟨(R u45 Z2299 45),Z6250,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3405,Z7654,Z3405,Z3405⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3488,Z7846,(R u65 Z26 65)⟩,⟨Z696,(R (R (R Z4634 u56 56) u103 103) u120 120),Z696,Z696⟩,⟨(R u84 Z1444 84),(R Z5279 u79 79),(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u45 Z2333 45),(R Z6327 u80 80),(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨(R u84 Z186 84),Z3735,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z988,(R (R (R Z4809 u8 8) u56 56) u120 120),Z988,Z988⟩,⟨(R Z1628 u64 64),(R Z5560 u103 103),(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u49 Z2527 49),Z6678,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z392,Z4066,Z392,Z392⟩,⟨Z1148,(R Z4927 u79 79),Z1148,Z1148⟩,⟨Z1871,(R (R (R Z5728 u56 56) u103 103) u120 120),Z1871,Z1871⟩,⟨(R Z2786 u120 120),Z7165,(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨Z531,(R (R Z4353 u56 56) u120 120),Z531,Z531⟩,⟨Z1327,(R (R Z5098 u56 56) u120 120),Z1327,Z1327⟩,⟨(R u98 Z2171 98),Z6038,(R u98 Z2171 98),(R u98 Z2171 98)⟩,⟨(R Z3207 u125 125),(R Z7439 u80 80),(R Z3207 u125 125),(R Z3207 u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3533,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z783,Z4702,Z783,Z783⟩,⟨(R u93 Z1486 93),(R (R (R Z5308 u56 56) u79 79) u120 120),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2365 109),Z6383,(R u109 Z2365 109),(R u109 Z2365 109)⟩⟩,⟨⟨Z265,Z3811,Z265,Z265⟩,⟨(R u84 Z1032 84),(R (R (R Z4834 u8 8) u56 56) u120 120),(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5601,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2579 49),Z6776,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4106 u56 56) u120 120),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1184,Z4986,Z1184,Z1184⟩,⟨(R u98 Z1951 98),Z5769,(R u98 Z1951 98),(R u98 Z1951 98)⟩,⟨(R u60 Z2947 60),(R Z7237 u64 64),(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨(R Z563 u79 79),Z4422,(R Z563 u79 79),(R Z563 u79 79)⟩,⟨Z1355,Z5155,Z1355,Z1355⟩,⟨Z2233,Z6106,Z2233,Z2233⟩,⟨Z3306,(R Z7480 u80 80),Z3306,Z3306⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3575,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R (R Z4747 u8 8) u56 56) u120 120),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1507 29),Z5457,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u44 Z2453 44),Z6458,(R u44 Z2453 44),(R u44 Z2453 44)⟩⟩,⟨⟨Z289,Z3876,Z289,Z289⟩,⟨(R u93 Z1082 93),(R (R (R Z4864 u8 8) u56 56) u120 120),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1788,Z5641,Z1788,Z1788⟩,⟨(R u113 Z2617 113),Z6850,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z485,(R (R Z4175 u56 56) u120 120),Z485,Z485⟩,⟨(R (R (R Z1227 u8 8) u20 20) u56 56),Z5015,(R (R (R Z1227 u8 8) u20 20) u56 56),(R (R (R Z1227 u8 8) u20 20) u56 56)⟩,⟨Z1984,(R (R (R Z5824 u56 56) u103 103) u120 120),Z1984,Z1984⟩,⟨Z2997,(R Z7304 u80 80),Z2997,Z2997⟩⟩,⟨⟨(R u44 Z580 44),Z4494,(R u44 Z580 44),(R u44 Z580 44)⟩,⟨Z1383,(R (R (R Z5218 u56 56) u79 79) u120 120),Z1383,Z1383⟩,⟨(R u60 (R u44 Z2252 44) 60),Z6186,(R u60 (R u44 Z2252 44) 60),(R u60 (R u44 Z2252 44) 60)⟩,⟨Z3357,Z7542,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3644,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z934,(R (R Z4773 u8 8) u79 79),Z934,Z934⟩,⟨(R u29 Z1554 29),(R (R Z5490 u56 56) u120 120),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2505 49),Z6582,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R Z323 u8 8),(R Z4006 u8 8),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1114,(R Z4904 u79 79),Z1114,Z1114⟩,⟨Z1828,Z5691,Z1828,Z1828⟩,⟨Z2743,Z6987,Z2743,Z2743⟩⟩,⟨⟨Z505,(R (R (R Z4239 u56 56) u79 79) u120 120),Z505,Z505⟩,⟨(R u93 Z1281 93),Z5045,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2074,(R Z5970 u80 80),Z2074,Z2074⟩,⟨(R u60 Z3067 60),(R (R Z7410 u64 64) u80 80),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨Z618,Z4547,Z618,Z618⟩,⟨Z1411,(R (R (R Z5243 u56 56) u79 79) u120 120),Z1411,Z1411⟩,⟨(R u45 Z2312 45),Z6274,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3424,Z7685,Z3424,Z3424⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3454,Z7730,(R u1 Z7 1)⟩,⟨(R u109 (R u93 Z664 93) 109),Z4582,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u60 Z1417 60),(R Z5258 u79 79),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u109 Z2318 109),(R Z6295 u80 80),(R u109 Z2318 109),(R u109 Z2318 109)⟩⟩,⟨⟨Z174,Z3672,Z174,Z174⟩,⟨(R Z959 u20 20),(R (R Z4778 u8 8) u79 79),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u29 Z1567 29),(R (R Z5517 u56 56) u120 120),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2511 113),Z6606,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R Z349 u103 103),(R Z4023 u8 8),(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1131,Z4912,Z1131,Z1131⟩,⟨(R u98 Z1845 98),(R Z5709 u103 103),(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨Z2769,(R Z7074 u80 80),Z2769,Z2769⟩⟩,⟨⟨Z510,Z4322,Z510,Z510⟩,⟨(R u93 Z1299 93),(R Z5062 u79 79),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2107,Z5994,Z2107,Z2107⟩,⟨(R u45 (R u29 Z3124 29) 45),(R Z7421 u80 80),(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩⟩,⟨⟨⟨Z35,Z3498,Z35,Z35⟩,⟨(R Z721 u80 80),Z4654,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u84 Z1453 84),(R (R Z5286 u79 79) u103 103),(R u84 Z1453 84),(R u84 Z1453 84)⟩,⟨(R u45 Z2338 45),(R Z6341 u80 80),(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨Z218,Z3759,Z218,Z218⟩,⟨(R u84 Z1020 84),(R Z4817 u8 8),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z1639,Z5572,Z1639,Z1639⟩,⟨(R u113 (R u98 Z2551 98) 113),Z6690,(R u113 (R u98 Z2551 98) 113),(R u113 (R u98 Z2551 98) 113)⟩⟩,⟨⟨Z402,Z4078,Z402,Z402⟩,⟨Z1155,(R (R (R Z4933 u56 56) u79 79) u120 120),Z1155,Z1155⟩,⟨(R u109 Z1917 109),(R (R Z5739 u56 56) u120 120),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u127 Z2828 127),(R Z7190 u80 80),(R u127 Z2828 127),(R u127 Z2828 127)⟩⟩,⟨⟨Z541,Z4374,Z541,Z541⟩,⟨Z1335,Z5125,Z1335,Z1335⟩,⟨Z2189,Z6054,Z2189,Z2189⟩,⟨(R u127 Z3245 127),(R Z7455 u80 80),(R u127 Z3245 127),(R u127 Z3245 127)⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z3547,(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨Z793,(R Z4736 u8 8),Z793,Z793⟩,⟨(R u93 Z1493 93),Z5434,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2393 45),(R Z6398 u64 64),(R u45 Z2393 45),(R u45 Z2393 45)⟩⟩,⟨⟨Z275,Z3830,Z275,Z275⟩,⟨(R u84 Z1037 84),(R Z4849 u8 8),(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨(R u98 Z1754 98),Z5612,(R u98 Z1754 98),(R u98 Z1754 98)⟩,⟨(R u49 Z2590 49),(R Z6785 u80 80),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z459,Z4130,Z459,Z459⟩,⟨Z1195,(R (R Z4998 u56 56) u120 120),Z1195,Z1195⟩,⟨Z1960,(R (R Z5779 u56 56) u120 120),Z1960,Z1960⟩,⟨Z2978,(R Z7286 u64 64),Z2978,Z2978⟩⟩,⟨⟨Z568,Z4442,Z568,Z568⟩,⟨Z1360,Z5176,Z1360,Z1360⟩,⟨(R Z2238 u108 108),Z6134,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3320,(R Z7486 u80 80),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3594,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z905 u20 20),(R Z4757 u8 8),(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R u93 Z1528 93),Z5467,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R (R Z2483 u80 80) u108 108),Z6482,(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩⟩,⟨⟨Z294,Z3923,Z294,Z294⟩,⟨Z1096,(R Z4874 u8 8),Z1096,Z1096⟩,⟨(R (R Z1812 u97 97) u103 103),Z5657,(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,⟨(R (R Z2675 u120 120) u124 124),Z6876,(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨Z492,(R Z4202 u79 79),Z492,Z492⟩,⟨(R u84 Z1233 84),Z5023,(R u84 Z1233 84),(R u84 Z1233 84)⟩,⟨Z2030,(R (R Z5843 u56 56) u120 120),Z2030,Z2030⟩,⟨(R u127 Z3037 127),Z7364,(R u127 Z3037 127),(R u127 Z3037 127)⟩⟩,⟨⟨(R u44 Z585 44),Z4515,(R u44 Z585 44),(R u44 Z585 44)⟩,⟨Z1394,(R Z5229 u79 79),Z1394,Z1394⟩,⟨(R u60 (R u44 Z2258 44) 60),Z6218,(R u60 (R u44 Z2258 44) 60),(R u60 (R u44 Z2258 44) 60)⟩,⟨Z3372,Z7559,Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3460,Z7789,(R u1 Z18 1)⟩,⟨Z685,Z4602,Z685,Z685⟩,⟨Z1425,(R Z5263 u79 79),Z1425,Z1425⟩,⟨(R u109 Z2324 109),(R Z6307 u80 80),(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z178,Z3688,Z178,Z178⟩,⟨(R u84 Z969 84),(R Z4799 u8 8),(R u84 Z969 84),(R u84 Z969 84)⟩,⟨(R u93 Z1590 93),Z5532,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2517 113),Z6654,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z380,(R (R (R Z4034 u8 8) u56 56) u120 120),Z380,Z380⟩,⟨Z1140,Z4916,Z1140,Z1140⟩,⟨Z1851,(R (R Z5713 u56 56) u120 120),Z1851,Z1851⟩,⟨Z2779,(R (R Z7081 u64 64) u80 80),Z2779,Z2779⟩⟩,⟨⟨Z518,Z4334,Z518,Z518⟩,⟨Z1310,(R Z5067 u79 79),Z1310,Z1310⟩,⟨(R u109 Z2121 109),Z6014,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R Z3182 u64 64),(R Z7429 u80 80),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3505,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z746,Z4666,Z746,Z746⟩,⟨(R u29 Z1473 29),(R Z5293 u79 79),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2358 109),(R (R Z6347 u64 64) u80 80),(R u109 Z2358 109),(R u109 Z2358 109)⟩⟩,⟨⟨(R u65 Z232 65),Z3765,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u84 Z1024 84),(R Z4826 u8 8),(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨Z1654,Z5587,Z1654,Z1654⟩,⟨(R u113 Z2555 113),(R Z6749 u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z406,Z4087,Z406,Z406⟩,⟨Z1167,Z4959,Z1167,Z1167⟩,⟨Z1940,Z5754,Z1940,Z1940⟩,⟨(R u49 Z2902 49),(R Z7200 u80 80),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z548,(R Z4390 u103 103),Z548,Z548⟩,⟨Z1345,(R Z5140 u103 103),Z1345,Z1345⟩,⟨(R u44 Z2199 44),Z6078,(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨(R u127 (R Z3259 u125 125) 127),(R Z7463 u80 80),(R u127 (R Z3259 u125 125) 127),(R u127 (R Z3259 u125 125) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3563,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z830,(R Z4740 u8 8),Z830,Z830⟩,⟨Z1500,(R (R Z5439 u56 56) u120 120),Z1500,Z1500⟩,⟨(R u127 (R u109 Z2411 109) 127),Z6426,(R u127 (R u109 Z2411 109) 127),(R u127 (R u109 Z2411 109) 127)⟩⟩,⟨⟨Z282,Z3861,Z282,Z282⟩,⟨(R u84 Z1041 84),(R Z4854 u8 8),(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨(R u98 (R Z1760 u97 97) 98),Z5619,(R u98 (R Z1760 u97 97) 98),(R u98 (R Z1760 u97 97) 98)⟩,⟨(R u113 Z2604 113),(R (R Z6792 u64 64) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z471,Z4146,Z471,Z471⟩,⟨Z1199,(R Z5004 u103 103),Z1199,Z1199⟩,⟨(R u98 Z1967 98),Z5800,(R u98 Z1967 98),(R u98 Z1967 98)⟩,⟨Z2990,(R Z7295 u80 80),Z2990,Z2990⟩⟩,⟨⟨Z573,(R (R Z4455 u56 56) u120 120),Z573,Z573⟩,⟨Z1369,(R (R Z5188 u56 56) u120 120),Z1369,Z1369⟩,⟨(R u60 (R u44 Z2245 44) 60),Z6154,(R u60 (R u44 Z2245 44) 60),(R u60 (R u44 Z2245 44) 60)⟩,⟨Z3335,Z7504,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3614,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u84 Z921 84),(R Z4763 u8 8),(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R u93 Z1532 93),Z5474,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R (R Z2487 u80 80) u108 108),Z6502,(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩⟩,⟨⟨Z298,(R Z3978 u8 8),Z298,Z298⟩,⟨Z1105,(R (R Z4881 u8 8) u103 103),Z1105,Z1105⟩,⟨(R (R Z1817 u97 97) u103 103),Z5667,(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,⟨(R u113 Z2708 113),(R Z6934 u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z498,(R Z4219 u79 79),Z498,Z498⟩,⟨Z1241,(R (R (R Z5032 u56 56) u103 103) u120 120),Z1241,Z1241⟩,⟨Z2041,(R (R Z5864 u56 56) u120 120),Z2041,Z2041⟩,⟨(R u127 Z3044 127),(R Z7398 u80 80),(R u127 Z3044 127),(R u127 Z3044 127)⟩⟩,⟨⟨Z605,Z4527,Z605,Z605⟩,⟨Z1402,(R Z5235 u79 79),Z1402,Z1402⟩,⟨(R u60 (R u44 Z2262 44) 60),Z6238,(R u60 (R u44 Z2262 44) 60),(R u60 (R u44 Z2262 44) 60)⟩,⟨Z3382,Z7625,Z3382,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3465,Z7835,(R u65 Z22 65)⟩,⟨Z693,Z4615,Z693,Z693⟩,⟨Z1440,(R Z5270 u79 79),Z1440,Z1440⟩,⟨(R u45 Z2330 45),(R Z6318 u80 80),(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨Z182,Z3713,Z182,Z182⟩,⟨Z979,(R Z4804 u8 8),Z979,Z979⟩,⟨Z1620,(R (R Z5547 u56 56) u120 120),Z1620,Z1620⟩,⟨(R u49 Z2523 49),(R Z6670 u64 64),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z386,(R Z4054 u79 79),Z386,Z386⟩,⟨Z1145,(R Z4924 u79 79),Z1145,Z1145⟩,⟨(R u98 Z1860 98),Z5720,(R u98 Z1860 98),(R u98 Z1860 98)⟩,⟨(R Z2783 u120 120),Z7139,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z528,Z4343,Z528,Z528⟩,⟨Z1321,Z5089,Z1321,Z1321⟩,⟨(R u44 Z2152 44),(R Z6026 u64 64),(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨Z3199,(R (R Z7433 u64 64) u80 80),Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3528,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z778,Z4687,Z778,Z778⟩,⟨(R u29 Z1483 29),(R (R (R Z5299 u56 56) u79 79) u120 120),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2362 109),Z6366,(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨Z247,Z3799,Z247,Z247⟩,⟨(R u84 Z1029 84),(R (R Z4830 u8 8) u103 103),(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨(R Z1658 u80 80),Z5598,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨Z2575,Z6758,Z2575,Z2575⟩⟩,⟨⟨(R u1 Z420 1),Z4099,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1180,Z4979,Z1180,Z1180⟩,⟨Z1948,(R (R (R Z5764 u56 56) u103 103) u120 120),Z1948,Z1948⟩,⟨(R u113 Z2939 113),Z7212,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R Z560 u79 79),(R (R Z4405 u56 56) u120 120),(R Z560 u79 79),(R Z560 u79 79)⟩,⟨Z1349,(R (R Z5144 u56 56) u120 120),Z1349,Z1349⟩,⟨Z2230,Z6094,Z2230,Z2230⟩,⟨(R u127 Z3293 127),(R Z7475 u80 80),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3569,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u49 (R u1 Z850 1) 49),(R Z4744 u8 8),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u29 Z1504 29),(R (R Z5450 u56 56) u120 120),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u44 Z2442 44),Z6442,(R u44 Z2442 44),(R u44 Z2442 44)⟩⟩,⟨⟨Z286,Z3873,Z286,Z286⟩,⟨(R u93 Z1070 93),(R Z4861 u8 8),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1765,(R Z5630 u103 103),Z1765,Z1765⟩,⟨(R u113 Z2614 113),Z6823,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z478,Z4162,Z478,Z478⟩,⟨(R (R Z1222 u8 8) u20 20),(R (R Z5008 u56 56) u120 120),(R (R Z1222 u8 8) u20 20),(R (R Z1222 u8 8) u20 20)⟩,⟨Z1978,(R (R Z5812 u56 56) u120 120),Z1978,Z1978⟩,⟨(R Z2994 u124 124),(R Z7301 u80 80),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z577,Z4478,Z577,Z577⟩,⟨Z1380,(R Z5213 u79 79),Z1380,Z1380⟩,⟨(R u44 Z2249 44),Z6170,(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨Z3352,Z7531,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u20 20),Z3619,(R (R Z162 u8 8) u20 20),(R (R Z162 u8 8) u20 20)⟩,⟨Z926,(R (R Z4770 u8 8) u79 79),Z926,Z926⟩,⟨(R u93 Z1536 93),(R (R (R Z5484 u56 56) u103 103) u120 120),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u49 Z2495 49),(R Z6530 u64 64),(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z315,(R Z3991 u8 8),Z315,Z315⟩,⟨Z1111,(R (R (R Z4890 u8 8) u56 56) u120 120),Z1111,Z1111⟩,⟨Z1825,(R (R (R Z5683 u56 56) u103 103) u120 120),Z1825,Z1825⟩,⟨(R u113 Z2720 113),(R (R Z6945 u64 64) u80 80),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z502,(R Z4231 u79 79),Z502,Z502⟩,⟨(R u29 Z1255 29),(R (R Z5038 u56 56) u120 120),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2067,Z5958,Z2067,Z2067⟩,⟨(R u60 (R u44 Z3060 44) 60),(R Z7406 u80 80),(R u60 (R u44 Z3060 44) 60),(R u60 (R u44 Z3060 44) 60)⟩⟩,⟨⟨(R Z615 u108 108),(R (R Z4538 u56 56) u120 120),(R Z615 u108 108),(R Z615 u108 108)⟩,⟨Z1408,(R (R Z5239 u79 79) u103 103),Z1408,Z1408⟩,⟨(R u45 Z2300 45),Z6258,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3413,Z7679,Z3413,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3489,(R Z7847 u64 64),(R u65 Z28 65)⟩,⟨Z714,(R (R (R Z4635 u56 56) u103 103) u120 120),Z714,Z714⟩,⟨Z1445,(R Z5280 u79 79),Z1445,Z1445⟩,⟨(R u45 Z2334 45),(R Z6330 u80 80),(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨(R u84 Z187 84),Z3739,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u84 Z1016 84),(R Z4811 u8 8),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R Z1629 u64 64),(R Z5561 u103 103),(R Z1629 u64 64),(R Z1629 u64 64)⟩,⟨(R u49 Z2529 49),Z6681,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z395,Z4070,Z395,Z395⟩,⟨Z1149,(R (R Z4929 u79 79) u103 103),Z1149,Z1149⟩,⟨(R u45 Z1873 45),Z5732,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2787,(R Z7173 u80 80),Z2787,Z2787⟩⟩,⟨⟨Z533,(R (R Z4354 u56 56) u120 120),Z533,Z533⟩,⟨Z1328,Z5100,Z1328,Z1328⟩,⟨(R u98 Z2179 98),(R Z6042 u80 80),(R u98 Z2179 98),(R u98 Z2179 98)⟩,⟨(R Z3208 u125 125),(R Z7441 u80 80),(R Z3208 u125 125),(R Z3208 u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3540,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z784,(R (R Z4714 u56 56) u120 120),Z784,Z784⟩,⟨(R u93 Z1487 93),Z5418,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2382,Z6386,Z2382,Z2382⟩⟩,⟨⟨Z267,Z3813,Z267,Z267⟩,⟨(R u84 Z1033 84),(R Z4836 u8 8),(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨(R u98 Z1749 98),Z5602,(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨(R u49 Z2586 49),(R Z6779 u80 80),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4107 u56 56) u120 120),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1186,(R (R Z4987 u56 56) u120 120),Z1186,Z1186⟩,⟨Z1953,(R (R Z5770 u56 56) u120 120),Z1953,Z1953⟩,⟨(R u60 Z2958 60),Z7243,(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨(R Z564 u79 79),Z4423,(R Z564 u79 79),(R Z564 u79 79)⟩,⟨Z1356,(R (R Z5161 u56 56) u120 120),Z1356,Z1356⟩,⟨Z2234,(R Z6110 u80 80),Z2234,Z2234⟩,⟨(R (R Z3316 u120 120) u124 124),(R Z7481 u80 80),(R (R Z3316 u120 120) u124 124),(R (R Z3316 u120 120) u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3578,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z4749 u8 8),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1508 29),Z5458,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R Z2459 u64 64),Z6462,(R Z2459 u64 64),(R Z2459 u64 64)⟩⟩,⟨⟨Z290,Z3877,Z290,Z290⟩,⟨(R u93 Z1083 93),(R Z4866 u8 8),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1789,(R (R Z5643 u56 56) u120 120),Z1789,Z1789⟩,⟨Z2628,Z6851,Z2628,Z2628⟩⟩,⟨⟨Z486,Z4182,Z486,Z486⟩,⟨(R u84 Z1228 84),Z5016,(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨Z1987,(R (R (R Z5828 u56 56) u103 103) u120 120),Z1987,Z1987⟩,⟨(R Z2998 u124 124),(R Z7305 u80 80),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R u44 Z581 44),(R (R Z4498 u56 56) u120 120),(R u44 Z581 44),(R u44 Z581 44)⟩,⟨Z1384,(R Z5220 u79 79),Z1384,Z1384⟩,⟨(R u44 Z2253 44),Z6198,(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨Z3359,Z7543,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u20 20),Z3645,(R (R Z166 u8 8) u20 20),(R (R Z166 u8 8) u20 20)⟩,⟨Z936,(R (R Z4774 u8 8) u79 79),Z936,Z936⟩,⟨(R u29 Z1555 29),Z5492,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2506 113),Z6586,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z329,(R Z4007 u8 8),Z329,Z329⟩,⟨Z1117,Z4908,Z1117,Z1117⟩,⟨(R u44 Z1835 44),Z5693,(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨Z2754,Z7029,Z2754,Z2754⟩⟩,⟨⟨Z506,(R Z4246 u79 79),Z506,Z506⟩,⟨(R u93 Z1286 93),(R (R Z5047 u56 56) u120 120),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R (R Z2079 u103 103) u120 120),Z5974,(R (R Z2079 u103 103) u120 120),(R (R Z2079 u103 103) u120 120)⟩,⟨(R u60 (R u44 Z3068 44) 60),(R Z7411 u80 80),(R u60 (R u44 Z3068 44) 60),(R u60 (R u44 Z3068 44) 60)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4555,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1412,(R Z5245 u79 79),Z1412,Z1412⟩,⟨(R u109 Z2313 109),Z6278,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3427,(R Z7686 u64 64),Z3427,Z3427⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36213 ok36213)
