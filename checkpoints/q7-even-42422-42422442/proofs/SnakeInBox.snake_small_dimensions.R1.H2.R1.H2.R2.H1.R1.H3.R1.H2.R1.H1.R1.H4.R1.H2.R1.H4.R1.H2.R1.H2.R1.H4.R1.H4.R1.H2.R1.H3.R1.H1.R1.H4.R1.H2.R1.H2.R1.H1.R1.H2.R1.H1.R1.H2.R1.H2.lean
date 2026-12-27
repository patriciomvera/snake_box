import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1
import Mathlib
namespace Q7.Orbit012347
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
def fstPort (b : Bool) : Nat := if b then 0 else 42
def sndPort (b : Bool) : Nat := if b then 48 else 44
def common (b : Bool) : List Nat := if b then [16,32] else [40,46]
def exclL (b : Bool) : List Nat := if b then [1,2,4,8] else [10,34,43,58]
def exclR (b : Bool) : List Nat := if b then [49,50,52,56] else [12,36,45,60]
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

-- A reusable local statement. The two lists of six distinct neighbors
-- certify the decomposition directly, without choosing a cube isometry.
def neighborhood (x : Nat) (ns : List Nat) : Prop :=
  ns.Nodup ∧ ns.length = 6 ∧ ∀ y ∈ ns, adjacent x y
instance (x ns) : Decidable (neighborhood x ns) := by unfold neighborhood; infer_instance

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem exclusive_demand (w : List Nat) (x y : Nat) (shared left right : List Nat)
    (nx : neighborhood x (shared ++ left)) (ny : neighborhood y (shared ++ right))
    (dx : w.countP (adjacent x) ≤ 2) (dy : w.countP (adjacent y) ≤ 2) :
    4 - missing w shared ≤ missing w left ∧
    4 - missing w shared ≤ missing w right := by
  have a := demand w _ x nx dx
  have c := demand w _ y ny dy
  rw [missing_append] at a c
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pair_geometry (b : Bool) :
    odd6 (fstPort b) = odd6 (sndPort b) ∧
    (List.range 6).countP (fstPort b ^^^ sndPort b).testBit = 2 ∧
    (common b).length = 2 ∧ (exclL b).length = 4 ∧ (exclR b).length = 4 ∧
    (region b).Nodup ∧
    neighborhood (fstPort b) (common b ++ exclL b) ∧
    neighborhood (sndPort b) (common b ++ exclR b) := by
  cases b <;> decide

structure PoolCut (w : List Nat) (b : Bool) : Prop where
  eight : missing w (columns b) = 8
  left : 4 - missing w (common b) ≤ missing w (exclL b)
  right : 4 - missing w (common b) ≤ missing w (exclR b)
  outer : missing w (outside b) ≤ missing w (common b)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0,42,44,48], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
  have eight := balanceBoth w bounds nd size pairs b
  obtain ⟨_,_,_,_,_,_,nx,ny⟩ := pair_geometry b
  obtain ⟨dl,dr⟩ := exclusive_demand w _ _ _ _ _ nx ny
    (degree _ (by cases b <;> decide)) (degree _ (by cases b <;> decide))
  have sub : region b ++ outside b ⊆ columns b := by cases b <;> decide
  have nod : (region b ++ outside b).Nodup := by cases b <;> decide
  have bound : missing w (region b ++ outside b) ≤ missing w (columns b) := by
    apply List.Nodup.length_le_of_subset (nod.sublist List.filter_sublist)
    intro x hx
    obtain ⟨m,u⟩ := List.mem_filter.mp hx
    exact List.mem_filter.mpr ⟨sub m,u⟩
  simp only [region,missing_append] at bound
  exact ⟨eight,dl,dr,by omega⟩
end Q7.Orbit012347
namespace Q7.Orbit012347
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

end Q7.Orbit012347
namespace Cert012347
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
end Cert012347
namespace Cert012347
open Q7.Orbit012347
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,42,44,48]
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
  if b then [7,11,13,14,19,21,22,25,26,28,31,35,37,38,41,47,55,59,61,62]
  else [3,5,6,9,15,17,18,20,23,24,27,29,30,33,39,51,53,54,57,63]
def which (s t x : Nat) := if x = 16 ∨ x = 40 then s else t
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
end Cert012347
namespace Q7.Orbit012347
open Cert012347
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
end Q7.Orbit012347
namespace Q7.Orbit012347
open Cert012347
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
end Q7.Orbit012347
namespace Q7.Orbit012347
open Cert012347
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 42 44 48 = [0,1,2,3,4,7] := by decide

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
end Q7.Orbit012347
namespace Q7.Orbit012347
open Cert012347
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,42,44,48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit012347
open Q7.Orbit012347 Cert012347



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
private def s30797 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 13087260707) (lf 57349) (lf 57349)) (node (lf 130854635749518) (lf 7084387477402337886232) (lf 130854635749518) (lf 130854635749518)) (node (lf 44535523156041) (lf 1004403883382341674) (lf 44535523156041) (lf 44535523156041)) (node (lf 13503584177088541573222) (lf 1099008059235991572) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 1138699) (lf 1080971124227833896) (lf 1138699) (lf 1138699)) (node (lf 3825541145) (lf 864777998329970718) (lf 3825541145) (lf 3825541145)) (node (lf 2023641) (lf 846767998537875464) (lf 2023641) (lf 2023641)) (node (lf 2023607) (lf 1153049059365027882) (lf 2023607) (lf 2023607))) (node (node (lf 12416393367) (lf 1080980471888609364) (lf 12416393367) (lf 12416393367)) (node (lf 175926222979120) (lf 8265096202707324796972) (lf 175926222979120) (lf 175926222979120)) (node (lf 1810637) (lf 134148203380748) (lf 1810637) (lf 1810637)) (node (lf 3178765) (lf 1062952878501363768) (lf 3178765) (lf 3178765))) (node (node (lf 10847144912192639614982) (lf 1008908580776837178) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 128107668906181) (lf 7822347334334842257472) (lf 128107668906181) (lf 128107668906181)) (node (lf 15503777959) (lf 140753058463756) (lf 15503777959) (lf 15503777959)) (node (lf 3490125) (lf 1153052362329145452) (lf 3490125) (lf 3490125)))) (node (node (node (lf 873778601320824964) (lf 105562780491840) (lf 873778601320824964) (lf 873778601320824964)) (node (lf 133602945163411) (lf 7822320290746845429784) (lf 133602945163411) (lf 133602945163411)) (node (lf 114912858284177) (lf 1062972119552196658) (lf 114912858284177) (lf 114912858284177)) (node (lf 62129722695761) (lf 1153022670817132582) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1171471) (lf 954870335600754742) (lf 1171471) (lf 1171471)) (node (lf 105016045559987) (lf 1008893186406088734) (lf 105016045559987) (lf 105016045559987)) (node (lf 6510288921) (lf 1098953083654111240) (lf 6510288921) (lf 6510288921)) (node (lf 17248755897) (lf 1062950674377408560) (lf 17248755897) (lf 17248755897))) (node (node (lf 12550627467) (lf 954846693550620696) (lf 12550627467) (lf 12550627467)) (node (lf 1663171) (lf 864791192469504054) (lf 1663171) (lf 1663171)) (node (lf 9445746397716005191888) (lf 936842186350477324) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3490079) (lf 1153051259327840312) (lf 3490079) (lf 3490079))) (node (node (lf 57727112241161) (lf 927853683088670796) (lf 57727112241161) (lf 57727112241161)) (node (lf 15772278987) (lf 8265096218100487585864) (lf 15772278987) (lf 15772278987)) (node (lf 132506789388489) (lf 7674674275065304383502) (lf 132506789388489) (lf 132506789388489)) (lf 3440993))) (node (node (node (lf 10134560903) (lf 131954482741360) (lf 10134560903) (lf 10134560903)) (node (lf 93696104730989123407855654) (lf 6862945487022662680606) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 8855446076609906966672) (lf 17181597884) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 141303419347153) (lf 103365501911082) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 9731956873) (lf 1008908577555374138) (lf 9731956873) (lf 9731956873)) (node (lf 9224227823600260169882) (lf 7600923341861002149928) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 679963) (lf 882808890184990728) (lf 679963) (lf 679963)) (node (lf 208915397509228) (lf 1044949469739221040) (lf 208915397509228) (lf 208915397509228))) (node (node (lf 1581215) (lf 774711504548495400) (lf 1581215) (lf 1581215)) (node (lf 125907840311429) (lf 7527136375461634375738) (lf 125907840311429) (lf 125907840311429)) (node (lf 1925315) (lf 882803388063301644) (lf 1925315) (lf 1925315)) (node (lf 3309873) (lf 1071971073140834384) (lf 3309873) (lf 3309873))) (node (node (lf 90068884532266470469812234) (lf 6346391613663047041048) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 130306960662733) (lf 122604673466376) (lf 130306960662733) (lf 130306960662733)) (node (lf 16846282987) (lf 1044928579017981972) (lf 16846282987) (lf 16846282987)) (lf 3309933))) (node (node (node (lf 9740205152083657170950) (lf 878301993499017246) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 135802505322663) (lf 8264961087021922041886) (lf 135802505322663) (lf 135802505322663)) (node (lf 990910679573217476) (lf 936823494652559368) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 9224480056519836713138) (lf 1153022671085568042) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10268893331) (lf 1008916280780783688) (lf 10268893331) (lf 10268893331)) (node (lf 69823216672799) (lf 1008898683964227624) (lf 69823216672799) (lf 69823216672799)) (node (lf 2056395) (lf 1153049057083326472) (lf 2056395) (lf 2056395)) (node (lf 141303352131776) (lf 140750106279986) (lf 141303352131776) (lf 141303352131776))) (node (node (lf 319523) (lf 954857688666898476) (lf 319523) (lf 319523)) (node (lf 40136939708425) (lf 927843786276061242) (lf 40136939708425) (lf 40136939708425)) (node (lf 1941733) (lf 114361826410508) (lf 1941733) (lf 1941733)) (node (lf 3473729) (lf 1153035866970128452) (lf 3473729) (lf 3473729))) (node (node (lf 15906349229) (lf 7600815246673852039192) (lf 15906349229) (lf 15906349229)) (node (lf 100949364644900102929432590) (lf 134154579509260) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 132507057823917) (lf 855785088431357972) (lf 132507057823917) (lf 132507057823917)) (lf 3391869)))) (node (node (node (node (lf 548875) (lf 86871082819614) (lf 548875) (lf 548875)) (node (lf 62126769446953) (lf 8264979098121896673304) (lf 62126769446953) (lf 62126769446953)) (node (lf 62127843434569) (lf 1098994318964588586) (lf 62127843434569) (lf 62127843434569)) (node (lf 132507192058063) (lf 8707628905994274553894) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 11476787339) (lf 878307491996762156) (lf 11476787339) (lf 11476787339)) (node (lf 101717107875993) (lf 8265042151815214858270) (lf 101717107875993) (lf 101717107875993)) (node (lf 1728663) (lf 765686706665242632) (lf 1728663) (lf 1728663)) (node (lf 16577896681) (lf 828760191729549360) (lf 16577896681) (lf 16577896681))) (node (node (lf 1269787) (lf 1080987068958376032) (lf 1269787) (lf 1269787)) (node (lf 17248559295) (lf 1008900882987483180) (lf 17248559295) (lf 17248559295)) (node (lf 778271) (lf 801731996492808204) (lf 778271) (lf 778271)) (node (lf 3326221) (lf 7674728341350577111096) (lf 3326221) (lf 3326221))) (node (node (lf 100616656707719) (lf 918839886764146752) (lf 100616656707719) (lf 100616656707719)) (node (lf 8560262142083443769540) (lf 8855392024062220468288) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 62129454227529) (lf 140753461166092) (lf 62129454227529) (lf 62129454227529)) (lf 3391829))) (node (node (node (lf 4630585349) (lf 109964250185800) (lf 4630585349) (lf 4630585349)) (node (lf 133053390676114) (lf 8265060162915189489688) (lf 133053390676114) (lf 133053390676114)) (node (lf 123709085556937) (lf 1044957721445335096) (lf 123709085556937) (lf 123709085556937)) (node (lf 13577312605488510992464) (lf 1044938478783889446) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 1216014781350232070) (lf 107214598553654) (lf 1216014781350232070) (lf 1216014781350232070)) (node (lf 138001394393267) (lf 7822194198753371848744) (lf 138001394393267) (lf 138001394393267)) (node (lf 1777877) (lf 7674647250169005228040) (lf 1777877) (lf 1777877)) (node (lf 1153056760913395896) (lf 104466221613104) (lf 1153056760913395896) (lf 1153056760913395896))) (node (node (lf 1302559) (lf 756691608480841758) (lf 1302559) (lf 1302559)) (node (lf 55531042054213) (lf 900819989488533558) (lf 55531042054213) (lf 55531042054213)) (node (lf 876647) (lf 140748897206284) (lf 876647) (lf 876647)) (node (lf 3227943) (lf 1044939579771912254) (lf 3227943) (lf 3227943))) (node (node (lf 57728185999369) (lf 112159850741836) (lf 57728185999369) (lf 57728185999369)) (node (lf 1679437) (lf 1080973870188331080) (lf 1679437) (lf 1679437)) (node (lf 132506789159081) (lf 1098981672701820942) (lf 132506789159081) (lf 132506789159081)) (lf 3539297))) (node (node (node (lf 11208351879) (lf 878301993096364056) (lf 11208351879) (lf 11208351879)) (node (lf 101717107957927) (lf 8264898036627138740254) (lf 101717107957927) (lf 101717107957927)) (node (lf 680003) (lf 1098994320709419076) (lf 680003) (lf 680003)) (node (lf 1085498367919587536) (lf 140748897255466) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 114358941237384) (lf 1080971125435793466) (lf 114358941237384) (lf 114358941237384)) (node (lf 12953559213) (lf 864783495888109608) (lf 12953559213) (lf 12953559213)) (node (lf 104576584825608356753915930) (lf 1071960074534895624) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 208914994790492) (lf 1062977062656868400) (lf 208914994790492) (lf 208914994790492))) (node (node (lf 15100797081) (lf 900812294115098664) (lf 15100797081) (lf 15100797081)) (node (lf 8412670170696942895236) (lf 8855301948771138011194) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7315726437) (lf 1098976173398310924) (lf 7315726437) (lf 7315726437)) (node (lf 3359031) (lf 1099005865044639848) (lf 3359031) (lf 3359031))) (node (node (lf 129205167038635) (lf 7526983234382605828120) (lf 129205167038635) (lf 129205167038635)) (node (lf 1062963875027697860) (lf 116011094310920) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 15772246187) (lf 97859890708500) (lf 15772246187) (lf 15772246187)) (lf 3285391))) (node (node (node (lf 110512261111943) (lf 918841536971112478) (lf 110512261111943) (lf 110512261111943)) (node (lf 9076626847213796245654) (lf 7379535385880762466334) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 729159) (lf 140746615259144) (lf 729159) (lf 729159)) (node (lf 958549) (lf 1062952877561839658) (lf 958549) (lf 958549))) (node (node (lf 12282159251) (lf 927853686511222860) (lf 12282159251) (lf 12282159251)) (node (lf 12953575607) (lf 8855256905078282829868) (lf 12953575607) (lf 12953575607)) (node (lf 1810525) (lf 103363622584332) (lf 1810525) (lf 1810525)) (node (lf 3219847) (lf 8707746006181656166450) (lf 3219847) (lf 3219847))) (node (node (lf 15369347241) (lf 837769595913191478) (lf 15369347241) (lf 15369347241)) (node (lf 57729259970569) (lf 8855446063959214129210) (lf 57729259970569) (lf 57729259970569)) (node (lf 1892455) (lf 134153036005388) (lf 1892455) (lf 1892455)) (node (lf 3178821) (lf 1153051260133146692) (lf 3178821) (lf 3178821))) (node (node (lf 16040419495) (lf 7084324427007554584600) (lf 16040419495) (lf 16040419495)) (node (lf 114912858267791) (lf 116009885581332) (lf 114912858267791) (lf 114912858267791)) (node (lf 1080994218402152620) (lf 1098979471933243412) (lf 1080994218402152620) (lf 1080994218402152620)) (lf 3539325)))) (node (node (node (node (lf 1204357) (lf 94567664025635) (lf 1204357) (lf 1204357)) (node (lf 1369155863667154984) (lf 7527136356769936703512) (lf 1369155863667154984) (lf 1369155863667154984)) (node (lf 62128917192781) (lf 122607894986800) (lf 62128917192781) (lf 62128917192781)) (node (lf 1080995317913796814) (lf 103365233475622) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 909820593553129611) (lf 1080971124496269356) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 12953526425) (lf 8265060166213724373022) (lf 12953526425) (lf 12953526425)) (node (lf 1630359) (lf 8707628889501600137224) (lf 1630359) (lf 1630359)) (node (lf 17248985321) (lf 1062947375842476080) (lf 17248985321) (lf 17248985321))) (node (node (lf 1302683) (lf 756688309945958424) (lf 1302683) (lf 1302683)) (node (lf 17248559289) (lf 8264979114614571089974) (lf 17248559289) (lf 17248559289)) (node (lf 1843297) (lf 1044926379994693644) (lf 1843297) (lf 1843297)) (node (lf 3326223) (lf 8560226100085774745656) (lf 3326223) (lf 3326223))) (node (node (lf 15503515783) (lf 1080969473349779520) (lf 15503515783) (lf 15503515783)) (node (lf 8560262142083443769480) (lf 1080969472141819968) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 108807456308923179341512744) (lf 8560036925811680657422) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3424599))) (node (node (node (lf 1122437) (lf 113259361976387) (lf 1122437) (lf 1122437)) (node (lf 7852204053) (lf 927825094578389016) (lf 7852204053) (lf 7852204053)) (node (lf 123709085556881) (lf 116011228954686) (lf 123709085556881) (lf 123709085556881)) (node (lf 132507192107241) (lf 1153029267886997542) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 10671497359) (lf 900827140340645946) (lf 10671497359) (lf 10671497359)) (node (lf 105015911211163) (lf 8264961092519480180776) (lf 105015911211163) (lf 105015911211163)) (node (lf 1777865) (lf 1153019370268934152) (lf 1777865) (lf 1777865)) (node (lf 2056315) (lf 129754989428784) (lf 2056315) (lf 2056315))) (node (node (lf 10551960982613777399822) (lf 864777999537930270) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 97926681115941660810297348) (lf 927841587252805686) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1892581) (lf 107756703318028) (lf 1892581) (lf 1892581)) (node (lf 3162411) (lf 936856487249707076) (lf 3162411) (lf 3162411))) (node (node (lf 12416524425) (lf 113259362369614) (lf 12416524425) (lf 12416524425)) (node (lf 59928820162573) (lf 8855392030659290234956) (lf 59928820162573) (lf 59928820162573)) (node (lf 7449976939) (lf 1062940778772611092) (lf 7449976939) (lf 7449976939)) (lf 3309923))) (node (node (node (lf 1122313) (lf 918841536568459288) (lf 1122313) (lf 1122313)) (node (lf 105015777091735) (lf 7822194193255813709854) (lf 105015777091735) (lf 105015777091735)) (node (lf 1728659) (lf 74768132964360) (lf 1728659) (lf 1728659)) (node (lf 1990771) (lf 8560090984400371990570) (lf 1990771) (lf 1990771))) (node (node (lf 945853788618670227) (lf 927848738507571264) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 35738356244511) (lf 8855337967672552390696) (lf 35738356244511) (lf 35738356244511)) (node (lf 2056413) (lf 1153025967338799112) (lf 2056413) (lf 2056413)) (node (lf 14093884496544902529118) (lf 1071986461069115440) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 1843353) (lf 1008898685172187176) (lf 1843353) (lf 1843353)) (node (lf 13893181639) (lf 8265042167208377647162) (lf 13893181639) (lf 13893181639)) (node (lf 7315693637) (lf 882806686598234124) (lf 7315693637) (lf 7315693637)) (node (lf 3359035) (lf 140753327587436) (lf 3359035) (lf 3359035))) (node (node (lf 1417261) (lf 8855148807692109463576) (lf 1417261) (lf 1417261)) (node (lf 1695823) (lf 14160134156) (lf 1695823) (lf 1695823)) (node (lf 7584194605) (lf 127550328537108) (lf 7584194605) (lf 7584194605)) (lf 3482023))) (node (node (node (lf 110512261177481) (lf 1080971123556745246) (lf 110512261177481) (lf 110512261177481)) (node (lf 4362543159) (lf 8264979101420431556638) (lf 4362543159) (lf 4362543159)) (node (lf 778263) (lf 765686706262409224) (lf 778263) (lf 778263)) (node (lf 2023543) (lf 1153025969620500522) (lf 2023543) (lf 2023543))) (node (node (lf 6715326495144419672198) (lf 1080976073842098252) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12819292319) (lf 7600923344060025405484) (lf 12819292319) (lf 12819292319)) (node (lf 6241820749) (lf 3221389324) (lf 6241820749) (lf 6241820749)) (node (lf 3318163) (lf 8781695112063214223410) (lf 3318163) (lf 3318163))) (node (node (lf 125355869667460) (lf 954863186225037366) (lf 125355869667460) (lf 125355869667460)) (node (lf 99135164195684672269221896) (lf 7600959383852160712768) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 7986798631) (lf 1062957271447273484) (lf 7986798631) (lf 7986798631)) (node (lf 3342661) (lf 8781713142954398154832) (lf 3342661) (lf 3342661))) (node (node (lf 12819161231) (lf 774702707247513624) (lf 12819161231) (lf 12819161231)) (node (lf 131405532717199) (lf 122608700391444) (lf 131405532717199) (lf 131405532717199)) (node (lf 1080994217999302828) (lf 1062953972912341012) (lf 1080994217999302828) (lf 1080994217999302828)) (lf 3441023)))) (node (node (node (node (lf 1597575) (lf 100065222352950) (lf 1597575) (lf 1597575)) (node (lf 7717969971) (lf 8855301930079440338968) (lf 7717969971) (lf 7717969971)) (node (lf 132505178595533) (lf 17181597744) (lf 132505178595533) (lf 132505178595533)) (node (lf 62129856946225) (lf 140748628820006) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 9887797121270128132100) (lf 900819985864613942) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 34638576115755) (lf 8265096195010743402526) (lf 34638576115755) (lf 34638576115755)) (node (lf 6510288981) (lf 103363220209672) (lf 6510288981) (lf 6510288981)) (node (lf 16443580601) (lf 103366441500720) (lf 16443580601) (lf 16443580601))) (node (node (lf 10671579283) (lf 864774701003046936) (lf 10671579283) (lf 10671579283)) (node (lf 581699) (lf 7600923349557583544374) (lf 581699) (lf 581699)) (node (lf 1585320401457348688) (lf 801734195516096524) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3522841) (lf 8781695115361749106744) (lf 3522841) (lf 3522841))) (node (node (lf 26940786663433) (lf 954873081829687368) (lf 26940786663433) (lf 26940786663433)) (node (lf 7181295691) (lf 7822347338732888768584) (lf 7181295691) (lf 7181295691)) (node (lf 132506789404873) (lf 140747018207246) (lf 132506789404873) (lf 132506789404873)) (lf 3490139))) (node (node (node (lf 1006706695) (lf 123154966773827) (lf 1006706695) (lf 1006706695)) (node (lf 34638441930775) (lf 8855446045267516456984) (lf 34638441930775) (lf 34638441930775)) (node (lf 132505178546321) (lf 127558315638888) (lf 132505178546321) (lf 132505178546321)) (node (lf 132507192074449) (lf 9003074048749571244070) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 10671480967) (lf 954865381221548067) (lf 10671480967) (lf 10671480967)) (node (lf 9224227824150620029098) (lf 7822257249148155150376) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1007709) (lf 8707691939896383438856) (lf 1007709) (lf 1007709)) (node (lf 16846315707) (lf 140750239547440) (lf 16846315707) (lf 16846315707))) (node (node (lf 12819095695) (lf 954849992085504030) (lf 12819095695) (lf 12819095695)) (node (lf 112713432342661) (lf 8855446061760190873654) (lf 112713432342661) (lf 112713432342661)) (node (lf 1925351) (lf 134148203610124) (lf 1925351) (lf 1925351)) (node (lf 3326251) (lf 1098986073835339844) (lf 3326251) (lf 3326251))) (node (node (lf 1400875) (lf 1080987065535823968) (lf 1400875) (lf 1400875)) (node (lf 114912724082885) (lf 1080976069211586636) (lf 114912724082885) (lf 114912724082885)) (node (lf 16040960235) (lf 828755793682972692) (lf 16040960235) (lf 16040960235)) (lf 3228009))) (node (node (node (lf 40134926082057) (lf 1080971123154092056) (lf 40134926082057) (lf 40134926082057)) (node (lf 105015642841239) (lf 6863008537417445982238) (lf 105015642841239) (lf 105015642841239)) (node (lf 102762089264516544363790356) (lf 801715503818178568) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16846332147) (lf 846777896424374314) (lf 16846332147) (lf 16846332147))) (node (node (lf 1237015) (lf 107215269642304) (lf 1237015) (lf 1237015)) (node (lf 69823350956063) (lf 7822347321140702724136) (lf 69823350956063) (lf 69823350956063)) (node (lf 1826971) (lf 8707800026287440527368) (lf 1826971) (lf 1826971)) (node (lf 115457101795695841518534718) (lf 140753863868464) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 12953264273) (lf 837764098355052588) (lf 12953264273) (lf 12953264273)) (node (lf 13893165191) (lf 8265060181606887161914) (lf 13893165191) (lf 13893165191)) (node (lf 15638241477) (lf 1098979471933243404) (lf 15638241477) (lf 15638241477)) (node (lf 3350935) (lf 8707746012778725933118) (lf 3350935) (lf 3350935))) (node (node (lf 59926672416781) (lf 6862945483724127797272) (lf 59926672416781) (lf 59926672416781)) (node (lf 61028197523471) (lf 122607492284428) (lf 61028197523471) (lf 61028197523471)) (node (lf 132507057873101) (lf 17180262420) (lf 132507057873101) (lf 132507057873101)) (lf 3449251))) (node (node (node (lf 7379454313395251101828) (lf 878304193193394216) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 35737953558553) (lf 7527136360068471586846) (lf 35737953558553) (lf 35737953558553)) (node (lf 103367511432038938879508502) (lf 1062924286098046984) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 7986798647) (lf 8707800044979138199594) (lf 7986798647) (lf 7986798647))) (node (node (lf 10330573011789929414664) (lf 113262784921678) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 1441187619047669808) (lf 864785694911365164) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 15101305037) (lf 107756703088652) (lf 15101305037) (lf 15101305037)) (node (lf 3211529) (lf 855787295641944120) (lf 3211529) (lf 3211529))) (node (node (lf 10846928731713944436742) (lf 864793392700719162) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 110514274869385) (lf 7822338327135587500096) (lf 110514274869385) (lf 110514274869385)) (node (lf 15638257831) (lf 1098992666072973324) (lf 15638257831) (lf 15638257831)) (node (lf 3539273) (lf 9003074085033454960744) (lf 3539273) (lf 3539273))) (node (node (lf 104465014505614) (lf 7822239225953552613400) (lf 104465014505614) (lf 104465014505614)) (node (lf 8781650092566125297806) (lf 950352991003951142) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 62129856897103) (lf 1062963868517138452) (lf 62129856897103) (lf 62129856897103)) (lf 107212987195422))))) (node (node (node (node (node (lf 90117) (lf 83572547936280) (lf 90117) (lf 90117)) (node (lf 35737416605737) (lf 7379535382582227583000) (lf 35737416605737) (lf 35737416605737)) (node (lf 53331750412365) (lf 950367284923760682) (lf 53331750412365) (lf 53331750412365)) (node (lf 13503521126143666995278) (lf 140753326931988) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 1006739467) (lf 107213659029544) (lf 1006739467) (lf 1006739467)) (node (lf 35737953443865) (lf 7527172388865490616350) (lf 35737953443865) (lf 35737953443865)) (node (lf 1777815) (lf 7674593206973476683784) (lf 1777815) (lf 1777815)) (node (lf 16577880247) (lf 9003074050948594499626) (lf 16577880247) (lf 16577880247))) (node (node (lf 12416393353) (lf 116561319805012) (lf 12416393353) (lf 12416393353)) (node (lf 106115691421881) (lf 8855392013067104190508) (lf 106115691421881) (lf 106115691421881)) (node (lf 794719) (lf 17180033036) (lf 794719) (lf 794719)) (node (lf 3195149) (lf 1098981675520393272) (lf 3195149) (lf 3195149))) (node (node (lf 12282306727) (lf 1080966174814896186) (lf 12282306727) (lf 12282306727)) (node (lf 128106595131529) (lf 8855365002464456196160) (lf 128106595131529) (lf 128106595131529)) (node (lf 9076870068535266164902) (lf 1099008059235991564) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3359055) (lf 1153055660864077932) (lf 3359055) (lf 3359055)))) (node (node (node (lf 1089541) (lf 107215269789760) (lf 1089541) (lf 1089541)) (node (lf 102266796662930) (lf 8265042148516679974936) (lf 102266796662930) (lf 102266796662930)) (node (lf 132506252353743) (lf 1004407182856798264) (lf 132506252353743) (lf 132506252353743)) (node (lf 62129722695729) (lf 855787294433984550) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 43432789794827) (lf 1008906378532012067) (lf 43432789794827) (lf 43432789794827)) (node (lf 105016045559979) (lf 1080950780444147742) (lf 105016045559979) (lf 105016045559979)) (node (lf 5973286937) (lf 140746615554056) (lf 5973286937) (lf 5973286937)) (node (lf 15638143161) (lf 1071957873766367280) (lf 15638143161) (lf 15638143161))) (node (node (lf 1548443) (lf 1008889889079164952) (lf 1548443) (lf 1548443)) (node (lf 1613893) (lf 7527172402059630149686) (lf 1613893) (lf 1613893)) (node (lf 843877) (lf 1044928579017981964) (lf 843877) (lf 843877)) (node (lf 3522847) (lf 1153052358839484472) (lf 3522847) (lf 3522847))) (node (node (lf 31339370061833) (lf 954875280852942924) (lf 31339370061833) (lf 31339370061833)) (node (lf 13893197963) (lf 8855392028460266979400) (lf 13893197963) (lf 13893197963)) (node (lf 15638241449) (lf 8707691943194918322190) (lf 15638241449) (lf 15638241449)) (lf 3473761))) (node (node (node (lf 11208302727) (lf 9664708675) (lf 11208302727) (lf 11208302727)) (node (lf 93696104730989123407855638) (lf 7084306415907579953182) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8855446076609906933904) (lf 17181409375) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 141303419314385) (lf 882798990016774186) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 114908697059465) (lf 1008913531397734458) (lf 114908697059465) (lf 114908697059465)) (node (lf 106115557187757) (lf 7822284270745919422504) (lf 106115557187757) (lf 106115557187757)) (node (lf 1007691) (lf 936852085713534984) (lf 1007691) (lf 1007691)) (node (lf 208915397509212) (lf 1062963868517138480) (lf 208915397509212) (lf 208915397509212))) (node (node (lf 1843359) (lf 819747500822282280) (lf 1843359) (lf 1843359)) (node (lf 8412670172896167502018) (lf 7600923351756606799930) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1990851) (lf 936846584397053964) (lf 1990851) (lf 1990851)) (node (lf 3326257) (lf 140751448539216) (lf 3326257) (lf 3326257))) (node (node (lf 12550774955) (lf 6862900447727854010392) (lf 12550774955) (lf 12550774955)) (node (lf 130306960629957) (lf 950352988990685192) (lf 130306960629957) (lf 130306960629957)) (node (lf 16040943819) (lf 1062942977795899412) (lf 16040943819) (lf 16040943819)) (lf 3342701))) (node (node (node (lf 9740205152083657170948) (lf 878304192522305566) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 7010591510958326464662) (lf 8855256897381701435422) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1098999269854716114) (lf 1044909887320064008) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 2007157) (lf 882808892466692138) (lf 2007157) (lf 2007157))) (node (node (lf 10671562903) (lf 1080973869248479267) (lf 10671562903) (lf 10671562903)) (node (lf 11732696719070832541726) (lf 7084369473998944649260) (lf 11732696719070832541726) (lf 11732696719070832541726)) (node (lf 1663131) (lf 9003074032256896827400) (lf 1663131) (lf 1663131)) (node (lf 3162371) (lf 1153025970157371442) (lf 3162371) (lf 3162371))) (node (node (lf 352291) (lf 1008900884195442732) (lf 352291) (lf 352291)) (node (lf 57729259986953) (lf 8265096210403906191418) (lf 57729259986953) (lf 57729259986953)) (node (lf 16443547845) (lf 127555966140428) (lf 16443547845) (lf 16443547845)) (node (lf 3506497) (lf 8707908145663846449220) (lf 3506497) (lf 3506497))) (node (node (lf 129754989961386) (lf 7822176175558769311768) (lf 129754989961386) (lf 129754989961386)) (node (lf 100949364644899552838074382) (lf 134155384815628) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 132507057627309) (lf 882806686598234132) (lf 132507057627309) (lf 132507057627309)) (lf 3416479)))) (node (node (node (node (lf 77978150488493595035746308) (lf 107212988088350) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1369129474381414440) (lf 8855274908481676066840) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 62128917192783) (lf 140752455024682) (lf 62128917192783) (lf 62128917192783)) (node (lf 16175194343) (lf 1153014974235623462) (lf 16175194343) (lf 16175194343))) (node (node (lf 13624270987) (lf 900827139401121836) (lf 13624270987) (lf 13624270987)) (node (lf 12416639145) (lf 8855337962174994251806) (lf 12416639145) (lf 12416639145)) (node (lf 1827015) (lf 6567806576947399835656) (lf 1827015) (lf 1827015)) (node (lf 16577896633) (lf 103366038798384) (lf 16577896633) (lf 16577896633))) (node (node (lf 2080595987) (lf 123158389571680) (lf 2080595987) (lf 2080595987)) (node (lf 12953559225) (lf 7084387493895012302902) (lf 12953559225) (lf 12953559225)) (node (lf 1843423) (lf 103365233393676) (lf 1843423) (lf 1843423)) (node (lf 3162383) (lf 8560172056890246201400) (lf 3162383) (lf 3162383))) (node (node (lf 127005875314855) (lf 927847086018904128) (lf 127005875314855) (lf 127005875314855)) (node (lf 7969930299079227113608) (lf 954868682575216704) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 62129453998121) (lf 140753863868428) (lf 62129453998121) (lf 62129453998121)) (lf 3473749))) (node (node (node (lf 1409392645) (lf 112159850332227) (lf 1409392645) (lf 1409392645)) (node (lf 3825623061) (lf 8855355973274968883224) (lf 3825623061) (lf 3825623061)) (node (lf 132505178579145) (lf 1062965522885083192) (lf 132505178579145) (lf 132505178579145)) (node (lf 13577312605488510992432) (lf 1062952877293404198) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 9731956875) (lf 878307492936286266) (lf 9731956875) (lf 9731956875)) (node (lf 103916399583387) (lf 8264916056523206393896) (lf 103916399583387) (lf 103916399583387)) (node (lf 14564368537) (lf 8560090965708674318344) (lf 14564368537) (lf 14564368537)) (node (lf 1108019664322756792) (lf 107764756545584) (lf 1108019664322756792) (lf 1108019664322756792))) (node (node (lf 34636696870927) (lf 774706006990356510) (lf 34636696870927) (lf 34636696870927)) (node (lf 55531042086981) (lf 7822338321638029361206) (lf 55531042086981) (lf 55531042086981)) (node (lf 843843) (lf 97859890708492) (lf 843843) (lf 843843)) (node (lf 3260711) (lf 1062953978281427006) (lf 3260711) (lf 3260711))) (node (node (lf 12416524455) (lf 954876380364570702) (lf 12416524455) (lf 12416524455)) (node (lf 42336231399437) (lf 7822347340931912024140) (lf 42336231399437) (lf 42336231399437)) (node (lf 15638012073) (lf 140750105985038) (lf 15638012073) (lf 15638012073)) (lf 3195235))) (node (node (node (lf 13355835527) (lf 878304192119652376) (lf 13355835527) (lf 13355835527)) (node (lf 101717107957911) (lf 8855193846986918133790) (lf 101717107957911) (lf 101717107957911)) (node (lf 1745107) (lf 1099008065611399276) (lf 1745107) (lf 1745107)) (node (lf 1153054011731837136) (lf 6789203553321033809962) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 3422724115) (lf 107214866989114) (lf 3422724115) (lf 3422724115)) (node (lf 105565801365676) (lf 7527172394363048755240) (lf 105565801365676) (lf 105565801365676)) (node (lf 1827037) (lf 1098981672299167752) (lf 1827037) (lf 1827037)) (node (lf 69827243728959) (lf 1071984262045827120) (lf 69827243728959) (lf 69827243728959))) (node (node (lf 15100797073) (lf 918826692624613416) (lf 15100797073) (lf 15100797073)) (node (lf 8412670172895966150788) (lf 864793391492759610) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7852597349) (lf 140749434142732) (lf 7852597349) (lf 7852597349)) (node (lf 3408183) (lf 140753059151976) (lf 3408183) (lf 3408183))) (node (node (lf 12550758539) (lf 7600770210677578252312) (lf 12550758539) (lf 12550758539)) (node (lf 1062970472298815690) (lf 122608164077576) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 9224444023324234301610) (lf 101158828245012) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3342703))) (node (node (node (lf 92918464454789) (lf 927848736225869854) (lf 92918464454789) (lf 92918464454789)) (node (lf 9076653869361651826838) (lf 7527109338470707314718) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 974937) (lf 6124958618387998687240) (lf 974937) (lf 974937)) (node (lf 16443662549) (lf 1071960076816597034) (lf 16443662549) (lf 16443662549))) (node (node (lf 10671546503) (lf 954875276826345507) (lf 10671546503) (lf 10671546503)) (node (lf 12819325111) (lf 837764097147093036) (lf 12819325111) (lf 12819325111)) (node (lf 6510321749) (lf 1098956382188716044) (lf 6510321749) (lf 6510321749)) (node (lf 3227907) (lf 8560226096787239862322) (lf 3227907) (lf 3227907))) (node (node (lf 15369314437) (lf 864791193677463606) (lf 15369314437) (lf 15369314437)) (node (lf 57729796874249) (lf 1008908579568877626) (lf 57729796874249) (lf 57729796874249)) (node (lf 7449944167) (lf 17181409292) (lf 7449944167) (lf 7449944167)) (node (lf 3195205) (lf 8707908152260916215888) (lf 3195205) (lf 3195205))) (node (node (lf 12819193999) (lf 7822194189957278826520) (lf 12819193999) (lf 12819193999)) (node (lf 131405666967695) (lf 14160363540) (lf 131405666967695) (lf 131405666967695)) (node (lf 8855504637150434525356) (lf 140749836845076) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 3359103)))) (node (node (node (node (lf 1597573) (lf 94567664214060) (lf 1597573) (lf 1597573)) (node (lf 11216124835161333661736) (lf 7600923333064909127704) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 62128917192777) (lf 116011630624816) (lf 62128917192777) (lf 62128917192777)) (node (lf 1974385) (lf 1044926379994775590) (lf 1974385) (lf 1974385))) (node (node (lf 42334217674763) (lf 878304194132918326) (lf 42334217674763) (lf 42334217674763)) (node (lf 12416524441) (lf 8855355976573503766558) (lf 12416524441) (lf 12416524441)) (node (lf 2023575) (lf 1153014972222357512) (lf 2023575) (lf 2023575)) (node (lf 17248985305) (lf 1071954575231434800) (lf 17248985305) (lf 17248985305))) (node (node (lf 1269907) (lf 774702708455473176) (lf 1269907) (lf 1269907)) (node (lf 1153027620231151800) (lf 8855274924974350483510) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 12986944728738600517712) (lf 1062940778772611084) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3375385) (lf 8707800052675719594040) (lf 3375385) (lf 3375385))) (node (node (lf 1035927981128999046) (lf 105562780975168) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 8560262142083443753096) (lf 7600977402648716738632) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 13282160193960348811304) (lf 1153014972625010702) (lf 13282160193960348811304) (lf 13282160193960348811304)) (lf 3490135))) (node (node (node (lf 13221568645) (lf 113262785069134) (lf 13221568645) (lf 13221568645)) (node (lf 1499191) (lf 8265096191712208519192) (lf 1499191) (lf 1499191)) (node (lf 132505178579089) (lf 116011631607876) (lf 132505178579089) (lf 132505178579089)) (node (lf 141303419363565) (lf 8707800042780114944038) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 13892722831) (lf 918841538850160698) (lf 13892722831) (lf 13892722831)) (node (lf 138001528610987) (lf 7084387486198430908456) (lf 138001528610987) (lf 138001528610987)) (node (lf 14564270233) (lf 846777894142672904) (lf 14564270233) (lf 14564270233)) (node (lf 1040507) (lf 130854501072944) (lf 1040507) (lf 1040507))) (node (node (lf 10551960982613777367054) (lf 900806796556959774) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 97926681115943859833552900) (lf 8265096208204882935862) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1925349) (lf 114354578391052) (lf 1925349) (lf 1925349)) (node (lf 3195179) (lf 1044942878306795588) (lf 3195179) (lf 3195179))) (node (node (lf 15637881001) (lf 1008922874427998292) (lf 15637881001) (lf 15637881001)) (node (lf 59929625468997) (lf 954875279644983372) (lf 59929625468997) (lf 59929625468997)) (node (lf 7315742763) (lf 140748628738068) (lf 7315742763) (lf 7315742763)) (lf 3342691))) (node (node (node (lf 22541666164743) (lf 927848735823216664) (lf 22541666164743) (lf 22541666164743)) (node (lf 101717107859607) (lf 8264916051025648255006) (lf 101717107859607) (lf 101717107859607)) (node (lf 1744981) (lf 747672307484426248) (lf 1744981) (lf 1744981)) (node (lf 7986913395) (lf 8707664936990316838954) (lf 7986913395) (lf 7986913395))) (node (node (lf 46730922074131) (lf 954870336271843392) (lf 46730922074131) (lf 46730922074131)) (node (lf 69823350956091) (lf 900812292907139112) (lf 69823350956091) (lf 69823350956091)) (node (lf 1810587) (lf 7674728314962298044424) (lf 1810587) (lf 1810587)) (node (lf 14093884496544902398014) (lf 1099008059235991600) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 1581201) (lf 1080956279210246184) (lf 1581201) (lf 1581201)) (node (lf 15503794375) (lf 8855337977568157040698) (lf 15503794375) (lf 15503794375)) (node (lf 7852564549) (lf 936849882931986444) (lf 7852564549) (lf 7852564549)) (node (lf 3391803) (lf 1099009163579523182) (lf 3391803) (lf 3391803))) (node (node (lf 26941055131661) (lf 711652312464211992) (lf 26941055131661) (lf 26941055131661)) (node (lf 61028331806735) (lf 14965440524) (lf 61028331806735) (lf 61028331806735)) (node (lf 62129722466349) (lf 129749620228116) (lf 62129722466349) (lf 62129722466349)) (lf 3506545))) (node (node (node (lf 110512261243017) (lf 107212987940894) (lf 110512261243017) (lf 110512261243017)) (node (lf 3825655849) (lf 8855274911780210950174) (lf 3825655849) (lf 3825655849)) (node (lf 974919) (lf 74770012078088) (lf 974919) (lf 974919)) (node (lf 8523800691) (lf 7674728333653995716650) (lf 8523800691) (lf 8523800691))) (node (node (lf 1253401) (lf 112163273293900) (lf 1253401) (lf 1253401)) (node (lf 864796144299327646) (lf 7822284272944942678060) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 761941) (lf 97859890479116) (lf 761941) (lf 761941)) (node (lf 3350935) (lf 8781713126461723738162) (lf 3350935) (lf 3350935))) (node (node (lf 15302197380) (lf 1008906381753581622) (lf 15302197380) (lf 15302197380)) (node (lf 99135754527527676485877768) (lf 7822320312737077985344) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16040927463) (lf 1098986069003108364) (lf 16040927463) (lf 16040927463)) (node (lf 3408201) (lf 9003074071839315427408) (lf 3408201) (lf 3408201))) (node (node (lf 16040583335) (lf 6863008534118911098904) (lf 16040583335) (lf 16040583335)) (node (lf 131405532684431) (lf 127558314950676) (lf 131405532684431) (lf 131405532684431)) (node (lf 1957999) (lf 140750239547412) (lf 1957999) (lf 1957999)) (lf 3473791)))) (node (node (node (node (lf 1204363) (lf 107214598701110) (lf 1204363) (lf 1204363)) (node (lf 92487031319406406267060242) (lf 864774699795087384) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 114912858316945) (lf 17181696048) (lf 114912858316945) (lf 114912858316945)) (node (lf 62129856913489) (lf 8707664934791293583398) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1207006484530044938) (lf 900827140072210486) (lf 1207006484530044938) (lf 1207006484530044938)) (node (lf 34638576050203) (lf 8855392005370522796062) (lf 34638576050203) (lf 34638576050203)) (node (lf 5973385289) (lf 936823494652854280) (lf 5973385289) (lf 5973385289)) (node (lf 16443449529) (lf 882806686598234160) (lf 16443449529) (lf 16443449529))) (node (node (lf 10671579275) (lf 900803498022076440) (lf 10671579275) (lf 10671579275)) (node (lf 614467) (lf 7822284278442500816950) (lf 614467) (lf 614467)) (node (lf 1585320401457315920) (lf 828755793682972684) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3359007) (lf 1153049060304551992) (lf 3359007) (lf 3359007))) (node (node (lf 57727649128487) (lf 1008916277358231624) (lf 57727649128487) (lf 57727649128487)) (node (lf 13893214411) (lf 8265069196502723313736) (lf 13893214411) (lf 13893214411)) (node (lf 15638257865) (lf 8560090969007209201678) (lf 15638257865) (lf 15638257865)) (lf 3318163))) (node (node (node (lf 2617319431) (lf 123158389719136) (lf 2617319431) (lf 2617319431)) (node (lf 65425170178103) (lf 1008889887871205400) (lf 65425170178103) (lf 65425170178103)) (node (lf 132506252353681) (lf 129754989428819) (lf 132506252353681) (lf 132506252353681)) (node (lf 141303419363537) (lf 1153051258119880742) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 13892706439) (lf 954865381221621818) (lf 13892706439) (lf 13892706439)) (node (lf 9224227824150620029082) (lf 8264979106917989695528) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 761883) (lf 9002839845076273135624) (lf 761883) (lf 761883)) (node (lf 16846250171) (lf 1062957271447273520) (lf 16846250171) (lf 16846250171))) (node (node (lf 8191210140077751713934) (lf 1008893187614048286) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 117111478853765) (lf 1008906380545622070) (lf 117111478853765) (lf 117111478853765)) (node (lf 1990887) (lf 17180262412) (lf 1990887) (lf 1990887)) (node (lf 3178801) (lf 140750643232836) (lf 3178801) (lf 3178801))) (node (node (lf 10994520700901422022666) (lf 123154967019616) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 130306155323595) (lf 1008922873220038740) (lf 130306155323595) (lf 130306155323595)) (node (lf 16846266603) (lf 103365501861908) (lf 16846266603) (lf 16846266603)) (lf 3309929))) (node (node (node (lf 9740061028098481635332) (lf 107212585287704) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 135802505322675) (lf 7084369466302363254814) (lf 135802505322675) (lf 135802505322675)) (node (lf 102762974726248130400632852) (lf 828737101985054728) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16443662515) (lf 7674674290458467172394) (lf 16443662515) (lf 16443662515))) (node (node (lf 2080579607) (lf 918844288233209928) (lf 2080579607) (lf 2080579607)) (node (lf 34638576148511) (lf 8855364989270316662824) (lf 34638576148511) (lf 34638576148511)) (node (lf 1728715) (lf 8781587002582412951560) (lf 1728715) (lf 1728715)) (node (lf 17248952545) (lf 846777896961245234) (lf 17248952545) (lf 17248952545))) (node (node (lf 15100747921) (lf 864785696119324716) (lf 15100747921) (lf 15100747921)) (node (lf 15503777927) (lf 8855355991966666555450) (lf 15503777927) (lf 15503777927)) (node (lf 1908965) (lf 140749836845068) (lf 1908965) (lf 1908965)) (node (lf 3375425) (lf 8707908142365311565886) (lf 3375425) (lf 3375425))) (node (node (lf 12684992683) (lf 7084306412609045069848) (lf 12684992683) (lf 12684992683)) (node (lf 100949364644900102929465414) (lf 116010825220108) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 132507057873069) (lf 882803388063301652) (lf 132507057873069) (lf 132507057873069)) (lf 3187075))) (node (node (node (lf 7379454317793297612932) (lf 900827139132686376) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 31339772715033) (lf 7822284265248361283614) (lf 31339772715033) (lf 31339772715033)) (node (lf 1777875) (lf 140746615324680) (lf 1777875) (lf 1777875)) (node (lf 13798732086116386390070) (lf 9002947950159027896362) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 10330573028832560988180) (lf 1008922871206674467) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 175926223028280) (lf 7527172396562072010796) (lf 175926223028280) (lf 175926223028280)) (node (lf 1843421) (lf 114354578161676) (lf 1843421) (lf 1843421)) (node (lf 3227913) (lf 882808893406216248) (lf 3227913) (lf 3227913))) (node (node (lf 10847144912192706764834) (lf 900822189719748666) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 128107132035271) (lf 8265060184905422045248) (lf 128107132035271) (lf 128107132035271)) (node (lf 16040911047) (lf 140751447654412) (lf 16040911047) (lf 16040911047)) (node (lf 3375437) (lf 1153051262549065832) (lf 3375437) (lf 3375437))) (node (node (lf 130854635782310) (lf 8264961083723387158552) (lf 130854635782310) (lf 130854635782310)) (node (lf 8781650092566125265038) (lf 116009885630506) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 69826572574799) (lf 1062977062656868372) (lf 69826572574799) (lf 69826572574799)) (lf 107213658325027))))) (node (node (node (node (node (lf 90119) (lf 107212585435160) (lf 90119) (lf 90119)) (node (lf 62125695672361) (lf 7527109335172172431384) (lf 62125695672361) (lf 62125695672361)) (node (lf 62127843434573) (lf 1044951123436044330) (lf 62127843434573) (lf 62127843434573)) (node (lf 132507192090831) (lf 765703199339659302) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 2885787659) (lf 864785690750451747) (lf 2885787659) (lf 2885787659)) (node (lf 106115288719529) (lf 7600959365160463040542) (lf 106115288719529) (lf 106115288719529)) (node (lf 1728711) (lf 8560036922513145774088) (lf 1728711) (lf 1728711)) (node (lf 16577781943) (lf 1153051258388316202) (lf 16577781943) (lf 16577781943))) (node (node (lf 14564139161) (lf 1080987063388209187) (lf 14564139161) (lf 14564139161)) (node (lf 12953575613) (lf 954857687458938924) (lf 12953575613) (lf 12953575613)) (node (lf 778319) (lf 765703198936973324) (lf 778319) (lf 778319)) (node (lf 3244301) (lf 140750106329144) (lf 3244301) (lf 3244301))) (node (node (lf 11342766215) (lf 102264246091834) (lf 11342766215) (lf 11342766215)) (node (lf 128107668971721) (lf 927847084810944576) (lf 128107668971721) (lf 128107668971721)) (node (lf 1908841) (lf 140753326931980) (lf 1908841) (lf 1908841)) (lf 3457359))) (node (node (node (lf 872488965) (lf 109960827043875) (lf 872488965) (lf 872488965)) (node (lf 133053390700723) (lf 900803496814116888) (lf 133053390700723) (lf 133053390700723)) (node (lf 123709085573265) (lf 1004410481391730744) (lf 123709085573265) (lf 123709085573265)) (node (lf 62129722499121) (lf 882808892198256678) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 43432789794823) (lf 1008906378532118582) (lf 43432789794823) (lf 43432789794823)) (node (lf 103916399648939) (lf 7084324435803647606824) (lf 103916399648939) (lf 103916399648939)) (node (lf 15101272277) (lf 6789203534629336137736) (lf 15101272277) (lf 15101272277)) (node (lf 1153056760913527000) (lf 1098979471933243440) (lf 1153056760913527000) (lf 1153056760913527000))) (node (node (lf 1810621) (lf 1080947483117223960) (lf 1810621) (lf 1810621)) (node (lf 46734412161093) (lf 7822320307239519846454) (lf 46734412161093) (lf 46734412161093)) (node (lf 876645) (lf 1062942977795899404) (lf 876645) (lf 876645)) (node (lf 3162407) (lf 882809993186279486) (lf 3162407) (lf 3162407))) (node (node (lf 57728186064937) (lf 1008918476381487180) (lf 57728186064937) (lf 57728186064937)) (node (lf 15772246155) (lf 954873080621727816) (lf 15772246155) (lf 15772246155)) (node (lf 16175145161) (lf 1153022669206519822) (lf 16175145161) (lf 16175145161)) (lf 3490145))) (node (node (node (lf 13355786375) (lf 13087408254) (lf 13355786375) (lf 13355786375)) (node (lf 93696104730988573316399126) (lf 7379454321087469649950) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 8855446076609772716176) (lf 17181696188) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 9445818464107210014928) (lf 1044928579018031146) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 14026940559) (lf 1080966172666970147) (lf 14026940559) (lf 14026940559)) (node (lf 12953559227) (lf 8265006128515753967656) (lf 12953559227) (lf 12953559227)) (node (lf 614427) (lf 1044938476770623496) (lf 614427) (lf 614427)) (node (lf 208915397443676) (lf 1071971067906097200) (lf 208915397443676) (lf 208915397443676))) (node (node (lf 10671562897) (lf 837761899331797032) (lf 10671562897) (lf 10671562897)) (node (lf 7822338331541218279556) (lf 7822284280641524072506) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1089999768121016514) (lf 1044932977064558604) (lf 1089999768121016514) (lf 1089999768121016514)) (node (lf 3195187) (lf 1062977068025610344) (lf 3195187) (lf 3195187))) (node (node (lf 11611234443) (lf 7084261376612771282968) (lf 11611234443) (lf 11611234443)) (node (lf 8707854109071898132676) (lf 1004400582565707784) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16040943787) (lf 1098971775351734292) (lf 16040943787) (lf 16040943787)) (lf 3162479))) (node (node (node (lf 92918464454791) (lf 878307491057238046) (lf 92918464454791) (lf 92918464454791)) (node (lf 9076653869361651925158) (lf 819742002056183838) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1098997070630109380) (lf 1062924286097981448) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 958579) (lf 936852087995236394) (lf 958579) (lf 958579))) (node (node (lf 12282175639) (lf 1080973869248479299) (lf 12282175639) (lf 12282175639)) (node (lf 106115691405495) (lf 7822239236948668891180) (lf 106115691405495) (lf 106115691405495)) (node (lf 2056347) (lf 1153051256106614792) (lf 2056347) (lf 2056347)) (node (lf 3187075) (lf 7674728338052042227762) (lf 3187075) (lf 3187075))) (node (node (lf 417827) (lf 1080958478233501740) (lf 417827) (lf 417827)) (node (lf 57729796874309) (lf 8855392020763685584954) (lf 57729796874309) (lf 57729796874309)) (node (lf 2007269) (lf 129754989428748) (lf 2007269) (lf 2007269)) (node (lf 3522881) (lf 1153049061109858372) (lf 3522881) (lf 3522881))) (node (node (lf 12819194023) (lf 8264898033328603856920) (lf 12819194023) (lf 12819194023)) (node (lf 114912858300615) (lf 17181597708) (lf 114912858300615) (lf 114912858300615)) (node (lf 130307497500845) (lf 1044936275599491092) (lf 130307497500845) (lf 130307497500845)) (lf 3473789)))) (node (node (node (node (lf 1106053) (lf 92368640958504) (lf 1106053) (lf 1106053)) (node (lf 11216124835161333661736) (lf 837753102030815256) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 53331750395977) (lf 122607492284464) (lf 53331750395977) (lf 53331750395977)) (node (lf 16175194319) (lf 801731996492890150) (lf 16175194319) (lf 16175194319))) (node (node (lf 11476885643) (lf 918828887084204067) (lf 11476885643) (lf 11476885643)) (node (lf 12416639129) (lf 900806795349000222) (lf 12416639129) (lf 12416639129)) (node (lf 2023647) (lf 846770197561163784) (lf 2023647) (lf 2023647)) (node (lf 17249001705) (lf 882803388063301680) (lf 17249001705) (lf 17249001705))) (node (node (lf 2080595979) (lf 131954482593904) (lf 2080595979) (lf 2080595979)) (node (lf 141300197728441) (lf 7379535399074901999670) (lf 141300197728441) (lf 141300197728441)) (node (lf 1827023) (lf 882796790993436684) (lf 1827023) (lf 1827023)) (node (lf 3211535) (lf 8707746009480191049784) (lf 3211535) (lf 3211535))) (node (node (lf 12282290311) (lf 954868683783176256) (lf 12282290311) (lf 12282290311)) (node (lf 8560226109437932765320) (lf 8855446067257749012544) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 13282160193960349040712) (lf 828740400520003598) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3490133))) (node (node (node (lf 4630618117) (lf 112163273441356) (lf 4630618117) (lf 4630618117)) (node (lf 7852204083) (lf 918817895323631640) (lf 7852204083) (lf 7852204083)) (node (lf 114912724066449) (lf 1062972119954849848) (lf 114912724066449) (lf 114912724066449)) (node (lf 13577312605488510795824) (lf 1098981674312433702) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 9731956871) (lf 900822184887795747) (lf 9731956871) (lf 9731956871)) (node (lf 138001394393259) (lf 774711503340535848) (lf 138001394393259) (lf 138001394393259)) (node (lf 15101272265) (lf 8707664918298619166728) (lf 15101272265) (lf 15101272265)) (node (lf 1153056760108089528) (lf 114361826410544) (lf 1153056760108089528) (lf 1153056760108089528))) (node (node (lf 10551960965571011592206) (lf 819742003264143390) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 46734412128261) (lf 8265060179407863906358) (lf 46734412128261) (lf 46734412128261)) (node (lf 876611) (lf 101158828245004) (lf 876611) (lf 876611)) (node (lf 3309863) (lf 1071961177536184382) (lf 3309863) (lf 3309863))) (node (node (lf 11342766217) (lf 1008919575893114958) (lf 11342766217) (lf 11342766217)) (node (lf 59928820162629) (lf 8855365009061525962828) (lf 59928820162629) (lf 59928820162629)) (node (lf 8855486620552901755048) (lf 1153051256509267982) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3228003))) (node (node (node (lf 13356032135) (lf 878307490654584856) (lf 13356032135) (lf 13356032135)) (node (lf 135802102669491) (lf 756691607272882206) (lf 135802102669491) (lf 135802102669491)) (node (lf 1728707) (lf 1099008066416705644) (lf 1728707) (lf 1728707)) (node (lf 1153054011731804368) (lf 846774597889441834) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 12013723795) (lf 900827140743299136) (lf 12013723795) (lf 12013723795)) (node (lf 1564735) (lf 7822320299542938452008) (lf 1564735) (lf 1564735)) (node (lf 1810643) (lf 140750105935880) (lf 1810643) (lf 1810643)) (node (lf 69827243663423) (lf 1099005860212703280) (lf 69827243663423) (lf 69827243663423))) (node (node (lf 1253521) (lf 927833891879370792) (lf 1253521) (lf 1253521)) (node (lf 1630279) (lf 7600959380553625829434) (lf 1630279) (lf 1630279)) (node (lf 7047258181) (lf 103366441500684) (lf 7047258181) (lf 7047258181)) (node (lf 3424567) (lf 1071986466303623276) (lf 3424567) (lf 3424567))) (node (node (lf 15772115115) (lf 7822131139562495524888) (lf 15772115115) (lf 15772115115)) (node (lf 1062970472097464516) (lf 1044957718224109576) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 1941613) (lf 12616859668) (lf 1941613) (lf 1941613)) (lf 3375473))) (node (node (node (lf 110511187370117) (lf 954870333990141982) (lf 110511187370117) (lf 110511187370117)) (node (lf 9076653868811560468630) (lf 7600896314765679738910) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 729111) (lf 7674485120582419595272) (lf 729111) (lf 729111)) (node (lf 16443547861) (lf 1098981674580869162) (lf 16443547861) (lf 16443547861))) (node (node (lf 12282224791) (lf 954875276826345539) (lf 12282224791) (lf 12282224791)) (node (lf 105015911309471) (lf 7379562415175108132908) (lf 105015911309471) (lf 105015911309471)) (node (lf 6510321741) (lf 91262015406092) (lf 6510321741) (lf 6510321741)) (node (lf 3252619) (lf 8707800049377184710706) (lf 3252619) (lf 3252619))) (node (node (lf 11544100996) (lf 900819990696493110) (lf 11544100996) (lf 11544100996)) (node (lf 57730333745161) (lf 1080966173606936634) (lf 57730333745161) (lf 57730333745161)) (node (lf 7047274535) (lf 140750239547404) (lf 7047274535) (lf 7047274535)) (node (lf 3227973) (lf 8781695128555888640080) (lf 3227973) (lf 3227973))) (node (node (lf 16040583339) (lf 8264916047727113371672) (lf 16040583339) (lf 16040583339)) (node (lf 131405532717255) (lf 14965669908) (lf 131405532717255) (lf 131405532717255)) (node (lf 1080994218401956012) (lf 129754989428756) (lf 1080994218401956012) (lf 1080994218401956012)) (lf 3383707)))) (node (node (node (node (lf 1138823) (lf 107213927612460) (lf 1138823) (lf 1138823)) (node (lf 1466419) (lf 7822284261949826400280) (lf 1466419) (lf 1466419)) (node (lf 114912858317001) (lf 134154579509296) (lf 114912858317001) (lf 114912858317001)) (node (lf 62129856946281) (lf 1062940778772693030) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1206988890263601156) (lf 878307492667850806) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 864792845495894168) (lf 918821193858514974) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 9076798002143725928598) (lf 801715503818473480) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 17248985273) (lf 1098976173398310960) (lf 17248985273) (lf 17248985273))) (node (node (lf 1269899) (lf 819738704729260056) (lf 1269899) (lf 1269899)) (node (lf 1597507) (lf 837769594705231926) (lf 1597507) (lf 1597507)) (node (lf 12986944728738600517712) (lf 1098969576328445964) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3408153) (lf 8781587028970692018232) (lf 3408153) (lf 3408153))) (node (node (lf 1384489) (lf 918844284810657864) (lf 1384489) (lf 1384489)) (node (lf 1663051) (lf 8855355999663247949896) (lf 1663051) (lf 1663051)) (node (lf 13282160193960214593576) (lf 828740400520232974) (lf 13282160193960214593576) (lf 13282160193960214593576)) (lf 3359067))) (node (node (node (lf 1613957) (lf 116557896908835) (lf 1613957) (lf 1613957)) (node (lf 34638441930803) (lf 8855392002071987912728) (lf 34638441930803) (lf 34638441930803)) (node (lf 132506252353737) (lf 122608701374532) (lf 132506252353737) (lf 132506252353737)) (node (lf 132507192107217) (lf 1153035864956862502) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 10671480971) (lf 927843783054671907) (lf 10671480971) (lf 10671480971)) (node (lf 102816351084699) (lf 7379535391378320605224) (lf 102816351084699) (lf 102816351084699)) (node (lf 1777817) (lf 7674674271766769500168) (lf 1777817) (lf 1777817)) (node (lf 1007675) (lf 134153036005424) (lf 1007675) (lf 1007675))) (node (node (lf 10671546511) (lf 918821195066474526) (lf 10671546511) (lf 10671546511)) (node (lf 117111747322053) (lf 8855392018564662329398) (lf 117111747322053) (lf 117111747322053)) (node (lf 1990885) (lf 127550328537100) (lf 1990885) (lf 1990885)) (node (lf 3244331) (lf 1062957276816310340) (lf 3244331) (lf 3244331))) (node (node (lf 15637749897) (lf 1080980468466057300) (lf 15637749897) (lf 15637749897)) (node (lf 59928551661581) (lf 8855446073854818779212) (lf 59928551661581) (lf 59928551661581)) (node (lf 7449960491) (lf 93461709930516) (lf 7449960491) (lf 7449960491)) (lf 3178857))) (node (node (node (lf 40133852209159) (lf 954870333587488792) (lf 40133852209159) (lf 40133852209159)) (node (lf 135802102669479) (lf 8855211861385427648542) (lf 135802102669479) (lf 135802102669479)) (node (lf 64327135043605) (lf 765686706262343688) (lf 64327135043605) (lf 64327135043605)) (node (lf 7852679219) (lf 9002812842170206535722) (lf 7852679219) (lf 7852679219))) (node (node (lf 1677893637) (lf 1008913531800387648) (lf 1677893637) (lf 1677893637)) (node (lf 35738356211743) (lf 7822338313941447966760) (lf 35738356211743) (lf 35738356211743)) (node (lf 1827019) (lf 1153029265873731592) (lf 1827019) (lf 1827019)) (node (lf 14093884496544365527102) (lf 140753326932016) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 1843345) (lf 92368641441832) (lf 1843345) (lf 1843345)) (node (lf 13490512007) (lf 900822188511789114) (lf 13490512007) (lf 13490512007)) (node (lf 15906709733) (lf 1044936275599491084) (lf 15906709733) (lf 15906709733)) (node (lf 3506491) (lf 140753461805166) (lf 3506491) (lf 3506491))) (node (node (lf 59926672416811) (lf 6346436649659320827928) (lf 59926672416811) (lf 59926672416811)) (node (lf 43435743043599) (lf 116009885581324) (lf 43435743043599) (lf 43435743043599)) (node (lf 7315497005) (lf 130849266073620) (lf 7315497005) (lf 7315497005)) (lf 3252619))) (node (node (node (lf 6198790635083801870468) (lf 837761893560287267) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 3825655833) (lf 837756400565698590) (lf 3825655833) (lf 3825655833)) (node (lf 581655) (lf 828737101985120264) (lf 581655) (lf 581655)) (node (lf 8523800679) (lf 8707746001783609655338) (lf 8523800679) (lf 8523800679))) (node (node (lf 31337759285257) (lf 954876383787122766) (lf 31337759285257) (lf 31337759285257)) (node (lf 1581121) (lf 8265006130714777223212) (lf 1581121) (lf 1581121)) (node (lf 761933) (lf 101158828015628) (lf 761933) (lf 761933)) (node (lf 3547567) (lf 9003074055346641010738) (lf 3547567) (lf 3547567))) (node (node (lf 15302230148) (lf 1080963975791640630) (lf 15302230148) (lf 15302230148)) (node (lf 114912455614661) (lf 8265042170506912530496) (lf 114912455614661) (lf 114912455614661)) (node (lf 16577798375) (lf 140750642249740) (lf 16577798375) (lf 16577798375)) (node (lf 3424585) (lf 1153051260938453072) (lf 3424585) (lf 3424585))) (node (node (lf 16040386703) (lf 7084369463003828371480) (lf 16040386703) (lf 16040386703)) (node (lf 8781650092566125297862) (lf 129756532932628) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 69826572574827) (lf 936856480001851412) (lf 69826572574827) (lf 69826572574827)) (lf 3506559)))) (node (node (node (node (lf 1597579) (lf 102264245608506) (lf 1597579) (lf 1597579)) (node (lf 102816619585683) (lf 7527172385566955733016) (lf 102816619585683) (lf 102816619585683)) (node (lf 123709085573321) (lf 950367285460631602) (lf 123709085573321) (lf 123709085573321)) (node (lf 62129856913457) (lf 846777896155938854) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 9887797121270128132100) (lf 918841538581725238) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 11585104751532957909018) (lf 954849990877544478) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 5973385241) (lf 1044909887320358920) (lf 5973385241) (lf 5973385241)) (node (lf 17248887001) (lf 936849882931986480) (lf 17248887001) (lf 17248887001))) (node (node (lf 12550660251) (lf 918817896531591192) (lf 12550660251) (lf 12550660251)) (node (lf 1614019) (lf 8265006136212335362102) (lf 1614019) (lf 1614019)) (node (lf 17248821465) (lf 103365501861900) (lf 17248821465) (lf 17248821465)) (node (lf 3408159) (lf 8781713129760258621496) (lf 3408159) (lf 3408159))) (node (node (lf 31338833174537) (lf 1080973871396290632) (lf 31338833174537) (lf 31338833174537)) (node (lf 15772262603) (lf 8855365006862502707272) (lf 15772262603) (lf 15772262603)) (node (lf 15638257833) (lf 8707664921597154050062) (lf 15638257833) (lf 15638257833)) (lf 3375457))) (node (node (node (lf 2617368583) (lf 131951059927075) (lf 2617368583) (lf 2617368583)) (node (lf 34638307680295) (lf 1080947481909264408) (lf 34638307680295) (lf 34638307680295)) (node (lf 8855446076609906966728) (lf 129754989428831) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 141303419347177) (lf 801734195516145706) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 13892837519) (lf 954870335869190202) (lf 13892837519) (lf 13892837519)) (node (lf 9224227824150619963546) (lf 837761898123837480) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 680011) (lf 1153022668803866632) (lf 680011) (lf 680011)) (node (lf 138004951548090) (lf 1098986069003108400) (lf 138004951548090) (lf 138004951548090))) (node (node (lf 1302681) (lf 1080950781652107294) (lf 1302681) (lf 1302681)) (node (lf 125908377247941) (lf 1080963974583681078) (lf 125908377247941) (lf 125908377247941)) (node (lf 1892547) (lf 828760191729549324) (lf 1892547) (lf 1892547)) (node (lf 3211569) (lf 1044949475376562256) (lf 3211569) (lf 3211569))) (node (node (lf 10994736881380184383522) (lf 131951060041840) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 130305886871749) (lf 1080980467258097748) (lf 130305886871749) (lf 130305886871749)) (node (lf 15906726091) (lf 882798990016725012) (lf 15906726091) (lf 15906726091)) (lf 3342697))) (node (node (node (lf 9740205152082650513412) (lf 878294296917508126) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 100617327796375) (lf 7379517371482252951582) (lf 100617327796375) (lf 100617327796375)) (node (lf 134704738771141) (lf 103363219914760) (lf 134704738771141) (lf 134704738771141)) (node (lf 16577880243) (lf 8707691958588081111082) (lf 16577880243) (lf 16577880243))) (node (node (lf 3691192343) (lf 927851487487967304) (lf 3691192343) (lf 3691192343)) (node (lf 69823216705591) (lf 954855488435683368) (lf 69823216705591) (lf 69823216705591)) (node (lf 2056403) (lf 9002947931467330224136) (lf 2056403) (lf 2056403)) (node (lf 17248952513) (lf 8707691962986127622194) (lf 17248952513) (lf 17248952513))) (node (node (lf 15101075609) (lf 918828891647868972) (lf 15101075609) (lf 15101075609)) (node (lf 8486430125394151096454) (lf 918836587021303866) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16443613413) (lf 104466221613068) (lf 16443613413) (lf 16443613413)) (node (lf 3408193) (lf 1153049060707205182) (lf 3408193) (lf 3408193))) (node (node (lf 15906218155) (lf 7379454317788934766616) (lf 15906218155) (lf 15906218155)) (node (lf 100948774286038799349235726) (lf 122607894986764) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 130307900154029) (lf 1044932977064558612) (lf 130307900154029) (lf 130307900154029)) (lf 3219847))) (node (node (node (lf 7379454317793767399558) (lf 918841537642201128) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 4362543145) (lf 8265006123018195828766) (lf 4362543145) (lf 4362543145)) (node (lf 1827033) (lf 747672308155727880) (lf 1827033) (lf 1827033)) (node (lf 2023667) (lf 1153035865225297962) (lf 2023667) (lf 2023667))) (node (node (lf 10330573028832560988168) (lf 1008922871206674499) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 175926223028272) (lf 8265060173910305767468) (lf 175926223028272) (lf 175926223028272)) (node (lf 14832804045) (lf 127550328307724) (lf 14832804045) (lf 14832804045)) (node (lf 3293449) (lf 936852088934760504) (lf 3293449) (lf 3293449))) (node (node (lf 10847144904496058220550) (lf 918836588229263418) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 128107132035269) (lf 8855355995265201438784) (lf 128107132035269) (lf 128107132035269)) (node (lf 16040911015) (lf 1062977062656868364) (lf 16040911015) (lf 16040911015)) (node (lf 3391821) (lf 1153052362060709992) (lf 3391821) (lf 3391821))) (node (node (lf 130853293572238) (lf 8855256894083166552088) (lf 130853293572238) (lf 130853293572238)) (node (lf 8781650092016033906830) (lf 950357389318963242) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 69826438324303) (lf 1071984262045827092) (lf 69826438324303) (lf 69826438324303)) (lf 107214597963811))))) (node (node (node (node (node (lf 548871) (lf 86871082557470) (lf 548871) (lf 548871)) (node (lf 62126769446957) (lf 7822257240352062128152) (lf 62126769446957) (lf 62126769446957)) (node (lf 53331750412361) (lf 1062965521945559082) (lf 53331750412361) (lf 53331750412361)) (node (lf 16175194347) (lf 6567806593440074252326) (lf 16175194347) (lf 16175194347))) (node (node (lf 2885804043) (lf 864785690951942188) (lf 2885804043) (lf 2885804043)) (node (lf 12953526455) (lf 7822320294045380313118) (lf 12953526455) (lf 12953526455)) (node (lf 2023635) (lf 1153012773199069192) (lf 2023635) (lf 2023635)) (node (lf 17249001717) (lf 1153055656434892842) (lf 17249001717) (lf 17249001717))) (node (node (lf 972878684850667656) (lf 1080987063388209219) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 12953575609) (lf 8855446056262632734764) (lf 12953575609) (lf 12953575609)) (node (lf 1040479) (lf 91262686642188) (lf 1040479) (lf 1040479)) (node (lf 3293453) (lf 1153025970560024632) (lf 3293453) (lf 3293453))) (node (node (lf 15503532199) (lf 900825488254632000) (lf 15503532199) (lf 15503532199)) (node (lf 128107132035209) (lf 8265096213702441074752) (lf 128107132035209) (lf 128107132035209)) (node (lf 62129454243913) (lf 1099009158747635724) (lf 62129454243913) (lf 62129454243913)) (lf 3375445))) (node (node (node (lf 1409359877) (lf 109960827043907) (lf 1409359877) (lf 1409359877)) (node (lf 133053122240658) (lf 7822338305145354944536) (lf 133053122240658) (lf 133053122240658)) (node (lf 132505178595473) (lf 1004417078461595704) (lf 132505178595473) (lf 132505178595473)) (node (lf 62129454063665) (lf 936852087726800934) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1215988393071165446) (lf 1008913531129298998) (lf 1215988393071165446) (lf 1215988393071165446)) (node (lf 103916399648923) (lf 7527046293573482151976) (lf 103916399648923) (lf 103916399648923)) (node (lf 14564368585) (lf 7231925392399170682888) (lf 14564368585) (lf 14564368585)) (node (lf 1153056760913526968) (lf 140749836845104) (lf 1153056760913526968) (lf 1153056760913526968))) (node (node (lf 14765490330) (lf 83572548419608) (lf 14765490330) (lf 14765490330)) (node (lf 55530505183301) (lf 8265042165009354391606) (lf 55530505183301) (lf 55530505183301)) (node (lf 942181) (lf 1098971775351734284) (lf 942181) (lf 942181)) (node (lf 3211559) (lf 936853188714823742) (lf 3211559) (lf 3211559))) (node (node (lf 57727649128457) (lf 1080976070419546188) (lf 57727649128457) (lf 57727649128457)) (node (lf 8634004080183119200394) (lf 1008916276150272072) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16175145129) (lf 1062952875682791438) (lf 16175145129) (lf 16175145129)) (lf 3514795))) (node (node (node (lf 10134610055) (lf 878288798956634136) (lf 10134610055) (lf 10134610055)) (node (lf 105015777091763) (lf 7822176178857304195102) (lf 105015777091763) (lf 105015777091763)) (node (lf 696403) (lf 1062972120760156228) (lf 696403) (lf 696403)) (node (lf 1153054011731837160) (lf 1098971775351783466) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 14026940553) (lf 1080966172667043898) (lf 14026940553) (lf 14026940553)) (node (lf 12685107373) (lf 8855301938875533361192) (lf 12685107373) (lf 12685107373)) (node (lf 1007643) (lf 1062952875280138248) (lf 1007643) (lf 1007643)) (node (lf 1711434936395595868) (lf 140751447654448) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 12953313433) (lf 864783497096069160) (lf 12953313433) (lf 12953313433)) (node (lf 8412634141899923931268) (lf 8265006138411358617658) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1876069) (lf 1062947375842476044) (lf 1876069) (lf 1876069)) (node (lf 3227955) (lf 1071984267280367720) (lf 3227955) (lf 3227955))) (node (node (lf 15772000427) (lf 7379409281792660979736) (lf 15772000427) (lf 15772000427)) (node (lf 990906280989769924) (lf 1004403881100640264) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 16846250155) (lf 140748897206292) (lf 16846250155) (lf 16846250155)) (lf 3211631))) (node (node (node (lf 110511187370119) (lf 900827138461597726) (lf 110511187370119) (lf 110511187370119)) (node (lf 9076653869361651925142) (lf 7084387480700872769566) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1098999269653364932) (lf 1098953083653816328) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 958565) (lf 1044938479052324906) (lf 958565) (lf 958565))) (node (node (lf 10671546515) (lf 109964250038344) (lf 10671546515) (lf 10671546515)) (node (lf 12953575611) (lf 8264961094718503436332) (lf 12953575611) (lf 12953575611)) (node (lf 9224371956932425629850) (lf 1153055654153191432) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3195139) (lf 8560172053591711318066) (lf 3195139) (lf 3195139))) (node (node (lf 11611218053) (lf 94567664697388) (lf 11611218053) (lf 11611218053)) (node (lf 44535120437257) (lf 954865384040333370) (lf 44535120437257) (lf 44535120437257)) (node (lf 1876165) (lf 130854501072908) (lf 1876165) (lf 1876165)) (node (lf 3547567) (lf 9003074065242245660740) (lf 3547567) (lf 3547567))) (node (node (lf 11476983951) (lf 756688308737998872) (lf 11476983951) (lf 11476983951)) (node (lf 131405666967751) (lf 17181696012) (lf 131405666967751) (lf 131405666967751)) (node (lf 1080994218402152652) (lf 1062950674377408532) (lf 1080994218402152652) (lf 1080994218402152652)) (lf 3506557)))) (node (node (node (node (lf 1138821) (lf 107213659177000) (lf 1138821) (lf 1138821)) (node (lf 1369155862660481064) (lf 7379562404179991855128) (lf 1369155862660481064) (lf 1369155862660481064)) (node (lf 62127843418185) (lf 116010825220144) (lf 62127843418185) (lf 62127843418185)) (node (lf 16040911055) (lf 828753594659766310) (lf 16040911055) (lf 16040911055))) (node (node (lf 13624500363) (lf 918841537910636588) (lf 13624500363) (lf 13624500363)) (node (lf 12953526441) (lf 7822338308443889827870) (lf 12953526441) (lf 12953526441)) (node (lf 2023623) (lf 7674611221371986198536) (lf 2023623) (lf 2023623)) (node (lf 17249001657) (lf 1044932977064558640) (lf 17249001657) (lf 17249001657))) (node (node (lf 3959676955) (lf 711652313672171544) (lf 3959676955) (lf 3959676955)) (node (lf 17248559293) (lf 7822257256844736544822) (lf 17248559293) (lf 17248559293)) (node (lf 1826975) (lf 936839987327189004) (lf 1826975) (lf 1826975)) (node (lf 3293455) (lf 1153029269094957112) (lf 3293455) (lf 3293455))) (node (node (lf 15503646887) (lf 1008911879311720512) (lf 15503646887) (lf 15503646887)) (node (lf 8560262138234951729288) (lf 1008911878103760960) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 13282160193960349040680) (lf 1062927584632930318) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3359063))) (node (node (node (lf 4630683653) (lf 113259361976355) (lf 4630683653) (lf 4630683653)) (node (lf 7852154901) (lf 7822347312344609701912) (lf 7852154901) (lf 7852154901)) (node (lf 132506252353741) (lf 1071979319209607224) (lf 132506252353741) (lf 132506252353741)) (node (lf 13577312604388730732592) (lf 140750106181670) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 113809185431687) (lf 900822184887869498) (lf 113809185431687) (lf 113809185431687)) (node (lf 105015911276715) (lf 7084369471799921393704) (lf 105015911276715) (lf 105015911276715)) (node (lf 1843417) (lf 8781451894593591590920) (lf 1843417) (lf 1843417)) (node (lf 1153055660596461752) (lf 127555966140464) (lf 1153055660596461752) (lf 1153055660596461752))) (node (node (lf 10551960982613777399830) (lf 837756401773658142) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 97926681079912863791333380) (lf 8855355989767643299894) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 106994141370981130044981282) (lf 12616859660) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3326247) (lf 140750240579646) (lf 3326247) (lf 3326247))) (node (node (lf 15637749927) (lf 1080977169931173966) (lf 15637749927) (lf 15637749927)) (node (lf 44535388872717) (lf 8265096220299510841420) (lf 44535388872717) (lf 44535388872717)) (node (lf 1925227) (lf 91262686642196) (lf 1925227) (lf 1925227)) (lf 3260771))) (node (node (node (lf 7305658333200028598407) (lf 900827138058944536) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 105015777091751) (lf 7084324430306089467934) (lf 105015777091751) (lf 105015777091751)) (node (lf 1990867) (lf 140753327874156) (lf 1990867) (lf 1990867)) (node (lf 1153054011597586640) (lf 7231925411090868355114) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 12013756563) (lf 918841539252813888) (lf 12013756563) (lf 12013756563)) (node (lf 35738356244535) (lf 8265042157312772997160) (lf 35738356244535) (lf 35738356244535)) (node (lf 1810635) (lf 7674701293364533772296) (lf 1810635) (lf 1810635)) (node (lf 69826975227967) (lf 140753058463792) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 1581209) (lf 954855489643642920) (lf 1581209) (lf 1581209)) (node (lf 5302198343) (lf 7822320309438543102010) (lf 5302198343) (lf 5302198343)) (node (lf 7852630117) (lf 855785088431357964) (lf 7852630117) (lf 7852630117)) (node (lf 3506487) (lf 1099008064067895404) (lf 3506487) (lf 3506487))) (node (node (lf 1053944578930204810) (lf 8264852997332330070040) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 1062970472298815684) (lf 140752454746120) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 7584194637) (lf 107756703318036) (lf 7584194637) (lf 7584194637)) (lf 3457393))) (node (node (node (lf 110511187435657) (lf 1008913529518686238) (lf 110511187435657) (lf 110511187435657)) (node (lf 1515577) (lf 7822257243650597011486) (lf 1515577) (lf 1515577)) (node (lf 680007) (lf 8559928836122088685576) (lf 680007) (lf 680007)) (node (lf 134706416615636) (lf 140750106214442) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 12282159239) (lf 1008918479804039244) (lf 12282159239) (lf 12282159239)) (node (lf 12819325087) (lf 7527136367765052981292) (lf 12819325087) (lf 12819325087)) (node (lf 794717) (lf 93461307097100) (lf 794717) (lf 794717)) (node (lf 3293443) (lf 8707908135768241799218) (lf 3293443) (lf 3293443))) (node (node (lf 15302230184) (lf 918834389206007862) (lf 15302230184) (lf 15302230184)) (node (lf 99135754527527676485877828) (lf 7527172407557188288576) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 7449927719) (lf 1044942872669356044) (lf 7449927719) (lf 7449927719)) (node (lf 3293509) (lf 1153049061915164752) (lf 3293509) (lf 3293509))) (node (node (lf 16040419471) (lf 8855211858086892765208) (lf 16040419471) (lf 16040419471)) (node (lf 113813078204559) (lf 116011630624788) (lf 113813078204559) (lf 113813078204559)) (node (lf 1067481769849749676) (lf 17181409300) (lf 1067481769849749676) (lf 1067481769849749676)) (lf 3408255)))) (node (node (node (node (lf 1204359) (lf 100065222246435) (lf 1204359) (lf 1204359)) (node (lf 3959873587) (lf 8265006119719660945432) (lf 3959873587) (lf 3959873587)) (node (lf 123709085573325) (lf 134155384815664) (lf 123709085573325) (lf 123709085573325)) (node (lf 62129856946257) (lf 1098969576328527910) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 1207006482449645572) (lf 900819985864507427) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 1531963) (lf 8855364983772758523934) (lf 1531963) (lf 1531963)) (node (lf 1777753) (lf 828737101985349640) (lf 1777753) (lf 1777753)) (node (lf 16443580633) (lf 140749434142768) (lf 16443580633) (lf 16443580633))) (node (node (lf 1532059) (lf 837753103238774808) (lf 1532059) (lf 1532059)) (node (lf 565315) (lf 7527136373262611120182) (lf 565315) (lf 565315)) (node (lf 1585320401457348696) (lf 140748628738060) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3424537) (lf 8707908139066776682552) (lf 3424537) (lf 3424537))) (node (node (lf 31339370061863) (lf 927851484065415240) (lf 31339370061863) (lf 31339370061863)) (node (lf 5302231115) (lf 918844283602698312) (lf 5302231115) (lf 5302231115)) (node (lf 16175145191) (lf 103363622862862) (lf 16175145191) (lf 16175145191)) (lf 3391835))) (node (node (node (lf 1105927) (lf 116557896908867) (lf 1105927) (lf 1105927)) (node (lf 34638441930791) (lf 954846692342661144) (lf 34638441930791) (lf 34638441930791)) (node (lf 123709085524113) (lf 127557510332520) (lf 123709085524113) (lf 123709085524113)) (node (lf 141303419363561) (lf 1153049059096592422) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 13892706443) (lf 927843783054745658) (lf 13892706443) (lf 13892706443)) (node (lf 7010609527555859234970) (lf 7600896320263237877800) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 761931) (lf 8560117987306438590472) (lf 761931) (lf 761931)) (node (lf 8523833403) (lf 17181409328) (lf 8523833403) (lf 8523833403))) (node (node (lf 12819095703) (lf 927828394321231902) (lf 12819095703) (lf 12819095703)) (node (lf 125907840344261) (lf 954863185017077814) (lf 125907840344261) (lf 125907840344261)) (node (lf 1876163) (lf 129749620228108) (lf 1876163) (lf 1876163)) (node (lf 3309867) (lf 1071964476071067716) (lf 3309867) (lf 3309867))) (node (node (lf 1044936279962468488) (lf 116557897252948) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 100344827939109294114947140) (lf 1008918475173527628) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 8255266859) (lf 801734195516096532) (lf 8255266859) (lf 8255266859)) (lf 3211625))) (node (node (node (lf 40133852209157) (lf 1008913529116033048) (lf 40133852209157) (lf 40133852209157)) (node (lf 105015642841255) (lf 774706005782396958) (lf 105015642841255) (lf 105015642841255)) (node (lf 102762974726248130400632900) (lf 74770012012552) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16577896691) (lf 1153019372550635562) (lf 16577896691) (lf 16577896691))) (node (node (lf 5704458261) (lf 1080971125838446656) (lf 5704458261) (lf 5704458261)) (node (lf 69823350956087) (lf 8855355982071061905448) (lf 69823350956087) (lf 69823350956087)) (node (lf 2056415) (lf 8560226073697495678984) (lf 2056415) (lf 2056415)) (node (lf 14093884494345342271550) (lf 140753461166128) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 1843393) (lf 819749699845537836) (lf 1843393) (lf 1843393)) (node (lf 15503843527) (lf 7822338323837052616762) (lf 15503843527) (lf 15503843527)) (node (lf 16443580645) (lf 1062950674377408524) (lf 16443580645) (lf 16443580645)) (node (lf 3277119) (lf 140753864458356) (lf 3277119) (lf 3277119))) (node (node (lf 59926403964941) (lf 6715371531134182948888) (lf 59926403964941) (lf 59926403964941)) (node (lf 61028197556239) (lf 116010422517772) (lf 61028197556239) (lf 61028197556239)) (node (lf 110016382146554406048989228) (lf 134148203610132) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 3277175))) (node (node (node (lf 7379382255801213173892) (lf 837761894164414504) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 35737953558569) (lf 7379562407478526738462) (lf 35737953558569) (lf 35737953558569)) (node (lf 974871) (lf 936823494652624904) (lf 974871) (lf 974871)) (node (lf 8523800631) (lf 1153029268155433002) (lf 8523800631) (lf 8523800631))) (node (node (lf 10330428896601853558792) (lf 1008919579315667022) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 35738356228145) (lf 8855301941074556616748) (lf 35738356228145) (lf 35738356228145)) (node (lf 15101305045) (lf 12616630284) (lf 15101305045) (lf 15101305045)) (node (lf 3178761) (lf 1153051258925187122) (lf 3178761) (lf 3178761))) (node (node (lf 1368103) (lf 100065222836278) (lf 1368103) (lf 1368103)) (node (lf 128106595147973) (lf 900825487046672448) (lf 128106595147973) (lf 128106595147973)) (node (lf 15638257863) (lf 1044949469739221004) (lf 15638257863) (lf 15638257863)) (node (lf 3490121) (lf 8781713156148537688168) (lf 3490121) (lf 3490121))) (node (node (lf 16040583311) (lf 7379517368183718068248) (lf 16040583311) (lf 16040583311)) (node (lf 8191291231262545068174) (lf 129757338238996) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 62129856929871) (lf 1062957271447273492) (lf 62129856929871) (lf 62129856929871)) (lf 3539327)))) (node (node (node (node (lf 1597587) (lf 107214867136570) (lf 1597587) (lf 1597587)) (node (lf 133603213631667) (lf 7600959361861928157208) (lf 133603213631667) (lf 133603213631667)) (node (lf 132505178595529) (lf 1062965522482430002) (lf 132505178595529) (lf 132505178595529)) (node (lf 62129856716849) (lf 8560118003799113007142) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1207006484530044932) (lf 927848737836482614) (lf 1207006484530044932) (lf 1207006484530044932)) (node (lf 11585104751532957843482) (lf 8855446048566051340318) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 6510288969) (lf 1062924286098276360) (lf 6510288969) (lf 6510288969)) (node (lf 17248886969) (lf 1044936275599491120) (lf 17248886969) (lf 17248886969))) (node (node (lf 12550627475) (lf 927825095786348568) (lf 12550627475) (lf 12550627475)) (node (lf 1630403) (lf 8855301946572114755638) (lf 1630403) (lf 1630403)) (node (lf 17248821457) (lf 882798990016725004) (lf 17248821457) (lf 17248821457)) (node (lf 3473695) (lf 9003074058645175894072) (lf 3473695) (lf 3473695))) (node (node (lf 57728185999399) (lf 109960827486280) (lf 57728185999399) (lf 57728185999399)) (node (lf 13758980235) (lf 927851482857455688) (lf 13758980235) (lf 13758980235)) (node (lf 16175145189) (lf 846777894545326094) (lf 16175145189) (lf 16175145189)) (lf 3408225))) (node (node (node (lf 9597689991) (lf 131951059927107) (lf 9597689991) (lf 9597689991)) (node (lf 93694038668630720082395158) (lf 6346436652957855711262) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 8265082710607389065360) (lf 17181409363) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 132507057856721) (lf 828755793683021866) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 7600770206283894702214) (lf 1008908577555300387) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 9224218816401005428890) (lf 7527136365566029725736) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1007699) (lf 855787292420718600) (lf 1007699) (lf 1007699)) (node (lf 1711434936395595868) (lf 140750642249776) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 1302673) (lf 86871083302942) (lf 1302673) (lf 1302673)) (node (lf 117111747289221) (lf 7379562422871689527354) (lf 117111747289221) (lf 117111747289221)) (node (lf 1990891) (lf 103366038798348) (lf 1990891) (lf 1990891)) (node (lf 3244337) (lf 1062963873886077008) (lf 3244337) (lf 3244337))) (node (node (lf 10994736873683535806474) (lf 6198817661073102192664) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 130306155323589) (lf 1080987064327864416) (lf 130306155323589) (lf 130306155323589)) (node (lf 15906726059) (lf 936842186350477332) (lf 15906726059) (lf 15906726059)) (lf 3178861))) (node (node (node (lf 79791760605869319544422404) (lf 878296495940796446) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 105015642742935) (lf 7822239229252087496734) (lf 105015642742935) (lf 105015642742935)) (node (lf 9003002018649834406084) (lf 855758700151930888) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16846315699) (lf 9002839863767970807850) (lf 16846315699) (lf 16846315699))) (node (node (lf 3691241495) (lf 954873085252239432) (lf 3691241495) (lf 3691241495)) (node (lf 69823216705567) (lf 8855446054063609479208) (lf 69823216705567) (lf 69823216705567)) (node (lf 1728667) (lf 1153035862943596552) (lf 1728667) (lf 1728667)) (node (lf 17248821441) (lf 1062952878098710578) (lf 17248821441) (lf 17248821441))) (node (node (lf 1008911880251703440) (lf 927836090902626348) (lf 1008911880251703440) (lf 1008911880251703440)) (node (lf 1646665) (lf 8855364999165921312826) (lf 1646665) (lf 1646665)) (node (lf 15906676933) (lf 107764756545548) (lf 15906676933) (lf 15906676933)) (node (lf 3440961) (lf 1153051259730493502) (lf 3440961) (lf 3440961))) (node (node (lf 130304812884139) (lf 7527028270378879615000) (lf 130304812884139) (lf 130304812884139)) (node (lf 100949364644900102929465358) (lf 129757338238988) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 132507057823949) (lf 1062947375842476052) (lf 132507057823949) (lf 132507057823949)) (lf 3375485))) (node (node (node (lf 7379454317793767399556) (lf 1008913530189774888) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 4362543129) (lf 8855301933377975222302) (lf 4362543129) (lf 4362543129)) (node (lf 1777863) (lf 6789149491433807593480) (lf 1777863) (lf 1777863)) (node (lf 2023655) (lf 8707908131370195288106) (lf 2023655) (lf 2023655))) (node (node (lf 10330573028832560971784) (lf 1008922877850550356) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 1441187619047669808) (lf 8855355984270085161004) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1810645) (lf 129749619998732) (lf 1810645) (lf 1810645)) (node (lf 3326217) (lf 1044938479991849016) (lf 3326217) (lf 3326217))) (node (node (lf 88859811120682653817520134) (lf 954865385248292922) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 114912455598217) (lf 918839885556187200) (lf 114912455598217) (lf 114912455598217)) (node (lf 16577781927) (lf 1099005860212703244) (lf 16577781927) (lf 16577781927)) (node (lf 3457357) (lf 1153055660595642472) (lf 3457357) (lf 3457357))) (node (node (lf 130854635782286) (lf 819738703521300504) (lf 130854635782286) (lf 130854635782286)) (node (lf 1712209) (lf 950360687853895722) (lf 1712209) (lf 1712209)) (node (lf 69826438291535) (lf 1071986461069115412) (lf 69826438291535) (lf 69826438291535)) (lf 107214866432035))))))
set_option maxRecDepth 524288 in
private def p30797 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x335c2b6817b1ff606fa379c6f30f851cce3ed87248de3058c647901302ca32a40b18fc9191d086680985f08383326c10c81c103a240940b7456983b231820e0c219038215847ff816e838308643768cd319b216bc2f89013191e07040b9802318c202141da8fd8838308642b48cdd0be2404c64785af19b2153c3768cd31936156c66b862318c202141da8fbd03811bb601a856702e51ba62a78317005a0ed433483328be3336464d8fcf02de05b4669855b19ae31841e48623076a2bfc2f8888d03ea19222d7ccd90b6216cc66d8c8f20263f3c6698c61079207bc1da85f08ad333642b2816f02e6008c01a8c6119a616bc37485b30ad116be2d78cd88dd333642a883b50bae1f043788707013a02142b4d013191d08662b48ca9043219568118cb48b5f337c64d42198ad232a42d7821903ba326c0d98cd719b2188c2a481ab190615b40ca9009193606cc66b8cd90c4615240d58c830ada065411e8ccf200e1b9439281eb02fa00f463642199f7e06cc66b81ab190615b42b48ca9032a323c80c8ffd04321ccc374872702fa001c32a8cd90a923fd232acfff0b5f3efc0d98cd70356320c2b685691952065464d8655001e0044011803502d631846698c77062e15346619021191e40047e18fc504321cd41d483b50dda33643d6852f0b5e17ba810ccd30a9a15b455385bf039e17a41518613199e08f4804c17b1f9b40243924aa799a6318466c83c9076a3f3232acfbf0366335c0d58c830ada15a465481750a8e15842b3856519b2334c66e83170caa3fd45538c8e8e531bb43944aa782ea159c669856119b2326c63083c9076a2a9c2f84ff5a04216cc39c87b38a5e1bcc3d94fbf99363fd47df8c8e9feb07440d98cd70356320c2b6856919520654813902919b640ac0ba85330a8e15842b38565039e33646698cdd0b620c5c32a8cc30a5e0a8c3d58ccf0dd208f47fa502ba05207440d985691952326c0b58c6118ee07641178cd919ba16fc2f486950c9940a60e881ab190615a4654819503de07b46368ccf007a08f40bc87250e4e1b9437487b50dce40a40ba8023006a31846698c7701060c5c065800aa05306cc66b81ab190615b40ca8c9b0a8e158466c86230b1d409e0e88c9b001e05d4812cc610ac2076466c5023845631da1f9c31f00960fcc2bd835c8ad315a463b50218b6606f280fc5e7203b16ec2de84e699bf188c66f8cd69ffb3ff464d501b835e095c66b8ccf0c460bdc1065019a002323a80bc7250fb61cea80ac0ef04d515a62b48c8f1f92404e0ed8cc29f933f24299853519860a94807c2290036073a7e4c175001e00447e49005845214fc0e74569993615a47dfc1d318c115a62b48233200a403466e8231196a06cc66b81ab1906065464d900f0ac2159c7df8cd919a60ed463050118e76083a807c56d02ea00440118035044e3184669853f1f8a0ea41da85ef19b140362b2865b02ea00441135005832a326c0e89005196a06ac0d98c8319ae15b47ff8cd90b66152431181bd20171cc4804c6e5200f1ed42c74fff83c2330a2b4c195193615a48028fff196940160e88195193608c46618cdd03c2318466c80850b66070439886e50f6a1efc80181af19ae152431185d707520ed46698ff106be164a801c26f036e337e3488cde8ad3400465a82310ad23372800c19519363ffe0d581b31906335c2b6817b0e4e1ba43998ffd98c23f0e04281d3037515a60ca8c9b0aca196c0ba80110026008c01a822718c2334c04281d303761cc439986e50dd21c9c2b48183190515a60bd85690ade3f0c2a28cdb076a16e466c4ffb8e4e3fe63ee87329fef045c15d4ff58e4e05ea7f9cfe70e013fc618e80350ace0d1a7f7c31d006a159c1a44fed895211927f5c16102f53fa62ad816e9fcf1f6c39847458fba1d121e7c48304d50f261e784cf07913f961cf83ca9fc73e940934fe18f823f7e3cd87069fbb129c7edc4ff08c53f660e08fd78e621b947e14fd58e0a1db63ea876c9fa7196c1144fd1810a075c04e4fcf806a159c0b84fcd845632d40ba816f193606cc0d5888d19ad3f2e2e4808f039d3f261528cc29f8f159432d8229002205d2553c58502ea158466c81ef0c46192457f488d990616140cd8aa70ada2234008802302d631842f88fc5191e07bc66d861d15fe19242df85ee9f8b02147e186e50e4a1cc40bd81bb0466085c14b822319513f0e380809c9f831bb43d6852e9f7f151c2b08cd90b66188c0de8fbd8bae3eee39887db0f7d3ee61118225002214d40ba45f1819225722f6c5ed0a6617c27dbc163007a05f27dac7ed0e353ece01d856d02f93ec6285844b094a12527cec50b082e0e6c1fb43818a1a3e721bbc38106ee12527d7cfaf0c4e189478b4faf9d3e18847504fad8b8618427d5c2bf07271aec35c854482373e3409d811b00410e361c9847f07193ea62b381748b87170c2e084e69f4f12cc0834fa5822604540104fa38f3e16563f187888b27165429185929f431f8c3cf447188ee11c43694f9f8a1a0d441cd841507ed3e761a883fa9f370d44285841d07ed3e66285842909f214827cbc39b078931f663e8c97033e32727cac71b0fda1c4a7c9c6d31f231c843d387f49f1f172427342b9855602340e742b78572139415b4f8d81ce046409d4f8b85aa3e1a7c4c503093213ac28b4f8781be04ba7c2c4a10a25) (ReplayFast.packedGroup 6 0x14241708f868f1b1e9c3c647838fda1e0a07fc20912c903de07f846d01ed428e07d90790ebd117e225845ea143112c7dc509f8eca0c023e7c7d10f9d427624184930d51426e33f85970d49384e24a86a50b4a0d7263ece13035231f27fac5091fe9426616880db1fb30bec7ec9028a12f40ac3ae509585be3e4e2838f92a077141c81d50938a1e03b408e813a93ab0e6c273471b8a0613bc35989d484cb1c6c3f5812f098e1b4a131c263092609927c9cf93025d424626884d30575423e7ec82fe9faf3f5c17e4fdd8d6a409a3a5c44b1fb9090e121829d0e961d4e3f187528e931fb43a4478f8fda1e3c23c508d898e2a923b3c7d90ecd410e2858435095a14823b3c7a10a2d1d963b3876495571fcc3c2c7d10f092aa628482e11551275636990430a2d25064ea89411555422e06b80f8947f0e4c51f5089846203e2289c49f0826144a843c27f05f5421622784e6947f0bac15d82bd043e28fa841c4eb0cd24082840c6810d5141763598aa4885f13e4217852095531acc5548f868f4b1d6c3b187ed0f4e1c6c3d2905d025d40f681e80db0f5204bc391c7670e4541fe1758266a0fb090c3a6c7d90e9941ee3d090798fb21c5a83bc67f0cfa1512836c4af09f641ba805c2fb0d6e043c3ad8aad8fda402a554cf911549275655689d50d6613bc836879f0fc61f84361866915523f6e22584a91fb53fd67fa812ea0eb1f8c3f086c4a0e71d6c3b187ed0f4e1c6c3d2812f0976145a82ac2d720a93f5e7eb87eaa0ab40e481f504ba0aa1c6a7f6c44b1fd91c86390904b05f941c622584fd08c541be225846288bf0cd422f506d8a063e2428b8aa9092e41ae2258fdaa0d3140420d839b078d419e27785030eb61e743ef82fd0a32189436250658aaa17a2831c39507994186225845ea0bf1e9c3d24f959f2a03ea03fc0db205101f603e800d00fd1abe2b985550d5d41762368516928305544a0505b822e049a82cc6b50d85415e13a8242a0a7141c82950558fda1e72805c5072015414e28b879d0fda402e38d87eb201540d62839034a02712742239012a0a33e24827c2fb209b1e94825c7a70ec541260c78392a08f12c42d286aca08b1acc7c48aa520871e74820c7ed0fd540fe283867705ae1b4a7fdc79d1f112a96283867705c21b4a51fc1cd0a8927563318ffb1556055c0a88143154a275451f827f0a12036c55686b305b20bec3ad875d0fda1f8c38d87e1025e401e25d86c29ff7401c4ea84a109de140c33185170f3e1f8c3f08ffaa07b128428b503b8da640e63f587ed0eb60bea81bc2d90a1240d62778fc920321f8423587e30f3e145a819c10f0d6a142406f821705b60a743a987e30e3a04ba818c67705ae4062817c351072140b67d086c2a0571f8c3f0501b893a111c275901aa0531424168810f025d406e06b901aa04f1e343d387e70d851dce3c487e30ee540963618fa11f11408e10b829ca043111c24c901b88b63e8c7c450198a0e1acc7e486d30fc21f8c3f7501388b603ec38ac7890fc61c52805c12f08ee1b4a7d0cfa10fc14026225866d0b861512803c14d1281400e16a900304e20bea801c5090eb61d743f687e30e361f847c584c70d85400622584ff08c63ffe33186c29ffb1e9c3904ffb9f922ab27fac2fb1fb31c6c7ebc7ed0eb53f2635986c29f8b12a43544fbf894e13fc2304fb989fa0cd42304f9b87463e6a392c05d0b031c943ed86f68aff16042bf8494809b16040264cdf8752175a046c08d09cd337629f85e899b7124c0834cd98b6a334a66bc0470929334e04381be999f1a0425885ab0d5532d618b83b506651c1e39b879b0e0e0252654c65f044d1dbe3cd876e993714d41134c8f86aa0082641c31708aa0cc263bc083012931b6253849486ef0ddc2d646af8c6216b2026c04d03251a9e35384810d5d318639f87b98faa1ee2090c5b90bd1047e090811f00412a9e1af83a91fe11c0e3ee8702911b1cd43948fb68dc71b8c00547c38e4a1f6c39d820a8dcf1b9c00547ad8ac217a23a3c61d0b1d1cc680b82108e330c5c2a9845506650f0e1e183bd09cd1bd607e86f50e311bc63a387d50e691b962ad81728cab15840b945f1809612521a5c31d069516be02684948ad315cc2d643038b66058c18142198e061f7439e41c18aca05ba0bdc17b043205cc6308023038207443768cd30de2330c0ed81e1191e33642d78085076a3f5c0df421998c207040e8817b0ac208646478c9b0ab6335c66c86230b5e151c3768cd30de20c0e04283b50f5907060bd8c9b02de158466c85690be105ee37881c1052e05ec1818cb5204632a47e38654860705ec37881c1052e1b942b2817500223f4c6548cc30e62323c14c8ccf06060b2a398c6f103820a5c2b2817500223f4c6548c7718c200d40078c9b039e16fc66c81d9154d1b9666e873119521b946614731845e31da372c17b0de2070414b8fb902f61bc40e08297050a0b2a0bdc1950de2326c0e89013191e05ec65a81ab0366320c66b856d198607846308cd9010a16cc2a48623201606fa0bdc17b1ffe33620bdc17b0cab33741188c7682f7404c64781d102f632a463080850b66065437881c1052e326c32d8225037e1cc4372873b2036400a0bdd013191e074437881c1042e330c0f08c6119b202142d9817b0ca91eb62eb87bf0dca1cc40df417b991e06540d581b31906)) (q (ReplayFast.packedGroup 6 0x293a3eec9e902aa2bd4250813f149e036c579836189d63e343d090792115002e0058704815f27a40aa8af5027e293c1328051015e169c1b08af309fe12a44448aef09da3e343ce879f0f061df43ee8ff108c11f7625487dc911312a427f8461019227a425080db066a2bb4444879d0a35222680490e286c327a42508360815f01444f4815515ea128409f8a4f1f6613fc254851b0f3e1df481580af08c22bbc2768af706462222831c6810d5522262e787d9876e130c36240af82aa2bd44f484a115ee146c3ce87d915da04fc52780db015e40248348af0815f055457a8af70fb22bb44f4813f149e036c444879d20122bc427f839b0796143419e833f089617a42dd80c9078602bc7d250098f063ed41a790088fb312a413289e90b560e3419a8aef09da3e343cf877d0fb13ece4f484a115e60d862758f8d0f3a1e7c7da87830b2a3ecc576836115de4096192902181ae11621b0c9e91f662bb402880db1f861164191836120d22bc4804c7cb200302840644fc381ae27a27d9c05113d2036c1328195110e22141af84b10b5643941c8838d15e20d3419187cb08b2028c05280d3804e034c02e86e70df1334e13d90da877b2bb419180330abe0dc41a3834d069e0ef41fb8af0996b00cc23047ed81de011424a47e3867a41823eec391071a43941a68323066a2bc4577839708060edc1ed85cd0be619223edc0e900411f661c690e506460cd487047d78b9e0eda3eac50520c51f4633590088f97141487347c989de40923e2c50320e51e9628187a48237143c08d47bd89d64082181c1d7060503fe10180fe8f63058466947af8aa232d23d5c1a11f651e9e0b18fc282631424098417982c205e228dc5030a35086e0b2821a82fb05840be418182c206020dfc163037d06ee0b181ba837b058c0de432f862e0cba198c31706610cce18b833287bb14141ee445b888e116a22bc44708ad146628185188da7141c369412d8a1204b2099c50902651b5628386d48da3141c36846d98a0e1b621f1c50507c50f8628283e087b714141ed43df8a0a0f7a264c7a709911bae3d386ea8eef1e9c3bb400b8faa002a37dc7d50df51e563ee87948dcf1f74373476b8fba1daa3bfc7d10efd11e63ec84788f231f8c3c8477d8fc61df23c9c7ed0f251d463f687508eb31d643e5479b8eb21ef23b8c7590ee11c3e3cd870e8dfb1e6c37e467b8f9219ea3abc7c90ead1b8e3ed86e28f331f6c3e2470b8fb61c2a33dc7d70cf514be3d7852e8f2f1ec429747958f5614ba264c79909911e4e3ca84c88f231e5c26444798f2211e2375c79308f1002e375800a9f7f1adc08790949f7315b40bfc16102fd144e28185129f33037c097c509025d3e3625085158a06145222fc4a709fa117a36bc5070dad3e2e2848f8a99b312d48544ccf88963efa38cc02f0e312b8e0b18cd88fc30a2c6674343863a0d0a1a4c31d06911986227866081a3114406845218a161482233c44b08cd1186225846088cb112c23243a786420e9a1a2c31d06890d1e18e834687ef14341fb435d863e0d721fcc50d07f10fd628683f487f714341fd43fd8a1a0ff23c4c2ed21251d9e2568f9886f3143c7c6426584ca05544ad426586f227a4132895a8a2f03b4178813b8a1e04ea132caf51282099457680590502128428184ef0ece036c3c442659f7210e42d284b115ea12842818af909de1acc28b879f0fc61f84132900115e5099657a8941050213bc1328789827e293a132c4470942140c28b879f0fc61e243ce87ed0962036c13290d915c60144340838d0d560c8c33184569f7312c457a89410dc24324579828108962bdc7dc8aef0bda173c79050c992820a04868471781b61912132c67705c20992322c0d701f5118e1a9849486f32bd4277826f13d2128428189410a2e1e843ec8717052a1a048688af306f22bb402c90cf01f90de657a89e9094213bc28185170f421f6438b879f0fc61df486a90df12b613fc225826f0942118c7dc8fbf0d2a2bbc191833b0c8a01441bc80fd01b2036c86484948c8b19ac21c85a509fe2224872839115e2122c1aa8353072e100c7d29009076e173432250df95ea256c57b84ff0896128427785030a2e1e7c3f1877d08c63ee47df90df0d2a2bbc2f6837f0822173c7ba50df89fe112c27784631f723efc34c8aef0646439420890dea1cf04b426283dca1bb43945788391071e10b419190dd15dd43961a884210721438e0598af0a1c32bbc86fcaf121bb173c1cb83b6a1b703747c2c4a10a0603f483d8f84a1b312848698f88a1af0e6c1e550d589522bcc4f4826f21a1434e37a87a8a1a312847c480d70f421f6438b80fb219f036c527813f12b543360c78582a197031c03e50c98a1e293a3b3c0fd0ece1c5a863c50d06a21252862c6b30dc21b0c2d286630d55430e3a9871ca183115460a50bf864617341e447818fce1e9c3c0478d8f1a1f9a217c50b085d42f62ad85ac8ee71dcc1b750bb8a06145a85cc50901b604ba85bc40706e542d683c80fca1671d6c17e47758fb21dd2858d07b01ed42be14a8f04a15b11ac81d47eb8fda141c3f586d2a1571adc28382dd0cee1b4a829d05308da11ac7c950a98d020a3435650638c520f6c2e6906288b3111c22c4373869e0dca853c4110826102c5778aed1f3e2bc2377c00b0f361bba81ec5092079429606d80fa9f0f) (ReplayFast.packedGroup 6 0x37628cace711d72074c6b651938ac205ba8c8c925082224728c7c4b70a2946362d4914ca31713b428a518989da104428a51878c9e0fac3235185806a1182898d1312175460e26183daa303134426982bca2ff061c2c1517d874600828bdc3fb07f21244271813aa143129c8505179815602b40105177822a044c0358065004145d625090baa2e714d41125171890612441c7515f80e2457a861c6770e351e5e861829c823304643cb516f8386078a8b6c59100ba45ae37e87ba88830fac2205169872e0f7a809c0d7202503ae0e182b681cf03ac0734329869e0ca28aac2c322a9459e2e786b50d8944de06b9136a2cb044c1d384e6899313243f3501389e6404a813d02708b5458e24e84f30cd23f7486c51618baa1b128afc5a908720e327cac56502e915de06d8f9521710e1625c90ba86f70e141bd84948aeb15dc2ba8494a2bb085c4b9515b882a0f1a8acc6770fd71fac28a515781ba03ea22cc32508b11e363c68fc8a26f13cc89b41bb810e06ea8aac2e722a7070c15e515183860afa0e4c1c90a8941f6855867705ba41f43f8514f9ff21cf28a6c351083e0e428a5c2d501be333e3e282fa86770cec66751498de6175a7ddc5d71f7606fa8a3c2870d02449a3f5c7eb0f39451625885a5071144de06e8669226d450e21980c8a28340ac38e513f843e19ba840c28721011e2e24d878aa27b40ac361513b8112008289cc0bd07f91eb62df87aca26f09d4809513581f203f4115829ca267035c13a80faa263422c3ce512f8642139a896c285062544ae36e9111850e4442894c2c52245449e36e9046a24b0b8438d512385ce0c4a890c4eb0a293e1e33490588e9f1d3c3a68ffd0fe23e1a88fc10f05be1adc829511d8aba16e42a2511b8a02049a812c8870306409288cc00f0a023f8a88bcfd5065d44562d586aca227073415e50e7821e439a888c2e90625443e75f84551bb144362d386a6a217157c1a3510986ba12527d9c0df1f6511e682e867708f21fc223ac4750259441e1ac80bb1f39441682f90baa2070d441fa510188660f2a330c67d0cc143fe2b18348a1fb0d3c29750fb896a169c14986aca0e713ac24c840d064a41ca87cc13b21ef02d405c80208a1310641cd85089f2f10647cb50f5843e1982879c677204143c62d18544a1df12d41498106a1db159c1a550eb8f0a1e8a23ac47507b9256e201852e80ab01540a6895aa1d30d4422050e785be42e2872c78d0d7d438e28380dd0cee1bac3fa86d0a1c318341fa4aab87b62aac36850df8eea0dc286cc4f301ae436286ec6810d59436e0198076a1b319a422d50d5814204ea868c5ab0b460d1a7d9c10f1f65433e01f8076a1931fc406e8478a153035c80950a7891e1ab284ac585071d1c5601983c881ef1c5407b488985e22222849c4c30da1423626386d2a1173ed48208f87a11a3e1a1d0c545074218141fa4aef823a04ea2e1c2e115de2a921f8c5c307e20e9a7e1c35107ed015602a895a95f30e7c1e34af78b1e1e543db4af58aba17a2579c39d09cd1f6e07787da95e317343244aef8fea3ff4099405582aa0152576c4af0db614824f4c0b307f1142630683f886c33e8c22b426580e22bca02acaf509de27a4250805507fe09941b08af10a123f0c57b85a721162bb42068aef0736424c02880c107f217cc57c86b321761e743d0904120f21b4423b80f8a1272bd4277836115e201541ff80b301913f0e853841301822bb4579c4b10b564392284c05504ca142457b85a721162bb42068aef073601541ff850120d20f2c2ef8fc315e60cfc0ba508b80e212c4872450980aa104c2088aed0a122bba1b0c9e9094201541ff8265080e100c5768aef00e202bc1b0832315e6142422c85950f3e42ea284c26500e201541ff83610a1119ee33d820a8f170c9422c83b70efe1e2a839c4590b2a1e7c28a477389e20c943b9845881cf039c01050258fb609aa810c6b30da540562b18346a0130e6c1fa4fb38d6e0b6c7c94fa9872e0f723cbc0e701a11bbe3778796949f060c1004889830609aa443c18920291f7601287dc910b060c0db47dd98ee3f7c3a0820a8cf71ecc3a14653806a3ea2297c39707b514267e18af2877b02c43c44361866a02ba1a6c71508b10cb60c1826286570eec27343298bf60f6a057c5ab071901564f4813f02aa293c57a80db094202bc063832915e601541b04329815e031c0aa8af509fe12a4194846113d22bbc2768f8d0f3e1df47f884a904ca10e42d5837521ba2bda194c4a909fe1184069c33f067a05d202ac9e909422bcc2758f8d0f3a1e7c3d0859520f20154577832901a6409457640d38f063ed422389e901b614241328195110e22141af8439084212c42d5838f15ee2bc41a683970f961e3c1ed80390146034c22c845b01f60cac196865307790ca657989e90646408202ac9e909d63e343d187cf0f4241e43cf85950f3a1e0c7da84470942036c2848887110a1404216841b08662bb45788af700aa015c1a787cb0f1e028c7e1845908b603ec191832906d2194c3ea83bd8bf217ec2fb852f0cf61e5c11d86ef021642e2057c265015e1f7427f84a9077a41bc230817b0cda00cc0388346877b27a40aa8af509523ecc27f84a104ca22240608071077a11827d9c4a10eea1e8428d43bd86462bb41de837107960d3c1cd8af09113055457a813f1112))) (q (q (ReplayFast.packedGroup 6 0x1eac01d8724a59f134496752db84060c0296cc4f50baa4b5e17d8ff525ab1d742639074a5a7138c093442188420e02237c3970f061e4c237852ea5a34b445a382d916d54b4616882df171d4b3e2728126a57b14c495e52438a8615041909242a59b3c5c6aa83b51e1543b601a90eca597042485c52c98a6614d435e52c78b7e073a962c2c90bd94b0e96182df05b62cea961cb6b05c22c42960c481090609a295fc0850e9d4af629c85e6a57712042418266a433486416f82e112d14ae601f8074a56f06140db52b583064ace131826b01d208a2958c18d04d54abe7508f170c3a3c7212dc6b50d662db212cc25b04b21252956c47d09cd4aae0c181f8a55314d429f85e6a54f0d541c852a58806462a951c56102e94a862b28172a50b13fc3a5c74b25090d661ac83fca53f13fc273529d838607fa4f4c4270c1a27a294dc50d06a231b294cc1c303f54a5e05d8020a52b487c32452939f424162948c6b522c14a3e2ed8544a51b12041e7528b883e1922874c38f21d20e32944c04300f10d86206832506c21452943c2b7049207ea942cff108cd4a0e206899ca503198c93fc4ab20d50a161428884a4fb488c369527b89da45d293cd07b22e949de240848321e147ae06d8fbe962b0b541688b149f5f47ac7d78a74a4eb0be484b86c0a4e712b420e902ea4e3147c793526f84122442936c209040e2502935c2d91fea131c81d5269845209b2933c5cf0d8149967a8851f1e7d498e0c187db038a07e2930c117058e454a92fcf2b1cd20a6476f525d839e14cc0ba525b863e113424a5165803611448b25259871612ac80a906aa4af3c3c79083b51ab5390e69c845519e10e8e1d181d903a639d21d1cebb03ae390a070c0e101a1045608a83a3012148f67558eb508aa37327d7c2d11f5d48d620884051359018e3f7875305390186030800100c5218643080209f8702cc2108fc288b313c422c4faf859e0b4c53242198336086274ecfaf1d39404e3349012a2cf13d48b345c381be170a3b9c49b0ee51f2633487c8a44f0a3c91a51e585ae47928d9c1d323692e568d98b94a38716fc8e151018a02440281fc6b3207d2be62808af8a1b3127486c47af805a1eba8c1c4a5244d45f62fd91830da9414e35982d920a51d5614e87550ea63ff43f7923c87f70fec1fc835922f931b62258c6ca4ab101c1a783da87e3139c04583f0a4a70e5c5d652519e4e0bdc77e524f8942127447f524d8a8214dc92585e9204f0c74190850108660f1a7eec669204d116e27584990cd23f7422d488f911e173c2ea8890911f23c42e8888ea4971404920438b89fe0e2a924d02b1f91491e25284f720c11096190831f084a02cc1fb5245885a01ba921c6bd09cd490618e832107993db67b58ec10c323db291fc42d078d48f6087923b85be48e6369923788ee04ba91ac5a7036d0ac615884e69bd3035c6f448dda46a100c20688dca46b23a420388da871712ac230406f863a0c7c03784b3071548ce6968d5703aa346a8a2c31d063e4512918c4a9245f13fc230522d89521182915c4b5089a0c7c34080e50929439627990e508b548a62f985850c8d489e27b8460a1e3060c175826a8d93167487845c18ae617042a246c18d8212e436452258ba218b2911c4b9098e40f2910c7f70da9487e30586070a8948761df8ff0a437060c1345219930a0b6c4bb42458cee091290bc5cb0a8946f601e91bc8f5705843d55215808601d2909cc1103b230b2908c1eb057d306e60d8be703a6302a907c10f217148362d386e0a417156c0da9209806205c2903c2d914d70b4c53551bf83a646fa57dc3b515f5135e26c84d722a548162be8192a4070e5c35991a4a4030e1c03c41918a7a064401051ff808600fc0fe51fd927e47ee1688984a3f3478454051f785be2c2a181c551060530a60218192979b16cc0df4bc798522f1c5e64c29834e068c61451f58b62175a5e3c1a5034e2f1a7d9c6771f6547ce1af83a9087947c61af843ca3df127c5b951ed89de447a8f5c2d905ae0b4c52c515189b2135c287915105e547a616f8ac8a3cf0b4c52651e585c20b7453351e38076472a8f0c2db1695477e2d991b4a3bb08dc7f551db810e06fa8ecc03b02fd475e2da81bea3ab18742b58590855f0abc17951d3807a472a8e8c2d91579473e01e817ca37700148dd51cd8e5205f28e5c56f02f9448601e856d02f92b0624c9120957f2b145608403157d47262c8879b0e5d453e4a6840312951d3e8a7820a848b037c170874f0489090625a86ac847f090423b823ea38f12c425a807aa38b00b41978fd5012d470e2b081dd0bdd46fe04291bea3830dfc7f851bf8b6a083c8a7d14f037d086601e91be8133083c10c8098a37f15b48dec20f2377405c0be51b98a4614a42eb51b78ee21bfa8dac085037d2eb61a7840707b92e7605e8788972b2e745ca8407175946ce208840b08262e4a5cec403081a2e728d8c5b90bcd1826304835707e946be27e839b0832177c19e83c487070e0c2ac8033069146b62aa855d0d4946ae24f84070a2946a624f851aa34f109c32451a5881617ec8d286d108d611cc28a90eb07b546963f987f50f0a417c1ed84690a29468e82790baa343127c20987eaa33f00cc2ac8383068d3a767898e9d0c463c428cec5bf0ac207742f5519b83ba464a8ccc1d31a79465e74b8ea70456) (ReplayFast.packedGroup 6 0x127c203834f23561e743cf87a120561dd43618371200211d2880c65b092f1594337438585b21d6c3b187c52082417c1c2847087070cf4094851105ea057c06986b3206e1f243319277272e27e43408383092e11b4235910124d6169413786aa870713bc16c93170e361e743cf84771f6a41048158382a72f1acc996c27120a949de19e9295206d440681b866308da11ac24f926b04de09f435585a713b9034e880850104fe49dc16c84a101b64c5c80987a90eca4c1c18080d3177a081c58240d381a648b293bc4a101b6333a880c4330a024e8c13f84a101b613bc98b90130f3a1e7c3d087a91f6a40ac83c8765260e03f418082fb00a20b6406480a1025a131c3618663272a2cdc582820315ba284e1459276867b0cf48808a1b1426286428084ef0d664cb450a8f890f3e40ac9cb532d8d66284c50c84ef0a0242849cb932d141d284e2778a13142a3e2433493b09427213408b8501235e284c27790a1272a283c33193b123554ede1918feca76b19a499253b38f3a1462825d04b0a314ec6924879ea75f061c0db40f9a0f603e29d6c2a104d54dd62ae866e867b0cf4250850109de4c5c3cf8595205643649d6815326ea2e245c586b3272d4dd60a984a1262e1e7c81584ef0a024c1c02a937517224e549c5c66326494dd67e492958cc64e52880c2c5022e446a87ac6b30d890cf619e93ac95e34e543318fc9072b46bc5c2433d89424c5c3cf859521b240ac2778153022e140419e8395272a198c7e4938b17090e569c58b80867b128498b879f2056409c21981530a020e54916939515e20cf4331866b0d82173490f864a872b13bc25093170f3e40ac9ba8433204e165486c87a120f21e743c180db17164ebc3598fc90d024dcc33190f522020f241ca908900a203240508bad252a2dca844d08901f94ebe58d8f9317152bc69169395067a198c348866b0d82487c57852f7880e4bdc4db53ad8a02045c094851102be0b14093518f880e463c4b853ab88a2113c11353a980623e529d3d05f262d4e963319036870710cc16c86b30daa04cc36285f3014217341c180c8910b169c44253a3894209e48a553a18d661b529cdc71320f23ed43d0939aa73f0e6c1ac539da0be3ff49cdd175097642e27c9c4a101b60b8433b9131244612ec7c953998cee3e4a9cbd3072662015294ac5a5066e4a52862d0470962431293bc6810b4e49dc3555395895241c29c9c5a50719334e02c8cd2878b158c1e251238dba0a1c891539189de1462302c6bb0c0a4c7a9c7c0db02654e2e306938b263d4e362509316a717138420c90090c120c7c1c985df078a1564324531f8a1a0e6c20c931f20114e26826851a8b43028c2ff86ee8b3316842cc5171896645c408345998b3215129c3c40b13550e7e1cf8090a25f1134897538589de1b129c1c42d066a117c1e492ed8cc64bb29c0d1af14614de69bc8986a6ff0f341e4839b08854df67a78e6d03aa3ad29bdc0e50512486a9bcc41313214dde2778fc8843b0a2487840e1843a03829bac6b109c244049b9c5cd0d894dc6059841b07f30e6c1fc500180a24002983c117260d4dbe35a936d89de4c5c9b5cfa10d894da62758456a6631744362532f8bc64cc28d7c44b0a1a0e6c20c8609235d275628689d488eb1e0c7da84c7098611d220ac39b082a4cba9b3d32513e14a5e05b9296a6cb249c88f8916a6c7140427183cca6c3123c027535f8b220cbc9aec76b0f6d463e850896ca2070e6c20a91028e3f1c7c7da87850f3a463c1ee52f7a142267a8d7d1af25ed42162a2839321094cbe280932ea5a74b4c1e340d1843a034286fc40721be46aa9adc35709294d663a9829ea3c347dc8f08b20a6af1bb4233535580a206da9a9c20705f94d46209851aa69f1e748d45017841e405c0bc534d81ca0bca8e8c2d123a14056230901520dd256e1a791a90f3a1e0c4ad534b8be64d26175929ca68f44143b14b1585b22c529a2c2d105b22d529a1c66320d94d060cc91e2a4db49b41018adea67f0924100533d869e10041b8533b8092064a99cc55f0aba418299bc55f0bd14cd68a086c4a66714e42f44b5396a6104c2038b5e96a72d342058b52857316fc15c533189c6440271fc5cd2466075c0ec8e3ea5cb13cc972532f866a0f1a66bc04b19ad4cb63f3905f0a2540f6277903ca65710cc1e453299fc2175a85fd0bf0d814c9e1cd841b07954bc6978879e81ff03fc936895295d317542e78ae8a64b17443605323876e4ba435f47218e4204ba87ec40121f94c8619a838aa63f1214273531d8e52472a1c1c64907060f2298dd04d262d437e86f87a0a633178c1e5531789de42ea98ac91b0812247a989c0db20254896103922487cf0f9c24a47d989ea1f62988c4390c9d4c3e10483009f53100c7d451f785c247da986c32516654c2e27f8126949f0bac527518d80e64632984ccb5020d4c1e16381268687157c1a1530581ca0a2408342f984060be2981c2eb24c14c06072807305123e9a97fc20312a1458627a9160a5fb13d482c52fb8e521c1220ec4ad083a148297cd09705f517262e483a6a5ef0e4c27352f5a5d6016a979c0bf03f1323e18f8c8ea5e340ac36052ef840e0c02976c5cd0d814bae38186f8a5d30c8c3319246a5cf16a432452e581ae3f72971c6b30d6a2d2a970c0df25b14a4627a9290a5bf0b6416a8b3aa5bb)) (q (ReplayFast.packedGroup 6 0x25fc9e5813d051a4bd49d28938a7971acc4d9892109424c5c3ce90410daa17ec4d58b9d02bd4f164d984ef0d66447c49c93c520cd0e163ad83850f4a4104846c46b21194f2616c93c2a78b41049e286d4a70f0bc49c353c7828224e282ac27920a94f162fd82f1270e26aa9c4c27f09424e2417d53c3827a24e286fc5df0a89223624f834f21bd172e2aa86a6874b22343d84091874a172c2728090a42f113422784db09ba485a9e0c9211333253c02c8998a3b716cc8ed45eb83a217aa29cc5390b594efe0ee920aa77b00540078074a77718648fa53b98c2e47d29cfc72f0e724e660be8005037d455e13c91a08a4309e48ab44ad895a14829c5c6b705a61b529c3c0ed017a4e0e088813a81ef035c07b90d8870712ec1c150e9a1d211128aed15d13014e0666683691e750d4e1a9838ea6f318743118f809fff3ffc83651b78a9a0da403091b7065d4dce32a81e302d94c6632d8224883314041cd841926314dc601c936b804a01729b4c54d0f560cbc3b58726a6cf040c03a51dd832e47722e3c5c7039d44be2878111225d43c6340828b21e10f7e3c1904107bd4cde16c86b30daa3e4485c532184fe404a98fc4af09f6148297ac4b50d514a4e916866e8037076c15290050452006c92e527780621b92884c02b01291f4e02181ad00f515fe2bf91088f9b487c32344698f9a1f4c3c1905f0a32146c25b846907b50f86225844f0cdd0f7e1f083df08e6424a802c011001e0a940ed9004a47700942a483b524230da419751af83ba4a8a8d0c2cf05f53f767ee846b203141fe16c9086970b0b6407040bb81764e7a5b0d07f158103868208fb501c12d0e5a182df05a22e125a1cb4305b22d8289fccd90d52155c80147e38cda12a43f14faf84fe426258acb151f5d44f624c936888b3126c22c4e13a136384a829c4ef20a50f3e1e786aca17f4cdc1e350a79f1213ac83fc79f20563e1a822c4ef25264c5a801c65b0cdd4006277936a9f2f11fc8534f8b89763f22598c10f20823ed435b923a955b1e7c2ca90d894630b642fd86d68c13037c9cc439585aa0b6459b433fa4220aea069c5191f124e1a036c0d3029a053c03684b5072a1444370833f01a605340a789930c1225dc4db8f890f3a3ed47c584c70f911826277927f0cc640021cac395096a1444370833f0d66182416c86050f921acc2778971136a26ac33b85c3234202847cf89988c1318244b590451319182635984ef26422bc49bc80550a321e743cf908b20564cc458f4605a74a49fa1e2d08b27650cfe0728681051a33643548557067e18121cac3950a221b8466c828d096a1a04354855701ca400c302433f81ca0cfa1cac6b309de0f141ca9053098a46944ba904513690e561e292f480db034c1ca80e500da053425a8681051a336480186a90b3e181689f907e878b114c93f93210cc644f219bc59f0d5504c616c8aac81c304c409984c708e101b6069814d072a2cc4036828d01ca1a0408b850105d6099c09382a9146226c2036c06d01a649dc1ca406d81a6053c1ca8b31029a400c146868109de12d408b8501078a12647c4879f0b2a40ac0368b850cd2115c36083230b9a3e5a036c6b3096a03941468107022e03843408501066e01b401993731f2e42fa1e2c8d3170214341cd84190c0a1824842859f0bbe0f143554b3181a6053480191af263e0a3434080e515e226dc7c487a90eca43c44b3895515f3080c13e8300866f1a04175826b0086099c598842b0b4a45143558021227e0cdc57c531f81a649de0a6828d0d02039425a810724ee2cc42d293a50d5549de81b86630d56190c31e8714a35f034c0a6814f2006264c069814d029e49dc3cf902b235d4bde321863d079146be359828d0d02039427784b50a22041c86283d109de42fe28082eb166209ac0068033031e0d749b983cd09b6135424a5003851a1a0407284b5067f0e2c990833f020e2cc617590f104d6063403c439581a605340a78395217d2c662f1842b07952bc608b82c722350e5627781170a0249fc1c593210cc60c7497b8395206e400c8d78b30872b045c2808b19072a13bc08b850121161f7c5784b19a35e2c6297bc453227942fe97a92f7136e42fc7c452f78d664e5c3e48970a5eb49dc3ce92f5217f19a485f52f59716422c58d52779f1226328c7c5e32297070c16381e2a27b13bc85f93170a3246ac236846b231e4bdc4c3827124d542fe277879f20563f244c99001a00625da518c60d263d28be1a983888e3f1e7438f87830f95144e138914a88eb12a424a44159fea0bec1c1c4c7227a1d7219ec5a70d59034e1c1833d0252144417a815f01a611d451e8501082a28dc7c486690f3e40ac9839366882b13bc1c1833d0252144417a815f01a611d451e8a2f0fce417c2898519144a102c20a8a30945f14441c1833d05ea1b84094815f01a611d451e9383144a104c51782c7272a4e2c4f84a2f87523d0c6b5841b018e03145188ccd1d6e36ac01282090146029497a80968daf3ed482086d50dae131c91b4475867a0b641c181290a220bd40af80d309de414c35984c50f9249dc51a91a520ce28bc82086d50be64dc21c1c3830252144419e82f502be10cc0698475146e12647c486690f3e165481590bf26d111d619e81290a220bd40af80d30706409c08b8501270213bc21990a1272a48b451286630646) (q (ReplayFast.packedGroup 6 0xbcaa08d411113e23e4419939711a15046a0888f70a1648aaa08c8f9063a0e2c47a940f8d661f22a06c50b095e496a93bc1b524ed20ce0a98832a8170c741c554098d025012a03c31d2461501628780ed24b542de24f90b6a8070b445b65401a30a1b929ffc5370a82179a947c5e1251d4ff62a58369190549760ed82a524b94fee0d892a0a7f316cc8d94b6189de2d829fbd05f27214fd698b846b20414fce98c906aa7e31284861517382c215bc3d95057a2e605ca3f8c5a70c9d1d3685587f10e9a0b7433b90568fdb0e441c68339191d01d63f68cb500e94fbe340828b06794fb634085a705161ab29f5c4ff20b5415e06e821720ad4fa6341821f04cd3fee59c8ffa867b12bc36d833ca7cf055c02a53e589ea10142e786b321ea17ec29787dea7c71f7c87a4fd79fae1b52444c0ed0d02222238bc27f0e2d16be8c28f948aff16bc2bf4f8f9f1e0b02121c0df04854f8633f85970d594f7e33f867d22393e9e24980731f4d4476327911d0c994f7625490dca25b00a489653db89521ab207bc27f01ed090e10b810f048542ce129825521654d5e0e093568aef12742bb507ba0f614829ecc5550c6217a29ebc03906d201748b585929f6f00f47db93d5814e1c3c396458d8a9a0d9430d858d065d4f4e25590608b1b1dbc2c653d1802e08a28e4c1a10ada0da4014855126d21eac2e991c8a79f07440b6458d8f761632641c02f19054f360e8865282ff00ec2b681a102fd4f2e0e8803102d94f2601b817c9f9b15b401e8fcca317462c2c653c78ada3f32885c03322154f0e24786a4a78300941d7912ca7531ccc3d553998aca0744254817509fe46129aec3af13294b969ae8592a4e314fc2f7445d9f2a19bc949845d2309462e3dc8734a22b0aa432f8228a16706342bf5093a4e23cba59ec49d25c90876072821c8aef0b44087857696730b6436b4345a4b20d12238c7ef0e3a1adc2389028966b12c4340828b22291e1e3c38458965f00d42334b1f85b22cc48594b138d6e1b52574d31b05f9298e84992548f0f1e1c3c190fc93fb17cc36a457784fe035c2bb497592ea27f40aa8b3893fb05344fe84a1262e1e7c8158595163e2c4c86c8b3509fe04fc531806d165e4c1c2548ae920d6132633186c0888f1ad422384c91f0d2c7e59e8b390d6a1f2459a84a909de2c7c531918b20b24cce331906aa3171f9c82f9317094204f44fe4b3d963e050c5314b1fa3162c7c7d789fd167a054459c5211a0b21f7c3f38fb520be40a42369316a317054c4ba4b3d89de447c59e514ba20607dc7cf513f821e40f2896c54d2421449e2b785b527311ec63998fe71f6e14a43d84fcd9f9a05f2882cfc5241a1aaa879c681051a12d489f50b1a16242ea046cfcb0b7e02340e750c58b66021404e8ff3037d41f622782289f43186436040ff81fe01544a3820513212c0e05f81fc936f3f5404e49b586d247124d9c3b52389268e2989332933312d41499114931b041408084948a5f1e0c820852f08e61b424b8c2870d02099a490c5d50b9e2c0a031c053131a018c0a78920927319bc355406380c625c44cc89b300a626344db81411f2624e2031c053131a4f1c7d087a120f2036c4cc89b30d02014c4c68287094203cc03189b70d66400483e806d129e268c14085cf01fa26d489393c0a0fb014c4c6806305ca26644d982c500da268c2e789b50dba44b27d0c999271a26ca4ccc05302ae26324bfcfa12315018e4bf80631332014c4c689b701ca1a0414382e904ce08543aa814712711d5635b810f05be1d524ccc97f00a62634490814102ae24e44d9810f136e0b7c81e406393324f0c4b8897f05b6043c4bf89b70d6e018a4ccc9711242037413a897f042e41f44db4063842e018c855496183064ea40db4837a68e0bf2069c46b2209014e41b892101a624e44db8053136613bc16c8385223e25fc9e482fb12e20394878827d129d20de0698939136e014c4d984ef05b20e1483f40d3936e014c4d984ef027a248425090bb0f521d94069826f106e034c13789b700a626cc277813d1242128485d879d208240fc4b887a90eca1e7c81586b30d8a0c042e6828b129e080c8a5896081a726dc02989b309de04f449084a121761e74820903f12e203b417887a90eca1a041358183129e0a0c069883792fe0b4c17d40d3827a24844db8053136613bc25090bb0f3a410481f897105e203b4340826b0306253c14187a90eca1e7c81580d3136a0bd48628301133201f41018cb3058e258241ac27f0601014e4db805321e61a0435a814312720b440878755166208543ad82fb20fe09f4490937b129d03ee2118aec80a726dc9e7897f136e1acc0a1893905b20bac029828b21e20394490827f20fe4f2c7838ef90eba12ec36d82c7205626d4998896080a7253c4db86b3028624e416c8835106e09f417d903b0eb61d743af847708d619d433986d7205641e47fa84bb021a042c87a8fc90b62153c0a8892101f603f406a80530ddd4f2e87880d901ca3fd413f892095e72bcc2a250f392e20b3c4db90f30fee1d944b882712341455e27784a1268e455a9e4d397136d4f1613e930e935707dc32640d3a79e034c4bf82d32789034e4d984ef05ea034c9e493ca81a70b6449c8789173a02844d580d30bf6102c1ef879ca7934f249e653cfa72e25c29e6c68105ea184c37089b3278a) (ReplayFast.packedGroup 6 0x213c7c6879d0f0645a445ec0a10fa9205645e88db11ce233427688150a3122f64ad88f310d6233a450c8891141111e44488dd106617cc22388a190d2256c43344479112111c46d85f311ba23cc435889f82a6233a435d1a9102b2ce43ce4447911223744198153280e17cc4448613102a21ac3c1879d254a2b0424f844690d717cc444861321fa111c7fd88e6902b233446990fd21d62b02226c8b31162127c87e878308990e6602983988db3051c439458b95ee15342a483b6873320b42c58141105a20cc20184ed209620b41cc88410b1620cc201806f103e211440586dd09da20542f9886b103619dc1708f99098e44a436c82910fea201482f8f8c90d7100c8a3895b10512056037881f05ce006400e80bf0fab080436e853d00320b148949123051e064a2c5c833080601bc40f801d0032208c2c5880b017e4e443ce879f20561f542639161102a21148458b392696206a3ead0531089162e41988451046100c27685190f3a41042c58645a81e018a2c5c4a9281240fc40d4399906620b4422814789da480a029c39900a6202c036858a80a70e6402981411045014e0a3880509424c5c3ce879f20821654029881b207e2112029c50f01da505486c8052828f143c0a3862da456211441193971035162e1cc806f103d16262fd86770da10e66813858b00de0e6443588b0873320cc037858b1192102c322814d1096232c1cc8783269d0e6692585cd0a020d3c450840b05ea12843ff831d062a495425b85150f3a1e843d190410eea1f3c44f87d50c5a4934339858903a20e62450c5fb119519162c5806f0c8a22aa44fc5fb14c519162c5806f029a212c250902710d622c45a991a90f4241e432280db027e218a322c06f063a09fc322867b1179162e09f889e86e7162c1b9489f90660c7419085410a7a054c813924b10d6140430885cd078e01b406283ff10e6219443888670bf60d3c8d484690f3a18b43c19041040e45f442f82cd253919ee27e922c8bf31adc16985fb1fad17de07693828b0f39bc75b81d51ea10d8624c8360888f240444488de80df111c4228153088e01bc46c4399873217dc2fc861d1f8242dc39f805904150e66203834f24aa1f541cc858b0b0e19ea435c31d0642140491f444780de21ac4118447027e2192226c79d2549111e226806f10d62134223886d11a921ae43581530282202a435c86b088e21b443fc153107521b616f913e90d711340a98804889b053c226806f10451186205899c889b111c037883302a6235418e844d119e4914466840707162d84469444d91aa0c741c588d308062d82223c06f02ae0554411406f80de118422381551009111e0a8806e87bb3fcc5e6406f889a0f7403784611066141442b886b072e13d4087831d0716111c47f486b80de23bc4358909204e20ea435c06f08c2215c22683dd021e0b4414b886b114e037c1388ff490d7184c41985410a86007c29e922b051a1a0448586110bf608a4617937b10bb09f443f444d80de118409e844c8fd719a4818444d852e215c287844d09f6044492143dd80de21bc2308151108d01be41983dd00de1faa42ac2d311e901be35a84ef00de0b4408787f98f4a215417d846d262e1e743cf87510ff101be35a84b5063a004c00f801d003201bc439879d05a640d482086632156218491584cb20c21f24436406f89de46ac28c886707fe01bc405485589de1ad4168810f1fea40a438e87530ff340ac14e822d20b11fae1ee8461108e043c829885a8f671e749c843dd88c20a5c41985410a861ad427786bd0f66216c1698111225e13fc280885510a212642018397254a45643f5879d109211cc178878307b91ece27786b50a1e12d4071925b0f661e743cf904120562344855940b1f0e240a3d9cf890a1e48ac18e838b11424e5c481471b886a4512230c8330f66238416984610e36043c81e886a8e3723e4141826f0d6a415444f82d3062a1fe4437885d09424c5c38d90350f3a1e8423b86750ce6198c820877520f21f8436a88f510ce17f443883710306169c9aa48f985a61ad484c82fb207621bc3b1846b274d118627d84af0f660c748b18faf08c221b244fc013003e007400c889f10c219c48f5442f895e1b6c21748e19f5e21ca3d9c8f91066150c14b85410d7a44bc27f84fb0a021ad418e82d30f6623fc4779055114e502425888e1064a0bc40928f24911310e48a247b385a6150c14b85410d7a44bc27f84fb249e140427486b5062a4c5c8ab871b206a1e743cf87a90cea19cc820902b0eca1b5447a86c505f60bf42fe854f050622243fe889d0f664a4486ac743041d22263d4876505f60a0c3d4876505f609bc444813f101d0f761ee80ed21a92216145888486e30d3c20390b701fa0dc42a6828315ed23e609f884491ef0a2c44448f58d6e17ec36a48e9895e1aa2468c6710d0222a416986d2913f03cc009801f003a0064078940d113e21848ab886e913f0b440879099207a09e4453486b9f5e21ba429c283261d20ce47c941110a61acc4198b3d11e920ce35988f7063a13dc923866310661b0c36084f50b9a4904474483391ee1294a088853106623443ef87e920821d9481f889f0d02501483f886aa82b12a4340925a91ef23e441988d12822214c47b84a1262e1e74820903f113e1ea43b2879f0b2a436483f88f510d612a4a045413822e))))) (q (q (q (ReplayFast.packedGroup 6 0x133460383cd03b22bea419cbc310be2ffc3298c0306d22fec0d3844b08aa4ff45668769035620ca42fcbd510be30145e1884904de2fa407a847b0912041c5fd844b090a21848768fef0ca60e440f0842b085a301c311892490c32fec5e1885f180a2fa407a81a3180617fc1da8c0704621eb4604485f978609bc5f480f508f612240838bfb0346217c0d78bd51092136c2668fe90dda078460183cd180e0ed44ef485f84de212442f822b17f9217e2278451090e122411493ad044d217639993408f874d040cc87c290b306cc372484b8aca1aaa2d6c5550c7e16b233cc3690cf1212626f84cd024d20ce9d48bf8902b00e402e480fa372163a400c47b25591ffe28083ca8ffb1c0c04b47fb807a0f4c3f5d1d30e5a1c3c05447e386ce0ebc4a585a913291f567588d2f03ae39023e9ce3f2466074c72e47cb9c7e3a823e3c49d21c91ece3da87b70e661c0c7dc800101391eb62ae83e08f17112c94f4775970a1e723a4c4b300e640ba36cc6d91aea3d841d88f688e370d9c9ae43ef8a1a12141f784e68db31b647ba83af1b091b661d683b51af50ace9bf844485630acc15846c79c8634c21c2c2d9070919e601493688bff00a48db407b83b601ea1b0c4ed06c1007600e91188bfb07548ed45c983ba1eb22d0d00524b9162e2dc93d88a7b154c641452180621f4a212c42500310ae601893fa83bf077c15c408f811e172228ac4fd0fc5141600c8e1288df1414237446985d64a1a226d3151249111e278878a87bf13cc7c343d9893e4d421ebc4a121490e6616c91f686e314c429d867f0b3a4f6c337434b831e09aa153c50109fe0d2a067c2a7019e3f4a18ac94f122244dc4a1423f89fa46120b6d10f1db105660ac816d18fa06940d18c8482db056463f8e0f034e387a0acc15902da06640cd8cb682db056464b81a11d3d05660cb819f033a3272098c403135d03f629f85330cdd02968c8892280f705bc0b68533001e073a037ccf51a0208b4679405386be0d7200cc05302aa0064052880a8033014c0aa806f0032208a037c15700a5006609880fd00a60564285922b00de20cc0098019047e212c464842f0e364fbc45988b110f201ec2008059103e10ec0bd423f80a6055407e805302b20b64285922b0026006442088050db61c6c9f780771052203c02c82eb19a103f602981590a1648ac41980fd100a28c43ad907e82b3014c0ac8155103505669cb813180a6055442240fd82aa014a070c4f30fd5014e029890b00a6038443f88d481c3014c052886f00de230c07e82d9063a038491888fe81c31acc59e80e110ad03f69cb88a681c31a04175922b043a0a3442e8c22814b014c0a1813f1075014e1cc813f00a5028e050805787be4eca029c39900a620cc02b80a3014a23c4479889f081628c43d940a580a60e6402b8833014601bc2a0853d0c220294464890d01c2054c46b40e1880613b416c8519070a1e745c2908b014225d4070885901fa293c44040fd85060bfc101934911210386175868124560a3410e8c2304fa2202052c5410a7a184441980a300de054c07e93ff080613b418e831f0a32256c3ce80a514620382052c40309da14643ce878322d202844ad831d063e22ac46c88cd211612c444a80a50ba64d2402a40fd8a6e15042f388330bf623642888403063a0c7c37085cf1eea10f406384b11daa0e3c10485ab1105038647385cf096202967b884690c52031c84a40a390d221c436c883280af0e64029806f1066004c00f801d00322224223805710d2218c433849f10e64a943ce879f0f06410481592530142028c430934910be1acc8b040a390e6028c81f886481470b9c3ea4057906601bc02983991112237422381590a0a054c22680e100ae233446788d9112a0d3c24f80df05c219dc952879d1f6a1e3c2608f9880af014c1cc888911ba184c4198505062a015c479880111ce22a4276834f093e037c16a85150f3a1e7c3d08fb50e921e0c81590790f963e6405280a30982131c085878f0cf2053442d8cd304f2148407e80270dce1c9c3e391cb0c0208fc2d8822f0d8d015e029839911122374309883300ae04c446d889b09da0f12098c88911ba46a43ce908b029a212202bc2d90bfa17fc18a84a101b63e4c911939d2736146c44e87fd11361fd43ce879f0f420e5c276834f24fa2e14098877d0eea19cc052810b06e2016402b40e19112184c07084a101b61ffc1eb87fb0a361e741ec8b8480af162c02b836f064e16823fdc8f311ce4a941a7879d1f6a1e0c3e583d98142293a1ebc0db07ae23cc473888309da01641418f8487af036c25083150bfe17f416c92230a361f149ce939b0f3a1e7c3d087f5170a04c43be877524fa028405280a307b20f5c25d810b0ce6205443e887b0ff6162c1b880570dde0c9c1b74815850603f417f805904064d2444547ff81b612840098537119a233c1a792a50f3a3ed43c187ff0f950386009853701c2213407290f102e5038644480130a6e0534427885b23520b643ce80e10fff0284527934902e1113644488b3116222ac276849f254a1e743d090410eea41e446585ff0bfa44c4449844d029a212a226c2d9093e1ffc309831501b649f4339837100a20164442887882b3222422688a1102a23441a7849f12b60564428931701b60b9c3ce8fb50f0622f43e548d19112236c27682e702b2) (ReplayFast.packedGroup 6 0x62558c27905062ac2446c0591119421e80e85e8a0fb00648bc507584fa0be2839c1eb1e5512ce259918c8f9b4a3c3e6426785460a9413350618cfe19f49474acf84fa2b3a829cc6f064244e400c504b881a267a817c59322d60182816c48309261a92813cb0904062b82810c2d705a625a2122c2790489403e340821c9faf047417791528ee70d3c20087729f833cbc17b8f049f3313e47c3c41721ad16362b5858c9f0b09c44fd4edb9db627ea7b0d02d262d3b6e13b89e4976708244a84bb18af615f424a86a104d51de62f186488deb1d7c23b90b486e70dcc02c86f50ef12ebe6a683111ad52eae208939096f31a9c33e866e96af3adc1848ea891533c146f788a904623f4c7ab4b2b85a639a256ac28d0d024bd2552c1ef019117662ec90de9097156c4254a8f87fa0062513c42b25cd23ae9fb87e68ddf17740e381e28ccf178c323466586223ada122c2d709420bec1229054828b05142e1c15300c5091625c934682ef170c12280a102ee07e20a2c14516f1052e3ce9316828b2ecc0a29397165505160a28b5705a6052c47541458cca05145d7466582862a3c16c86ef144e199c06d8665097623b613f8ff491d7289c377c14502a22eba333c063077a2a3c81b8eda8ccb23ac4768151144e043606d82d90d6641fc332866704fe1d6c3ae875f20763fd47da8b39205641e42358675021604349c790f5211242942d88039004e1bba0a2c4ef028a2a3c16c911f070a2d5c3408e6905f6289c10e8aa4828b05145ab83bd00c50516169814b144e0514031414b80c639a45d786b702962a3c84c8471021e0a0c3a99337053e2b542f981b927de060c0fe8bb1016617ec5d54edb82aa2eba736c10f266d39a625093170f522aae3b29086954b09f456a426184be09842bf477b8d662a9483a87ee897b2aac25e90e28a5f17ec35984f50b9e0e5c297877b0fbe4c8a72fc2df11e90dce251805906e5395615682ab1c97023c2734e47a30a4a843a54e4380621952557c2ef1c85275e557827f04e2275a557caaf04ea276a721c60d22f539066e58ea5045e3a2270fc4a12161384e26982be915322a47704e0f9b0608bc6a34dc583a6075c748822f1da52f5657b8bd49b7300ec2b6916c9b6f1cc48904d95980a3ada6c8c02927ad318663082109af7074c7334d1186d22372602cc051cdd33ce63781fa99a71c3c3a043f5863e0c841fa8018996f3a646a681d91e0132a618f83210032109c8704c9d88fe4f0a642cc6f0c99320e637864698ff192c2b9864e98fb1cc44384c6f8c1a006490f4c639d6a35a40e98e6c98a7314c0cd819918c5314e62981a71a2131ae6378d91034e31aa637c19b033231ba611cc571a0e068469a4c0f9b2a020c6964c099d3237341158e8a980f07bc3254c0583a635aa3eac7d5180a301c0e98d64980f39a4602c1d903aa3472110c22104d9300e29d868524d12ffe01892a297fb00c49058f950d4d2fee0e98dc91bae08b46e54bf983b238f25f4cbe91b72397c1178e4a97d32fa46e2822b1ca92fa6118822d1b6d2f566e18bc39b6a07646774b539c8e349c0ec8e8295f708c46ad4af795ee074c0eb8dd295ef33c40ea8cfe8fa7267480281748f971f4c3e54a638b5e41824b8c971129e098c7e38a6292e31a0435386ad1f8e120c4b84a638d02427413547978d6e043c16f879721cd26be0ec8c0e933b14cc29a900e92ff035c839495ba32e39840e98d5a929f06bc7f4490d84920ada484c1170579240e15b8ca9057924064a98411129511961a3846491ff0bf43ad876311f3410482f93f491e30fc409d47a5821e0b443d282fa91cf03b417890f891c318548fa48df8aa200b4197458180b616048f147fd8ffa1be246ec1a111b7009496e48d189fa435a466cf2f1dc20a6473748c9882225fc8b3418b831609aa45ec4a9117a19b4352488184ea2202458c4831162427245ec5590aae4182459c01100f122c62ab86ac915308ac6f748a78a8a063c95948a18af60d7244fd2770d5522760fa8e2e91371bb42b29292912b42fc2f6489383423aba058c0ed016204ea448ce231d52066c0cc8f29197e00c442c488b88a241f2444c4f32061220e91b90209103085c76d40d38d6e0b4c17d903b01a61d8a43fc6190b620ed42eb487d89b6112c26690ed1fde0df41e5487b83364482371c03d02c21ccc371852b239d1d1e0cd92fb2241152e2b5854b034a1d1a43cc529236521c62b78fea90cf1c1c8eb48619fe644223b7c9b70e3117fe2ff92770bfe00c45fd84db089e112c22884cd180a1dbc6018bd510be302443081b117d2195422a8c07079a0ed456a819b045e2fe45fe8249044d218642f847b090e1aaa42fc44f0896125a419c03103624d9a3b7c44b1fde17fc1bf90ed1092136c26683cb03c2194a2ffc84917f62f0c42f8bff0ede03cc4308c051066069c0f08bd5180e17fc60182930dd917fe1da85fe90c3212442f886117fd1dbe424885f17fe1dbc430c699036621646048fe90dda008c5ea81d103c2300c5f48c07076a1c643b8c7710e12027a3b7c84917862fec60281a717aa20cc0e881e1180e1524311886118060da491d83b50ede1f043dd91b90b21218626d844b099a43b47f783cb085610b45f4892501ae018a419cc051786121423d865318060e3c1b488610f5a30244198be890c3300c5ea8bfb09b6)) (q (ReplayFast.packedGroup 6 0x26ea0c8c181052e06440e88d6b1d6e070c73780850f4e1cdc7ef8095005637ba53ccb7b170e0c945ba4a6b93722ecc4c74a2f83860b9c515c1172302049a16ed2df171e0b8458e41818302050c16e47958e66404216ec181027e0b721b7c2191c5d0b760c0814105ba0bc4797898f13020b4c4dd42dd83021e541b7814105b91e5609e81808da72ac48574675924601f43ca8ccc8ce707bc3234401934a26b4200899a8ce34e047a542db9e760b6c6b5440f881e26921b7c923130226ec35b90de85bb2d1c58e8a170e9a2e3a0c0c18105ba0dbc27d815102aa410c23986710ce64fbc03e8ccd23663cbc33a8faf12f601644a24675922e249c4888307163d19ce27d904302aa05449f78a6a8ce313ec821815502a24fbc03e8ccd121e24cc02c892888e728bc369867486df19c40a6867306de4b447978eb708e60c1c53c8a2b157529e634085a705164fb48868183090606dc2b2921b018e196c6424a2b9f5e2792183c681060e3c1482381a3032e454a239ca1714560a2c239910c94574b447978ac5060e0a04782467394fa29c44e7836f15420b4c75b8f2f0ce60a0c1838f048ce3057c25a893b06de2b549f6847312a20a3413e8f0488e7198c5bd8b47171e2cc43ef84f51f910dbe51786d314f90c1e12788071c5d0b7616e814f02a644440ab92c3220a19c42398fb312e50b760ab8a711542053c4e782dd06260ba41b742dd850e0c1c16e8a60900f066c0cc90f91e951e564cd805912a11b4e17991e11e5d19d654082f314b64794797467394920a2c13f8f048ce3282413a8b1088e728ec13a8b3a86df1d345304181830205440a6917b137106462f68afd1ea106060c88155228206440c0836f232e476a20ec2d3125d0dbe0c083279262264c12dc2df12f106060c08f2f05e60c9c1b7893d083a2ee451e8b6d241e096c27a9334883b3d4427d8c41188a10748bc8a0b15fe12bc34087df235a3ed4965901e883b28ac7d78b5a86df2df45c88b4922f229fa193cf2f05e608cc0c08eb70ce224c4104841d126a24fc40488071266243c4948aff0d66103c25181830fbe1f9c71790410eee1b4c36a84730ce619d430e85f510e20dbc39383270f2919c653c8671135226145da89268ce33d4427d8c41188a2cd43598aff0fbe3ed482088830da6042433884af235a407a59ac91d1f5e25f220ec20909f6107459a8955041225349f2894a94f329e45bf8b4b14362ed65da920e94f3262453c87df15ff13d487a4a79966225e2535c07d199a23a6884891883030604551857111d2173c53548e98b9e29e22b8c5cf2319060675b8f2f05e6060449e89910ae22ee451e8b6d2132483c137871d095e1a04354902b0cc64bf22b8c9830b9a3adc0878b310d6e11c43ad87df0ea60bec14f826f037207540f189ef15fe47ac97e86710cc623a20c0c2f3046618647aa81f703e607b46d58e2f1cde00f42fe87350e5205e40c082090ae224c44c9897923d624628d9d1b3236e476e49782d3127d46de88489c4a36746cc8e8934505b2016487251b3a212286c16f8a0094d729ac54a519785b247ea551caa3232e500c5c8518da31a2dfc1688b5c954729fc55182d314e5465e16c82df1691463616c82df1681454e66685211c5d45060ab8190976b45048b341918322454c0a985cd176a45ee4c089bb127645a44d24bb5977e2ed45b48a9f22f313d459893e2a2a706447a88153134a173c4dc4191a2a606428b6c1eb1e5d454e6b58def0056219e2f681d1233a158473791b1010a219c7aa4ff39fe6475a0c8cf5115fa06448a98bbf0b9e2eda8a9c6b322d906467a88afd03c607140e38eb709fe049c9428565022613fc916866b063a00d437685450d923e940ca81911e9600dc7178b078c4615249e34afda2a62c1c2e78afca2db35ac7a881e3037243b479d83b516f62a445ac82d908e2043c9ac4cdd8a6a33728b4d16722b32cc43ef51538ba217545da5145854a465a897c6b3167944a668181d91bb11a1629a92708b5f12ac32985af27a50d2e342834aa24317442ea8a2aa23317442ea8b7ca21f40cc5b55105a21e0c1e1839104a21f3c141848ef88c130b843045109928e01644c3510586223cba0e4c393039112f620484a30cee12f2297c4050a5d12f62fd834f09790e8620f83a125350fb61f68494a1fb1b7418950f9a4ee33320c5c685031543ae3ed929a91e3143c4784fb79fe23c3a16dc3b51ea10af60c38cf28393072415e424385b6090a1fdc3f507f52abe05e8aae91c315244704543863e150a46fc3b511bd02c617880b09163124c458401d802a0072121c6b5048511762b2845c810f021c7db447185be11c2872ca0d05a2274a1d0c48f0d060e827c8c65323050476073811c9cbf3e4472f4fe588663f92829c3e90929150e29b854320a52a3e18f8321151d0cd619a83c8a1c74ba49334465a72a1192870c0ef031209a27c7c3931f1e1512847d21b13c93b6e85c827f211d0cde254866d066d23b606d88ec95632ac476d50bfa72e25d2517c2f3162a3cba3b3c21526f501d62258074885312bc3b38429066a117c3358691145e42fa86fd05512e5047608e82ef21f142fe225851509fa2bce1c98af2a16f275435d839320ee4d6a85ac68109520a2c88250a3a0760bec23b846b214542c614192daa157112c99c901ea12b00d41c643f787ee) (ReplayFast.packedGroup 6 0x21475b862705363654107873f0e761ee47f381bf0a4a14a42c8403783023cec02480351d6e46bc6028d6b04ee01240c08f3b0abe00d48d78e6f010a333414d82a7004a0c741af80950e0a1bec01b805c8537065432a41bb804a31dc97588148093060479d82771ad63d44024837f233e0aec7a18f4b0c42193c4d380710dd901267a881811e760c7413b835f1ad6333401280350ace0a9c75b81d9037636ac14d8f4306fa3d2c0d386230a9236e471780491fc50a6e6668d6b04ee060479d8f511d6e07642b38035054e009418e835f0762027c38286fb02e606549b58037806e3f8a0ddc1811e76159c01a8d6b004a09dc1af8c770e0a1bec9b8819502e5060613b8d6b060e00c475b88df1ea226d413b830706be35ac75b88df1ea226dc1c38f4b0a9a0ffc0c08511143a39bc04281bb1b56030c43f8f550c3a15ac8c591d68377153404286ff075613b40168c3f188631dc38287010e521db47f3887b066206fc8eb81bb1c5e2b042db8f550f3a07cc3c9829b1e5d287601891ae936f35ac7a189b703a23654905919d1e96193433a81ef010636aa4dbc3af005a1dc404f85250a9a1c047a58fe7277e46d473748df86be0b8244ec0830ce921fe31a84408ee300b41d79117013d1bfe01689b7065d0c1e191827706be35ac6668eb705c23d4437f8d95233a184c50e830707191bfe6b5827706be3adc666802d0ee23d2c0d3854d10fe1c1463b80951b560014042805d1cde1bfc0f7879b23aa3d5243fc1a70f721bec8ea805d102a3d54433c03b113a36aa3b8cd6b04ee3adc1af877105c23d44016863f10cd1dc61af82e11ea200b41918f43071a0ebc04f87050e021db47f3832f0a4a46d4737919d060f16a48cd42e1805a07641da877111bd09de13b83071d6e35ac43f8a7900620b844dac1d125450b86018861305c23d0c31f86351e963d544da87011fbe3f9c3a08abb1b5600fc5658ae1818601e2565c195041d2aee2b08ae31cde083c0ee819502e126d62b58031005a31dc6d5803f018601e40ca81ad1c5e02548dd820e85c300b417089b50e0a1c043b68fe715763d2c2a68365065d2aee31893bf1eaa2ac6737808523ad29e643f8d6b060e3adc0c08511233a39bc6028ab114f23d0a558c085005a26d433a87011e963f9c20991d71ea926d6170809e90ff35ac18389b51e862ac40638f510aa23adc0ec802d0302144421f8abb1b5631dc38486f310fe18347aa4abb806200fc8c381b500f12ac64da8f43060e06042888a79818e1112209c573082526d66b58f51076a3adc0ec802d060e027c382876d11be0d9493b8f4a882706d485e430784ee0c1c7a18ccd1d6e35ac2098f51136a184c50ec63f0c6a3d2c4868f54936b35ac75b8ccd060e104c7a88f43004a0604288843d07a246747378c05010a02543808fe70e16475c7aa83eb1b5622f601c80a888273d0c01281810a2207642a883b5013e1c1438087090eda1c2c379912d10fe3d2c7aa8639087a0f441f58dab0072020c0544307882635ac666818107fe03240a9813f029a22f413b86131d6e0d9c1d78b6f150628749d18b23060e3d2c0d392e527810c1e2d38acb172e0c1c16c8f2e917b02cc5ca44139d6e35ac66681810a22104c45e8f43088a18fc31a86131e963d5413b890d834e46fc737802506d215348ea8db90f7638bc37e937103ce36aa45ecd6b0e3609da200c40108224a0a209cd6b199a3adc7a888bd1e8609dc0c08ccd082607640128323076a15444ca809f27021c247a586f30c7221fc7aa48bd9ad63d441d8899506ce09da33ac3650ce9201e04f8fe1277119d61d7854d238917b62a483b5136916660e885ec882714442228f43076210064d3841313290b861d883af1ea2442c79d42dd917a1c0215dc3b1076a3d0c0c8c37f1e7506060c88181056f13ec82d427b8af242f213bcff11e7509362e681e2832309dc09f819104ee060413d813d0282263c15d8675049a3adc97f8962849b0bb42a18fd703861ae435d8eb7056e16647e0824d09620924352856519e50aee5ce82ed0466184c0ca81831c5e0aec16e835f0b523d2c2b68feb0e5e1e6c2c8854d0ca63cea16ec43f08023d0a15dcfd725321ae40b48c6e84f709dc0c08141131e0bbc79789bb05ae25ca13bc18103220b8475b827b04ee0bac7978fc105160aec16c890b15c2409c40381c324c2078c2f090491c5d0aee1758fc11492080c4038a531c5e070c486427784f609dc15d814d05ba3c14369c27f1f090b763098eb70da6065453c814d05ba09bc17d875b15622aec8458b2d13f6036c96c4abb976e4b8459d449d893a1c5a558cae721162c2253cc29703a2070c1078d6b1cde1cec45ecfe70f4d1b4e0a686d285772a849cb8a6084f709dc13d82bb158a4fb424190f085771a041758117029a285c46a8eb714f2201c717818f049228fc15d9091117a1ac459e8b8684f7053475b861304f606542d382111e961cfc3dc859306be3fc4558427b963a285c562827b215d2ac679d938106ca031c7a14a7f821a3f2484b907e94f33c140a68281142d0b860c0819102a609de08b8c4505c2057c13b828d096a336491593e10b3e28fa13bc2e102be045c13b829321f63c147d3930b1fe23cec53c8271165a4c34593427785c224ec4b989bb131e254406f867704ee49aa170c2e71e5e24ec891897305c2))) (q (q (ReplayFast.packedGroup 6 0x4e5c7d78471163e40ac93783df00c62aec48a4895922e24bc3598b3d05b226dc47688b911762252462c15102aa050c36d88c5118e24f255dc28b030641b4539c691036d231e7d78924918b0bd45518a0b14e623144638ab194fe12ec4764895897629fa165c1d1059516e61cd90d7078e33744d188950abe2bcc2dc8485201129e63ef8f8a943b141c33b90c9207d26de16c86b311da41fc25d890d0eb9269e59e8062921b40ac7ff45b58b6a2432098c2530261257e2e59077208d012602489b8929f0334111490d9e7a330c1b48f3091c300c40b948df83a63582466c50125a521fe254866b0d4921c6088941287ef0c7c19083f690cf004411148078b4e466a3feccf71abe11546b447c199ee08ac69f47a7852e08a22e5c55d0b951e66093811102bd06a61c390ca830306047578e99035232623c9c1af070e00c4944474789264d82398c73126810fe61b483f88e8300c4950470b80764daa371c4a909623fba300c501264d17c6258807c8ad3156c2b445b58b6a3ccc1b58cc08b6f021437f45b586ca0d9c66245b1896a0a5223ac44b08e916b649081448b1712947234587810617b22bec56d0b1d14a63358fc485c30da4170447386e21a9a20dcb1d226e2e1a1d2c0db26410d4e25883a5006a12c41a9803107490eae4b5913712310e96950909a81cf039c09d436f8516437204fc0312429026e3ed826880f3020c03c40038136000c04f42bb8d020a52023c0bf008e17c2158cb89226e2862108c19b1901011e02380be832304e40af4181830233140d18efe8303069c0d28cb282930d7c1a3410b86d20602040c5b303ae0e9203cc025010100ce75b810b032201e47a18149006215842db8f4b0c4e00cc0e88171032a06b40d88e2f180a07bc6d5887b0e661cec10881ed1f8100ce75b80791e8616dc7a58627029206440858033075235ac1588e6f010a026c3808fdf1fce1d043d3820f032a066c0d28e2f1e0a010c90281f304922332158c561006207740f781711b5606b41b7415d83a2162a0a4c191021605240e88bfe82933d5401983a90292064450e810a829339bc2da8d6b236a02142c387368103474c97d809680f3042c0c88031136a06440858031006635ac1df8f3b005a3adc1d480811eaa18d42dc82bb1e9615341588e6f010a027437f87050e020d7c3948fe7037e1e9c294829700f238bc0cd887b1fd636ac11980c307d6433c221814902ba11ca03cc031008606b42be807908361842158c10b01023d5415d8f4b0322158401880331ad60efc79d802d1d6e07740f781711b5606b463b87471c5d02060c88561021600c40198d6b077e3cec01683c107763adc1d48c41188a0df473785bf277e07747a581710c3a06540d883ab0562073c040809886fb02147f9809c83233adc01983a91ea216dc7a586230a9206447a18d6b03b216b47aa837d0c0116b62a488e1100e1f0400185879fbe026a1becf511d6e07d46d581e91cde161c1be41919ea216dc7a585491d6e188c0858033075235ac0ec81910b5a3d542d886019c5e066c2b685731cde07bc10c8daa8b63010c0d6920519b214822d6cf510066042c2db8d6b03223adc0ec8f4b0c460ea42d8856b11c21efc3e086f30e663f9c3cc8fdf0e8616b4717819b10f6449c4388601041a36ac73782d722d916b60188033075206b42d68dab0106026a0c8c10b1d6e237c0c846af83363f322fec56518dd16de93b810a8b5b00fc57042bb870e0aea2b9c5b3082745249cf437d8b663ef42fe410b9d6e00cc1d48ccd0826042c1be8f431ad630142b98f4b034e0dac2bc8dab03ce236c7174579804a020c3fe93708ae7333475b8413021607441be8f43180a253c71785730b163d522b9c199007600cc6b580250752187c9a087270e5a1ccc38186fd0e76025c9b5821101060d9c6d58f3b03d63f3c0d98fc087f34b94896437d83a200cc1d483bf1e7635ac60280290b7e0df47aa863503de36ac01c8083012e1c14380876d0e1644b47a5857301520f44308437d8b7e00cc6b583bf1e760df47a5863f20c9042e2098ccd1d6e00cc1d4810b1e8635ac012809f0e0a1c0439486fb1fce0fe42bc8f4b034e0dac9b581bb10cd15e601984131d6e33340858d6b004a0ea404f87050e521c047f383f90af239bc8da85290b5a38bc01d819902f916b631885730b7207d40d786af1f3e18422bcc41300663adc666810b1ad600941d4809f0e0a1ca43808fe707f218c42e443f99ad6333475b8f55268238bc5588f551e8607740f38dab01920fe41e9895e821700cc1d483bf1e7635ac014809f0e0a1c047ef87290eda1bec7f38741225a3d2c2bc8e2f007606649a08f55021639bc8da852902f915e66b583bf1e760ea42bc81af0b5a0d7c1978525236a466c7374413999a3adc7a88d6b03b2009401983a9013e1c2437987010e0a1ca437d8fdf0e823f9c9fc8e6f075207642098f5502171c2c01281ef1b5600e404181e91c5e06640bc86e300b6082c05380dd021609e416a8ff488274eec9a088e10aa2153c7178f4b1e763d5c0d7803525410eae75b8fc1062601521bec61d12190c1e2a889b2857718e4209429b8c4e36da13bc5b90c990606014854d102a45ac8ea413184aa1252024c131134d00de2b685910f364e7a019cd6b04ee0d7c0c08f3b009200dc1bf8033233e3d0c7a591af1cde) (ReplayFast.packedGroup 6 0x8b482244a59ba63aec22a8ed2893712648f7447189de3d8222bc4a90d49114e0e98e848847356c75381d91e410e669908062869b0d3403143239a76126c76a404182ae05541918453073205440a18041124e249448c890f08e2245c16388108083010427d814302a2410c493891b1232243c27a82d9272e108c48a806327de41b4488866304fa4be47e4442389ea115a1a6c4a306990c8e229839902860c8c21184a509e2264a252ca7f01e6107441e862b118d108e19180f3058e2ecc1638041263e0ffc0a18423127e26f44b3827f01b64bbc809875d15c2018a211c14301e616e441e432380824c7c1ff8143084612944c9893f136213d413f8faf01b60e5c4c29013058e018c4b3906d2306175433183230f021b02252c041263e108c27d9043028603cc252893115fe261c4c584f520da460c251866306463f243ef87e721161ddc4b5933d27de23a2252c04102861294163841d09ea44bc031906d0cc63f24315caab0fd11296257912f00c641b433184f51f9240c43f48765094a4fb4496881710321d82252c835094a24ac10189288c1f335463483b519c913c645c899089370ed475f44538732126c1cc8453028a183c27889a88c1f0e644c444f1873241b43318143126a129616c907f11da1d7425d924888a70e64229849b82a22472229c39908a618ac0a1912f074a2a521a6c4f101ae0c941a6871688af0c9424d86690f1a115a134c68101ca0a3413443c38d021d9a1ccc15102aa055c1cc89190082050c498931f082e262c2178991078625e4573899287870e641638bb28733010498f842f082e0f0c0a1890f124a0e6448b9033116e249a1ccc92502860e6449343c38082050c98f8417085e0f0c2528faf112a22d44c244a5927e24bc49e8937083a215413f9038878710bc16383c301b64c847c880628787050c5ff893e8733184c2dc4075962a0e62020c15502a21b7c0208075123101060aa84a50fc203cc03a84fb0dbe0f0c257860f089632d446288231312264c27a85cf0ef614bc4b580411315231603a88f4894b01d436f814312610106340804100ee431c25287da91732ed44bc47e181e613ec1e184af0c1e32d4850807700821a1c836460f81e601d436f8afe894b02dc7cd407582aa01d207bc4a5196a010403b407582a201d40a180f714fe249a07bc075124e03dc28f814300ea231207bc6db00ea0f0c0288a3d01ee183c5de46f58ba21754549407582aa01d208ac1c5022901d60a886db028622e427d83c300ea245c169890f163e2cc43aa8fb30eb6085417d826f124a49bc23888b7122a0cb4883914b082e1bd203ac14311721acc1e1805113de01d237ac39b177101d635984fb0786014403a82d90de901d63599055095e01442858a59225e1bd43408a6f059a01d40208cb503060a2c03b82632566196c3f049ef85a61bd245cc3c300a20b1c0a186db0d6622e44f782c70b72295245cc6db078601446028c3f1172249261fc2d90d661bd2602c6db02862ffe2dc893c93df0b6437a85b913dd1bd613f86f48c1f0b1c7c840458c1e45fa020c041008a3ec237ad0ad05f61bd481d4bb9a1b60f1a5dbc2150ea92ed64989169131118ae5bf912f02890f0e0aa83c30c5623d636d815713210f0e1e1815702a21474315899313122bfc297922f20da262c34892731fe10f0e0ab86db0246050c0a8851d0a3e13ec315850b176a0b1c498899312322bfc4bc8327245e41b4873866b0e460f0c3fb88d111ea262a5dac15702a218ac5d9cf9115fd2e5650d8b7d84ea2c825adc7230fee4e8257fcaff13252cd652191e915652cb627a877a96471d3458d43c3889642ac2ee86bd07852c464988063262624621ccc39923f22c8257fc6b300c62cf448c425b84b624c2571ca7b05be2d121ccc39915c52bf650d8a0105be2712573ce5f21cd2b8e8f28a5a8e43174410393530e4212ec96a4ae18b9e40ac87187d895970bc44ba441d85b210723c0c781076d18ae0a1862a8fb31df481587d88c5705440aa862a95770ab472549b7a5de425c9924813a1b2018a315c8130c562b2a462c27f157626dc3ae859520564364462906d0cc61a4434a86c10b9a3a7255dc27f058e2aea565c92715960b1c53f4acb84fe2aee4b3893f25de036c3ae90132056018c9a1932494ff24fc7d789849463198c9db49b7a3fa0bea462ca9d1f5e2d9a44acfaf1305204e0aa862b0db626f2315c1550c551d8616c8ab08c57050c44a86db02a223142dcc2c7022e1acc2858811121e202c4958b3d04fe081c2e885b9126e018c18093e50bf61d6c3ae875f0ec224d4820902b20f21f3c21486d1264a4894315893308ee11ac1b5908890230b6445c89131026204455848b985b21acc9a9875b0eba3ed4820902b1172220a463c5cf15fd16e6163811709f6142c13f83010eba40ac8b08935082e0e6c1e3831d0b71231636d883d907a0b6449e483d924a20fc41e8ab1127922ee53f82d909763b6a45cc4bb266122560a18151118a055444a447188e240ac8b3891c916f2c7c3aa926f042a247c48a828b0306215434082690fea03647fe9028916b1acc16c907f11da1d6c3ae84bb146240ac36188b7116a043244ac6b309f622ec44a82d31172243c59e827f05f61d748159167126a018c7c392ed20d922ee44a82d31172243c13f82fb0eb6410447a89369173)) (q (ReplayFast.packedGroup 6 0xb147c9917512ba255c80082e50b9e0a1c4b247ed8ef213bc3c588eb0fda189428882f505b2057c31588808f171de445388eb0f1605344e0478b8fda189427f877902a6015416c84ef0c5612a43c5906e91d704fc475813d122523ae3bc88a7894213bc98b879f20561e2c3f68fdb0c4922063c5927e903f0bac1a58a3e8fdb503c3bc47a5893213ac85d87a120f212723bcc77927ce1de40aa87a48f8f173c45c47a58f4a1de40a889128f4b1f1c3bc87a505b21acc83f8b3d11da1d7431284bb12191f1e3bc814302aa24aa3d2c77902aa259a3bcc7a50ef204fc4b147a5829a258a3bccb090d66294c4f68b3d0c4a12a44f680db0ef2015416c827f1fea0bec25d875d20561e36835878b8cc63f223bcc15312c50ca620483288e3f13bc3d24715897612e414e47138e2a1fb219dc33b191e31b2362c1cb02391896031862502aa2c02312c62514a2194e09f80628c4b2c143128ae51f2627ac329814f00a9194e5828625272e2b92312c6250b860152312c62513d6128498b87a90eca41fc5824625960a144427785c300aa0e1416c862b00aa0a3425a86811f920bec331827d15aa1aac90689408b3b0d3c203849f01b61c7c8d4457d8b3a17d20cfc19f0af9185e3128ec11d92185c76546258c4a188430d8ed08c4b23e476145f59eda187c3128f768b3b18743138f708a2b33bc22a8d1e89af12ac9844287850e43f2231c1d71c91103e3298a62880323ac9bb43c588661de207cc4a109de03e44fe823108e102960a980a4862743640a242e9816641f2173c31d20d20062164c4011336103c4dc41c98b3a06da0bbc59d275d02960ab80a502ee2ec416482e921f905de0bb8141127605dc0a0893d03920b9c25084ef21761e7c8158177028224d4463893e83930b9c05282c90dde12842778bb121761e7c2ca82e915e243640e4806285cf05dc0a0814f121d0b0e1728908849b0cec87541c9a80e145434088a70cd64e520bbc177014a0b245d889bb049a260417490fd13722cc43ef81c922ce26920e4c177039226ec5d882c9014a0ba487e89b9049a260416f86b321ce1c8c3fb86d50bea17cc38e875301b63efc2358ae7135a2cc4389810f03a2440c4cd82f5226a0a7c5ab8d5d00b24afa126c0a505920b9454941c982ee053c491417789de02941648bb102ee12848ba81c905d243f412682c30d66447c4c19000849b140427791750f3e165434090d900c612a428a824d0d66447c800881f0b9a078c0e29185204a05ca126c4ef22ea1e7c2ca90d900c612844c290450cc641c20e4c177014a0b2417281c324c21ac42779175049a40020bbc4ef02ee0722161c9bd135223244c241c9829e4d920bbc4ef014a2ec4172806d0f1a49840a786b1123a24948c885cf27221e7c81586bf0cd20724031408b81161e2a052c157028202940bb8972848719a406b87c6839313fc9834177814a13bc0bb81c90dba0c4c496911f12d107260e4897509424c5c35984ef125a447c4b4806d078a25ba0e4c14f122905de4bb80a5828202940bb86dd062630fa0bbc1c9014a0b2412182c302ee1d345178a7082ef1acc164846305ce070c075821502ed0b0e05289ba848702945788c228393050405281c90dba053c51d89cf06263ecc50441c9814a072412182c30d66053c554908b145228e425d87df0d89118e5968fb314aa2d62121c2430587053c4e7424395e2053c5d941c9814a053c51d40a5814a0b0c0e4824302822ee4497424383920b0c05282c91762050453a9137153a220425493f283930504161814f15fd029605281c901e6486413a824283930b2408b806d06260b9c8aa81c301d61b7426b84d109ba1ac435c89031f26004400f80cd226e2b84254906f202a118c0e44ae189de45d40a28bbd078b173c80040a5814a04a40a78ae0814b045c036831322aa053c36e86b1014a01b42779391078a1e7c5168a3d20561b162e786c4927314ec2ce867f1271197611293190cba1aa25bccb790d591f3603492a68a5314a433687cc987f25cc611c93b2066260238bc7170fbd0cd6215833486272ec4189434186820f224c1c9830b9e25f2602c4ed09d605125ffc0d71c3d2ee63a6892c976b458c54e4bb3941228ec7d989fa84872ecc4dd8981048625ca5d9d13f122e26149f8896897630c441648032965b2a7c5b48fb3177d2bfe48a8ae1921e245c7d98926955744dc5b1486790ce415a121c67704852a560bd8e3503423dba161c2e705862a4e0e18a2a94ff49e41eb4a558b9e2cb24fec4a101b6434c8ba40f98942036c07c917491d323a446349ef83b23ab24ccc49f08e122ce00b88b28f1b0b0c87e431385ce0c4a3c3c78d13311dce3c392290ee525c6331889f020d23e630a8ec488c719fc23148f586f208a2189c2c30625072633681c891d31044475425b883a096a239c59d08e50df60e9837c918b074493648b9808249922c5c4f70b1522de0128c768217069c085487f8cfa21fa04fc1ad013d14a633e8528916b143485b44298a1610a244ac67f17610dce251837290ab0a1c4b8483d8d124f7a408c1a11b711f8602090928f1b0a4c7d3478198a6308a3bbc0bd003243da35dc6bb222516e616c85b88ecf10344c3438585b20e1238bd04113f91b7e63786488c571f7c47c87e68b730bf41c2c75b070a3ed482084bb097248e2278c29d08da) (q (ReplayFast.packedGroup 6 0x179402a416982d201522f0c5e100a917a60e885e8858f0b1c10e81550f1923ae0868fc88f1b05444de8991124a09fc2578143127a0b6406d88eb0eb61d7418f8fb52056035c097806309761e32475c991028641fc49e42c782ae08764dc81530dc208740194289a606015210ec9b9043a053451c421d843a01541638b69171a3ebc477421d91d608744798a9e843b08745df8b8d120a241c16c8289147223b417d84bb098e1d7481588c5821a1b0a144cb8d177e0b6410e88eb0512231414688f905d61b8478348f9963e2da2144c8eb051203945df8681201e23e490d421d977e23ac5c6826f04fe09f451c8adf0d0204f4072821d24362a7c47ccbb716d123ce08880b1137123ae47588ef953e04fc4dc48eb92ea23ac5c68a3904f2037c5df867724d523ae0a689b891cf0bac95848d989e619a416c86b31fb9235e17587e089fb13f483790a10cc6266454548d598d235d468b86791b01234e67c8ced18a219e467e47fd98c648f43fe81d31b76115473148cfa47a1ff40ec8ded1e6a11547a7481f8d021f6c13540138026207a362c0130d890936009824c823b004c08e4529802614a2465c013252d2326009895e8137004c04d40e78026039a1d0c0130741230e0098af2916b004c7c748ab80264182214c0130851223e00988b48bb3004c2ec4881802641da439c01311cd20f6009883c90df004c947486b80264472434c01321092196009917690c7004c93147db80261f6a2e0c0130b811b2600986c8823f004c08f47d180261f4242dc0131fc5215e0098fa48727004c1c9411b8026046a42ac0131f55151600985448043004c010485180821b820e1c1c300a909ce4eb827304fa0a044fa455d8aba400a2ddc30f0b751aae25a86aa8bcf2fa42f38844909b304c8608bea8b7702943ba85c90ac217a42dd85bd1099213e7438dc708aa39da426c0a500aa211c60d85010246139a423c5ff1832074c5f245e7846208bc2f3484597f601ba420c54910210c3618682948d8f1b1c5a9854108aa2f0a363c1d503ae1b1a41dc83b108208ac5e1484197f2346241dcaf703aa075c1158d2a905b44a407a8c6903b2328a414c7cb103608ac40248238a7e48c433747ed8fda208c76e822f1e3d208e3f6823104563bd240dce911a8e074c72947c78f8e380a3bad2c50eea0c3c1858f21014a0b14701823104563e0c7e38ef69017029402a81d703b245147244775861e0c2c18280a500aa0b140a79121101609d442a87749017356c0ec8ea6900b2bdc6e147ed9c02377c1168de68fab156c0ba8e03200a1f1e1158ef68eeb17444ba4715a4262f722f3d1991d11012602492350bce102c4d245e7a46a26822a1ce0503b234122a0c3a31a3d14de08c8776899309bc7e24425894209fc8d143fda4fe018a1fbc4ef0e42081c236883686eb0dd41ae43f58cc63f6a190d26100a90c7e3af90790eb641047da90b9211a429218ec01322750b9e8c98286803f0b1c02a40138e2a0c74009801f029a213200fc4250a861c5400988d7063a0b9c46788d50942007c46488aa803f10942a187150026235c18e82e7119e235425091890f3e40ac2ca8541058e223c86c84c911a50066191816d0289004e009831d003e0ba41fb83ff00320c7c19083fd0be63f0c2a08537027e053409283f5260e05d22a0c31d05ce150c2a085370bce1c54212831d0032004c190801f063e04fc0a687751f860ba41fe83f70be60ffc3e384f507ea235443288ab223e23621fac4250f8e13d41fa8857108e213c435885a87eb10941fa886f118639b448543f59f1a1e747da904107ea218c9c5887287eb0fd403f88ca8f8f1c5418e82e7084a233c477885111e60fd44344775a2de1c5418e82e7084a150c447862d8dc23d42212c4250639150e654831d8a860c7400c80fb1075150e18e862d0e2a211441183f50a86202a1fac4a105b24e7491187f50daa17cc1fa8a8f07fe02843ba851a81f713ec07d431d863a18b63168804863b0c740a18715104621144058019063a210416c80db0faa105c41683ff0a8214dc2f387c68fab0fdc1fa80a10be62d6c09944598f5209fc84f431d8faa210441d84a108b20c7441687ed2312018c3cf902b0b9e13223f6c4a10e2a208c7c487a120f212743f6880b2812206a18ec019063a0c84280915a88b320ec420882907b21e7c2ca902b08b2492c2e6881309930c742648fec88b320ec420882907b21e7c8158595063a20b422c80631fda198c933445981ae11623eac4b11052210441d83d90f3e165425488128ef307bc1434763a70e057a38ac0a5002614dc0ba462d829e0064286862c860f3b5469d8ebf1b32020c1834625896a336c12042878faa078e0f1805580aa0a1c0a68966882b0b5420a4217859e085c17d875b0ec61d4482f87152175015602a828711d627c202ac88111f20a1c48984ff0c4a27c43bc82c5074a0152489c779058a015414389f101b64c8431284a9081d243627792108ef30a1c4b38779029a27c23bcc7790942243427484ff21762ab4312490da0b623ae4758055050e054c4b348eb91d639a43bc4903a09e4c5a475c90305a223aa481c88111f304fc1438a5691d70a1c57548a788724e4a440c28712cd1fb606e91328f170e1416c82fa850f23ac143878b12550a1e3f68055029e1de4277911f0d661e2c4ac891300da) (ReplayFast.packedGroup 6 0x1f6c174839e8c030c7c19a804122ce1f7c2bbcb311475127619a831f00821274300857714762364479822b0ea9180619a831f00823ebc519449d893a0c7c0208335095213fc2618681147623cc3aa8b3104de09f410a822d0fbe279497e86c12436461451485cd0fb63f9449144c38c020cd619a831f0082181410a84c28da718f44284605898e0a34340860524ee1aaa302c28d01ca1a0490d8741098f0a340728a8e898705343aa89ba893b3ebc18f43f7849e07f218fc3f7093a0c7c34080e5051a12d400f81070062212c0ba449d863e127419ac335008205344b9449d866a0c7c24e814d12ed1276a0790370cc649fc0a6806287ef0fdc18f814d13090fde1fb831f093a1814322449d829a0c7a20ac75b0eba3ed4820902b200e220a1fbc041063e05344c0431f866a1054369831f093a0fdc13f878b166e0c7c1fb827f0f16127400f84ef271a27f43d480510eca42c49778add110a2ef21fbc49d003e0c7c19a89f9146e0b641c2903707ee41d433184ab1426278a24ec31f066a1e94a0789ff063e007c7c487a90eca2be4a07879f20561e949da84ab13ce169c23bc4c314250c7e020847714661f5416c831e88ef007c2638041093a19a427987d505b211dc7e4449d84fe127483c875f05f60b643ea44c7866a01044fd83a516650c7e020827f11da0bec25d84c70eba0c7c81580d711fa23ec46247d5808228ec1d28bba8da715c420a4477a0321f7c3f484771f6a1b5c3b281330be62be40508a4f13c9180619a804113f6229445186d30c0223b417d84bb0eba40ac4758b3a8c03010496f45718952007c264c4ff081d130e1458960882b2a7c20a84c3099215c42558a050b9e10449c8879f20561f6451892668ae328b417a81290c022a8c17a85708c034e343cf902b07ea1b02264c4c3082a0bd454f87d5099209fc3d2878b16cd13265028a070b9e13f2261c41509861324503940f14191326261833513e60bd420a8681153e010437084c91419130e20a82f5153e04a45168aa304fe1284516878b0f4a0bd49c687a90eca20d45b3879f205642849ca86631f4211c436084c30b9a2d543ce878324aa2d0c3008984882b2a7c0208a09043a036c13f932116c62ab447682fb0976131c3ae92d72056173c20a86c2955b0bd402092d0953f0bd40208aad25a22a7a556cadf05ea0b2c0948aad05b2439458a84a101b61e949c68b670f3a12a47da923120d6198c2b1866b08e231bc263812d014208040ff818f038e1512556c33505ea01045168aad13e52b7e09482f500820b341798a9f145a2ab6506878b206e503c13e8663140e42d44ec4a9f80822dac45f88c115622822516c4a101b609fc66744158cc64e545ac4335a72e0cd400f8041221e0cd400f827101be0b547ec93a3141a0cd400f827101be0b547ec90511fea2d9c25d8414866b2ab40a68a9f274609c454f878b01be0b54289905109de1c8496c92d7093e28dc2558a2d0b9a0cd45124415a4fe198c20a4aad953e2ab413893a30f16249a556ca9f04e20b54828806309fe16ba54fca9f00824e5c4dd4a9f829a09c406f8041272e28ec8098bbb153713fc549c4a9081d27a625487d120d516f6213860d13d2193432585bd0b3e17ba547c4b5020d23ce168900a8ee713cc7e4439f838a0e7a223c823039d0f3647983cc872f0e5c22385cd0ee5214e9c6904d10a5298e250933308e1295e940806294ab15242b681a10b21294e2b085e894a3159434a8691036e00c40ba441b8836285a090c56102411b1e00b88730445185e5a98ed303ae34e22face3d1036075c69544a58d8e12922bec6170afa188c2fa4a3f910211d251ec1ed01cd28e62d38648946b156c3244a2f9d363a7c1fc8c96943315341b2856b26bd282e2a68369102127c66a58d03045e362a4e8cdd91d2e08bc76c4925a67217ba255c4ab147913f67c4866925e112ae4f88a19217e12aca0782c689570b1c2558a3509fa04f454d44fd829e14445c486e1274a2b52255c9250a22053c370927f0cc612ac0a7838b01ca3364146813d020e467c359937709fa18ac0368aa2924b144449289f114321b8434084c9027e2742264d037070a0b6433184c905f527c60a989248fab2d245b287a514151f4e072828d002507460e887d28b5b07442d6468583a21f52090c1d102410b9e0e88684822b07441734055822a01524f6c1d126ad0f161e28054881f074420749eb96320152294c52900a903ae0758054814b029402a49d7a65e01524d1c1d1134527060e892089373074466e45af83a216ba4d6c1d11f21199e3338054915722ac02a499d83a2421a4cccfd700a924860e889208ddf1bbc02a498383a226724b4c1d117f902360e8808c92cf074483240ff83a203fa4b2c1d1258d21be437805492c707447f4445d83a211720e0c1d1038125860e889608b8f07442e34419883201524afd29900a925760e88f9492b3074457a4957a2de01524a0caf100a924f68c7805492574c1c02a4913a6920152431c86300a9242e0e8920a920f454402a490583a2464a47cc1d11f9d23ce0e88fca91df07447e3478d83a240322eec5dd00a907860f0805482cf059c02a417583a205d20eec1dd00a9076e0ed8054838f071c02a41c5838a01520b7c1d102dd05c60e881708bb7176c02a45e38bc601522f7c1d10bdd073e0e881ce8bcb)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xeec057809304de2adc2d381b70736195c916856512c2138c27084d507c2010433186930dba15fc16584530582097c0f883c688a70b2c02082a303ce0cb41e3d14300c61ef44dd898f111225ca18fc4cf0aca4f344b080f1012609bc4ae8031038220a43e38a510d2207a40f38275045637dc6fd8dd318f237fc0858d8e84eb3bbc6568ee91d223bcc0858d9c82ef25d413a84aa81e30f1c049826f12ba00c400781c10b42108c0bb81b7063e03c20bbc95d001e16842e6809304de07a40e081af148e108c01893cd0aca198c0bb8183039a151433585cd04de010416284530dc219241ff8527027a45c424d858f0c4a2c7452d85d500da2c5a312c04105d2297ca078a608b1f2c841748a6489370b14020827109362e3c54085d500da2dfa24dc0410cee163c5c38a7b093644922c7c0410ee61f7c3f3908b20be3e2453e45278a4e01043128271172a28542c78a168c4b01044fc89ff13f6163e27593b11581149e13a827f16fa44bc58d44538b9a09bc3128647105a12aa211c3e505950f1e2e680931076196c54f431f8d2209bc405823d9a9608ac68140f192ba0704018809304de06dc2e693cd008203c40a6813d024a169c2d5937f063d03c634885a7105a17442554093838206544ae803100464f341e381b308460b2c199865b01e20a8c049869508a6149c0ec8d810c4615242b68b070b1e00ec3da8c5f18b21ccc11e8fea8a4f3b3c651805d1d7d114e1e381c1035603c434a80931c32076468b40f1878e1a54229409383820f1c0d580f10d2a38ec1e3869512ba03c4018809319c90cce9188496812705844ae800f279a108c16582a30b420a5c0e083c7036603c40ca802300761eac6fd8d7d1dde3d8c7ad823d01960c5c0bc87270e5a1d143b586e70dfa086c049805b0a4e035c19947ab92ba003c2b293cd08460b2c15185a1052e03c40e0819500461eac393874500ba37dc7748f59047a032c10d8651024a4a4a02ec7ab0e5a1bf401d836900b91eb664f8ebb0e2b38546888ec88b8f373c6d791c91ba116be8e48d1688a703c42298a8f08c603c49e68a8f074607041e381b3035606544ae8031193e3854764836911b5114e22381d908a5111e69481d51b09108e18583c7878e0c3c21143e592ba003c9e68565058a111a1e3c95d001e03c43e585c70e2a1dbc2d085af024607040ca8031279a010421182cb05460cb437086130b4e48c43438693036e0f1c0f483a9147204942738abb07ca109c56c8494884703c4211476f97b626bc61545af81e216bc2118293038116be07881c1032a257401893cd0aca04944b082930d2229443e581e903ce291c1e392cd0baa3a8465c8f0d1e3a042c6d143c7945e0f1c0ec8c5b1aa20fe46aa43c799723c341fc8f1681e307044ae8031279a173455b80f1065616bc55186dd21de053407187d506690cae9e68565155903c63d68123024a117432c82e713aa14ec4ae800d279a00c40e08041156e15944b0865712b60cac057835d078e135416585a7002222143b782c105de057c0789143092a1a4c4d5476f8382257401893cd156e2214091812508ba196402087ad05ce00342b289610a76195c4ad832b0b4e48b44ea876f036e294434d8ade86570cac2198ae18a1e057a56fc8850b4e0f1c057864d09aa0d740f7849522862b6606c80630756404c070476f8752184c0ca93cd035607a40f38a2f2286057c287832b00c60eac56c876f01ae038648a80e1124d2b666d0817b1e123c540858f1092b7169c36e830b244e1ab423e832b0c9a07a44ad4ab78b3226e433d9374955b140441185ee9547117432b90fb038115060ea85430a82348c8e48c54951f33c40e08d37153e196c695822b1a5a06cc0d58d35151e341a54fc45d09fe125a548c1b127952a3e15c93cd18ae47246984a7f8d021aaa2e3c2ad0b8d203e1d880030e0a1c243dc86f3101d1fae01e87ea820f1d040834a498cda320a523ca4714923a84748822b1ba529265248a7f0456375430a8dd094ff3a7c30a8ea294933a4c30a8e8e948f291c30c86231bfa3bc41158f18948f4abc523822b1bf618746ff4a479dde18747794a3b9cf234841da8e72946f3b8c6f9822b1e0d28ce1b4902e946303b44a745b18d4e16c4352445b9566116c5614a2d959a2b4c89789dc864b018c4c38325131128a607682ed04d9284e1b2854d0ee1130e02084c293cb24a4174894693c701044f0ca1514022d8450b476f9bc633d46f2889d1b190f9e016876e878314341f3432b87820caa4c6c60125e9258632d929291fb092412381fa91f70a8417948eb852a0fde1fb81fe91b313ac53f488391062712462c24f052922962bb88a505d22b0c5b08ab2914b291c5b08a40914703140af488394ce458c53d47f9948e29048b189be8fb3278455b916315b11f5627e80628d7b197c35e4767824a139a26ec4dd27560b023afc767131d1bd64c78411132118163358fec8c0326340af4577808229241748ac48987248c8b18980893b263c205898a873f010454882e916f50cd6020893b05d2263a18fd1190dea0ba6174831f021e0b4435a84ef0ff10ba618f8faf00820cd44918041066a0c7c1748a3307be1f7c19a831f008215da174c2f5063e0a5c1658041093a087419a84c30d0212a40918601145208fc1748a3b163e23cc3aa820904de085484742e981d2) (ReplayFast.packedGroup 6 0x4f440184a11086430c9c38818826720e40998143101104ce2db883f1072136c41088430d660b6409988310bf61b543fb81510eca41fc401413389b6208442182d90d6616dc41f8839076e054440180db0e420e6c40e8133105613d42e7827f25ad0e6e26d8839104205447d78802826713ec86b85dd0bca0e6c2858117092221a405083570266402439185f324410ede42185b7107e20e418b831b07fe105c41584f50b9e0edc3bf87e521e916de41c84db1042043442144db82ae20e2243c5b7089643b431293cd09b613340f0887d13d602940208567089e121c23d866f0dc21a92312c5b7089643b426f911a8bff079414345b78c4a00c42db895d136a2a443b786770cca2f441188be08b6f0d7c2278451099a212442f81e103b617fc49582290982170c2c68551076a16da312c47b090a0e3c31285ab12c519de3b78bf50462312a332c5cd03b21dbc5f582311829189626684df024e11ec242838f0ab60d7c227844b08a224ac0f081db045219bc2ff84c10b1a15442e180851365170e5e88be1045e2f5a2c6cbf5189608bc60f44c198922fbc1178c1c85870b0c2df858d01490b0e26086250b86029496782c31a3a39bc7268677062208ac72c44c18c4a170c96782c3098234fc67b822b175d0b0e05288ef05861e32260c625014a170c96781d30cca3adc184890911de30220b1c02d0c8218f431981630c36399c2608e6a82c700b40e9861b1d661304757416182c2058c0b28e068b871894052928521da1ff42e14685814a04541478d4d046233da312c0a5058a0b9c2b08093120a05d4008828f0452179e2f38be9108a18940e98e9504563a92312c5e70c4a356233bcdbb03a637320b6c16d03a6213a32bceab03a6398a312c5e700de08ac6a444c1875e130230dce6511be3ab22f4c6a3092a092c4a7438187fe01241c082c88b4324044a8459b8b7e17a2027c47f0906013a2c7c5bf0b1b15842f7458ba79e05bc0088c9a8ae712a449245278b4a4a2a1c9c2bd0725141e250907b271913e6336927e892313e42578f9d1f32124424285e5111d13de17592aa89c320744048819173a20c2110c0df044103de27b80f689ab066c58344c18c362862232c4a908c912fe29988228537066c14d43538b360d4a24dc029141511e607788e688a72a444b441d1814a241a05bc1d103b5015605b80548847196c2a2441583aa15ca01bc19b006d0dce204837287f71a1c41e43f985a61adc13f80d72145088611084c1097e1822110c50708f1043627d86db02aa410c11084af02860544020810d121e4e5c49693ed125201f402c8ccc821b1b6c0aa84af02a2010408683f9272e24521fcc2d927da244413e8f2f11e60bac48b410d87f213ec36d81552086088425780fb0d6610bc08693ed0b16269a086c2d909ea0fec417883102190fee25182d909ea0d3c1fd8817103204321fcc4fb0db605548218221095e03ec0a18151085e24d448e89a105b2128c1a783f912de0fee55484c114390fe648e93ed00fa252c141805921323344175897c878f134470943bb9fe2460a110c143085e054449982d9132a246c412882704410cae00780110e250af629d853105790c7e2f183c8858323e448283c884bf07b43244235870222cc1fd422189ea0436359810d082a41fa0f8c5bf0aaa17ba044c089063a1f6c11041df9e763d0c6b5871b199905ee4b281dc823f158451a40f180761c949a040af823e0afa049c56512ba07049e6803101e20f840579399092e19640ef81f1012631e45e0817b058107c60ca8dd3156e0b9c30985a7075207c2049c1c1279a03c49cc9101092e077c195853f012609bc4ae803104be25644148423054637c4196823512ea0c7c0db81e9148d097e0ef9399092e4404078809304de07040ca895d00624f3430985a7036e097c1d482e7105237dc6fd81e71b22363a12fc1c10b4e184c0ef80f1032a4f3412f8df707f237ea12fc1c10b4e184c0ef9399092e1964057856507c206549e6825f07f22fc467c81d302f636f212fc1df2732125c32c80af0aca0f8412f8bf302f50cae0ca8ddf1bb62adc17386130b4e0ea41fc8ddc83bf4e6424b86590a7e4404057856507c203c4049822b03be256440d8c2108460aac3b3431f8d221a120efc1c1279a03c49cc9101092e024c11581df01ea065430985a7063e0b9c7778a331dd10c7e0e0895d0062024c13785a7036e184c9e680f12732440424b822b03be0c7c32c80af032a15941d4845303a60f1c21182ab03d2079c13a849b065619044008b78863f06547488e8d156e0b9c30985a707520fe474741dfa73244044ae8031192a02bc2b283e101e225740189101092e32b45e28c590cb2074c645817b83be0cac27340af812609bc0e0819512ba00c401193cd0aca133c4b0845d063e2adc17385a707520eec0db80af0456126c0bd8c951956329c62c858d03a632bc0f48c8a893708ac1d4861301ea126c74783f91d19126e30983a908a6074c1e381e709363b9c7758d9b06ce15e224dc3f9205e0dac77244539a8a0fe46a043c79ca20fe472740af83822574018809304de4f3418f8ab70b4e06dc267845d05ce0eec1d48613032a02bc32681e903e2097c16083f91b7a074c67c42c198e2074c628425f9b82074c67e41f19ba231cc1fc8dce815f4f344ae803103820c7c267845d05ce)) (q (ReplayFast.packedGroup 6 0x3fc2e885090a62268c45c8f51081214744c3828b214224e207fc9910ba203fc75881211d6514264c9898f09de447c28445038b9a14044c98f9921ae263c1ff85190f3a140c4988b310a1301b44bc45038742044488d43ab82a20eaa1acc8cb06b2008227cc243025d106e020841a89c3034419d806316c2261226dc949081a2542262c03121290c9e12d91fd064d130e240847f219912e69678ff6892321c4093444d9ea23d2c79d8e2f23923332224c455028910764a3895101c225521f2cac507ca198c3348fdb1585100624188b116f10ff62758bfe85771a9415d86a687cb100456443e39dee0f6e1178e0287b3395c6e3822f1d0d0ede7078cfe874303444c9439b81a20ba449f437389fe27b219dc04101a226ea18dc79b033d0c66397879b0e4e1dac1b4912d0ba6295217acb45226e2c2a0dccc991a5e3ac47578d970b0e3aaa0a5ceab19323abc33c8e10828304bc06d80dd125904ce4e289f520662802097c92701b22464052812f0baa174448e84ab085e248c099814100da243a099c0d9123204cc0a0890e8267036448c80a5025e174425585d5123a10bc49191ed122d04be097814b123e04cc49184ef0fce417c3ef904101b2246435993170a3211ac24f86d1123617cc88182c30a4e46420a5c12f0fce417c099892309de46ac48d84fd0a32018c20190a1123904ce06c8157123104be06c89190d664e140ab892281b31acc06880e11246043427d850b0956052c9cb89150266243c16c81b905ea245c08b82eb1e5e30c418c891f0bf61b5479687ef0fea3eb48158ffd112a43d406c84bb025d0c6616c80d1082e3c9c18c87df0fd22ce43b2861f05f90c6606882df05f34fac03142f5837204cc4878b310eaa23cc3ef822d0d8106e69cb891501c2248c08684ab0266243c16c814b0d6603442e68f99123e17ec36a87ef0fe61d4c815878505be018c850891b089a0d3c1ed84c511ae245c14f81b9050d0b7e334877282970384491810d095624742e784f50286243c16c877b122a231c3ef87e916621b5c3b2891705fa0bac30f87e0826703840a1892281c3038409986b301a24cb4a07833500c640d481b927f083a24b433681170fa504ce07082f50a22057a070d40f00c60bd428880d1027a13fc3cc40d18266052c17c80e1058a045c18c891905d21acc48786810a1e1e2407680d1281e018c7ed866308e2127c48d80b5067503860a582c505f204cc0708915281e1acc03184a914c5038617c80e106322462070c13305f2052c122801f01c20b7a17cc3730296007c1628133066a4ddc3f4876505f204f457c900f13c90be6099833506e613bc818831b05f10dce18d814b058a04f4498431b82960b1409982e9066a4ddc3ef831b208241744b543358cc619a41fe431b85d2052c162831b059a039409980410fce417c146834b00da3e249c8898900c61bd4201875f09f20e844c5431b82960b1417486b3003e04cc036862b131217549c242f9827a24b20a5c2f90296245c18cc6b30631052e17c814b12f20ba409e892e85f3052c35b813305f204f418c891905a61f241829034863304cc250912f08e20c161fa806285f3052c09984ef04b60be488f893085f31adc09982e91656243c3e48a572069052e052814b05bf2a6c031414b8d661f24099c0410d66048c09980a5003e263c19a8981272e0b4c09e89731246130c13f806305f612a47ed875b0eba198c3a8902b20b24bf425d89a5053a08fc10a811910e504ce020813313020b1419a813d124644bc0318125152504ce020829705960c2c0a7830f02820c14491893b0f2e0b7c10a915d232a4aec1f29080825b0a041b940098b8a191a003c0091042053c00340098266210c1cd8007062e04b403184eb093200248988818825b0e6c42182d90266001c095d27f0cc640d2004c681051a039425a8f890f3e16544b8913c800f210c099880305f220c409680a1000e49ec41585091f3e20fc1ec8826800f200c17c8009000e04b405487110eb202841cd81330a22140c296852b062e112418d879d0f3e2cc43be881d09de1acc3c8812b0dae17cc301861300da20ac1c087d6825b0e6c0998f931032036c224831902960edc1f1879d0f3e3ed45c28b310dae40ac0968821103a1b2c25d80a5058a44ac998883e87c74e3409943b781b6128428186eb0f1e1fd43ce86d1097245d20a5c39b02661284281844906320edc0a542f98736036c09984a10632140c22484910f1e2cc440e8fb507c602847c98819062e136c36785f30bf61f1485c883f0976293c489880d111a209c8a3882105060be2248c13309421e74248851b080e209a26dc39b02663e4c40c831906361e0c5988b3907b62074410840b058a44ac41f43e382660e6c250850308920c6418d859d104e12443c183b707c51246099879d24f63e24248882a876f036c7da878f0d9e4e3a1cdc13308920c6418d8809073620c41db882109de210c35991a5107e138440e84db100612849c68a1d0f3a1e7c3d488190f0640ac3b2878901423ea45d683e31056209c2f9893d21624e1440685cd144d138627084db100513861db882110860b4c0998809094209144818819050623dc40644db827a2022248d0a100c50ede0a08808873720241cd814110410e6e42183d1101204cc2248319027a200c250839b143a0b4c270439b8266) (ReplayFast.packedGroup 6 0x169c2cb85a50c86184c165869d11161b4c10a8fdb0dca1bb4006831f093a02cc1ae8259097a119c2528c0117ba30b41818c2484bb02dc02086e10c6e07ec348869f0b2e169c0ff933b04ba169432182cb0d1a1a7444584190da6085493b86e50dda131c7ed8023063e1274059857f097a119c2528bdd185e30446168c0107620df225ec8a5184e1296140827d1402286c3aa89c488cf15dc3ec8407145910660888467054a129402086910d1a28c434e850f111615d424a813f05961b842d2835d08323f6c24e44a5801a1b1a233c68d0d3a143c0208467003e222c51886e10aea12542d385a50dca219c006938706b91276068833b1352412c27044678d3e1b4c1cb444781c64d3206ec08501b910a6382876d0dd10fb6308850d07da139a204c02500b50fce2d58fee87cf009404a43cd8fda01bc0ec83b3885239021cbc0930f960754204406f872e01ba198c78911e90cbe1f9938285f334b46078ea51b963a6c75080dd876a0f9a02fc5490c4615b401d802906d229543da87b70f761ccc3b586fd23b20cbc198805f01ba0ecc854401b88ce111c6c28d6b01264f346c583cd05f235d40ba85350ab6006c6c08d4b045a356c54881ab0b5e31a2233c1d903a63d4474280931f06119c80283e288cf07647a893cd1ed2024c7c181d31d0a05d49e785350ab6006c7bd8ef7045a3c8454881ab19ca344471d43cda79e0be680289f0855f091c157420585d24e244df417f85f205fc3ba8205079910a6214823104563a52214cdd7045a3722102c30b279a024c10287cb069e102630b8231080b2bdc6da43cd85f205fc1e6830f088e34ea1e6c17f0eea4f3417c8204872f0e5c6a4822b1ab10e5e118822f1a7908161628125079905fe9e6809305f20b2c092846702fe0a94102839687b7350468491c918b10e5e02086e113e10b7e9e68d391b0635246808d73045635645488c6707aa35fc8e48d1503d2079c6c3810b19d5081609282f901264f34233817f040a076416f411d8232047216fc2cb054a024c02086e113a109d613a822f0b8e31ca13ace8d1c1a32548e48e8e840b0b2c17c8093024a4f34233817f054a01043f68a9105be10244b1842904ea10141cb822f040a3ba47778e1b093632b213ac1e903ce09d437083da88531b847c144098fda06540d981ab080a00ac1cb8ce31ef238e402e8f66880b37ec6fb8c791a2236c21cbc02b045e3ba47778e1b00ba32b216fced31ba608bc748417fa79a024c0ea8617072e0e8c0bf880505be37141188ea115220eac64f83d50e2905fe9e683a30126075430b84a503ae1ebc6da8769045e08c43998e3d0f962a441d58c890a8610144b1858b1c8a08cc0bf4405952232249e683a3005a06540d9805d1c890e5e04981d50c2e4f342528d3719e234c4490822f046234ac3e58a910756315c683867907aa34d20ead3cd01260d3c1cb8af703aa383c6b88d83005e08c43e58a9118ca0eac689819900ba35f41eac1b312c50eae12481ab0b150e5e049834f279a34945a98cef045e08c468c87cb15220e5c4b1858b049215021cbc1b3035615021a7c1d303b20b7a17cc5bb024a17242b082cb022e010437088471836267216fce831b864f3473a8231045e39747298a9119220b7c4b1858b1cfe08cc12493fd1c121da42b681a10e66476216fc02d032a06cc0d58e7f00ba382212dc093050d090e06b812e847f03140c8422187360e820e4c7db04d9051e335866d147e0d6c2a2412d840e015a090ce99045a3a2a07fc1ad185102ee25083f52089015e02b80ff0176018c27f83a10f3103fe05d806309fe015c4c78993074204f449884ef223e416c4bc40bb80ae263c7c4879f20560b7c4c9405781fe018c02b80fb132202ec4c485cf13261acc0a884f881ff02ec02b80fb1322050c49889890b9e13d44c986b3074241b49f5866312f2456435f40579316015c05d898b01fe018c0a1893102a204bc25784fb13261b6c8218987069e128c110896b27de391a07fc0bb131213ec02b86db15da054482183ff025e261c06b8396817710bc05d8057131502ee4c983a102a204bc25781430d6603fc498812121721c7439185950fee1b542f980bb025a018c11f8857223504b686c812e8243264c35983a104b64fac03184f30a06090a07fc42f00ae262c0a1893102a204bc4c986b3074212ec087850312f2090c17c4057932203fc4a38057028605444988993025e036c0968281130e2c4429790a11311015e4c989910bf60f44359898f093a13bc28c8057234a051c3ce80a107aa26243c190410b1245f44b582cd0a1217dc49840ff81fe24c40a1840881ff10241d5896b01fe072409040ff932610241d5896b132217440a8812f15ce25e407f89890b32101445c43ab9322264c55481090d663ecc4bc82330756018c0a8852f025e262425e8429130d07261e884091322264c0a18931039225e4573847982a204ba0e4c18305161a040a184af0742045c0e1900f08f20bac35d84f70c2202fc1438531039224e400792bd085201da204c99313220f44359898f093a13bc28c81470f3a2624820858912d623dc28489308243264c4c885fb07423d54370851f1e8210244c38eb30b56189c7a340ff87a2264c28482eb0742045c35d89910bf6174407f81210c223d347aa895912ce1474145906282430e844c989910bf6))) (q (q (ReplayFast.packedGroup 6 0x24c7ed825704fe09843348de884c32a749cb8a5e84af0ba405c89d3281e2732102c477003d07562869052839b0ea40c5c025218904d60af80d1818a07f2017c0d1026a0b2c0498905005e0a941e641358d2a034401780d105960a941a7869500821a8483586e100ba057c092818b026a07320c5c34f00ba0494020815f01a20b2c15286950d4241ac370818b039b0a943768905279605bc995811d09823954213811e831707340c58be303b22414626418b845e24140c541cd97a607644828bf6831730840ec8bd8826b305c5f6822f1819047631d8aa481af079c06440d1808201741a7815f03c20104370861300ba0d3c037801f0246049406886ed03b648c499581350c76062c10280d7039a04740ed86ed1a36095c6a841cd99fe09846ab40d783c207340ea808504ce0ebc33a81451e2e37ec06b837a84cf37dc786826184561292102c0410dc2184c0c581e100ba0d3c0378695061a081413081cd010a09d427a8c4704cd09d61d78675028a37ec22a8f7884c30784309826104ae0edc5ef8267848e09241a581f884c334c467c8d6f1ae608bc0cd8d410492343212bc5b3075a15441cf81450bae3e243df879f1fce40ac1ef81bc840b07840ea8d251a4e347c28a83ad028907560f081cd1cfe284c73a41cd87620e7c0a2908301ae126433490451409062e0f0834f00de0fcc0c58695061a073410281d51cf636fc51d84491ce5081667d8d771af234cc117819b1a86092468741d5810a0c0c5e688611be907367b98ec31ed637e40cd822f1c660924776418b9aa63c4c78483031cb504d61a7805d00820344376923103b6007c03786e103c20e6c309864907fe0314063843907e607f40ff82f3118a095c09a818b0d2615941f0826083170be45f48509034e140a09acbc7182103461a7805d003e01bc02086e103c20e6c2bb84bd01a23f6c336866b18de0f14324826707fe0812068c4bd0ff20ba44ed8ac308b6034208ec27d05022bf422d402f920a0d3c037839717aa0754017830c81a3035c17488d9083102e6020846680f70ffc1e4838080bb062c1a7806f00f60b2c02e830d0d2a1a3c05a890517aa00bc0ea40b58f120a940f38a2880bb062c145807b05960bbc4288111031601bc34a812500ba2bbc1bc8489016a034405c863b0356080205ccaaf0c92182c05c40d1835607e205cc2ef0a1e0ab41528e550d8a19841a088b4816b0bbc57784890a1e19043198aaf03fe080415682a51caa061c33085df116901760c586a10d1e01ec16582ef10a2143c05e80b9026a017415e83a3092a0d740378a91279a06ac1c6863b03f5017605a80bd03161a8434a812520de1a3c428819500f60b2c088850f00de0ab415281e703de047401181cd0c8203442428e5509ce0ea41dc816b05be2a4413a8e1719423b3402e8ebc85bf076416f8a9107b608bc46941cd83de19242e6816b827e018c27e833a81a30ab415281cd03ce19842c1816b0a8901ee09f885103160d3c0688041061a1d8c350869502220c34092906f0a2e02e405a82f101da1a3c00f81e10a1e01bc03d8873065607d419b434b9116192430386bd0dda0fc2195c26d1806222c11484950a7e197c1ae84e7074e10ac195407b861a145c287806f0022114408c807b0dda05cc47e92c90c760fc2068c01f031609bc1a7834b074204bc19d80d1130a085c4bb434b8516062a19bc51d0c91062e1a7811108ba062c058812e8317062c16581e108ba214403783ab0952418c3358681066e03b4088850f05e2145c1a580b918de0dd432443ab88ba04441d580b106750eae09f83aa8317117407681110a1e01bc00f82ed024a062a22ec45d027e0e8222ec34f08ba13e428f813f0675147e9c6879f0b2a436428f91570a4e007c54d86528a4f04fc4c2451f827e25da22ec13f01a10fd61fa847088b70f9414084191586035c22d43e59436280435b82cb03c2278c50a83ff07be1c5c324426780822afc1f2418ba7d21a04133845d20c611ec1cb901d120a15840c5451d87fe13821bac47524620fa41ba4509994a32ec1178c748a073c5c6aa83031e150ac602b827f025d02ee255821d12ea4e2415880bb169113e609f812e89bb04bc1d5c4a1262e3e8c40943a389be13721cdc60d234d0d3e1a7813d029a0e6a1a7c14d07410c663598609211629e210bc4a1042d062e0c5854483430a3453f402f84664f3454883ab005e0d3c27c81d70746150c7228c8903420c6227ccd070f0234d46988c57063300ec18c8fb8869f07642a0402fa79a13e41a78c531afa35c46328d13005e017227cc7ad1a6d13062c685c3098207641da884d028913de5a4874d172110165a28b8b164628520eac1d50c2e17d4117840487b70f6c6a240b7854a02da1f8c3c907e2192227acf671bee08bc77444bd966a0ba41d9d1e71481038e25a80e3020d096604284f480df1a7c1d981e104b21a443f6806f03b62fa404284bd0dca008c27ac3dd012912f6187804124190ece12c83d5012601bc2f383b303b21fb424ec63d0b910966187825888cf285c17489ce86f7277c13e8a1086ef15641bb404b80960dec1f4835c883301045a39163170d0fce020828104fa27821bec3f30dd909660208259003e1b8412ec59f0b4e05ba12cc41904ba23ec12c9277098d096605b80410dc218dc20c825d11f6095c0fe86910d3e) (ReplayFast.packedGroup 6 0xab4330801f01764f347f680e3005e0104092817f02be4cac04789630b7a01ec260847d1ca9023e07182a5055a198400f80bb02fe4f34020815f265604947f682ab005e169c3f884c1084e023c72a8801091a1a9205dc02f0b7e15844828a53100e3274048cc6f110245fc2a2407b81c600bc15d404b814a00bc071887f003e02ec025822505e621c4048829503b613fc25491851fb604643bb868b0a1e13fc09b8475035601ec0fe40918176012c00f82f30a1e21c4017887f044a13fc25481e10d5a1a9c7cb84930cfe19b451f87d1038e461444d809b023204e404880208097007c254802f009502ee00f84a9005e05dc025c68106de1ab4352804b017505de01781e104da3d7c7ae81770c463ae20bbc01f01c601040fc821d02ee12ac4ba84f7048a085c5b6426d803e038c16781f904d90b3e03a813f059e0bc4810897685e30b3c071804116422c2c4fa8b1d094223a48229295162d0b3e03a813f00ae0b5c167898484db12ac4ba84f705ae0b3c5b640bb83f2007c25480e303c200bc020826d05e206541b780751ebe3d7475c85490c4635b440780ba85e313fc017887f113509b600f84ff095200bc43f82f30d021ab4145889a83f300bc43f81e114923f6a03dc48b04d9012e03d804b0596078434c80ed0d020444287802f0c8e07e427f847504db15ec3e841f98d32078401786470d02044428b80ed027207d4880826c80f7012c34c81f90596078414286ed2542159419984bf07c214ec340850f01da125437692310222049409f83ed00f604e41f7826d0afe147426242e5a6f23b5430a86231dad01ee020807b09c107e60fc8fd2809703b434081110a1e00bc3528fdb05960b94178813b027e0bd444585e90aea012c1bb90bd03c20f2402090c70092138217ac13f0082038c01789d109ba29aa172c2f1005e1a04352859f21360b2c0f080ed0222143c09d82e504da07d40c681e7017a485c28242e581da00bc34086a50b4a044409d909b05960784287888b0bd2058c025864a84c30e5413042778a220b1a0adc6db095e055c02089ad279a09dc4b1890503821a9c3528681052a056c15bc8cf00c509de36d85a704ee15843238453279a010414381ef003606e213bc6db095e169c4d682b70d4a4f34020888104ee00242df87fd00c500260048286856f26b4217804101fa25742b285ef001e0a1c15b81ce85bf169c5bc8565221909de36d842f008210ec22980c904ee301c14342778ac224142f785a704ed0ad632d92b326310ace2578b78853f10dc21883468523006c75b42759e363c8c7db8da51d4e042c65e41f980224a82071c2750aca07e40b7801f01c50a1626886591135038e13a81f9029a038c34c868b051a0a4425a92a1001e00342b2816f03c2076c3a086ed005e0e2c09e833307c214ec32c81930202048c09289e5050a191c32783c1053b0bcc97942858f02008c007800d03c21bb40178041053a43a415983a913aa0d7c05f830714d631ac0318285010613f42a886fe853b00bc02084c507920b2454a42859eca38c412b8f6910823352071c14d029e09d40fc80e3044109d61a780a503f200bc14889630d4d099e6c286231b01099674286231d01095e7b486231ec9081601783e283f30a4c102802f096a336c87d817f003e131c877814f088e07e2102c02f08a604f401780a5003e49dc66c82f303f30a4c102802f096a197409e81f8840b0a4c25a802f25ea1a9c0da8cda83f3024c0528075005e28da0b1c32f092904ce0d889c081f33ad40ec8d6881733ac47a2861d1e9902de6b18d7b1d5d026e0c291ff036d01be05282c3013600bc9e68905032a02dc4dc80b900de446a05cc0a5005e318c34281630cad02de05289b5002200bc114822705ca28ac05289b50062241424e82848137196c24b93cd0cf5023631086271d6101be27284d909be134c15a808c80bb024c1e680b7072d00be1878041069e017404d802f138a29f425093170f3e165481590d914f63f6c3319377150100be04d834f005e01bc05c801f02fe081407c806d026613bc0fc879f1f1245d450a41f98b2a40ac0fc85d5062628420fcc4ef09fa43d45c541338ae202e207cc04108362e3c58e8fdb0cc60c6205cc09b069e0174092804102be00bc03782cb03c202e450b8b47083240cc9168fdb01aa2c742b18695030606dc37080c70dbd02e616581e101360d3c02e804102be00bc03786e10172060c4428051018e03040b481db147207e463782cd01aa0f9497180f881ab19ac7ed40b980ea04cc91184a107ea10148b182f48137017413282e90082095c538834f005e09d433186950d0e057c05c827f04ce2a6433582df0eba40ac97e839f0d6a1b0c25d86c10eb61d443498125230a0b2c0f080d5059a408c14e8a61042a060c3708fe501350356174804114e209fc17c8de11a9e0a7c06a90c485f30ba40208a7105a62a8216fc2e9008229c48d082fb14c20b3495a426580ba0ba412b834f005e01040af82750cc602e4250904508e21acc53a40b985d202e44e184ef0d6a411482c87c9093e1f9c4e689c720be099485093911396100c4e4427585d23f6c13a80b91386429c4e6427585d201041338a9914de2cac54e42678082458c334901b14e1095e174834f00ba00bc037801f02fe081413386951fb6095c130912f226e2992133c01f05d2)) (q (ReplayFast.packedGroup 6 0x67e01787c683170174017818b045602746e3418b80ba00bc0b5c09d1cad009e08c802f1ab607847908deb00f632f4013805d04b2398200cc01f0596006206ec02f011e37640e98176811f017401780dc8033006402e802f011e037673082311b8d023e00c807b005e023c65e823118f5023e00c8177005e07840408231013a3c82040c09d1c05006608c81e10cc60174017801901020924047409d810a0f740bf408182320784331807b00ba00bc0408c9318f631a4672802b218a0ea4307928521d9020608c81e100ba00bc04e81950dda03740cc8e491a76020476a409d8032049408c8663003e0174017809d10b206cc0088b2f006a03740b583d9109e091c55c8ac315ba0b4c738416b807600641198123024a04640f08663003e00bc0bc87270e5e1c0c3b5817f17ca27c46818d851aea092c12391150452153c2d983170e3235b425e865122e60ea44788d8881bb078402e802f1c1638ec6d98d1701ba38c204ec1e10cc60174017816b0e960ea404e8e0b1c3238ec68b8e370a9e16cc0bf862326510276119809d007608cc0f0805d005e062a0b5c23303c20174017816b007602740c5ce4904ca405a04ec03b03c200bc04e87270e063fe40b6817f1b0a13546c0417f810a0f9a0b6cd3b23be3b5204ec03b02f1006608c8087032a059c0b481b30356012c00c408f87b208144f889d1010a4fe439b8fdf07ce01ec0178c7b045e32c200cc1e100f601740178019192631ec6348ce5005605b486290ed0c1d00660b581e100ba00bc00c8e851b8e39241328e810a9e009c408849b06be0d2473b401982d600ec0f0802f003236146c08d3b04ce153c9e3401982d600ec0f0802f004a021400c83a902da02747bd87050ada473200cc1e10cc600bc876808f003105b61d490c482d7078403d805d005e382c70c8c871c7636cc68b8e370a9e16cc3118027010a0254047870921da1bcc66f4119803e0b2a061c2e11d01023e0f0866300f600bc0478553018631a468b8d8104ce126a061c1e100f600bc042802d012a1c1437d81bf19ca3dec71d83690e15023e66a8d751ed200949fc80850e0d007e00f8093011d02d603d802f197a08ac658408f816a023c2e6857102d5023e05a802f003e01742b0808f05520a848ca8905279a306c42380e3022e0b1403d8041024a05fc0af901d22be17bc1d489d52286028415e88c3043e44342d381ab11aa05b42b880e3058a098450a841b16e62e042ce8a7a816b006c00f408f80ba00bc08c40818646062a03dc07b010201740178d291ab600c493b8d3b016a36040f08d8504ce023c68b81ad25421a9a047c5490b6606942b6831b273d01ee040802f0362023c0189277152204ec15c853513e201ec00f93d1238d023e052828f2795021e0718294810300bc0189277016a0784040817325421bb42a38087010a067c0eb808f0186031c36c41d7810a3dec7b48675018e3dd20dfc3b50185023e0178ed91d7e19a4047419f810200c495080b5014a49dc07185f100f5030e2d981e1005e000c38287090eda1bcc2eb8257005e188c3748f7e810f00c404086ed254202d40f0805d005e3a140438e871cee10a40014081806202d40f0927700ba00bc0ca81b1035a076c0408e811d0a392470586230a9208646c9803f0182371c118822b1d0e395c0cf80c3101e39f20cfc65b0665030e1bf80e321b5021e02e802f006202d40f08e8507520ec41da8e7d238239da040c1b103b606b40ca8031016a078493b802f010e02047678e191daa15b42d982170a92075c20940b5936a006a040c613035a00bc0438e1924ee3b3c2b68085032a01040f08ed5016a152404086211b323b1c06183eb0882110c1d4835f06fe1bfc75f40878362076c0ca9277005e074c05281e1044a067c05a8087037e188c3138f7504161cec3d88dad0186015a0dfc1d303c202140178f7b0b661d3a043c1d303c2021401782e905ee09c40438f7b27f21cd439b87291fbe05e40008094810f188c2b68f5f010e07dc6d6419f844a074c0f080850362076c0ca9277005e01041368f7b043215b46d682a5037e475c2928f81033e0ea415186d901860fac21f835f0b221ed43cd87330e8607e2152c7351fce1ca439d81f99fd609c4106419f833e08340fc873e833f09c43d9819e854707840529277005e01041d48ff1238201c4039864f1eea12ac13f86f484db08940e981b103b606b40ca9277005e085c9fc87350e723f9c39486f30e7608341388feb0a46075c8dc422583a6078404281b103b606b493b802f1c6e38ec31185490b66085c7dd81d78b66075c1d483b11fe247041af8f6f1c6a00dc7634217a4ee00bc0d683031d7e3d94718854927f21cd40fcc7b9033d076e02e802f1d4e39840e981e11e4249dc78d862303b61bb41818f0e83b73c842a486230b6606540d68e210ada00dc20a835f07523fc492b4177805e2bec681413b8362238209bc2311d4d006e02e802f00363b542318d3a82330f644f881d313a102ee34083ce816b0b947be8f7b0c323b3a047c02d0f5e3f5404a405d83b6024c02e808f0595017602e82c512ca003c8d7405d86160172047c01f054a0ab433080bb016a023c0d983cc811f00bc04782a5055a198400f80bb205a007c15582a3005e04ec339817e816b023c00f80e3005e258c353807b052a120405a408f854a) (q (ReplayFast.packedGroup 6 0x164c13c8c608097002c02d804b1c55016e00580870082369c758803d016a031c1438cc70332023c02d86f70e6605e40f68f2b046e0f54780405b8016021c05a8d65018e331c0128eb1033201046d3803d0052205402d835f0ad206cc78080cd81ea37b2047c00b016a35940638cc7004a3ac40cc80411b4e0a1c0438029018620541af856903663c043ee800b011d030e37c8703116d02d6043804124ee032204ec5570845021e0058087050d025e049820e810f002c7a28087198e3ac40208da710f61ccc39d819b018e3cfc6b2829b0c4e083c44e8f350ace04cc780808f85ee07b4795408780163ac40208da710f61cb437e87270e06066c6b2802501064dc4688835f1e6a3fc4040c3a9012d0106062804080bf066401d85808083002c0608cc71aca00941438f3f1d62010479a83670101010600580c1198e359401282871d6201041af80808083002c143805f00160a1c7f883a91aca03046638f3f1d62010430f802503324f34042408183ce07bc7158f4d033203c202fc1ef1e9900a6040805f010e00a2040c00b01023cd402f8cc7016a3d447a2863b1d623d3408580c51b4d020602f80290102021e00580d7050d020604084391fe1017e063805f24ee192202fc00b009600a600580811c5600a4663808f1e6a467c7a28eb1033615b402f861311f246f4043408f801638ac047800b1e8a00a46638eb1010e153430986ae811f002c715802924ee331a042c099041e001498e873e8053002c01481991d6100a6005805f010200a4042835f011e3fc479a408f8016184c24d83671e8a02d479f4029801600a404740858016017c30980851e8a126c047c6ed1e6902160058eb101e2023a02fc00b0c26017c04e8cc701863d1404281ab012638aa061c00b013a331c1438d651d62065404085a9035e3fc47158f35016a3cfc064836703de1c2c7a6885d0ded02d600586431ea10216005809d198e0a1c75880810b0a06dc0f38da7019210e47a88ff1023a021204ec00b1aca020403881b51fe23d1479a800b0182031c6d3889d1e7d017e0058eb10c26017c66381ad036a38ac7a28219010f03046d3405f801605a40b38eb1032a0204309809d04261cfc3dc80871e8a017c7a84087810e164a04ec00b1aca05a40b38eb10102027478081b303563d14715808711b902760058169032a184c13f8f5100be3d14043902e8127002c7a2849b279a3cd2047cf4d0c6e3d42043c00b06be0da41a38f34810b3cd40858f4c8103002c04089d7223502069e6932a80f7002c0cc804080bf002c0ca86130c6e06cc0d78f4d1e0238ac3e1803b04e2405a02ec197046e31f2027c03101fe06b42988170809707a4143404183ce38aa01bc1e91c5500be00580f91e9d00ae26d894a804f0614027401d8016007200fc00b0521006e121806280332e1c5c084030289002e00580a50036002c05280930032002c052805d005e007c0208e86803f006400580a5005e023c06e81d3026d006600580a50032006e00d828f1209006600c802f02ee362a00cc00b01260292005c07b00ba00bc08c81e1004e02040058ce51d0a3b5471d817f033200ec38287010e523f9c43c817c801702040138019003e04640df805d005e00dc376802b0016382c7188699010a17b471b400b8232078401380810032007c01b86ed005606fc95080230666196c005826f03321a64025400b80ba05840178e491bb20c8c75f8e191d2e02147e883170076032c005403783c209bc02e802f032a06cc01b802b004a017c7248323010e3f4202fc05d005e012c7058e371c6202142f6404b80ba00bc04e8e7700be3a02015c1e100f601740178c9318f6183c01590c4806f06cc0b381bf0aca01ec02e802f0096324c63d8ca3190e33842d9802b0a92188c862803707520522025c05d005e00940258e49010a0254043c02f00ba39240f087011fce05b2025c1b300ba00bc025809d1d01012e0df805d005e1524311804b013a382a025c0250366059c408835f009643fa040c0270232078400f826f003201ec02e802f18d234a46c28d3b1a2e16cc0cc80810366099c6c085490ada017c01b8415154e35d2040c119005e34ec03d8c69004e345c0cc81e11b0a006400f81bf04de1bb434c8d7500be3602013c019003e04640df81e100ba00bc0d586ed010e0ccc1198249049e19440138d291b0a340c6b68d4b0b660a64065821b0de206f2013c01f0356021c00c8119037e063c127825504a600bc14292a100461bb425f856507c2078403d805d004e02040fa93830442032409281230d360f041f68699262242cc605809d189d009e0f0807b00ba00bc649802719c9020600c801f023206fc0d586ed03c2017401780811d0a392473b869901850206042809d1f023fcc0bf40278c1e431200fc01f0596009a020c1d31db1009e0f0802700ba00bc020823d033e02d4040822b02d5020605a81e100ba00bc0408dc680830064013818b037e1a242ad81e1003e01ec02e802f0082400c98c8fd3019e196c07192310d2e13fca008011019a0dc436481af21a20e7413583cb047e075c6058be7179e073462741d789fe01744f481fc837f078403d805d005e06fa0c5c1e100f60174017818b037f3a1c6738d8b013a3e0a0c5c01f005e062c88093dd2631062e017823d031602d603d802f016a31ea0c5c1e10316) (ReplayFast.packedGroup 6 0x1e8c3e7862907fe102c86b894c806f002c7a88f4500521a447a7869f1e0200dc0af8029066900de09e8281025d00960058eb100163d440008f4d005200947a286370a024dfc37686910b463fbc01a8464804b002c0128da7001600043bc8f4c804b002c1d480011e9a359414380030e0a1ca443d8036800b05442554001801600040208eb08003002c0028001004a3cfc01c85f300521924325890b035e331c47c8d6525ee1f8c79a40418016009479f861f000a00e40148953035a06ac0d78183198e3c040478f44800b002c00080251e7e00e47158eb10c3e00140218cc70e62010479582f71e0206cc04940418082012a02ec00b050d012e0058e2b004a3cfc01c8da70ff6020c6b24043801638ac0028eb1004a3cfc30f80010062242c0d88f451e0200fc79580410086369a020c00b03d60a1a01fc2f700b90016005800111f23cd40128f3f1d62187c01c85f30052254c324811f121605c4663802306ce03c2000c00b000200fc7154001801635940128f3f00723ac430f820f0e7e1cf43948703239600040028094807f002c03d800b1aca009479f80390be600a46d3808307a61fac715803f198e3ac430f820f19a622f201fc031035a012a012c00b1d6202047808039008200a4043894705ee3cac143802503ca38aa012c00b1d6202047808039008200a404389471ea2025c4a986431e8a00fc6638d65004a00ec24d805f1e6a09e447c9016812f002c01f8cc71aca00941438eb101023c0401c80410052021c4a382f71e56081c0f281eb1c56369c9a092fb18ed021e020802900ae002c0408f01008200fc6638eb107fe00e42f982f711723cac04380b9040e06bc715934100761c9c39687030dfa35940058029116e10246d380f30321021e0058eb101023c0417b8f2b07fe22e47a88041007e331c01c8029010e190c0d78e2b268200ec39686fd1aca102407982791596057a043c00b1d62020478082f71e5600fc0db800b0bfd0206005803f198e3ac401c85f3010206cc0d580b91c564d04399873b012d02061ff88b9001600e40148041128e09bc01f8cc71d620ffc2f989510102057c09781290222128428d879f0f5240ac3b282fb059a021c1198517013238ac9a0872b0eae4dbc17186cd27090266005824903ce11a492f8944810f251c4a182d712a9020601c80290082251c137813d12521e2c4aa407b83ce0a1a020c00b1ea20c44780814f007e331c01480cd025d00fe0058287001600e403d8d65010e38ac2b78081007e369c8e780830e4e1c0c020403f805200fc4194087801600c475880390be600a40d692890f260d7c1bf8f4501723cd42a691d50f364352040c00b00f6359404087270e06021c6d380830081021e005807b01021ccc39d8eb11e0200c401c85f3005200fc0f58f2b05ee083405c81b5240102060058eb10ade3c0401c91dd23a63cac0f58da680f7002c0188eb112163d142b593cb036206b47808e2b0086369c03d8f4f0a961ed439991dd20e501ee018895c8087002c43d872f0f36152c4ae8f4e8083002c04a8003005a0ea48e08f348073002c7588039198e010c78081a50081010e0058039198e04ec005807b1b4e3ac401c8cc7010217cc014855b1e8a02e410c8e2b008620ca040c195279500e6005807b1b4e3ac46b28287032a00e40d181a7033200947808f451c56156c0f2816f001637b40ca807b1b4e359404180a50386020412488668103002c7958029000e3b7c0b280cb0dce1c340538129064d01ee0058081198e3ac403d82868103002c758828703ce38ac0cd804080f3040c780405b852e3f4a025c235129900a60058eb100b638ac01481990336331c020d2771e8900a600580411b4e00f4758804b1e9a474c393872d0e061bf438780790c3e3cfc063800b198e3cfc0208da700523594041802526e222e4054835f07a2020421e4079801601046d3804b1e9a474c396870f007a15bc75891bd1aca020c05483d31e7e01e404380c7198d021e0058eb10082369c0258f4d0ade024c8de4079801601046d3804b1e9a00f48e9872d0e1e359404180a907a63cfc1e886fd0052242c663937100f222e48f9405b801601046d38eb10052359404180b501ae021c02d8ad104f63d1404c8cc7029a148204cc00b004a0da479a8ff111f20ea404c405b801602d406b828703ca3cac0208da71d62012c7a68029187630f40d581af035a060c7808f45198e03244ba810b07fe08ec11c805b1e6a0db41b180350ace0a7c3c7934f0439021e00580b501ae0a1c0f280c3035e021a061c00b0082012c210835f1e5635946d38eb11e9a00a456d83d31e7e10b421b80c715ae087466384ed02a64dc428c8ac70df2030c3d082f7027e05343b588f920f2292c2558f3507ae070429e8f4e81af002c6b280411b4e3ac40258f4d0052187c05c8f3f035e09ec1af8387198e258c0dd40b58016012c7a68eb10052065405a861f01723cfc7a8827b0d3e0e1c78081a3198d02d600581951d6200a405a827b1e8a069c0d28cc71e02040c29040b580160a1c0f28f2b00963ac40208421016a3d440638cc7034e068c7a280cf8d3e3c0205ac00b050e012c7a68eb10082369c0148f3f07a6054c5c18203038604fc5af82d1152d023e4ba836b00b5021e005835f009602e47a28eb1005201c40d58183198e3c044ba805ba05e))))) (q (q (q (ReplayFast.packedGroup 6 0x7ec43881bd05e500de2d386470bb6199c8d684ff10fe1514048803706b6061c245916509fe46148d788570042022c0fe42478c6a0172121c117037908fe0178273052a01ea004c8ab0012220211ec11703ad087e017821f00e908ee16c838505fd08e60178294846f076421c8ff100c2190c11ac0c7018a06e2022c045000108c613e808c802b005400781be845714cc29c412180de05b4090822b0891002e00585b4845f002c466422b80160b6a004c00b001108a600584908373002c0dc42258016113205bc00b016d0886005861a83bf002c0ef421f80163fda10ec00b078d02be00580ae8437002c33842198016233a10bc00b1331045600581148427002c3cc40138016004a108c00b0d7506060058180841b002c7e0420b801622a2103c00b0ddd0816005937283f3002c44841f780160cfa0f1c00b12ad078600592ce83b7002c88d41d780164c2a0e8c00b03c5073e0059250839b002c0e841bf8016216a0dec00b10a906ee0058d0a836b002c6b141a9801630e20d2c00b186d068e0058e28833f002c716419780163ca20c8c00b1ab9062e0058e2282fb002c61a417980163ce20bbc00b1abd05d60058efa82e3002c792416d80163cea0b5c00b198105960058e6282c3002c7554157801638920a9c00b1865053e0058f368297002c7a0414580163aca09cc00b199104de0058f528267002c7a3412d8016359a093c00b1e5904960058ea88247002c7934121801637ba08ec00b179104660058bca820b002c09340ff801632fa07cc00b1e7903d60058cc481e3002c75740eb80163d22071c00b1dfd03760058eb481b3002c66540d780163c0a067c00b1d5903360058e268197002c62e40c38016387205cc00b190102d60058efc8153002c64c40a7801636a2052c00b19d1027e00582be8133002c72c40978016323204ac00b1b3d024e0058d4c811f002c659408d80163be2043c00b1e8502060058f4a80fb002c717407b80163c1203cc00b199901be0058f5680cf002c770406180163ada02fc00b1e5d012e0ec8000805f002c052802f022e012c148830902a6002c08b93cd024e12e427f9101056d012e005911b058501060058d94805f00cc00580a5279a0c4401782c300de26d400788cd12ca190455b85e6805f002c0008041005e05d44ae898326fa38fc1188bd48093002c00085d30086188c0a54045801627bc6b040438016358c0ec8eae805f01044ae800b196e00bc090822d03b234fa020c00b001e00441438cb7039e14fc1148c0903b21f0201ecb3523a20eca01bc357008900ce00580328057002c9b1911a8053376463d81a31bd500960ab86db09f6410c0a8812f028610bc02b810d133e26a449f834d085e13ec82183ba8007000c0058025034e0842012c00b004a066471786371c5100960058ccd0c6e3312001c00b1d6e384464c863711250006005800300021b6c7a84001801600a400181570a220b1c000812d1d6100060058029004a000c0ab802b1e560c9c28882c701d60c8432f88b9001600047a6808d1e8a156c2e0402b801600040158f4c804b050c001c003014a4f340058003029e00a46f692310035000e01480570016000c7588025005200dc97f893b137604f406c89bb11ee1acc86f40378016000c7588203004a3d440008f4d00521b8431d860d1e7e00e4079815f006e25544d888f7080e100c4bb899f1352141c850801a806f128401b4039825e038409e893e806f1acc9b64025801600047a680251e5600ae0f68286804b002c014812902be3ac40018f510056009401b805705ee0b647808103020a25549828976805700a416a8056804b015c10382d91379000e0058eb1005604f40058025032a3d4400180391e8a1a4401e8cc70346033a01ec00b1e9e00a40d4807d233e3cfc1af8f350aa61dc46b24039801600a40204037801600047a680290c6e3ac47a281a70336012c01c402b801600947a880011e9a00a40af802b0c6e3ac40258f448057002c31640258016000c7a880011e9a00a4012802b1e7e18ec01b894712a224a44a5895317561e7459c8954806f002c01480011e9a3d44001802b1e7e00dc6d3863b004a057c222835f01e601cc66380610df21c0c45b8d64805700a4012815f00060ffc01582c90b4201242d587488057002c014802502be000c7a880011e9a18dc7a2803d0056059c1a292591e6a018c19283651266266c7fd899e807b002c0008f4d1ea218dc7a286130052057c079835f007a017c021895080bf002c1af80f30052453c021c073205e331a01ec15f09661072012c13d004900de31d8440804b002c01480250222027c7158031050e3ac46b2812900023d3401b81b51e8a00f40f78da6807b020c01e93d510f500de95c93bd147900960058cc7005204bc0018f511bda1e6407a84ff1e02018c8768f3508aa1a547a74003801600047a68029075200941af80370a02359400187050e521bec021805f02be019c66385790e16369c0fa8e2a80cf002c014809f1c5615b49e4800b005220cc7808eb1239e47746d381391e55017e005835f01e60184663803100ce216a021c00b006e00a4021815f1d62012e00581a7034a01e46634043801600a409e8eb10083069c0cd8039998e027c7154037801600dc0008f4d1ea23d1401280290a0216ac31b895312a21a4422f80631f12) (ReplayFast.packedGroup 6 0xb4481e814d143d00de2cc8000805318f431f806e8023033c054836702c1003e1b481b4801b05ac1da80ca801300bc02b40038012000c482801e80070024008800300520d7c01b86130dda48c4453806100f202040d385930f361d0c00d820f1bb1000e00188ab0052004425886a5006e45342ed85e1001233640a6813d0dda19548cd8353071e0034007805f009a2c0a008c0290006178401b801118de21fc023405f805e108c32a919b001a003c121813d240a0a72023c5e3068618d430981df019207d403e4011805e002400185e3115600a402f85e107c21934045809d0cb621fc29d8655233600340078011013e0554159804711d5027e017809f087e03140fe81ff03262314175820a813f00bc213876304260a54057409d8a76054425a8cd9048219548cd800d029a04040c9843f03aa07f2045c0030bc2017c2f180090cde13fc2548e4680bf00a400185e11156002402f8c6f01fa21ba02fc02f001200dc00185e3115600a422b85b106861a9c30981e10cc2092403e40298006165c43780d5005e000c2cb886f0c620024014869900be0a5440388fd023501be0b6807906ce021a02fc0290d320534031866900dd00a601780030b2e21bc31888ab001200a425a92f50aba19644038655020e0034072819303f607f443881f7088d00a600480030bc200a484e808b03ba017c102408b822e004c11f4029800615740148217125500a6001800900be1952001c009005207440e180030d321b9402fc0110415000e00486ed0012074432381ed03de027c001816908024e0a001c02f00be002401b81d10386191c0f480030079017e0e8864703da017a014c009011600a40a884af01cd00a604586470c1a00a401b8009013a10cc376809f0241027664e809d087e12c4376838e813b1bb4015408b805200242d2859f0b2e18e40e881c7038607144408545089e02740458047017e044405e81db087d02fe00481d1038a167c0e388810b2e151422780290c7202740e1808b008e02fc28683e9005e263445140bf817e003437240478a1612bc0a180fb008d022e017844f0b4a0024045850b02a212bc07d86a9052a42cc10082510a0a003442c408b805e002409a8169030e2b540454187805e057c0b4c02f027a044428b8294826b4bd404881110a2e219c08dc1e10cc1027601781d1038605543728011027e07840a688a30cc2088c105802f055e4cfa014c0370012193c32585a50b3e0744303860d18de07bc4408029019207440f681ef03864c7c04e802f089e1b940f0800d0022198445082230bd20a34570409da5ea42749c18090805300bc32580090c9e07440f681c30b3e31bc0f4860718fe00dc34c809d0cd6098c02f8075027a04fc18a801b005100de01b811b24ee193a08dc11b026a49dc08186a6826b00243a0411b8012432c2d284b10e82039e01782ba813f21fc5248fec806f002401b863f01ce027a07ec02f2136130c2d840e78bc204ea01bc5e1001200dc318813b013f1d043534037a4ee1932004c09f0b4e0024305803701ce21bc43f81b101ce178c30981ab21da01f6040816d00f2126c03e40e78c6a181c2b093cd045e17ba04fc09f02aa009204fc0370b4e193c00486070516183404f80e702d2220435284b10dc603f4015843e81fb078c09f818681cf169c01b81ab0362039a04fc037035606c42d3809f01cf4f34112409f80ba059c00485fd0cb2181c3058565084600dc149828b03de07140f680e7013e0242073c11101cd027e09f821f00bd00de004860b0b4e443401b809f0a52159415980090c1644342d38037013e14a416f84b10dc60174327860d03d206dc01580c7087d027e88685a704b6114c03bc1e9036d00de004860b0c0e44342d386350b96232407e931f07f621ac21186ad0cb200dc2f786e3045d00de31a802f0906059c0ee8037036e4b0403b813f10ca027c0454077805e01dc1098017015f0874105403782ce07cc0fa8521030a046c06480908013169c32380370b9603f4057815b00120cf207ec4730b96169c25a878721f62de433e838b0bb23fc2057c0370b4e443423980af09fe12a42078528815f169c323864d006e44342e580fd037a04d40638167015d085e0e1821c815f00bc2d3864d006e191c2e5910d01fa06f409a93750cb215740db888503ba06140578258826b00bc2d386670c8e04d4326816703ba10fc04d8077012202f41588274837b092c2f741358b9612c45bc40378b4e191c326828b0526094c01b847f095e12c40de824f099e199c09a8187027e44e421f4135805e169c323864d0526094c01b84af037a17840e18217035604d2127c02f0b4e191c326829304a600dc23f917f08f611f425781bd0bc2176c3338257022e085c4348601084e093a12bc02f0516095c12cc13f0115095e2d386470526094c01b84af04ab00bc10941bd849606f2129c67d0cfe22ac2ec81bd8b1e010201bc2930516169c32386a5235a00dc0a181bd042e4c6432381dd0356059c29b81fc849f00541d3421785de070c1c98216837b169c32681bd049700bc2198501042506f62d386470bde16fc0204037806e169c32386a502b60a4c32681bd05ce13249ba41bd805e10cc0af4187805e022e03a82f300bd00de0b385a70c8e1a940f0803726ea14ec8d690030356022a048c02f02bd022e017828b235e)) (q (ReplayFast.packedGroup 6 0x56e47b81358dda48c208bc06f006501ce1a88036802704bc3368663001213fc0a8838b022e26ec009890d04de09c413e898512ee255407290ef00e6135c0368344822f04bc0a8823d025e002407089811f6625cc146868101ca23cc3aa827d042a486c4a8401382a200244dd871f130a045c009812b05f611b498d401380120b544bb828d01ca004a094c009025203cc13f80910012054409780250a220b1c06d8663136e04ac166919703c20c82095cff507060bea092c4ad006d00be16e817e803300bc00c4121805e08a208dc02f1105043601788a280eb00bc03a403d805e00f2080c02f15c503f60178abe81f700bc8c640ed805e42d2073c02f1685034e01792e2819f00bc96840bd805e2b1205dc02f12d502c60178b8a815f00bc5a240a3805e290a04fc02f159102760178a1a811700bc4ed4087805e2aca040c02f161501f60178b4080f700bc5004079805e2d1a037c02f0dc1019e0178a6680c300bc5a5405f8896121c7f74057871a00da023c21b0c82002a01bc057008e022c02f807d02a2289401b8faf16a9017e0238057011600dc5aa8faf144a1ad448687c90cc649fc5d24057808e018201bc057006e045c03e80470932075c5d24057808e0184045803700fa045c023851316520bac1088079006e015c03e8047172e175400084fd174a13fc2b94037806e011c5d4815b00af011c02b8a8d00ce01f402f808b008e01b47f887a524622e9202fc04700be022c03e8057022e011c54681d7174a12643e485130d620a245944057808e015a01bc047133e00dc0aa807c806f011c4cf8047006e04fc5464037808e00dc0a68a24806f011c045803727462ca2030ca8d00af04fc4cf40378c26011c0308b970b9e00dc017861300ce1b84023805716aa045c045806f04122b4c145818305d60a2410880bb0d721b22037c02f0116011c0308b9700ce01f45d587a30f9e10442e786130dc218bc2c28cd9017e2892030c06700fa011c02b8b5500da0182033c04702aa267a02bc04700ae01860338a8c80af022c0238faf00ae0182033c02f0c2604440a1813d0162027c3b1844300dd018603e805f82a2289202bc2d1021e1ad438f90671f6a1d442789028808f017c0238057027a0534499405789f2271a023c05f019e022c0339397008e021c52e813f12d9011e023805f019e03cc045827f272e01843598b3d00fa25d402b8ba280cf022c02f80cf00fa091413f86b309de2cf40698b0d00ae2d3a030c02f00fa022c30982090dc201ec033813f00c22972033c02f02be252447b896c80bf019c04582d900be055441280071561017e045806704fe017a033c08b013a09c413e804d0102019c0a6897b12da25241e187548103022c026809d04e202044fb409d8116013402fc78b00f901360aa8478808f022c04e80af008e0b641758124808f02bc04e80e7011602f4067807d09de017c023804d0bf6102c051878880bf01f45ce805e819f022c0a1804c815f0274073808b019e02ba073c08b02a2019a067c08b272e02fc44b889900fa22ec0a18a5c817b022c05e810d02862a2c47288e31176001205ec08b013a01f405e80bf88b24e3205ec08b00ce12ac04380afa72e27da04fc07d08c24e1c023409d811602740a1807d013e0b4c47f409f811602740a1807d027a280c122938d161a1ea43b288f706020a0c55a409d811602740a8807d0b72022c04e815100fa29a4169809f150e12642758836813f022c53482d302a204ac03e409d811602744e38a6905a6027c545810d00fa1284574409f938e022c16986b704fe0fe42fc82fd20762a1c023875d08d640ac7ed8663208a4bf493a807d1506173420b88d0813b02740458a03115e22b445d409d963e022a002c10d0009023613f90a8811700bc045807d013a13fc5b98f890f3e165404690d9027a283a04ec02f0116023409e813f042502360178987005e29dc017808b00fa053450784a116ee02345b784ed0d664c5c88f9001167e17342ea81e2811b00bc0a68a0f011601f4036886d167d022e0aa802f130d019e03e940f027a045c0eb8067272e2c92033c02f150e0b6403e80870dc2022c81a90f3045a019a043c07d010e0a3409e86810d661f24045827d011a40dc331927f0d56169c566408d822e075c543408b822e075c046408780fa021c045805704fe023635987c90f162a1a045c07d077a08f43224057805e128435984710cc6015a043c68100fa1acc04089c70a1e0bb407687c91442112c254938721e2058c2bf837312bd020601786b300fa40dc3c587c90cc609f451090b513b901f60178b7501022d4403e8a89027e266a040c99b010204fc5444081805e2dd4040814d133502067d78a2280fb020403e8a2281032e9c9cb8b27051a0b64175900f159e023203ec117074a075c5d04079822e076a037c02f010e050c370404d809a2a240aa893280c30a3414589c710a62912026c04d126629740a6805f938e00bc54684ef271a1e7c8158fc90cc614443348a8700af3fb485a86ec809b24cc0a68155138e2a249c6879d208240fc5464047808e2e6c0268143150901360238b9b02a2287c27d8057169a045c0824047808e2a1409f8996808f01340238b4c809b2e7c08b81d7281e2e62023c04d008e265a02bc02f1f5e2dc2026cb9309da447c5cf4047805e01b45a6810f16e2) (q (ReplayFast.packedGroup 6 0x281c3c5866304fa03b44ec400580a601ec0028a0c80a7011c03c85110097184c08b402f81be01d4023807700f202cc28880cb005e296458787a513e500be166802f051603cc10480a900061a8434f804b0dda002c07880c501c218ec036808d040206340c780530261012e017828b01e60824054820300061a7c35080c7009603e40cd80cd027600c408f81e90409012e37683ff063e012c201840d00e6039c536404ba40e2d72017c681059a00bc0258183065a4a3415a889e80970bdc16680930182025404180c7039e49dc07186750dda05d2017c2cd041a0bdc0478089012600bc04c80f3041206640c080a90186190c02540f3957227643d28a4081131a04166888705ee023c007809302ce060c01792b304d60264044886281670b3427f8681095241ac3369185016503c6004805681df002405440d781721252012c4cd0049032e06f807700f2035c06589c281af01e49d182710f162832039c0d700e6036a03cc07900ee282406f8a71117e23043b08b6a8073011c06580ef155613fc16a803911d903be06580df008e29c2065c0df046601d473440078196001a004c009000d01c6038800681d710cc00340e58862001a070c427000d03160628006818f031c003406b80d6001a032c065000d02b60568006815702ac00340c18182001a06fc13f000d00be0e9802e813b439404e40dd86be0d2201bc391006d036e1c4803681af107c01b40d1867200da065c42d006d03262d2803680e301c401b40bb894e00da05cc355006d02de258803681131a0c04440b382e60a2c44381be815309dc08b40a78be61834073840308de4eca052c5ab006d025e21a803680ef0534003405581de06fa025c1e700930324003404382ee012c0b0404181e2012c0da403d848e07f201dc1c502f6097a019c2cd00ea0cb401e402d89b20412012c4df0209007e0cf819d01ad003e00380250002029c9e6802d006e010400f8033265608dc321800f02ed00ce54d802d0082001c01293cd003e00ac01b8001014e00cc3488001008608d41b4803a808f05540034041805a00dc9e680250002029c022801106ce00ee0ec8176805b4f34016800b0ab600ec2d4816e8077009401693cd001600041e4803a805b4f340128001014e001c2168439005a010401dc5ab00750106000804300ba031411a81d9016605dc05281bb021607a4096403b83820dcc019c2190b5900b69e6802500ba00040198963005a07a40244033a79a009401981b303560122019c025000201742d580770059009601d8097243a025c01b803300aa02dc012804106d2011a04bc03b000e10b421c859880ab015401985ab0229015601d863f0066001c0ae8967045606bc068403ba79a08bc02a803300761662023c0cb03a6025a020c17703a6059201dc63d008100ce023803b0066002c2af859a811b06a40be8369023101b608e815306d20692019c007007600cc03784310b3100ee023800700da023421c803b006e3fc4014408d819207bc326406d808e190402ad3cd0015011e2df8967008e00dc00385bf00aa07c42d482c080ab155431f842d0bd5011e9e685bf0052259a01dc3bf0c7e1904215821b006d00b602a81450c4604ca012c0a9008e03c2006c06d0c82000431d808d000e184c21984391fe200dc00d8025007602a4065816b001a00b4042403b807602e4078849b02c102e63ca91ca816705dc24d81b4811b01b432080010086023401b80a706d2001c21982371fe205da053c0a903b2032a046c439000d01b6005800700da02347f890ed094e1f34048c0350ace0a9c0df408d8dda002a036d3cd078a178c552805c80d302cc0034063833603d2023c36902c100a6014804680ab186430a80f0804b04e40a783690265006e05c815706d2068a009c0dd014e05e4075813702160362005c38d001600da004c439006d001e0098025102e006c49680550012001c3b08976804b00249cb800900aa09e400d801301e6050449f8025226e0c1409540558012018c097801b01c224fc009897705aa037c02a4063825e006c0a8893b002625cc06f800905aa01561388335025501360348036804b004c00482d505b225da009c01b00aa004c49f86b3004a013425784fb167a41bc03140558012004c02680db073200947ed403982120412012c013009a006c0128129127d0096331803900c6004c026802504ee054434080090036023413f8129126a26dc2979267126e1fa402a824d0eca03dc036408d8cc600e4031801302a21a0485080f7011a1d6c036c013009a04a4036408d8cc600e4031801302a21a0485080f7006e0134012827700361e0c094806d0eba40ac7e486c1096e17347cc8329126d01b6009804d001209fc012827700364f1417d830112520b34145818314e6083201cc4f30012004c026801b011a44bc06d893e8027002400d809101e602ec07280e1022e169c01c8335121a06844c2801300da018c4d48361260200da072c0bb0036024407281a115aa169c03740e5803624ec05d809101ca03cc2b28013200609a40d690ee8177006c048828d01ca12d4004810701762542083c01b01220a3407284b5001203844aa80bb866a09f408380d68037006c09e812e803703cc00d913700c613fc0a182548037006c05d814312e603844bb401b828604f4097815b00c6006c89790831375) (ReplayFast.packedGroup 5 0x3ed48208b13149a027c03f89e6800f00d400386ed21a2009c0128007238600d42b382a7029201dc376805f001201540108777021a00ac0174021a3624aa40fe81ff030a060c42b8227039a407a004c027004a001c8e180350ace0a9c02a814900ee1bb401e802101560024026c071009100f60c2802b007a1ddc0864027800e009c01a90d10dd9009e01280350ace0a9c00390ed029202ec376805f004e001c2b38035054e052436d807a805702e4026802a804f142c8e191b1203e215c0c2809b0e9607f43458cd6804b011c02e80350ace0a9c02a80510dda017406f8027006a159c153800721da01540a48049001202a40e381c5038600840c2874700de00940294055802e06fa013c0070ace00d40a482a70dda01340df40078dda024403281db09c6015c0488567006a0a9c376805900c21ffc00380dd00aa009c838405580aa1a4434a92b680ab25040ed8111040e02a4012c02501aa051c3648055024201d475c8f5d0c463d7a030c3bf00910166056809080af024405686ed01220194075804880a7115c42c8fc480a302b418e402d83ce01240f49277002a00b40ee403981fe0da40b840058396001201bc1c3000900be0558020805b15844e0402b806e015c05d90ec803b123c06d40158afa19240544005808e01e400a8f890f3e165486c8004802b01440178005008e01e4250802b002a037c0578a6f003a301485d89fd0f3a01645b3823b170a082405080ef00910096265802c803b00ac01c8b0f0d020054002850100a6016405b8007004a041400e822f09b201ca029c00501be00ac537802f008e018403c4051805e001402380790056037c028805314de018627789fc80a700bc023807900a20ff4002402f802a0a04002402b802a065409a401580ce0054032806b005e06fa00ac02b002a00be033804700f2001402984a309d242ec3d4876509fe140403e8835005e1092015c04700f20014015850109fe01b403e402b80ce003c030805d02ce02041458681008e014c08281bf09c6044c0c4888721c23f4c0db81ed1fb6169c1be8359015a00ac8f8804880fb019c023807900a6001403e897f015d01862e68067008e01e400280530946018498b80d320010186023806100f10206023807900720204002405380a6011c03c405380720014029808180da0202041c0c90151019e06f8a4110ee21d404380050ec22af2030c06d000900e6002803900c2037c0334061800a011c03c80cb1f26018203dc097024901ce08980d100421f6c06b406d9cd200bc05f4053814a0a2c0c18071036d001603b800501be270a002ca0d0d6601ec16c800500f2032c4f987c9206a)))) (q (q (ReplayFast.packedGroup 4 0x4ec29a86811522071401881e903920cc401b85f30516040c137802b05f607e4004875a8057031c00e800300ca03040029277004e005402e81ed027614d43408a91038a00c40f481c906620a2c01b810303f200aa013c025003a031c0608005000601548e183f6803300943348018800b000c93b8005002a009c0fe803103060812002c68100aa017401881ed03d209ac40f8263251a03a4002805b20c50076001801d020606c411c4027804a470a00ec0c1003a015403e80252386007606380c1003a49dc063805d006e01c4003803b004d00760228075009e00c40208043009a02dc4e088f9003a212a021c02506ca010c2b38148809f009402a91c3009e07f203ec1fd035a390a038c0df00e10116012822123860112010c021015101ee0548297014d01e607880a880670a5c019403b852e00ec054400d801a02a2014c0290151000e00180a880eb09740544073852e046a038c29700e901be14b810080db0a5c07d406b852e0272033c297019d019636d80a880c3190c054405f8c8202a202cc63b0151015e31b80a880ab18cc05440538b4e02a2028c597015100f62f080a88073167c05440358c7a02a2017c039032d00ae05180bd227e022a012c02501ca03ac08b40278322065c0918a1302e1009611793cd000d008631e80028013) (ReplayFast.packedGroup 3 0x260f280088027004c0178669005601bc058400b800a003c01b805d000e000c010805f0015003603b8051001a00140078007006e01e4014805c801b001400780070006014403c801700e200a4017805d03ca00340ca823902b1005e002800f000e014400a8003031e002200ac005018a002a004c005001e001c03c804900be003400d81b90332018a002c0250182031c00e800324ee0194340800502061a54145802700ba00c400a8a9102761bb40f681e9006e071429a81c906621e9c7f68017037e13a4004802b00e61ad4087806d00f6019a015c2d305a22ed403540098182031c00e9277004e005402e81ed000a)) (q (ReplayFast.packedGroup 2 0x2d4008814b024600fc066400d800a0024024800f000e0052004c0170006002c002800f00ee037c0068059000e03bc02f8061018a01740e38545001218140098695220200bc0c080328013000c02f805d018a018400440178006002c002800f00ee037c01c803d00ba001c2b28079002a3fb402480590026) (q (ReplayFast.packedGroup 1 0x3401a80570d22020c029869f00ba001c7f68173005a07ac01180130002004400a80fd0032007c06c4015805608c40b881270322062c1da80848027) (ReplayFast.packedGroup 0 0x47009600940058005001e011c03b80df0006005c004804900d2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30797 : (runProg 6 (evenMask 217) (s30797,get4 s30797 0) p30797).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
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
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1366 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1367 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1553 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1598 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1609 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1663 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1664 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1667 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1776 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1857 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1960 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2009 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2034 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 0 [42, 44, 32] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2227 := (m.upC 42 1 [43, 46] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2235 := (m.upC 42 1 [46, 34] (by decide))
  have Z2236 := (m.upC 42 1 [46, 58] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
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
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3224 := (m.upC 62 0 [60, 58, 30] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3906 := (m.poolC true [14] [16, 32] 0 1 (by decide))
  have Z3910 := (m.poolC true [19] [16, 32] 0 1 (by decide))
  have Z3926 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3930 := (m.poolC true [28] [16, 32] 0 1 (by decide))
  have Z3970 := (m.poolC true [62] [16, 32] 0 1 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3981 := (m.poolC true [7, 14] [16] 0 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4007 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4011 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4013 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4019 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4021 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 41] [16] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4269 := (m.poolC true [19, 28] [16] 0 0 (by decide))
  have Z4271 := (m.poolC true [19, 28] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4331 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4337 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4477 := (m.poolC true [26, 35] [16] 0 0 (by decide))
  have Z4479 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [28, 35] [16] 0 0 (by decide))
  have Z4519 := (m.poolC true [28, 35] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [28, 38] [16] 0 0 (by decide))
  have Z4527 := (m.poolC true [28, 38] [32] 0 0 (by decide))
  have Z4529 := (m.poolC true [28, 41] [16] 0 0 (by decide))
  have Z4531 := (m.poolC true [28, 41] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [28, 47] [16] 0 0 (by decide))
  have Z4535 := (m.poolC true [28, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [28, 55] [16] 0 0 (by decide))
  have Z4539 := (m.poolC true [28, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4605 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4607 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4625 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4627 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4673 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4675 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6585 := (m.poolC false [29, 53] [40] 0 0 (by decide))
  have Z6587 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 30, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 24, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [29, 54, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [30, 33, 53] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h26 h30 h62 h64 h70 h74 h78 h80 h82 h87 h88 h90 h124 h126 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u23 := (R u87 Z1148 87)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u81 := (R u113 (R u82 (R u65 Z866 65) 82) 113)
  have good : Claims4 f s30797 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z3970 u127 127),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R u87 Z1199 87) u88 88),Z5002,(R (R u87 Z1199 87) u88 88),(R (R u87 Z1199 87) u88 88)⟩,⟨Z2050,Z6412,Z2050,Z2050⟩,⟨(R Z2809 u23 23),(R Z7288 u74 74),(R Z2809 u23 23),(R Z2809 u23 23)⟩⟩,⟨⟨Z194,Z4300,Z194,Z194⟩,⟨(R u26 Z1427 26),(R Z5276 u127 127),(R u26 Z1427 26),(R u26 Z1427 26)⟩,⟨(R u107 Z2229 107),(R Z6797 u30 30),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u124 (R u107 Z3035 107) 124),(R Z7626 u64 64),(R u124 (R u107 Z3035 107) 124),(R u124 (R u107 Z3035 107) 124)⟩⟩,⟨⟨(R u80 Z597 80),Z4680,(R u80 Z597 80),(R u80 Z597 80)⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),Z5494,(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,⟨(R u109 (R u78 Z2364 78) 109),(R (R Z6915 u70 70) u74 74),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨Z3372,(R Z7737 u30 30),Z3372,Z3372⟩⟩,⟨⟨(R Z962 u23 23),(R Z4854 u8 8),(R Z962 u23 23),(R Z962 u23 23)⟩,⟨Z1877,Z5768,Z1877,Z1877⟩,⟨(R u113 Z2617 113),(R (R Z7030 u64 64) u70 70),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3677,(R Z7850 u64 64),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),(R Z4011 u8 8),(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,⟨Z1296,Z5023,Z1296,Z1296⟩,⟨Z2082,Z6520,Z2082,Z2082⟩,⟨Z2852,(R Z7530 u64 64),Z2852,Z2852⟩⟩,⟨⟨Z300,Z4492,Z300,Z300⟩,⟨Z1493,(R Z5306 u127 127),Z1493,Z1493⟩,⟨(R u43 Z2249 43),(R Z6827 u88 88),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u124 Z3097 124),(R Z7648 u88 88),(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩,⟨⟨(R u109 Z664 109),(R Z4745 u8 8),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5671 u127 127),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨Z2482,(R Z6965 u70 70),Z2482,Z2482⟩,⟨Z3465,(R Z7765 u64 64),Z3465,Z3465⟩⟩,⟨⟨Z999,(R Z4876 u8 8),Z999,Z999⟩,⟨(R u109 Z1930 109),Z5802,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2666,Z7131,Z2666,Z2666⟩,Z3760⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4036 u8 8),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1382,Z5197,Z1382,Z1382⟩,⟨Z2099,(R (R Z6598 u30 30) u64 64),Z2099,Z2099⟩,⟨Z2880,(R (R Z7569 u30 30) u88 88),Z2880,Z2880⟩⟩,⟨⟨(R u80 Z384 80),Z4535,(R u80 Z384 80),(R u80 Z384 80)⟩,⟨Z1518,Z5375,Z1518,Z1518⟩,⟨(R u45 Z2308 45),(R Z6849 u30 30),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R (R u62 (R Z3180 u30 30) 62) u64 64),(R Z7673 u88 88),(R (R u62 (R Z3180 u30 30) 62) u64 64),(R (R u62 (R Z3180 u30 30) 62) u64 64)⟩⟩,⟨⟨(R u80 (R u78 Z806 78) 80),(R Z4784 u8 8),(R u80 (R u78 Z806 78) 80),(R u80 (R u78 Z806 78) 80)⟩,⟨Z1776,Z5709,Z1776,Z1776⟩,⟨(R u113 Z2516 113),(R Z6985 u70 70),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3550,(R Z7784 u30 30),Z3550,Z3550⟩⟩,⟨⟨Z1067,Z4922,Z1067,Z1067⟩,⟨Z1983,(R Z5964 u74 74),Z1983,Z1983⟩,⟨(R u113 Z2718 113),(R Z7222 u74 74),(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3816⟩⟩,⟨⟨⟨(R Z166 u8 8),Z4208,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z1404,Z5253,Z1404,Z1404⟩,⟨(R Z2203 u74 74),(R Z6725 u70 70),(R Z2203 u74 74),(R Z2203 u74 74)⟩,⟨Z2942,(R Z7596 u64 64),Z2942,Z2942⟩⟩,⟨⟨(R u107 Z542 107),Z4604,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1591,(R Z5411 u127 127),Z1591,Z1591⟩,⟨(R u109 Z2325 109),(R Z6877 u64 64),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R (R Z3314 u126 126) u127 127),(R (R Z7704 u30 30) u64 64),(R (R Z3314 u126 126) u127 127),(R (R Z3314 u126 126) u127 127)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4807 u8 8),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1841,(R Z5737 u127 127),Z1841,Z1841⟩,⟨(R u113 (R u82 Z2555 82) 113),(R (R Z7003 u30 30) u70 70),(R u113 (R u82 Z2555 82) 113),(R u113 (R u82 Z2555 82) 113)⟩,⟨Z3617,(R Z7822 u64 64),Z3617,Z3617⟩⟩,⟨⟨(R u82 Z1139 82),Z4945,(R u82 Z1139 82),(R u82 Z1139 82)⟩,⟨Z2021,(R Z6094 u70 70),Z2021,Z2021⟩,⟨Z2773,(R Z7249 u74 74),Z2773,Z2773⟩,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z3983 u8 8),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1219,Z5007,Z1219,Z1219⟩,⟨Z2055,Z6442,Z2055,Z2055⟩,⟨Z2819,Z7497,Z2819,Z2819⟩⟩,⟨⟨(R u65 Z232 65),Z4332,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1447,Z5280,Z1447,Z1447⟩,⟨(R u107 Z2234 107),(R Z6806 u88 88),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u124 Z3080 124),(R Z7633 u88 88),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨Z618,Z4696,Z618,Z618⟩,⟨(R u80 Z1661 80),(R Z5502 u127 127),(R u80 Z1661 80),(R u80 Z1661 80)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z6948 u70 70),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3380,Z7748,Z3380,Z3380⟩⟩,⟨⟨Z970,(R Z4860 u8 8),Z970,Z970⟩,⟨Z1884,Z5775,Z1884,Z1884⟩,⟨Z2640,(R (R Z7035 u64 64) u70 70),Z2640,Z2640⟩,Z3708⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4016 u8 8),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z1305 u81 81) u90 90),Z5031,(R (R Z1305 u81 81) u90 90),(R (R Z1305 u81 81) u90 90)⟩,⟨Z2086,Z6552,Z2086,Z2086⟩,⟨(R Z2861 u64 64),(R Z7534 u30 30),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R (R Z323 u8 8) u23 23),(R Z4512 u127 127),(R (R Z323 u8 8) u23 23),(R (R Z323 u8 8) u23 23)⟩,⟨Z1499,Z5321,Z1499,Z1499⟩,⟨(R u124 (R u107 Z2271 107) 124),Z6833,(R u124 (R u107 Z2271 107) 124),(R u124 (R u107 Z2271 107) 124)⟩,⟨(R u124 Z3101 124),(R (R Z7652 u30 30) u88 88),(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩,⟨⟨Z724,(R Z4768 u8 8),Z724,Z724⟩,⟨Z1745,(R Z5679 u127 127),Z1745,Z1745⟩,⟨(R u49 Z2495 49),(R (R Z6970 u64 64) u70 70),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3501,(R Z7771 u30 30),Z3501,Z3501⟩⟩,⟨⟨Z1009,(R (R Z4882 u8 8) u127 127),Z1009,Z1009⟩,⟨Z1943,(R Z5813 u127 127),Z1943,Z1943⟩,⟨Z2673,(R Z7143 u30 30),Z2673,Z2673⟩,Z3764⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4076,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1388,Z5203,Z1388,Z1388⟩,⟨(R u45 (R u43 Z2113 43) 45),Z6646,(R u45 (R u43 Z2113 43) 45),(R u45 (R u43 Z2113 43) 45)⟩,⟨(R Z2889 u88 88),(R (R Z7577 u64 64) u88 88),(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨(R (R Z402 u70 70) u88 88),Z4540,(R (R Z402 u70 70) u88 88),(R (R Z402 u70 70) u88 88)⟩,⟨(R u78 Z1559 78),(R Z5381 u127 127),(R u78 Z1559 78),(R u78 Z1559 78)⟩,⟨(R u45 Z2312 45),(R Z6853 u30 30),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R (R u62 (R Z3184 u30 30) 62) u64 64),(R Z7678 u88 88),(R (R u62 (R Z3184 u30 30) 62) u64 64),(R (R u62 (R Z3184 u30 30) 62) u64 64)⟩⟩,⟨⟨(R u80 Z810 80),(R Z4790 u8 8),(R u80 Z810 80),(R u80 Z810 80)⟩,⟨Z1781,Z5713,Z1781,Z1781⟩,⟨(R u49 Z2523 49),(R Z6990 u70 70),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3572,(R Z7789 u30 30),Z3572,Z3572⟩⟩,⟨⟨Z1077,Z4929,Z1077,Z1077⟩,⟨(R Z1992 u70 70),(R Z5994 u30 30),(R Z1992 u70 70),(R Z1992 u70 70)⟩,⟨(R u113 Z2726 113),(R (R Z7227 u74 74) u88 88),(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3823⟩⟩,⟨⟨⟨Z177,Z4224,Z177,Z177⟩,⟨Z1410,Z5259,Z1410,Z1410⟩,⟨(R u43 Z2212 43),(R (R Z6730 u64 64) u70 70),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u62 (R u26 Z2965 26) 62),(R Z7601 u30 30),(R u62 (R u26 Z2965 26) 62),(R u62 (R u26 Z2965 26) 62)⟩⟩,⟨⟨(R u107 Z554 107),Z4624,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R u87 Z1603 87),Z5450,(R u87 Z1603 87),(R u87 Z1603 87)⟩,⟨Z2329,(R (R Z6892 u30 30) u70 70),Z2329,Z2329⟩,⟨Z3320,Z7714,Z3320,Z3320⟩⟩,⟨⟨(R u82 Z922 82),(R Z4838 u8 8),(R u82 Z922 82),(R u82 Z922 82)⟩,⟨Z1853,Z5743,Z1853,Z1853⟩,⟨Z2575,(R (R Z7007 u30 30) u70 70),Z2575,Z2575⟩,⟨Z3632,(R Z7829 u64 64),Z3632,Z3632⟩⟩,⟨⟨(R u87 Z1187 87),Z4956,(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z2029,(R Z6182 u74 74),Z2029,Z2029⟩,⟨(R Z2782 u126 126),(R Z7255 u74 74),(R Z2782 u126 126),(R Z2782 u126 126)⟩,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3989 u8 8),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z1226 u8 8) u23 23),Z5013,(R (R Z1226 u8 8) u23 23),(R (R Z1226 u8 8) u23 23)⟩,⟨Z2063,(R Z6456 u88 88),Z2063,Z2063⟩,⟨(R Z2834 u127 127),(R (R Z7503 u30 30) u88 88),(R Z2834 u127 127),(R Z2834 u127 127)⟩⟩,⟨⟨(R Z244 u70 70),Z4356,(R Z244 u70 70),(R Z244 u70 70)⟩,⟨(R u124 Z1458 124),Z5287,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u107 Z2239 107),Z6814,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u124 Z3089 124),(R Z7639 u88 88),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R Z4735 u8 8),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨(R u80 Z1670 80),Z5658,(R u80 Z1670 80),(R u80 Z1670 80)⟩,⟨Z2435,(R Z6954 u70 70),Z2435,Z2435⟩,⟨Z3390,Z7754,Z3390,Z3390⟩⟩,⟨⟨(R u87 Z981 87),(R Z4864 u8 8),(R u87 Z981 87),(R u87 Z981 87)⟩,⟨Z1888,(R Z5785 u127 127),Z1888,Z1888⟩,⟨Z2651,Z7090,Z2651,Z2651⟩,Z3719⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),(R Z4023 u8 8),(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨(R u26 Z1323 26),(R Z5041 u127 127),(R u26 Z1323 26),(R u26 Z1323 26)⟩,⟨Z2090,(R Z6570 u30 30),Z2090,Z2090⟩,⟨Z2867,(R Z7551 u64 64),Z2867,Z2867⟩⟩,⟨⟨(R u87 Z334 87),Z4520,(R u87 Z334 87),(R u87 Z334 87)⟩,⟨Z1506,Z5358,Z1506,Z1506⟩,⟨(R u124 (R u107 Z2276 107) 124),(R Z6838 u64 64),(R u124 (R u107 Z2276 107) 124),(R u124 (R u107 Z2276 107) 124)⟩,⟨Z3105,(R (R Z7656 u30 30) u88 88),Z3105,Z3105⟩⟩,⟨⟨(R Z748 u16 16),(R Z4774 u8 8),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1755,(R Z5692 u127 127),Z1755,Z1755⟩,⟨(R u113 Z2506 113),(R (R Z6975 u70 70) u88 88),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3517,(R Z7776 u30 30),Z3517,Z3517⟩⟩,⟨⟨(R u82 Z1029 82),(R (R Z4888 u8 8) u127 127),(R u82 Z1029 82),(R u82 Z1029 82)⟩,⟨Z1959,Z5824,Z1959,Z1959⟩,⟨(R u49 Z2682 49),(R Z7211 u74 74),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3773⟩⟩,⟨⟨⟨Z141,Z4092,Z141,Z141⟩,⟨Z1392,Z5216,Z1392,Z1392⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R Z6714 u70 70) u74 74),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2893,Z7583,Z2893,Z2893⟩⟩,⟨⟨(R Z455 u74 74),Z4564,(R Z455 u74 74),(R Z455 u74 74)⟩,⟨Z1575,Z5386,Z1575,Z1575⟩,⟨(R u109 Z2316 109),(R Z6862 u64 64),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R Z3232 u64 64),(R Z7682 u88 88),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u80 (R u78 Z816 78) 80),(R Z4794 u8 8),(R u80 (R u78 Z816 78) 80),(R u80 (R u78 Z816 78) 80)⟩,⟨(R u107 Z1815 107),Z5720,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2528 49),(R Z6994 u70 70),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3589,(R (R Z7793 u30 30) u64 64),Z3589,Z3589⟩⟩,⟨⟨Z1095,Z4933,Z1095,Z1095⟩,⟨Z1996,(R (R Z6034 u70 70) u74 74),Z1996,Z1996⟩,⟨(R u62 Z2749 62),(R (R Z7233 u74 74) u88 88),(R u62 Z2749 62),(R u62 Z2749 62)⟩,Z3830⟩⟩,⟨⟨⟨Z186,Z4240,Z186,Z186⟩,⟨(R u26 Z1414 26),Z5263,(R u26 Z1414 26),(R u26 Z1414 26)⟩,⟨(R u43 Z2221 43),(R Z6751 u74 74),(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨Z2999,(R Z7611 u64 64),Z2999,Z2999⟩⟩,⟨⟨Z559,Z4636,Z559,Z559⟩,⟨(R u87 Z1615 87),Z5466,(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨(R u45 Z2334 45),(R (R (R Z6905 u70 70) u74 74) u88 88),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3326,Z7724,Z3326,Z3326⟩⟩,⟨⟨(R u82 (R Z932 u81 81) 82),(R Z4843 u8 8),(R u82 (R Z932 u81 81) 82),(R u82 (R Z932 u81 81) 82)⟩,⟨Z1859,Z5754,Z1859,Z1859⟩,⟨(R u49 Z2590 49),(R Z7018 u70 70),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3641,Z7837,Z3641,Z3641⟩⟩,⟨⟨(R u87 Z1191 87),(R Z4965 u127 127),(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z2038,(R Z6208 u74 74),Z2038,Z2038⟩,⟨(R Z2786 u126 126),(R Z7268 u74 74),(R Z2786 u126 126),(R Z2786 u126 126)⟩,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4003 u8 8),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u26 Z1258 26),Z5017,(R u26 Z1258 26),(R u26 Z1258 26)⟩,⟨Z2078,(R (R Z6490 u64 64) u88 88),Z2078,Z2078⟩,⟨Z2844,(R (R Z7511 u64 64) u88 88),Z2844,Z2844⟩⟩,⟨⟨(R Z270 u8 8),Z4479,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1477,Z5298,Z1477,Z1477⟩,⟨(R u43 Z2243 43),(R (R Z6820 u30 30) u88 88),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u124 Z3093 124),(R (R Z7643 u30 30) u88 88),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨(R u109 Z657 109),(R Z4741 u8 8),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u49 (R u1 Z1694 1) 49),Z5665,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z6960 u70 70),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3439,Z7760,Z3439,Z3439⟩⟩,⟨⟨Z995,(R Z4870 u8 8),Z995,Z995⟩,⟨(R u45 Z1904 45),Z5796,(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨Z2660,(R (R Z7117 u64 64) u88 88),Z2660,Z2660⟩,Z3739⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4031 u8 8),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1366,Z5047,Z1366,Z1366⟩,⟨Z2094,(R Z6584 u30 30),Z2094,Z2094⟩,⟨Z2872,Z7562,Z2872,Z2872⟩⟩,⟨⟨(R u87 Z343 87),Z4529,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨Z1514,Z5367,Z1514,Z1514⟩,⟨(R u45 Z2300 45),Z6844,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u109 Z3150 109),(R (R Z7666 u64 64) u88 88),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨(R u80 Z758 80),(R Z4778 u8 8),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨Z1770,Z5698,Z1770,Z1770⟩,⟨(R u113 Z2511 113),(R (R Z6980 u70 70) u88 88),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3525,(R Z7780 u30 30),Z3525,Z3525⟩⟩,⟨⟨Z1042,(R Z4894 u8 8),Z1042,Z1042⟩,⟨Z1970,(R Z5834 u127 127),Z1970,Z1970⟩,⟨(R u113 Z2708 113),(R Z7217 u74 74),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3795⟩⟩,⟨⟨⟨Z161,Z4108,Z161,Z161⟩,⟨Z1398,Z5247,Z1398,Z1398⟩,⟨Z2177,(R Z6720 u70 70),Z2177,Z2177⟩,⟨(R u113 Z2924 113),(R Z7588 u30 30),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z512,(R Z4588 u127 127),Z512,Z512⟩,⟨Z1582,Z5397,Z1582,Z1582⟩,⟨(R u109 Z2321 109),Z6870,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3237,(R (R Z7687 u64 64) u88 88),Z3237,Z3237⟩⟩,⟨⟨(R u80 Z820 80),(R Z4802 u8 8),(R u80 Z820 80),(R u80 Z820 80)⟩,⟨(R u107 Z1828 107),Z5727,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2551 113),(R Z6999 u70 70),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3613,Z7799,Z3613,Z3613⟩⟩,⟨⟨Z1111,Z4941,Z1111,Z1111⟩,⟨Z2015,(R Z6060 u70 70),Z2015,Z2015⟩,⟨Z2763,(R (R (R Z7237 u64 64) u74 74) u88 88),Z2763,Z2763⟩,Z3861⟩⟩,⟨⟨⟨Z190,Z4272,Z190,Z190⟩,⟨Z1419,Z5269,Z1419,Z1419⟩,⟨(R u43 Z2225 43),(R Z6760 u74 74),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u43 Z3019 43),Z7619,(R u43 Z3019 43),(R u43 Z3019 43)⟩⟩,⟨⟨(R Z587 u16 16),(R Z4672 u127 127),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R (R Z1647 u30 30) u64 64),(R Z5472 u127 127),(R (R Z1647 u30 30) u64 64),(R (R Z1647 u30 30) u64 64)⟩,⟨(R u109 Z2357 109),(R (R Z6910 u70 70) u74 74),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3352,(R Z7733 u30 30),Z3352,Z3352⟩⟩,⟨⟨(R Z957 u23 23),(R Z4849 u8 8),(R Z957 u23 23),(R Z957 u23 23)⟩,⟨Z1867,Z5762,Z1867,Z1867⟩,⟨(R u113 Z2605 113),(R Z7025 u70 70),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3660,Z7844,Z3660,Z3660⟩⟩,⟨⟨(R (R u87 Z1195 87) u88 88),Z4996,(R (R u87 Z1195 87) u88 88),(R (R u87 Z1195 87) u88 88)⟩,⟨Z2046,Z6350,Z2046,Z2046⟩,⟨Z2793,(R Z7279 u74 74),Z2793,Z2793⟩,Z3906⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z3975 u8 8),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1212,Z5003,Z1212,Z1212⟩,⟨Z2051,Z6422,Z2051,Z2051⟩,⟨(R Z2810 u23 23),(R (R Z7289 u64 64) u74 74),(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨(R u1 Z195 1),(R Z4312 u127 127),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1430,Z5277,Z1430,Z1430⟩,⟨(R u107 Z2230 107),Z6800,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u107 Z3041 107),Z7628,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R u80 Z608 80),(R Z4692 u127 127),(R u80 Z608 80),(R u80 Z608 80)⟩,⟨Z1652,Z5495,Z1652,Z1652⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R (R Z6916 u64 64) u70 70) u74 74),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3373,(R Z7739 u30 30),Z3373,Z3373⟩⟩,⟨⟨(R u87 Z967 87),(R Z4855 u8 8),(R u87 Z967 87),(R u87 Z967 87)⟩,⟨Z1879,Z5770,Z1879,Z1879⟩,⟨Z2626,(R Z7032 u70 70),Z2626,Z2626⟩,⟨Z3680,(R Z7851 u64 64),Z3680,Z3680⟩⟩⟩,⟨⟨⟨Z35,(R Z4012 u8 8),Z35,Z35⟩,⟨(R (R Z1301 u81 81) u90 90),Z5024,(R (R Z1301 u81 81) u90 90),(R (R Z1301 u81 81) u90 90)⟩,⟨Z2083,Z6540,Z2083,Z2083⟩,⟨Z2853,(R Z7531 u30 30),Z2853,Z2853⟩⟩,⟨⟨Z315,Z4493,Z315,Z315⟩,⟨Z1494,(R Z5309 u127 127),Z1494,Z1494⟩,⟨(R u43 Z2251 43),(R (R Z6828 u64 64) u88 88),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u124 Z3098 124),(R Z7649 u88 88),(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨(R u80 (R u78 Z700 78) 80),(R Z4746 u8 8),(R u80 (R u78 Z700 78) 80),(R u80 (R u78 Z700 78) 80)⟩,⟨Z1731,Z5672,Z1731,Z1731⟩,⟨(R u49 Z2490 49),(R Z6966 u70 70),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3467,(R Z7767 u64 64),Z3467,Z3467⟩⟩,⟨⟨Z1006,(R Z4877 u8 8),Z1006,Z1006⟩,⟨(R u109 Z1931 109),Z5803,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u124 Z2669 124),Z7133,(R u124 Z2669 124),(R u124 Z2669 124)⟩,Z3761⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4047 u8 8) u127 127),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1383,Z5198,Z1383,Z1383⟩,⟨Z2100,(R (R Z6599 u30 30) u64 64),Z2100,Z2100⟩,⟨Z2883,(R Z7571 u88 88),Z2883,Z2883⟩⟩,⟨⟨Z386,Z4536,Z386,Z386⟩,⟨Z1547,Z5376,Z1547,Z1547⟩,⟨(R u45 Z2309 45),(R Z6850 u30 30),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R (R u62 (R Z3181 u30 30) 62) u64 64),(R Z7674 u88 88),(R (R u62 (R Z3181 u30 30) 62) u64 64),(R (R u62 (R Z3181 u30 30) 62) u64 64)⟩⟩,⟨⟨(R u80 (R u78 Z807 78) 80),(R Z4787 u8 8),(R u80 (R u78 Z807 78) 80),(R u80 (R u78 Z807 78) 80)⟩,⟨Z1778,Z5710,Z1778,Z1778⟩,⟨(R u113 Z2518 113),(R Z6986 u70 70),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3551,(R (R Z7786 u30 30) u64 64),Z3551,Z3551⟩⟩,⟨⟨(R u87 Z1070 87),Z4926,(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨Z1986,Z5978,Z1986,Z1986⟩,⟨(R u113 Z2719 113),(R Z7223 u74 74),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3817⟩⟩,⟨⟨⟨(R Z167 u8 8),Z4212,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨Z1407,Z5254,Z1407,Z1407⟩,⟨(R Z2204 u74 74),(R Z6726 u70 70),(R Z2204 u74 74),(R Z2204 u74 74)⟩,⟨Z2946,(R Z7598 u30 30),Z2946,Z2946⟩⟩,⟨⟨(R u107 Z545 107),Z4605,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R Z1598 u23 23),Z5444,(R Z1598 u23 23),(R Z1598 u23 23)⟩,⟨(R u109 Z2326 109),Z6879,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3317,(R Z7711 u64 64),Z3317,Z3317⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4808 u8 8),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1847,Z5738,Z1847,Z1847⟩,⟨(R u113 Z2556 113),(R (R Z7004 u30 30) u70 70),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3618,Z7823,Z3618,Z3618⟩⟩,⟨⟨(R (R Z1145 u70 70) u88 88),Z4946,(R (R Z1145 u70 70) u88 88),(R (R Z1145 u70 70) u88 88)⟩,⟨Z2022,(R Z6096 u70 70),Z2022,Z2022⟩,⟨Z2776,(R Z7250 u74 74),Z2776,Z2776⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z3984 u8 8),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z1222 u8 8) u23 23),Z5008,(R (R Z1222 u8 8) u23 23),(R (R Z1222 u8 8) u23 23)⟩,⟨Z2057,(R Z6448 u64 64),Z2057,Z2057⟩,⟨(R u87 Z2820 87),(R Z7500 u64 64),(R u87 Z2820 87),(R u87 Z2820 87)⟩⟩,⟨⟨(R u65 Z233 65),Z4336,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u124 Z1448 124),Z5281,(R u124 Z1448 124),(R u124 Z1448 124)⟩,⟨(R u107 Z2235 107),Z6807,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u124 Z3082 124),(R (R Z7634 u30 30) u88 88),(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨(R u45 Z631 45),(R Z4708 u127 127),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨(R u80 Z1663 80),Z5653,(R u80 Z1663 80),(R u80 Z1663 80)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R (R Z6950 u30 30) u70 70),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3382,Z7749,Z3382,Z3382⟩⟩,⟨⟨Z971,(R Z4861 u8 8),Z971,Z971⟩,⟨Z1885,(R Z5778 u127 127),Z1885,Z1885⟩,⟨Z2647,(R (R Z7036 u64 64) u70 70),Z2647,Z2647⟩,Z3712⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4019 u8 8),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u26 Z1310 26),Z5032,(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨Z2087,Z6554,Z2087,Z2087⟩,⟨(R Z2862 u64 64),(R Z7535 u30 30),(R Z2862 u64 64),(R Z2862 u64 64)⟩⟩,⟨⟨(R u87 Z329 87),Z4516,(R u87 Z329 87),(R u87 Z329 87)⟩,⟨Z1500,Z5322,Z1500,Z1500⟩,⟨(R u107 Z2272 107),Z6834,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R u124 Z3102 124),(R (R Z7653 u30 30) u88 88),(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩,⟨⟨Z738,(R Z4769 u8 8),Z738,Z738⟩,⟨Z1748,Z5681,Z1748,Z1748⟩,⟨(R u49 Z2497 49),(R (R Z6971 u70 70) u88 88),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3503,(R Z7772 u30 30),Z3503,Z3503⟩⟩,⟨⟨(R u82 Z1017 82),(R Z4883 u8 8),(R u82 Z1017 82),(R u82 Z1017 82)⟩,⟨Z1950,Z5817,Z1950,Z1950⟩,⟨(R u124 Z2674 124),(R (R Z7144 u30 30) u64 64),(R u124 Z2674 124),(R u124 Z2674 124)⟩,Z3767⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4080,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1389,Z5204,Z1389,Z1389⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6694,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R Z2890 u88 88),Z7578,(R Z2890 u88 88),(R Z2890 u88 88)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4552 u127 127),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R (R Z1567 u90 90) u126 126),Z5382,(R (R Z1567 u90 90) u126 126),(R (R Z1567 u90 90) u126 126)⟩,⟨(R u109 Z2313 109),(R Z6854 u30 30),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3224,(R Z7679 u88 88),Z3224,Z3224⟩⟩,⟨⟨(R u80 Z812 80),(R Z4791 u8 8),(R u80 Z812 80),(R u80 Z812 80)⟩,⟨Z1782,(R Z5716 u127 127),Z1782,Z1782⟩,⟨(R u49 Z2524 49),(R (R Z6991 u64 64) u70 70),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3574,(R (R Z7790 u30 30) u64 64),Z3574,Z3574⟩⟩,⟨⟨(R u87 Z1082 87),Z4930,(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨(R Z1993 u70 70),(R Z5996 u30 30),(R Z1993 u70 70),(R Z1993 u70 70)⟩,⟨Z2731,(R (R Z7228 u74 74) u88 88),Z2731,Z2731⟩,Z3825⟩⟩,⟨⟨⟨Z179,Z4228,Z179,Z179⟩,⟨Z1411,Z5260,Z1411,Z1411⟩,⟨(R u43 Z2213 43),Z6734,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u124 Z2975 124),(R Z7602 u30 30),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R u107 Z556 107),Z4625,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u87 Z1609 87),(R Z5463 u127 127),(R u87 Z1609 87),(R u87 Z1609 87)⟩,⟨(R u45 Z2330 45),(R Z6899 u70 70),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3321,Z7718,Z3321,Z3321⟩⟩,⟨⟨(R u82 Z925 82),(R Z4839 u8 8),(R u82 Z925 82),(R u82 Z925 82)⟩,⟨Z1856,(R Z5746 u127 127),Z1856,Z1856⟩,⟨(R u49 Z2576 49),(R (R (R Z7008 u30 30) u64 64) u70 70),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3633,Z7833,Z3633,Z3633⟩⟩,⟨⟨(R u87 Z1188 87),Z4960,(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z2032,(R (R Z6186 u74 74) u88 88),Z2032,Z2032⟩,⟨Z2783,(R (R Z7256 u64 64) u74 74),Z2783,Z2783⟩,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3991 u8 8),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1227 u8 8),Z5014,(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨Z2066,(R Z6466 u88 88),Z2066,Z2066⟩,⟨Z2840,(R Z7507 u88 88),Z2840,Z2840⟩⟩,⟨⟨Z257,Z4472,Z257,Z257⟩,⟨(R u124 Z1459 124),Z5288,(R u124 Z1459 124),(R u124 Z1459 124)⟩,⟨(R u107 Z2240 107),(R Z6817 u64 64),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u124 Z3090 124),(R Z7640 u88 88),(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R Z4736 u8 8),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨(R Z1673 u88 88),Z5659,(R Z1673 u88 88),(R Z1673 u88 88)⟩,⟨(R Z2456 u64 64),(R Z6955 u70 70),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3432,Z7755,Z3432,Z3432⟩⟩,⟨⟨(R Z986 u81 81),(R (R Z4867 u8 8) u127 127),(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z1889,Z5789,Z1889,Z1889⟩,⟨(R Z2653 u60 60),(R Z7106 u64 64),(R Z2653 u60 60),(R Z2653 u60 60)⟩,Z3722⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4024 u8 8),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1360,Z5042,Z1360,Z1360⟩,⟨Z2091,(R Z6574 u30 30),Z2091,Z2091⟩,⟨Z2868,Z7553,Z2868,Z2868⟩⟩,⟨⟨(R u87 Z336 87),Z4524,(R u87 Z336 87),(R u87 Z336 87)⟩,⟨Z1507,Z5363,Z1507,Z1507⟩,⟨(R u107 Z2277 107),(R Z6839 u30 30),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R u62 (R u45 Z3108 45) 62),(R (R Z7657 u30 30) u88 88),(R u62 (R u45 Z3108 45) 62),(R u62 (R u45 Z3108 45) 62)⟩⟩,⟨⟨(R Z749 u16 16),(R Z4775 u8 8),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1756,Z5693,Z1756,Z1756⟩,⟨(R u113 Z2507 113),(R (R Z6976 u70 70) u88 88),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3519,(R Z7777 u30 30),Z3519,Z3519⟩⟩,⟨⟨(R u82 Z1030 82),(R Z4889 u8 8),(R u82 Z1030 82),(R u82 Z1030 82)⟩,⟨Z1960,(R Z5827 u127 127),Z1960,Z1960⟩,⟨(R u49 Z2688 49),(R (R Z7214 u64 64) u74 74),(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3774⟩⟩,⟨⟨⟨Z149,Z4096,Z149,Z149⟩,⟨Z1394,Z5217,Z1394,Z1394⟩,⟨Z2155,(R Z6717 u70 70),Z2155,Z2155⟩,⟨(R u49 Z2895 49),Z7584,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z463,Z4568,Z463,Z463⟩,⟨Z1576,(R Z5389 u127 127),Z1576,Z1576⟩,⟨(R u109 Z2317 109),Z6863,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R Z3234 u64 64),(R Z7683 u88 88),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u80 (R u78 Z817 78) 80),(R Z4795 u8 8),(R u80 (R u78 Z817 78) 80),(R u80 (R u78 Z817 78) 80)⟩,⟨(R u107 Z1818 107),Z5721,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2530 49),(R Z6995 u70 70),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3591,(R Z7794 u30 30),Z3591,Z3591⟩⟩,⟨⟨Z1098,(R Z4936 u127 127),Z1098,Z1098⟩,⟨Z2006,(R (R Z6036 u70 70) u74 74),Z2006,Z2006⟩,⟨Z2750,(R (R Z7234 u74 74) u88 88),Z2750,Z2750⟩,Z3831⟩⟩,⟨⟨⟨Z187,(R Z4252 u127 127),Z187,Z187⟩,⟨(R u26 Z1415 26),Z5264,(R u26 Z1415 26),(R u26 Z1415 26)⟩,⟨(R u43 Z2222 43),(R (R Z6752 u74 74) u88 88),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u43 Z3011 43),Z7612,(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨Z565,(R Z4648 u127 127),Z565,Z565⟩,⟨(R Z1621 u127 127),Z5467,(R Z1621 u127 127),(R Z1621 u127 127)⟩,⟨(R u62 (R u45 Z2335 45) 62),(R (R Z6906 u70 70) u74 74),(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,⟨Z3328,Z7727,Z3328,Z3328⟩⟩,⟨⟨(R (R u82 (R Z933 u81 81) 82) u90 90),(R Z4844 u8 8),(R (R u82 (R Z933 u81 81) 82) u90 90),(R (R u82 (R Z933 u81 81) 82) u90 90)⟩,⟨Z1862,Z5755,Z1862,Z1862⟩,⟨(R u113 Z2602 113),(R Z7020 u70 70),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3653,Z7838,Z3653,Z3653⟩⟩,⟨⟨(R u87 Z1192 87),Z4991,(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z2041,(R Z6216 u74 74),Z2041,Z2041⟩,⟨Z2787,(R (R Z7271 u64 64) u74 74),Z2787,Z2787⟩,Z3884⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4004 u8 8),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1280,(R Z5020 u127 127),Z1280,Z1280⟩,⟨Z2079,(R (R Z6492 u64 64) u88 88),Z2079,Z2079⟩,⟨Z2846,Z7518,Z2846,Z2846⟩⟩,⟨⟨(R (R Z271 u8 8) u14 14),Z4480,(R (R Z271 u8 8) u14 14),(R (R Z271 u8 8) u14 14)⟩,⟨Z1480,Z5299,Z1480,Z1480⟩,⟨(R u43 Z2244 43),(R Z6823 u88 88),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u124 Z3094 124),(R Z7645 u88 88),(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨(R u109 Z659 109),(R Z4742 u8 8),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u49 (R u1 Z1697 1) 49),Z5666,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z6961 u70 70),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3460,(R Z7762 u64 64),Z3460,Z3460⟩⟩,⟨⟨Z996,(R Z4871 u8 8),Z996,Z996⟩,⟨(R u109 Z1918 109),Z5797,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u124 Z2662 124),Z7123,(R u124 Z2662 124),(R u124 Z2662 124)⟩,Z3756⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4032 u8 8),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1367,(R Z5050 u127 127),Z1367,Z1367⟩,⟨Z2095,(R Z6585 u30 30),Z2095,Z2095⟩,⟨Z2874,(R Z7563 u64 64),Z2874,Z2874⟩⟩,⟨⟨(R u87 Z345 87),Z4531,(R u87 Z345 87),(R u87 Z345 87)⟩,⟨Z1515,Z5368,Z1515,Z1515⟩,⟨(R u45 Z2301 45),Z6846,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u109 Z3151 109),(R Z7669 u88 88),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨Z776,(R Z4779 u8 8),Z776,Z776⟩,⟨Z1772,(R Z5701 u127 127),Z1772,Z1772⟩,⟨(R u113 Z2512 113),(R (R (R Z6981 u64 64) u70 70) u88 88),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3545,(R (R Z7781 u30 30) u64 64),Z3545,Z3545⟩⟩,⟨⟨(R Z1063 u23 23),(R (R Z4897 u8 8) u127 127),(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨Z1972,(R Z5856 u127 127),Z1972,Z1972⟩,⟨(R u113 Z2712 113),(R (R Z7218 u30 30) u74 74),(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3799⟩⟩,⟨⟨⟨(R Z162 u8 8),(R Z4120 u127 127),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1399,Z5248,Z1399,Z1399⟩,⟨Z2178,(R Z6721 u70 70),Z2178,Z2178⟩,⟨(R u113 Z2928 113),Z7591,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u43 Z519 43),Z4592,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1584,Z5399,Z1584,Z1584⟩,⟨(R u109 Z2322 109),Z6871,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u124 Z3307 124),(R Z7688 u30 30),(R u124 Z3307 124),(R u124 Z3307 124)⟩⟩,⟨⟨(R u80 Z821 80),(R Z4803 u8 8),(R u80 Z821 80),(R u80 Z821 80)⟩,⟨(R u107 Z1830 107),Z5728,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 (R u82 Z2552 82) 113),(R (R Z7000 u64 64) u70 70),(R u113 (R u82 Z2552 82) 113),(R u113 (R u82 Z2552 82) 113)⟩,⟨Z3614,Z7808,Z3614,Z3614⟩⟩,⟨⟨(R u82 Z1126 82),Z4942,(R u82 Z1126 82),(R u82 Z1126 82)⟩,⟨Z2017,(R Z6062 u70 70),Z2017,Z2017⟩,⟨Z2764,(R Z7241 u74 74),Z2764,Z2764⟩,Z3866⟩⟩,⟨⟨⟨Z191,Z4280,Z191,Z191⟩,⟨Z1421,Z5271,Z1421,Z1421⟩,⟨(R u107 Z2226 107),(R (R Z6763 u64 64) u74 74),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R Z3021 u60 60),Z7621,(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨(R Z588 u16 16),Z4673,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),Z5473,(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,⟨(R u109 (R u78 Z2359 78) 109),(R (R Z6911 u70 70) u74 74),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨Z3353,(R Z7734 u30 30),Z3353,Z3353⟩⟩,⟨⟨(R Z958 u23 23),(R Z4850 u8 8),(R Z958 u23 23),(R Z958 u23 23)⟩,⟨Z1869,Z5763,Z1869,Z1869⟩,⟨(R u113 Z2613 113),(R (R Z7026 u64 64) u70 70),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3671,(R Z7845 u64 64),Z3671,Z3671⟩⟩,⟨⟨(R (R u87 Z1196 87) u88 88),Z4997,(R (R u87 Z1196 87) u88 88),(R (R u87 Z1196 87) u88 88)⟩,⟨Z2047,(R Z6402 u88 88),Z2047,Z2047⟩,⟨Z2795,(R Z7283 u74 74),Z2795,Z2795⟩,Z3910⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z3976 u8 8),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1214,Z5004,Z1214,Z1214⟩,⟨Z2052,Z6430,Z2052,Z2052⟩,⟨Z2816,(R Z7489 u88 88),Z2816,Z2816⟩⟩,⟨⟨(R u1 Z200 1),Z4329,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1444,Z5278,Z1444,Z1444⟩,⟨(R u107 Z2232 107),Z6801,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u107 Z3045 107),(R Z7629 u64 64),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R u80 Z610 80),Z4693,(R u80 Z610 80),(R u80 Z610 80)⟩,⟨(R u80 Z1654 80),(R Z5498 u127 127),(R u80 Z1654 80),(R u80 Z1654 80)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z6946 u70 70),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3375,(R (R Z7740 u30 30) u64 64),Z3375,Z3375⟩⟩,⟨⟨(R u87 Z968 87),(R (R Z4858 u8 8) u127 127),(R u87 Z968 87),(R u87 Z968 87)⟩,⟨Z1880,(R Z5773 u127 127),Z1880,Z1880⟩,⟨Z2628,(R (R Z7033 u64 64) u70 70),Z2628,Z2628⟩,Z3684⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4013 u8 8),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z1302 u81 81) u90 90),(R Z5028 u127 127),(R (R Z1302 u81 81) u90 90),(R (R Z1302 u81 81) u90 90)⟩,⟨Z2084,Z6544,Z2084,Z2084⟩,⟨Z2856,(R Z7532 u30 30),Z2856,Z2856⟩⟩,⟨⟨Z318,Z4495,Z318,Z318⟩,⟨Z1497,Z5317,Z1497,Z1497⟩,⟨(R u107 Z2269 107),Z6829,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u124 Z3099 124),(R Z7650 u88 88),(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩,⟨⟨(R u80 (R u78 Z713 78) 80),(R Z4747 u8 8),(R u80 (R u78 Z713 78) 80),(R u80 (R u78 Z713 78) 80)⟩,⟨Z1742,Z5674,Z1742,Z1742⟩,⟨(R u49 Z2491 49),(R Z6967 u70 70),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3498,(R Z7769 u30 30),Z3498,Z3498⟩⟩,⟨⟨Z1007,(R Z4878 u8 8),Z1007,Z1007⟩,⟨(R u109 Z1936 109),(R Z5806 u127 127),(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨(R u124 Z2671 124),(R Z7136 u64 64),(R u124 Z2671 124),(R u124 Z2671 124)⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4048 u8 8) u127 127),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1386,Z5199,Z1386,Z1386⟩,⟨Z2101,(R (R Z6600 u30 30) u64 64),Z2101,Z2101⟩,⟨Z2887,(R Z7573 u88 88),Z2887,Z2887⟩⟩,⟨⟨(R u80 Z388 80),Z4537,(R u80 Z388 80),(R u80 Z388 80)⟩,⟨(R u78 Z1548 78),Z5377,(R u78 Z1548 78),(R u78 Z1548 78)⟩,⟨(R u45 Z2310 45),(R Z6851 u30 30),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R (R u62 (R Z3182 u30 30) 62) u64 64),(R Z7675 u88 88),(R (R u62 (R Z3182 u30 30) 62) u64 64),(R (R u62 (R Z3182 u30 30) 62) u64 64)⟩⟩,⟨⟨(R u80 Z808 80),(R Z4788 u8 8),(R u80 Z808 80),(R u80 Z808 80)⟩,⟨Z1779,Z5711,Z1779,Z1779⟩,⟨(R u113 (R Z2521 u81 81) 113),(R Z6987 u70 70),(R u113 (R Z2521 u81 81) 113),(R u113 (R Z2521 u81 81) 113)⟩,⟨Z3555,(R Z7787 u30 30),Z3555,Z3555⟩⟩,⟨⟨(R u87 Z1071 87),Z4927,(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z1990,Z5988,Z1990,Z1990⟩,⟨(R u113 Z2720 113),(R Z7225 u74 74),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3818⟩⟩,⟨⟨⟨Z173,Z4216,Z173,Z173⟩,⟨Z1408,(R Z5257 u127 127),Z1408,Z1408⟩,⟨(R Z2205 u74 74),(R Z6727 u70 70),(R Z2205 u74 74),(R Z2205 u74 74)⟩,⟨(R u62 (R u26 Z2953 26) 62),(R Z7599 u30 30),(R u62 (R u26 Z2953 26) 62),(R u62 (R u26 Z2953 26) 62)⟩⟩,⟨⟨(R u107 Z548 107),Z4607,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1599,Z5448,Z1599,Z1599⟩,⟨(R u109 Z2327 109),(R Z6880 u64 64),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3318,Z7712,Z3318,Z3318⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4809 u8 8),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1849,Z5739,Z1849,Z1849⟩,⟨(R u113 (R u82 Z2557 82) 113),(R (R Z7005 u30 30) u70 70),(R u113 (R u82 Z2557 82) 113),(R u113 (R u82 Z2557 82) 113)⟩,⟨Z3619,(R Z7826 u64 64),Z3619,Z3619⟩⟩,⟨⟨(R u87 Z1185 87),Z4947,(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z2023,(R (R Z6098 u64 64) u70 70),Z2023,Z2023⟩,⟨Z2779,(R Z7252 u74 74),Z2779,Z2779⟩,Z3877⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z3987 u8 8),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1223 u23 23),(R Z5011 u127 127),(R Z1223 u23 23),(R Z1223 u23 23)⟩,⟨Z2060,(R Z6452 u88 88),Z2060,Z2060⟩,⟨(R u87 Z2823 87),(R Z7501 u88 88),(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨(R u65 Z237 65),Z4337,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u124 Z1449 124),(R Z5284 u127 127),(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u107 Z2236 107),(R Z6809 u30 30),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u124 Z3083 124),(R Z7636 u88 88),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨(R u45 Z633 45),(R Z4720 u127 127),(R u45 Z633 45),(R u45 Z633 45)⟩,⟨Z1664,Z5654,Z1664,Z1664⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z6952 u70 70),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3384,Z7750,Z3384,Z3384⟩⟩,⟨⟨(R u87 Z979 87),(R Z4862 u8 8),(R u87 Z979 87),(R u87 Z979 87)⟩,⟨Z1886,Z5779,Z1886,Z1886⟩,⟨(R Z2649 u60 60),(R Z7043 u74 74),(R Z2649 u60 60),(R Z2649 u60 60)⟩,Z3713⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4020 u8 8),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u26 Z1311 26),(R Z5035 u127 127),(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨Z2088,Z6556,Z2088,Z2088⟩,⟨(R Z2864 u64 64),(R Z7537 u30 30),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R u87 Z332 87),Z4517,(R u87 Z332 87),(R u87 Z332 87)⟩,⟨Z1501,(R Z5326 u127 127),Z1501,Z1501⟩,⟨(R u107 Z2273 107),Z6835,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u124 Z3103 124),(R (R Z7654 u30 30) u88 88),(R u124 Z3103 124),(R u124 Z3103 124)⟩⟩,⟨⟨(R Z746 u16 16),(R Z4772 u8 8),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1749,Z5682,Z1749,Z1749⟩,⟨(R u49 Z2500 49),(R (R Z6972 u70 70) u88 88),(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨Z3505,(R Z7773 u30 30),Z3505,Z3505⟩⟩,⟨⟨(R u82 Z1018 82),(R Z4884 u8 8),(R u82 Z1018 82),(R u82 Z1018 82)⟩,⟨Z1955,Z5819,Z1955,Z1955⟩,⟨Z2677,(R Z7169 u64 64),Z2677,Z2677⟩,Z3769⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4084,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1390,(R Z5207 u127 127),Z1390,Z1390⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6696,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R Z2891 u88 88),(R Z7579 u30 30),(R Z2891 u88 88),(R Z2891 u88 88)⟩⟩,⟨⟨(R u65 Z446 65),Z4556,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1572,Z5384,Z1572,Z1572⟩,⟨(R u109 Z2314 109),(R (R Z6855 u30 30) u64 64),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3226,(R Z7680 u88 88),Z3226,Z3226⟩⟩,⟨⟨(R u80 (R u78 Z814 78) 80),(R Z4792 u8 8),(R u80 (R u78 Z814 78) 80),(R u80 (R u78 Z814 78) 80)⟩,⟨Z1784,Z5718,Z1784,Z1784⟩,⟨(R u49 Z2525 49),(R (R Z6992 u30 30) u70 70),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3575,(R Z7791 u30 30),Z3575,Z3575⟩⟩,⟨⟨(R u87 Z1083 87),Z4931,(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨(R Z1994 u70 70),Z6012,(R Z1994 u70 70),(R Z1994 u70 70)⟩,⟨Z2734,(R (R (R Z7229 u30 30) u74 74) u88 88),Z2734,Z2734⟩,Z3826⟩⟩,⟨⟨⟨Z182,Z4232,Z182,Z182⟩,⟨Z1412,Z5261,Z1412,Z1412⟩,⟨(R u43 Z2214 43),Z6742,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u124 Z2986 124),(R Z7603 u30 30),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R u107 Z557 107),Z4627,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1610,Z5464,Z1610,Z1610⟩,⟨(R u45 Z2331 45),(R (R Z6903 u70 70) u74 74),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3322,Z7719,Z3322,Z3322⟩⟩,⟨⟨(R (R u82 (R Z930 u81 81) 82) u90 90),(R Z4840 u8 8),(R (R u82 (R Z930 u81 81) 82) u90 90),(R (R u82 (R Z930 u81 81) 82) u90 90)⟩,⟨Z1857,(R Z5749 u127 127),Z1857,Z1857⟩,⟨(R u49 Z2579 49),(R (R Z7015 u64 64) u70 70),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3635,Z7834,Z3635,Z3635⟩⟩,⟨⟨(R u87 Z1189 87),Z4961,(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z2034,(R (R Z6188 u74 74) u88 88),Z2034,Z2034⟩,⟨(R Z2784 u126 126),(R (R Z7261 u30 30) u74 74),(R Z2784 u126 126),(R Z2784 u126 126)⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z3992 u8 8),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1254,Z5015,Z1254,Z1254⟩,⟨Z2076,(R Z6486 u88 88),Z2076,Z2076⟩,⟨Z2841,(R Z7508 u88 88),Z2841,Z2841⟩⟩,⟨⟨(R (R Z268 u8 8) u14 14),Z4476,(R (R Z268 u8 8) u14 14),(R (R Z268 u8 8) u14 14)⟩,⟨(R Z1460 u90 90),(R Z5291 u127 127),(R Z1460 u90 90),(R Z1460 u90 90)⟩,⟨(R u107 Z2241 107),(R Z6818 u88 88),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u124 Z3091 124),(R Z7641 u88 88),(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R Z4739 u8 8),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1678,(R Z5662 u127 127),Z1678,Z1678⟩,⟨(R Z2457 u16 16),(R Z6957 u70 70),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3433,Z7756,Z3433,Z3433⟩⟩,⟨⟨Z989,(R Z4868 u8 8),Z989,Z989⟩,⟨Z1890,Z5792,Z1890,Z1890⟩,⟨(R Z2654 u60 60),(R Z7108 u88 88),(R Z2654 u60 60),(R Z2654 u60 60)⟩,Z3733⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),(R Z4025 u8 8),(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨Z1361,Z5043,Z1361,Z1361⟩,⟨Z2092,(R Z6576 u30 30),Z2092,Z2092⟩,⟨Z2869,(R Z7556 u64 64),Z2869,Z2869⟩⟩,⟨⟨(R u87 Z340 87),Z4525,(R u87 Z340 87),(R u87 Z340 87)⟩,⟨Z1509,Z5364,Z1509,Z1509⟩,⟨(R u124 (R u107 Z2278 107) 124),Z6842,(R u124 (R u107 Z2278 107) 124),(R u124 (R u107 Z2278 107) 124)⟩,⟨(R u62 (R u45 Z3115 45) 62),(R (R Z7658 u30 30) u88 88),(R u62 (R u45 Z3115 45) 62),(R u62 (R u45 Z3115 45) 62)⟩⟩,⟨⟨(R u80 Z755 80),(R Z4776 u8 8),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨Z1768,Z5694,Z1768,Z1768⟩,⟨(R u113 Z2508 113),(R (R Z6977 u70 70) u88 88),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3521,(R Z7778 u30 30),Z3521,Z3521⟩⟩,⟨⟨(R u82 Z1031 82),(R Z4890 u8 8),(R u82 Z1031 82),(R u82 Z1031 82)⟩,⟨Z1962,Z5828,Z1962,Z1962⟩,⟨(R u49 Z2694 49),(R (R Z7215 u74 74) u88 88),(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z3793⟩⟩,⟨⟨⟨Z150,Z4100,Z150,Z150⟩,⟨Z1395,Z5218,Z1395,Z1395⟩,⟨Z2175,(R Z6718 u70 70),Z2175,Z2175⟩,⟨(R u49 Z2902 49),Z7586,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u26 Z473 26),Z4572,(R u26 Z473 26),(R u26 Z473 26)⟩,⟨Z1578,Z5391,Z1578,Z1578⟩,⟨(R u109 Z2319 109),(R Z6868 u64 64),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R Z3235 u64 64),(R (R Z7684 u64 64) u88 88),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u80 (R u78 Z818 78) 80),(R (R Z4798 u8 8) u127 127),(R u80 (R u78 Z818 78) 80),(R u80 (R u78 Z818 78) 80)⟩,⟨(R u107 Z1819 107),(R Z5724 u127 127),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2549 113),(R Z6996 u70 70),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3595,(R (R Z7795 u30 30) u64 64),Z3595,Z3595⟩⟩,⟨⟨Z1099,Z4937,Z1099,Z1099⟩,⟨Z2009,(R Z6050 u70 70),Z2009,Z2009⟩,⟨(R u62 Z2754 62),(R (R Z7235 u74 74) u88 88),(R u62 Z2754 62),(R u62 Z2754 62)⟩,Z3854⟩⟩,⟨⟨⟨Z188,Z4269,Z188,Z188⟩,⟨(R u26 Z1416 26),(R Z5267 u127 127),(R u26 Z1416 26),(R u26 Z1416 26)⟩,⟨(R u43 Z2223 43),(R Z6754 u74 74),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u43 Z3016 43),Z7614,(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨Z579,Z4652,Z579,Z579⟩,⟨Z1625,Z5468,Z1625,Z1625⟩,⟨(R u62 (R u45 Z2337 45) 62),(R (R Z6907 u70 70) u74 74),(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,⟨Z3339,Z7728,Z3339,Z3339⟩⟩,⟨⟨(R (R u82 (R Z934 u81 81) 82) u90 90),(R Z4845 u8 8),(R (R u82 (R Z934 u81 81) 82) u90 90),(R (R u82 (R Z934 u81 81) 82) u90 90)⟩,⟨Z1864,Z5756,Z1864,Z1864⟩,⟨(R u113 Z2603 113),(R (R Z7021 u64 64) u70 70),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3654,(R Z7839 u64 64),Z3654,Z3654⟩⟩,⟨⟨(R u87 Z1193 87),Z4992,(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2043,(R Z6218 u74 74),Z2043,Z2043⟩,⟨Z2789,(R Z7272 u74 74),Z2789,Z2789⟩,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4007 u8 8),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1292,Z5021,Z1292,Z1292⟩,⟨Z2080,Z6506,Z2080,Z2080⟩,⟨Z2847,(R Z7522 u30 30),Z2847,Z2847⟩⟩,⟨⟨(R Z272 u14 14),Z4484,(R Z272 u14 14),(R Z272 u14 14)⟩,⟨(R Z1489 u30 30),(R Z5302 u127 127),(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u43 Z2246 43),(R Z6824 u88 88),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u124 Z3095 124),(R Z7646 u88 88),(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩,⟨⟨(R u109 Z660 109),(R Z4743 u8 8),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5667,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u80 Z2480 80),(R (R Z6962 u30 30) u70 70),(R u80 Z2480 80),(R u80 Z2480 80)⟩,⟨Z3462,Z7763,Z3462,Z3462⟩⟩,⟨⟨Z997,(R Z4872 u8 8),Z997,Z997⟩,⟨(R u109 Z1924 109),Z5798,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u124 Z2663 124),Z7124,(R u124 Z2663 124),(R u124 Z2663 124)⟩,Z3758⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4033 u8 8),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1371,(R Z5053 u127 127),Z1371,Z1371⟩,⟨Z2096,(R Z6587 u30 30),Z2096,Z2096⟩,⟨Z2877,(R Z7567 u88 88),Z2877,Z2877⟩⟩,⟨⟨(R u87 Z346 87),Z4532,(R u87 Z346 87),(R u87 Z346 87)⟩,⟨Z1516,(R Z5372 u127 127),Z1516,Z1516⟩,⟨(R u45 Z2306 45),(R Z6847 u64 64),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R (R Z3153 u126 126) u127 127),(R Z7671 u88 88),(R (R Z3153 u126 126) u127 127),(R (R Z3153 u126 126) u127 127)⟩⟩,⟨⟨(R u80 (R u78 Z804 78) 80),(R Z4780 u8 8),(R u80 (R u78 Z804 78) 80),(R u80 (R u78 Z804 78) 80)⟩,⟨Z1774,(R Z5704 u127 127),Z1774,Z1774⟩,⟨(R u113 Z2513 113),(R Z6982 u70 70),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3546,(R Z7782 u30 30),Z3546,Z3546⟩⟩,⟨⟨(R Z1064 u23 23),(R (R Z4900 u8 8) u127 127),(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨Z1975,(R Z5859 u127 127),Z1975,Z1975⟩,⟨(R u113 Z2713 113),(R Z7220 u74 74),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3800⟩⟩,⟨⟨⟨(R Z164 u8 8),Z4192,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1400,Z5249,Z1400,Z1400⟩,⟨Z2195,(R (R Z6722 u30 30) u70 70),Z2195,Z2195⟩,⟨(R u113 Z2934 113),Z7593,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u43 Z522 43),Z4596,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1585,(R Z5407 u127 127),Z1585,Z1585⟩,⟨(R u109 Z2323 109),Z6872,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u124 Z3308 124),Z7693,(R u124 Z3308 124),(R u124 Z3308 124)⟩⟩,⟨⟨(R u80 Z822 80),(R Z4805 u8 8),(R u80 Z822 80),(R u80 Z822 80)⟩,⟨Z1833,(R Z5731 u127 127),Z1833,Z1833⟩,⟨(R u113 Z2553 113),(R (R Z7001 u30 30) u70 70),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3615,(R Z7811 u64 64),Z3615,Z3615⟩⟩,⟨⟨(R u82 Z1128 82),Z4943,(R u82 Z1128 82),(R u82 Z1128 82)⟩,⟨Z2018,(R Z6064 u70 70),Z2018,Z2018⟩,⟨Z2770,(R Z7243 u74 74),Z2770,Z2770⟩,Z3868⟩⟩,⟨⟨⟨Z192,Z4284,Z192,Z192⟩,⟨(R u26 Z1424 26),Z5272,(R u26 Z1424 26),(R u26 Z1424 26)⟩,⟨(R u107 Z2227 107),(R Z6794 u88 88),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u124 (R u107 Z3028 107) 124),(R Z7622 u64 64),(R u124 (R u107 Z3028 107) 124),(R u124 (R u107 Z3028 107) 124)⟩⟩,⟨⟨(R Z590 u16 16),Z4675,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),Z5483,(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨(R u109 Z2360 109),(R (R Z6912 u70 70) u74 74),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3357,(R Z7735 u30 30),Z3357,Z3357⟩⟩,⟨⟨(R Z959 u23 23),(R Z4851 u8 8),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1875,Z5764,Z1875,Z1875⟩,⟨(R u113 Z2614 113),(R Z7027 u70 70),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3672,(R Z7847 u64 64),Z3672,Z3672⟩⟩,⟨⟨(R (R u87 Z1197 87) u88 88),Z4998,(R (R u87 Z1197 87) u88 88),(R (R u87 Z1197 87) u88 88)⟩,⟨Z2048,Z6406,Z2048,Z2048⟩,⟨Z2801,(R Z7284 u74 74),Z2801,Z2801⟩,Z3926⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z3981 u8 8),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1216,Z5006,Z1216,Z1216⟩,⟨Z2054,Z6434,Z2054,Z2054⟩,⟨(R u87 Z2817 87),Z7490,(R u87 Z2817 87),(R u87 Z2817 87)⟩⟩,⟨⟨(R u1 Z206 1),Z4331,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u124 Z1446 124),Z5279,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u107 Z2233 107),(R Z6805 u64 64),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u124 Z3079 124),(R Z7632 u64 64),(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨(R Z615 u74 74),Z4695,(R Z615 u74 74),(R Z615 u74 74)⟩,⟨(R u80 Z1657 80),Z5499,(R u80 Z1657 80),(R u80 Z1657 80)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R (R Z6947 u70 70) u88 88),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3378,(R Z7747 u64 64),Z3378,Z3378⟩⟩,⟨⟨(R u87 Z969 87),(R Z4859 u8 8),(R u87 Z969 87),(R u87 Z969 87)⟩,⟨Z1882,Z5774,Z1882,Z1882⟩,⟨Z2634,(R Z7034 u70 70),Z2634,Z2634⟩,Z3707⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4015 u8 8),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z1304 u81 81) u90 90),Z5030,(R (R Z1304 u81 81) u90 90),(R (R Z1304 u81 81) u90 90)⟩,⟨Z2085,Z6548,Z2085,Z2085⟩,⟨Z2859,(R Z7533 u30 30),Z2859,Z2859⟩⟩,⟨⟨(R (R Z321 u8 8) u23 23),Z4496,(R (R Z321 u8 8) u23 23),(R (R Z321 u8 8) u23 23)⟩,⟨Z1498,Z5319,Z1498,Z1498⟩,⟨(R u107 Z2270 107),Z6832,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u124 Z3100 124),(R (R Z7651 u64 64) u88 88),(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩,⟨⟨(R u78 (R (R Z722 u70 70) u74 74) 78),(R (R Z4750 u8 8) u127 127),(R u78 (R (R Z722 u70 70) u74 74) 78),(R u78 (R (R Z722 u70 70) u74 74) 78)⟩,⟨Z1743,Z5675,Z1743,Z1743⟩,⟨(R u49 Z2492 49),(R Z6969 u70 70),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3500,(R Z7770 u30 30),Z3500,Z3500⟩⟩,⟨⟨Z1008,(R Z4879 u8 8),Z1008,Z1008⟩,⟨Z1939,(R Z5810 u127 127),Z1939,Z1939⟩,⟨(R u124 Z2672 124),(R Z7141 u30 30),(R u124 Z2672 124),(R u124 Z2672 124)⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4056,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1387,Z5202,Z1387,Z1387⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6640,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R Z2888 u88 88),(R Z7576 u88 88),(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨(R u80 Z397 80),Z4539,(R u80 Z397 80),(R u80 Z397 80)⟩,⟨(R u78 Z1553 78),Z5378,(R u78 Z1553 78),(R u78 Z1553 78)⟩,⟨(R u45 Z2311 45),(R Z6852 u30 30),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R u62 (R Z3183 u30 30) 62),(R (R Z7677 u64 64) u88 88),(R u62 (R Z3183 u30 30) 62),(R u62 (R Z3183 u30 30) 62)⟩⟩,⟨⟨(R u80 Z809 80),(R Z4789 u8 8),(R u80 Z809 80),(R u80 Z809 80)⟩,⟨Z1780,Z5712,Z1780,Z1780⟩,⟨Z2522,(R Z6988 u70 70),Z2522,Z2522⟩,⟨Z3557,(R Z7788 u30 30),Z3557,Z3557⟩⟩,⟨⟨(R u87 Z1072 87),Z4928,(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨(R Z1991 u70 70),Z5992,(R Z1991 u70 70),(R Z1991 u70 70)⟩,⟨(R u113 Z2725 113),(R (R Z7226 u64 64) u74 74),(R u113 Z2725 113),(R u113 Z2725 113)⟩,Z3820⟩⟩,⟨⟨⟨Z176,Z4220,Z176,Z176⟩,⟨Z1409,Z5258,Z1409,Z1409⟩,⟨(R Z2206 u74 74),(R Z6729 u70 70),(R Z2206 u74 74),(R Z2206 u74 74)⟩,⟨(R u62 (R u26 Z2964 26) 62),(R Z7600 u30 30),(R u62 (R u26 Z2964 26) 62),(R u62 (R u26 Z2964 26) 62)⟩⟩,⟨⟨(R u107 Z551 107),(R Z4620 u127 127),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u87 Z1600 87),Z5449,(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨(R u109 Z2328 109),(R Z6883 u64 64),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3319,Z7713,Z3319,Z3319⟩⟩,⟨⟨(R u82 Z921 82),(R (R Z4812 u8 8) u127 127),(R u82 Z921 82),(R u82 Z921 82)⟩,⟨Z1850,(R Z5742 u127 127),Z1850,Z1850⟩,⟨(R u113 (R u82 Z2558 82) 113),(R (R Z7006 u30 30) u70 70),(R u113 (R u82 Z2558 82) 113),(R u113 (R u82 Z2558 82) 113)⟩,⟨Z3620,Z7828,Z3620,Z3620⟩⟩,⟨⟨(R u87 Z1186 87),(R Z4951 u127 127),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z2028,(R (R Z6100 u64 64) u70 70),Z2028,Z2028⟩,⟨(R Z2781 u126 126),(R Z7253 u74 74),(R Z2781 u126 126),(R Z2781 u126 126)⟩,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z3988 u8 8),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z1224 u8 8) u23 23),Z5012,(R (R Z1224 u8 8) u23 23),(R (R Z1224 u8 8) u23 23)⟩,⟨Z2061,(R Z6454 u88 88),Z2061,Z2061⟩,⟨(R u87 Z2832 87),(R Z7502 u88 88),(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨(R u65 Z239 65),Z4340,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u124 Z1457 124),Z5286,(R u124 Z1457 124),(R u124 Z1457 124)⟩,⟨(R u107 Z2238 107),Z6812,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u124 Z3085 124),(R Z7638 u88 88),(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨(R u45 Z634 45),(R Z4734 u8 8),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R u80 Z1667 80),Z5657,(R u80 Z1667 80),(R u80 Z1667 80)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z6953 u70 70),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3388,(R Z7753 u64 64),Z3388,Z3388⟩⟩,⟨⟨(R u87 Z980 87),(R Z4863 u8 8),(R u87 Z980 87),(R u87 Z980 87)⟩,⟨Z1887,(R Z5782 u127 127),Z1887,Z1887⟩,⟨(R Z2650 u60 60),(R Z7049 u74 74),(R Z2650 u60 60),(R Z2650 u60 60)⟩,Z3716⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4021 u8 8),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u26 Z1317 26),Z5036,(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨Z2089,Z6560,Z2089,Z2089⟩,⟨(R Z2866 u64 64),(R (R Z7538 u30 30) u64 64),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨Z333,Z4519,Z333,Z333⟩,⟨Z1503,Z5353,Z1503,Z1503⟩,⟨(R u124 (R u107 Z2274 107) 124),Z6836,(R u124 (R u107 Z2274 107) 124),(R u124 (R u107 Z2274 107) 124)⟩,⟨(R u124 Z3104 124),(R (R Z7655 u30 30) u88 88),(R u124 Z3104 124),(R u124 Z3104 124)⟩⟩,⟨⟨(R Z747 u16 16),(R Z4773 u8 8),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1754,Z5683,Z1754,Z1754⟩,⟨(R u49 Z2505 49),(R (R (R Z6973 u30 30) u70 70) u88 88),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3506,(R (R Z7775 u30 30) u64 64),Z3506,Z3506⟩⟩,⟨⟨(R u82 Z1019 82),(R Z4885 u8 8),(R u82 Z1019 82),(R u82 Z1019 82)⟩,⟨Z1956,Z5823,Z1956,Z1956⟩,⟨Z2681,(R (R Z7203 u74 74) u88 88),Z2681,Z2681⟩,Z3771⟩⟩,⟨⟨⟨Z139,Z4088,Z139,Z139⟩,⟨Z1391,Z5212,Z1391,Z1391⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z6700 u64 64),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R Z2892 u88 88),Z7581,(R Z2892 u88 88),(R Z2892 u88 88)⟩⟩,⟨⟨(R u65 Z449 65),Z4560,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1573,Z5385,Z1573,Z1573⟩,⟨(R u109 Z2315 109),Z6857,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3229,(R (R Z7681 u64 64) u88 88),Z3229,Z3229⟩⟩,⟨⟨(R u80 (R u78 Z815 78) 80),(R Z4793 u8 8),(R u80 (R u78 Z815 78) 80),(R u80 (R u78 Z815 78) 80)⟩,⟨(R u43 Z1789 43),Z5719,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2527 49),(R Z6993 u70 70),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3578,(R Z7792 u30 30),Z3578,Z3578⟩⟩,⟨⟨(R Z1093 u81 81),Z4932,(R Z1093 u81 81),(R Z1093 u81 81)⟩,⟨(R Z1995 u70 70),(R Z6028 u64 64),(R Z1995 u70 70),(R Z1995 u70 70)⟩,⟨(R u62 Z2748 62),(R (R Z7231 u74 74) u88 88),(R u62 Z2748 62),(R u62 Z2748 62)⟩,Z3829⟩⟩,⟨⟨⟨Z185,Z4236,Z185,Z185⟩,⟨Z1413,Z5262,Z1413,Z1413⟩,⟨(R u43 Z2216 43),Z6743,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R (R Z2997 u90 90) u126 126),(R (R Z7604 u30 30) u64 64),(R (R Z2997 u90 90) u126 126),(R (R Z2997 u90 90) u126 126)⟩⟩,⟨⟨(R u107 Z558 107),Z4632,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u87 Z1612 87),Z5465,(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u62 (R u45 Z2332 45) 62),(R (R Z6904 u70 70) u74 74),(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,⟨Z3325,Z7723,Z3325,Z3325⟩⟩,⟨⟨(R (R u82 (R Z931 u81 81) 82) u90 90),(R Z4841 u8 8),(R (R u82 (R Z931 u81 81) 82) u90 90),(R (R u82 (R Z931 u81 81) 82) u90 90)⟩,⟨Z1858,Z5753,Z1858,Z1858⟩,⟨(R u49 Z2588 49),(R Z7017 u70 70),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3639,(R Z7836 u64 64),Z3639,Z3639⟩⟩,⟨⟨(R u87 Z1190 87),Z4962,(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2035,(R Z6206 u74 74),Z2035,Z2035⟩,⟨(R Z2785 u126 126),(R (R (R Z7264 u30 30) u64 64) u74 74),(R Z2785 u126 126),(R Z2785 u126 126)⟩,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4001 u8 8),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u26 Z1255 26),Z5016,(R u26 Z1255 26),(R u26 Z1255 26)⟩,⟨Z2077,(R Z6488 u88 88),Z2077,Z2077⟩,⟨Z2843,(R Z7510 u88 88),Z2843,Z2843⟩⟩,⟨⟨(R (R Z269 u8 8) u14 14),Z4477,(R (R Z269 u8 8) u14 14),(R (R Z269 u8 8) u14 14)⟩,⟨Z1466,Z5294,Z1466,Z1466⟩,⟨Z2242,(R Z6819 u88 88),Z2242,Z2242⟩,⟨(R u124 Z3092 124),(R (R Z7642 u64 64) u88 88),(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R Z4740 u8 8),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5664,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z6958 u64 64) u70 70),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3434,Z7759,Z3434,Z3434⟩⟩,⟨⟨Z994,(R Z4869 u8 8),Z994,Z994⟩,⟨(R u45 Z1892 45),(R Z5795 u127 127),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u124 Z2659 124),(R (R Z7109 u30 30) u88 88),(R u124 Z2659 124),(R u124 Z2659 124)⟩,Z3735⟩⟩,⟨⟨⟨Z88,(R Z4027 u8 8),Z88,Z88⟩,⟨Z1365,(R Z5046 u127 127),Z1365,Z1365⟩,⟨Z2093,(R Z6582 u30 30),Z2093,Z2093⟩,⟨Z2871,(R Z7560 u64 64),Z2871,Z2871⟩⟩,⟨⟨(R u87 Z342 87),Z4527,(R u87 Z342 87),(R u87 Z342 87)⟩,⟨Z1513,Z5366,Z1513,Z1513⟩,⟨(R u45 Z2299 45),Z6843,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u45 Z3121 45),(R (R (R Z7659 u30 30) u64 64) u88 88),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨(R u80 Z756 80),(R Z4777 u8 8),(R u80 Z756 80),(R u80 Z756 80)⟩,⟨Z1769,(R Z5697 u127 127),Z1769,Z1769⟩,⟨(R u113 Z2509 113),(R (R Z6978 u70 70) u88 88),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3524,(R Z7779 u30 30),Z3524,Z3524⟩⟩,⟨⟨(R Z1040 u88 88),(R (R Z4893 u8 8) u127 127),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1964,(R Z5831 u127 127),Z1964,Z1964⟩,⟨(R u49 Z2699 49),(R Z7216 u74 74),(R u49 Z2699 49),(R u49 Z2699 49)⟩,Z3794⟩⟩,⟨⟨⟨Z156,Z4104,Z156,Z156⟩,⟨Z1397,(R Z5221 u127 127),Z1397,Z1397⟩,⟨Z2176,(R (R Z6719 u70 70) u88 88),Z2176,Z2176⟩,⟨(R u113 Z2921 113),(R Z7587 u64 64),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u26 Z475 26),Z4576,(R u26 Z475 26),(R u26 Z475 26)⟩,⟨Z1579,Z5393,Z1579,Z1579⟩,⟨(R u109 Z2320 109),Z6869,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R Z3236 u64 64),(R (R Z7686 u64 64) u88 88),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨(R u80 (R u78 Z819 78) 80),(R Z4801 u8 8),(R u80 (R u78 Z819 78) 80),(R u80 (R u78 Z819 78) 80)⟩,⟨(R u107 Z1827 107),Z5726,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2550 113),(R Z6997 u70 70),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3610,(R (R Z7796 u30 30) u64 64),Z3610,Z3610⟩⟩,⟨⟨Z1105,Z4940,Z1105,Z1105⟩,⟨Z2012,(R Z6058 u70 70),Z2012,Z2012⟩,⟨Z2757,(R (R Z7236 u74 74) u88 88),Z2757,Z2757⟩,Z3855⟩⟩,⟨⟨⟨Z189,Z4271,Z189,Z189⟩,⟨Z1418,Z5268,Z1418,Z1418⟩,⟨(R u43 Z2224 43),(R Z6758 u74 74),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u43 Z3018 43),(R Z7617 u64 64),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R Z586 u16 16),Z4656,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1630,Z5469,Z1630,Z1630⟩,⟨(R u109 Z2356 109),(R (R (R Z6908 u30 30) u70 70) u74 74),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3351,(R Z7729 u64 64),Z3351,Z3351⟩⟩,⟨⟨Z936,(R (R Z4848 u8 8) u127 127),Z936,Z936⟩,⟨Z1866,(R Z5760 u127 127),Z1866,Z1866⟩,⟨(R u113 Z2604 113),(R Z7022 u70 70),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3658,Z7843,Z3658,Z3658⟩⟩,⟨⟨(R u87 Z1194 87),Z4993,(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z2044,(R Z6220 u74 74),Z2044,Z2044⟩,⟨Z2790,(R Z7274 u74 74),Z2790,Z2790⟩,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4008 u8 8),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1293,Z5022,Z1293,Z1293⟩,⟨Z2081,Z6518,Z2081,Z2081⟩,⟨Z2850,Z7526,Z2850,Z2850⟩⟩,⟨⟨(R (R Z273 u8 8) u14 14),Z4488,(R (R Z273 u8 8) u14 14),(R (R Z273 u8 8) u14 14)⟩,⟨(R Z1490 u30 30),Z5303,(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R u43 Z2247 43),(R Z6825 u88 88),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u124 Z3096 124),(R Z7647 u88 88),(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨(R u109 Z663 109),(R Z4744 u8 8),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5668,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u80 Z2481 80),(R Z6964 u70 70),(R u80 Z2481 80),(R u80 Z2481 80)⟩,⟨Z3464,Z7764,Z3464,Z3464⟩⟩,⟨⟨Z998,(R (R Z4875 u8 8) u127 127),Z998,Z998⟩,⟨(R u109 Z1925 109),(R Z5801 u127 127),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u124 Z2665 124),(R Z7128 u30 30),(R u124 Z2665 124),(R u124 Z2665 124)⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4035 u8 8),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1381,Z5193,Z1381,Z1381⟩,⟨Z2097,(R (R Z6597 u30 30) u64 64),Z2097,Z2097⟩,⟨Z2878,(R Z7568 u88 88),Z2878,Z2878⟩⟩,⟨⟨Z348,Z4533,Z348,Z348⟩,⟨Z1517,Z5374,Z1517,Z1517⟩,⟨(R u45 Z2307 45),(R Z6848 u30 30),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R (R u62 Z3179 62) u64 64),(R (R Z7672 u64 64) u88 88),(R (R u62 Z3179 62) u64 64),(R (R u62 Z3179 62) u64 64)⟩⟩,⟨⟨(R u80 (R u78 Z805 78) 80),(R (R Z4783 u8 8) u127 127),(R u80 (R u78 Z805 78) 80),(R u80 (R u78 Z805 78) 80)⟩,⟨Z1775,Z5708,Z1775,Z1775⟩,⟨(R u113 Z2515 113),(R (R Z6983 u30 30) u70 70),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3547,(R Z7783 u30 30),Z3547,Z3547⟩⟩,⟨⟨(R Z1065 u23 23),Z4921,(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z1981,(R Z5865 u127 127),Z1981,Z1981⟩,⟨(R u113 Z2714 113),(R Z7221 u74 74),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3810⟩⟩,⟨⟨⟨Z165,Z4196,Z165,Z165⟩,⟨Z1403,Z5252,Z1403,Z1403⟩,⟨Z2202,(R Z6723 u70 70),Z2202,Z2202⟩,⟨(R u113 Z2937 113),Z7595,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u43 Z531 43),Z4600,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1588,Z5408,Z1588,Z1588⟩,⟨(R u109 Z2324 109),(R Z6873 u64 64),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u124 Z3309 124),(R Z7701 u30 30),(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩,⟨⟨(R u80 Z828 80),(R Z4806 u8 8),(R u80 Z828 80),(R u80 Z828 80)⟩,⟨Z1837,Z5734,Z1837,Z1837⟩,⟨(R u113 Z2554 113),(R (R Z7002 u30 30) u70 70),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3616,(R Z7814 u64 64),Z3616,Z3616⟩⟩,⟨⟨Z1130,Z4944,Z1130,Z1130⟩,⟨Z2020,(R Z6088 u70 70),Z2020,Z2020⟩,⟨Z2772,(R Z7244 u74 74),Z2772,Z2772⟩,Z3873⟩⟩,⟨⟨⟨Z193,Z4296,Z193,Z193⟩,⟨(R u26 Z1425 26),Z5273,(R u26 Z1425 26),(R u26 Z1425 26)⟩,⟨(R u107 Z2228 107),Z6796,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u124 (R u107 Z3033 107) 124),Z7623,(R u124 (R u107 Z3033 107) 124),(R u124 (R u107 Z3033 107) 124)⟩⟩,⟨⟨(R Z591 u16 16),Z4676,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R (R Z1650 u16 16) u64 64),Z5484,(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u109 (R u78 Z2362 78) 109),(R (R Z6913 u70 70) u74 74),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨Z3359,(R Z7736 u30 30),Z3359,Z3359⟩⟩,⟨⟨Z960,(R Z4853 u8 8),Z960,Z960⟩,⟨Z1876,(R Z5767 u127 127),Z1876,Z1876⟩,⟨(R u113 Z2616 113),(R Z7029 u70 70),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3675,(R Z7848 u64 64),Z3675,Z3675⟩⟩,⟨⟨(R (R u87 Z1198 87) u88 88),(R Z5001 u127 127),(R (R u87 Z1198 87) u88 88),(R (R u87 Z1198 87) u88 88)⟩,⟨Z2049,Z6410,Z2049,Z2049⟩,⟨Z2804,(R Z7287 u74 74),Z2804,Z2804⟩,Z3930⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30797 ok30797)
