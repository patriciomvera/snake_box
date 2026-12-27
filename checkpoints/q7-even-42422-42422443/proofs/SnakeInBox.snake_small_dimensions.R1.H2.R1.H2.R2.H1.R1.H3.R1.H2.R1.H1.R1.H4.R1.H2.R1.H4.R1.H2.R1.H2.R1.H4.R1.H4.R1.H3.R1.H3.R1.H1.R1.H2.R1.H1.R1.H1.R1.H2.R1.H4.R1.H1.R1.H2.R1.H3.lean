import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1
import Mathlib
namespace Q7.Orbit112466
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
def fstPort (b : Bool) : Nat := if b then 0 else 52
def sndPort (b : Bool) : Nat := if b then 3 else 56
def common (b : Bool) : List Nat := if b then [1,2] else [48,60]
def exclL (b : Bool) : List Nat := if b then [4,8,16,32] else [20,36,53,54]
def exclR (b : Bool) : List Nat := if b then [7,11,19,35] else [24,40,57,58]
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
    (degree : ∀ p ∈ [0,3,52,56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit112466
namespace Q7.Orbit112466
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

end Q7.Orbit112466
namespace Cert112466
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
end Cert112466
namespace Cert112466
open Q7.Orbit112466
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,3,52,56]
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
  if b then [13,14,21,22,25,26,28,31,37,38,41,42,44,47,49,50,55,59,61,62]
  else [5,6,9,10,12,15,17,18,23,27,29,30,33,34,39,43,45,46,51,63]
def which (s t x : Nat) := if x = 1 ∨ x = 48 then s else t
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
end Cert112466
namespace Q7.Orbit112466
open Cert112466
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
end Q7.Orbit112466
namespace Q7.Orbit112466
open Cert112466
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
end Q7.Orbit112466
namespace Q7.Orbit112466
open Cert112466
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 3 52 56 = [1,1,2,4,6,6] := by decide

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
end Q7.Orbit112466
namespace Q7.Orbit112466
open Cert112466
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,3,52,56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit112466
open Q7.Orbit112466 Cert112466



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
private def s33788 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3514795) (lf 90117) (lf 90117)) (node (lf 88859811084653856798556166) (lf 95661135872028) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 44535388872717) (lf 8486430117691059191866) (lf 44535388872717) (lf 44535388872717)) (node (lf 811051) (lf 7969714097152671875092) (lf 811051) (lf 811051))) (node (node (lf 1253521) (lf 126450682527749) (lf 1253521) (lf 1253521)) (node (lf 97318524510351) (lf 1117015860944044060) (lf 97318524510351) (lf 97318524510351)) (node (lf 62128917192721) (lf 9298276023513268551766) (lf 62128917192721) (lf 62128917192721)) (node (lf 137455463973042) (lf 103364159832086) (lf 137455463973042) (lf 137455463973042))) (node (node (lf 11879456909) (lf 1116991672560844852) (lf 11879456909) (lf 11879456909)) (node (lf 31339772813353) (lf 138546787516460) (lf 31339772813353) (lf 31339772813353)) (node (lf 9076798002144061571270) (lf 13959454800) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3227907) (lf 999902482107170848) (lf 3227907) (lf 3227907))) (node (node (lf 221195) (lf 963883578881130574) (lf 221195) (lf 221195)) (node (lf 1613893) (lf 7896125296833490157620) (lf 1613893) (lf 1613893)) (node (lf 123709890961617) (lf 122060555780108) (lf 123709890961617) (lf 123709890961617)) (node (lf 3473717) (lf 118759604551736) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1597573) (lf 3375473) (lf 1597573) (lf 1597573)) (node (lf 3825606697) (lf 1008905279020367900) (lf 3825606697) (lf 3825606697)) (node (lf 130306155323533) (lf 9298194943326812946490) (lf 130306155323533) (lf 130306155323533)) (node (lf 7584194637) (lf 7674692292762348781588) (lf 7584194637) (lf 7584194637))) (node (node (lf 10403045515) (lf 102263507337260) (lf 10403045515) (lf 10403045515)) (node (lf 11215841098488869093392) (lf 918829986595848236) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1008921229322158224) (lf 9372081023002843512934) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 16712130791) (lf 7674566195271317061658) (lf 16712130791) (lf 16712130791))) (node (node (lf 12013756563) (lf 7516635141) (lf 12013756563) (lf 12013756563)) (node (lf 16711622809) (lf 95665028251694) (lf 16711622809) (lf 16711622809)) (node (lf 15101272279) (lf 7674512144379207122956) (lf 15101272279) (lf 15101272279)) (node (lf 3260685) (lf 1044957170078908448) (lf 3260685) (lf 3260685))) (node (node (lf 33537319477261) (lf 1117010363385823237) (lf 33537319477261) (lf 33537319477261)) (node (lf 56630687948871) (lf 1135006070466281524) (lf 56630687948871) (lf 56630687948871)) (node (lf 15839592644) (lf 6936669404126758780942) (lf 15839592644) (lf 15839592644)) (node (lf 3522875) (lf 114362363281476) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1220741) (lf 3187075) (lf 1220741) (lf 1220741)) (node (lf 3020251171) (lf 918836583665713180) (lf 3020251171) (lf 3020251171)) (node (lf 12322920481182758518798) (lf 9371909871923351961676) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 8523735119) (lf 6493947550754970746902) (lf 8523735119) (lf 8523735119))) (node (node (lf 918813498284261508) (lf 139646903238700) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 12550824083) (lf 113254932594732) (lf 12550824083) (lf 12550824083)) (node (lf 14832787605) (lf 138003608666132) (lf 14832787605) (lf 14832787605)) (node (lf 136904835801273) (lf 101165404979226) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 5838921751) (lf 927843786880041018) (lf 5838921751) (lf 5838921751)) (node (lf 1548349) (lf 8265069182209072152622) (lf 1548349) (lf 1548349)) (node (lf 9150593986187843141784) (lf 6493974566855176880140) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 3473693) (lf 6789194543922755797030) (lf 3473693) (lf 3473693))) (node (node (lf 2214830097) (lf 126452763590758) (lf 2214830097) (lf 2214830097)) (node (lf 5973286983) (lf 1008919572671742006) (lf 5973286983) (lf 5973286983)) (node (lf 128108608413863) (lf 96766553096206) (lf 128108608413863) (lf 128108608413863)) (node (lf 3457357) (lf 14899937368) (lf 3457357) (lf 3457357)))) (node (node (node (lf 335877) (lf 9060139013) (lf 335877) (lf 335877)) (node (lf 33538124849165) (lf 1144026463994478620) (lf 33538124849165) (lf 33538124849165)) (node (lf 8781650092566125297862) (lf 9371954909019137376334) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 958563) (lf 6936714444521079078934) (lf 958563) (lf 958563))) (node (node (lf 1187857) (lf 1135002772535476270) (lf 1187857) (lf 1187857)) (node (lf 99517816152213) (lf 963882476215304236) (lf 99517816152213) (lf 99517816152213)) (node (lf 12618104419557713690646) (lf 138003608764448) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 139105000063196) (lf 6789140497428692369440) (lf 139105000063196) (lf 139105000063196))) (node (node (lf 5973155865) (lf 1144016568994218042) (lf 5973155865) (lf 5973155865)) (node (lf 2089147) (lf 1144009971320356910) (lf 2089147) (lf 2089147)) (node (lf 123160269340878) (lf 96766418878476) (lf 123160269340878) (lf 123160269340878)) (node (lf 3391789) (lf 6936804530807277813808) (lf 3391789) (lf 3391789))) (node (node (lf 801734203301724323) (lf 1144052852273938437) (lf 801734203301724323) (lf 801734203301724323)) (node (lf 15638077641) (lf 136347495825462) (lf 15638077641) (lf 15638077641)) (node (lf 16712016103) (lf 5682272796012252938260) (lf 16712016103) (lf 16712016103)) (lf 3211609)))) (node (node (node (node (lf 155655) (lf 3457383) (lf 155655) (lf 155655)) (node (lf 8486285992611741450374) (lf 963865983540641820) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 12249124497688531386380) (lf 8265105217603160948794) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 2056429) (lf 6493992585651732906004) (lf 2056429) (lf 2056429))) (node (node (lf 1646745) (lf 138547391594524) (lf 1646745) (lf 1646745)) (node (lf 16040468655) (lf 1117019159478976540) (lf 16040468655) (lf 16040468655)) (node (lf 101553901350691461298454544) (lf 9150621011627589025888) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 2023543) (lf 990906277297782806) (lf 2023543) (lf 2023543))) (node (node (lf 14027202705) (lf 1144013269854748677) (lf 14027202705) (lf 14027202705)) (node (lf 66524279136281) (lf 1144052852273938476) (lf 66524279136281) (lf 66524279136281)) (node (lf 9076798002144061472918) (lf 2056414) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3416479) (lf 999906880153747488) (lf 3416479) (lf 3416479))) (node (node (lf 12483518610) (lf 113257214492677) (lf 12483518610) (lf 12483518610)) (node (lf 13758931139) (lf 927840486801653812) (lf 13758931139) (lf 13758931139)) (node (lf 1013431976714764496) (lf 5534689832924518449166) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3473719) (lf 999906882032795708) (lf 3473719) (lf 3473719)))) (node (node (node (lf 1204363) (lf 3482023) (lf 1204363) (lf 1204363)) (node (lf 11879653543) (lf 1135006070465789980) (lf 11879653543) (lf 11879653543)) (node (lf 8707854109071898132676) (lf 1144016568390123578) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7315497005) (lf 990899680093700116) (lf 7315497005) (lf 7315497005))) (node (node (lf 13624369291) (lf 113258623778860) (lf 13624369291) (lf 13624369291)) (node (lf 11879702697) (lf 1116988373152940076) (lf 11879702697) (lf 11879702697)) (node (lf 5839151171) (lf 9372081032898448162936) (lf 5839151171) (lf 5839151171)) (node (lf 16577781975) (lf 87971265249306) (lf 16577781975) (lf 16577781975))) (node (node (lf 83417800140907063963435012) (lf 136347495350277) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1414163272303001626) (lf 7527109347266800336942) (lf 1414163272303001626) (lf 1414163272303001626)) (node (lf 123709622509769) (lf 5682272791614206427148) (lf 123709622509769) (lf 123709622509769)) (node (lf 3178773) (lf 91270471270436) (lf 3178773) (lf 3178773))) (node (node (lf 10478020867438799962124) (lf 1135024762163740679) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 98531217821735768226848774) (lf 9372080995515052818484) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 15839297700) (lf 6493974567954688507918) (lf 15839297700) (lf 15839297700)) (node (lf 3195205) (lf 127556503011396) (lf 3195205) (lf 3195205)))) (node (node (node (lf 188423) (lf 3416479) (lf 188423) (lf 188423)) (node (lf 3959808043) (lf 1035930175722176540) (lf 3959808043) (lf 3959808043)) (node (lf 114912858300559) (lf 9371981929517390020684) (lf 114912858300559) (lf 114912858300559)) (node (lf 16040911055) (lf 999883789738131478) (lf 16040911055) (lf 16040911055))) (node (node (lf 3154255887) (lf 918829986595848197) (lf 3154255887) (lf 3154255887)) (node (lf 33538930286613) (lf 7516635180) (lf 33538930286613) (lf 33538930286613)) (node (lf 14832672917) (lf 1130494776001740822) (lf 14832672917) (lf 14832672917)) (node (lf 1121531562716496056) (lf 999902481704517658) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 117657945956486) (lf 1008908577555300357) (lf 117657945956486) (lf 117657945956486)) (node (lf 33539064438813) (lf 9150548926545760272430) (lf 33539064438813) (lf 33539064438813)) (node (lf 190221015138330) (lf 990879888347234316) (lf 190221015138330) (lf 190221015138330)) (node (lf 3408159) (lf 7674674288259443916838) (lf 3408159) (lf 3408159))) (node (node (lf 10625756950164750401552) (lf 1144040757645852677) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 7047028805) (lf 1035945568885194806) (lf 7047028805) (lf 7047028805)) (node (lf 1071984270166769830) (lf 999902480899211278) (lf 1071984270166769830) (lf 1071984270166769830)) (node (lf 3440975) (lf 15571075176) (lf 3440975) (lf 3440975)))) (node (node (node (lf 335897) (lf 8925839388) (lf 335897) (lf 335897)) (node (lf 1433647) (lf 113257214492700) (lf 1433647) (lf 1433647)) (node (lf 8781650092566125265038) (lf 1144027563506401358) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 974931) (lf 6936723451720333836310) (lf 974931) (lf 974931))) (node (node (lf 5435957263) (lf 837768495663366196) (lf 5435957263) (lf 5435957263)) (node (lf 103915996881045) (lf 1135020364117164076) (lf 103915996881045) (lf 103915996881045)) (node (lf 122610110881991) (lf 936839988602601510) (lf 122610110881991) (lf 122610110881991)) (node (lf 1139548160517701820) (lf 91270202834976) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 14563877015) (lf 963882479369502796) (lf 14563877015) (lf 14563877015)) (node (lf 1548465) (lf 837768490630168628) (lf 1548465) (lf 1548465)) (node (lf 1843297) (lf 999900281741705228) (lf 1843297) (lf 1843297)) (node (lf 3408175) (lf 103365904662576) (lf 3408175) (lf 3408175))) (node (node (lf 12148056227) (lf 3624239132) (lf 12148056227) (lf 12148056227)) (node (lf 630859) (lf 1144050653250650166) (lf 630859) (lf 630859)) (node (lf 136904835915945) (lf 82473304375316) (lf 136904835915945) (lf 136904835915945)) (lf 3342681)))) (node (node (node (node (lf 548875) (lf 3260777) (lf 548875) (lf 548875)) (node (lf 1384489) (lf 1116988373152940060) (lf 1384489) (lf 1384489)) (node (lf 114912724082829) (lf 9298122885732774887482) (lf 114912724082829) (lf 114912724082829)) (node (lf 1958091) (lf 6936768486617095995412) (lf 1958091) (lf 1958091))) (node (node (lf 1006739467) (lf 139646903238684) (lf 1006739467) (lf 1006739467)) (node (lf 11745419407) (lf 138546787516444) (lf 11745419407) (lf 11745419407)) (node (lf 123709085573321) (lf 1144037459111051360) (lf 123709085573321) (lf 123709085573321)) (node (lf 8121147447) (lf 14765178902) (lf 8121147447) (lf 8121147447))) (node (node (lf 1812111379) (lf 112155286749189) (lf 1812111379) (lf 1812111379)) (node (lf 11511308765289750265880) (lf 9150395804158429397038) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 66526426882121) (lf 7674485122781442850828) (lf 66526426882121) (lf 66526426882121)) (node (lf 3178761) (lf 7969930276531855818784) (lf 3178761) (lf 3178761))) (node (node (lf 18143888236565) (lf 1135020364117164037) (lf 18143888236565) (lf 18143888236565)) (node (lf 13758963909) (lf 9298122882434240004148) (lf 13758963909) (lf 13758963909)) (node (lf 1013431976446263456) (lf 999880490666328078) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3227961) (lf 999913479102660668) (lf 3227961) (lf 3227961)))) (node (node (node (lf 1597587) (lf 3424627) (lf 1597587) (lf 1597587)) (node (lf 12416524453) (lf 113254932594716) (lf 12416524453) (lf 12416524453)) (node (lf 8707854107422429315212) (lf 927853680941187148) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1957999) (lf 114359142055956) (lf 1957999) (lf 1957999))) (node (node (lf 42333143965709) (lf 126450682658821) (lf 42333143965709) (lf 42333143965709)) (node (lf 3691421747) (lf 963869282075574316) (lf 3691421747) (lf 3691421747)) (node (lf 1728707) (lf 675618016075104270) (lf 1728707) (lf 1728707)) (node (lf 66527500640313) (lf 7969741122048971030554) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 12147925139) (lf 138547391594550) (lf 12147925139) (lf 12147925139)) (node (lf 12685107379) (lf 8486340039101441851438) (lf 12685107379) (lf 12685107379)) (node (lf 136903762043033) (lf 82472767504396) (lf 136903762043033) (lf 136903762043033)) (node (lf 3293461) (lf 96768029491236) (lf 3293461) (lf 3293461))) (node (node (lf 2214780943) (lf 123154228707424) (lf 2214780943) (lf 2214780943)) (node (lf 7896134315035445444742) (lf 1135009369000722486) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 65427854647335) (lf 87970459942926) (lf 65427854647335) (lf 65427854647335)) (node (lf 3342661) (lf 14765572166) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1237127) (lf 3539325) (lf 1237127) (lf 1237127)) (node (lf 12550758563) (lf 1144016568389681180) (lf 12550758563) (lf 12550758563)) (node (lf 131406606508239) (lf 9298276018015710412876) (lf 131406606508239) (lf 131406606508239)) (node (lf 16040714415) (lf 7231844335302459260950) (lf 16040714415) (lf 16040714415))) (node (node (lf 81605370723237347941498886) (lf 963865983540641797) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 93091568025198314593337380) (lf 918836583665713196) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 120960373522580) (lf 1130491477735243802) (lf 120960373522580) (lf 120960373522580)) (node (lf 2056379) (lf 108861986488346) (lf 2056379) (lf 2056379))) (node (node (lf 2214797335) (lf 102263641997370) (lf 2214797335) (lf 2214797335)) (node (lf 68723570810925) (lf 1008901981559586862) (lf 68723570810925) (lf 68723570810925)) (node (lf 139103322218701) (lf 7305649320498383061004) (lf 139103322218701) (lf 139103322218701)) (node (lf 3211553) (lf 103365233573926) (lf 3211553) (lf 3211553))) (node (node (lf 2617548835) (lf 139646433361925) (lf 2617548835) (lf 2617548835)) (node (lf 13490512069) (lf 1144031961552699446) (lf 13490512069) (lf 13490512069)) (node (lf 66528037642343) (lf 108861181181966) (lf 66528037642343) (lf 66528037642343)) (lf 3211601))) (node (node (node (lf 1187975) (lf 98964972404764) (lf 1187975) (lf 1187975)) (node (lf 25841409253391) (lf 1008923970718318620) (lf 25841409253391) (lf 25841409253391)) (node (lf 62127843434573) (lf 9298167937122211463254) (lf 62127843434573) (lf 62127843434573)) (node (lf 679987) (lf 91269531746326) (lf 679987) (lf 679987))) (node (node (lf 3288604689) (lf 927840488210939956) (lf 3288604689) (lf 3288604689)) (node (lf 846776247694688404) (lf 1144031961552699436) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 135804250415255) (lf 16845766704) (lf 135804250415255) (lf 135804250415255)) (node (lf 25636626550) (lf 96767761055776) (lf 25636626550) (lf 25636626550))) (node (node (lf 12416458905) (lf 1117004865827602437) (lf 12416458905) (lf 12416458905)) (node (lf 1450145) (lf 1144013269854765108) (lf 1450145) (lf 1450145)) (node (lf 193520556769312) (lf 999902480764993548) (lf 193520556769312) (lf 193520556769312)) (node (lf 3522863) (lf 114361021104176) (lf 3522863) (lf 3522863))) (node (node (lf 30239321546787) (lf 117653515894812) (lf 30239321546787) (lf 30239321546787)) (node (lf 13893214411) (lf 8265060181606887161914) (lf 13893214411) (lf 13893214411)) (node (lf 909421) (lf 7674539170375017906196) (lf 909421) (lf 909421)) (lf 3473755)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3457387) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 7046766631) (lf 837768490630152220) (lf 7046766631) (lf 7046766631)) (node (lf 130306155323589) (lf 9298167921729048674362) (lf 130306155323589) (lf 130306155323589)) (node (lf 1663147) (lf 6936804515414115024916) (lf 1663147) (lf 1663147))) (node (node (lf 9597722763) (lf 3624239109) (lf 9597722763) (lf 9597722763)) (node (lf 62125695688745) (lf 1144052852273938460) (lf 62125695688745) (lf 62125695688745)) (node (lf 1008921229322191048) (lf 1117019159479058534) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 7986798679) (lf 6125039693076896153626) (lf 7986798679) (lf 7986798679))) (node (node (lf 14161191059) (lf 117653515976709) (lf 14161191059) (lf 14161191059)) (node (lf 16711622837) (lf 927837185984872494) (lf 16711622837) (lf 16711622837)) (node (lf 12691792317210438467608) (lf 6051198665889813790732) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 3293449) (lf 999917875270189088) (lf 3293449) (lf 3293449))) (node (node (lf 33537051025429) (lf 1008923973201428566) (lf 33537051025429) (lf 33537051025429)) (node (lf 56630151028807) (lf 9298167918430513791028) (lf 56630151028807) (lf 56630151028807)) (node (lf 15906709701) (lf 990874390923231246) (lf 15906709701) (lf 15906709701)) (node (lf 3391803) (lf 1044957171957956668) (lf 3391803) (lf 3391803)))) (node (node (node (lf 172037) (lf 3408249) (lf 172037) (lf 172037)) (node (lf 15637881001) (lf 7516635164) (lf 15637881001) (lf 15637881001)) (node (lf 44535523106831) (lf 8486466156383682871372) (lf 44535523106831) (lf 44535523106831)) (node (lf 7584210991) (lf 14765162516) (lf 7584210991) (lf 7584210991))) (node (node (lf 81000834017446539126980612) (lf 136348368306220) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12550840499) (lf 1135006070465789996) (lf 12550840499) (lf 12550840499)) (node (lf 14832836819) (lf 936826794463068174) (lf 14832836819) (lf 14832836819)) (node (lf 13872496543862660726840) (lf 96767358402586) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 3691192343) (lf 918836587491065914) (lf 3691192343) (lf 3691192343)) (node (lf 12550824107) (lf 9371783754641110941742) (lf 12550824107) (lf 12550824107)) (node (lf 16711885001) (lf 7969687071156861091852) (lf 16711885001) (lf 16711885001)) (node (lf 3277079) (lf 114360215797796) (lf 3277079) (lf 3277079))) (node (node (lf 157232310468622) (lf 1117015861950873696) (lf 157232310468622) (lf 157232310468622)) (node (lf 8486466157489704943750) (lf 112157702848566) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 135805726957799) (lf 7674593210272011567118) (lf 135805726957799) (lf 135805726957799)) (node (lf 3342663) (lf 14765654096) (lf 3342663) (lf 3342663)))) (node (node (node (lf 335879) (lf 3441023) (lf 335879) (lf 335879)) (node (lf 33538124898317) (lf 1035940071326973980) (lf 33538124898317) (lf 33538124898317)) (node (lf 122609439694991) (lf 8486511193479468286030) (lf 122609439694991) (lf 122609439694991)) (node (lf 13577312605488510992464) (lf 990879889018322966) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 927820697673220230) (lf 95666438012974) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 101716973740197) (lf 102262098051116) (lf 101716973740197) (lf 101716973740197)) (node (lf 48934106488855) (lf 138003474497562) (lf 48934106488855) (lf 48934106488855)) (node (lf 208915598835772) (lf 14765211674) (lf 208915598835772) (lf 208915598835772))) (node (node (lf 3825410069) (lf 1135009369000722437) (lf 3825410069) (lf 3825410069)) (node (lf 16980091067) (lf 9150620984139798331438) (lf 16980091067) (lf 16980091067)) (node (lf 140202833862871) (lf 7674593209172499939340) (lf 140202833862871) (lf 140202833862871)) (node (lf 3309861) (lf 122060555993126) (lf 3309861) (lf 3309861))) (node (node (lf 12013838499) (lf 1135043454465704056) (lf 12013838499) (lf 12013838499)) (node (lf 14027399365) (lf 1144037459110920246) (lf 14027399365) (lf 14027399365)) (node (lf 66527500754985) (lf 122060555796494) (lf 66527500754985) (lf 66527500754985)) (lf 3424599))) (node (node (node (lf 1187973) (lf 102263507337244) (lf 1187973) (lf 1187973)) (node (lf 11142328842871013425166) (lf 1135024762163740700) (lf 11142328842871013425166) (lf 11142328842871013425166)) (node (lf 62127843418185) (lf 9371981935014948159574) (lf 62127843418185) (lf 62127843418185)) (node (lf 2023603) (lf 7969822184643240591382) (lf 2023603) (lf 2023603))) (node (node (lf 10805715087) (lf 1035926877187244037) (lf 10805715087) (lf 10805715087)) (node (lf 11437512781245968695334) (lf 1144037459110920236) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 135804653068487) (lf 1130522266342981692) (lf 135804653068487) (lf 135804653068487)) (node (lf 17114718431) (lf 101165807632416) (lf 17114718431) (lf 17114718431))) (node (node (lf 3959660571) (lf 1135019264605519879) (lf 3959660571) (lf 3959660571)) (node (lf 13356277955) (lf 837768494254080052) (lf 13356277955) (lf 13356277955)) (node (lf 123710025212065) (lf 108861046964236) (lf 123710025212065) (lf 123710025212065)) (node (lf 3309873) (lf 127555160834096) (lf 3309873) (lf 3309873))) (node (node (lf 56628003266595) (lf 136347495268380) (lf 56628003266595) (lf 56628003266595)) (node (lf 13893197963) (lf 9298077849736501100602) (lf 13893197963) (lf 13893197963)) (node (lf 909411) (lf 6051252713483388846100) (lf 909411) (lf 909411)) (lf 3375457))))) (node (node (node (node (node (lf 155653) (lf 3359079) (lf 155653) (lf 155653)) (node (lf 88859811120685952419553286) (lf 837765192095219740) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 59928820162573) (lf 927843785336537146) (lf 59928820162573) (lf 59928820162573)) (node (lf 614443) (lf 990879888884105236) (lf 614443) (lf 614443))) (node (node (lf 1384593) (lf 136347495137285) (lf 1384593) (lf 1384593)) (node (lf 11879702695) (lf 1135030259721961500) (lf 11879702695) (lf 11879702695)) (node (lf 101553901350691461298487368) (lf 9372062999808240975958) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 8389599349) (lf 107762206408726) (lf 8389599349) (lf 8389599349))) (node (node (lf 14026940557) (lf 1116991671687872519) (lf 14026940557) (lf 14026940557)) (node (lf 31339772813337) (lf 139646433361964) (lf 31339772813337) (lf 31339772813337)) (node (lf 8191327264458147414166) (lf 16846028880) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3260675) (lf 103364830920736) (lf 3260675) (lf 3260675))) (node (node (lf 483355) (lf 1008919575154917454) (lf 483355) (lf 483355)) (node (lf 11953832472922519257092) (lf 9150503893848021368884) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 123709890961569) (lf 14765096972) (lf 123709890961569) (lf 123709890961569)) (node (lf 3522869) (lf 14765457464) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1138823) (lf 3408241) (lf 1138823) (lf 1138823)) (node (lf 7046832169) (lf 1035926877187244060) (lf 7046832169) (lf 7046832169)) (node (lf 121509793800333) (lf 9371981919621785370682) (lf 121509793800333) (lf 121509793800333)) (node (lf 7584194605) (lf 990895282047123476) (lf 7584194605) (lf 7584194605))) (node (node (lf 11476787339) (lf 102263641554988) (lf 11476787339) (lf 11476787339)) (node (lf 11216124826914795126824) (lf 963865983540641836) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 1008921229187940496) (lf 1135043453861691504) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 16712130775) (lf 7969714100451206758426) (lf 16712130775) (lf 16712130775))) (node (node (lf 14161240211) (lf 8926396470) (lf 14161240211) (lf 14161240211)) (node (lf 1116994424494424216) (lf 1116988373153005614) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 14564384969) (lf 990873291277369356) (lf 14564384969) (lf 14564384969)) (node (lf 3293453) (lf 14899478560) (lf 3293453) (lf 3293453))) (node (node (lf 33537050976269) (lf 1117010364258517078) (lf 33537050976269) (lf 33537050976269)) (node (lf 98530627489893313900199942) (lf 1144013269855240244) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15839592612) (lf 990876589946519566) (lf 15839592612) (lf 15839592612)) (node (lf 3350935) (lf 118760409858116) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1351813) (lf 3219847) (lf 1351813) (lf 1351813)) (node (lf 3959791659) (lf 927843783054671900) (lf 3959791659) (lf 3959791659)) (node (lf 12322920480632667160590) (lf 9150593979034708475980) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 8523735087) (lf 6936669408524805292054) (lf 8523735087) (lf 8523735087))) (node (node (lf 112159649513604) (lf 810743599364210734) (lf 112159649513604) (lf 112159649513604)) (node (lf 837768498751226002) (lf 117653515976748) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 14832836805) (lf 16845537300) (lf 14832836805) (lf 14832836805)) (node (lf 136905708339416) (lf 7674692296060883664922) (lf 136905708339416) (lf 136905708339416))) (node (node (lf 84023517546404981246148614) (lf 963872580610506757) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 33539064504365) (lf 927837188266770478) (lf 33539064504365) (lf 33539064504365)) (node (lf 23220338762) (lf 6936696424625011425292) (lf 23220338762) (lf 23220338762)) (node (lf 3490077) (lf 8560081975002093977638) (lf 3490077) (lf 3490077))) (node (node (lf 6509830173) (lf 1117019159478976517) (lf 6509830173) (lf 6509830173)) (node (lf 7047028807) (lf 113257214492726) (lf 7047028807) (lf 7047028807)) (node (lf 135805189808295) (lf 7305739393590442262542) (lf 135805189808295) (lf 135805189808295)) (node (lf 3539277) (lf 127557845188696) (lf 3539277) (lf 3539277)))) (node (node (node (lf 598021) (lf 9060614149) (lf 598021) (lf 598021)) (node (lf 90673421184014633310388236) (lf 963883575726948380) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 8191291231262545068174) (lf 1035941171509903438) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 958547) (lf 90170020102166) (lf 958547) (lf 958547))) (node (node (lf 1140973581) (lf 1144009971319816197) (lf 1140973581) (lf 1140973581)) (node (lf 103916265447589) (lf 112157702848556) (lf 103916265447589) (lf 103916265447589)) (node (lf 12618104419007622332438) (lf 10738229280) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 139105000063164) (lf 6936714450018637217824) (lf 139105000063164) (lf 139105000063164))) (node (node (lf 10268893333) (lf 927853678659469317) (lf 10268893333) (lf 10268893333)) (node (lf 2089135) (lf 9298276001523035996206) (lf 2089135) (lf 2089135)) (node (lf 139653010940118) (lf 6936804511016068513804) (lf 139653010940118) (lf 139653010940118)) (node (lf 3457325) (lf 8560118009296671146032) (lf 3457325) (lf 3457325))) (node (node (lf 1351717) (lf 1144052852743716988) (lf 1351717) (lf 1351717)) (node (lf 15638143177) (lf 138546787516470) (lf 15638143177) (lf 15638143177)) (node (lf 15638257865) (lf 5903633724897170210836) (lf 15638257865) (lf 15638257865)) (lf 3227993)))) (node (node (node (node (lf 548871) (lf 3506535) (lf 548871) (lf 548871)) (node (lf 1035920284480454790) (lf 1008901980485435420) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 12249124496039062568972) (lf 8486466146488078221370) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 1941707) (lf 90169885884436) (lf 1941707) (lf 1941707))) (node (node (lf 1646761) (lf 138546786828295) (lf 1646761) (lf 1646761)) (node (lf 131403519221903) (lf 1135033558256893980) (lf 131403519221903) (lf 131403519221903)) (node (lf 101553901350691461164236816) (lf 9371981940512506298464) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 8523817079) (lf 114359276273686) (lf 8523817079) (lf 8523817079))) (node (node (lf 7674638256168252850316) (lf 1144013270325116980) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 66524279119913) (lf 6862999539014284247086) (lf 66524279119913) (lf 66524279119913)) (node (lf 9076798001593970114710) (lf 15570108515) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3514795) (lf 107762877497376) (lf 3514795) (lf 3514795))) (node (node (lf 12483518602) (lf 113258624057422) (lf 12483518602) (lf 12483518602)) (node (lf 13758931139) (lf 9298086853637220974644) (lf 13758931139) (lf 13758931139)) (node (lf 8302034753247350751392) (lf 5682263785514463297550) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3522871) (lf 107764756545596) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1335435) (lf 3539313) (lf 1335435) (lf 1335435)) (node (lf 12416524455) (lf 1144013269854748700) (lf 12416524455) (lf 12416524455)) (node (lf 8117504253868195217548) (lf 9298276008120105762874) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 2072813) (lf 999906879348441108) (lf 2072813) (lf 2072813))) (node (node (lf 7453250302387237781643) (lf 117653515894789) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 11879702673) (lf 98959670804524) (lf 11879702673) (lf 11879702673)) (node (lf 680003) (lf 1130506869958737932) (lf 680003) (lf 680003)) (node (lf 2039929) (lf 999889287564787738) (lf 2039929) (lf 2039929))) (node (node (lf 10182728842672787832836) (lf 136348368306230) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 1414163272302936090) (lf 7600896323561772761134) (lf 1414163272302936090) (lf 1414163272302936090)) (node (lf 136904298930391) (lf 5903633720499123699724) (lf 136904298930391) (lf 136904298930391)) (node (lf 3195157) (lf 6789194542823244169252) (lf 3195157) (lf 3195157))) (node (node (lf 10478020865789331144716) (lf 1144031961552699397) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 127008023060679) (lf 918836583665713206) (lf 127008023060679) (lf 127008023060679)) (node (lf 1892455) (lf 7674566188674247294990) (lf 1892455) (lf 1892455)) (node (lf 3227973) (lf 114362497499206) (lf 3227973) (lf 3227973)))) (node (node (node (lf 319495) (lf 3441021) (lf 319495) (lf 319495)) (node (lf 3154468875) (lf 102262098051100) (lf 3154468875) (lf 3154468875)) (node (lf 122609573945543) (lf 1117004865827897420) (lf 122609573945543) (lf 122609573945543)) (node (lf 16040911023) (lf 84672461881366) (lf 16040911023) (lf 16040911023))) (node (node (lf 5301739535) (lf 918829990421299246) (lf 5301739535) (lf 5301739535)) (node (lf 31339638464533) (lf 136347495350316) (lf 31339638464533) (lf 31339638464533)) (node (lf 120960776290500) (lf 882787996981035030) (lf 120960776290500) (lf 120960776290500)) (node (lf 136904768684216) (lf 103364428267546) (lf 136904768684216) (lf 136904768684216))) (node (node (lf 117657878806662) (lf 1008908580038639674) (lf 117657878806662) (lf 117657878806662)) (node (lf 68723570860077) (lf 9298122879135705120814) (lf 68723570860077) (lf 68723570860077)) (node (lf 190221015138330) (lf 999887087601975308) (lf 190221015138330) (lf 190221015138330)) (node (lf 3490079) (lf 8560118003799113007142) (lf 3490079) (lf 3490079))) (node (node (lf 15100813465) (lf 138546787516421) (lf 15100813465) (lf 15100813465)) (node (lf 5973352521) (lf 117655261069366) (lf 5973352521) (lf 5973352521)) (node (lf 1108013067185733798) (lf 103363622961166) (lf 1108013067185733798) (lf 1108013067185733798)) (lf 3457359))) (node (node (node (lf 598041) (lf 9060057116) (lf 598041) (lf 598041)) (node (lf 26941189349415) (lf 1117005965339246620) (lf 26941189349415) (lf 26941189349415)) (node (lf 8781650092016033906830) (lf 9298276019115222040654) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 974899) (lf 7305658333195195957270) (lf 974899) (lf 974899))) (node (node (lf 2214731789) (lf 918833285130780677) (lf 2214731789) (lf 2214731789)) (node (lf 846777897163571364) (lf 117655261069356) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 135804653084887) (lf 16845684774) (lf 135804653084887) (lf 135804653084887)) (node (lf 2089087) (lf 7674638256163890004000) (lf 2089087) (lf 2089087))) (node (node (lf 10805780629) (lf 1035940071326973957) (lf 10805780629) (lf 10805780629)) (node (lf 1548449) (lf 98963563135028) (lf 1548449) (lf 1548449)) (node (lf 53332287299617) (lf 101164465455116) (lf 53332287299617) (lf 53332287299617)) (node (lf 3440943) (lf 7674728336952530599984) (lf 3440943) (lf 3440943))) (node (node (lf 12148088997) (lf 102258474057756) (lf 12148088997) (lf 12148088997)) (node (lf 647243) (lf 1144052852273938486) (lf 647243) (lf 647243)) (node (lf 16712016073) (lf 5903651739295679725588) (lf 16712016073) (lf 16712016073)) (lf 3359067)))) (node (node (node (node (lf 286739) (lf 3309929) (lf 286739) (lf 286739)) (node (lf 2751782949) (lf 1135002771930857500) (lf 2751782949) (lf 2751782949)) (node (lf 112713566560397) (lf 8486511182484352008250) (lf 112713566560397) (lf 112713566560397)) (node (lf 1958059) (lf 7674638249566820237332) (lf 1958059) (lf 1958059))) (node (node (lf 1812045835) (lf 139646432673799) (lf 1812045835) (lf 1812045835)) (node (lf 8781442908838841073806) (lf 139646433361948) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 123709085573265) (lf 9298276029010826690656) (lf 123709085573265) (lf 123709085573265)) (node (lf 8523800679) (lf 1044957169407819798) (lf 8523800679) (lf 8523800679))) (node (node (lf 10134659219) (lf 112159112134710) (lf 10134659219) (lf 10134659219)) (node (lf 11511308765289616048152) (lf 9297969756748374245422) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 66526426882073) (lf 78074720927756) (lf 66526426882073) (lf 66526426882073)) (node (lf 3211529) (lf 990906277968871456) (lf 3211529) (lf 3211529))) (node (node (lf 18143888236557) (lf 1135020364721520718) (lf 18143888236557) (lf 18143888236557)) (node (lf 1679557) (lf 9371909858729212428340) (lf 1679557) (lf 1679557)) (node (lf 1013430876934635680) (lf 81373390077966) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3277113) (lf 114361826410556) (lf 3277113) (lf 3277113)))) (node (node (node (lf 1597603) (lf 3506547) (lf 1597603) (lf 1597603)) (node (lf 15637749925) (lf 117653515976732) (lf 15637749925) (lf 15637749925)) (node (lf 8707854109071898083468) (lf 9298086866831360507980) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7584211047) (lf 999917874464882708) (lf 7584211047) (lf 7584211047))) (node (node (lf 42334217805837) (lf 126452763508780) (lf 42334217805837) (lf 42334217805837)) (node (lf 3959857203) (lf 1008905279020367916) (lf 3959857203) (lf 3959857203)) (node (lf 1728659) (lf 1130485979371716622) (lf 1728659) (lf 1728659)) (node (lf 13872496543863466164312) (lf 91269800181786) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 12147957909) (lf 139646432886789) (lf 12147957909) (lf 12147957909)) (node (lf 12685107371) (lf 837765195719196718) (lf 12685107371) (lf 12685107371)) (node (lf 15101272265) (lf 5903651734897633214476) (lf 15101272265) (lf 15101272265)) (node (lf 3326229) (lf 101166076067876) (lf 3326229) (lf 3326229))) (node (node (lf 1812127759) (lf 1117015860944044037) (lf 1812127759) (lf 1812127759)) (node (lf 8486430125394151096454) (lf 1144016568389681206) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 108203214782563847118798918) (lf 7674584203072756809742) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3162439) (lf 14899789894) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1368199) (lf 3359103) (lf 1368199) (lf 1368199)) (node (lf 12550758539) (lf 927853678659469340) (lf 12550758539) (lf 12550758539)) (node (lf 122609573945487) (lf 9372062994310682837068) (lf 122609573945487) (lf 122609573945487)) (node (lf 1144045712428351662) (lf 7305631311597431685142) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 113811198713999) (lf 963865986695086126) (lf 113811198713999) (lf 113811198713999)) (node (lf 93091568007182266614972436) (lf 927843783054671916) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 120960776175764) (lf 1130506870898262042) (lf 120960776175764) (lf 120960776175764)) (node (lf 2072701) (lf 114359544709146) (lf 2072701) (lf 2072701))) (node (node (lf 3825410071) (lf 1116994970222804997) (lf 3825410071) (lf 3825410071)) (node (lf 68723570810909) (lf 9150593962542034059310) (lf 68723570810909) (lf 68723570810909)) (node (lf 16980353229) (lf 7674584201973245181964) (lf 16980353229) (lf 16980353229)) (node (lf 3244321) (lf 108862791794726) (lf 3244321) (lf 3244321))) (node (node (lf 2886000675) (lf 139646903238768) (lf 2886000675) (lf 2886000675)) (node (lf 14027399367) (lf 123152819290166) (lf 14027399367) (lf 14027399367)) (node (lf 62129454243913) (lf 114358739402766) (lf 62129454243913) (lf 62129454243913)) (lf 3244369))) (node (node (node (lf 1253511) (lf 98965106622492) (lf 1253511) (lf 1253511)) (node (lf 11142049619144025096206) (lf 1035945568885194780) (lf 11142049619144025096206) (lf 11142049619144025096206)) (node (lf 44535523155985) (lf 9371954913417183887446) (lf 44535523155985) (lf 44535523155985)) (node (lf 13651122103079349665842) (lf 8560081966206000955414) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 5436088337) (lf 963869282075574277) (lf 5436088337) (lf 5436088337)) (node (lf 846777897163456660) (lf 123152819290156) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 122609976631495) (lf 1130506872911527992) (lf 122609976631495) (lf 122609976631495)) (node (lf 25636626542) (lf 6936804522011184791584) (lf 25636626542) (lf 25636626542))) (node (node (lf 14563942553) (lf 1117004866700378188) (lf 14563942553) (lf 14563942553)) (node (lf 12416589985) (lf 7527109350565335220276) (lf 12416589985) (lf 12416589985)) (node (lf 193520556703776) (lf 103363488743436) (lf 193520556703776) (lf 193520556703776)) (node (lf 3211569) (lf 118759067680816) (lf 3211569) (lf 3211569))) (node (node (lf 30239724216359) (lf 123151745122332) (lf 30239724216359) (lf 30239724216359)) (node (lf 13758980291) (lf 8486421110491804434490) (lf 13758980291) (lf 13758980291)) (node (lf 893027) (lf 990876590349172756) (lf 893027) (lf 893027)) (lf 3490139)))) (node (node (node (node (lf 1138821) (lf 3506539) (lf 1138821) (lf 1138821)) (node (lf 3288670245) (lf 918833285130780700) (lf 3288670245) (lf 3288670245)) (node (lf 114912724033677) (lf 9371954898024021098554) (lf 114912724033677) (lf 114912724033677)) (node (lf 1126030764565676202) (lf 7969822183543728963604) (lf 1126030764565676202) (lf 1126030764565676202))) (node (node (lf 10403029131) (lf 8925921324) (lf 10403029131) (lf 10403029131)) (node (lf 62125695688721) (lf 810743593928343596) (lf 62125695688721) (lf 62125695688721)) (node (lf 8265082710607389065360) (lf 1135033558256975974) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 7986798647) (lf 6493974574551758274586) (lf 7986798647) (lf 7986798647))) (node (node (lf 10403111059) (lf 117656670355510) (lf 10403111059) (lf 10403111059)) (node (lf 136901614280873) (lf 963865983540707374) (lf 136901614280873) (lf 136901614280873)) (node (lf 12691900403601495359512) (lf 6789068428839538032652) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 3326217) (lf 118757993938976) (lf 3326217) (lf 3326217))) (node (node (lf 33537051025421) (lf 1035945568885194757) (lf 33537051025421) (lf 33537051025421)) (node (lf 56630687899719) (lf 9371954894725486215220) (lf 56630687899719) (lf 56630687899719)) (node (lf 15906709669) (lf 999881590177972238) (lf 15906709669) (lf 15906709669)) (node (lf 3440955) (lf 14899707964) (lf 3440955) (lf 3440955)))) (node (node (node (lf 303109) (lf 3424633) (lf 303109) (lf 303109)) (node (lf 8560118009301034123428) (lf 136347495350300) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 12322920481182758551622) (lf 963882477960216652) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 8523735143) (lf 1044957169273602068) (lf 8523735143) (lf 8523735143))) (node (node (lf 81000834017453136196747268) (lf 138546786959365) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 12148170915) (lf 1144013269854748716) (lf 12148170915) (lf 12148170915)) (node (lf 14564352197) (lf 138003608616974) (lf 14564352197) (lf 14564352197)) (node (lf 136905775456473) (lf 6936804518712649908250) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 5838675991) (lf 918836583665713159) (lf 5838675991) (lf 5838675991)) (node (lf 12550824091) (lf 7896125293534955274286) (lf 12550824091) (lf 12550824091)) (node (lf 16711884953) (lf 990876589812301836) (lf 16711884953) (lf 16711884953)) (node (lf 3293463) (lf 118758262374436) (lf 3293463) (lf 3293463))) (node (node (lf 157231907782670) (lf 1135030260326170720) (lf 157231907782670) (lf 157231907782670)) (node (lf 1646665) (lf 1117004865827602486) (lf 1646665) (lf 1646665)) (node (lf 131407277777095) (lf 91268994875406) (lf 131407277777095) (lf 131407277777095)) (node (lf 3375437) (lf 14899871824) (lf 3375437) (lf 3375437)))) (node (node (node (lf 598023) (lf 3473791) (lf 598023) (lf 598023)) (node (lf 33538393350181) (lf 112157702848540) (lf 33538393350181) (lf 33538393350181)) (node (lf 131406606491847) (lf 1008919573745631310) (lf 131406606491847) (lf 131406606491847)) (node (lf 13577312605488510992432) (lf 999887088273063958) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 7600842263877932630150) (lf 1116988373152940037) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 101716973740181) (lf 1116994970222805036) (lf 101716973740181) (lf 101716973740181)) (node (lf 47834326425623) (lf 138003608715290) (lf 47834326425623) (lf 47834326425623)) (node (lf 208915598770236) (lf 1044957169676255258) (lf 208915598770236) (lf 208915598770236))) (node (node (lf 5972893717) (lf 1135009369605242938) (lf 5972893717) (lf 5972893717)) (node (lf 16980091061) (lf 9298194936729743179822) (lf 16980091061) (lf 16980091061)) (node (lf 140202833862863) (lf 7969741114352389636108) (lf 140202833862863) (lf 140202833862863)) (node (lf 3162407) (lf 14765309990) (lf 3162407) (lf 3162407))) (node (node (lf 11476983971) (lf 1135043453861691399) (lf 11476983971) (lf 11476983971)) (node (lf 14564270277) (lf 126451354222646) (lf 14564270277) (lf 14564270277)) (node (lf 66528037642281) (lf 14765113358) (lf 66528037642281) (lf 66528037642281)) (lf 3473751))) (node (node (node (lf 1253509) (lf 102258473926663) (lf 1253509) (lf 1253509)) (node (lf 11142328842320922066958) (lf 1144031961552699420) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 62128917192781) (lf 1117010363386036310) (lf 62128917192781) (lf 62128917192781)) (node (lf 2056403) (lf 999900282412793878) (lf 2056403) (lf 2056403))) (node (node (lf 11879456911) (lf 1035926879268028468) (lf 11879456911) (lf 11879456911)) (node (lf 11437512781245968695318) (lf 126451354222636) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 122609976533143) (lf 16845865020) (lf 122609976533143) (lf 122609976533143)) (node (lf 1148555360443678942) (lf 7674692299359418548256) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 237595) (lf 1144026463994478597) (lf 237595) (lf 237595)) (node (lf 13624729795) (lf 9150422829054728552500) (lf 13624729795) (lf 13624729795)) (node (lf 123710025179345) (lf 114358605185036) (lf 123710025179345) (lf 123710025179345)) (node (lf 3375413) (lf 103366441533496) (lf 3375413) (lf 3375413))) (node (node (lf 56628540137507) (lf 138546786959388) (lf 56628540137507) (lf 56628540137507)) (node (lf 927853687049044106) (lf 9371864826031473524794) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 909387) (lf 6789122476433113088020) (lf 909387) (lf 909387)) (lf 3408225))))) (node (node (node (node (node (lf 548869) (lf 3408231) (lf 548869) (lf 548869)) (node (lf 127005338427555) (lf 918829986595848220) (lf 127005338427555) (lf 127005338427555)) (node (lf 59928551661581) (lf 9150512904345811009594) (lf 59928551661581) (lf 59928551661581)) (node (lf 13355938164704931299370) (lf 999887088138846228) (lf 13355938164704931299370) (lf 13355938164704931299370))) (node (node (lf 1646737) (lf 136347495137287) (lf 1646737) (lf 1646737)) (node (lf 97318524477583) (lf 1144037459110920220) (lf 97318524477583) (lf 97318524477583)) (node (lf 101553310987325458780586000) (lf 9372081014206750490710) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 8121131061) (lf 990900779739562006) (lf 8121131061) (lf 8121131061))) (node (node (lf 11879587985) (lf 1135006070465789957) (lf 11879587985) (lf 11879587985)) (node (lf 66524279136309) (lf 1135043453861691436) (lf 66524279136309) (lf 66524279136309)) (node (lf 9076798002144061571222) (lf 16846094424) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3293443) (lf 7674728328156437577760) (lf 3293443) (lf 3293443))) (node (node (lf 102264984453258) (lf 1035941170838618117) (lf 102264984453258) (lf 102264984453258)) (node (lf 1459205866317692932) (lf 9298077846437966217268) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 123709890896033) (lf 14899314700) (lf 123709890896033) (lf 123709890896033)) (node (lf 3408183) (lf 14899675192) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1204359) (lf 3441009) (lf 1204359) (lf 1204359)) (node (lf 7046897705) (lf 98963563118620) (lf 7046897705) (lf 7046897705)) (node (lf 130305886822541) (lf 1116994970223247418) (lf 130305886822541) (lf 130305886822541)) (node (lf 8389501005) (lf 999902481301864468) (lf 8389501005) (lf 8389501005))) (node (node (lf 13624270987) (lf 112155286667269) (lf 13624270987) (lf 13624270987)) (node (lf 11216124826914795094032) (lf 1008901980485435436) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 1728595) (lf 1144050653250650224) (lf 1728595) (lf 1728595)) (node (lf 17114783975) (lf 990879889286758426) (lf 17114783975) (lf 17114783975))) (node (node (lf 7748434236364146507923) (lf 7516635143) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1531963) (lf 1135002771930923054) (lf 1531963) (lf 1531963)) (node (lf 16711885015) (lf 999880490532110348) (lf 16711885015) (lf 16711885015)) (node (lf 3326221) (lf 127554087092256) (lf 3326221) (lf 3326221))) (node (node (lf 10477894764999764770828) (lf 1135024762163740677) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 98531217785703672605851654) (lf 9298276004821570879540) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 129757942939812) (lf 999883789201260558) (lf 129757942939812) (lf 129757942939812)) (node (lf 3547567) (lf 14765555780) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1613957) (lf 3375485) (lf 1613957) (lf 1613957)) (node (lf 3020251147) (lf 963872580610506780) (lf 3020251147) (lf 3020251147)) (node (lf 114912858300615) (lf 1035940071998275660) (lf 114912858300615) (lf 114912858300615)) (node (lf 7449731119) (lf 7969687076654419230742) (lf 7449731119) (lf 7449731119))) (node (node (lf 112159850864772) (lf 95666437537838) (lf 112159850864772) (lf 112159850864772)) (node (lf 1482805) (lf 123151745204268) (lf 1482805) (lf 1482805)) (node (lf 14832836757) (lf 1130488178931875862) (lf 14832836757) (lf 14832836757)) (node (lf 136905708339384) (lf 7969840201240773361690) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 83573018345606) (lf 963872583764852794) (lf 83573018345606) (lf 83573018345606)) (node (lf 33539064504349) (lf 9298086850338686091310) (lf 33539064504349) (lf 33539064504349)) (node (lf 23220338714) (lf 7674566187574735667212) (lf 23220338714) (lf 23220338714)) (node (lf 3522845) (lf 96768163708966) (lf 3522845) (lf 3522845))) (node (node (lf 6509830169) (lf 1135033558256893957) (lf 6509830169) (lf 6509830169)) (node (lf 5436416069) (lf 1117005965339246646) (lf 5436416069) (lf 5436416069)) (node (lf 1108016365787996358) (lf 999900281875922958) (lf 1108016365787996358) (lf 1108016365787996358)) (node (lf 3359055) (lf 1818844) (lf 3359055) (lf 3359055)))) (node (node (node (lf 335889) (lf 136348368306183) (lf 335889) (lf 335889)) (node (lf 90673421238059478307651596) (lf 1008919572671741980) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 8781587041621250719886) (lf 9298194954321929224270) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 958515) (lf 6494001593950499291158) (lf 958515) (lf 958515))) (node (node (lf 2214731791) (lf 1144009971790233646) (lf 2214731791) (lf 2214731791)) (node (lf 103916265447573) (lf 1135019264605519916) (lf 103916265447573) (lf 103916265447573)) (node (lf 122610110882003) (lf 16845635616) (lf 122610110882003) (lf 122610110882003)) (node (lf 139104999932092) (lf 90170691190816) (lf 139104999932092) (lf 139104999932092))) (node (node (lf 10805780631) (lf 927853682350473292) (lf 10805780631) (lf 10805780631)) (node (lf 17047175342) (lf 9372062977818008420398) (lf 17047175342) (lf 17047175342)) (node (lf 139653010940110) (lf 7674674273965792755724) (lf 139653010940110) (lf 139653010940110)) (node (lf 3522861) (lf 101166881374256) (lf 3522861) (lf 3522861))) (node (node (lf 29140078338083) (lf 95660598984732) (lf 29140078338083) (lf 29140078338083)) (node (lf 1663051) (lf 139646433361974) (lf 1663051) (lf 1663051)) (node (lf 15638257833) (lf 6789077440436839301140) (lf 15638257833) (lf 15638257833)) (lf 3277145)))) (node (node (node (node (lf 155659) (lf 3539303) (lf 155659) (lf 155659)) (node (lf 1035923583082487942) (lf 1035923578652311580) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 114912724082885) (lf 963872582355566650) (lf 114912724082885) (lf 114912724082885)) (node (lf 1941675) (lf 91269397528596) (lf 1941675) (lf 1941675))) (node (node (lf 7379454317793767374980) (lf 138547525812252) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 96218744414351) (lf 1144040757645852700) (lf 96218744414351) (lf 96218744414351)) (node (lf 123709085573325) (lf 1117015860944175200) (lf 123709085573325) (lf 123709085573325)) (node (lf 8121147495) (lf 118757322850326) (lf 8121147495) (lf 8121147495))) (node (node (lf 1204243) (lf 102263507337270) (lf 1204243) (lf 1204243)) (node (lf 11511025036863824265240) (lf 7527082325669036064814) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 1777753) (lf 5682236762817187397644) (lf 1777753) (lf 1777753)) (node (lf 3547567) (lf 990900780410650656) (lf 3547567) (lf 3547567))) (node (node (lf 102264984453258) (lf 1117005965339246597) (lf 102264984453258) (lf 102264984453258)) (node (lf 1614019) (lf 9371873829932193398836) (lf 1614019) (lf 1614019)) (node (lf 1013431976714764448) (lf 5903624714399380570126) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3178809) (lf 999907981544439868) (lf 3178809) (lf 3178809)))) (node (node (node (lf 1597579) (lf 3359091) (lf 1597579) (lf 1597579)) (node (lf 15637749927) (lf 102258474139676) (lf 15637749927) (lf 15637749927)) (node (lf 8707800064226900869260) (lf 9372080998813587701818) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1941709) (lf 108861583835156) (lf 1941709) (lf 1941709))) (node (node (lf 1155085) (lf 117656670355500) (lf 1155085) (lf 1155085)) (node (lf 97318457376912) (lf 837768490630152236) (lf 97318457376912) (lf 97318457376912)) (node (lf 679955) (lf 138003608600588) (lf 679955) (lf 679955)) (node (lf 66528306077785) (lf 90170288537626) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 10182836929063844724740) (lf 136347495350279) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 11584825526706189451290) (lf 7896044228741662457902) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 123709622509721) (lf 6051207673089068548108) (lf 123709622509721) (lf 123709622509721)) (node (lf 3227925) (lf 6936768495413189017636) (lf 3227925) (lf 3227925))) (node (node (lf 2214813719) (lf 1144031962022789206) (lf 2214813719) (lf 2214813719)) (node (lf 127007486173379) (lf 102262098051126) (lf 127007486173379) (lf 127007486173379)) (node (lf 57731273252903) (lf 990879888481452046) (lf 57731273252903) (lf 57731273252903)) (node (lf 3260741) (lf 118760544075846) (lf 3260741) (lf 3260741)))) (node (node (node (lf 581639) (lf 3473789) (lf 581639) (lf 581639)) (node (lf 12550791339) (lf 1116994970222805020) (lf 12550791339) (lf 12550791339)) (node (lf 131405666967751) (lf 1135019264605814860) (lf 131405666967751) (lf 131405666967751)) (node (lf 17114718415) (lf 6493974572352735019030) (lf 17114718415) (lf 17114718415))) (node (node (lf 3154239499) (lf 927837185984806917) (lf 3154239499) (lf 3154239499)) (node (lf 33538661720085) (lf 138546787041324) (lf 33538661720085) (lf 33538661720085)) (node (lf 120960776290452) (lf 10067140630) (lf 120960776290452) (lf 120960776290452)) (node (lf 2072827) (lf 990899680496353306) (lf 2072827) (lf 2072827))) (node (node (lf 1253401) (lf 1008908580172857402) (lf 1253401) (lf 1253401)) (node (lf 68723570860061) (lf 9371909855430677545006) (lf 68723570860061) (lf 68723570860061)) (node (lf 15101305037) (lf 87970325725196) (lf 15101305037) (lf 15101305037)) (node (lf 3522847) (lf 101166210285606) (lf 3522847) (lf 3522847))) (node (node (lf 15100813457) (lf 138547391594608) (lf 15100813457) (lf 15100813457)) (node (lf 7047094345) (lf 1117010363385823286) (lf 7047094345) (lf 7047094345)) (node (lf 1108016365720617126) (lf 7674728318260832927758) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3490127))) (node (node (node (lf 598057) (lf 95666437472284) (lf 598057) (lf 598057)) (node (lf 26941189349391) (lf 1135020364117164060) (lf 26941189349391) (lf 26941189349391)) (node (lf 1712209) (lf 9372081009808703979598) (lf 1712209) (lf 1712209)) (node (lf 811091) (lf 999890386807996438) (lf 811091) (lf 811091))) (node (node (lf 3288473613) (lf 918833288956182580) (lf 3288473613) (lf 3288473613)) (node (lf 846777897163571348) (lf 1117010363385823276) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 122610110881943) (lf 936845486160740400) (lf 122610110881943) (lf 122610110881943)) (node (lf 210015244697710) (lf 999895885037305888) (lf 210015244697710) (lf 210015244697710))) (node (node (lf 12416393365) (lf 112157702848517) (lf 12416393365) (lf 12416393365)) (node (lf 1515697) (lf 1116991671687888948) (lf 1515697) (lf 1515697)) (node (lf 193520556769360) (lf 7969840193544191967244) (lf 193520556769360) (lf 193520556769360)) (node (lf 3457327) (lf 107763951239216) (lf 3457327) (lf 3457327))) (node (node (lf 810740302977712260) (lf 112155286667292) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 614467) (lf 7600977394952135344186) (lf 614467) (lf 614467)) (node (lf 16712016041) (lf 6789095454835348815892) (lf 16712016041) (lf 16712016041)) (lf 3391835)))) (node (node (node (node (lf 548883) (lf 3359083) (lf 548883) (lf 548883)) (node (lf 3288670247) (lf 1144009971319816220) (lf 3288670247) (lf 3288670247)) (node (lf 121509793849485) (lf 1008908578629353530) (lf 121509793849485) (lf 121509793849485)) (node (lf 2056395) (lf 999895884231999508) (lf 2056395) (lf 2056395))) (node (node (lf 2885787659) (lf 95666437472300) (lf 2885787659) (lf 2885787659)) (node (lf 1450033) (lf 1135043453861691420) (lf 1450033) (lf 1450033)) (node (lf 123709085556937) (lf 9372063005305799114848) (lf 123709085556937) (lf 123709085556937)) (node (lf 8523800663) (lf 14899396630) (lf 8523800663) (lf 8523800663))) (node (node (lf 10403094675) (lf 113254932594693) (lf 10403094675) (lf 10403094675)) (node (lf 12416622761) (lf 837765192095285294) (lf 12416622761) (lf 12416622761)) (node (lf 66526963769417) (lf 5682263784414951669772) (lf 66526963769417) (lf 66526963769417)) (node (lf 3227913) (lf 999913477223612448) (lf 3227913) (lf 3227913))) (node (node (lf 33537319477275) (lf 1144027563506122757) (lf 33537319477275) (lf 33537319477275)) (node (lf 1630279) (lf 1008905280094470196) (lf 1630279) (lf 1630279)) (node (lf 843875) (lf 6124994650483552600078) (lf 843875) (lf 843875)) (node (lf 3309881) (lf 118759872987196) (lf 3309881) (lf 3309881)))) (node (node (node (lf 7158066364012550996100) (lf 3252619) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12416589993) (lf 123151745204252) (lf 12416589993) (lf 12416589993)) (node (lf 1695823) (lf 9371873843126332932172) (lf 1695823) (lf 1695823)) (node (lf 8523751535) (lf 118757188632596) (lf 8523751535) (lf 8523751535))) (node (node (lf 80999653353768227677749252) (lf 8926396460) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 3959873587) (lf 98963563118636) (lf 3959873587) (lf 3959873587)) (node (lf 14430134467) (lf 1130488178395004942) (lf 14430134467) (lf 14430134467)) (node (lf 13872496543863466164280) (lf 6936768489915630878746) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 810731505810817156) (lf 139646903238710) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 12685107355) (lf 9150422825756193669166) (lf 12685107355) (lf 12685107355)) (node (lf 16711950553) (lf 6789095450437302304780) (lf 16711950553) (lf 16711950553)) (node (lf 3162391) (lf 999902482375606308) (lf 3162391) (lf 3162391))) (node (node (lf 1288047087359016974) (lf 1117015861816655968) (lf 1288047087359016974) (lf 1288047087359016974)) (node (lf 8486466154191170060422) (lf 963882476215304246) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 108203214782563847118798886) (lf 90169483231246) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3211591) (lf 127556637229126) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1630343) (lf 3383707) (lf 1630343) (lf 1630343)) (node (lf 837765199679471754) (lf 963882476215304220) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 131405666967695) (lf 9372081008709192351820) (lf 131405666967695) (lf 131405666967695)) (node (lf 62129856716849) (lf 7674566193072293806102) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 113811198697611) (lf 1008901982968873006) (lf 113811198697611) (lf 113811198697611)) (node (lf 93091568025196665124454420) (lf 1008908577555300396) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 1761367) (lf 1130517866014703642) (lf 1761367) (lf 1761367)) (node (lf 208915598835820) (lf 118757591285786) (lf 208915598835820) (lf 208915598835820))) (node (node (lf 5972893719) (lf 1116994971095728186) (lf 5972893719) (lf 5972893719)) (node (lf 68723570745373) (lf 9298167915131978907694) (lf 68723570745373) (lf 68723570745373)) (node (lf 138553499295948) (lf 90169349013516) (lf 138553499295948) (lf 138553499295948)) (node (lf 3277089) (lf 114360350015526) (lf 3277089) (lf 3277089))) (node (node (lf 11208532131) (lf 139646433361927) (lf 11208532131) (lf 11208532131)) (node (lf 14564270279) (lf 1117015860944044086) (lf 14564270279) (lf 14564270279)) (node (lf 62129454243881) (lf 990910674807488526) (lf 62129454243881) (lf 62129454243881)) (lf 3342673))) (node (node (node (lf 1384583) (lf 9060139036) (lf 1384583) (lf 1384583)) (node (lf 11142328842871013457958) (lf 117655261069340) (lf 11142328842871013457958) (lf 11142328842871013457958)) (node (lf 62127843434569) (lf 1035945569556414550) (lf 62127843434569) (lf 62127843434569)) (node (lf 2056439) (lf 96767089967126) (lf 2056439) (lf 2056439))) (node (node (lf 5436219409) (lf 963869285229969460) (lf 5436219409) (lf 5436219409)) (node (lf 31339772796967) (lf 1117015860944044076) (lf 31339772796967) (lf 31339772796967)) (node (lf 122609976631447) (lf 16845832248) (lf 122609976631447) (lf 122609976631447)) (node (lf 210015244697710) (lf 7969822190140798730272) (lf 210015244697710) (lf 210015244697710))) (node (node (lf 14564139161) (lf 1135019264605519877) (lf 14564139161) (lf 14564139161)) (node (lf 103366442483872) (lf 8264979113515059462196) (lf 103366442483872) (lf 103366442483872)) (node (lf 123710025212121) (lf 990899679556829196) (lf 123710025212121) (lf 123710025212121)) (node (lf 3244337) (lf 14765391920) (lf 3244337) (lf 3244337))) (node (node (lf 56628003282983) (lf 126450682658844) (lf 56628003282983) (lf 56628003282983)) (node (lf 13758980235) (lf 918836586081779770) (lf 13758980235) (lf 13758980235)) (node (lf 893003) (lf 999883789603913748) (lf 893003) (lf 893003)) (lf 3539291)))) (node (node (node (node (lf 1204357) (lf 3539307) (lf 1204357) (lf 1204357)) (node (lf 3825541157) (lf 927840484519739420) (lf 3825541157) (lf 3825541157)) (node (lf 130306960662733) (lf 1035930176393625658) (lf 130306960662733) (lf 130306960662733)) (node (lf 1941613) (lf 999900282278576148) (lf 1941613) (lf 1941613))) (node (node (lf 11476770955) (lf 3624239111) (lf 11476770955) (lf 11476770955)) (node (lf 62125695672361) (lf 95661135872044) (lf 62125695672361) (lf 62125695672361)) (node (lf 941365585509941392) (lf 1144040757645934694) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 7986667575) (lf 6789122479731647971354) (lf 7986667575) (lf 7986667575))) (node (node (lf 12013723795) (lf 123154362794038) (lf 12013723795) (lf 12013723795)) (node (lf 136901614280857) (lf 1008901980485500974) (lf 136901614280857) (lf 136901614280857)) (node (lf 103972048137830297584074776) (lf 6936642381429482881036) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 3195149) (lf 122060555943968) (lf 3195149) (lf 3195149))) (node (node (lf 18143888187405) (lf 117655261069317) (lf 18143888187405) (lf 18143888187405)) (node (lf 56630151012419) (lf 1035926877858742324) (lf 56630151012419) (lf 56630151012419)) (node (lf 15637979301) (lf 82472901722126) (lf 15637979301) (lf 15637979301)) (node (lf 3473723) (lf 127555966140476) (lf 3473723) (lf 3473723)))) (node (node (node (lf 565253) (lf 3449251) (lf 565253) (lf 565253)) (node (lf 1400875) (lf 138546787041308) (lf 1400875) (lf 1400875)) (node (lf 100949364581849158054887438) (lf 9150548943038434689100) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 7449927759) (lf 14899380244) (lf 7449927759) (lf 7449927759))) (node (node (lf 112709673787531) (lf 138547391594540) (lf 112709673787531) (lf 112709673787531)) (node (lf 12148170899) (lf 102258474139692) (lf 12148170899) (lf 12148170899)) (node (lf 14564352149) (lf 16845488142) (lf 14564352149) (lf 14564352149)) (node (lf 136905775456441) (lf 7969822186842263846938) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 3691175955) (lf 918836587625283642) (lf 3691175955) (lf 3691175955)) (node (lf 12550758555) (lf 8486421103894734667822) (lf 12550758555) (lf 12550758555)) (node (lf 136904298930377) (lf 999883789067042828) (lf 136904298930377) (lf 136904298930377)) (node (lf 3375389) (lf 14899511332) (lf 3375389) (lf 3375389))) (node (node (lf 1318945) (lf 1144037459580928096) (lf 1318945) (lf 1318945)) (node (lf 4899528773) (lf 1135019264605519926) (lf 4899528773) (lf 4899528773)) (node (lf 131407277777063) (lf 7674638246268285353998) (lf 131407277777063) (lf 131407277777063)) (node (lf 3391821) (lf 127557308317776) (lf 3391821) (lf 3391821)))) (node (node (node (lf 139269) (lf 3506559) (lf 139269) (lf 139269)) (node (lf 26941055082509) (lf 1117004865827602460) (lf 26941055082509) (lf 26941055082509)) (node (lf 122609439662223) (lf 9150593980134220103758) (lf 122609439662223) (lf 122609439662223)) (node (lf 13577312605488510795824) (lf 87970996813846) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 927837190414786694) (lf 1116988374025961518) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 103915996995749) (lf 1135009369000722476) (lf 103915996995749) (lf 103915996995749)) (node (lf 12618104419557713788998) (lf 16845586458) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 1711436585663037500) (lf 14899429402) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 3825475609) (lf 1135009369739460666) (lf 3825475609) (lf 3825475609)) (node (lf 138551150198964) (lf 1116988373153480750) (lf 138551150198964) (lf 138551150198964)) (node (lf 140202699579599) (lf 7674638245168773726220) (lf 140202699579599) (lf 140202699579599)) (node (lf 3309863) (lf 14899527718) (lf 3309863) (lf 3309863))) (node (node (lf 12013854883) (lf 1144050653250650117) (lf 12013854883) (lf 12013854883)) (node (lf 15638012101) (lf 1117019159478976566) (lf 15638012101) (lf 15638012101)) (node (lf 13282196222757367775272) (lf 14899331086) (lf 13282196222757367775272) (lf 13282196222757367775272)) (lf 3490135))) (node (node (node (lf 1384581) (lf 102263641554972) (lf 1384581) (lf 1384581)) (node (lf 97318524510375) (lf 1035951066443415580) (lf 97318524510375) (lf 97318524510375)) (node (lf 62127843418129) (lf 1135024762163953750) (lf 62127843418129) (lf 62127843418129)) (node (lf 2056371) (lf 101165136543766) (lf 2056371) (lf 2056371))) (node (node (lf 14026940559) (lf 98963563118597) (lf 14026940559) (lf 14026940559)) (node (lf 11437512780695877238806) (lf 1135033558256893996) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 135804653068439) (lf 16845930564) (lf 135804653068439) (lf 135804653068439)) (node (lf 3162371) (lf 7969840204539308245024) (lf 3162371) (lf 3162371))) (node (node (lf 3959660571) (lf 1144026464464650316) (lf 3959660571) (lf 3959660571)) (node (lf 14161600707) (lf 9297996781644673400884) (lf 14161600707) (lf 14161600707)) (node (lf 123710025179297) (lf 999917873928011788) (lf 123710025179297) (lf 123710025179297)) (node (lf 3391797) (lf 108863999754296) (lf 3391797) (lf 3391797))) (node (node (lf 56628540203047) (lf 139646432804892) (lf 56628540203047) (lf 56628540203047)) (node (lf 1679437) (lf 7896134307331279798330) (lf 1679437) (lf 1679437)) (node (lf 909355) (lf 6936696429023057936404) (lf 909355) (lf 909355)) (lf 3473761))))) (node (node (node (node (node (lf 90119) (lf 3424615) (lf 90119) (lf 90119)) (node (lf 783718705347707014) (lf 927837185984806940) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 12249124497688531386436) (lf 9298086856935755857978) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 1958125) (lf 87970862596116) (lf 1958125) (lf 1958125))) (node (node (lf 1384601) (lf 138546786828293) (lf 1384601) (lf 1384601)) (node (lf 11879702671) (lf 126451354222620) (lf 11879702671) (lf 11879702671)) (node (lf 101553901283135817486237712) (lf 1035951067114553440) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 8389566517) (lf 108861718052886) (lf 8389566517) (lf 8389566517))) (node (node (lf 14027071633) (lf 1135006071070359604) (lf 14027071633) (lf 14027071633)) (node (lf 66524279136297) (lf 1144050653250650156) (lf 66524279136297) (lf 66524279136297)) (node (lf 9076770979996205891734) (lf 2056412) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3326211) (lf 7969876233336327274528) (lf 3326211) (lf 3326211))) (node (node (lf 10403070090) (lf 1035941172919189582) (lf 10403070090) (lf 10403070090)) (node (lf 1459208065542299652) (lf 9371864822732938641460) (lf 1459208065542299652) (lf 1459208065542299652)) (node (lf 123709622460577) (lf 127552744914956) (lf 123709622460577) (lf 123709622460577)) (node (lf 3424567) (lf 127555697705016) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1335431) (lf 3457393) (lf 1335431) (lf 1335431)) (node (lf 11342766245) (lf 1116991671687872540) (lf 11342766245) (lf 11342766245)) (node (lf 130306960629901) (lf 1135009369001164858) (lf 130306960629901) (lf 130306960629901)) (node (lf 8389500973) (lf 103364025614356) (lf 8389500973) (lf 8389500973))) (node (node (lf 11476885643) (lf 112159112134700) (lf 11476885643) (lf 11476885643)) (node (lf 11216124826914660876304) (lf 95665028186156) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 712787) (lf 1144052852273938544) (lf 712787) (lf 712787)) (node (lf 17114783959) (lf 999887088541499418) (lf 17114783959) (lf 17114783959))) (node (node (lf 1220629) (lf 9060614198) (lf 1220629) (lf 1220629)) (node (lf 1414163272303001642) (lf 1144009971319881774) (lf 1414163272303001642) (lf 1414163272303001642)) (node (lf 14564384921) (lf 81373255860236) (lf 14564384921) (lf 14564384921)) (node (lf 3162383) (lf 8560036937906308562980) (lf 3162383) (lf 3162383))) (node (node (lf 10478020867438799962132) (lf 1135024762768031830) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 98531217821732469624815622) (lf 9372062981116543303732) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15570862244) (lf 84671925010446) (lf 15570862244) (lf 15570862244)) (node (lf 3178821) (lf 14899773508) (lf 3178821) (lf 3178821)))) (node (node (node (lf 122887) (lf 3391869) (lf 122887) (lf 122887)) (node (lf 3154468899) (lf 1008908577555300380) (lf 3154468899) (lf 3154468899)) (node (lf 122609573945547) (lf 9298194953222417596492) (lf 122609573945547) (lf 122609573945547)) (node (lf 17114718439) (lf 990876590483390486) (lf 17114718439) (lf 17114718439))) (node (node (lf 1171471) (lf 837765197128482862) (lf 1171471) (lf 1171471)) (node (lf 33538930286629) (lf 126450682740780) (lf 33538930286629) (lf 33538930286629)) (node (lf 14564237461) (lf 1130491477466808342) (lf 14564237461) (lf 14564237461)) (node (lf 136905708208312) (lf 990895282449776666) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 963853893275631750) (lf 963872583899070522) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 68723570860085) (lf 963865985285799982) (lf 68723570860085) (lf 68723570860085)) (node (lf 23220273178) (lf 7969714092754625363980) (lf 23220273178) (lf 23220273178)) (node (lf 3359007) (lf 7305739406784581795878) (lf 3359007) (lf 3359007))) (node (node (lf 6509830161) (lf 1135033558861054054) (lf 6509830161) (lf 6509830161)) (node (lf 5973286981) (lf 1135020364117164086) (lf 5973286981) (lf 5973286981)) (node (lf 1108016365787996326) (lf 101164599672846) (lf 1108016365787996326) (lf 1108016365787996326)) (node (lf 3408207) (lf 15571058792) (lf 3408207) (lf 3408207)))) (node (node (node (lf 598033) (lf 138547525812229) (lf 598033) (lf 598033)) (node (lf 90673421238057828838834188) (lf 1035941170838618140) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 8781650092566125297806) (lf 1135020364117442638) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 974947) (lf 6789149499130388987926) (lf 974947) (lf 974947))) (node (node (lf 3288473615) (lf 98964972421172) (lf 3288473615) (lf 3288473615)) (node (lf 101716973625493) (lf 113257214492716) (lf 101716973625493) (lf 101716973625493)) (node (lf 119311441748119) (lf 1130506871703568422) (lf 119311441748119) (lf 119311441748119)) (node (lf 1139548160517701820) (lf 6789149504627947126816) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 12416393367) (lf 963882476215304197) (lf 12416393367) (lf 12416393367)) (node (lf 1548473) (lf 9372080992216517935150) (lf 1548473) (lf 1548473)) (node (lf 139652943757518) (lf 7969822179145682452492) (lf 139652943757518) (lf 139652943757518)) (node (lf 3359023) (lf 999902483180912688) (lf 3359023) (lf 3359023))) (node (node (lf 88253503491431971867082756) (lf 98959536521244) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 5302231115) (lf 1135043453861691446) (lf 5302231115) (lf 5302231115)) (node (lf 136904835915977) (lf 7969669061156398088212) (lf 136904835915977) (lf 136904835915977)) (lf 3293529)))) (node (node (node (node (lf 286731) (lf 3178857) (lf 286731) (lf 286731)) (node (lf 1035923583015338118) (lf 95665028186140) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 121510062301387) (lf 9150548933142830039098) (lf 121510062301387) (lf 121510062301387)) (node (lf 2056431) (lf 6789194534027151147028) (lf 2056431) (lf 2056431))) (node (node (lf 1138699) (lf 139646432673797) (lf 1138699) (lf 1138699)) (node (lf 11745452175) (lf 136347495825436) (lf 11745452175) (lf 11745452175)) (node (lf 114912858316945) (lf 1135030259722092640) (lf 114912858316945) (lf 114912858316945)) (node (lf 8121147479) (lf 122060555862038) (lf 8121147479) (lf 8121147479))) (node (node (lf 1543675923) (lf 102263641554998) (lf 1543675923) (lf 1543675923)) (node (lf 94300641405253634983526424) (lf 7600869301964008489006) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 66526963769431) (lf 5903597691702104670220) (lf 66526963769431) (lf 66526963769431)) (node (lf 3383707) (lf 108862389141536) (lf 3383707) (lf 3383707))) (node (node (lf 102264984453258) (lf 1117005966212005966) (lf 102264984453258) (lf 102264984453258)) (node (lf 13758963909) (lf 963869283820683316) (lf 13758963909) (lf 13758963909)) (node (lf 1013431976714698912) (lf 7674512145478718750734) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3211577) (lf 108864268189756) (lf 3211577) (lf 3211577)))) (node (node (node (lf 1335443) (lf 3391859) (lf 1335443) (lf 1335443)) (node (lf 11879653541) (lf 112155286749212) (lf 11879653541) (lf 11879653541)) (node (lf 8707854109071898132620) (lf 7896134317226884448332) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16980484301) (lf 999913476418306068) (lf 16980484301) (lf 16980484301))) (node (node (lf 24740957921293) (lf 123154228576300) (lf 24740957921293) (lf 24740957921293)) (node (lf 1466419) (lf 927840484519739436) (lf 1466419) (lf 1466419)) (node (lf 1761491) (lf 16845471756) (lf 1761491) (lf 1761491)) (node (lf 66528305946681) (lf 6936723453919357091866) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 10182836931263069331460) (lf 138546787041285) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 1414162721943142426) (lf 8264979110216524578862) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 136903762043081) (lf 7969669056758351577100) (lf 136903762043081) (lf 136903762043081)) (node (lf 3277077) (lf 7674638258362913259556) (lf 3277077) (lf 3277077))) (node (node (lf 2214813711) (lf 1144031961552699399) (lf 2214813711) (lf 2214813711)) (node (lf 127008023109831) (lf 1116994970222805046) (lf 127008023109831) (lf 127008023109831)) (node (lf 61029808136231) (lf 999887087736193038) (lf 61029808136231) (lf 61029808136231)) (node (lf 3293509) (lf 122060556255302) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1171591) (lf 3506557) (lf 1171591) (lf 1171591)) (node (lf 11745452171) (lf 1135009369000722460) (lf 11745452171) (lf 11745452171)) (node (lf 114912858267791) (lf 1144026463994773580) (lf 114912858267791) (lf 114912858267791)) (node (lf 17114718383) (lf 6789122477532624715798) (lf 17114718383) (lf 17114718383))) (node (node (lf 5301985295) (lf 927837189676056622) (lf 5301985295) (lf 5301985295)) (node (lf 64324987297813) (lf 139646432886828) (lf 64324987297813) (lf 64324987297813)) (node (lf 118761350267028) (lf 16845553686) (lf 118761350267028) (lf 118761350267028)) (node (lf 2089211) (lf 107762474844186) (lf 2089211) (lf 2089211))) (node (node (lf 1677910037) (lf 102263507779642) (lf 1677910037) (lf 1677910037)) (node (lf 33538661785629) (lf 8486511175887282241582) (lf 33538661785629) (lf 33538661785629)) (node (lf 16980386013) (lf 7231862344203410636812) (lf 16980386013) (lf 16980386013)) (node (lf 3178785) (lf 999902482509824038) (lf 3178785) (lf 3178785))) (node (node (lf 123156108083344) (lf 138546787516423) (lf 123156108083344) (lf 123156108083344)) (node (lf 7047159881) (lf 1135024762163740726) (lf 7047159881) (lf 7047159881)) (node (lf 1908841) (lf 107761669537806) (lf 1908841) (lf 1908841)) (lf 3178833))) (node (node (node (lf 79791760605869320014184452) (lf 95666571690012) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 26941189316623) (lf 1144027563506122780) (lf 26941189316623) (lf 26941189316623)) (node (lf 53331750412365) (lf 9150593984532266614870) (lf 53331750412365) (lf 53331750412365)) (node (lf 811059) (lf 8560036930209727168534) (lf 811059) (lf 811059))) (node (node (lf 5435957261) (lf 927840484519739397) (lf 5435957261) (lf 5435957261)) (node (lf 828761849185206420) (lf 1135024762163740716) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 119311441649815) (lf 11811971120) (lf 119311441649815) (lf 119311441649815)) (node (lf 210015244697710) (lf 8560081971703559094304) (lf 210015244697710) (lf 210015244697710))) (node (node (lf 14563877013) (lf 112159112429644) (lf 14563877013) (lf 14563877013)) (node (lf 1515681) (lf 1135006070465806388) (lf 1515681) (lf 1515681)) (node (lf 1585320401054597152) (lf 990895281510252556) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3506479) (lf 108863462883376) (lf 3506479) (lf 3506479))) (node (node (lf 1368103) (lf 113254932512796) (lf 1368103) (lf 1368103)) (node (lf 614411) (lf 7896125300132025040954) (lf 614411) (lf 614411)) (node (lf 1117020816129196200) (lf 6936669407425293664276) (lf 1117020816129196200) (lf 1117020816129196200)) (lf 3440987)))) (node (node (node (node (lf 548899) (lf 3391851) (lf 548899) (lf 548899)) (node (lf 3825541159) (lf 98959670804508) (lf 3825541159) (lf 3825541159)) (node (lf 121510062301381) (lf 9150593969139103825978) (lf 121510062301381) (lf 121510062301381)) (node (lf 2056363) (lf 96766955749396) (lf 2056363) (lf 2056363))) (node (node (lf 5033271307) (lf 98964972404780) (lf 5033271307) (lf 5033271307)) (node (lf 62125695688749) (lf 1144050653250650140) (lf 62125695688749) (lf 62125695688749)) (node (lf 123709085556881) (lf 9372081019704308629600) (lf 123709085556881) (lf 123709085556881)) (node (lf 8523800631) (lf 127553416003606) (lf 8523800631) (lf 8523800631))) (node (node (lf 12013707411) (lf 113258623778870) (lf 12013707411) (lf 12013707411)) (node (lf 12416622745) (lf 918829986595913774) (lf 12416622745) (lf 12416622745)) (node (lf 66526963769369) (lf 5903624713299868942348) (lf 66526963769369) (lf 66526963769369)) (node (lf 3260681) (lf 114359947362336) (lf 3260681) (lf 3260681))) (node (node (lf 15944730714125) (lf 1144027563976278094) (lf 15944730714125) (lf 15944730714125)) (node (lf 47834058006599) (lf 9150593965840568942644) (lf 47834058006599) (lf 47834058006599)) (node (lf 811075) (lf 6493929531958414721038) (lf 811075) (lf 811075)) (node (lf 3359035) (lf 14765490236) (lf 3359035) (lf 3359035)))) (node (node (node (lf 106501) (lf 3375481) (lf 106501) (lf 106501)) (node (lf 15637815465) (lf 126450682740764) (lf 15637815465) (lf 15637815465)) (node (lf 44535523139655) (lf 8265105227498765598796) (lf 44535523139655) (lf 44535523139655)) (node (lf 7584211023) (lf 122060555845652) (lf 7584211023) (lf 7584211023))) (node (node (lf 81000833945388945089052676) (lf 136347495268357) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 3691405347) (lf 1116991671687872556) (lf 3691405347) (lf 3691405347)) (node (lf 14430134419) (lf 1130491476929937422) (lf 14430134419) (lf 14430134419)) (node (lf 13872496543863466033208) (lf 8560081968405024210970) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 1237015) (lf 918836583665713157) (lf 1237015) (lf 1237015)) (node (lf 103916399648923) (lf 9297996778346138517550) (lf 103916399648923) (lf 103916399648923)) (node (lf 15101272217) (lf 6936669403027247153164) (lf 15101272217) (lf 15101272217)) (node (lf 3211543) (lf 103365099356196) (lf 3211543) (lf 3211543))) (node (node (lf 157232310468630) (lf 1117015860944044039) (lf 157232310468630) (lf 157232310468630)) (node (lf 8486466157489772093574) (lf 1008918473160097846) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 108203214782563297027211302) (lf 7305658328797149446158) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3260743) (lf 118761215164496) (lf 3260743) (lf 3260743)))) (node (node (node (lf 204807) (lf 3408255) (lf 204807) (lf 204807)) (node (lf 24741897609229) (lf 1008918473160097820) (lf 24741897609229) (lf 24741897609229)) (node (lf 122609439695047) (lf 9298122896727891165262) (lf 122609439695047) (lf 122609439695047)) (node (lf 62129454063665) (lf 7969714098252183502870) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 783705509597364358) (lf 1035923578652311557) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 103916265447603) (lf 1035930175722176556) (lf 103916265447603) (lf 103916265447603)) (node (lf 48934106587207) (lf 972862188551864346) (lf 48934106587207) (lf 48934106587207)) (node (lf 1711436585663037500) (lf 122060555894810) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 2214797333) (lf 1116994971229945914) (lf 2214797333) (lf 2214797333)) (node (lf 12685107381) (lf 1035923579323858990) (lf 12685107381) (lf 12685107381)) (node (lf 123710025162959) (lf 6494001588452941152268) (lf 123710025162959) (lf 123710025162959)) (node (lf 3195173) (lf 118758396592166) (lf 3195173) (lf 3195173))) (node (node (lf 11476967587) (lf 1135043453861691397) (lf 11476967587) (lf 11476967587)) (node (lf 15638012103) (lf 1135030259721961526) (lf 15638012103) (lf 15638012103)) (node (lf 66527500755017) (lf 118756785979406) (lf 66527500755017) (lf 66527500755017)) (lf 3408215))) (node (node (node (lf 1646727) (lf 102258473926661) (lf 1646727) (lf 1646727)) (node (lf 11142328842871013457934) (lf 1117010363385823260) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 62128917192783) (lf 9298194958719975735382) (lf 62128917192783) (lf 62128917192783)) (node (lf 2023635) (lf 6936804516513626652694) (lf 2023635) (lf 2023635))) (node (node (lf 9731956877) (lf 1008905281503756340) (lf 9731956877) (lf 9731956877)) (node (lf 31339772698647) (lf 1135030259721961516) (lf 31339772698647) (lf 31339772698647)) (node (lf 118211661586583) (lf 1130511271226540092) (lf 118211661586583) (lf 118211661586583)) (node (lf 17114783967) (lf 999900283083882528) (lf 17114783967) (lf 17114783967))) (node (node (lf 1269787) (lf 1135019265209892940) (lf 1269787) (lf 1269787)) (node (lf 4765294659) (lf 8486340042399976734772) (lf 4765294659) (lf 4765294659)) (node (lf 123710025212113) (lf 999906878811570188) (lf 123710025212113) (lf 123710025212113)) (node (lf 3260721) (lf 14899609648) (lf 3260721) (lf 3260721))) (node (node (lf 30239724199971) (lf 7516553244) (lf 30239724199971) (lf 30239724199971)) (node (lf 13893198019) (lf 9150503897146556252218) (lf 13893198019) (lf 13893198019)) (node (lf 892971) (lf 84672327663636) (lf 892971) (lf 892971)) (lf 3318163)))) (node (node (node (node (lf 1335429) (lf 3285391) (lf 1335429) (lf 1335429)) (node (lf 7046766629) (lf 963869282075574300) (lf 7046766629) (lf 7046766629)) (node (lf 121510062301325) (lf 9150620990736868098106) (lf 121510062301325) (lf 121510062301325)) (node (lf 8389533805) (lf 101165002326036) (lf 8389533805) (lf 8389533805))) (node (node (lf 13624254603) (lf 9060139052) (lf 13624254603) (lf 13624254603)) (node (lf 62125695672337) (lf 837765192095219756) (lf 62125695672337) (lf 62125695672337)) (node (lf 1008921229322190992) (lf 9298276032309361573990) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 17114800375) (lf 6936696432321592819738) (lf 17114800375) (lf 17114800375))) (node (node (lf 14161207443) (lf 126450682740741) (lf 14161207443) (lf 14161207443)) (node (lf 16711622825) (lf 1035923578652377134) (lf 16711622825) (lf 16711622825)) (node (lf 12691900407449987383320) (lf 7231790286609372577804) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 3244301) (lf 14765260832) (lf 3244301) (lf 3244301))) (node (node (lf 33537319477269) (lf 117656670568534) (lf 33537319477269) (lf 33537319477269)) (node (lf 56630687883331) (lf 1116991671688364084) (lf 56630687883331) (lf 56630687883331)) (node (lf 15906414757) (lf 6493947546356924235790) (lf 15906414757) (lf 15906414757)) (node (lf 3506491) (lf 7674737355146901635140) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1155205) (lf 3473785) (lf 1155205) (lf 1155205)) (node (lf 3154485291) (lf 139646432886812) (lf 3154485291) (lf 3154485291)) (node (lf 12322920481182758551566) (lf 9298122895628379537484) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 7449927727) (lf 127553281785876) (lf 7449927727) (lf 7449927727))) (node (node (lf 79174300680324) (lf 139646432804869) (lf 79174300680324) (lf 79174300680324)) (node (lf 12550824099) (lf 112155286749228) (lf 12550824099) (lf 12550824099)) (node (lf 14832787653) (lf 1130488178797658132) (lf 14832787653) (lf 14832787653)) (node (lf 136905775325369) (lf 999900282681229338) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 5838659603) (lf 927843786745823290) (lf 5838659603) (lf 5838659603)) (node (lf 9224218816401005428890) (lf 9371864819434403758126) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 136904298930329) (lf 84671790792716) (lf 136904298930329) (lf 136904298930329)) (node (lf 3391773) (lf 127554355527716) (lf 3391773) (lf 3391773))) (node (node (lf 2214830105) (lf 126451354222597) (lf 2214830105) (lf 2214830105)) (node (lf 5436416071) (lf 1144026463994478646) (lf 5436416071) (lf 5436416071)) (node (lf 135805324288199) (lf 8560081961807954444302) (lf 135805324288199) (lf 135805324288199)) (node (lf 3440973) (lf 14765719640) (lf 3440973) (lf 3440973)))) (node (node (node (lf 204805) (lf 3539327) (lf 204805) (lf 204805)) (node (lf 33538393350157) (lf 1135019264605519900) (lf 33538393350157) (lf 33538393350157)) (node (lf 131406606491791) (lf 9298167932724164952142) (lf 131406606491791) (lf 131406606491791)) (node (lf 974965) (lf 6789140491931134230550) (lf 974965) (lf 974965))) (node (node (lf 927837190347636870) (lf 1135002771930857477) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 103915996995733) (lf 1144016568389681196) (lf 103915996995733) (lf 103915996995733)) (node (lf 12618104419557713788950) (lf 1130506871300915232) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 139104127525053) (lf 127553684439066) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 5972959257) (lf 1144016568389681157) (lf 5972959257) (lf 5972959257)) (node (lf 1532079) (lf 1135002771931398190) (lf 1532079) (lf 1532079)) (node (lf 1144037465621446862) (lf 999895883695128588) (lf 1144037465621446862) (lf 1144037465621446862)) (node (lf 3375405) (lf 127554489745446) (lf 3375405) (lf 3375405))) (node (node (lf 12013887651) (lf 1144050653720461432) (lf 12013887651) (lf 12013887651)) (node (lf 14564335817) (lf 1135033558256894006) (lf 14564335817) (lf 14564335817)) (node (lf 13282196226605859799080) (lf 127552879132686) (lf 13282196226605859799080) (lf 13282196226605859799080)) (lf 3178841))) (node (node (node (lf 1646725) (lf 112159112134684) (lf 1646725) (lf 1646725)) (node (lf 11879702699) (lf 123152819290140) (lf 11879702699) (lf 11879702699)) (node (lf 62128917192777) (lf 1144031961552912470) (lf 62128917192777) (lf 62128917192777)) (node (lf 1728691) (lf 999902481436082198) (lf 1728691) (lf 1728691))) (node (node (lf 10805715085) (lf 98964972896308) (lf 10805715085) (lf 10805715085)) (node (lf 1515577) (lf 136347495825452) (lf 1515577) (lf 1515577)) (node (lf 135804116066455) (lf 16845946950) (lf 135804116066455) (lf 135804116066455)) (node (lf 3195139) (lf 990895282852429856) (lf 3195139) (lf 3195139))) (node (node (lf 221203) (lf 1144026463994478599) (lf 221203) (lf 221203)) (node (lf 945866985711370435) (lf 9371783757939645825076) (lf 945866985711370435) (lf 945866985711370435)) (node (lf 123710025113761) (lf 118756651761676) (lf 123710025113761) (lf 123710025113761)) (node (lf 3424565) (lf 114361557975096) (lf 3424565) (lf 3424565))) (node (node (lf 88858040197222780681601030) (lf 810743593928343580) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 42336231399437) (lf 8265069188806141919290) (lf 42336231399437) (lf 42336231399437)) (node (lf 811083) (lf 7674566191972782178324) (lf 811083) (lf 811083)) (lf 3490145))))))
set_option maxRecDepth 524288 in
private def p33788 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x8cc2f75123819e377240bc81710921f1a3cac7f70f29448625384dea21b1484886511f8c6a437a387c70f0dd944762a78fc490332064302511b82823a5288cc6a70df5445e1d08fb2a22b1c24423509388e21972387c85310ae1c3c38488450fda424c889c5f50db544461f486252165443e1c98428a1bf1ffc86f90c2a1ef43dc3ec510d895e1412885c67f0999437e3f586ed0e1e197c86f510990aa1faa861c5470a8a17ec86151038fda211c881510783863c8a882c0850112073a3ffc85310ae1c3c38488450fda440a385c70b0ffd41ce03790730625440e2a385450bea198c36a51018236052a87fc635205143f67ae82f71d2942a655b862706aa1b6c85488450cd21c3c3f58544a153189c85450fb896212cc01a450985821a02281c5090cee140a87cc643205143de41e8858a1eb0fe41fb8034a1e71b5483f90f18d2618ec37750ef8b2a16da876c649075e1aa42e650eb845a089c2d150af845a089c85750e3a1c6181240ac70f102a1812874c60504ea205c4248768a1cf1b74302884510aa2052872c7f31f9e40a2871c81b0a86438638587f2a1bf211436a50dd8c4a436e86a86d521b3211486bc70f0fd6214c80a50d587d6190432f86630dda434e24f8542a1a321243f650cf8c3e18d485b86eca19b0fd41f98034a197151c864c6ed093f127c3f650c78062061a7f3c3eb1fcd43168508858a18719a437647c18d2a1bb2373c8290f8115462a8862f0dcd4306311847107ce02cc20450bf8cb642f64238849104542ee7ec8820a173188c84e865b0ecf1d9c42a8820a16f0fa485950b582f6289a859c8570e121fb4429870f108a1b543318542a16318d437750af8c16168a856c62d0c3542ae31585a2a1531b6c853c8450e1e214c376507fa0fe214a3b8c34b156d1c363868770a14b16d4851c76b214320f4403509f849209d284ec23f052e09d27f0cfe10c09426e1d085b6a133202441487daa12f1bd483c8274a12b18143f888291031424e2a186630db1424615a8326a11f17dc301865d04da10fa846c0cf028206ea845c24921130ad419750878a9e1b82842c5430812420e3f588550f7542063f5907f90aa211283ec6f520f209e283dc8290ed941e63b6882910b541de103864b041541d6188806f20e71e4c838c81f0e2d41be1bc83b2a0db014c1148283040d41ae395906990861d42833c119022e1a02832c24f0c35418e1e9844d0939418633c867f0a01417e27284eb0d014176020816d0119416e2e083d7209d41660ea82ed03d9415e02a837b07e20ec222bc45706f60ec21dcc4570771415632483f10c35413e029904ea0a7045409a4001801e000410e81e6a0a304540b68134a09f082c01983b4a09b13e42798680a0970f4c22584a0a09301541eb808ca08f3c9432b8f16a08b0db477850438d9e1a943405041866a061205fc03f017d1d5e4218756a07f089c02981d5041540f6141903b80a608a410647b390821eca81cc495011940de19781bb0f3221243a45035a062151c19487eb0cca40ce38788450db940c63cb879f0e1e1c2c42287f30a8a151c33185f50db940be06781b8a05b0cb433885488dc71b3431586e2a0570c7c190808ca0531a5c37a502787c20232812d0250dba21143878797105a0c9c3008672a04b17cc2fb8673064e408e418883d0f353f5e80f8fd6a04321543cb501fa00e1bba80ecc450ad9406e42a87f8893f1c2442b44998932021424f50198f321e7c384870b10ae1fcc37685fb0a8d405e15c82f0a02b19041f586ed0cd2150a809c17b1fd13f5e0bc8fd58692090c1954fd386320bb27e5c183065d069654381c31faa326464e8fcb1fa6326c3669013034a1b8a622cfd90ff106967eb8c1d0d9a18343178c4515f602cc1a78b9d06320ae4176833f024e05dc5ed81a50d2e1d14378870d10bd404e54381c3193a3f2c7e98c9b0d9a1b8c54389c10c5e311457d8f03016635cc07f80c48dcb1b343725011828206da7ebc34915f53f4e7eb88450e1e214c7e9500f872616a27fac6870c4e0d4436b4fcb993a3f2c60e900f0e1e21141ac8c9b06823fd436d500f90a63f4c64e500d8de21bcc32f85f10dad402e19486651ff540260bc9003a0061c3c42286d90cbe19943788329200f215c802c8490f31400e3cb8853065219ac3784fcb9f961e643cf87090e16215c3f986f10de619a42fd8a8702f2152a800c2b3064d3ffe36686e29f973ffc1a08fcb06513ffe0bc8a869ffb11bc2b64ffb865617dc36b4ff9908a3fde38788530de13fd63138afa9fe70f742f74fef8fd61fb43878709108a215c36a85f10dd93f5664e868b0de2214c42b870f0e1221143cc87ed1fde2d5c7f58c1d1faa0d5c1ac8afb173a326c31386850da93f5664e868b0de2214c38788451faa3f5c64d4feb830609247f585449fab3f546228ff18c5e1b342a986e69faf3f5c57d4fef993a1a2c37888570e121fb43cc835f183a060c2a385451fdb180c7f5c671065d3f5664e868b0de2215c38487ed07d23f542a34fe987d2151a7f2c6f110ae1c243f683e90c523f947f3c66d0a853f96321823f0dde3f8e30288571fc3212440b4fdf8d06189436b4fdd856a0cb27edc18306553f6642a88529faf189c36d8355150d3f560bd8a869fa72f6c7e8c6970de13f3e385885c9f9b02cc0d44fcb856a2f6a1dcc37b0771) (ReplayFast.packedGroup 6 0x2f7c14c826f08ea195c2e98f7f1d162c7e0a9907488eb05245e6892d125203847de8f871d2e475c6ef81530a8203dc83a847908ea2eec5e283f10a9a10ba58dcb1b1d6e477a58dcbdf1d6e3e1c17b8e969633083458c80811636473c0b981691de239d40d881ad1b82474475c4b1b810247645ef8b1f163644040b28e6502952c7e2e88657163e340c1378dd3164f035c052c0a3014a186a58dc21500960534040861f1a163ef47c38e970caa03d458d850d02e605bc7928e3f021e2c9c58f826f035a377c8e88ede964f00e4341868d0d6620fc41c88291092202442385b30dae0efc0cf82c900de04a4395871296372c6c14b826f164d2c6e7e18e971636475c28781b1163a072c8234b19841a023458c91cf0b42130c7ba4b19a3b22f7c58c85d1163e0a5c5634b1982921a0c30f8b19163e2f24137868f23ae14342a081cd0d660dd441c834123c3212442386d696330524341861f0d1a2c6414b826f164e14348eec6b31072212442386d4964f475c5614b198d1a3ef432a81491a161a0c58d91dd0a1a1504359883f106e20a442a880910a644cc58c8fc92162156c59351dd96363a5c8eb8fc30362143c82381cd163947667398eb7029205a48e786571efe1ac47db4eb79d6e3bbe7a28f6505ee39d275bcbdf0cae3dfc17b8e8a9ce73d7c7c382f71d2e44040a4816502960204732d1e71e492bf610685ef1cca020457e8c9b16be2f8c8ee81fd220205940a5802901ae36fe7598ee9035e36ea57ecafd16c62f9c64f81fd1e8a2f7e7af86571ea92bf60408afd239e05cc0b491e117be17447398eef035a06c475b8dbf23a3028406b4afda3b22bf404085d123a244040b2814b208e479e01480d723cb377c0d78edea3c707f48eac5d11ebd399610685ef029247748ea8e6523c22f7c2e88f78a3c3477c2e88c77028239d28efcf431ec60bdc73951dd99362d7c5f191db18f947560a491d516c632045f38c9f23b707f40a08e70a3ab05248ea91d9964a0a5c56651d79d2e3f0c6ef84d91f923ed422e83b6a3ab474457ecb5b052e2bf28e9c50f1d1947462e88f5f03fa2d2c0a08e969ccb2d8c6408be7193e05040fe8e649cdf07f473751cf9ef23dcc3588f64a39b11a4233837b0769472e12982510d0212d425b8034a3933c0c7c9856b1f293f3e223857709351f3631d85b48deb190421f86f51f9e1f328e3c0fd0892470a8e2c44506f60eca8e1c0a501b146be8d780550a05470631f86930de946fe1f3846f087d46f6349869518ed46ee7ae826f1bb946e675c81931ac146de70f81911d8146d635186c6a3671a8c29286c6a363190c31d8b5aa35f1a8c281850506fa0eca8d6c4af099d46162c9853d230946ae0c8819d1a7546a60b481670d8d469e25f86809cb33a9472c81b31b5946960118025030d468e29c86c2a3430c64179518b8b2a18fc34d91a0916722cc44d88951142165431f869b03fa09248c551a183fa16d28cfc15920e9465e0208045232d139e27386c6a33b215442990f08f071e0c3d288510db9466e6a18dee8ec720a43b151999e6e389c1658f7aa32f14d42695001849240028cace07232735340cb8ea8a323129c2a247cb90521f2a6a1cd371a86065c74f4d378322067469b518f864e40ce8198796a2bb0104021915ca03f407c848518d84920c9a8c5c5b522de0c9a811d0230ce5429631f869b03fa429413c517da2fa01ba8c4c8550f2e0c9a8c3c6a30a561b0a8aec31905dd336e2928500998f14d42674cc58c7616ca65dc8350e2a01ba65ac48922ba01ba3f1c8350fc6147a659ccc5197632d427d81ad196533160d881af198a13ec66d4cb799c2334465b84fb0366331a39ac8410e69461629f808c905f21244178672a3071f84395c8430e5546061a38ad4a2ff01bc05a917da2da1c4a8bdc7e3106a45e63a981c8a0d305a40a2471da0d21c728bbc6f505f621643c3c83d0f0d20c641e88310ce51df6424877ca2eb20d43f1472790821c9a8b8c6930c7645c428351738d2618ec2329171872a1bd486285b2a2df44f43ce50998d32137484c85b2a2db210c38e489786960d1c44b516b837a0dd28b4c04f08c9459e29d86c6a2cb44f43c05163a00a1e128b0c51f20e301bc83887e4a2bb457438a515f8fc6457641a87d2a2b703f4046515982ea02328abc6d1031145562928504a2a71a5425385450fe620043cf885d0656062e2fe86f48313062c0148188a2a317d436a454b8f42152a8a7c1c30ae5453615a81831f9615143d0c7a10f4a1fd28a5c5732037406c3f551358d3a44d2843c6cd210d1dc63b88b7b0e131c241b08ba6a29305043f784e3228f20f43ec48178c6e11c430288170875451640087cc8ee31dc43158ba4a28705f481651418f4a1e823b8c771156d44fe3c4913d905220223b8d13d10aa21143b8513d84860d2c3cb8327056a2db289dd02110891dc630e87710db544e60c18546a26f21143e2c8550f89426e2ca909aa26b050417e5133874216ca898c7ff21851c26384835f162142a605081868e13289c384864302f60d648548ba4a25f0fc421450b587ba0232384c6430de6215c384912f216a2e92897d12f0da218ac374512f8c861bcc42b87090fda44bc5d285531706404c513512f8c861bcc42b8709216b42d4881512d87d644ae2538542a25341c403751278ea61e4641a8790a24b)) (q (ReplayFast.packedGroup 6 0x20f43ec892d0b9e1b2c286871702922f6c5e581eb054e194c4968b2117ca43c442d88290eda1aac31f892512420f0c2d686dd1eca39d413c822502762c6a36ec14917b62f2c0f582a70ca624b42d683c30d56249449082230dba020c1068b471e991b760a48bdb179607ac1538653125a088c2d6839516422f94878885b10521db4308863f124602345ac80c701ce118c5ed85ad0786173c3658be521e2214c42a88450d562f2c49289210dba2eec8758e70977704ec0d89075039e3be236ec57d0db92d66590827b163f08fc564492d96422f94878885b1052202435586990c7e165449289210b661f341cd81f5125a3d9473a8f770276117c6e08b1b819241d2496c921124a1aac5908be50b2a43c442d882910121a643e681f50c7e16cc1cd87eb124609bc2f6808d01c22eec22f8dc71636367236ec37506820d941ab8ac916d6122e31386870db912261f5844283d72f6c5e58699164218fc2ca8925124205245f08683054e2f9432990f1086a214c42d8855105220dc40481eb0b661acc35a87cd02c2136428781f508eb3a2c4968e7483d72f6c5908be521e2216441e87d910a621544228be1124611d40f5820d011a3d343588b1f0a823d5a0f5c5cf21d607aa23acbe117b6173c5e5869903de16b423a826f09161ac438b41eb847607ac40342a797962f6c32683b717860e8437c8fb285372f6c5f1848905360a9c0a48921124a2f2c3558b2117ca165434c90f110b620a440487cd03ea18fc2d9839b0fd6214c42a8845124617b40468b590ad203842b18bbb9d2a2c6c7c24b5997a62c7e1b281cd06ea0d5c403cac91fea2daa3f5cfbd1f0e3de458f8e96854f2f2c0a487eb1cea0a9c0d98eb90fe70d840c440a596422f2c5ed83b71786033c1d08dd1014a037a3f5c6cf17b61a64590863f0b2a129c153826f0b6a201442487ed2206150c0d983e51ce2186c0ed820e854f129c1b08bad0306151488187eb0fe6212442a88010e9221143cf81b9054e402a22bc34106e90a9e1a0916a853712245ed8bcb0d322c8431f859517c6248c5f0829b0d06020c1088b1908ae0a9c2da8803100e215441e883710b21acc878850f17ca1e645e94457963210d45ed859516422f2c492892102923dc46788e75164e04ec6e091cd01922d5c2b4879912522f947b7845722e52d5e5f08bcb0a822f4c2878f72854f2f845ed8bcb0d322c8431f8595029209bc153884717ca4704429885b10aa20a441b88090d6613642d9484796322f845e586cf0f322c9c2a08bd30a1e375a3ccc6cf0ab62c9c8e6448997c612243cc88471e8a33c4106820f03b642bc30d48478d562f2c49289210292088c423808301c208347aa8f4d1ce20f3458d484784461aac2e78bdb17961a64590863f0b2a24944908149108e2c642e98be52382216c41488090b6e0e541e18b47041e00ac06b846507e244445dc4b479eaa39c458fc0f5163704ec83a4b1996422f2c5ed83b7178603740678afd87423742423cb2117b633d47a68847041e076c30d85d307e22f945dc911123811bf637e8018925b03d4494484796422f2c5ed83b71786037406783a11b851e6624485cf17962f6c4918925124205245f0829b0bb224b43cc8846925b24b435890eb1ead24b68758f4c8f3315042b485a121d61e641c68f551ce2054c1da80f5125a3d4a423d0eb08e91e662d090eb071a3d2473383b501ea04ec4968f46891312243cbc5cf0d9614345ed85ad17961a6459085d317ca470442c883d0fb21c5e25384dc8e2b070c51c45d38d3e1b12244cbdb164207bc2e78be312460a6c11d81eb16d61e5c56442a79b3a333c593429b8bde2bf414d808d054e3de40a4820d0bde3bbc23acbdb1e8a16b43cc8f6e854f052410682a719322f845ae91db18f50a9e2e9822301c2052410685ef08ea24844928bdb17962c842eb82a71ce23d547a6813b0d6201bc7ab87150a8220d42b487d30b4212241c683a1076a3d4a153cbdb0bae2f2c11180e10b5a09bc24586b1108e0a9c0ae813b1cb90a9e492892100de1c5438b8835103e1dd43c982a6908f03e46e88dd7076e15042be91cc854f0a9c18687979fea0d4442288550f2e214c80090f1175a0d845f2448b9b8e3df41db845d1f0911d62e98149041a17bc423848b16ae11d42d687991d0d122e025822301c207f413789bf18ea050473e8e8b1b3a0c2435883cd01ee01bc7468d310e2a150457d8a87106a15a405987d30915211e7388f4d060a1ac47ab854102822e3c0e6837506ae3ba40d681891d651e661da83790b41174e0a4820d0bde174c64c8be116ba31ec0a08e6e8ba7052410685ef0d06174c5ed8bcb16421a3474b8f5f04de377c8eb80f90a1a3c9435981ad10723b7c4248375066a211c3cc83411ff62eb2496c3a112530efc65a45d3841a17bc739447582822d1a14dc20d163211d4040814d16362c8c5ee8929125a0a6c7bc85d30baa08347a28f710b5a3dbc1da802d0062035c0a58dc101d22c7a14dcbdf05360a641378b590cae174c83a8f7e96b33ef47c38ddf20ea035c1df802d076a3ed258dc081163644040b2814b006200a41da80d716b23bc475c81af1b812d665ef904723ca195c7d58dd30b5a09bc5ac4475963208340a4808d01c22c6c5918bdd125224b423a8f790ba6175458fcf65163e39d223ac149163624b44948bdd01c2) (ReplayFast.packedGroup 6 0x24841d08bc312521934070879883d71a0c81d8bdb17961a640a48b210c7e2f948e0885b10b220f483d913d0f6239bc2d681eb16ae168430e90f29ce708bc0f641eb96423a1c0f583711ba206c47874e6f8d3216cc35984d91d2d1c6611b85ee891306c479144638d3e0e7e32686fa827f02945ed8bcb0d322c8431f8595124e2484492892308c61a7c2448bc30c9a174c2e78237011a129c07080fb0d8e143442a839507360e7c23283e507e244ac5dc87f10fde4384312913d228e1c642da91210496091c0fa813e89132f6c31f80cf091239962e785d29b871f248a384dc9a1703ec06e44638d5602945ed8bcb02922c8431f8be52382216c83d84631b86173c685483d852a20f4738837103623ba26e1cb21124224947c28fbb1d2a08941b883cd027607ac791907501ca3772231cb2117ca2f6c8e0885b227a02945e586990c7e165449389230b6620cc1ca8bc308c6370c04682371a17342c3654dc3820a158c29a8d378b2644442a68bb89a1714d42b1446396422f945ed91c110b641ec31f892703d6118a65ac23f1031211e0648c7a8adf05ec51c4463a39a0a9e308846283d70a540638b1f04ed029649381eb17962f6c590863f0b2a15bc49381eb196a09c45f086cd17962f6c15388470b9e168437085a3207e130c5ab8cb7198a02942ad850f17a533167ab85ad1f5932de7c286b11f812d5e1bc83b4908f2f6c590863f108e2f0c0678488908f249c0f58cb5054e09c45f086cd17962c8465b855b16ae2f4c2a0850f1f8617bc041822d108e09bc7ab4cb79f9247342f78083164d0a9e49382a689132f6c5e583a10b2a20cc4059145091109c634f86c70d8a173c5e58bdb164218fc2ca82710adf1874317840397722b2411f84a707d2438a138c50d17961a6431f85951ffe1b841a084a710aa0e845e1864d0df615d45e98553177228e41f481c302f6150c3f887f5221244f43a2874d0ff216d40d481b90ade100c1388818996b249c0f58bdf97b62c845f291c110b62f7c659cbdb0c7e165430e862f17722b2411f8c9987d2206209fc13b027e31ee37e870697bf3ffc1ac836497bb0d6451c8bad1fae2b22494c04d1251205e1f38816979319148474475848611d2593c04f164d21562ca9098909332cc65b484387d2450a420c297217120f6321907c9077010c82c48358b2a4292419c699226520b630f90b690530d348044827881e3f3a3e6c5950f99139e33b84e6903f067c69b481d8b2a331240dc639213920461b790449007026c8204129807204a22d9c5950b65079e01d81e6870700f41c14385807a0e1205cc037017102ee01b80ba816b00dc05a40b7806e02da0a1c049028504b601c812c81a3011c0684201809608020ffc04b03fd04be01c812e870f00f41c342038096080a095c03902550e9602683a4874f01341d343a3809a0e8a1d4c04d075116d62ca85b48ec321243b0473f90921cfa3dec8490f791c6e42a871a90032154401474790aa1d1a381c81f0e051eb640f87ac8e43207c39047b7903e20423bbc81f0eed1eae40f87b68e0320d438047a5906a1eaa396c8350e591e2e3d2878a8ecb1e943b2474d8f4a1d323a2c7a50e891f7640087dc8e9720043a5474390021d0a40cc8291031204e41488268f6320f441d477f907a1dfa3d1c7a30f611fa63d187e88fab1e8c3ea47b98f461ee23fbc7f710251de63fb87788ebb1fdc3ae47598fee1d6237fc8430dfd1ea642187a88dfb210437e475b90821d6a339c8330ce51c6e41686728c0b2074302471990361812037c71b00dd1c4e38c806e8e231c4c03747078e2201ba00cc70700311c0e38180188e0b1c1400c47018e02006237fc6ff00311fb60c183290ce20cac301866b0bfa1bbc42b88490fda15225e2c05523892eee02791c296b301448344b478d9e446258dc05320ed24b608080be90a70154837480980a244022a8c6cd0aa11fae32087c0877301541dc47d9808241423cbc22d20b51db602090528e2f026c05f420780a6081a104c0530411082e029820a841f014c10743b580aa0ed21d9c05507650ec602a83b0876f01541db46fb8d9e1bea106c0530419030e01f80c2826b010409a40db809e036a06fc04f01bd051e0288146829701440a5414980a2052206ec04f01b9035e02780d681b3013c06c40c1807e0302062c03f01890516028814483db010c0f6433f8da20cfa374c6cd0dd11b8636686e083f3013c8e341eb97c607ac0fc85b796422b2411f847506c22eb223ac34b0537060c8188fda83f318745ed8bcb164205245f291c110a6215442281f905361e5c5f083118d061b5214dc85b105220243b6861d0c16181c34c863f0b2a16dc1ca83a117861194063827b0c0642ca0fccbdb16422f948e0885b105220244298855106e1a6431f8595124a248489985b30f9a07d40fc8be10d061acc28984d90a1e11d20fcc60b17b616545908be50c0e1a6431f91c110b620a44049133178645cc06387cd03f207d42d9839f0eda249449086ab05363d9473a8277027604fc12580190e0a1e54188429b924224945ed8699164218fc5f291c110b620a440485950b660e6c3e681f50d561fac305860722662f0c8b9885310aa211430e829b01ee166c56486db0dbb097c12d8d548537248c2f6808c83d72f6c5e5869917c6052414d81eb054e2f9432990f110b2))) (q (q (ReplayFast.packedGroup 6 0x14fc363869f027e159a09dc0a517a604ec5e590f32172440c5f0850f1f8205cc38a8f22a2072f6c2319102a1e704ec87991c39796129c5e98be10a1e406a8dac83f177143ce09d90f30ac5448e1c984caa1e7029434f9166a03728e4777c1c302f6406a09dcbdb014a021c040813f17c217bc58c8be521e2215c868813a97bb2f8c3158bdc96332c64871905b164203748918bc2963315741b18bc317b62c8410680dd019e36ec6e38ddf0b5a1ac46e884e91bad04fe35185310d8d02965ed80a51dde04fc1b18be5163205245e5908f1d2a43c425390f309b214d47e04b19814a3bbc09f836317ca2f6c68490f110ae434483b8be3215e2f0c3288857200a44445dc83f10c5a186c1268b190fdb1fb45d650afa15e43745dc910f8a9a0e4c25785210995423e85c908f17720a8e24683f10c5a1534887413f97b604fc5f282a322d71d745e547e78c5a443a3aed0f110ae43441ccc56f23210a8e5ed813f17ca3bbc05291b317c2155c5e184d521e2215c88a90d110b21ec442d913d0d2615a413489271242249449182a908062f8c34190dd1772148441f881d0f9a1ad43598399042e058428c87e70fca1e543ae877922520c340ff80e11fea074404682a31e6208cc8e751439ba23b44899c0a101b1446634f86faa22f14d436550f38d32216c879885885530aac154808ca1e744f48a3881d09ba173c28686ca9ddf02945ed8eef21e64164871910397ca43c442b90d1080644045f150f39dde2f6c879846317ca43c442b90d123662f2c8808be320a63adc5dc51018ade1ffa879d1b32171438e3278b46a1732f0c5ed8bcb216f0edc88b50b38312060c76a4eef9dde42cc0524fcd83863f3280dc545203615c2859c3630ac52c661268b1915913bbe7778bdb0aba2f94878885721a246cc5f0813b827642be5f18403a0a6100a852c56f0a8d04ee42b91150d0604ec36a4bdd97ba3ffa84ed05317723ffc51c8341038605ec0d480b315913bbe09f8564963f189436a483f8b9e1106316883e827f0d8c052c0a516422f6c09f8eef088212345dc8b1f211e416c5f291c106ca44445f1909986b21b8a847cbe1179641bc83ecbe320ef18ac843506f8d0641a63128eb71f9f420436a4b1f8c7e16542ad8be52382216c8888be307d2421c30e8b1f10312bf689d832a88833bbc052846d16422f6c5e180cf08822f947aa8ddd0ab22f2c1db8afc9eab03f406e4eef827e02942368b2117b62f4c7778f5520b23f3c82dc64d168d41665e98be1179615042878fc09eab11b459084531ea9414e31785530dc1414608381ce9eab2f4c7aa8fce9fb706bc2b94f5597a62f842ae81491796150428784a71bae3a342b681b30ff643442a24eef97c22c845ed84a11786020c07e80cf041a17bc6e38dbb1bbe377435885ad1bae3744138c4e90a8104fe052846d16422f6c138813f17ca47042208bc3091a2ee41b2911117c6153c1ac86e484e302945ed8eef04e2118c5908be5238221743858bd308da3d52138c0a51dde2f4c2368b2117b63f6c5f1905104e2158a828c6a30aba1b1c5f2850d203a4702822c70b0ad93f6e0528bd308da2c845ed85b71f9f2f948e0885d0e163d568a78a389ddf2f4c59084a11786041c07e80cf0e2a36c275bc4a71ccb0fa42a144418d26033c1f586f4827f02945908bdb0d3e3adc09f8bc303eb19342ad86fa827f2f2c34c846d0c7e033c1d084410f92428473285b2814b02940fa86a7208215647ed8be30c562f4c2ae8bc3027e1b3c7aa85a110a612bc7e78eef0d013d562ac8bd30aba3d52820cb210df619345e180cf1bba037406f80f900520284807cf23028a402e76e9009835a3a527edc1f5014a3f6c5e986a716421bec7dd86070c2219345e180cf08de37745dc80dd01ee3fee1c9842c9fb72f6c590863f027e2f843418bd3014a07d42ae8bc3019e3f6c35386cf095e1a047aa85a110a63f3c777ceef0a0d3f6e30e862d0daa2ee442687cb237d3f3e1c984c317723e1e2378fb89eab2c845e180cf0bde020c11980dd1ba611bc5dc8f538c5a403a659c6a70c0e0d845d686fb0aba2f0c1f58cb30fe244e27a4c3eb0a853d1e3fa874d1472070c0bd81b89ddf04740a24eb78a5646d25efc3b3125300c40a24855823605120fac13f17c22c845f28bdb2382216c0fa861d19662f8c34190f283eb2c845f28bdb2382215c86881f517c61b842a984039472404c5dc41f5827e2f845f28bdb0d06100c0fa8bb9107f0e4c2d0440397c21a0c5ed85ef046616a41c98bb903eb189487941eb8a06140425b8144827f46cc052413b8c4e2b22052c13f17c618ac052813f17c607ac138871917c240ec5e5814917b62c8431f89291ebe3e1c41f81f50cc61abc09d885483d704fc5ef8be2827f029409f871917c21a0c5e5814917b62c8431f859503d620fc494861d0c5a100a58cc34b175924a65ed871920762c8449389291d6e3bbc1db8bc31632033c07d8dd09ddf1c645f08bcb0ab62f4c2a0850f1f5a2d5c2d04eb797c22f2c1ca85ad07423d345e186b10ab615046624929a0762f6c7ae85ad0b422d5c7d9483f97c22f2c5ed8fc91d2e20fc1d084d917863f0c2ad8540907f2f6c5e586991f6a16cc1db913d0ab620fc5e987998a1e1aca09dcbcb02923a5c09d8fbd0f3213642b485411f8520f6124832e8f332f4c5e58bdb124e) (ReplayFast.packedGroup 6 0x17142e586070c9643ac8328206a20f143435950a5a0fe1b5a84ec64b0b8941f60ec81ec96371a842f086c30d8a143418f84dd072a17142e58607163641960ea85a2a08b0de41d84d37963e11bc822884e996f06b426f4bdb8dae44ec1944b6ba212150a258c0cf1b8d04660528b6b0ace191c35286cf02322f6c5f08cb709622f8a2f2c7dd0ce512c65e5906f17722f0c1f5854d0d1e129c49389230c5a11041c985cf0bc617942d48d37099612c425983b10b9a075401a90cd20ca081a69bc6830a1a1acc8e88838996f41dc08c4bdb814a2dac2b386a502322f6c29e85e70d852f6e32386a50bc21b142e285c704560ec40198363040d2dae08c8bc30ab22f943208b6b17c21a2c8e286ec96d7046429580a50d52201e2f086c28fdb12bc265475d8a9e1b9208ccbc30232159238ac1dd0a5308b4103411982322f4a241c84f0da90e4683382db02690e3e3408507023a45aa08cc3eb06c60d845908bad019e1c52052c0a50fda0e3c5e184910ad204645ed8fbb0a522f2c3ae8be120fa0eec8378bb909060e443e98fa70f4a0e1a294c38f17861fb408c80a517b6201c2948be521e247a483e438f8fda2f6c5b58be1196e2f2c1c7907c996f04643f68bdb100e471a5b5c3eb0fda2f6c8fd8bcb094e47645f290d321e12c661a986d68fdb2f4c08c80a50112021451c81cf220d100e1c187a300dd0466201811920f91ab631586e08807100c8e1840302322f8c0528bcb0ac61a7c65b8bdc880704645f1907702322f8c5ed86ad0aba2f94878885721a2100a356c0a502322f8c5ed8bc323f22f845e9808b010a248c2b286a70a46414c3f68bb909322c6423782ff1f7a3edc35690a4823302945b5909d179604645f08d37178612448378bb907e20e44316854d085134de5f08bdb071f0e8431e86990b2a46d44058832823342745e58b6b014a02245ed853d23be2f9487891ff092234dc2bc911117720e3c26984cb023219dc09a831917b947fe5ed909d17962dac8ef8566a13b42745b5d1ff16d6470a900cb2708c947fe5ed91ff0aba2f9488090f0a3ff2f0c2b28b6b17c21a0c5e980a5011602145ed89230d4e1fb458c82ff21491fb625785230116022404287ec96d702945ed91fb17961a642b1869f17ba129c5b551fda22a1f5a8fdc0a523f3248c8fbc6a30a5e022c0448085095e468c3f6d04907ba1fb28fad0c91d6d47ce31683910b4147c68688eb6a3df1bbc4178856a3db438433950af8c561682847c0a101ad2f7629c86c68fdb133c283811302891cfe88a8838814b2f6c3f68be10d1a2f7439f80a505fe423c4038be521e2216442b87b121a241dc5f186830d6e14348f490af178547ae2278fb2a3d344445dc848d0a9a16228d7c11b22d7059c0a250b98926164282cc6a3235e059c0a28cb383d600c41d94bdd8e7e02945e987ed17c22f745f288071796416428781751f81201e82d86a7100d1fb639f8bdb0fda2f2c85c875d88c61d745f247ed8e7e029465987ed17c941065dc8bd3178612642378fba99671a8c2318807a1c62f0c5909041019e020406e8ddc8e7f029417f8bdb0e7e45ac5f0868d19662f94878885910ae1ec488a9077100e2f8a659cbdb17c232cc5e590250ab62f0c1db83a11f6a41f48dad06f236945ae39f8bdb213a2f2c8ef916b17c90e6642b90d107322f2a8f3c1cd2055477e2ad91d9178542765ed8cb38aae15648e38bc28e7f029439f8be50fda2f765ed90f110ae445442c87b10d2618ec17f8be117ba201e3418b1f23cd1fb65ed90f110ae40144038be30fda1b8a403c857222a201a39fccb30e7e470a812c2390bdd32ce39f8bcb19662f8c65b80a49967129c5ed8699014a2dae18c836116d62eb434383470566409239fcbd3014a15748ef8be320a62ee45ed8bc30c7a2f4c1b18b21019e32cc8df909d0e7e1f1a8efc55d17860bfc5ed91df17c21a0c852c3eb06c62c8406790a50d1a18f43f887ef0f961ec48df91e7a36a1ad28efc55d17860fac403884522124292403c319100d476634f863d0b2a1a641d0880b1066173c8ebc5350d85202e1f584a7100a202c86891450fba152422181b309c547468688542a39f451c3f747798ef21c4a8a1c16d02693d1e8818546996f414c5dc8eb70fea450418c836306c22dac5908bad14720d1480049258142037a38acf472271175e1c984cf0a7f419c09a413b9e4a3c6c3588ef8814b1c54052814d0102021c5ed8921124a3e1409d8be10bde3f2465b82250bae05cc0b48f231d2a06b40d88edd1bba028406b828704d23ddc078852d8e261de4152413b97b6029409d87150a5a2f2c34c91430a7e118c3658fc117ca173c31d90f110b644f42d984d91d2a05940b188091e4638f476e8191147114b6043852ca2871c5409d80a5010e42e4296c13f0a5a2f842f78e6f996e3f2238ac13b014a021c5ed871522862f842f78e6f20f9473608e811f0d0139be2ad8be521e221643d8885b227a18ec2ab8bcb0d0644445dc848d0a6e20fc69b81651cdd450e09d871517b6156c5f290f1014a14fc83b8be322222ee424681cb1a6d1c5609d80a50102021c5ed8bc30e2a2f842f791cd17960edc1d08f7d1f6a1ac47d6817302d23c3c74381b1035a450a8e6cbdb0ab2471e5f290f1238b215c86890ae8fdb0d041ac87eca207420436b50f38c4e1b5a38ac13b014a)) (q (ReplayFast.packedGroup 6 0x494c6528683014a4934870885d24a62a4c0bd89d513a20fac3fa874d0fe244f43e5907b0fde0d7c5b080cf0c8a2e5490a8443037606fc0e083bf072a04dc09e92570d5232740fe839d23161d1c13d85d9056e092c63d5257895e141a92ac6970d223292403c6a3249e201c928902924a617e45c482b10d0e20c2928ca9317460ac4343835324a220c2929c6412051201e34b869b100e32720dac1e5014a15642ad81b518fa319c0a0869d094e0fac2a187ef0f0e451c27183950742326c35286470b9a0d840f78c27056a0bf290cc69f249d06d60da80a4a11b0ad490c41b586c2491c2a692350fea1d348a0924706c606d49178c03181a423459951038c4a440a928c5f30dad493e18c86c6a49b150c2a283eb02f629a24e7c1410742138a243cfef22610fb60b1814483cb07942b28563090e04e465341f18fea43848a0885d1f9617f48144139814a1a5c64789cb139e10d42aa8a9107fa05ec0e183ed19463f4442c885710ba1e1c868874b0e1615142a381b9036e15cc2b88671095a12ac1f780e9027207c21f6c3fd014a10d426a86ab1fa221743a5870b037206dc2b9857101d204e41f6448783ca15942438562a48b1a5c3f790e1106221742fc9028a383470491dd0c52315457e35485c6a27f1a6c0fe918b227e0be23a3c5950d3620c2243c0b90aa90fb61e5848722be146a05cc3fd014a48ec92086910e8e0fb41b2924704d248f45498c29069a02e21f6c35f07d91d1e648923f14fd0fb6341843507da05ec5498fd10e03215c88a86d50c4e27da1f6c6830d220ff491e89d113aa2a4c5b081c3248a212c422884f0f0e1d1c884870b037206dc2a38545229e15c406480cd027204f41f6867103e30f2c24387d319761c0418381f105f1491636a8627160548ee05291b324760c64368924524971a5c924d23d248f060c0bd8a4aa48b2e8c5498c2905620d14921c17b242549066528a8f0d2e48fe0bd923d8ffe1bc291dc4af2366149435183210632175a8fbc07f23ed32d63228cb4a47347e436a52378b9e171a91ac5470a8a0fa42538c3aa4670fac1f48c30a4630ad40c1832f0c0644e2917c2b5069a0ca2916c3530d0e1b62915c24306964242914c0cf0c8a09da8f6c183056a47b2913c71b108948963368818a4470ad489a522186f2133a8dfc0cf0c8a46fa90fc5e509bd48760f785cca4371a0c58f521985622de28f6d14d0a8a18048f6521782821a74890521587d6033c322843e8e5b2e540db8c030282157460641e586c2062439681e4a4230ad4194472d868202941b583630e5a05ec90881c31d51484e8188328a41f05a40a441e586c2062436780a50dee1be41b181e50e5a05ec9078ecaa423323c5a882d11829483e9078c8f069a3052907c17b0386483c5af8c2704922e548a68c67094e157463e520f838605ec1a68b33184a2e54601855d181a3a7e253850f1ddd2e561f580cf0a8e06e43e8c74d0fe91cb65078a4b036a060c845855d0f3e29a487083eb227107960c48555014a0794396817b0f9e2e540e18e9f238a1f425cacc8f20622e52906c0ff08592e565ca8b51200230523e8d20706de08348d991671d763abc0a482f71c851f3e3e78ba1068a309a3e7c353069a2de2396ca251522283c5258183068e0b46818908a83cb0c648d986c50d8e2f748b38561098a130c17682f3057618b4119804307e2186c12a83f100460274046848f085906d653a8a0f149606a625381a78492453205cc1c302f61a0c36c884b108a213c3bf874722121d0c38585450a8e069c0d4914f0ae219c425684ab07d60fbc01c83cb01de145c24387d30f9e1f44396872722da04b406880b9060a06d4168804903ca1bf2905c3f10ac14826115820ca40f020c04381cea40b48141a9834f160148165d083551569480e0b891ff839e020c19151fb895e13328fcd0810a8d47a604084a2a3bf0ae417651d9866a062288ec1650289440639587109fef090c159832c97cb194430d4bcb85721a025e1c24306592c863458b20977309441c7c25321f5046604e80be814b04641c780a5223a2f8a052c0a50232406c5f29101071e2ee45e18ff71796474635483af095e14842804bb9871e029408c901b17ca43745dc854d1f89471e0b8808c8b971a842e55101814a0e3c3508535100d15be1d78460871f029408c901b17ca0e3c5f0868b0ade2f8c8298bb907d228e40bd90418a8e0e66870885d0de10e3e05281192082406c5f2838f0731410680d8be517864104320905317c64404376868b17c247162f08440a0371a9432386fa9fef2f845e9c4a70d2a2c8634188379fde150c2fa85fb0b6f429c36a41198b6e04642ad8be50aae0e665e5869507321bc22dbcbd3014a04643248927124616dc5f28563075e1aa425785c50b9a173c1c78be10ade2f8c36690530d022c84283850d106e198c80d4b21845a077410386cd023a43d40a280890102128c3158465051a186a41bc68b0d663fdc41b456f8d161a0c7f7856f22610e3e25780a50d520ebc1c7852523661b442838bad02ce060c0a2811b19b916de2ae8bcb0b6e2f8c8298bb91d6e1fd48a08b208b6f0d8c2db50f7a1ee137a8e1cfd90a8617ec37651b58b9e1b0a1c7c6a1075e12bc8d98525071d3f360bd8fcc96430d841b18bad1642060c1248ac906560d2451c50658b9e0e542e245cb8bc2) (q (ReplayFast.packedGroup 6 0x13420d2c1a5190d4b2e8c581fd101a1e2c17e411f823e2d62964c499094603f4235411f823a047c963c6bb0d014b160b386bf258747340a352c1813203dc05f52bf805e447295ec10f025910ce3038611085910ae219860b08554aee21384150c354ae615f8251067d4ade094830d0e631e5439852b5877a0ddc09592a1070508062d68200a567059c1158322a56300bc015818c870f1ea41c3517b82220644095406580da01a4032917b0a3111a61bb8382854f0a9c23452af8ad63f02392c3830f461c92956c10909454aae0408540998b33147e152a982061282953d2950945004e00981fea54b0f5c1db52a38c0e184421752a18f461cca94fc1730a813f2632b8fc8a53b022c04184a0a5371b042f7529982362d6285fc61f217d4a5e0a0926b1d194a5620884210c354a4e10e803b0092054c89452918a821a84340528f89761a023acc1210d011c8e087812a83cf0b8409a406b844e081a033c06b00ce01b40f387590e621c8c006c129001a02d2946c4ef028d4a2e3608322a5131d6439152878222065c0955285889613ec1d8528381360302068c09101a14a0604c80f701b142fe85f86d4a4cb43d493250b5808a42d23dcd12900de1ce43dc8143002a0e8a664c04b0092332293fd0fb099d49f6348868f179d49ee07380e51dd549e607980e91b51207634990f1218a207293bc6790cfe141293ac24904ed2d5e1e88b56a4e71ec442c41d183a2079a622c6f3188a15ca938c35524df189c36d526d81fe0312935c165029149a61b78f7aa4cf03e406e52658c92186a931c09b030d498607b80c4a4bf190c377525d8d061b6292dc7210e5d49661f4840aa49344a49245251a2121cf2926c68b0de149263f2851aa48f189436d50fd8236051a571c5fb0a851d1615882fa836b08fc914413d8d1643f205cc13d036a02e2335c7f521c2450442e866a836b153c84c8553248e1d1492481b50a8e19a42fd83e917ea296c7eb8ae28e8b1fd43a2924d21c22174925524d985232446278a9316060d247e6524b9fa2029284bc643212d492662790131525490e32486a9075e1712801c2b1106119ae37986f10bfa19ac1975001868e4002396c6430de504f6052813d06c21cb4921855d2492060c2a99002a493303425381b4a4871b4c92392428e5b1fd48a0872d056a060c8458fcb04860d8c553472d827a153c1b087f50e9a30541b18b33248e292c0e1872ca487400c2a3855307d6319a920c68d106148ee1ad8ffea47309247e55235869a0d1c512523384921fd48a08fcaa397060c19650078d3e475a801d2350a8e1574919433787d619142214139866e1a0205cc0a5017204e461382b50306400c65381f10a8e180c2fd8fcb200e40a20f8c2b503e11f461f491388273029405c8361194e2a440bd81390a9a31341f4854721c22174814864306be2d7a09cc0b9014a2a440bd91cb18ce323c09c81c30fa231f28e5c3eb24a6127c2a347d1828246443e881b68f231c3430247758eea1e4418950fd9ff21b52380c34d248502e605280b90e02492a82cd1cb067d1c0605280b920b21a5c37592410d0648f4378817b0e01416605280b90d2e04f4917905921fa1a1c91f8a24a1fb1a5c91e883702f6129c53a5059814a0d5c15c831905da0bac262813318f6052481f90fd1f0939b60a08e6c9d3f14ac4ea40b9814a400c05c8c29056a060c909834d152502e68019059194a1a0c05c854d1526313c0bd8b958c4a0fa491c456f8c9215ba05cd00320b232446528a930aaa05ec74f81c318fe0d7c05c8b61172a31a282cd059200604f40528a9302f648bc63f869d094e15143f790e1109e4942917c6d1095e1a8c8d985250a0a0c842848144a3ef17fc2a1505985720d5c18c82ed05d6400c1af8b61027a0c6405291b3098a04cc63f8c7b0292050464e903f1cdb07f47365003827a0d8492381891db92c668d9852523ee41621cec1c31d4d079631386d4836b491c2a2413d814a06d409e81e5194e31f4253839d21c2217481485fd0c8645345af835f184d0e761ce9190856f216481441e5836a04f40f28575014a0adc34b8b19249131ee350924e96331a5c91f8a75094e31ec5128b1916422a3a63dc4a705621a1c9228eb70a9a296a58cd24f06321a843658a870b9e0d7c31d8a0f247640a215bcc7f094e1a74549817b0a8a1fbc3fa90e12282213c92882b7094e05ec2a287f1227a2c6465286830a9a41a46274b19a49e0c6435086cb193a173c1af918b16c12756351924e900f1a1c58c413d83ca155c0da80a5027a329c633925307d6215c8688547073b05ec548413d83ca155c0da80a5027a491c1ce8c6914d2300c1a69002873b491c1f585470fea43848a0885d24a62a4c15bd22f185104f60f28557036a15d4052813d094a198c3348671073a201c53482b702f61ffa403c1e5036a0fac403854702f62a4c2a690dd14b5201e05281e50aea06d42ab813d0cc64384427885d24a62a4c2a68c4f0c4a1b5c1aa8b02873b1a8c927839d228a43844038a6902f615349198546900f1a8c1f5854702f62a4c92986412366216417f878705f604dc0d98507072a110a1cec84f10ba0e7481492530be229a458c8b88873b2a4c5d183530a9a1b5c3128c4e827b029492687ef21c2213c42e8807027a0ade92a86f118d104f6052924d0fde4384427885d100e) (ReplayFast.packedGroup 6 0x4cf6395812ea677008c03880c0a673026406d405782c6015a99bc02901814cce0148134a65f180c2a4532d88a64a02962c7f70e2521c64388873011921b6436886f01191de63bc82a0a5671fd48a08328a51b0fac2a3507187c2240e08484a08b8718d427bc68b0ddd002602480091b39016e8388518801332f4026804b1ba236ec27b85c10b86002436186c509de4b12004ccbd009636ec0268dd109ee170c8e680091206375a004c009009636ec9598dc7197a01346e884f70b8647342e08ddf0b56016c02c86b10bba1edc3f29337265a051a827c2cb09ff04d46c944f7809636ec0268dd1197a13fc105802f03ba13dc8278146920705a494644ff809636ec81f8db5009a3744045808709fe375c27783b50062051a27fc04b1b7608ac6e3822d1bbe021c004850d0d621b2c48182cb1b26015e0898134801301346e89333009636ec0268dd1001213fc0b38169209e371c6eb85c10d62377a004c2c50012015c27f8133265a364c3f0872b025913fe27f804b1b7601346e88cbd265d4cb602b805b02ca05a46d88dd7265a147a99bc04d1ba2015c02d84d509de146c6eb44ff89fe01346e883d507a2022426784af10cb12cc0a344ff811201346e88cbd022613fc6e382db10c913fe0268dd107aa022c044808509fd4cd628c83850f5b1eb43f2532f828e00c48e685c3076913fe0258dbb009a374465e84ff041600bc0ee886589ee051a27fcdd7009636ec0268dd100a232f42e085c3265e377c8e686b1028e21941d5808c89ef13dc27f8680a66713ec6ee504f8112021c82753318226058c0a3532f8b82170c361532d809a37442b4856b1ba637741e9928509f600c40a3808120954cae0ea81eca653173429485c4a64f16a411985a0a64b05bc3b64f359ae23cd412e8f66a6470404084842ca41b041c906532181f2423a98fc4a70a914c760a28502a63714944ea53198d524c5298bc4cf0846133298ac4af0d0120de34a84a7106d440e8818eb6a14b42943765313894e4c3226ec4dd141d00663d1801890671654419531186c2158a987c165028d42068408548a61b1b548408f48a6171a3c28791dc8e7f1cfc359471b85621a7438d4fdb88ee0fac31b861f0daa2134422884f0f964424385843f1fb6151a984d0e10c3e120a983c5b30d660e542868500a60b0ebc92192d70a1617345ac822d25e700bc10344dd89ba4bca981c1411cb54c061ca846d08c14bfe0b38148a5fb202474a52fb9002211297cc84d1026196297bc4991f754b5e1d786a90a0145e665d917889bb137450590771426187c31a92d6a5eb11b42e78658a5af41dc5098429140216de34b85b689bb4b5c31a86ed10ae445426e909914254bce1b08a148ee703b415080b522da1dca978c2bd20ce0bc296cc55b203531ee2ad8462940b450c36349ff8a9e4b8a214d2d9141621b44378c7b140a18b49788a130d061a1c50889ff0a6a15341c984cb0b52134c25981e9085131ee63d8a1325e318ac96c908714154bbe2f086c8a59b0e843f5885b0f9610ea63dca0f25b2282c3418a110a6a1a1c4ff865f18f648645068a150c764b32976c381080d4bae7a492e9a1c2213c36d52e78306050472552d9a5b228543318a0106c22794501824322994b96332865f0cc61e1c8a382fb09be0bfc28686c6a5c70d6c37252d9a5b2197c3318e6521c221748588a0ea5c30fa420352df8c6a188423d8658a5bb090c19352d9940a4b6442b92dd14261a0c50891c521e2283296ed05314094b6696c8a048c5f18bc91d52db8486279296cd11525b2414c50952d989ba283a1c7c67f25720e3c19f4a9f87120dfa54dca9b153e2a928fac67905d52a9630f86da9537187c54d83410db52a8e1c9862d0b520ba42684aa185d2134a214c133219a10a24e7d147139d2a6e26e861f0db61b5491683550cbe1a0c54d863505722aa455285350632275492782eb0d962a8c33b859d099615348fa8aa089bb187c26e92d90db61b541aa868315512c46341868716214b6626e861f0daa1a0c50844dd89ba2c7c32f90cea59b20b4376482b8eca20aa214c62d085210c42d081030bda17ac0464b0d869a1b6a26ed2cd0c3e18d426e86db06821b543438b0d0726110431685ed0b52437c0bb92b903d9137630f86db0c3e137436a865f247d13761a084dd14094b560bb90de89bb13742b4863525aa216c37792d78d2e280296ac813227a0ae418c82ed0266187c31a89d518f61b2c5048a0d0b9e1654419881d0cb2196c503839508da0a541f88375039e03fc07c8465072610ca969c61f0da94b4634383470dad4b3e85d86ec967b187c587c6870da91376286852525a618d4379885d0e164b3c42c91470f0e4b342b4861f0dd61b6c36a856d0682198c32f86650d0e11b423b84dd161e321c263862d08523f141f8855e961f0d0425e84bb0cfe110431686c108520bb41f88b0e89bb143459d8b0d09ba0ae41ca92d1097a0bb458b85cb05fe1b0417c8b3d0b5a3f1a968cb0d05721b4429c853b25a24a4496384c7167a169c7e385ad207e3d6a969d2cd0c3e18d436d86d50cbe1a1c377885d0e164b4c286923d032a15c2969c34109721314368850d0ada11ec96889ff05724b1c22052d18da22c3415c86810d7e0bb2966c61f259a1b6a967c47b0ad94b369668a9f869a0d5454f52cd94060d2c4f24c878726))))) (q (q (q (ReplayFast.packedGroup 6 0x140c25a83b2a8ab3c7c71c819d1b05514e0678dcaa8a30fc42164759814e1d62a27c1a31a65171632385c4a89b204c3fe544b808a010c2d454498d4e1402a23c0f9164d49062ca9240a88b027c061451d879e1472a08d4110659510e316842c99770f3465d54418d421712a1fc1b31bb150f63228818a877014c02a85cca81318cca04543987d21022a1bc1fd103550d60d785430c0609da2dac6330ba21a342da543388fa03ac32e85fb081150c63e987a5070550be2e8868d0d69169631685a496632cac5969243166150b60f7883aa83b1654a0e533781024cda9d9c471276550ae850918aa8531f743cf54278b2a18f440c438b80660e2c9f954218c6e5082a12c193103d508e3288460a84311c432c541fa82a1e6c2a485ff1061507634c8830a8371e74a0cd07b102609d432d923783de48daa0bc6470d4a171aa0ac7ef0fea20c48a08601065d202e1d0880b1065504e0168031031d1d663ac818ea82319bc40c50038d22400a132c0b30c520992a07c3e7081550367118d6f033a3bfaa05c629103139ee0d18efe9b8b3bdc6e28e7aa12718dc84954098ba2196a212c5d11069104e20984250c35501e1f48548a80b040406254038c72196aa00c5e10d42171a863c02d218d1f5603787d509094b161e692c4a7ff42542a453fd82061c5a400c80110414806309861924014fee8308b590a154fe601680d8a7ef4c9c2f785a0a7eb43ac1044ff38c7a0e8440590ee8b47168c7f985a8a7e716a499381ec90870fa4302881922821fc442150d38f82129c86953f18136030a9f7c81510414fb612482b503fa0be413a93eba0f61e229f4c5cf0cb54f9e49280df27cb028c19f53e3835e372a9f0d2ff0292058c1765023856a060c25390232421438e2ac90e2a7bf00d402a93d0a7bb00cc1be93d0a073125c81c53db830648f29ecc6d7227642429ebc17b22611e461f5879124514f5696892b8a73f0f5c1d853658c86033c9cf86eea5a300ac01781869e8f0fa47a35001a5a244ec80052cd860a1a4435a52a782064a9a82cc6d120b145c62ca9170a2e716548b945b78c3e16da002c3c10009084e1de93648177084c05d52b782b24ada40bc621102d42161f49084a03f1a5c80f47ad87821eb21f6c11307d94b2e32092cc90831a6c965483b8c722102113c22710754b7615a92dca7a3191c9e8428581f60a12234c3c108d14f4e0aa92bc84030864100529b84724a6a9c0c4531ea911361eb844ca6d705cc9b5527f826249fa945c23925154d0e1169380a673064c9a148338c7a20ca942c3d32509034607180d0a4f703a493d527981ea49e23e6c6930f99280e26e8a028e7303dc39c4009808e0022822c0f726710f461e89044978b0f4c5e2485387a2214a9e8c6a5265137160d88dc4a7770af49dd5079a0f248a28c1c15b230545660be8546846b08d48ac47ad82aa0ddc26c83850f5a146a9e7c3cb01ea1c1a3dcc10301891ce604c92810ca2035a002c04d09b21ee400280030e72050a9e6c54d0ac944ce07e845322654f2e3288464a793058465d53c7807a1e9465d800b80160e0a9e2c1010e2d4f0e07d908e8e3b1c740e453c18206107c9415027846e409a053c0a9014e186a9dfc109046e0ab29dec107094511362dd844d07654e36081938ca7770aec01a406b83aa01aa9dcc45301fa126a970c62525c1458e15a82fd22c60c9a5e5c6d117954ede15d82bd21e94ed607d8b26a7670f9c2035227900e0ac491353b18cee1b1a273c5030d46139c28053af87a60eca9d6c6cf0c9e186a955c08525554eae31c8276a74f1a1c8525011a74e40429d4c2b906ae3f4a9d3c74d10be40a29d2c34b148d4e7e9cf81b8a747059442a53a181f244ca9cfc74b10b94e6e23b939aa73b03fc38b539b819e374a9ccc6770d851c8e0a78722a72f13ec0a3451da2521f9428e52c5a58a17723acc1230eb14e5604880e3016d4e4e01e83c522514e461e9844f07614e3e22e9280a71b106c060538b8af24c440c45389832e024c077917d26ed4e1e1f19382a4ff00a4012801d005e49fa9c2c2c502594e0e0b98454a66b16ac105406980da01a499a528b82ea4a2a9c0c5c104154dfe0cb9374a6fb0f5c1da537b81fe03029bcc0ff017d4dde0778401016d4dd604980b6a6e708e404647958f2a1cea95ac40125690f261e48710a6e30f541d8536f8ea207229b6c23320914dae1ef85870a814da600d802301190b6616c86808e631cc409753678d461a841da5365809a0ddc201517b82ae45ea04fc09d013e186a87ec4ed21f94cae113932aa69700e49a553638072056c1e5934aa1fb05a487e5361895e142a22ac03f01fe0232224c44908aa186a9a3c3bd06ee0e8c944c38320b71ea43da428b854e0fc423092a30ca24d1a140c55d20b50746140828b0c3502ee05d928903a14d7e04380890b8217ba9aec579039d4d6e0b484ed028d4d6638993578f2a0c328c1c12b23061462432c4f510c94d5622c8bbaa6a711741d8535188ba44ca3d5c4af0a4a133a002c7ab225200141d1534f87a2117482250278212409a142c285041200ac06d4d15807a0f1c894481f903e34540ca8d1ca69b0b240ac8128a69744a4397812aa69303dc9a3c09901ad4d1689486b10f260c4a9a1c0eb2683024c05a533f81fa026420f80c0a67b4cf4388400d99761c4438f872b0019) (ReplayFast.packedGroup 6 0x3268988bd506be2d4c0648c8903fa190c57a953d10b641ec40d8c8c819316ac621951317aa1a5c1af8b530c862bd411f92b9137226d44db89b32a7a216c42c907b1026451c0648b970572416419f8c6f0c26094c0a08c8d0c460a5c40d81b50cba196c13b81ef03ee07cc62e83cd0b9e177406685c9075a1fdc1ca803509c6043425487048193310ca898bd505620d7c5a986432a7a21643c3885b102641ec2d5869715ea08fc95c89b7136632343118297103606d413b81f318ba0324324946118de050417d83030cba4b1432d553da0522f52a89c357172e0d646498af51fea21147ec836106be544c64a553b9d0206c46e54c43988644c61b08c94988754ec42b90d102ee44c42a38c9307d2310c1ac8ff0aa773f445ea50c3a2123f64861509b8c7a426a1c6c38d27e554e63128806aa6f151c1f48553188554d6021804105dd48de31c861f0daa213483d8297103648dc85f55339b8e39f40d88ef8a397060c8e595038ce215120ddc1bb0a9140be0c183eb2a061e743f8874c8e93060c1f5902f0e924344802874d8a9219c441e41bb8fea1d340dd47998d1e1e62a98d115163d54be0eb8254a60f1a34983552d86ae06226eac357067d36b66d6857d1ba954ae7ca8f1b034235fa8e1d109238554a6613923117c5549e9188bbca24f05740e49127061954961a48accaa4748c451e552186be1372a8fc17d2261547634a8a76aa370d34540551396a643e45ea550582024a0aa81c2492879530642d872ca3df18ec8f753ab8c6a1bca982c2972755487e15a81410d3a487a81bc141206d202e34c880aa47b042424e4feba21240847f551dd8c924c12864c68d0c3e17448ee4fcf8c3e16d497d86d49847054c9ac4c21a192464260fc5350d8d30762e1847b2039304e3268460980311845f9c3d507692dde35186c895af53042b64a498c4a19a432f8fcf1cc9121e2438bf32a26304c524818915ae070c0bd80b31d5249b469f4487949205ec5bb8c1f1802308c345905318421a0c2434c0196ee307c524817b18024384427950520a63082600c54718021512605c55d073d2dde91e8b77149205ec8298c210ffe302c611913121c2213ca81865f21623072605c3192a26304c90c91b30a1a302c2538eeea47b29240bd9053184248b4422910927ae151c2a28c2318030fac2538c0089071ffc898923d0de6438432f85f1090554660a08e90aa2f02840c755158a6a4862a89d5132a2a30842a68a4917e605ec31283e90a8e438442786db06aa2b5a9b9c3e126e530066058281180154060c49500aa2b153ca89ca492a230624a4c550f87d2434aa86c63521a5421631480b32109542e0178e72aa130fac32090d2aa0f21147ec90b0aa0b1a0ca81c1e515ad54060bd8edca9ff445436d54fda54649ce2618432a2ab12bc8aa47c1a4e61f02221c7cb088553ee0a481450d464732a7cc3e90c5202cc20483c524b153de0b5876ca9eb1cbc09654f381864fc4129833ea9e300a4a77c08102692f961268be495433d4c1c98aa0a9db043c9a54e7b833a39ea1c5c62d071547462ab91d0a5370f8c94d52278d0e489aa75c157269545bea67916f28fd53a68df91450f3d4b6e12492da8b8b1a942e246018fde1fd441891410c020cb2a73c62728cd539631185cf29b5537e04494dea9c70d1c4f3543381e250caa70c62b28951ba61ad86e8a9bf020424e54dd8ff615b2a6dc63708ee1962a6cc6330cb148ee315923aa9af1b3c35386810a164184a6ac16929a747340a254d18702173c85754cf856a4632849c6212125529e35494a6a65f4014868932ea99b19b473254cb8c6a1962883c4410726173c88384caa9931a0c2db54c7878645e2a62c61108614b3634292cca987090c7e552319fa2215c8689005246152fe15a817d203252faa60c50d09950f6e1ed84d0a8b35164a3854bf865e17f430190caa97b0fac8ac54bb8a42155c2c454b9a9722ad41a289f6a9730d0c1a48a24a96f143c2b654b5a282217c3cf90e1094e1bbc2fd8548a967214c26754b18a421632a57c619052552b62e88832a957148496b54a982fa501aa53c3af0a1552961ba94a38106020419154a18692284aa4fc19b1a9952768368374836b0a5c0da549b8d5214123a2c3050e8920ee2e881fd107552660bd8ed8a92f05e45ed5495847e0a5c131521182fa4842a30c6a928c112c618284b0823b04740a554678696519aa49c607254610c41ec84a0a9230204156548f82e2073aa29c35128a552360be8544a917090c80f506587ce1964832843aa91347340a554878ba2422c8b7918aa90b0d4485245b78c6a16da997d32f065d520e36a91f790962114418910923ed473e0a0817b2242473c2a2540b87ce502aa40c22d041951fe0fe85b4a82b0ad40c19414a8fb17442d9547b8c86127e8c8849f0f8151e631a87c0a8230d24121862328214dee04d937aa8ef029c0c25475852e196aa0fc183283e48e2a39c64507ce2052a1ec3eb287951c632086ec95fb2bf436c428584520a12a37c0f901b151b67ca8f9d0d623deaa35c0b31ac151a63538680a8cf090c9ec546585ba1a02178c04300820bc2a31c3af0d5219249945461875e4ca282cc6a920b143a62ca863f03fa43a2a2fc1830cd61512877c1fd21dd51761cc9190a8b73c6c74681ad1da9516624f8f48a8af0f5c28144b58a0a)) (q (ReplayFast.packedGroup 6 0x4b1625e8680a4ab436c521521382e6160c0e751e582d6073a0c5c697056a062a8adc28701ad0e8e1bb83a2a26303c40e4506381d645ec92d9062a1930efc89450b5878644a284dc12f0e564dba100c0fb0401421e388916d20c7064c9ba5059832204449a55037847242d2819ca332462291280cc23920b9161e2c38f58a02b03fc789500d942e48c450c4ffd8afe3bba7fbc72101693f9e0a794ec9fbb0f049e44fd58c7642927d7c57b1eb3041c789c173039d3c3607f81ce9ddf05ac8284e8982de3a161ef85409b5b121c60783a11809359605f842c9ab3040c20f80c4994b03e40e74ca3812603b405a4201850e423a00bc2010b5a005c1d34099813224b264ac5cf0d89324ea9a890a991b05ec5284c6f866a545a610c18324253076116820a95ff2bfc1a9834518592bfe54c834714a12b8e57189fc95bf2b8c58489fd069a2b7a571cae3185a0d545284ae386960d2454c4961820225769b480be92af08b41044951877e4d2a4a6c03b043a45e24a3c3df094125065468a970ba22a4a49ec3df22b5243e30f90da8ec31d843b448a39e3e3efc2b58fb88ff73dc479c825d1af51ae629286c289b7189434185d125f22c7a0c6c8a3009e01540c684db129a1ae43fd850b1281228e26d894d0b0206347e247fb891a0a9a374c68321911ae64a8893d09b625340c6807100aa013c03b86b912820a9c2c08fc48d7310d4238849d1f75142e7dd8fb30872377226dc569031a01c402a804f00ee143426d896112a2142c5718941094211dc7dd450b92a215a40388055009e01dc49e84a308f60a9c4a0850b0ad9136e0c6850d0d72251c451893d00aa014474a8fb309b6399488487f918391ae6286818d0dd225743fd86b915fe1294777887c8d73063402a805300a2143434486a90d46121c4ab890f21e2154c42c8faf1eb23a3c3d885ad05ee1ae23fdc93d031a01442868c1d0ff61fe428590d11fb2250473290f1094a529c2434c1d80aa013c2b68ffd08da0a9c4a04ae38c9a0fc423546e98dd224f4451c18d00aa013c2868ae312820a9c1f8846d08d615b432686490ff2228c4b04ae3831a14342858c6f0ad9142e1f5805500a21fec3fc90d11fb23d248959015094a251c4b086a70a151ba60c68055009e143457182a7128211bc3744ae38a1a11b4374cb5329b906362868c21129a06344a086e912ba2b8c49e8b530ff615b423d895096a7434488a8e650cc62c7a571c055009e0fc44a8861f183a1194236856d0ffa1fec40990d1222a1b543318ae316a530764a8861f0c6219343248961090e437c878885710ba445438586db0ae2065443e4b5392a20154027846508da20fc32c48a3a33a121a374c9510dd230844a686ad0a4a154c4a3893d10fa129c23d908511451ba631586cd031a2504610894d00e6009401380770a1a255c2a0855d20be25844a88b530dd20b0a5a9c553183a24f20c6c18d184225342868525128e31bc5a94c8987ce4b2a5a9cb530ad931be23b895096a71fec868912c831b30844a6850d12ae06344ae86831a6e24f422085cf18de1acc41c911510fa2d4c4514c6f8d161a344b08c5d090d063603b8435129a01c401280230d5a414c262893d09364cec43e818d08de35ec76981971c6113de32084f698bb191c352943a98971744621d1e51e4930862be85750af60154027850d188625042ab855b128e25842538c21090e1924a1d84650d42182c4ab908716422572621c57b0aea310c2be8055004a008c027850d189636b40d6818f1b45312e0d88f0d08723c4a621c055009e01447428e8908723662610c699004a008c02780510ab6063c4b08e590c761bbc6108859228e32da230c3d507be1182612c3530b91305e021936c97c300c41d84b9f9ab235945aec22b040d2bfe02880550a152bd633c93fa951f136474a444587a6418c24e84450c35122e20e861a865f44d49f5827a85a30ad481b4279951e09e41688361184a05f42458c170f3d0b46651827905a20d8461242d1951e0d340be827906c62f841688b5c84f32a3c652832f184a09e4a8f8ca3151e0cbc612817d194a312c2a28af50cd2406213cc27919492bd61a0835b15fe3fdc5cf448b951e05f47ea8afe865f2bd46518ca5065e215c88a848b06be2d745f08aff24aa3f946214af5951e2bd41aa8afe9897151c1f48c439fe2312a60bd0e10a8e0fa48298c4a97ab19b4a1e4af5994a0cbc83f8af48bfb05ec946448b86820d641ab8ca3173e122c57f4279a1c22174197427384f217f41394bc3a2123f9a5cbc62729092d4e31383550dad2bd636d862715fd0cbe7e88be08317129ca5a932f065e215c0c54a81908a4424a0349b9a1e243143e649b385661a1c8c746e18d32426a064c9b3192618ac0644303852e424a064c0c9182e26cc649830321c2060ca9b86e0936f211436d49b395ea26cc54049b5a0660cb24d9cbd50192305c0be86270696090c7ee885fa282214436d432b84920caa3fbc62528711c16382862715e91c160648c172a3632540648c170e0a17f45ea90912282214442f900c8e0b325438288451fb254f2382ca8101922c3460b43039502032460b8af506921c143cf80c90606305a382c0c9182e0ad45ea45c98c3e1b5a1d6c34b0c4e090c3cf884f02fa0dee36b866506590c0e57a817d178509de2e685c706f64e7a066c61f2001) (q (ReplayFast.packedGroup 6 0x63c0d394e1052e23c445e48f5a9c2273447b81a6831f069c0c788f511ef0d84491894f211a0d1c61048f5831e069c34388d311e3187c800868706c20a04486894505621a74253948291a7095c1b08281118a231c46988e98d3a239e25391ec831f063ca70825711c2069c1b08931120e256c158869f04920a044d384a71f961a740a088c3a83e4b943cd418fa9c22734a70807b003a230c2ae89a7028e538400e801b06c224c44ad818f25cd230ea70825711c218e41b0893112b6230c80d89c691871a6c9f641a791e223d412b88c305e2242c1b084a711ce069c47448f191f623dc47f825711860bc44858079003601fc14080d709424e6c47848fb9202095c46182f1121601e400d801f00fa07d406d88f1115e082447d80cf11ce07f46dd490191fe095c46182f11216007c03e807f0d4a1a7c10488fb120217bc8f188e680431a7c0fa807f004222bc1d9807b003a1564295931c915f095c00f802100fe22ba4b9cf691ac2098479849698c72506a48dc2570492090c44a48ed83fa1b82457c6470d4a406c2ac83b126510bc6a7082f1139a22bc4768297117923b617888bd05e22734457864304ae01e401f804500fa08fc31182ad1eda358467788cb2606208c4bb83ff1fc1232e02180452896169c30e93e8915f095c17894e111c1169602180450b490bc645782f1108a3f646a88c93216122be17888451fb23544a3c90f912360bc44228fd91aa2010402287ab0b8624aa178c2f11aa2187c31a8043115e216c4098f5304ae010c02288cb0b4e173ca3a88a6915f3544382d2d30cbe42c2178c2f11aa2187c03c803f008601fc1fe84a30e0a11ec4768f391af622bc426921b0db6098445c48af9aa21c1423d8045008618d430f88ae91db1c146a8863511da51e412b8041008a1eac83f48ed88f6187c021804510b622be40993eb0cb11c161788d510c6a1bac0208045115e1c143d5950f133122be17888ae8f8311ec7dc42f180863d4c02288ed05e2465c6a88635008625cc34193eb0f8123b6a3082f11aa2187c31a854d10fe25a486f86950e1e05f41a98939129623b2178d0a71aa2187c31a950f28c201040228b1f0db61a0c3438341134623d469682f0a14f51844228fd91aa218d412b950f20ff234c87c891a9aa3354413c86830d16095c46c864312de429c58f4d5184ae2364321896f008201143d5950f133d34b633f8cc69927095c02080450d161a5446e87ab11a525be0218f5312dd225e02080430682468444b494b8082010c1ab9016922742c4456d07f25a5217e31a865a84b7010401f919b1a8637f4020803f2849095e12b94e104b5095e12b804500821eac649804312363d4c489425b80f60074022825700821eac0a38c930042010c03f885f0b4e16a42e785e1139a18741da88bd27de18d487f948b10b60d24409825b0cb5217e42f88b5192618d412b804500821eac0218f53115a543c453485f8c4e252ca1c922b0696217a4a5c62700f60074022825700821eac0a38c930042010c03f8635274e252c1aa85a70bc2173c1da825b0cb64fec410425b808200fc0218045053a0a7c12d825f1a9e34b468c8d51077a3f9e0248fe69297324c31a862704ae010c022948b0b4e3d4c2e794b50cb20d7c49c88e908f6457418c894b0cf2307aa5ad4ff10454e9e64986350c4e1a5c1a893a69227244c1f490d30c6a248aa42c1930322349aa1cc35f129d470e8e18844a7f73f647e88c929ff3143436149658d2e3fe212bd4e104ae4fec6494257a80e095c4b294391925518602080452909095e4b28257192601040229461134652162578521099d518613c93338c6a543a4b2c04312ca3d4c4b9496584ae324c021804500fa01fc98194e10b4e25dc2f793c917a6436c4b491d112c91f063458041008a134c999850d12d21f043594fa9807e01146c38fa908023ef29fdc93124624fbe1af895a9a0305ec2a349bb8cd242c212bd4072606324c03c803f0086011403f89bb019225cc2d4861d04f2128c12b88b89377324c68094e1137622be4d8868327de22ba680cc93280e4c0c03c8043008a01fca7085a90c3a128c6808977114e25bc34193ef83ca3e864228fd90b85340601f8043008a4feca1c89cd04af18d423d8d7b1e723e84680865907fe095c9f754398d16010402286832436212c42287b122121acc28684cf094a39929fdc8bd116a486c31a847b25f1324e1b18c9312fa4c0e0218f52992753849fd83632606277c4f18683280e2c7c42587b119261a4449a4c938082011435986b50a1a0bfc267867f19254fee1b1930313be278c3419407163e212c3d893faa80f010c02293eaa7f70d8c98189df259a24d26f7cdef08614c0e1b1804500821eac4d69303232e331c2a6854f0cfe22444be89e30c4a3adc870884f100e457448545e5894e179490b5303808a01043d583630ac626f403d80791122073c0e18363008a01043d589ad003a01ec0a3930312694fae2e785a6a7931874a255375894e4baa8e5c4d9268d466e020803f23353d1e89c860323953bce3128f469cb706cc72d4ee19dc20b34779536f8cee13429b6c67f099d4c2e0c183e920694ace95985449bdf0fc42504d1d9a3a37f40c98dee9c37057470d49d98d064c2a483c931120e0c144ec53338082011429084d28a5b195c1e6852ca597020c0439333017d) (ReplayFast.packedGroup 6 0x5949ae42778c2209da405c63d101523563418fce8023053c0084879822221e2202c0fd08090e8e1de83a280870fe402148d381f6456a467c0491d29232e0538186918f1844a4948c5894e473a460c695196d22f630692009173135494b41298d52477205bc685200500160aa8004803f18849d94011821e04a2003c401278e1c7c05b80070022007a45ac115215122ce07990c8915f0d541a88a2a91530d3457e48a78d464c52271c34d24210cde25384e3066e1f2c3ed432b82f20caa450ce911bb606c478f489b9d2206cc6ed4897835e366244ac1ad1d2119ae0c1866b227122460388023017d22262578525099921fe303860b08c91226351850688e7057c0ae86b681970f9c23980cb087d117e6ee84891d290dee121834b06f5116622f84590c3521e60cc934c90d313b4907416782ce05140a484fd239910be218842f07b21fee07e84a08e3b097c0cd8ca28d73006c81546b580364dca30ed1050a81169e01b908689630ddc1de8384887b00dc0718706880b113c06c440381d603cc6bd43ff8236200a178c4af0d46336a167c6d105724c6212dc085010617ba12bc01b0cee1b0c9d88239238d093e31b88130f9611c4832423587ce18dc21d42098ba216d4a1786b30cb6532c0d3c2150796058407a805a81b712cc0c340d58d461ae203ec47b1d6e44243fc94b680f3389c0ce8d72808b064c38e93388087093c06a80aa80831e7c8a090e110a2444c2a4403f8036023411a82370d89008600d8109204e08d4362401f807a10041e284028037010412b8079007e007c021804500fa008446393030b4e081c486893911420ab44a78297003625542f08879090e02cc0fe8d568037010412b8021118e01144508043129e0a5c31c85a70b9e006c03dc683217d008606d801b00424c0c44d88a700f622e40d3834d10d1069ea67913b1fbd01ee44d82b5008601142d385cf0082006c12b88970bc222ca010d3c901b6006c1a581a700f618e414b94b50042457433c8319192a196a03dc01b069601ec06d41a780360d2c06d81a71046082403dc923299e4504428807b0dad082631c82971195069e00d9005222a533c36b86831255063e2ad83b081b7095c02180450b52187444a891b00360d2c12b88c5056a036c8c4884481b7006c03fc34b0db501ee02180450b4e173c00d86650d06463413c879d0bc244f4491918b138101064a58020803b1d8c42686da803700844a594e1117a53844ad807b003a051400d825700f2035c9818977007e01041b58889030a02cc0bc8d331a5206c4686404180fe53840108041003a006c02182f306de22240c2825a80ff53844ad88bd06922222010c02129c2010c03f8f5312ed01fe1ff807d00f60bc403f8323059e0d8400d807904ae063c06d81a7041224fc25889548413082430f83ff2002069a1ffc07d00f60bc403f8323034e0b3c158801d028a0d84104801b00f2095c0c780db29c2238446e8b11118e187c182834717b6371c0d98e7c80ff069c16782b105e201ec00e814506c2082400d807904ae063c06d94e100fe0ffc250840511c2233c46a88c70d0e187c23b83471d162f6c0d98dd2880b0bc41b082090042069ca70930312ee033449c43ff834e0b3c15882f106c20084a7091970a9a25dc49c870110fd0b3e17883610412069ca70825712622314066890c841325bc010c18f0412262c167847b130601e403f83fd093a0bc403e88af130e00844c785ef0ba23ea2010c1a729c2063c4c982f1115e22a41a889870b2a1a1c010898106c21a6449f9023122d0b3e0c782091152063c12b8209119e262c31c94e1132618940d3868700f201fc1fe849d007e011403e823f06a20a5c1568d5d1ed633b41ff90e6841301e403f818f07fa127412b803f008601f410488d908e20ab43fd889484db18945874209841218a411f840507ce0bc40d394e104da11c44e68ff5109a509c80d89c084db01e412b807d055a01fc0c783fd093a006c06d81a7007e0b3c136825d087a3442167c629047e01e412b807d055a19141f3807f031e0ff424e81a729c201040218e131e5e33b416782cd1fc2502c411884d0cba1b5c4e644058d6a033c2024209a9c222d410488bc8d6b0bc40d394e108e211bc4e688b513621a1c1a885592206267a21ec257008200fc00f80431a42354c6ae82cb04de2e7a202c07904ae01f4156864507ce01fc0c783fd093a006c06d81a729c2010401f8043008a37346888db31b1e36f421f840504ba0b3416787c723c222f2136c07900fe063c1fe849d0036095c06d8043019e36ca104c621034e1a1c36a84710c4219141f3807900fe063c1fe849d05e2006c12b80db003e01f442688450f96204c32e86590b9e09b421e8cb9072a51cc2e2826b041236e2136c4710c42095c00f807d04da09bca39820719d1169630c842c85e30bc40d3818f132e169442587b1108a4424a7082f113c61a1c0208045225a26b43d5893513be0c1434894070d69169617889d329c2278c0d38687184a22420c7c2f1031e274c0d388f511a626f446094e105e2278c30f825711ca18e47fa884d1026197432d847b0b9e16944be48f585e2095c47282971181234e178818f007e0114469897d091a23c61f8944291a7063c178825700f200fc03e82ad118251ac448418f84ae063c0d394e111c21a1c469418f91ea)))) (q (q (ReplayFast.packedGroup 6 0x1cf609a802f03d9177e019891706fd115e31686d10c36094c1c5803485a7188c3b242b78a6a099e34f86c6849b040c24e41ab9a6235fc26c8d78830b026c0c2406187b2127202ec9011065007600e90770356017403089e106c61a7c46f853524321b0c36389050b9e0bfc126892e80c306ac29a806084c7050487b902880c704041564061803a41dc02e81ab00c2269431d869304c6018c365426380c226942e785eb0bda272c133892f0c76219c01b803b2052216c42b8763227a40143e68833231607bc4c888df056e072c16982951176188c131835f04862562169c37506be0d044ac9211110d0ade328808d0552124c06982930c3245ca133c63b0d26018e17f8319120a24bc158814122ed018631d852b0d463a7c8c386c7120a173c17f892f056e0ac4349878705f604dc257917080bb06ac02e8061003a018c8038267230e26aa133c61f1266099c29a84410d9625ec16987810dce1f2c2ef8995074208d2133c26711c607f445f87650ec2206a031c06100c6115c4ca85cf0c3e0074499873d04ce1d7c41989ab2366443c169897b0f021b9c3a0475f900a1df416991b3101626aa39ec933132a173c00e88e3019e20d414b88be88af018c2e7861f003a115c47185df126650ac3df445788ae1eec2ef42d3807600e417f831912121a1c1694457a042115a2efc2a30e8225ea22bc93306be257c271888e84cf0ad4133437ba95e4f2a031c5eb0b9e007463d806306f614d41b188cd0d3e486436382ff08ad0dee34f83630b9e14d490c86c705fe177c405837a8bbf202c4684457922a0934477437b923223cc126c2b1227d018e34f8c7b0d9e018a030c9d10d9e31ec34f90070b9e17ac03080638a56156425a91a929f5018663d8989003a202c4ce405f8a561a8c36186c70bd617b4190805f00aa115c486405f8d4614ac0f5405d803a06ac03086930ad2017402f8063007a09341bd89631312187c858885b1026177c2e794cb090a1f4c8ba851f0a6a0e4c7d145df8d260dec220896286f7433c4c4424d8356007429a8693054609341bd80d512ce433c4ce437b854609342e785eb06f62674431855723661ae422bc93121710dee31d86932162216c416913d12ce16cc2ab839505e10936253824d0d2624441bd88eb0d0e0ac4a0e8859216225b21bdc3190d96173c4b6947910b6215c89e9005231623241af88a5245624da030c01d0c761a4c0d58037007a0dec1d087eb10b61b9c89e85b30b9e018422089110c4a503a030c01d03560dec1d0863b0d261fac42d913d0b66173c42c91470efe1f2c0308235007600e429a84410d960bfc18c88eb0d0e1cf2030c56900c601842ef87b70fca050422b44e18d0e440a22bc05f00c6147c270437b8a6a0dea21bc29508ad0dee1bd863b0d261dec18c86cb1232173c4ce861f0ebe216c89e88130b66462c32c88d1086e0d7ca138943048622aa3bdc37b0c761a4c4798687172e22aa3afc69328e10dee29586a31d3e1b1c17f86c30b9e0dec30f863b21e2216c45688130d0e1964238910f11d50dee01d8039124223f434382b105a61dec7ec9252835700740d589a10ebe0dec4ee475fa0ee275c2ca828121c6263446d827906c2187c817895286f7268483b89d7221e25c43128741233a1eea0d5c01d20ee275c0d5898d054625c4126c62507d2129c1bd8740835706ac4b884410b9e202a0d5c63d20ee275c2ca862507ce09343dd8815035622da126c62504991d0601b803d24b11cf615882d28c5f0c8418f893112aa164a195c34d0655099e1af895e8357090c11f895306be236a00ec881003a27140d58267090e22c41a788f906be0d8431788d7139225ac48f86971fc9099e1a488b0835700dc01c82670bee17d43a0848702fa06ac39e9109204240b23a1c67106591d0600e909913890dee5b587ba84cf00744e28037007a00e40bd81ab0e821b9c92c896b1fe2154c1c98f531aea38a476682e90eda020438b401d806e00e4458862711020d5400e86d7109e1d0c0bd81aa803b22c444083550c4e00dc01d801d090e090c133875f0ec64084426817d06f5007634388f90d06270c458888106aa189c00e89850da20ae4453937513351f0e90d9137237d093601b803d281d007600e89be847b00dc01e862524b1007600e823d12d50076126801d090d09361f8861f0c5a238445888d7049a20ac3b2c03700765252126c6390c3e11042e79475116108f600e84870c3e00dc01d803d07d2102c3dd87c30dce44243b2884d0db62c7c1a086630d0e152447c817705720cfc458823d049a098c14b88d6803b00741a68880803b26fc30f8037007622c4121801d04cd25be076821522fa328a4adc2c9256d24f634c83a10c7a0fac2538dc30875006e00d893c92ab006c81c494f80364f7a4a5c01b276d251600d93ba927f006c813493980362ee21c7c01b071d24d600d92648553006c15449318036479a495c01b2309248e00d90f49237006c8664917803643ea486c01b209100d600d8034811b006c046490b95a62ba41a689ee84bb35cc12e8f3687f702a41fd49078d9e51a2480d0c50fd523fe33b867b291123ee310943291670134459437b8c4e0dea30ec1730c390116075804491ef01347ee48f5868e26ca472c67f15e9231634e88c4917b185c45e423588e208d2470c6d117c923760b281ce91b3) (ReplayFast.packedGroup 6 0x355e1ee83790bc20eca6a9cdef0945354644790430bdd353e17b93589a8f08841894d439cfa3b040d98dc69a433b4c78b81ad1d15253e3678647014e253a398c1571a410c4e0ac873106251dd66c58deb03623782150c775054134ce0738daa98bb17bc62e808c9a5b043c0a143b187a20ec41bec37d09a134a674b81b11bbd34860ad814f1cad34760a8815f1bcd345e02690b49a1b055c097906b2261002e01e83130f1e1e4c3d4800b225133be148806a99db0f3c9a24ce989f6052a277c3d509de05a42a04cdb878a4e2265dc6cf0ac532e61e283770e4932de6a3819b1d450b861708680994719441b24c95992a328c11182151e95328e64a8f4104323d8a64ac217044a08847a14c939e9a08547b24c2583aa41b25f2d2a1096123fe27a88fe97b7548c527494d82ba25325dcc22519752ece2bb841d11512e7e11482068f2b1e5418642638d2a098a5cbc50f242d2dae0a08744903f27640d0881e8d6f1aa4283430986120bec0aa86b6962306640cd8d1693b3350c68e49c193b227040d68d9a93b33a9c4e08dae930708541108e6692e73ee46c184011f4925966e084391edd1b7610e82211e61001e1e2800684bb25cc36e825c8df748c454946c98c5628ea0fac2b903ea48ec52741f5857228b40fa8a5112ca1bec15c8a4105721b24523867910fa486c526487d8632307a364c2b903ea294451686791fa2216c42b8813222a292c37d8a4124364b7c23d8a4d0b9e0c64364850d13051bee15c867f057628b40fa8a511fa2292c30f885b102621f415e86790cfa246c220862d1ea60e4c2e782dd05c20b6411994cb10be133c2368295085a4e1c1ba4337871200d20fac2b903ea290c1b18a0315fa27aa0fac2b9145a0a045228141057a052c0fa836314060ae45168a470da619fc33c82af0cfa3a442aa84411ea6173c16c89eb1082189c24389d90f9a2932197d417090d07d615c8679065e07d4521432f865e0d8c501432f8572292c15c82bb066e406c33c86fb0c0e0ae4516848703fa09a415d820f086a0af4157832f148a239474f8a4d140a4752197c1fd07420cba19bc269145a156452280cf0d3a050419b839507424f442434afd8c4e08fc1f5864515fa20643f8884d1e92198c0f24afd8cda19849864af583fa2352569c4770c6e0fac21d913725a528161eb885327ed278e48d842c93c315547cb45df8bbe00d24efc5d1260d19ae1f4866a93bb188440986e7080e534432c418b8306062a4e9c58d0b121ad60b881070d692746121834b203d27362578523099d1e2608a9262888711ec1f4865d10464344a668fe0865f033c3229135065e1e2430184428037013c00d41d783ae07b24e5c67f099527260ad815f02c237ea006c0390019271e07c935308ba4fe200bc75b0f66005a4e2c423250512161e294310909270e052830504f127060d78e5a937f021ca4849bd950e27d450681b514cd26ce6cf8e9b036239024d8c471210926b63d09190858700ac161462ba0ee18aa09bc1371cb206b40d88da291fb064471e462b91fa1b8c1ad862a91fb23f42b186e306b206248298edd06d6264479190090292483c4548966934f05eca3d49a39d7e37d41658eaa93430acc15a8b70933f4ec4267499d8ad63b4a4cdc9911db926661e5851e932f03ec04649959c0e37dc0d68de89327065c7f34991830605ec523498f9df23e042b58f7e931b360476b81971c6d23f647e86e28cab0fc4324846483bf077c12a82c380520b0a02fc55700bd09963f887f50dce1d8c8a0840904ca1954a08498b80a608b404649899c7a06447914987898a28124c2d1b52995260e80e93aa930318d424f497d8d2e432a4bbc243211125c60d181a11c0925b61af818892d7124c248808c92cf4abc7dd496388f611bc534495f833636124acca7f14ae11c45324953856a530a4a1cd711c4a067478049338af23e6a498c08501160ab2497c6a322a9248679a86dd1eed247e0bd89ea92333ae476986571dbd210e1a48842922b1a8ca2b86c2922300f401d80371a9d24260be84a7256518ae34f86cd0c561b8c35683670d8e1b1425c84c3258e07669f981d90b5124162b0901a920306d43b7c76f228a485247ec3672365115622a802326f123e67538e4903623692479c5f50a8d210e1218629108523be3f88eb691d72eac1588b7291c7150c1f4854502f6290246fcbb305622dfa0fcc28f03f2186a3a1c17d22b21514301874291b70e0425284ca8907060c24148d79d1649ac78b48bf856a488c0c188be91a3033c6d348cd81be03740158083040d232613485ab03fa48246dd892501be03747598029010203e40a28ee9035a39c245fd32f0f0922ee110917889af1a3c85087b1248216cc26b86b2916f18fc87748b187d211ec455c17b0386452c2a3422b840e08ac11686c4870b1ae48d9401980320e12454c08923d1229674584011a61223e119823905dd2206310847b29b1219e31292e91d6d1336456947887b70f6c266486385ca015a416c2eb0576081a415c10f2699206e01b80ed2251205607c93508fa716541d088168ecb18dc23b87648e4b4ddc20087248a5b088c29647cd8d42178436247bb90ba1ede9d5924a8f031a842f391a28eff05f4454477d87d2420458f477b87c2128a3b2c56d289a19623b0c29728051d7e084907123e612823a0c3f306fd)) (q (ReplayFast.packedGroup 6 0x63422983df0a8205a430e83fd0eea36646d381ad20c634c20efc35d06e906360c680210762158432692ab0d9e3a6c1d885a50ac106361d8856107e20e4ca2140218762158432686cf0042063424781df0a7221ba0efc4c5098e18b4588418d898a1692010c53b0a721bdc1d885610c9a1b3c0ef8453091e073c010920f06c60c64362886d031a21be08c92a690db0c649df8374831b14ec18c81cf058a1aac1b48f610eea26cc6a39532804314ec1d8856103be123c0e785390dee414c1b08f391c920d8c010831f0d7221b4438888d031900861ba8021031a21cc437888d819a223279cd05306b9392640f841f1dd5077e29d85390dee0ec42b083f10c9a3ce490781df063239241ba8f6b072618b49914e499e72483c1b18e610762158479c920f03be1bdc3678e4905ba3d4a7b0c9951ec2464a0efc3630dee39841b0836307e219343678e4903be42b27b5c6c505e608cc60b916901193ce629d83b10ac20fc479c81ce9ec7065c0cc8d729e7318b479c4dfda57637f27b0c99503223d360ce8d3e9e9749cc4634f4382a2057473e4f419d2e39d432b8e8a9aff181ca624d339afe34ca729c6110c0e041c07f8e529e730e4c9064e539ca64832770c31905d531760808c5c9cc34d246cb48cd9b963a040d98eca876323342ba83b10dc6155272ccdd31da606cc74548cd876239847708e590ab615f429988cd241e0d8c68581369e6b297c2388a6c919b0dd437b86f906c64bfc7718d97204a037c466802d26a61732795c16f1ae9396672c8e618a6a14e429d869f1e5e3cac1b6920f026e39843624f2b87620dd4360920f1e563b32797c1cf24d63cb607c889b91363b62795d3b9026d3bae78f8f97032a3b62771cea3123206b46908d5d0cae3a5a1d8c3b10d9e1bdc7354d879ac2361c32b8d7a9d5701dc039854087630ec4755857525561b3c77586df0ac21934771845988b20a3c5934ee3a41e3b8c6cb4effa8ca41f2771c3b11d5615d48828ee29c6338c470b4eeb876215d42aa4ee7850e342a1d8c36907613b8e2be929e9dc30f7c2bd8edb91521502718ce3f0cae38c21d8ceab1db615a42ad857d0af614cc1b18367241e362c1d892811b2d0ec690789d91a22365c06e88cd0762246475181ad03921d44395917b1bd13b6e7558e598c3a3962766cfb91eea195c7e34d979b32365c6d349839a3e06b44c18de91a62336c7414e4d8096347c6b08f6d1eca385c75c821719b536a6119907c9b4f369c0d88e4a9b2f06bc0d68d9c936726cc6d481af035a365a6d4cda90366393201fc0fb007d3aae29a862b06d6155472cd20f112b225478f4d5d9aba3ae244ac8951db1348e78b8e3103223b4a44bceab1de104de6918137112e39624ecc9d91e3d3b0e71c8f1f03223b622f4c5e901193aae70b81911d713a8e8238ef09c93392425c86809d37046495d494b88ca252c9624e1197963842749c633090d37be96891a5030e248c6f74e7b8c9a1b3c6e68b2701ae182c016846117e6304a2d2c3f10fcd0fd630685a481570fd405542779ea609dc3f34d49857253ca69dcd491a7635bc0c98ec69a77065469d4277a65609da73bc29713d1394e26192a2866f246c19b85de9c8f251417642cd9bf60b341648f2a9be706744ac4deb85760bba6a9c04d0092394a691c1371c8d2c466a9842a93b346ac6f981931a45207e40f89d91622513c6f5494b92963842735d2c505be3842733cb5726dd398611b89969a77068469d4d499dfe35240cd8ea4982719349648c129cbf026c06d4e2182ba41ca0f3c16f20ce079c9624e039c4206447614d8d9cbe36347014e5fa81a06840cf8d229b1b39ec6a44d8b9b1636324b1c6cf0eb125664ac896308ee294a72dc3d5076d3926947842a9c2305bc29f4dfd88264dba6fdcf2d1ec20b2c7084b17962e11ec58e4df997ae11dc5e34db99b7237e46fd82c71bf939060ac934a9c53055c82c4e1b809a012c0238db69a8b0f8c8924d1f807200f401b8d1e9a2334446a24d8d9b1a378c0a98dfa992b08441068c949a2303c46884d459a2203d40768d449a3300e401d80371a31384e76d81ad1d25354e1ef8d529b9b0a9c1ea8dcc9bdf0284233427187aa09c26f3c4e90b99379611082151dcd0ec612d86a50c8e0ec42e6412f8e4604ba6cac0491b29373632683f788ce0a9c1fb83b49b8700f40798dcc9b6701246e14d7f81e235fa699cd331afd04be6d9812e9b17055c6c54d3381ea34ca62ec23718b9378605380349b9b0f148bc431385920c4a21ec43d0e4e03426e1c04d009639aa6cac04b008e36526dec053045202326d9cdb31cbe0b3473b4db99dc20b241658ee29b670b241658e609b5f370475c81b31ce936ae7788dc1036239d26aecef1035a39d23bacd5d0ee9056e0ac815b1f01368e01c933c99db08946764d9f9392386a6cdc0ef01e635326c0c0f31b011c961e287249b1b05640ab814f1c9d1c86397872126fd36260798f70932f013c4cb4d5d9aba06bc0d68d889abb378c0d98d8c861f0bdc1874d419a823ef41e18faa9a830f341df8fb49a23344407580f31ab934466a080ef1dd5343e6888d9b01de03a46874d9b9a8a038c6d54d1181d603cc0728d10802f0f0c00b4d999d5236c40d98e5c9b1f374c0d88e8a9b1705740a88de49b0303946e94d7fa4f649e46de4d7982ae426a6bac3e30a81) (q (ReplayFast.packedGroup 6 0x347c1f1825b0bde262c1088f611a4221b41d884e91b66217c217847b0425139627285550271139647281390986149471b813711e2139209bc62d026d139609c84c311ca10cc2778e370d52399c11685c126c213947a94e678d52173427483b091cb13bc2928e370272130c25783e311ca128c12d86a9130707642aa48e58986149c1f1862d1ea6399c09b932713061aa427288f889df13c429284ef09da12bc68488e483b31b3436f835b03b21a0273bca6f148648c45184e6789861074993801a9cb74a2c17182d70b52182498a48fd91fa3b72726c377077a0e9a588c19d1ad508ae5888e1683bb077411549239246508a71dc4011a7d260e876848f1315084e6d98d5d1b16260c76882131d9d139627285650d9e3bfc4834e378272110471b48e5a39a23943404e37898642bc2aa4d2789da13c468494d2928f065c48c4329855e0ca40fa41398a4a251c71d84af1a4e3c4c12d86a90271349e29289471c763c4c12d86a91c6e149471d8f1301f239347ac84af202a321c44d84ef054e349a726c4ed1c763cb47894e41a6924a0414890ec9c773f148ec84ed112938de6838e6a9b730fb4a2a4947928e13b42938db920a21ce26dccecd1b72148c07e8441094536e64a3852710aa36e24a3cecd128e149c82849479d9a47641d888a108a6251a6cfc11b24c5001e0778006841f482410749a182ae367a46fc9a111bd1d8631187609c5f187ca6d4e138d323fca707c14f257934b60a78d2c9b9b05ac7864d1d82ae34726e1c63928311e4632287908b4f03ac2d3452d81ea14b226dc63309b536e66ed8f1f035e3b626cccee91ce206c46dd4139827206226a9cf0f268e3c2a6a8c60f0c2a11aa693cfb90712256268bc1070941304e34b8a168eeb38f43ba8f84980339dc500494781fa251a09cc6d10271217e6a98f0f1c0e3be478b8ea9077e04446e1477585963cf2390c0ef0e411ce67dd8fc91eed163e85890bb10bd14ce7908eed0cae3c52285ce151c76195c71744639ece3e6432b8f9088c33b5c71b81911e39083e035820f05760baa20dc33b06c9105601c919e87f34b3c32e43b1a0163c8a1bfd00b1e3d0a2e78f8d8303263b62010c021098a106a09bc3e327ed04be18c83748043483c097802106fe0ec409b828b084e10541fc9349278a23e21efc3e30e310a2e0979405076104de09783b10202008480d83df026e0a2c1cf4137825e0ec41bf8ee7278a04da1efc3df025e0ec41bf802108c204040108ee7250623e2230c4610f72163a230d01b1c1e0d8c60043f984fe4eb21d8c37f025e0f7c20d83f90d9e0ec439c9349051e4aec93043b18042406c6cb8d9901360ec412d80c0883700847e2428b8516106c9b7428b9cce0a2a1fcc41f1a4d0f7e0108463025e4a04726837f86e20f7c010901b06fe0ec49b587750c390f7e097836f0d3e03fc0b98c1f039d0dfe936812e8477044472541df81d203d46e0412f825e0dfc010901b07621102097d20f00420d8c1bf901b0d9e142c1cf864d0cf20fe40ef836d06d240ec1768533040203ec9da80d70c1600b4015846117e61c6460985691c260ab47398211103e04bc11d80eb1b0908ee6dc888d142d04be68c881f1b162654097872f0e56345c3a881c91e1d077e010901b06fe0d8c28583f9073e193436781df1a4e383c249853303f2035c847802b041e0f7c29b936f26d216642cf8ec304760d9c709825d13f217444fa45338042406c1bf83630a160fe472d41df8042406c1bf83630a160fe41b0839f0cee19e4600858f2036153c29981891dc64a6c6a881de98034aac73d43f98c9a4dac6e680f901ae00b41fc8c008a17142c72080211dce396e3f988f89c830dc4285c02120360d8c1bf850b1c82096c06e8e4d86c239260c48d969c83142c010836306c239047aa818911f1390677189251b31142e010901b1cb60d8c1bf936b24ce18742c18ecd1a8a1ab41b0836b1f360974285890a83f307e45934e139c263c82707c3df1db5382607680ef1ee1370e1108e4080f301e47814d2787be160476d4cdba32a52147a68df69383187c3108a5e929706840cf8d26928b160424c48c782ae057470f47758b063b32217cd8b132a1dd44c18ec11d9e08846e143899db238e40cb8d8286ff008488c901b08c6396c34f86cf0a7614d44a58cdb1c1e0ae40c48e090cfe184430986070712130c216837f128e006c4a243898c22184c3038431118e10bc1c4894580e202ac4a248f9938223e2707c0210a6a252c367869f2232336c2318e0920fa3d4a704c083253a3d2a66dd28f19b5252e3f9894b0a6a18ac2aa494b804214d42318499129614d429d8f2e9bf72f2c0c44df3aa763c0a166c2cd1bf537960eb861a9a5334a47924da79a8236048bc4d999d4634a46d586571365363e07280eb1a25351e1378f5a99b71a0425c8d7e962306746b040218fe600824d9cd8f1e2d252e78f8d831f7237cc71c488d9df2397417b8ee887630f8c2f782331ea50086010855b0afa0ec4940920f1b2d0ec61d880210af615d41c9842a90e7076c10348718322067c765486f87e24f2a436ce4d1e891dd67858d4d1de23aa46f28cda859b0b3470782c71c1106360a0884080430ec42b0864d0d9e1bdc0108eab031a05bc74484c7098a09c44a592c10855063601092ab0ac21934367818d07be21bc01083b10ac2) (ReplayFast.packedGroup 6 0x12620c8ccc319ba06446724d7d9bda33926b7c19d1af927861a289e08e8703246b788451fb21d0c9268c1a9bdb33740c98cae9bc7414c7f14d35895e408a68dcd1b0336068c6f64d1b9a36066469a49578b82255a268c4af09a10e9e1bb83bd25120e9a6bbc057125d35a66b48e1c9adf032492e88fc9a3b35dc0ce8e2a8e633474398448586ee121255ccd6f1c463b1a398c7311f3205546f1498b9316170412d4aad9be2380a4d0c9a11e220f1c78249a187960f1478345e9934227242f4434595720d145564d6d82be393a285cefd1ada3b12231c50b08c538061e591608bd33bd4299c15902ba3802298c3c1078e3e7a285c50b033e14ca28ec2230a3914be298852f011916862f085a08bcf179c2f44e039c063bea6b6c1931ad937fe11981ec9be337fc0ca819f1be137fe75081991bfd3bde25794b3289135a677b819d1ad1408e02b84c50a09407e1e5805a9c4b0f4c25041979d9238940cb8d709d37040474d4e23832e388a804d0091d9540560b5853ea01708cc6f2c62d1bc9104e20984d2a0133d8c7134df99bf22f8a801c5d125a642f471750018b9e0e542e284869abf189c9ba4aaf86aa2aba5c8c5550f812df625391f68e1f1c3c25391c2955b0d3455644cd8d061332577c44125ea1692387cd5f0e1d2ac65588aee95730d1455c8b7c868b0d3c1a2835315b922be5c888af06a62aea7f9c5eb23e53f8e06194f1018932d60158602979b0cd44ec4bc38d2a2f32540ca812a71199e11f83eb0cce19a43368fe328e1199e1f58f4928b21fc43338cb495630d4c1aa8ab08be70ac42f946738c4e3fd411f884d108a2f0ca1e45f3909e1a1c40385f30ce53eae325944097232ea41a78b0895d32e2c1a78ae895df2e441a78aee974f1a0c5d386871951210e1f4823f21d10996311824302fa3eac1f480b304c915261f4884306921522553c24304922a9a4dac345136923962ca88e4979b1a2c34b8bcc936b1a3c4da45498cc215227f2cf031ae6064c7654fdf9b063e5c0d18e3895730d141a48ab89fbb19dc2674fd386361b1a7e7c3190f99152633686670cde15227e3d25d1f631d0c4224a9b90ae445454d4bb78d062c1a4dac4a702fa3ec489648f3a0a62eda3a1d02122121d0a26bc17d11e6165a17ad42f05ea135a418c5d12599180e3168fc68b2f1b5c422910902fa151c2a286030ce226d2254c597095220c2400c8010cb1180633c86c68a9318042a44fcb8d3a489a7e4c3eb212a44b27e3c39327e53ef63508fb58c96093e310824e9f630acc34286009f57129ca5448ad8d0622b42e14fa98d424bba39fc6830e7e4972708c6d11c213bb67138f0303223b2a755d1b91de10a8611082a09abf17c436d4851a2822144552498993123b724b8cd5f1dd9250e4b889429a4b3aac7cb497192e2352c0cf8d249f4b13147cb4fa39ea201ac79b4ebb898a3f12023c04708793866340928f097210c26b1cd631c32065c75d49479c62251c6c3437d97e62d5c1be4b5d96ba52727cccd1d0e6238027c0c039220221e27b5c21704423d127b3cd8f01c636c24c5c3d726be262a118c23103d93d86044808109413d3e8ef94131c8d26764ce8ea88ee708843b9496792ce3c8a19cd2b90672094c09280348e3b3b747bb8d851c7a3e6c7c2887924b61c7204bd32b012d10161438364805b101401693909e9b3d9c6e4826f1e9d1dee084877a97331af43404ab397322acc7a64af782fa3b1a559cb9906a60d545594ad59ec22bdc1aa834d15a92bde57b834918313d8654193a513e51e0e3c182d49e9b28841a889f297332bdc541834f17312dd65ba8f4d06a246025bacb9916ea0d2c5594f4d95ee0d0c60c4e4f82aa393a793c1031e4d3d2e4fc850f13e1393e0b08e4e9cf305740a88e7890df08dc486886f05593cbe9188a009e5b158c7e24f278f72046494a4f219f7e3a4426c8fb09e3b468c786c67709953bfe5278a29068627ea76dca4b15220d2c4fb4ed79f2e3b4678f81a11b053aae78f819f1c713a5ea5c8ad9069e2de2747c6950d2e28ca6b3c34b13e12dfe30f862313f51d7e3af849895ff2bfc5bf834d17510a4e56c835116f1025e0eb8292812b025c04a88189ab708bc0464d2f9ace34bc17b8d5a99db05846764e8992624ab273dc13d1499399e92786791fa5396e57f8a2a9c83186c04f952e955b0d545564e3786960d4450c4c97aa4e2fe218ecc97149d04f6341813c86370c7418d4837a1aa20da47ec8fd1831385609c84330eb1357e70a819d1abd1bee52586fb1471387e76e8d85032e38f264bd523153123f647e8c969bc328d49188a469bb3088c10d82151e4d362e6c9826f1c19349e5eb83051731347e747943f1dad2eee7438e970b5a39c2588d2b12826046c6f049839b3a09bc73848fda4622f5a478c04f00aa0a9a472c69323dd0c6e18d808c90db435486c86d890bf49b46c146099622387a277cbbb03a110be2178f22807f013c01f44eb85120a0c2e644e591fa4652217ce3d033a3612109c61f223d076678e8e8f0362376209bc36906d6476409b41398c121854216413783b204dc930813909d613c447c4139827204dc26184af130504de09c84c30a4e38dc0ec8525026e349c7208d9683b304e42618e3703b24a6c3548e5a83b313bc47281390986149c2578e370a4a131410986a903b21392109cd8b1a22)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x190453449239b2e052499b814a84cb0d2413248f191e2248a08ec11d27c10c3e0a9830e8a6705842994caf82be39e2524d111149242c22d2c0091b4d09de2d282768bcb1a742f243098d220c22221c621088525be01b896e994719d46fe430f842e0c3a64bc6991fa92fce27d814897b308cc1754ae986321f621bdc65106f5258e0808e9b018921961f682ee80870dac021474380d637ac10346df87da336a298d3d3254211a21adc4fd09ea2f2a12ac3e92081010e29889630086341c002835b06ae0d0426286cf1afa35646828ce51a0615ac3a141e18d06400a021c86512c6001429882e905be09541ab86df09821a0437b804325760d9432893cc8087130434083ed0dee00146cb804f06ca0a4409884c9279a07841f880428dbf2ba44b1853107da1b7a574c963051521964b180050a620d6c1f685550dbe0a2a30bc4530931184e69083cb28b5168e0a9815d1cb914c60028ae90b4614c4367825506b61be495d85548a63168c12a800506ae0d6c57481890aaa064495d8ca30ac90a3e1e5853084ab00141ab828f258209541f681851b2d0956147800504aa0a3c96086130c2e3c9c08c860d288a258c5748bd90102365c432931697b3020430c861304e211949e64ae992c63b0a12ac6130c1a185c04f861906ae0d9c1b18e4104a9258ea968004851f0a3c00286170b460b7c309860d06ae1bdc4b1868109820a2a12acdeb04a90a3e00285a306ae0a3c1f68e48955f057455745a3800a0d5c2d14043808611742ef4121998632bc0ce8ce4818719f40909476800b00140618ae91fe22fca061cae906b2030a574c15b000a4b0457480571b9a365a574cae902b6030c0028bd9033203fc7898119067e19fc98b4c939ed6324a5f9d26d018a5014a524ae9800a2f640ad92c106d62ba4002815b2582365c43488ff1c392f662aa815b17b200146f88dcd1dd52f66002815b25820dac7618ae980ae365a0adc005273a056a245c7891a490d4e6f481b11b25056e0618005066a4f14a528716800b0d4c0ad80c3000a479407c816b026a0b04017836b067e183424584c927e5251e6ef891903663d02245c05711350016002815b08b100161a980c306c2056c14580b902b6015c14584c528b6365c061835906820d7c1b3836901ba064c755843508a611741108d111dc610f4294848b03863974787888d000910f6015802f29de035a1a9c0c306c210f4574920702b6030c95c835f040e44140de837121323f7c05c815b201222bc5598635188a11b423b894706a617bc5cdd0ed0ac52ba61b5843c891703243578d270db221147ec924d09162f62557c15302c2395a3b6c4fd0d01122e1828b9a887b056c66d40a98152061a1a9cae906a62aba0adc76d240e441471192d11ac6030c1b7837106be4e2c1b0833b067a4c84103856521da17bc64a9099220a43b490385ef086a53dc86380c30da215541f880090172122c7188d8703462fcc0ad8dcb1ed23d4469c826f0879122e64b848a8edb030c6b1835f1d521db47504ea99ac63c141ba4e4f820e412a711cd631df63b5c6b1c335018534e68268d4097e753f482f856117e6482c232499d933a3b520ccceed0332388c7034cb7883e126206ec0df29e2037264bc4511a2d278664b8c54830b04540c24427826e0082061c0c303120dc41b489e1022e3bac08080c5084e06247ff8e4e93c3030c1b483710312278422c450b8a1632dc0d081951a71278602b80c306e2062436fd2c11b2d045e1b88369103d030e36f8117018606249018cda8dbf045c1b3811702da47fc061818908b33aa47f241178186045c6b1836b0186168c08bc4590102020c39e81350966045c36f835d13c2410c12d90aa93c3116436f80570aca0dac0c4836501a6365a36fc459010204d408b8375020e03e436f89e10d9e1bdc80a49e18aca158c4f086cd1ffe413443f46df8102020c39e8f5288b3030c22c86df06d6358e0c490090dc60d1236fc4590186168a22cc0c30312479414591e506ea0d7422c83630df21b3436f805703122c9c6cb4459a3ca030c0c4828b23ca0dd402b835d0d9a1b7c2b28ca3031211646cb48cd81121cf22d1c18919b5104e48b8e1c8187104c1ae8f1108260d7446685a30d9e062437c8d630186027c36f8ec29ac73ce4209c8cd0b4606242098d630d9e3bac37c94a302324aec06244138d9e0dd437c80ff023249b478992bb0825358e07f948e919b37346f192cb06ba358c1ba45a38312168c07f88dd1e224b041ae83451199168e7b3835d1bc6062479c933b018a030c0158029013a3b0c04181ed06ba1b342b286df126a168a7b3c6e306ea06241a28eed02da4b2c1914d6382da0c8a68dcd1b1ac524561d786b6851f0a3c1b245058d46140c2828055122a095a788d05324d93c1e3d58d5705e13bf63158efc9e0b1f647504efd895e149498b85549deb153ca584ea99dea527c7544ef5832a068469f41939df23b040c98d6a8c133bd49e286089df753dc7ef46098c123be277ad1b71df13b1e9e08ea090e3139c48686ca833321c40cc8ea8890b3c3c2428f0a9d8b4f14750c94b00f1393e1a28eec9297252c6a681a31c0d363e6c78f671a9938e61ec89cc9c5712bc91085029af73e4c6bd819b1da51db64df876c9c4706546fb4e1d8726133a701c4af296641826f8ce391db206647cb4deda0a6) (ReplayFast.packedGroup 6 0x23ec0d681c905fa1d3c0e986fc80d3221c4458a5f138215a42ab8a6d1e6a007c11a80cb28423c5c7db8069298d08f62ad8559048d07ee0fd85910ab6156411e868325a621148848245048f294c8968a54848b1a0c9698845221221343e583e920de151c1238a62847b29745358a7708e23adc3f887cb242a0d8c50841fb8ad2092c122868325a621147ec81fb0b8629820fdc2450d064b4c4228fd922123adc17a81fb149228fa0fdc245079206040bf81770d064b4c42291091d6e2134373823d07d2212c3d88787102616dc0fd84739342150c78c8f091e2a12ac8c187251c0a352c1f6926111f107ee0c18a5111261a440c0817f07d223ec23981ad0a8607243a2867109561d3c51582fd0dfa0b3c0fd8a8c87930fa434191f925a50bd62e18a7a8497091434192d3109a21143e591091fb2170c53083e920de151c53d855714de091e31b84711e2e06bc21f424594ba292454b42418d064b4c42587b10c66174417a88d4841305ec8c8928d0a8e0fa461741c182f64644946854707d230d42ab8c408377135431a868b0b86216c42c8857227a204c3d890d10a8a4a342a386630bea0fa4619897912ea4b5c1048c46834f277c24341938d064b4c42587b1109a204c26a861f12fe25ec61a92d7189218cc2e886e911aa5024a1781a70cb100661f480b329f209141208019081502c6341877d095612b4338866d0cd24b4c42587b10f0e21344d789ab10261b9c341861f06be2d345e8863906123264123824b0e061bfc3f2819325c21fdc32c80b10bb60f220c9c47908fa146438885db0d6502de02281930b2215a405b85590aae13540bd81bb0952062476981c1251a11c48708c5510ba170a254c17b06be070494687f121c21f2c42e93ab18aa12a45b341c198da30cc0dfc68b04a906ee0bd8ca918a2276c4eb8c6b251a188423887f11e2e3edc40981bf0382424c28e94ca816f164405b855b0fe62aba05bc0b70312248c998886313c102de2b3817b0e8e05ec368835f24fa02dc6428255187d02de93e817b086a2604253919118aa2d9c5f58b3f0fe20fa40a08395227a06eca3f80c7194221fc32480b710c64cc449140b7816e232c93f8ba88e8f32044c08ca883e330ac6548c6b297a07c45f344a988e248521d2cc2b19022f9c0d48b62816f05ec64291910fde1a1434784a717d62cfc4048141118a0ac405b83c109521d1c66584b120b60e9259fcc8517d6129c8a49190955f2abc1b18923266203746cb4aafa4fe248c0a584c1155d064e0c9859782f6084a0c9c591008a165c2ac85570326121637983e9090a2e9c969884522123402379cc53186a1a0c0bd9309251912161ab848502ee10f22cbc61f0b2201143798b3f0ab60d840c481991a460d04552884522122e6433184a70b2e2fbc2388bfc973352344714b3f832605ec59f8ba725a6211488491912026310259fd27f06ae04746fe46f38b2201142b484c126621bcc2ad83610312365c557836301b92abe3678d970dee498434082df08b1218e0bd8d971a423b3c9308e3a8de71bcc0c9c17b03260d342428bfa8de71bcc5f48bd120de2efa379d3310de62e9c96988452212404c62087ff82f64642379c567086a49fc1ab835f27aa2d7421e817724c642a4242952b0012343c6298c4112f62cfc28889b31b32144c0f987d4890b0fa42a390e1109e2a949698355176d0116022823981721642022c239098205b402241aba1b6292452941938c3e2a9442291090a8e15141f486630b2e2fea0b6c6cf0d3e401c1c882b6808b08e426085690b2205b402291870d4646cc1c8915719ca33740d683ed199d01169988567008a06246cb8d2124c211740c9863505321bcc4ca8857222a4b4c331945e832706245308a7b14a206ac0c184011d9d01162b38435266227040c98635053237a496a8d9728b63484930845d06be1bcc26e8857222a4b4c33190d110b641ec6cd863514921ffc52a84850356057ca1a825f0089064e54c8a6114f628fc83481410d0e3a0c51588a506ae35220b6c2390982064c8c386a3236605b455781890722339466e819519f606b44318cce95d311c466a439182da0e445cc4aaf8da22f2c29f499982f626641f4849f0a8e2f3c0f88c109333127c61f49119a5639542008e50832716442b382392662064c0c485910d5615a46cb945b0c263484930845d06ca10146cd845905220d9c6d986c71ada324c350801d22c1064e2c8823926621aac2b48193022a4b4493190a915d21b2c36386a1003a30740048d0f136654cc6cc91d9155e085c700952a8327159c9988192887b352422c41938d56365ca2d86131a424b0422e835f1b3611641ab836706d210f43658d6d032637fc2948f6b122236cc8b049959482543c52244e19532298453d8e5b09c228aa14cca5f2a1e29e211ccdeb0b22331c33b86c30cf6307c0b3823909661aac2b4823b03124b4406d92632152343c8ec836d06be0c846d5810b09ba2d749b48d8b0532260c1dd8fe684771cc4690945b13321f84395899502561c8c11d44ef81f613ba711c7f1102650826fecda70312498c19a8ea09bd7164466386770cf6307c0b384b31b4e498c1b38ea09bd32a944228fd9216251e434b8a491769369e66d92611b2d35f6319947c9ac73b9c6cb4d39978e2e2c1828c6a9a4f1a2ca8e492399b649844914d118c6a)) (q (ReplayFast.packedGroup 6 0x310463f89af18f254e431283e915021654319884d103212b425586e700322bc211ec17b094e4644870884f047a2efca9c8b70847b17cc5c39085157504be37f8357025e04cc49f41fb93fa3fd451541c183fa36620dfc2390b2e09e200fc54d003d06ae31a863b1935037e30f86352162216c42b8813222a196c21b8aa4808b47dc36b401f835607ec02281ab003e06fc06f8591038229e4527818323221fd48a089fb12a628f20e0c55b07a212fc18881c114aa1bf453b41c18ab60704341868f094e41bc11e8a41282a28ba0e0c1c114d5037e0d582b70d9e01142c881670d3e469c0df818918f648641b182c301bd07061cc8a891476129c3f78699139d06fe1b081ab803e06fc0d581c10496164217ad231145d02de19880b705df060c520424b8aae092c2548a95149e29b43458246849711cc54c41c1835606fc00f82310a3a2f6a0d5c1bf008a007c12585910aae070417781ab14be29b454884711a0506ae17a8a5b138206aa177c18914c22944537818315d22a4a125c1bf008a132400f824b05de29e4527818b14790bbe022801f037e1324177824a85eb292405c42ef85de138431a8de9132a0d1c17a950f1435138651c8a750316292a125c2ef09c106fe00f81bf0496164212ac0b714b628bca648a5c816f292405b424b8b4a092c2ea855714da095452f45d58b4a092c2ab835f08fa1374321813d13f2199c535424b9532092c54945a58462102e2058a5f14f22a542538e6521c221742e18a90881708c40bfcd27081605fc42b90b08563344411d85f50c3e434c53a423ba1b606ac53441bf8b22011425f86d10efa132400f82ef0a9206fc52f8a79147a28a42538141056239943f790e1248a2174972902921e21a8431a8a86837f007c02284bf0da21df426482ef0a9207040df856901721aac3688de904760d04a7d816702960d7c0448081235218040189367117a0cfa2a4ca7b1532298451f8a2b0d3a129c75b868705621fbca0e914716362a320dfc1bf0b210a6631a8298881709e45488bd314e90fee3458697147505fe88a90d10732486c0bf43318ad206ec10980b714b506ee54881bb152906fe0df92d10da2011425f84c9003e15a48ec835f06760cf426e8b5d0d021a2420584d50aae13f427c86b7124a36cc39890c707f6137436880b90ca6186c4e093f10b32167c6878d190662411c6ec85a4866318e419886ef0b1e216c83d8813137a197466285d5203d102e05c86390462092c14c423194f62a64530906f152d06fe0df86d1008a12fc00f877d01721b448ec833b234e202496886a10d120d7c26e93f108161af4118836d04ba3d0420dc9e9028227c2205c9c10d960dd42e782950b1e0cc65308a3f13fa210c54641bf808a007c2b482c509921c0c1ab90170b3a0db405c8ea31c6234346c48d78803f007c0df81fb8ab216420dfc04503f606fa188c6a50c8e410c2e685c506c61c520fdc361003d07c60be8548838312fc3be856681bf037c6cb41bf83121324491419fa37a07ea00fc04506221644198817b097e13241c0819f0816155c4f0801f037e07c200fcca718da0704841801e88170624491419f82f60624177840b23661df46688cbf033e0d9c669440b8816266431a8c2718fa1f3c8a9440b985a237c57f890919090cc62c8840b0da212fc26489231b4e0cc40cc440b8e8e12fc26487e50aae1b441af91d908364f9c34084fd081637ca3f2c74709921f94205c3411296102ca8294a513891f96264880923b23a849308df28e8f1b4425f87470efb155c35191b301aa059c6ab85068e8f4b4405c874706822024368835f08362d748d386890d421df45f58c851942476c5b3477d8c6a08d23a3d2d110121b441af91d908362d748d386890d421d1c8d882358dde215c86882348e8f2fac6428b67194205040fe8e6886630cc43b643118b220c443a3804485df0c6417786ca8e8f13240c48da70322336c49184fd239a051404080c485df493c18c86790b3a0bba188c31100891c0e1ab91de86230c442c8419382f6084c62986f30d0610d49698193108a3104884919088170d5c6a48ea0862302e430f84c902f6084c0e087f121c21b9c42788070e06102c1888c528817187c1c083e9081602b43a383571d411d1e5d38b1e8e07084c26487030dfe2e1a381c61f09920e041f48a490a8e1fc487086e7109e102ca9c80b315761bfe1ab8e668dfb1a0c8378a33148a539c4f845db83fa384a123c183048d09564fd862904aa0d7c50944a988fa12a434186d5108a3f6427b8e768a3b11cc23e813d0953293423a89f888fb189c31289ec88e72a5c5308a5113fa060c341834b1de50e6652e8eb714ed0c2671b94e313d50bd65228347143d09563208666848b0914619817b251a438442e92531779091e94690e110ba51c2122c17b04a908e634586831fde4f5a11ac17b030107ee0bd83990303151c8c883e9187d05fe5308bd314a9032e912884c816f09e45498bd321ba2c848888a7514d21294878855725ae2a1a022c045047101a60bd82790d062e52022c045016e07ec03485910ab615645368f3514f244b43f887cb06c648545094069952a2a6431a82990b86216c31a89c114be0fa442b90d10a8619b464c8547095619c4331818102fe05dc42c87b10f0e204c3e586e721a61a2c443888b0ad228f4184806908e6) (q (ReplayFast.packedGroup 6 0x29644fa83e9094e060c2a5895284f709ec51c83b5081609ec2ca8623081a0a041b18317205e28c2214c33114c91036206827b076a10a4034c02106c228c45198437146a156c0c48068886f143c85944298816188c319840d076a090c13d8595146652b420cc80507d63f82206c27b0d91102e13d89e887930cc44f9427b87560f241da862b13f207f4124863f056a27dca4385b50ba22034420870d036609ea1e4c69b0b2a0ed4315824306c60c5c31f81fd20a60f24314840b07d21812205c2b50e1a1e2c8a0827b05fa06cc84543c983fa296c52e85b5214650da1dac361090e0d845168361149627ac3158a4d10760eae1b183168733414c52d438588de24f2198c62b062e064c82983250ad20624198828112b212640c18ed286630c940c480210c7209240c18ed50a1e3d2c52a82970885064e31c862b13f2188c0c9905314b9064e3e887f10fea45040c94323a1c21c2c3ee91910ae206b4890431785620c5c50a42b18646282c1588281140e13745018429141e11dc0c481831fb63b4c6f68a128563280c50082b50646282c2148a0902820ac4508850f0662483c66685e486630ac45088323141628242878a0114060ad426e84290312060c66b85e48563280450482b1141a165425381410d3a280c15a8429105e487c3c2850d06610ac65008a090d3a0504158433185f60bfc13342b18c8e280450185e12802279496d81ef00d6458c85582b086470c8c5048a03085223a450043239406060c26e8189062e28542ac8edc862f3cbc50143158c3e4c4a188c1f505d90c2633f84c105d90bd6035882c85872a6c87f42b18696528214cc34d15ed09561848efe849b38146c881af1be9092e20c840d0c35091e0c48edd048b060c646423d8aea006211dc20106e905fe0bf83b0846b087c79b42318a6a0062102c4b7040a23c2109c3af0ade07ac153860b01022c9a104c1eb07a64ebc49484b4837f1a443a241bb82ce1b1a0d5c2f5148100662a78018833f3b1c0cc4193849248e43378c98803306ac0dd81810032007c2bb83b1032615dc1b183b1037e3d5480d854d033d06fe80d84910c9a1234249828125fe05240a58087006200a42f783b501ae06fc1f2846a837f39bc54a8279151229345088a7708fa18e42ca81830492129c9ff41938aee406c367869f18f652240c98497092a1ae40df84e68327537c0c941bf876606fc018916a837706240d5c3610031067ea6f88f907da3bdc0a4419387da05240a28e391965060600f857700320d84a80417fa11e117a097ca7b147e29bc4768a8c81bf0f9c37392ec816f347478440b1866a0dd200eca950d16091c52786f5019e548200cc54d0032007454c801f0aee15a405884af025e2a543458a9114be06ec0bb8f230b860ec40d6885b10b20fb451e86e710261e1c71e88fb0e8a35e2058c299152100762a6801d0032007c2bb80df016212bc05b812f80be04ba06fc0b108163a3c0bf80df063e0c844b582b081bf1b2c2e780df149648d453a818322a505fe747847d06321b2c2e780df14b6292c76d930a81630624528806983063b7200ec019003e15dc23e8069003a48bc11d8a6115262a5c1e48f2306be06bc7aa8ddc803b11f411d801c80d311b4034922f23a209545308a93152e136c54640698926124400e817f0d721b2c3638e8f0b9e1a8406f8a8714b629d451c863b21ca3ada00ec23100d2152200cc54d0326006400f857704120074058819f095e06ac0c086a91a6a14041d5849d247a0934041808106460dd48ec84e483571b4415c93150d1209120cfcbc3048902c691780b10f02067a058c49d010203f40a4845e803b12442498213003a12bc8e880b1030306ac0bd8181189a2f8c1f4897c830308d442c88570f6243442a383e9188e2e145de883118a100762488493042605ec0c087ef21c21e1c42e801d178608d45f18ba118fa2dac13c42358c6a170c8148be6803b15dc1ab801d0161084e35c83850d8e1a2435081ab0469082600c817b18aa329c1048c6d251a1fc437390c11611082600c801f0aee11b462a84910926084c6548ca70c420fa410484af23a202c45f58ca117521744182823d235a0e0420387bf2142462c1af8b66847b0fb4281844f1b8a1f6447c420984123152109c385041332142539085161100662a68018837f04fc5ef40198032064e00f85772a0104be49780d507da3c1a00cc01f0aee006409781bf08da0d7c0c986f3189d064e1f4817b0a8e1fc43e5848518d248545b0412f80d204bc6bb8f0701a904be097817b0412084c870884f10ba02949298c312a722e22097c20921c2213c125820921c2213c30f880717262e345c384a713622aea034c319025e1b2a00cc01f0922124c00c8385037e007c248849300320e1425780b10586211488485770ad2064c0348c4e832705ec2578fe9032502c62498491179602c418a831712d502c61ab870306ea47d40998d5a8033007c2bb8493092205ec00c82390426029413c86b921861b2c60f8845025e1a840588c3b2a722e3a058c4a7093e17c42fc863b1f962e7200cc17b0ad2006411e8c4118fe02c4641423d82f64644870884f058608f45df906f17d10b0e5d392d30497313ca9c8ba2847b05041ab92fd08790076260838f2782250a00cc17b0926124423686ab0d721b2c60f86890d420074097823d1726) (ReplayFast.packedGroup 6 0x2c745eb863911e601a40f88ac480f70da437180a506e20d8c1b4836d008a01ec3118acc80f7029414a807b050200843718be7179e143c78d81831daa08ec4048dd70362474a03dc6e3014a2c945e38df9049218e491487670cb901161b6836906c60d84022807b0dc62ec203dcbad03822ebc3418b150c720a5403d85d1090e191c3529237157907061d98bac823f41c445140bb80420cba022c36d06d20d8c1b080bb023e07040228d0b073e0ece8d9818c873f2ccc56c8b7928a6300a022c281031a2b646068b79211a0d44313869d0d0e129c022418d8d3e06320e0c0bb0c561a7c1b68361184e0704157c2810319070605d862b06c20dc41b18473137e309c56e8623166e08fc0e08c191262342c481939b180d070659b829518f6342c60381c1065e08de29580208383033c2ac814918221e440a08cb0831b0084363411f81760db434f8c1f01760db434f86c524320d8c11b8063277e173c367811f06d20d841b881c105da0abc3e6848723660084599818d1819070690c91b303810c4680d86471bcd070601084c7182a3034262842b0282292c5fa81c31221063e1f68d96817707041b18361052a02ec81e8487031e0c42197c0190b190c467ae81fd166a2ccc34185d10c6642fa0c7c3610176121c81e837106c60db449889bf0e32063c1408d0b05ea21a427d8855073d0bd66b18d292a663664a0985ad05ee0ecc743418f86c207041b8836306d20db405d903d0dee24c40c789bf090e05242a0888d195e0bd4188820126924e0422e899708b23484a2d8613080636cc108856b129245e2188c425090d0bd66858424831f1c6424385590ab60cbc68583b705ea0c44010818e86230c44243439f873e3312212cd9903fa2cd4599824116590e7e6df8c430b5a07f47be86b116690cbe367855929110c465998c030bb6303217ac487166a36b460281fd019e36da0c7d5331a521ac466240bb86e20d841b1836906da406c32386a5092202ec2e29417293a00bc67482f481770dc41b0836306d20db40e080bb0d4a191c80d8491126226fc9df83110d4a191c80d86d30b9a2fcc6cb818f04e237cca998d99111a26cc5ba82f70ad63a320c7d4130ab2063a188d49d005e051417ad2b11b2d02ee18882eb05760bcc1f686cf0d4a4bc411494170c8e173411b82c52036124403193bf05ea16646f995331b32223417b8d9d1cc63a0c69888a504c2068404880ba85eb16a41bc82f4862308a4a0b86a50c8e08dc80d849103d2166c031832f1d420c42197c6a50d9e0b8483383ed27ba0bd64a78d96845308a417a41c186c20cbc3528487207a0da41b18371073e1b8c14a8c2b166e309c0e085d1018e20d21cfc32f0d4e0d8c4df8148865f0da41b18361052a0cbc1cf901b090e1b8c6158b37184e301c0678424865f11f419786f907da0d8436780690312045e1b483711dd6258c08b432f88fa0d841b183ed090a293c1978116890b26fc42a432f8202309c59b8c2b126226fc56e8c5d1b7a20ec197447d86d20d8c1b0837108fa121c2428c2b2036191c24882790eba03247f88bf708f626cc95683e107a61712242c37106c20d8c1b4847d090e1b8c80d864709221214613901b052a24c456e8623047e124c0108c110282474c60c92d9180e033c65887908927309c1408559180e306448184771365124668580fb01ae1174015932888fb0da41b1836108fa12163718b3688fb07f42d5903d06c60dc414a81c1018e08046858835073e173c22e8ee9177606b4759447386c601c403a82ac889f419c4c34443a3524b0a0c0c5790aea060221ec69f0d46158a21bc4af120d10a621f87cb29811036253914c8817008490c43b585320ed483b8c3e876b102c5f783b5069a29521dac40b17de2ed415a83b5187a1a0c206949714a910363138ae0876b0a641da8c410d3e21f42058bef17020d1c3438ae10c4e090c9ec8bb488170ed41b08c40876b0ed461d43c9a0f2494a1dacbb514aa43fc42b90d127ad0eb600c858a86630d348188243075a0cb487095028533295461b8331187e070c2aa817b076a2fbc0c4829906d63a921dac36106621554796433195c248ec1988c41187618d43158c3d0d1629545c08005069e3f5c7cd835917dd0cc661d8a550c5630f45708bb506620e6691d800486630d8c80d8b3b107630e213dd0f10349064e9188a1680d341dc03484350662241413d406987320cc413d8363062e18ac03492d914c629ac51884a70d1e0ad44ff941f0d0a2872034c399066218ac0348279147229fc53a850f13ee254ca14921680d301a41cc8363079101a61cc833103260ed4034419387320d8c0c98316876b09ec32386a506c60c5c1cc82970c4609244b4895287330cc413d86a506c60c5c32383610c5629345258a2d148a27ac3118297047e0e6452192d9148e143c6e187db242d0e661b089eb04f60cc45228a2d0282292c3158a4d06c60c5c80d8435036a1dac3c381bf143227fc2b0433184f60d8c18b901b06c20a042ac83311496290c5238477120227aa198c27b203615641408363066210a4534433184f6406c2ac8363062e060c1988a3914fe422ca7483988663060c13d86a506c60c5c80d85590c8e0cc451a908b20a61e741278a5684f7102c1b1831704f60a045338a87076a0cc43a48a7d037a156477a440b84f60ed45398a3720a6)))) (q (q (ReplayFast.packedGroup 6 0x8ac7b488111eca056443c87290f660514935802f09aa3ddc27d84ed1ede3dcc02683c1240e073c88280e101f20c2c7c083a9266a324a185c43512ca3ddc9cb84fb17c109c63a9830b0fc508ae11580d91de108ae7bb85791ee9087e1fe840126f635820abcdfb29ed054622583d081b306f406c8d5d1b56054496088b5045505467ba81bd01b236ac1f780d91cea06f46ae8dab1eee22d470b810f22663dc41d280a102ae01240a88f79043e53aa0a8c0d9037a35746d588b51c2e0f7c0de80d91b56357473a8f7722663dc4050815702a2043c391872b0ea207242b4856b1ee605d4360827109863dbc95a8f6c843f087c10c8f3119de3d121efc0d9037a36ac20683df1eca06f406c8d5d1b56103473a8f7722663dc41d280a102ae013c02481510ad63dcc7ba84c523b2385c7a78f6910561cbc94991291e624cac649440d806e0fbe9608d6087bf036473a8f77037a36ac6ae80a102ae05447b291331ee20e94024894d1e6245e46778c92874b0f2c1df83c51ee63dbc7b6839f88ba13a41e840d99eee06f406c839f07da225c931822a873f03640de839f1d7245ac8ec8374873f0e941ef84fb1ede13f426a80d9035e37048b583ef073e3dcc1e0804d081a071c714440d9ee60f04088918287df3d941088c93044a1b740ea820b05223de42de932887bf052c06cc3a51ee606f4014810d0226046c44b8eb9035e37040ab80d908a611747b88f6f0ad601341ef92ff0292385c7b9808101ae0a44649936287bf3dcc1e581131c2e04341ef40d982363ae40d78dc1037a044c44b8e17021a00a41d28f7301b2020407e8f710ad60f2c0a483df89aa460a1d2c8691eed055e07080f301b2114c7b8415182a2055c73a839f87da385a1a2c10f25260b2ca7a43118592085c6d14305842e492217ec23f052e370a17dc6390ba22004a3f42f98c9243b430d90eb10e50bd634b94be855f07bc0fe90ed193d0a660e681cb011909ce25786a30a560e448d6423b80a2365a00fc01f0b2507de2928b76838319443258852836f156419741178a4e04cc77b407b9b760bdc6ce40458aaa3ee201fc07b008a0db41b4836306e2045c34f862b2366459c5ee8267007e008455381b70382103457541c1869608ea0dbc2b5160231f45af89530d3a050425388c2823f14ac2ac858c822f0dc408b836106d23ffc303839e822f0d8c08b81c100f60114239836d06d20d841b88183023e2d8c0db949d04524ac458983051d8106de0e0837106c20d8c1b4836d08e6011403d8117023e2d8c0f98b550502060c68581f716b606dc37c845f068a2d7c94c83df189506de1b181c106e20d841b4836d08e6011403d8117023e0a040c18b6303e607dc5ad8b55095e1a9c5a38273053206dc0848f611c4a2d7c28385d110aa3b7a14ccb5b1a16148c43482f484e72d5483883df036f0dc40db41f796aa0a04353864722be0c4483881b78312267208fc29505021a9c15a824924721e743cd907b0f0e48a40db81f318be07dc13981fd18ca191c8af8311023d09ce15a829524721e6c3c382490f3a41ec91481f718d61a440c182fd04e606c40c48e9883ef31ac34881ef045234e417c41f38ab2148419741b784920ad491c879d20f648a40db8c5f0a4200620dbc249056a48e43ce907b24521e7c3a590e1030644e42fd909f031229b40e18e9d05ee06da08bc11708fa0abc0e0804500f60ad41b1836106e20a540c181f303ee2d2c6388c8124721e7483d8299004231f214cc64d1f8a228c37b844b18fa18e4a43909f243a31da0fbc183056a1a740a084a7265e1e143eb82fb242e0e9425386af0a1e507c5aa41f380f611cc1b183710ab602ec96c832f16be31f464d903d241e39b208bc47d055e070403d847306e2045c05d80190a1a31f44628a90822f11f40e0804500f60ad41b1836103e6045c1d241f396aa31c40c192332321045e23e81c1008a01ec15a8363052a045c28785170a2a2d2c4d489a5049248e48a6879d0f3e12ac256907b21c244e42fd83ef213e49d40f981f7108d045e23e82af0c9a0704022807b056a0da41b1836106e21b3c2488b4b24721e7c87087d105323a6c0c48a79022e1314285449180f61a4402282b50282060c89084a7265e1f5a23ec37106d20abc1b0864d073d10960028edc873f1b3c37289630312116403442af855e483c1b083710312358a157c47306d20d841b8839f0ac200642c98189055e154403487b91a750abe1b0818906e20d8c0e0807b008a0da414a8183074a10941578b4516960ac44da8b12855f0ad412482af1079109608e8d62876f0bec35784de873f0dc41b08363073e0d8c685837108be2024239832f06c2266a1cfcd0b0ad215840c488f90292483c044890312cd0d162b4896720e239ba157c79d0f3641ec3c3922918ae31ac5c581bf828206fa12ac34504a908ee78193e31d9620246f941c1808a01ec15a83630e020ac40c6c2b50492453433181831fd620f4422879f0daa43842fa913880f701141b1807b031a11d454e8acb04921a0c3bf89e8831b0db40e0818d014907061b691b280f701141b68363052a029403d869f0c562c9460f82490c561a7c1578bc71bf21dbc914407b814a0114239836906c60dc414a807b01761d745928bc7049248a43b490d1200a060c1f5874c81770a042ad80ba80f70294022836300f6) (ReplayFast.packedGroup 6 0x2ca434f8b3300422cb436390530b6a2cdc59e83191615154634f8b3300422cb43108eb721c2213c315924f166e2c3c58542738b522cbc21a86cf166608dc80382b70aa212bc2ac82732892406c42945518b522cbc80385cf165a16f4594854d1016154424345bd965a2ccc2d48b2f0c562cdc30f90070b9e388c75b45b5908a44248c8817b056116a659984770c6e1a7c060862b249e1b0c59b8b0b0b9e187c97c8b3c8b4b015c88641f981fa07e22c8c2372431162e2ab801a8aeb297c0348a6080370ebc00d456f8b0608c22a8c5350d421e0427f8c1e8a971a8c06a823d895e46cc1c888888007000c11e4075800601d20f9c00303e50cbe001832e8533000c14c40bb800602ea1d6c003075906060018180836f000c0db401980060062118c003046115260018fd28a5f000c35a44138006104a294c0030bcd149e001852e8673000c19c431b80060c6a291c003162114760018e468a2f000c2ef433780060cda285c00313a513fe001862e88af000c22b42578006095a279c003270513c6001901889d3000c4aa44e7800624fa24fc00312710e3e001838e8733000c49a42a980060aa2198c003125508ee001891a83ff000c48b41d38006417201ac00300690236001808c833f000c264813113c501ce7468e5d0ad63a2a038c6830c3e1b5442587b1109a204c89e85950c66174446a86e90d1a5024a178051073219640b083e5279e20643ad826b03a607fa028c6330ba235f49808658809f067c692402582fa0cc2001d1a50005008e1778562800701cc0388003039e08ea001c49f000615e40128023009e01440c3889a8007008c0128187000513862be85831f89137e78c8d6f1c650fe631a83f884f71baca3c827a89bb3f045478fb2897f407437644b78d2a517225ac29701b1004e39a875b0026050a256cf7f08723df2254cb9b0ac9000e027805100063a540d98edc893f469411dc04f047511ae36f83b0845b1a6c45b401ba4860f8c876822d0d521924a1d84af294e05a4046801b054e034c094401b895e529c0b4924321da08b400d8d5102b50a3633d90ed0c9222a41f8862d08d6186c14682f8864f090c1a58851064d124e34e8b7c892318b49fb443f8c6e0f9c238843e88531904067842889032aac1a58b6e88fb11f45d2848120a62e0a240cab70e122dec513817908fa2e943b880b307fa1b340f881890c62511469f447d96da1c245bd82b50e02289a11ec579047911ce3f8885b1376150a22dc15d01e222ea206c1830fa21e844bb440786d63a9a1efc79d0f3644f43d8930687330884112865a85df426435685530c560e6403483110aca0bbc52e8a4d0cd62a5a177c3df095e0bbc5308a510c4211ec1f487d10fe2442437388130ff2101c2b683810a1a46b41f68915151a250444042ef8c6a170c42d82ef14820fbe1f4847b13b90bbe2e18857200a43443e882ef0a8e3fb4a2f43df94962a4c3358a5a873318ac1cc41959da63e4c6bd819524da3c5a1edc0f923c90c460348a8521323782187ce7f035a3c02126c8f907da0932115d23b03bf0d8400281891335068688e926b0d4e47320add4d509e2483a060c525004102be1ab82b91dc101de453856280eb14e41ed84d3273240dc9d8405582ca014e1f68145057a0bb2013c3e10102209c7b08bb308a2186a00acbe50255000e44880031b8e0d9c0018dc7002a36c46898dcb03420db406c825f10d50056001836f1b8d000e01380031b2601446ce807700a601ec69681531b76085c3ca4003815e01dc029805100f636ec10b8d9d02a601546e8807100460024060807507fa077c39d87af0286000c00a87130706056c6e78db1271a36020efc02700a6014403d8dbb042e36740a99356815f009c029805100f636ec10b8d9d00aa37440048d13006e01d46118875015e227a03ac3bd0782373c2638dd6804f009c03a82c504560b140ef407780e6009403b82c509fe01dc162802700ea0b2c115c1ed1b6901de0288d9d00aa37446ee84d91bae13540298dbb00e601dc11583110f260c3c35585410aea376a188c0551ba2374c1df805300a201ec4308d9d1bba13646eb8dbb042e054c00488b3225236c42be891d0902249a115c05300a2367402a8dd11bba13646eb84d51b7601cc2bd8e850d560c3c3c7872b1c1e364c10fc4c51bb5077e0398025209d056e0b580ff039e15346ed4159a582116206cc0d91de2056473a822b02b636bc75c836f1eca054c7bb80f9009244141b591e51e264b041858f691c2e3dcc6b08f711c120b2401c8ced07963de47c08c930dba0a440ea852882b73ddc7ba80d91de2056473a821f1c2e053c968822b240e06241ef8f6f02b6041c9e08faf2266523c6b08f731b823d9438180e307820d140f68f3082b7036477881891ee2056c1af932082b70f7c7b783bf01b23bc40ac8e75043e385c0a792d10456481c0c4804919e2077c1b7836b271625b419d8f650e063da4453820702b60c447a2421f87be3dbc06c8ef102b239d47fe88b5099213147b88f6d1ee6259410f91ca87bf3dd406c8ef102b239d4115938b23b225b490392d109aa13a427c84f31ed20dbc7b981571eca081c0aa8e171e8a324c16482f70f2a34b2089c11322d50f462dd845b25490e9616f86808617114c3fd4159845605647b8810711b905661b593a31d720fb470b8165037a)) (q (ReplayFast.packedGroup 6 0x93c3d583930aa9093e10481c50d4612bc5e586d1089d08260e286a3095e2f2c36881eb111204d48a19166838f14941c987ec838b28d406480110d0629fc0dfc3610b6e2a120b6c5cf2859044e97d90f281bf03243419467146903361b08a8480c34fd49798398808b0c54177401d819a05b4238804500c2007486e80cd02da11c40228061003a2a5c3418b1f20d2136c4268a7b151a204c35489fd06063ed418b401d95320f9c00e4061819a0ff406f81bf01be0ff408985350b1a16240e680608227011408980df0a6a159c25787ed0efa1b448ab824519b1044e06f8535019a0ff40e281bf11121fb43518535230e46cc6ab811324ad071606f853508e205b40668621038e29e43f58c8910b62a2c40986a11309037e022816d07ce18dc06681c501be14342928209049e29c43f58c890852216c53e8fbd062d093e25f865f1a6d08261f386370c422a1453d8385051a34dc2b68765151a0e5433087fd0b9e1a8484e88190f96204c13640df838a0114238816d019a093c146839504d629ec351925713aa18841fe8a2b00ae2cf410480df10990a361f386370c4210ec3e387c50f7a445441084090db6197412f89fc84d70e541d085cb1519093e0e381c483e7213442d8704838f43740b641c588e201140b680cd15320044443888b0d560f9c31b8621051a10a496f865d062e173c1118a3d0d2e43fc25f885b188a0f3c3e581c7038a10ec924839519123eac545404583e6030434f80450d8508262aa84d2808b01140f9847102da18842e79421104a42841b18317147a462c2f08a8a808b07cc06080cd07fa011497b82b7200e142c1b78018808b07cc060816d019a188402290070b9e508441190d10f7a0822022c471019a0ff424c804484130f9c00192e111b6150a0f9c20908e22a540f9816d019a09ac15882fb14ee093c8f887c6849f193c1f3863708760e8454486a5049d0bee1fe8559093203242aa8f8684d709ac53b8559019246fc5a987c684d70f9c31b862105f62a243e983a108761f243e290a110421b84135865c85f71a94323824f849e23ba104c3ab04121a0c0b680cf087e54c43e3420982da033c21f87c5104211c40b6830313f507ce1fe81f309320bea0f9c16d019a07cc0108363062e033c19792671bb907ce1b1831720361a9c29081f30396499c06782091ba511c6034862b02da03342388a9707ce18dc2de41bf837e000c7dd447182da0f9c31b80cd13ba1fc442d84f7213209142a342fb819a3eea136cbc9062d018624e806107c23c720dfc499128a09ca0b6c1bf1cee05b484c8a6c837f05b40348a6c82db05b453586d3019a0ff40df849914ca486c427870b0ae615b40de850d0aaa228a0dfc1bf02da29ac341826d0ab241a453141bf837e09b65248a6e837f05b453580cd0c420d8c80d831714ce0bec518416d82da29bc13681bf1d3e287434385b7146106fe0b68a6f0c6a543c531416d87fa05b424c8a650f821b4c2aa416d88e206fc11b901b095e05b477b4471837e03341fe802104da11c42c4858d020e12741f0900688e308c42c28fba84db06fc06683fd25ed06fe36983fd149229bc06081bf14c6156424c8b9114c906fe834868724322872066c3fd08da256423881bf0da609b453780cd0ab2008400f857908da2564010801f14c628c49359518819b11c41368a6f019a0d8452140cd88e209b45378363062e28c480d8a67037e0ff44ac80cd143a2bd42c88a6a84db06fc238826d14d61a0c58f847104da3e84535426d88e206fc284826d108a3f6487f8a3084db09b450e450988e24ccc53183fd1d3e25620dfc47114da06fc37590991ced06fe238806914dd019e31681be80230c44541400f92c6114465b400d80920874165800d0022019c397800f1fed11ce6988d13036235321f7c68308e61e642e783ef0d1e143c36a83238646213a239c6831072434488a915122550fbe312844114c10bbe1778a79148a359c52282ef14f228cc15a8c2085df01a48198a7a851b435c41042738b0a0062109c557295507ae259850883c30fbc23941bf87e223820d3cf9b1c7a068c6c24137834e2cbc09b8b2d062e09cc28788c51629069e0d38317031205eca8881811db9069e4ff8b0b03c2069c595855b167206fc31a8b32837f04dc59682a30b69069e09b8b2d07d60c5c0bd931f0fde1e1c09b8b2d04e606fc58a4137826e2ce40d38b2f0ab20786a808316834f07840d38b370ad20bbca8041e1826e0ac459c4137834e2cdc09b854f034e1ab459b413784e62ccc09b81eb090d04de0f08b330c6a09cc354821309ee216c0d38b37165e1b341f78b29095e154c7f883930d0204dc4e541e183c2084e0d39077166d078659981e104e607ae0f5885b0b8507ae0d38b37095e09cc2e88b2f10264b7c59485531fe204dc89141e1965e09cc59981a7166e135459885cf0b86216c40992df20a62ca2094c6470d9e1aa42ae83af003604a40f5828d0425069e2a88b2f1666187c1398683095e1b54426884b108a44f440987b11fb2170c59c81e1165615740d381291d2507863418ad303c2400471741a78d4e157409481a68aa309cc2ea868b166642c442b90d10aa1175659c85c58a4206de2ac86a7221a1b3c0d081b68b7b277423945b5aa1e2ca22d4ca9b28f109ce59a827306c915469eb831684e709cc59582810aa2) (q (ReplayFast.packedGroup 6 0x742003c0071f3501967b18eca80c335647b14059842a3d42026c5831f2d001e4348007009a01646b980ed06e23da2026c04d1ae6016600380591f2d01360b38f7b1f2a058403280611d96001c0b2804d1f1e13ec1429397266200c40868e27250a3e4c0fd84011f16095c088934a809b059c7bd8f9502c20f0401b804d022e44a439780651d964a1c1f68e26822f0194765809300c2059c7bd800702ca088411281111ed23e7401684e71f2501969d1800680c3001c1f68e271d9637c47b1805981fe2362016ccb91f15001e03092ff00c2202478180070ad221a48e48f9719f63b2c0d78dcb02f20dd2003c06125fe057c7c780611e060ac414d8f7b02ba045c7ca8285038a11749a7802d25024cc47c58f931ae6019402c8006838b057c7c781171f2a0a14781806105620a6c004933100c9045e0af8f8f21fa3b2c1ea80611e0606bc9ad81171b95057e434806126623e541e08f03009a0184158829b25fe019671380651f2904467bd821d03890196781803902be45e47bd8f0302be07241388d7880c33c0c158829b09aa13b427d8f951f1e057c02683c107da389c01c8167022235cc030806500b507161318f3680c33e541e0804d1e06057c67d856923923e5c0e2817905b6372c1fe8417272a3e2c38f87a500c107167818f9523923dec713815f01b20714110881b22661cbc9438eca85b73dec71380391f2a1dec7ce946d044a4922088c3ed09da13ec7c78f03053604448e4932d1f2e372c9e081af1d9504467138f95078213548c1810d0222498c765416799f6059a158c0f301d603947c98d73265a372a14dc3ed0332367c750428d8d560b1400242858796093c9428f92838b372c7818f7b035e37cc7cd8ecb02364d6c7ca8f0301b200dc11080f110aa33a47c788f7038a1c7c2b491c9272a0ff4454406f82aa13647c58f9d078600dc024828d1ed212c43d687a70f461ecc72683a30b5616b42ec84351ea201bc14280e31b950a361e1803701da088c38887a9096109b607980e51f2e3e4c99f8dca84d708eca2142639ef608942ce8f9c84af0134004934f1f1d093e1e083c71f1e0de47c54209835a3c0a0fdc721250d040636886cd06ba095467d406186ee0ef41c14027888204041c980270cf6133c1f186cf0c1e18b499382a307e217bc3d5853b02320234a2880f70ac6119a013c02700c2022404084410c5a0e4c99385ef0636040429d899e804f01840408089020208243168393264e0a8c2208f5307e2075c3018de5005619442f780bf0a76514470e80270cee020404491a904ae05fa030c1010c5a0e4c99382a308823d4c08c9451258201841c58603049e00ac05f825b0f564df42b182a683a707ec54c4061872618b4220932702325144960810105463d4c1f881e900c2074c1eb89cd054e1194326856283a70e4c3168441264e0464a288101011a02f420986c1092104661f0848f011901863168393264e0a8ca288061220a1152030c3930c5a51449608f5303d20b140808209264e0a8c22083f103a602141dd83e307ae17ac08c886f0bd2387415393cb00c234cc1848e1b00860c5c06c8c931b46362a0e9c3930c5a51447a981e902024c9c220808d12c202f420981ff09221aeca3283748203082426285530c5a0e4c99384411ea60ff408083e1091e107c0e9808d029a04cc0b1816b0c064cac13186d119920d74958825519f2337c6798ce719ee334c6558217078e169a131cf5308820f843168393264e123c046813303ae05ac0b181d30aa60a8c1f8900b0892009c32893bf06ea0d7405888f8849f0fc4367864d201504061c98f530c5a4c9ca28823d0e7a110415182e905ce093c08080ff05ce0ba41ba424fa5822574437910506e908f60408133196a02fa104c62d07264c9c22083f1086244bc08180bf07c2257401585ef0a764fcc09984d283b71a9c88641c5809a0f0422d41bf86f211342cc93430b82076c5e2861a82f3185c9c08453083a13ba08bc03126a503361b081891322045c0bc80110456033413486a70d9e00fc0df855d000a4c5415d81c5240e499c1038ad51d6a3abc1378da081570fd405541c5800a0dd40b382db1cc2207a0dfc11702f200441158ad503122644764411782f2032406686a70d9e00441a0804323b20a041b0836b203607140df9315022e0af480741bf802205e402180cd04d206fc09380dd049906fe00881791322010c0668269037e4d2466d41c598b631645e0916f17fd06fe0678da482f318ac0bc8c8f018212bc35386cf037d05e635386cf02f212bc06081bfa366035411e83911c3a15520bcc0cd00220d8460a80df84920d3414d40cd86c62d44066836306c204da066c011019a05e411580de82f318ac06fc36316a9033600881790c3e0d34066855d06c62d041f59034819b406c1b18b4f019a03241408b18819b18cc35383630d06174425783df09c62c72008c0cd002229fc30f831115aa26dc0e280df04121a9c36781bf20420ca498a4209819a264206fca7f038a00840df80cd148e004430f89f32432037a0e2ca3514fe2a1431a80cd148e00444e889f2837f27cc0668a47048628840088a7f0c3e23d2066ca7f002228d40668a210d0e06fa066c0cd041229c44f981c5146a29fc008863528f216dc42d866306be0c6483d8263062e50dc2868fa914f908260e283110412) (ReplayFast.packedGroup 6 0x35cc0778f931f36114c2bf91050ff5001e0268f95009e00547c98f9b079615a40038e8102ae389c087814f009200b426a84d90a1e3e3c02c812b025a0b1400280611ef61b2c02d81c508290186027804d002a0dbc8e4405b809a055c17f8217233218041138f5080b301347ca80071d0200b426c8f8f09aa00547c98f9b0796055c713814f0072012467d872f225201647bd8345042e08841128f371ea23da47ce81d50b82255c1e8859b077209f430d4059800e3a0402481571c4e00e40a7804d1f2a00547c983cb0e5e44a401684d91f1e135402791c906e603641118215046900b60268f95009e00547c98f9b079647242b480071d02055c713810f029e0124032802d0e521ccc39a87e91a5a146c1839268805b001c740804902ae389c0a7810f009a3e540278569002a3e4c1e58f9b00ca4724095812d058a0014355851b0fbe1cd4696830124d100567cd802d000e37cc0278569002a393c7c7401580b600b40278569009a3e540038e8102ae389c087814f00920f0426c8f9b00ca095c08380591f16005403083fd08d214c43d482c50fc20014355851a80c3041c882849a802b001c74081571c4e043c0a7801480b700b4003804d1f2a3a0402d8f8f09b210d40ab8e2700c237cc0838f9b009e15a4087814f0092019402c8f8b07461ed43d9872b0fbe04ac096828d0a35019601c92490d5609b2030c04d1f2a0f047c7805b88963e6a016c02d1f3501661ec806e805b013c2b4804d1f2a00b41dd83cb06163e4a016c04f009a01647c780611f264724016896d264100b607c804d1f2a001c74084d902ae389c0a7803900923b2c0168435258235cc02d807901160f740328f9d01ae00ac04787070f66081c08683a8811f03cc088407980b6055c71380071d0201bc4c9402d81f2001c74081571c4e51bc9339281011e35cc7b1802d00ca3f9c037c211022205c4046406584d2001c74081571c4e053c01c804907ba3e7429682871ed101860268f95000e3a042b4845325020c2c6b983d907c201ba02cc04f009a001c74080591e064724899816680b3013c02c845d0ad203e49c7881528de4d546b992671d96028c03083d3061501860038e8102ae389c087814f009233ec7c9805b0382186c2cc859f02be4d2a02dc0071d02055c713814f1f1610040fd4059809a018403291c8809f01347ca8157000e3a0402c804f1f3613647c7805b00f201960ab8e27271e20540324061a266018202dc059009e13540038f9b04ae372c740815703663b2c9c5805a81e3000c6f8805ba73a3f7a027c059000e013c02d836f1be5016e0ab827125823e6c07c8fdf0af2523a027c059009e01347ca80071d02055c713814f0072012402d8f7b009a3e540038e8102ae389c0a785190fbe1f8439a872b1a5a0c049e9404f809a3e540038e8102ae389c087814f07960f1c1e783c11f263e2c7ce8f8f009e14bc7bd80f102861cdc395859d2332383a078c0071d0233ec17b81bf1ea1016602c804d1f2a001c74081571c4e043c0a78cfb230604ac1e583c7079e0f0412787291f263e2c7ce8f8f0b321cd42268d2d037e3d4417b8f7b03f214bc6f94059809a3e540038e8102ae389c087814f009213547cd84d91f1e04ac397805926c634540a88f9280b3001c74081571c4e043c0a7812b0e661fa40268f9509b23e3c7cd84d500da147c35580591e0603c47bd946d042e262c7a840f181e23e74079c22306e63da2078c0071d020f5c4e38dcb03663b2c9c58f9680b306f40268f95000e3a0426c8f8f1f3637cc0d6845d1d960164492404d81e6013478180f10ad2001c74081571c4e053c01c80491be606b41388ecb040203640e89179009a3c0c0038e81035a3b2c1318f931f3637cc1df83c51f1e0e7c7c541d1842a086c7a88cef1e6d013602680f381e63e6a0e2c2f7038903ce0e88f93000e3a040ab8e27029e00e402480f304120a140b993211b9603a47cb935d03124b449038105213203642aa84c307fa3e2c1e282071ea208541c38710850b082407981d11f26001c74081571c4e043c0a780391e0637cc9e1892504e2036422e812b1f1e1cbc459821504363e8a104c0071d023b2c1048ecb01e607447c980071d02055c713810f029e01240d98dcb2692499c1b8836f1ae63d8c22e80d91ef603bc7c7822112a103ce0038e8101e605cc4b68ecb036632946e540f383a23e4c0038df3000e3a040ab8e271e0603cc134810f029e0124138812b0e5e1cac3bb875103920a1c14880d91ea20854a75847f054909c60ab8079a58201e2136c039269644a4002872f270907460e88f591e0507460e88ecb000e06b474040619d96055c71380611be1098e7cd913304af001c6f941d19f3644cc0038faf1be5055e0ab81d0846b3e740e2c7971ea1057e11a8f9c80b33b9c148805901b1055e7cb815f02ae4e2c7cd415782be07147d287ed1266057c0b581d1038a3e943f68257273a12bc0e780f91f3606240ab8361213213e42b2855510fe514212bc58520a107467cd815f03a23b2c0af80071d0206cc8f280f91b9507462bc8f96838b13247cb415f800e3a04781815f02cf06b4765415f800e22d46f9415182a23e2a078c0f301e23e4a08bc0eb04da35ca086c5ad1ea103c607580e501e235cc6e5848d24c103c667d80f101d603947b48d731b96498482284110842))))) (q (q (q (ReplayFast.packedGroup 6 0x107c556428b81da097c150404f809e155208cc12f02321f9a129c557075e162ca318503257e0eb2041c08b0106223c04684f117b1094630c825304a2145a0acc1591b2d0a1680992511f9909f680382b70ab2142a139c41726d909b61b880d884af38c46c381a3000d08f61af8206846b0dc49e283691d4107468ef82c903f106362698235240e44140e884f31fbe0d5c0c6423589a6074e2be8fc483a3134c0e881c503a6134430e41d3911214d41b08f2c83a3134c83b84d10c5618720c6c189071104f619a8d96826b00642c9401f8a6a007a03ad24f00e904be22083930c5a1f9c21883e1255101fe03f8135025e27ea09ac07f00d227f2097c9fd06c2063203fc9f7009e414c4fd8b7f00fe27e411290db13dd01fe22085cf1ea60e4c31a868b0b861a0c42d885910261ec432c86b3220e11b428684b30fce10ac269823b047a07a409a4067a6560742027c13d00ce013c0e986d100fe27f411a8a3f06be0c641ab93a9015e04bc18b830905c22034350870d152650dc546412f80ce04f4027832503a607d4368807f13fa08d4453835f06320d5c9d480af062e0c2417086a1044a04ba11ac54d00222a5c34181e5109a44f41af8317147e0fbc53d82cf151a20fc8c541d380fe07e434380670aa604f40e98845221208d453d84a7225617fc38d8a3e846b019c09e804f03f2154c0e98235152e1b4412b88a6846b212c3d884410b9e4b3451f413d86c2013a03fc553009e019c1b08a98809f01fc17784a70aa6013c52789fb0486453451e40cba432095203fc553009e019c54c807f050229b203fc553009e0fac4fd8a4f147a44e43d08952809f019c2a9823504da013c03f8adf13fa2a5c537862704861a0c9758671231d01fe1368475027a09b2027c26d046a1534008804f0a4a01fc23a89ef13ee3f6c343921903f101fe136823500ce154c56f89fd14de189c12183eb152618dc93780cb25d5013e136823500ce154c177804f15be27f46af8a6e809f0bbc253807f108a44247a489ef069629a4205804e80ff0d8c18b92db00fe27bc4fb86450c3e4b4c3308fc880ff189c03f426d846a019c4f58a5104da290a138c40b149509b657e83aa846b019c112818d046a293434181e5109a212c89e914700ce2944526854d002228b45cb82ef0aba12bc1b1801b29ae0c5c2438395045908d603384750319089e818884522123d1a0c6c9fd13d604f61b18317031a27a2033c227046a019c09e89eb0c4e436c1128a42827b019c11a813d04da08944f7426d921e27da09ec13d00ce08d431390db238a110411285cf14ce098e8e09520827b019c11a813d062e27a457e8225146104f6113835f1459019e11a8067147622b451c4067846a019c4fc88ad13ed019e11a8067062e43e442d8857102644540f286830882173c3b0827880cf089c11a86271cf6436c09e806714d508d62a98227149e0d7c2a9822713f61edc42d83170c8608d454a826314f254248698a6d0bea28f483d826d15161a8432482fd152109b6a1b8a9084c7154c1138235152a293c36884af0d46229c5e58257857e180a11ac553149e1534008823514f228f42a987b710b21ec442d913d107e462c9668a8b059e07e2127c83f238108d63dd87dd0e16129c25b850f118215c2113c5530906548a10dd31b05dd082634a870e83f307cc1044193832628740fc8a2b144a086c0c98a25003a286c0088a1d03f228ac315847d09ee216c4f3881329ca110210dc90f145107ce0c98a1d03f228ac84c8a29121e28920c9c193143207e45159099145207cc3318669122628920f9c21b03e642642aa8a2903f228ac590847d044b47140134223895e006a10dc1f30a9e088c50f821b143207e45158a2923a2288c34993da844707cc111854d1435088e0f9822308fa07e4515862b14522924512422383f228ac5e9854f1451086e51281f9145618d484c8a290446215c88a92d30d0611f4151805f0435088e0fc8a2b216207e46098a2a83e728940fc8a2b0326286484c8a2903e6204c5248a1b0c3e18d4577419383f2064c515421b9436543c50f420983f2403451540758a9a307c19084ff0a7e01d20fdc4a7117d07e6034836314520c5c1b08a19031a285a0f5ca5f003a2a420eac69f0d8507462e6939f0b8d02b61fe92e3015a06f40e880ad037a0a2c0ea86e483a34fc46f18ec2815b074405680b31db2076e84c800e815b3c7c97194f703a202b40c483591fbd07561ac818883a30ff442f8f1e838b0d74032410f821e256a047c079011d05e62bb817880eb021403a41c1979a3632095c3330255016e02d8eda83431b3c0d041bf897a38420b3c0030aa9057e1f98a9e82a31b440f5401b80364b5a0a7c58104e5050e2938870825b0d3426b412b867a0ce208bc04b12dd044611d8456821b0bdc75940f380f6371a071c5390a760232051c0a301c503be613874918cd028e36980a306a20d1c55e40e3959a2ec41a18b6e814712045b4408f945a28f41a589e880f301e41a6952480f32af41aa8bb080df257c76e406584aa001a030c53d0bd61b2a02dc05b069a0d24580405b95b20d5461340598a9a0e4c3f3862d264e13a2027c35d000d00b62ac81da802b0dbc363400f82fa247a003c007001e045c781400f800e33ec00a8dcb01d2038c0738f931ae63da47cd857f001e3e5a00ad2c1000e) (ReplayFast.packedGroup 6 0x15a40828bfb042609ec42b911524e229020eacbf504260414a648bfa83a72fb4520810517f6084c436821306aa2b42082cbab17ea03545fb821303aa2fc43418105076a4b4c1208845090e442496c81d283ab03545fb8105076a084c3418bab15a22e5c8fe81e483a744b45f64105820a03545fb410597ea04142ac802d02ea0cba082c2130c3e1a0c5f88fdb0daa2fb44268363227a04dc094848728fe2eaa06acbf501aa2fc41b18137037e084c5b98687167a0a845f68281076a2eac475849281ab084c11b80d52432129c08283b4837f030490c41058182075434f86cf094a1a0406085e1020a2fc463d855904fa113c70141058bc2121c2e78b730cd20414426922d14810416319913d102616cc717839517da157417840d5975603545fd8363200e545415b81370b9e23ac17f913f037d035608283b51d3e03545b988eb0d0e23940dfc5e1090d0416a3c885721a2238a042c1d3010a05ac08281cd0a81041626281d301fe041c263842b020a0f540df89731a0e39ac0f3800704ba27b4568834d04210f5629a84c50d3e3cb20d9cedd1d2a06cc6ee433184be024c3b941d3a426074c789431381062432045c08b010a0cc41f091d680db01b416483130a2a35e2145cf851b0a0a2c74a43d3854a0ad417e430fa62e03b20efc30f1d91008e01181de8197008c06541c5804607121e8c02315c50f3e0118ade811f008c04740a38046028a0f5c02303d503be01180ee863b008c18e42af80460aba0c0c0230301095601182548773008c4f043a980462f6a1d1c023115d0e860118ab0873f008c47e439d80462b5202dc02300b50e260118ab282cf008c0b343878046242a1c2c02324090e0e0118c068703008c54a437980462c121bbc02318d50dce0118c8086bb008c6474359804627ea1a3c02314790d160118a4e8687008c5454339804629b2199c02315210cb60118ba08653008c5eb432380462a6218dc02318310c560118c708623008c64f430b80462f9a183c02316c50c0e0118ca88603008c63e42fd80462f8a17dc02318cd0b6e0118b5e85af008c65342a58046309a151c0231935094e011835c842b008c626421380462fe2108c02315c9082e0118b0081db008c2aa406581da45fa016c023005a0d841b5836f00aa01920aac0230aae06042b48079042615fc2be91d902aa367c1f68fde82ab476410993a100124b440c48e911f7e376c7dc815501d24e7426a8fdf1b0653dc01b82cf06e2407c06c8211042a082c7ad4213840a476400342058682122c76841f19a4a1e2476b407980460604a4c40719a6206cc69f401f804601e4562801f00e22b042468abf15920a8c5678a49159901c60118acd05460b6c567401f80462b345648079158a0814565807110ae445459e8aab0632445c00f806180c207c2038c2a3159e01c41098ac2840b008c1518acf00e22b0c5e98acc80e3008c5668ac900e2215c88a92d3054a1a0c3518aca80e3008c1518acf00e201e45628acd1592187c86d8ac104a62b1c349925f153901c60118acd05462b3c564861f00f22b1444c889d05ae2b0c86d8ac10ca208142ab8ac70d2601c456586a32a0e0a960118acd15922cf41528aab095e2f2c04742d780462b3416b8857222a0a941af808e85af0a8c5678213a8f22b22102c21321da0ebc2ab8204854727a41b08abd05460d8c54e42a38046037c566407980462b3403c82a5108a44241514079804627a416b836100f10a8e1518ac10bfa27a2151c2d705020a8a16bc023159a2b3c2418abd05ae2b0c17d8ac105f22afc5248ac885f30fc4368862d004e238417c42fb80462b3416dc90f15910b5e0118acf159a20dc5e98ac115962b2452482d68547008c5618acd15920a8c1588acb13d222c416bc225157d0ac6341868f0a1e0c8c96942a5a4de2a9456442a3958211dc151884f0e16453c4f442a380462b3430f89e9161a0d8455e42a1a5a6213440987cb0c3e11dc9868bc917a90a2e0a9828a853701240a98d4e804741dc01142998abe10ba148c40107690a3603f89ec850b0a34775426585ae1802123c1831fd6211496986630cca48cc2a2416da1da05b4921424588a2029a033cf530716019a115c3810e4a2b5a0f8c5ed053107862a6848d2975077ea948ca683b74e8c94c832e80831b6436d86630cca17dc020832c83570f84083808c82fb0d8c09b41758a420082059c2b910c9027e9bc926d0c5a027a031c22f00c502b60ba86c11ae901a600b8706809f013c011c0232132062491d862b03bd008e8299099004606ac84c90770022008c37586fb07d218d40f0402380d2008c84c817d14a228fc20689fc804705f412380b300d2324405980692132306c011817d15f207c413286330c6e31cc645822318c1008e034817d0046000c05640b380d202cc58188b102f902ce0be80ad00d2426405981db08f609140c48ed31ab234fa0edd09900d230a41a4828502f901a691d862b052201a4115817d07fa4264002818903b602cc0bd839d24da34f20edc1db1db90a46148817c832b11ec0ca429180d2091e2a780ac82fb4264123905302f9077e0bd842482fb01a491d817d0dc618ac83b8bf1000a06240e1817b080d05f691d86e30c5641dc00281df031205f40e18406848f41dc91d90530da615d43158246819f033c6014247800a4264123428d903e)) (q (ReplayFast.packedGroup 6 0x387a094c0d3069a0ee208fcf4d1b923e447c684391685047673f8f911f1235c40a08290822f0d8408f811706de06f48d9800707460e141c483a10d2a42c442e870b0ae204742868600823f001c002806e823b0cfc30692b9093e0e3409541178da20594a7d40f586de477a02ec05d13e1035619a80068197477c0fc40c188de4e5205dcdd70ad6374a022c04505dd0256022821a81170114177808b26362a5a045c323002a1a0c4fe83d1048643cc4229021212228fa03ec03502621472028c17707010116022801500a2011402e80150696082202ec9f726660a32022c045152601141e88323154a01141e889fd108a408451f92dd002901460c58346808b014402281ef06c63002028c363002a06a418b40458756005412480a5030607ec168826f03dd00b6076889a803b4c6c0e2401580a200440228015046200b400e8a510d9e1a7c0c484431129007600a807d008a0144008808b00ba1afc09a831f0642292c274801d1481017601682ef008a022c350848700fa290c028801100ba173c88b408b80fa022c520801d1495022e0288011008a00541188535183e022c27f402d868a01440088045002a08c403e8a43023e292c4878a50802b0054022834500a200442b7807d1486292c4878a5106de099a00ac04500a20044525809514a21a7c01680210029025603e804500a20044525801d01a607340e58a4306de030424380bb0afa025436586a30b9e017417740bb808a014400880bb0a7a12542c440c18d4214a436240bb80fa290c0228487012a1a8c85b82ee812b01140288c1f002101f60288011008a14d40288011008a0254177807d0d5621ec43b8135037a072c1b8836f145a05240a08e7d11ae036445c8161044203d4700409580fa014400880450a561a8c2ab8015075901f60288011008a31ec5288345091a292c5248a40808b0d145268a4b00fa025405d804503f102ee03e8a4300a200441a28a4b149a1a0c08b85c9108a3f6404a82ef0fd62944426913d295a121c80d8003000e008400e8aa101a502561a28a4b149a1a0c028801100fa045c2e488451fb200740698a430a4213dc2a684af14a247ec48386a70ab2169416f815680fb292c03e8a51012a0bbc0288011068a29240f080d2812b292c03e8a51149a13341a2407d94960144008855b050202ec51682ef0342446a028ca4b012a01f452680c1023a29441a2861f019615a4969884d00a20ac41774051902644f432683630aba04a4243868d00a101f652680c1023a29442b4834507e2290403e847b06c60bbc26d8129090d0256065834525a6213c38588452212213437380c1023a294430f8569044a035407688e308f605f497087f7094a19b42558639012a08aa065c11d14a20d143418687149a07e40fa843704e1030608e8a51068a290c0db8a4d03ce05d43318a4b0182032a0f3c3450c3e292a0baca4302ea0d12065c0cb25d506de52183450d0605d67ed8a4a823b0d14525861f02ea293408e925482eb22b41a2411d868a05d42438693023a433c06941758c6a471435085e11482490c23d82ef0d2a3fe425f411d868a292c45682251499045e08b8a43121e29440f78363062e0a5c4f54117822e0d2c03f4117822e00740fb80d3069627b208bc11703ee1a0c9698fa1079d045e04781e703f20d0408b8011023a0a04177411d89aa0504010811d23a5045e1b1831703ce07e41a0855b25b207bc0ba8189065e083c14b81b724d60bbc0a088b91306392c73885110a264d2408b8d3083ef0c741ac8363062e0a5c0f741e7858a0952022ca430d0a01120bbc3430ba21bac1a382630639037e1a68006818f031c4fc8aa906f205dc1b080df15b505de0638b07018e27e42cb8378818f05dc0638297062d074e10b829a818f09b40fb8365042205dc06c836d03a60d040fb81770c462a5c18b8a3b0702220c442863507f643e42c7823f06a2216c23e907b102608a498282750cba223406380e504320f34710953283a70d041f691df08fa0d441c0417783ee05dc0e98297042208fc31c82970c460d54185830321f20f2442d837720f6204ca1b930504ea197418880c7055e11b432481e708ce0f94a8641d383ee2d9418382c3164505de11b81f702ee001c1aa830b060e0c0c34b8297047e425c1e482af06ed05de11b81f702ee074c181417783ee079c109823f0c720a5c11b862327562f0c42d858f212e0fe43b1907b079a012c10c82d3260a031c07484b506e226fc0a4836d000e365ca998355069e05dc7109011061508de0fb804302aa079c1b484b504272d942d483068423001c1b480d883ef00fc1b080d9052e0c1c5918137056a0c9a0f3c1e714ed07be01f80d883cf0dcc0f38b4903de303c4148363190507be0f781e786e6079c42290210656303c7ec872d06c2320a0f7c35f1691079e1b9927115d907969fe945483ab19fc16087410069074e1aa8006829b013c7e240d397562fd410980d316e61a1c08285b717f5034e0ea8bf71f9e2b440ea8bf703ce173c2f685eb020a2fec1098bf515a2189c34b80d3052a163a069c10517f6121c1098bf5238204dc18c86270c76074c21a89371276036414f829d21fe216c40e89b910260e540f7865908da0efc1bd80d3011a053409f87d503ca0ed20f3c1d517ee0c640f383b503ca445c5f841e783aa2fdc18c81f683cb) (q (ReplayFast.packedGroup 6 0x1cc4528e8309863a4200fc37108be00ec72e80991a6203ac00980110b460004054809122da1d440e4801f136611fc05d40918076367404c8d3100260004054939501220dc422f8109136611e405dc0b91d21024611782ac8093004c03580008077004c000806b002200ec10b83711b32004c000822f014500ee01d8049002602641b880110b46000411780a906d2001c4df8931055a265c07081090122043c0d88473136605dc01b80c10392087c05d40c18b461d4c3aa8bb9272634a42ce8dce81230bdc0358d988077004c04c83710022168c000822f06da00ec04880a381f60ab2048c37100020044048821700d63ba2048c3711a9a363c0518f171b6202440248001015200441b48007021e381c0608f2501a20f2c1e28f1b098e3c2a068c0370e2245b49bb859d1e1503061b88f171a9a363c01b801106da173c1e690750276131478f40a38002007e11781090559004e04c83710022168c00080a906d2001c1b6826905560d7c144827f05060a1c6c780c1023603cc671803b1a9a3ba46d880a50146007c01b8217058a096418681d30f1a1e3c393801322da03449ca8397102d03ce6c785a30362344c0798dbb006e028c10b82c508be0c3489381d30f1a15a43ad80132096080c1cd8dd08237363c00485a31cba36746988ccf1ce200dc10b845f023605142b4857b03923a343a9875511ee34547438e830b3e05d20a2c3bb199e412c2518e8704960ef4741411b806e1c448bc804722da15a421a939507fa1262060c37101320a1c6c78009050609a400885a3000202a408d8e5d1b3a34c47388e8b006e085c0a2871122f2011c8b680c0828b0f341e28d290b3a3a0a08dc37101320a1c6c7828306be00442d1800101520da4003836d023600ec047411b801206c468980f31b76374c01b80a50146085c162935908fe449a04cc099050e0dc40a2409980c6000201dcc251119000601d836d06d20dc400082f305d60aeca4e809907da223204cc36906da00ec17582b9011e001a01dc01106e200047728369000e0b1c05481f8800302a40088369000e046c16381f906d20db417582b9007e00ec1b2836906da0bac15c82f30132046c0548011000e0dc4143816305520fb40c283bb000100ee1b4836d02660bca000c009043a00ec0ae8711000211ca0b1c28706d20db41b8818f05e502ce15c82ea813303ac05982870132100c9c08d8481670dc46c78d8101ca004408d8369000e0b1c054803f016a02cc0a2d3c51b2d02ce1b680b303f102d665e836505123c9a000c75722da0b1c13080010169046e0088369000e0db41b881791e52012c0a28287030236d40d8818d1cc602240b181691c16061c79d80390592046c4048ced1e7a3cfc27e8ce909d604fc38c4187830e36d20a2c9bf031a36d407d820101ae3ab401481ad028a398a0c6c1b11cc621540c3c1af1d5905e61b48283173e00bc0bc92b9040236d44df8145030d05e61418178830303940c080991b69061e0d88e6283033b940758d5482f300fc1b240a986d20dc405484590132063c0cc40a981520da4003837102f20604102417981520dc41978ebb046902a61b483711d8a080401f83710152158c1f6845e815306241b88369007e08043c480a9000e3b4408a86d107da117c0b381870aca107412240a9800e3b4408a81890da20cec1f6845f0152059c264856508664134232401186da0dc4008860907da0632008c36d002235ac1b88ef90132371c0d78ec106da0dc40c680111b3e35aa008c36d19ea0dc477c803f002215a40c68f8510d2263c7c181791b8e06bc7608565088e11440c9833d10aa2ecc30d419386e20db44c78f85007e15a477c8f8319ea05e46e381af1d821594228818d0a462ecc42a401186da0dc4008818d9cfa3be4a9981ad04023b02008c36d06d2001c1b88ef901d6064c0e4875122da06341308f33045e1d3c393803f07da06a48ef8e7320fa00bc95c81b703b600420dbc14b19ea13d43b641a986ca10141348dc701a24e540d7843507fa3b047c2811b10aa33a4a6f84ac8327231c1f68f42831b4d0405a8ec1012208046e3417786a6381a0bac24b088905cea4092090d8902ee05d8db082af094c003411fa582077c40f806f916a4b0403740ff903e011206dc02901ad02ae112855e810b3be478d8ced1e4900ce04284e106e20dbc0b980ab008a1c0c0c9811f20a2073c882920701c203e407f920f06be0dac18b8033047a07b4166825d0836260a019c317008a1b44907803300560afc95c80db258e1a049488c9526ce08346a080d913063f9c6c5411f89c21872055c11f09c218740558cbb241e05cc0e780ff240e02141b7856303120dac37b85d300420d8c68d817b014a055c3a181dd1d2e4b1c25c8ab882af016c72182f71d5d047e05584e12621045e1b581168157138430e8173039e03fc07c9051010a055c055811f0d4219240a884671bde0fc4076898c823f05cc82881cf01f20a9c882808507ee0df472980ec8157021405584b909760632055c15709c218740b981cf01f2481c042905101fe05d49b880ab220a0cec1b886d109c20dbc042870302e64b1c9488739070a047a055c4e1131a130c07683f5015605dc0d0c36b067d05de15f81d482eb13840b981cf01fe02148638e1e823f0dc41af836b041a047a0abc18909c205cc0e780ff010a) (ReplayFast.packedGroup 6 0x173c008800b0047008c60a802515e5008e00882790d06497442588450f6244243cc812d1819002e0098441238a4a9400580130072153436780ab1a11002e00f8023001600ec7a981e9088208cc1c9803d099e057c16c946501c602f403e403d9fe600e40118f5303d207fc25c80bd0a9100ee7a981e9072618b470a826b02720af425991cd0249002e01c854d009e008c00f801308823d4c316840f07c2107c01e8d170076002c01f875901fe139416e855f1c32486201fc6cf01563304656819d19c1002e01d844107c200e42a6803d0942038468b875f0026107c00f805b009e008c7a9860f001612e4a32804c80171aac7a9839307fa002c90c855e80170b144a180b709be0b8c1e389c91ad2002c1108970807711041f080390a9a00f468b8f610026107c027801f1ea607a4119862d0bde3a1470e84130cf600ec32382988077029c01d80fe807b00e420f844107c211b42a6804f0046007c00983931ea618b411280270c9200f4267929f015a00fc0909464807f0bb40618284807b009c32482250072107c220846d0a9a013c011801f0c5a19ec3ac803b061214bc142403b8086387a01ccf5303d2110411983930c5a00e464384d30cf612cc0ff83e304761f9c2188103013a038c0468d450a6e41547b040399ea607a42208233026204cc11d80590231008e00f83930882016c0118f5300630ba400340238d12173c0088fdd0a1a1aec39f8278803f3d4c0f4801308820e4c31686d1003e471411292a500461a7c35d927f0476094430d835f0ca5008e1ab8f5303d2007c8e28013088208949528151066e0e4c11d8bcb0c5a0e3c04d843104d615340278309098214bc2b0842e803f1b4400984410c5a007c2f180230b7e415c2dd8bcb093e186a011c01308820e4c1ab8023006200a40a8813124fe14749b7854d0159008e3168f530726110400981e9003e0d5c15c86d10476094419b83990c360cfc32385b901362f2c218826b0ace13040a7804f061214bc4a1401f85723d4c0f4844104660e4c2f78d4507c20f5c93f826b04a20cdc04d8dd480273d4c2208233072618b400986d1003e0ae40f482cf114e009c2f78d45140a27341f0927f04a20cdc174826b01360cfa00fc0130da212bc2208393003e1a8c3d5853f072204fa00fc013095e3d4c22082330726007c26780230d5223342f74023872612bc00f84cf00ae1b4422085d702a21a0492b8089057e12442dd8110803f1b442578f53088208cc6a286a920fa1a02009c1c5095e0e4c7a98013003e1a8c17087aa803f008c7a9844104660e4c2f789cd05d2007a011c0131ea612bc3549465003f016c0034013a21e0e4c3168615002604bc027805b003e168400380431a11007e8878615002604bc0278675095e11047a9862d207e007c0038a051a8a010c280401f89aa3d4c220823307261aac29287ab1fe604cc17382e9011a33cc67b8cf919ce038401e8161078e012c182401389aa0e4c1fe8027075e16ac67f83a719f9004619982fd0002004c1ae801102f6070c00f82a506be0d8416d82d70f761a5c870874b26ca3fa40dc82fb042a008c05c81c7000a010c06c82cf041e351a011c2d705fa0044111824f0545007e199801306ba070c17e8011064a0bd416b86a706c60b6c60580ee802f020c0d540138022004c0aa833280270044009852b13aa0cb4351832f039a072c282836f066616940a188550d9605ec11989a28027004413c80130046005c2ab801f065e0dc40e681cb04160ccc0bd836f1cde00e476e89c327460cb4281927706ae0c4a01ccebf27460cd49ce8503182e248200fc5210021005e17d801305ae0bf4929885721a217f419940138b8a004617e801305ae0d8400840138666004c16d830103160d7c1524013934e0c02008c301054a0f4c0c189ad06c620f416d40098e060d92000c013000200fc1b4836d0012234c015840507da477c739400986e20da400380110152004c004803f06da005c1f6836503a2381a00bc369000e00440048017024e0b24054803f06d20db40658364802f00ec0d780130012005c2428df6802f0fb40094009807600240008013184a02a40088369000e0db41b883ed003e14cc00b8ce519d6330c68280e5042e018a00fc16916b2014ca854017800208bc1b6801307da09a401d8c2500220dc400f8e071c1a38d40d782171bee38f442a880909f613f404484d51c5a13ac1e0813f0bde38fc2d686b1002e203c2ee401f86e2004c1f680110a660da401d828900920004117836d06be09a40048c25015200e400f8f1b1eae06bc10b8ed51f82215440484fb09fa022426a8fad09d604fc2f78fc3078601a200fc007059200e41f68533001233b400f8063042e36fc7ae8f5f101213f42cd875880c70b240368da2803f00e42998ee9010a085c2ce801f1e15012607280e91b1e3c9c78b403b8002004c61280a900220da4003803f06e236c465e8dbb02ba085c024835f07da364c164815b1bae00ec6c780b51b0101260088001002630946dd821706e236c40ae80a906d2001c01f836d00920fb41b28d9323be0b24739803b005e2d646eb404980c6363a01dc039001233b46ef859d1b9e007e1e38da28027000411780130146004401d80491ce2085c02583711cba026469880eb006e004c2d180a91b3a007c388917922da15a49ca83fd1d12)))) (q (q (ReplayFast.packedGroup 6 0x1d202dc18300b5019e378885b02da41ec0da833880cb000406c40638afe000c0f2913300060fb42bf88a08033062400c405b86c2062400d805b00c6158403c804480c71714066405b86c206241f5847711560d8c76983171eaa234202cc183094e1a3c15a88e702824cbc3c287d7076d00ee0c4801a805334bc0cd8eb11d7a0bdc722401b8032006c1f6837106de0dac88e802926f21c7200dc01906d6001c0d9801906de3e1400c837101b2006c0b08019119e3b74110803b006e024c0cd825f0662019413483cb0782499c8f58fba80774b046c2401b8032006c2708fc0805f0d7c06340199a12006c197801902b60dfa00cc3b10036056c00c401b805e006c1f6803b0292052c0408029017e13940a6403b9f8a342400d815b01da0fb401d4055a582336a01dc4af1c3900be00d83ed240e44140b28455005e00ec1b592b903da0dbc08b877503f100ee1ab80f4805f006c0e2802d86de0dac02a401b8762006c0e2802f005a41442c3813302e20bb4885936d082e03b2016c02f0762002c01683db036500b600d81c50762481c882836f06e21ce402d82ed05e619e402c8f1301f200ec016405b89e6373417682f300b316749b6402f86d60ec200dc3b1003612bc1b7836b257200bc02c805b0e06180c0768d1e80b7131468f405980360dac000892f095e526c93b833f00b205ac8f290510016096c39c4059895e38ac095402f86d60d7c07c83db1e26035c02c93e48037006c01788f9023e013c1bf402f803600041b7802f036501661b787032216013c1878116805f4b041ed871c80370d5c1b4835f06d60d9c1d880d91f0a052c00d8149005e00a412680870102081c0f680bf1b7e11ac0fc8317059609bc6da4053800202c2012c00b08160092026c7d929ee02c2025c1c100ae076200fc007040a3a84960845f0006007c1874049812a0712020d2c100de3a8201fc41f01d900f602186750cf632ec01885250a0e117442440399fba06ea018c56502aa159a015c297069204da012c3610389008e15c9314803f417c2b1401b8292052c04080da80230dbc01986c6801b054c006400b806200ac0058025108a4424549817b1fd2007a005c361002200f4005802280230104018802b004a3ec4614400b801601244229109109a1f2c018801102fa0d8c4338e65007230342528c15237e300c2ae801b007d012601886db002100f60c18031007a0042020c0310022292c0c1803d844e0102005c0110c4a002c082403180620c9402d4031806200f41b08a4a807f029409b86cf090e07f401f84d50282012413c869f088605cc7384049802241bc011403f814a004401c8c0d182a12bc01f827900462d4c3e18805180608b42ae839529ad00fe35385250d8e0a0406788c8807b00c40158a9280730d842e28c0c8063016c008835500560d84581402b805602940088fd12222002c52d402b814a1a5c91f8010804b0044923801e8047002c069401f8016313a009c00106e9002e011800b00263d4c22082330726007c2a6936f09a614d429b8d4509d209da00fc4410b9e004c005801f004a00e401886110c2a3d4c11981ed0056075c01183930c5a00f426983e31a8a038c01f92c1125a4de404b804925a2158423040498092004201fc1ed002210ac3af8d1701fa025c01f804980fe29a43398316807f4b444ec403d805e013c95d838511961584272836b032d00e60128f53088208cc00581ed005e00ac00f802300260e4c316812f009e4b442b080391fe600f49609379017e02040a388f8807b10b468b84e4807318b4248825b07c23592012c441003e004c005838b273e3d4c11981ed005e36a401183930c5a0ff400885ab0b4200f413c855f1a123ecc7d383a7004a18442dc812f0d02013c25c84dd25a24c3c4c4402587fa0e4c01e855f08820e2c9cf8fb30b563e9c1d3868f1c7a3d4c11981d70b9e019c6518fdd26de3614286804f03461cfa00fc3f100163d4c2208233004e192400f40238046089401184411ea608cc01c85ef0c920fc4005801f80223794368801f02ad008e009802300163d4c220823307260ff41c5939f004a00e42f785ab007a157c7d98fa7074e4cc479584dc807b1a94323806680733d4c220823300162332012cf53088208cc0058023002623342a68f53088208cc1c985ef004a3c340b7873c804b15347a98441046607b4015839300ce09dc6bf8497017d008e0058011004600941c2807f06a207ca012c441238a004c2e7802515f62b9c4058aea804b002c22091c50026173c0128031971e2e744058b88804b004431380231ea61104119800b03da00bc99591c50026009495285cf06c2157c0d280110d0e189c7fa8f5d1f66213442285b10b5e44f47ec90a5006231fa012c0110d0e471400580130882173c012880510ae450c15b803118fe43c463a4031802200c46348c9718c500c641987eb1939009634391e08047471400580130882173c008801f0046121c5bc8c0d15b2300c41986870225008e8e281270016004c22085cf1ea6078c00880230c4e090c0128b8f173a2e242ca863d083220ca012c627024e3d4c0f1868705661e0a011c011156a2bec5738aeb0d0e0acc16a91651065007e91a829280173d4c00f805b0062007c01c805b0a9a013c00984410b9e004400582250045002e00f803900b6153402780130882) (ReplayFast.packedGroup 5 0x204a7d401786c21a7c00b81c48067476400640138ac6006a008c45d01b9003601980130066004418c80570fb20032019c36f076600241b781890066006a014c269000e324c72c8d43073a023c23f802900f605840238070802300fc004836f038a0bb433c91b3002100fe026836100960cec00093a90da2229c2b18049085e00fc72f8463258e0c3a026c1c5031206fc0254049838a363496080488097006c775881f1dfa158a024c04b1b3e076201bc0ed293100be017803b00860334064803706520c6c02c8314806f033434180df18121ffc870884f25a6002a017c0c9073e00bc11c8c1a805f03241cf834d1f8d009e00a80551b2d008e0cc83ed0019007600a838706aa0d241c1401784ca1a02006c15900290026000835f06de0dac01180090166036400b93a326424e74a7b89211bba3e146c28e95034e38f479e80e70019005e011801a8013002c1b7800106be01ac649836b000e0364011800900364e8c9908d95003a4e7419d8015039a13840e5802f1bba3d747c28d851d2a069c7378fc101ce09bc0a9803704be013460b859d002e0a3c3bc4009801205ac6e680230002006c968804d20a23f14076862d033d00261af836f06c20024011801b240e4b440f64023803a008c9ce93a306d60dbc000835f06c2002c027870301663ff40b5806b00a2481c882804902ce15942548026809301247664051802a13840e6800302aa3b3460b859d085625cc79083b4809f0054a7b80f10009008e00a8079002a0d7c011806b06d600741b7800106c2001490391050e0637340b590510016001c0228049895217ba022c9190336361a011c36b06de02cc00e801500f2001200ec01d00360dbc1b08023006746cc2b14023803a0dbc1af8361039613840e693b10c021b2c00a801b0062068429480030afe055445e8b5709950076011833b003a1b44453401d803a02bca7b801506d64c449ce81a6803b481c022836f06be0d8400e800903d900761af8045240e081c99093a306761aac1b5836f00020d8436894f7022a3bbc6e682c50016007401986cb0b3a09ac03b8049009e46ec06c404f85160362024cf911e9a047458b404586d64f52011c4e106de0184365401580160054022836106be0c5c00080d9052e01744fe401d8da21a8c0114015803a013c5248015062e0124146401586be0052027c01506c227f41af831700930a5c0324015838a0124045801509060072024c015003a0d8c1238316803b007414083610672016c00a401d80a2007436880510092013c2a540518646014418e4049864601241d4805187020144345835900ce5482024c52b0d46017c02481eb0da2)) (q (ReplayFast.packedGroup 4 0x251c4c5808f001e04347254017800a00441b081c5005a0034003818906c6441401792671a2e396423b801c80270d8401d4011801a00140048011008600ea008c005001200ec00280092a2200140048189001a001c017910500224ef40ca8128802300140048189002200c40028009038a0dbc17682bb057a08ec33e8365001a001c01781bd0ca20f3c04f8635188a18b42368ffa802300340038005001200bc1b89207220a0fb46e683db23ca1314083836506de35ec022847b08ee17bc09480290b82195400e4005801a004400980050086005c0e1801919ca008c0c481670572158c01883fd09aa0d6c257904d086a354c264801e80330034009804306c206240114017801a00bc1b080130022059c2b182f90061004e00c801b066a001c02991af0082117a008c0111dae0044a4c800d008636e4a2a845f022a31ba008d499001a4b04008804307fe117a008c1f1293100360088033003600343678361084e071400b836b11fe4ec41728026802300340088013111246cc2a582e50201004e0198012802300341b5800d006600e41f6803d0036130400881c5087a0e92008c00d006600e41f6801b06ae0d7c01284c50036130424480111b2d00f600d86cf007900960128562807300cc00d819119b64b046cb8869007e108c01c403f818a) (q (ReplayFast.packedGroup 3 0x4640495171141002600780090311003e0028079001b003c006803b0036431c9688115006a0284004845e801f0fb4006c03b000a002400d835f03b60cd422f817f01ee3a82003c005000e15fc004803a800f00140a78007065e018ca4c4007800a15ec01d801b029e081406a4005800a0dac0088361038a00141b78189006e005c1408021000e41440b58df104e60bb2003c01106c200140c4837101b20714016800d1cb2195c003400d802200141b081c500261be41b7836306e21b3c1ed92c1288e0bcc2cd8256800f00140088361038a00b40068007031200dc00b83f100261be41b1837101b200ac1b78d4308ca) (ReplayFast.packedGroup 2 0xa800b000a00340aa8003001e202400480011a4a5154960813d100607140918aa327e100060078789002200140038009026a003c992800d0006045476b83572a2e00040854011800a0024007800d000604540aa88090e2e3b5c00890a90279)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33788 : (runProg 6 (evenMask 217) (s33788,get4 s33788 0) p33788).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1.H3 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z141 := (m.pinC 3 0 (by decide))
  have Z142 := (m.pinC 3 1 (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z161 := (m.upC 3 1 [2, 11] (by decide))
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
  have Z163 := (m.upC 3 1 [2, 35] (by decide))
  have Z164 := (m.upC 3 1 [1, 7] (by decide))
  have Z165 := (m.upC 3 1 [1, 11] (by decide))
  have Z166 := (m.upC 3 1 [1, 19] (by decide))
  have Z167 := (m.upC 3 1 [1, 35] (by decide))
  have Z168 := (m.upC 3 1 [7, 11] (by decide))
  have Z169 := (m.upC 3 1 [7, 19] (by decide))
  have Z170 := (m.upC 3 1 [7, 35] (by decide))
  have Z171 := (m.upC 3 1 [11, 19] (by decide))
  have Z172 := (m.upC 3 1 [11, 35] (by decide))
  have Z173 := (m.upC 3 1 [19, 35] (by decide))
  have Z174 := (m.lowC 3 1 [2, 1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.sepC 4 (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z258 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z295 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z345 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z347 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z351 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z352 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z353 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z614 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z727 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2739 := (m.upC 52 1 [53, 60] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2743 := (m.upC 52 1 [54, 60] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2749 := (m.upC 52 1 [60, 36] (by decide))
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3914 := (m.poolC true [26] [1, 2] 0 1 (by decide))
  have Z3958 := (m.poolC true [55] [1, 2] 0 1 (by decide))
  have Z3963 := (m.poolC true [59] [1, 2] 1 0 (by decide))
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3993 := (m.poolC true [13, 28] [1] 0 0 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3995 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4029 := (m.poolC true [13, 50] [1] 0 0 (by decide))
  have Z4037 := (m.poolC true [13, 59] [1] 0 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4043 := (m.poolC true [13, 61] [2] 0 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4129 := (m.poolC true [21, 26] [1] 0 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4131 := (m.poolC true [21, 26] [2] 0 0 (by decide))
  have Z4132 := (m.poolC true [21, 26] [2] 0 1 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4141 := (m.poolC true [21, 37] [1] 0 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4153 := (m.poolC true [21, 42] [1] 0 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4177 := (m.poolC true [21, 59] [1] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4205 := (m.poolC true [22, 37] [1] 0 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4209 := (m.poolC true [22, 38] [1] 0 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4217 := (m.poolC true [22, 42] [1] 0 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4233 := (m.poolC true [22, 50] [1] 0 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4241 := (m.poolC true [22, 59] [1] 0 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4249 := (m.poolC true [22, 62] [1] 0 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4269 := (m.poolC true [25, 38] [1] 0 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4277 := (m.poolC true [25, 42] [1] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4297 := (m.poolC true [25, 55] [1] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4321 := (m.poolC true [26, 37] [1] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4325 := (m.poolC true [26, 38] [1] 0 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4333 := (m.poolC true [26, 42] [1] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4349 := (m.poolC true [26, 50] [1] 0 0 (by decide))
  have Z4353 := (m.poolC true [26, 55] [1] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4357 := (m.poolC true [26, 59] [1] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4365 := (m.poolC true [26, 62] [1] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4385 := (m.poolC true [28, 42] [1] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4409 := (m.poolC true [28, 59] [1] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4469 := (m.poolC true [37, 38] [1] 0 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4477 := (m.poolC true [37, 42] [1] 0 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4497 := (m.poolC true [37, 55] [1] 0 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4501 := (m.poolC true [37, 59] [1] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4507 := (m.poolC true [37, 61] [2] 0 0 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4533 := (m.poolC true [38, 50] [1] 0 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4537 := (m.poolC true [38, 55] [1] 0 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4541 := (m.poolC true [38, 59] [1] 0 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4601 := (m.poolC true [42, 50] [1] 0 0 (by decide))
  have Z4605 := (m.poolC true [42, 55] [1] 0 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 61] [2] 0 0 (by decide))
  have Z4617 := (m.poolC true [42, 62] [1] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4661 := (m.poolC true [47, 59] [1] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [2] 0 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [2] 0 0 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [22, 37, 50] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5992 := (m.poolC false [5, 29] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6033 := (m.poolC false [6, 10] [48] 0 0 (by decide))
  have Z6036 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [6, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6201 := (m.poolC false [10, 33] [48] 0 0 (by decide))
  have Z6229 := (m.poolC false [10, 63] [48] 0 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6273 := (m.poolC false [12, 43] [48] 0 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 63] [48] 0 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 29] [60] 0 1 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 29] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [29, 33] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [29, 43] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6709 := (m.poolC false [51, 63] [48] 0 0 (by decide))
  have Z6715 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 29] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h45 h46 h47 h64 h78 h79 h86 h91 h95 h96 h106 h109 h114 h120 h122 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u45 := posOk (f:=f) (i:=45) ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mpr h45)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u31 := (R u95 Z1553 95)
  have u32 := (R u96 Z1606 96)
  have u42 := (R u106 Z2136 106)
  have u50 := (R u114 Z2560 114)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u57 (R u53 (R u45 Z3122 45) 53) 57)
  have u113 := (R u121 (R u117 (R u114 Z2538 114) 117) 121)
  have good : Claims4 f s33788 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3763,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z940,(R (R Z4769 u78 78) u91 91),Z940,Z940⟩,⟨Z1937,Z5537,Z1937,Z1937⟩,⟨(R u53 Z2732 53),Z7077,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u68 Z168 68),(R Z4029 u78 78),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1158,(R Z4886 u78 78),Z1158,Z1158⟩,⟨Z2050,Z5814,Z2050,Z2050⟩,⟨(R (R u121 (R Z2945 u113 113) 121) u122 122),(R (R Z7256 u64 64) u128 128),(R (R u121 (R Z2945 u113 113) 121) u122 122),(R (R u121 (R Z2945 u113 113) 121) u122 122)⟩⟩,⟨⟨(R u68 Z372 68),Z4302,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1396,(R (R Z5188 u86 86) u120 120),Z1396,Z1396⟩,⟨Z2236,(R (R Z6669 u64 64) u128 128),Z2236,Z2236⟩,⟨Z3321,(R Z7450 u47 47),Z3321,Z3321⟩⟩,⟨⟨(R u45 (R u15 Z614 15) 45),Z4518,(R u45 (R u15 Z614 15) 45),(R u45 (R u15 Z614 15) 45)⟩,⟨Z1712,Z5354,Z1712,Z1712⟩,⟨Z2491,(R (R Z6878 u46 46) u47 47),Z2491,Z2491⟩,⟨Z3568,(R (R Z7726 u64 64) u128 128),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3826,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u4 Z987 4),(R Z4792 u78 78),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1966,Z5579,Z1966,Z1966⟩,⟨(R u53 Z2756 53),Z7131,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u65 Z212 65),(R Z4134 u86 86),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R Z1203 u32 32),(R Z5061 u86 86),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R Z2081 u120 120),Z5868,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u121 Z3027 121),Z7301,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4353 u91 91) u120 120),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u96 Z1439 96),(R (R Z5218 u91 91) u120 120),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨(R u106 Z2269 106),Z6742,(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨Z3376,(R Z7486 u47 47),Z3376,Z3376⟩⟩,⟨⟨Z666,Z4609,Z666,Z666⟩,⟨Z1782,(R Z5413 u120 120),Z1782,Z1782⟩,⟨(R (R u114 (R Z2607 u113 113) 114) u122 122),Z6922,(R (R u114 (R Z2607 u113 113) 114) u122 122),(R (R u114 (R Z2607 u113 113) 114) u122 122)⟩,⟨Z3596,(R (R Z7807 u64 64) u128 128),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3866,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u53 Z1030 53),(R Z4814 u78 78),(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨(R Z2002 u47 47),Z5679,(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨(R u53 Z2820 53),Z7176,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R Z277 u86 86),(R Z4186 u86 86),(R Z277 u86 86),(R Z277 u86 86)⟩,⟨(R u121 Z1280 121),(R (R Z5091 u86 86) u91 91),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u106 Z2169 106),(R Z6160 u47 47),(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨Z3098,(R (R Z7352 u64 64) u128 128),Z3098,Z3098⟩⟩,⟨⟨(R u15 Z512 15),Z4380,(R u15 Z512 15),(R u15 Z512 15)⟩,⟨Z1500,Z5261,Z1500,Z1500⟩,⟨Z2293,Z6781,Z2293,Z2293⟩,⟨Z3455,Z7567,Z3455,Z3455⟩⟩,⟨⟨(R u15 Z760 15),(R Z4694 u120 120),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u4 Z1827 4),(R Z5457 u91 91),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2649,(R (R Z6981 u64 64) u128 128),Z2649,Z2649⟩,⟨Z3675,(R (R (R Z7847 u47 47) u64 64) u128 128),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),(R Z3914 u91 91),(R u4 Z150 4),(R u4 Z150 4)⟩,⟨Z1093,(R Z4848 u78 78),Z1093,Z1093⟩,⟨Z2024,Z5737,Z2024,Z2024⟩,⟨(R u57 Z2916 57),Z7205,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z334,Z4246,Z334,Z334⟩,⟨Z1322,(R Z5129 u86 86),Z1322,Z1322⟩,⟨(R Z2214 u47 47),(R Z6340 u47 47),(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨(R (R Z3205 u122 122) u128 128),Z7400,(R (R Z3205 u122 122) u128 128),(R (R Z3205 u122 122) u128 128)⟩⟩,⟨⟨(R u4 Z566 4),Z4420,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u96 (R u95 Z1583 95) 96),(R Z5309 u120 120),(R u96 (R u95 Z1583 95) 96),(R u96 (R u95 Z1583 95) 96)⟩,⟨(R (R Z2449 u79 79) u109 109),(R (R Z6828 u64 64) u128 128),(R (R Z2449 u79 79) u109 109),(R (R Z2449 u79 79) u109 109)⟩,⟨Z3528,Z7633,Z3528,Z3528⟩⟩,⟨⟨(R Z859 u113 113),Z4729,(R Z859 u113 113),(R Z859 u113 113)⟩,⟨(R u68 Z1863 68),(R (R Z5503 u91 91) u120 120),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u114 Z2694 114),Z7037,(R u114 Z2694 114),(R u114 Z2694 114)⟩,Z3726⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3789,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z966,(R Z4775 u78 78),Z966,Z966⟩,⟨(R Z1948 u46 46),Z5552,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u117 Z2739 117),Z7083,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u68 Z172 68),(R Z4042 u78 78),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u95 Z1164 95),(R Z4895 u78 78),(R u95 Z1164 95),(R u95 Z1164 95)⟩,⟨Z2055,Z5844,Z2055,Z2055⟩,⟨Z2999,(R Z7279 u46 46),Z2999,Z2999⟩⟩,⟨⟨(R u68 Z379 68),Z4309,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1404,(R Z5192 u86 86),Z1404,Z1404⟩,⟨Z2240,(R (R (R Z6708 u47 47) u64 64) u128 128),Z2240,Z2240⟩,⟨Z3331,(R Z7465 u47 47),Z3331,Z3331⟩⟩,⟨⟨(R (R (R Z648 u78 78) u79 79) u109 109),(R Z4537 u120 120),(R (R (R Z648 u78 78) u79 79) u109 109),(R (R (R Z648 u78 78) u79 79) u109 109)⟩,⟨(R u106 Z1743 106),(R Z5369 u120 120),(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨(R Z2501 u128 128),Z6884,(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨Z3577,(R Z7745 u47 47),Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3830,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u68 Z1002 68),(R Z4797 u78 78),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1971,(R Z5583 u120 120),Z1971,Z1971⟩,⟨(R u53 Z2763 53),(R Z7148 u46 46),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u65 Z219 65),(R Z4146 u86 86),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u96 Z1213 96),(R Z5070 u86 86),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R u57 Z2097 57),Z5872,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u121 Z3039 121),(R (R Z7306 u64 64) u128 128),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z461,(R Z4357 u91 91),Z461,Z461⟩,⟨(R (R Z1470 u31 31) u61 61),Z5223,(R (R Z1470 u31 31) u61 61),(R (R Z1470 u31 31) u61 61)⟩,⟨Z2273,Z6748,Z2273,Z2273⟩,⟨Z3412,(R (R Z7500 u64 64) u128 128),Z3412,Z3412⟩⟩,⟨⟨(R Z676 u46 46),Z4615,(R Z676 u46 46),(R Z676 u46 46)⟩,⟨Z1790,Z5417,Z1790,Z1790⟩,⟨(R (R u114 (R Z2611 u113 113) 114) u122 122),Z6934,(R (R u114 (R Z2611 u113 113) 114) u122 122),(R (R u114 (R Z2611 u113 113) 114) u122 122)⟩,⟨Z3633,(R (R Z7817 u64 64) u128 128),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3875,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u53 Z1038 53),(R Z4821 u78 78),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z2007,Z5701,Z2007,Z2007⟩,⟨(R u117 Z2844 117),(R Z7185 u47 47),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u15 Z289 15),Z4205,(R u15 Z289 15),(R u15 Z289 15)⟩,⟨Z1300,(R (R (R Z5098 u86 86) u91 91) u120 120),Z1300,Z1300⟩,⟨(R u106 Z2180 106),Z6184,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R Z3102 u122 122),(R Z7359 u47 47),(R Z3102 u122 122),(R Z3102 u122 122)⟩⟩,⟨⟨(R (R Z544 u79 79) u91 91),Z4393,(R (R Z544 u79 79) u91 91),(R (R Z544 u79 79) u91 91)⟩,⟨Z1508,Z5282,Z1508,Z1508⟩,⟨(R (R (R u45 Z2320 45) u46 46) u61 61),(R Z6789 u46 46),(R (R (R u45 Z2320 45) u46 46) u61 61),(R (R (R u45 Z2320 45) u46 46) u61 61)⟩,⟨Z3462,Z7582,Z3462,Z3462⟩⟩,⟨⟨(R Z784 u32 32),Z4705,(R Z784 u32 32),(R Z784 u32 32)⟩,⟨(R u4 Z1834 4),(R Z5476 u91 91),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R Z2662 u113 113),(R Z6998 u47 47),(R Z2662 u113 113),(R Z2662 u113 113)⟩,⟨Z3683,(R (R (R Z7852 u47 47) u64 64) u128 128),Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),(R (R Z3978 u78 78) u86 86),(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1129,(R (R Z4855 u78 78) u120 120),Z1129,Z1129⟩,⟨Z2028,(R Z5749 u120 120),Z2028,Z2028⟩,⟨(R u57 Z2921 57),Z7217,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u4 Z341 4),Z4258,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1331,(R Z5146 u86 86),Z1331,Z1331⟩,⟨Z2220,Z6425,Z2220,Z2220⟩,⟨(R Z3209 u122 122),(R (R Z7422 u64 64) u128 128),(R Z3209 u122 122),(R Z3209 u122 122)⟩⟩,⟨⟨(R u68 Z581 68),Z4478,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u96 (R u95 Z1634 95) 96),(R Z5313 u91 91),(R u96 (R u95 Z1634 95) 96),(R u96 (R u95 Z1634 95) 96)⟩,⟨Z2454,(R Z6836 u47 47),Z2454,Z2454⟩,⟨Z3538,(R (R Z7651 u64 64) u128 128),Z3538,Z3538⟩⟩,⟨⟨(R u114 Z899 114),(R (R (R Z4753 u78 78) u86 86) u91 91),(R u114 Z899 114),(R u114 Z899 114)⟩,⟨(R u53 (R u45 Z1879 45) 53),(R Z5507 u91 91),(R u53 (R u45 Z1879 45) 53),(R u53 (R u45 Z1879 45) 53)⟩,⟨Z2701,(R (R Z7052 u64 64) u128 128),Z2701,Z2701⟩,Z3732⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3797,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z970,(R Z4781 u78 78),Z970,Z970⟩,⟨Z1954,Z5557,Z1954,Z1954⟩,⟨(R u117 Z2744 117),Z7108,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u1 Z176 1),(R Z4046 u78 78),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u95 Z1172 95),(R (R Z4899 u78 78) u120 120),(R u95 Z1172 95),(R u95 Z1172 95)⟩,⟨Z2061,(R Z5849 u120 120),Z2061,Z2061⟩,⟨(R u57 Z3003 57),(R (R (R Z7289 u46 46) u64 64) u128 128),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4321 u91 91),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1419 u32 32),Z5205,(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2250,Z6725,Z2250,Z2250⟩,⟨Z3351,Z7474,Z3351,Z3351⟩⟩,⟨⟨Z653,Z4545,Z653,Z653⟩,⟨(R u114 Z1750 114),Z5388,(R u114 Z1750 114),(R u114 Z1750 114)⟩,⟨(R Z2505 u128 128),(R Z6898 u47 47),(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨Z3583,(R Z7756 u47 47),Z3583,Z3583⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3837,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u68 Z1010 68),(R (R Z4802 u78 78) u91 91),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1975,(R Z5659 u120 120),Z1975,Z1975⟩,⟨Z2806,(R (R Z7162 u64 64) u128 128),Z2806,Z2806⟩⟩,⟨⟨Z243,(R Z4169 u86 86),Z243,Z243⟩,⟨(R u57 Z1239 57),(R Z5079 u86 86),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u121 (R u106 Z2117 106) 121),Z6033,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨Z3072,Z7327,Z3072,Z3072⟩⟩,⟨⟨(R u106 Z476 106),(R Z4362 u91 91),(R u106 Z476 106),(R u106 Z476 106)⟩,⟨(R u95 Z1474 95),Z5230,(R u95 Z1474 95),(R u95 Z1474 95)⟩,⟨Z2278,(R (R Z6763 u64 64) u128 128),Z2278,Z2278⟩,⟨Z3418,(R (R Z7511 u64 64) u128 128),Z3418,Z3418⟩⟩,⟨⟨(R u15 Z710 15),(R Z4658 u120 120),(R u15 Z710 15),(R u15 Z710 15)⟩,⟨Z1813,(R Z5429 u91 91),Z1813,Z1813⟩,⟨Z2633,(R (R Z6945 u64 64) u128 128),Z2633,Z2633⟩,⟨Z3641,(R (R (R Z7829 u46 46) u64 64) u128 128),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3879,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u117 Z1067 117),(R Z4825 u78 78),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2011,Z5705,Z2011,Z2011⟩,⟨(R u117 Z2848 117),Z7194,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨Z304,Z4217,Z304,Z304⟩,⟨Z1310,(R Z5103 u86 86),Z1310,Z1310⟩,⟨(R (R u106 Z2187 106) u122 122),Z6236,(R (R u106 Z2187 106) u122 122),(R (R u106 Z2187 106) u122 122)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R (R Z7382 u64 64) u128 128),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u4 Z551 4),(R Z4408 u120 120),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1518,(R Z5294 u120 120),Z1518,Z1518⟩,⟨Z2388,Z6799,Z2388,Z2388⟩,⟨Z3470,(R (R Z7596 u64 64) u128 128),Z3470,Z3470⟩⟩,⟨⟨(R u1 Z814 1),(R Z4717 u120 120),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u68 Z1848 68),(R Z5480 u91 91),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2671,(R (R Z7021 u64 64) u128 128),Z2671,Z2671⟩,Z3690⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z3986 u78 78),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1141,(R Z4869 u78 78),Z1141,Z1141⟩,⟨Z2033,Z5800,Z2033,Z2033⟩,⟨(R u57 Z2928 57),(R (R Z7226 u64 64) u128 128),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u4 Z351 4),Z4270,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R Z1339 u122 122),(R Z5164 u86 86),(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨Z2225,(R (R Z6492 u64 64) u128 128),Z2225,Z2225⟩,⟨(R (R (R (R Z3234 u31 31) u47 47) u61 61) u64 64),(R (R Z7433 u64 64) u128 128),(R (R (R (R Z3234 u31 31) u47 47) u61 61) u64 64),(R (R (R (R Z3234 u31 31) u47 47) u61 61) u64 64)⟩⟩,⟨⟨(R u68 Z589 68),Z4501,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u96 (R u95 Z1640 95) 96),(R Z5326 u91 91),(R u96 (R u95 Z1640 95) 96),(R u96 (R u95 Z1640 95) 96)⟩,⟨(R (R (R Z2477 u46 46) u47 47) u64 64),(R Z6845 u47 47),(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64)⟩,⟨Z3543,(R (R Z7677 u64 64) u128 128),Z3543,Z3543⟩⟩,⟨⟨Z919,(R (R Z4759 u78 78) u86 86),Z919,Z919⟩,⟨(R u117 Z1900 117),Z5525,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u53 Z2721 53),Z7062,(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3738⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3806,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u4 Z980 4),(R Z4785 u78 78),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1962,Z5570,Z1962,Z1962⟩,⟨(R u117 Z2751 117),Z7118,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u65 Z202 65),(R (R Z4129 u86 86) u91 91),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1189,(R Z4903 u78 78),Z1189,Z1189⟩,⟨(R Z2077 u120 120),(R Z5863 u120 120),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u57 Z3013 57),Z7294,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4333 u91 91),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u96 Z1433 96),(R Z5211 u91 91),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨(R Z2264 u42 42),Z6734,(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨Z3357,(R Z7480 u47 47),Z3357,Z3357⟩⟩,⟨⟨Z658,Z4594,Z658,Z658⟩,⟨Z1771,Z5401,Z1771,Z1771⟩,⟨(R u114 Z2598 114),(R Z6913 u46 46),(R u114 Z2598 114),(R u114 Z2598 114)⟩,⟨Z3591,(R Z7766 u47 47),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3859,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u68 Z1016 68),(R (R (R Z4809 u78 78) u91 91) u120 120),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1984,Z5675,Z1984,Z1984⟩,⟨(R u53 Z2810 53),(R (R (R Z7169 u46 46) u64 64) u128 128),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨Z251,(R Z4178 u86 86),Z251,Z251⟩,⟨(R u121 Z1268 121),(R Z5086 u86 86),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u106 Z2163 106),Z6077,(R u106 Z2163 106),(R u106 Z2163 106)⟩,⟨(R Z3077 u64 64),(R (R Z7342 u64 64) u128 128),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R u15 Z499 15),Z4374,(R u15 Z499 15),(R u15 Z499 15)⟩,⟨(R u95 Z1484 95),Z5234,(R u95 Z1484 95),(R u95 Z1484 95)⟩,⟨(R u106 Z2282 106),Z6774,(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨Z3427,(R (R Z7556 u64 64) u128 128),Z3427,Z3427⟩⟩,⟨⟨(R (R (R u15 Z729 15) u31 31) u47 47),Z4664,(R (R (R u15 Z729 15) u31 31) u47 47),(R (R (R u15 Z729 15) u31 31) u47 47)⟩,⟨Z1817,(R (R Z5450 u91 91) u120 120),Z1817,Z1817⟩,⟨Z2644,Z6965,Z2644,Z2644⟩,⟨Z3651,(R (R (R Z7839 u46 46) u64 64) u128 128),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3883,(R u4 Z146 4),(R u4 Z146 4)⟩,⟨Z1084,(R Z4844 u78 78),Z1084,Z1084⟩,⟨Z2018,Z5733,Z2018,Z2018⟩,⟨(R Z2880 u64 64),(R Z7198 u46 46),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R Z329 u79 79),(R Z4238 u120 120),(R Z329 u79 79),(R Z329 u79 79)⟩,⟨Z1316,(R (R Z5111 u86 86) u120 120),Z1316,Z1316⟩,⟨Z2198,(R Z6280 u46 46),Z2198,Z2198⟩,⟨(R (R (R Z3181 u46 46) u61 61) u64 64),(R (R (R Z7394 u46 46) u64 64) u128 128),(R (R (R Z3181 u46 46) u61 61) u64 64),(R (R (R Z3181 u46 46) u61 61) u64 64)⟩⟩,⟨⟨(R u4 Z560 4),Z4413,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u96 Z1530 96),Z5304,(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨Z2433,Z6812,Z2433,Z2433⟩,⟨Z3495,(R (R Z7627 u46 46) u47 47),Z3495,Z3495⟩⟩,⟨⟨(R u65 Z845 65),Z4722,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u68 Z1857 68),(R Z5493 u91 91),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2675,(R (R Z7031 u46 46) u47 47),Z2675,Z2675⟩,Z3719⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z3994 u78 78),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R Z1154 u31 31),(R Z4874 u78 78),(R Z1154 u31 31),(R Z1154 u31 31)⟩,⟨Z2042,Z5810,Z2042,Z2042⟩,⟨(R u121 Z2938 121),Z7243,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u68 Z365 68),Z4293,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R Z1363 u31 31),(R Z5177 u86 86),(R Z1363 u31 31),(R Z1363 u31 31)⟩,⟨Z2232,Z6552,Z2232,Z2232⟩,⟨(R u95 Z3257 95),(R (R Z7443 u64 64) u128 128),(R u95 Z3257 95),(R u95 Z3257 95)⟩⟩,⟨⟨(R u15 Z602 15),Z4507,(R u15 Z602 15),(R u15 Z602 15)⟩,⟨(R u65 Z1689 65),(R Z5336 u120 120),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2484,(R (R Z6868 u64 64) u128 128),Z2484,Z2484⟩,⟨Z3550,(R (R Z7687 u64 64) u128 128),Z3550,Z3550⟩⟩,⟨⟨Z930,(R (R Z4765 u78 78) u86 86),Z930,Z930⟩,⟨(R u117 Z1913 117),Z5530,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2726 53),Z7068,(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3784,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z942,(R Z4770 u78 78),Z942,Z942⟩,⟨Z1940,(R Z5538 u120 120),Z1940,Z1940⟩,⟨(R u53 Z2735 53),(R Z7078 u46 46),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u68 Z169 68),(R Z4037 u78 78),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u95 Z1160 95),(R Z4887 u78 78),(R u95 Z1160 95),(R u95 Z1160 95)⟩,⟨Z2051,Z5815,Z2051,Z2051⟩,⟨(R u57 Z2947 57),(R (R Z7271 u64 64) u128 128),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u68 Z373 68),Z4303,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1397,(R (R Z5189 u86 86) u120 120),Z1397,Z1397⟩,⟨Z2237,(R (R Z6672 u64 64) u128 128),Z2237,Z2237⟩,⟨Z3323,(R (R Z7452 u64 64) u128 128),Z3323,Z3323⟩⟩,⟨⟨(R u45 (R u15 Z615 15) 45),Z4526,(R u45 (R u15 Z615 15) 45),(R u45 (R u15 Z615 15) 45)⟩,⟨(R Z1734 u42 42),Z5360,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2493,(R (R (R Z6880 u46 46) u64 64) u128 128),Z2493,Z2493⟩,⟨Z3570,(R (R (R Z7729 u46 46) u64 64) u128 128),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3827,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u4 Z989 4),(R Z4794 u78 78),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1968,Z5580,Z1968,Z1968⟩,⟨(R u53 Z2757 53),(R Z7133 u46 46),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u65 Z213 65),(R Z4136 u86 86),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R Z1204 u32 32),(R Z5064 u86 86),(R Z1204 u32 32),(R Z1204 u32 32)⟩,⟨(R Z2082 u120 120),(R Z5869 u120 120),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u121 Z3028 121),Z7302,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4354 u91 91) u120 120),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1444 u91 91),(R Z5219 u91 91),(R Z1444 u91 91),(R Z1444 u91 91)⟩,⟨(R u106 Z2270 106),(R Z6744 u46 46),(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨Z3378,(R (R (R Z7487 u47 47) u64 64) u128 128),Z3378,Z3378⟩⟩,⟨⟨Z669,Z4610,Z669,Z669⟩,⟨Z1787,(R Z5414 u120 120),Z1787,Z1787⟩,⟨(R (R u114 (R Z2608 u113 113) 114) u122 122),(R Z6928 u46 46),(R (R u114 (R Z2608 u113 113) 114) u122 122),(R (R u114 (R Z2608 u113 113) 114) u122 122)⟩,⟨Z3613,(R (R Z7811 u64 64) u128 128),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3868,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u53 Z1032 53),(R Z4815 u78 78),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R Z2003 u47 47),Z5690,(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u53 Z2821 53),Z7178,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R (R Z279 u78 78) u86 86),Z4190,(R (R Z279 u78 78) u86 86),(R (R Z279 u78 78) u86 86)⟩,⟨(R Z1282 u91 91),(R (R Z5093 u86 86) u91 91),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R u106 Z2173 106),(R (R Z6168 u64 64) u128 128),(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R (R Z3099 u122 122) u128 128),Z7356,(R (R Z3099 u122 122) u128 128),(R (R Z3099 u122 122) u128 128)⟩⟩,⟨⟨Z517,Z4385,Z517,Z517⟩,⟨Z1505,(R Z5264 u120 120),Z1505,Z1505⟩,⟨(R (R (R (R u45 Z2316 45) u46 46) u47 47) u61 61),Z6783,(R (R (R (R u45 Z2316 45) u46 46) u47 47) u61 61),(R (R (R (R u45 Z2316 45) u46 46) u47 47) u61 61)⟩,⟨Z3456,Z7576,Z3456,Z3456⟩⟩,⟨⟨(R u15 Z762 15),Z4697,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u4 Z1828 4),(R (R Z5460 u91 91) u120 120),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2659,Z6985,Z2659,Z2659⟩,⟨Z3679,(R (R Z7848 u64 64) u128 128),Z3679,Z3679⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),(R Z3958 u120 120),(R u4 Z151 4),(R u4 Z151 4)⟩,⟨Z1099,(R Z4850 u78 78),Z1099,Z1099⟩,⟨Z2025,(R Z5743 u120 120),Z2025,Z2025⟩,⟨(R u57 Z2917 57),(R (R Z7214 u64 64) u128 128),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u4 Z335 4),Z4249,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1325,(R (R Z5134 u86 86) u120 120),Z1325,Z1325⟩,⟨(R Z2215 u47 47),(R (R Z6345 u64 64) u128 128),(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R (R Z3206 u122 122) u128 128),Z7401,(R (R Z3206 u122 122) u128 128),(R (R Z3206 u122 122) u128 128)⟩⟩,⟨⟨(R u68 Z574 68),Z4469,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u96 (R u95 Z1588 95) 96),Z5310,(R u96 (R u95 Z1588 95) 96),(R u96 (R u95 Z1588 95) 96)⟩,⟨(R (R Z2450 u79 79) u109 109),Z6829,(R (R Z2450 u79 79) u109 109),(R (R Z2450 u79 79) u109 109)⟩,⟨Z3531,Z7641,Z3531,Z3531⟩⟩,⟨⟨Z864,Z4730,Z864,Z864⟩,⟨(R u68 Z1864 68),(R (R Z5504 u91 91) u120 120),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u114 Z2695 114),Z7038,(R u114 Z2695 114),(R u114 Z2695 114)⟩,Z3727⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3791,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z967 u91 91),(R Z4777 u78 78),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R Z1949 u46 46),Z5554,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u117 Z2740 117),(R (R Z7094 u64 64) u128 128),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u68 Z173 68),(R Z4043 u78 78),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1165,(R Z4896 u78 78),Z1165,Z1165⟩,⟨Z2056,Z5846,Z2056,Z2056⟩,⟨(R u57 Z3000 57),(R (R Z7282 u64 64) u128 128),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨Z384,Z4310,Z384,Z384⟩,⟨Z1409,Z5194,Z1409,Z1409⟩,⟨Z2241,(R (R Z6709 u64 64) u128 128),Z2241,Z2241⟩,⟨Z3337,(R (R Z7467 u64 64) u128 128),Z3337,Z3337⟩⟩,⟨⟨(R (R (R Z649 u78 78) u79 79) u109 109),(R Z4538 u120 120),(R (R (R Z649 u78 78) u79 79) u109 109),(R (R (R Z649 u78 78) u79 79) u109 109)⟩,⟨(R u114 Z1744 114),Z5371,(R u114 Z1744 114),(R u114 Z1744 114)⟩,⟨Z2502,Z6885,Z2502,Z2502⟩,⟨Z3579,(R (R Z7747 u64 64) u128 128),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3832,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u68 Z1004 68),(R Z4798 u78 78),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1972,Z5584,Z1972,Z1972⟩,⟨(R u117 (R u114 Z2784 114) 117),(R Z7149 u47 47),(R u117 (R u114 Z2784 114) 117),(R u117 (R u114 Z2784 114) 117)⟩⟩,⟨⟨Z225,(R Z4153 u86 86),Z225,Z225⟩,⟨(R u96 Z1216 96),(R (R Z5073 u86 86) u91 91),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨(R u57 (R u45 Z2100 45) 57),Z5992,(R u57 (R u45 Z2100 45) 57),(R u57 (R u45 Z2100 45) 57)⟩,⟨Z3052,(R Z7317 u47 47),Z3052,Z3052⟩⟩,⟨⟨(R Z462 u42 42),(R Z4358 u91 91),(R Z462 u42 42),(R Z462 u42 42)⟩,⟨(R (R Z1471 u31 31) u61 61),Z5224,(R (R Z1471 u31 31) u61 61),(R (R Z1471 u31 31) u61 61)⟩,⟨Z2274,Z6749,Z2274,Z2274⟩,⟨Z3413,Z7501,Z3413,Z3413⟩⟩,⟨⟨(R Z677 u46 46),Z4617,(R Z677 u46 46),(R Z677 u46 46)⟩,⟨Z1799,(R Z5419 u91 91),Z1799,Z1799⟩,⟨Z2613,Z6940,Z2613,Z2613⟩,⟨Z3635,(R (R Z7822 u64 64) u128 128),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3876,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u53 Z1039 53),(R (R Z4822 u78 78) u120 120),(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨Z2008,(R Z5702 u120 120),Z2008,Z2008⟩,⟨(R u117 Z2845 117),(R (R Z7187 u64 64) u128 128),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u15 Z290 15),Z4206,(R u15 Z290 15),(R u15 Z290 15)⟩,⟨Z1302,(R (R Z5099 u86 86) u91 91),Z1302,Z1302⟩,⟨(R (R u106 Z2183 106) u122 122),Z6201,(R (R u106 Z2183 106) u122 122),(R (R u106 Z2183 106) u122 122)⟩,⟨(R (R Z3104 u122 122) u128 128),(R (R Z7361 u64 64) u128 128),(R (R Z3104 u122 122) u128 128),(R (R Z3104 u122 122) u128 128)⟩⟩,⟨⟨(R (R Z545 u79 79) u91 91),Z4394,(R (R Z545 u79 79) u91 91),(R (R Z545 u79 79) u91 91)⟩,⟨Z1509,Z5283,Z1509,Z1509⟩,⟨(R (R (R u45 Z2321 45) u47 47) u61 61),(R Z6790 u47 47),(R (R (R u45 Z2321 45) u47 47) u61 61),(R (R (R u45 Z2321 45) u47 47) u61 61)⟩,⟨Z3465,Z7586,Z3465,Z3465⟩⟩,⟨⟨(R u96 Z803 96),(R Z4713 u120 120),(R u96 Z803 96),(R u96 Z803 96)⟩,⟨(R u4 Z1836 4),(R (R Z5477 u91 91) u120 120),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R Z2663 u113 113),(R (R Z7000 u64 64) u128 128),(R Z2663 u113 113),(R Z2663 u113 113)⟩,Z3684⟩⟩,⟨⟨⟨(R u4 Z156 4),(R (R Z3980 u78 78) u86 86),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1130,(R Z4856 u78 78),Z1130,Z1130⟩,⟨Z2029,Z5750,Z2029,Z2029⟩,⟨(R u57 Z2922 57),Z7220,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u4 Z345 4),Z4265,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R Z1336 u122 122),(R (R Z5161 u86 86) u120 120),(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨Z2221,(R (R Z6448 u64 64) u128 128),Z2221,Z2221⟩,⟨Z3211,Z7428,Z3211,Z3211⟩⟩,⟨⟨(R u68 Z583 68),Z4493,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u96 (R u95 Z1635 95) 96),(R (R Z5323 u91 91) u120 120),(R u96 (R u95 Z1635 95) 96),(R u96 (R u95 Z1635 95) 96)⟩,⟨Z2472,(R (R Z6838 u64 64) u128 128),Z2472,Z2472⟩,⟨Z3539,Z7661,Z3539,Z3539⟩⟩,⟨⟨(R u114 Z905 114),(R (R Z4754 u78 78) u86 86),(R u114 Z905 114),(R u114 Z905 114)⟩,⟨(R u53 (R u45 Z1885 45) 53),(R Z5508 u91 91),(R u53 (R u45 Z1885 45) 53),(R u53 (R u45 Z1885 45) 53)⟩,⟨(R u114 Z2706 114),Z7053,(R u114 Z2706 114),(R u114 Z2706 114)⟩,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3799,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u4 Z973 4),(R Z4782 u78 78),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1957,Z5567,Z1957,Z1957⟩,⟨(R u117 Z2745 117),Z7112,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u1 Z180 1),(R Z4047 u78 78),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1178,(R (R Z4900 u78 78) u120 120),Z1178,Z1178⟩,⟨Z2065,Z5850,Z2065,Z2065⟩,⟨(R u57 Z3010 57),(R Z7290 u47 47),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4322 u91 91),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1420 u32 32),Z5206,(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2252,(R (R Z6730 u64 64) u128 128),Z2252,Z2252⟩,⟨Z3352,(R Z7475 u46 46),Z3352,Z3352⟩⟩,⟨⟨Z654,Z4546,Z654,Z654⟩,⟨(R u114 (R u106 Z1755 106) 114),Z5389,(R u114 (R u106 Z1755 106) 114),(R u114 (R u106 Z1755 106) 114)⟩,⟨(R Z2506 u128 128),(R (R Z6900 u64 64) u128 128),(R Z2506 u128 128),(R Z2506 u128 128)⟩,⟨Z3585,(R (R Z7758 u64 64) u128 128),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3840,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u68 Z1012 68),(R (R Z4804 u78 78) u91 91),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1976,Z5661,Z1976,Z1976⟩,⟨(R u53 Z2807 53),(R Z7164 u47 47),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨Z248,(R Z4170 u86 86),Z248,Z248⟩,⟨(R u57 Z1242 57),(R Z5081 u86 86),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 (R u106 Z2119 106) 121),Z6036,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R Z3073 u64 64),(R (R Z7331 u64 64) u128 128),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u106 Z482 106),(R Z4365 u91 91),(R u106 Z482 106),(R u106 Z482 106)⟩,⟨(R u95 Z1475 95),(R Z5231 u120 120),(R u95 Z1475 95),(R u95 Z1475 95)⟩,⟨(R u106 Z2279 106),Z6764,(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨Z3420,(R (R Z7521 u64 64) u128 128),Z3420,Z3420⟩⟩,⟨⟨(R u15 Z716 15),Z4661,(R u15 Z716 15),(R u15 Z716 15)⟩,⟨Z1814,(R Z5430 u91 91),Z1814,Z1814⟩,⟨Z2634,Z6953,Z2634,Z2634⟩,⟨Z3642,(R (R (R Z7831 u47 47) u64 64) u128 128),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3880,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u117 Z1069 117),(R Z4838 u78 78),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2012,Z5706,Z2012,Z2012⟩,⟨(R Z2857 u120 120),Z7195,(R Z2857 u120 120),(R Z2857 u120 120)⟩⟩,⟨⟨Z317,Z4218,Z317,Z317⟩,⟨Z1312,(R Z5104 u86 86),Z1312,Z1312⟩,⟨(R (R u106 Z2188 106) u122 122),Z6256,(R (R u106 Z2188 106) u122 122),(R (R u106 Z2188 106) u122 122)⟩,⟨Z3158,(R (R Z7387 u64 64) u128 128),Z3158,Z3158⟩⟩,⟨⟨(R u4 Z554 4),Z4409,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1519,Z5295,Z1519,Z1519⟩,⟨(R u106 Z2391 106),Z6800,(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨Z3471,(R (R Z7617 u64 64) u128 128),Z3471,Z3471⟩⟩,⟨⟨(R u1 Z823 1),(R Z4718 u120 120),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u68 Z1851 68),(R (R Z5490 u91 91) u120 120),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2672,(R (R Z7026 u64 64) u128 128),Z2672,Z2672⟩,Z3691⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z3988 u78 78),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R Z1150 u31 31),(R Z4871 u78 78),(R Z1150 u31 31),(R Z1150 u31 31)⟩,⟨Z2034,Z5801,Z2034,Z2034⟩,⟨(R (R u57 Z2929 57) u61 61),Z7236,(R (R u57 Z2929 57) u61 61),(R (R u57 Z2929 57) u61 61)⟩⟩,⟨⟨(R u4 Z352 4),Z4277,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R Z1340 u122 122),(R (R Z5174 u86 86) u120 120),(R Z1340 u122 122),(R Z1340 u122 122)⟩,⟨Z2226,Z6496,Z2226,Z2226⟩,⟨(R (R (R (R Z3235 u31 31) u47 47) u61 61) u64 64),Z7434,(R (R (R (R Z3235 u31 31) u47 47) u61 61) u64 64),(R (R (R (R Z3235 u31 31) u47 47) u61 61) u64 64)⟩⟩,⟨⟨(R u68 Z590 68),Z4502,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u96 Z1649 96),Z5328,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R Z6847 u64 64) u128 128),(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R (R Z2478 u46 46) u47 47) u64 64)⟩,⟨Z3546,(R (R Z7681 u64 64) u128 128),Z3546,Z3546⟩⟩,⟨⟨Z922,(R (R Z4761 u78 78) u86 86),Z922,Z922⟩,⟨(R u117 Z1903 117),Z5527,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2722 53),(R Z7064 u46 46),(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3739⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3808,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u4 Z982 4),(R Z4787 u78 78),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1963,Z5571,Z1963,Z1963⟩,⟨(R u117 (R Z2752 u113 113) 117),Z7123,(R u117 (R Z2752 u113 113) 117),(R u117 (R Z2752 u113 113) 117)⟩⟩,⟨⟨(R u65 Z206 65),(R (R Z4130 u86 86) u91 91),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1192,(R Z5057 u86 86),Z1192,Z1192⟩,⟨Z2078,(R Z5864 u120 120),Z2078,Z2078⟩,⟨(R u57 Z3014 57),Z7295,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4334 u91 91),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1435,(R Z5213 u91 91),Z1435,Z1435⟩,⟨(R Z2266 u42 42),Z6737,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨Z3359,(R (R Z7482 u64 64) u128 128),Z3359,Z3359⟩⟩,⟨⟨Z660,Z4601,Z660,Z660⟩,⟨Z1773,Z5402,Z1773,Z1773⟩,⟨(R u114 Z2599 114),(R Z6914 u47 47),(R u114 Z2599 114),(R u114 Z2599 114)⟩,⟨Z3593,(R (R (R Z7767 u47 47) u64 64) u128 128),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3860,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1018,(R (R Z4810 u78 78) u91 91),Z1018,Z1018⟩,⟨(R Z1998 u47 47),(R Z5676 u120 120),(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u53 Z2817 53),(R Z7170 u47 47),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z253,(R Z4181 u86 86),Z253,Z253⟩,⟨(R u121 Z1270 121),(R Z5087 u86 86),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u106 Z2164 106),(R Z6092 u47 47),(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨Z3086,Z7343,Z3086,Z3086⟩⟩,⟨⟨(R u15 Z500 15),Z4375,(R u15 Z500 15),(R u15 Z500 15)⟩,⟨(R u95 Z1485 95),Z5249,(R u95 Z1485 95),(R u95 Z1485 95)⟩,⟨(R u106 Z2284 106),(R Z6775 u46 46),(R u106 Z2284 106),(R u106 Z2284 106)⟩,⟨Z3428,(R (R Z7560 u64 64) u128 128),Z3428,Z3428⟩⟩,⟨⟨(R (R (R u15 Z731 15) u31 31) u47 47),Z4666,(R (R (R u15 Z731 15) u31 31) u47 47),(R (R (R u15 Z731 15) u31 31) u47 47)⟩,⟨Z1818,(R Z5451 u91 91),Z1818,Z1818⟩,⟨Z2645,(R (R Z6970 u64 64) u128 128),Z2645,Z2645⟩,⟨Z3671,(R (R (R Z7841 u47 47) u64 64) u128 128),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3884,(R u4 Z147 4),(R u4 Z147 4)⟩,⟨Z1087,(R (R Z4845 u78 78) u120 120),Z1087,Z1087⟩,⟨Z2020,(R Z5734 u120 120),Z2020,Z2020⟩,⟨(R Z2881 u64 64),(R Z7199 u47 47),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨Z330,Z4241,Z330,Z330⟩,⟨Z1317,(R Z5112 u86 86),Z1317,Z1317⟩,⟨Z2204,(R Z6284 u47 47),Z2204,Z2204⟩,⟨(R (R (R Z3182 u46 46) u61 61) u64 64),(R Z7395 u47 47),(R (R (R Z3182 u46 46) u61 61) u64 64),(R (R (R Z3182 u46 46) u61 61) u64 64)⟩⟩,⟨⟨(R u4 Z561 4),Z4414,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u96 Z1539 96),Z5305,(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨Z2435,Z6813,Z2435,Z2435⟩,⟨Z3498,(R (R (R Z7629 u46 46) u64 64) u128 128),Z3498,Z3498⟩⟩,⟨⟨(R u65 Z849 65),Z4723,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u68 Z1859 68),(R (R Z5499 u91 91) u120 120),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2684,(R (R (R Z7033 u46 46) u64 64) u128 128),Z2684,Z2684⟩,Z3721⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z3995 u78 78),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R Z1155 u31 31),(R Z4875 u78 78),(R Z1155 u31 31),(R Z1155 u31 31)⟩,⟨Z2044,(R Z5811 u120 120),Z2044,Z2044⟩,⟨(R u121 Z2940 121),(R Z7245 u47 47),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u68 Z366 68),Z4294,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R Z1364 u31 31),(R (R Z5183 u86 86) u120 120),(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨Z2233,(R (R Z6568 u64 64) u128 128),Z2233,Z2233⟩,⟨(R Z3258 u128 128),Z7447,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R u45 (R u15 Z603 15) 45),Z4509,(R u45 (R u15 Z603 15) 45),(R u45 (R u15 Z603 15) 45)⟩,⟨(R u65 Z1698 65),Z5337,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2485,(R (R Z6873 u64 64) u128 128),Z2485,Z2485⟩,⟨Z3563,(R (R Z7696 u64 64) u128 128),Z3563,Z3563⟩⟩,⟨⟨Z932,(R (R Z4766 u78 78) u86 86),Z932,Z932⟩,⟨(R Z1919 u109 109),Z5531,(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u53 Z2728 53),Z7071,(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3786,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z956,(R Z4772 u78 78),Z956,Z956⟩,⟨Z1943,Z5539,Z1943,Z1943⟩,⟨(R (R u53 Z2736 53) u61 61),(R Z7079 u47 47),(R (R u53 Z2736 53) u61 61),(R (R u53 Z2736 53) u61 61)⟩⟩,⟨⟨(R u68 Z170 68),(R Z4039 u78 78),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1161,(R Z4888 u78 78),Z1161,Z1161⟩,⟨Z2052,Z5816,Z2052,Z2052⟩,⟨(R u57 Z2950 57),(R Z7274 u46 46),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u68 Z377 68),Z4305,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1398,(R Z5190 u86 86),Z1398,Z1398⟩,⟨Z2238,(R (R Z6688 u64 64) u128 128),Z2238,Z2238⟩,⟨Z3325,Z7462,Z3325,Z3325⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),Z4533,(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨(R (R Z1736 u42 42) u50 50),Z5361,(R (R Z1736 u42 42) u50 50),(R (R Z1736 u42 42) u50 50)⟩,⟨Z2495,(R (R (R Z6882 u47 47) u64 64) u128 128),Z2495,Z2495⟩,⟨Z3574,(R (R (R Z7731 u47 47) u64 64) u128 128),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3828,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u4 Z990 4),(R (R Z4795 u78 78) u120 120),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1969,(R Z5581 u120 120),Z1969,Z1969⟩,⟨(R u53 Z2761 53),(R Z7134 u47 47),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u65 Z214 65),(R Z4141 u86 86),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R Z1207 u32 32),(R Z5066 u86 86),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2083,(R Z5870 u120 120),Z2083,Z2083⟩,⟨(R u121 Z3036 121),(R Z7303 u46 46),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨Z436,(R (R Z4355 u91 91) u120 120),Z436,Z436⟩,⟨Z1447,(R Z5220 u91 91),Z1447,Z1447⟩,⟨(R u106 Z2271 106),(R Z6745 u47 47),(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨Z3380,(R (R Z7488 u64 64) u128 128),Z3380,Z3380⟩⟩,⟨⟨(R Z674 u46 46),Z4613,(R Z674 u46 46),(R Z674 u46 46)⟩,⟨Z1788,Z5415,Z1788,Z1788⟩,⟨(R u114 (R Z2609 u113 113) 114),(R Z6929 u47 47),(R u114 (R Z2609 u113 113) 114),(R u114 (R Z2609 u113 113) 114)⟩,⟨Z3620,(R (R (R Z7814 u46 46) u64 64) u128 128),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3873,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u53 Z1033 53),(R Z4817 u78 78),(R u53 Z1033 53),(R u53 Z1033 53)⟩,⟨Z2004,(R Z5698 u120 120),Z2004,Z2004⟩,⟨(R u53 Z2822 53),Z7183,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R (R Z280 u78 78) u86 86),(R Z4194 u91 91),(R (R Z280 u78 78) u86 86),(R (R Z280 u78 78) u86 86)⟩,⟨Z1288,(R (R Z5095 u86 86) u91 91),Z1288,Z1288⟩,⟨(R u106 Z2175 106),Z6172,(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R (R Z3100 u122 122) u128 128),Z7357,(R (R Z3100 u122 122) u128 128),(R (R Z3100 u122 122) u128 128)⟩⟩,⟨⟨(R (R Z540 u79 79) u91 91),Z4386,(R (R Z540 u79 79) u91 91),(R (R Z540 u79 79) u91 91)⟩,⟨Z1506,Z5266,Z1506,Z1506⟩,⟨(R (R (R (R u45 Z2318 45) u46 46) u47 47) u61 61),Z6787,(R (R (R (R u45 Z2318 45) u46 46) u47 47) u61 61),(R (R (R (R u45 Z2318 45) u46 46) u47 47) u61 61)⟩,⟨Z3458,(R (R Z7577 u64 64) u128 128),Z3458,Z3458⟩⟩,⟨⟨(R u15 Z765 15),Z4701,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u4 Z1831 4),(R Z5461 u91 91),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R Z2660 u113 113),(R Z6989 u47 47),(R Z2660 u113 113),(R Z2660 u113 113)⟩,⟨Z3680,(R (R (R (R Z7850 u46 46) u47 47) u64 64) u128 128),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3963,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1100,(R Z4852 u78 78),Z1100,Z1100⟩,⟨Z2026,Z5745,Z2026,Z2026⟩,⟨(R u57 Z2918 57),Z7215,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u4 Z339 4),Z4250,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1326,(R Z5136 u86 86),Z1326,Z1326⟩,⟨Z2216,(R (R Z6348 u64 64) u128 128),Z2216,Z2216⟩,⟨(R (R Z3207 u122 122) u128 128),(R (R Z7410 u64 64) u128 128),(R (R Z3207 u122 122) u128 128),(R (R Z3207 u122 122) u128 128)⟩⟩,⟨⟨(R u68 Z577 68),Z4470,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u95 (R (R Z1605 u79 79) u91 91) 95),Z5311,(R u95 (R (R Z1605 u79 79) u91 91) 95),(R u95 (R (R Z1605 u79 79) u91 91) 95)⟩,⟨(R (R Z2451 u79 79) u109 109),Z6833,(R (R Z2451 u79 79) u109 109),(R (R Z2451 u79 79) u109 109)⟩,⟨Z3534,(R (R Z7642 u64 64) u128 128),Z3534,Z3534⟩⟩,⟨⟨Z869,(R (R Z4751 u78 78) u86 86),Z869,Z869⟩,⟨Z1871,(R (R Z5505 u91 91) u120 120),Z1871,Z1871⟩,⟨(R u114 Z2696 114),Z7042,(R u114 Z2696 114),(R u114 Z2696 114)⟩,Z3729⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3792,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z968 u91 91),(R Z4779 u78 78),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z1951,(R Z5555 u120 120),Z1951,Z1951⟩,⟨(R u117 Z2741 117),(R (R Z7106 u64 64) u128 128),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u68 Z174 68),(R Z4044 u78 78),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1167,(R Z4897 u78 78),Z1167,Z1167⟩,⟨Z2058,(R Z5847 u120 120),Z2058,Z2058⟩,⟨(R u57 Z3001 57),(R (R Z7286 u64 64) u128 128),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨Z387,(R Z4314 u91 91),Z387,Z387⟩,⟨(R Z1415 u32 32),Z5196,(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2242,Z6715,Z2242,Z2242⟩,⟨Z3339,(R Z7470 u46 46),Z3339,Z3339⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),Z4541,(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨(R u114 (R u106 Z1746 106) 114),Z5372,(R u114 (R u106 Z1746 106) 114),(R u114 (R u106 Z1746 106) 114)⟩,⟨(R Z2503 u128 128),Z6886,(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3581,(R Z7751 u47 47),Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3833,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u68 Z1006 68),(R (R Z4799 u78 78) u91 91),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1973,Z5586,Z1973,Z1973⟩,⟨(R u117 (R u114 Z2785 114) 117),(R (R Z7157 u64 64) u128 128),(R u117 (R u114 Z2785 114) 117),(R u117 (R u114 Z2785 114) 117)⟩⟩,⟨⟨Z228,(R Z4154 u86 86),Z228,Z228⟩,⟨(R (R Z1231 u86 86) u120 120),(R Z5074 u86 86),(R (R Z1231 u86 86) u120 120),(R (R Z1231 u86 86) u120 120)⟩,⟨(R u57 (R u45 Z2102 45) 57),(R Z6020 u47 47),(R u57 (R u45 Z2102 45) 57),(R u57 (R u45 Z2102 45) 57)⟩,⟨Z3066,(R (R Z7319 u64 64) u128 128),Z3066,Z3066⟩⟩,⟨⟨(R Z464 u42 42),(R Z4359 u91 91),(R Z464 u42 42),(R Z464 u42 42)⟩,⟨(R Z1472 u61 61),Z5226,(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨Z2275,Z6750,Z2275,Z2275⟩,⟨Z3415,Z7502,Z3415,Z3415⟩⟩,⟨⟨(R u15 Z706 15),Z4618,(R u15 Z706 15),(R u15 Z706 15)⟩,⟨Z1803,(R (R Z5427 u91 91) u120 120),Z1803,Z1803⟩,⟨Z2623,(R Z6942 u46 46),Z2623,Z2623⟩,⟨Z3637,(R (R Z7826 u64 64) u128 128),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3877,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u117 Z1064 117),(R Z4823 u78 78),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z2009,(R Z5703 u120 120),Z2009,Z2009⟩,⟨(R u117 Z2846 117),Z7190,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u15 Z295 15),Z4209,(R u15 Z295 15),(R u15 Z295 15)⟩,⟨Z1305,(R (R Z5100 u86 86) u91 91),Z1305,Z1305⟩,⟨(R (R u106 Z2185 106) u122 122),(R (R Z6229 u64 64) u128 128),(R (R u106 Z2185 106) u122 122),(R (R u106 Z2185 106) u122 122)⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7373 u46 46),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨Z546,Z4396,Z546,Z546⟩,⟨Z1510,Z5284,Z1510,Z1510⟩,⟨(R u106 Z2385 106),(R (R Z6792 u64 64) u128 128),(R u106 Z2385 106),(R u106 Z2385 106)⟩,⟨Z3467,(R (R Z7587 u64 64) u128 128),Z3467,Z3467⟩⟩,⟨⟨(R u96 Z804 96),(R Z4714 u120 120),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R u4 Z1837 4),(R Z5478 u91 91),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R Z2665 u113 113),Z7010,(R Z2665 u113 113),(R Z2665 u113 113)⟩,Z3686⟩⟩,⟨⟨⟨(R u4 Z157 4),(R Z3982 u78 78),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1132,(R Z4857 u78 78),Z1132,Z1132⟩,⟨Z2030,Z5752,Z2030,Z2030⟩,⟨(R u57 Z2926 57),(R Z7224 u47 47),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u4 Z346 4),Z4266,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R Z1337 u122 122),(R Z5162 u86 86),(R Z1337 u122 122),(R Z1337 u122 122)⟩,⟨Z2222,Z6469,Z2222,Z2222⟩,⟨(R (R (R Z3232 u47 47) u61 61) u64 64),(R Z7431 u47 47),(R (R (R Z3232 u47 47) u61 61) u64 64),(R (R (R Z3232 u47 47) u61 61) u64 64)⟩⟩,⟨⟨(R u68 Z586 68),(R Z4497 u120 120),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u96 (R u95 Z1637 95) 96),(R Z5324 u91 91),(R u96 (R u95 Z1637 95) 96),(R u96 (R u95 Z1637 95) 96)⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),Z6843,(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,⟨Z3540,(R (R Z7666 u64 64) u128 128),Z3540,Z3540⟩⟩,⟨⟨(R Z911 u86 86),(R (R Z4756 u78 78) u86 86),(R Z911 u86 86),(R Z911 u86 86)⟩,⟨(R u53 (R u45 Z1888 45) 53),Z5521,(R u53 (R u45 Z1888 45) 53),(R u53 (R u45 Z1888 45) 53)⟩,⟨(R u114 Z2707 114),Z7057,(R u114 Z2707 114),(R u114 Z2707 114)⟩,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3801,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u4 Z976 4),(R Z4783 u78 78),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1959,(R Z5568 u120 120),Z1959,Z1959⟩,⟨(R u117 Z2749 117),(R Z7115 u47 47),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u1 Z181 1),(R Z4122 u86 86),(R u1 Z181 1),(R u1 Z181 1)⟩,⟨Z1182,(R Z4901 u78 78),Z1182,Z1182⟩,⟨Z2067,Z5851,Z2067,Z2067⟩,⟨(R u57 Z3011 57),(R (R (R Z7291 u47 47) u64 64) u128 128),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4325 u91 91),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u96 Z1431 96),(R Z5208 u91 91),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨Z2259,Z6732,Z2259,Z2259⟩,⟨Z3353,(R Z7476 u47 47),Z3353,Z3353⟩⟩,⟨⟨Z655,Z4549,Z655,Z655⟩,⟨Z1765,(R Z5399 u120 120),Z1765,Z1765⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6904,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3586,(R (R Z7762 u64 64) u128 128),Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3854,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u68 Z1013 68),(R (R Z4806 u78 78) u91 91),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1977,Z5662,Z1977,Z1977⟩,⟨(R u53 Z2808 53),(R (R Z7166 u64 64) u128 128),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨Z249,(R (R Z4174 u86 86) u120 120),Z249,Z249⟩,⟨(R u57 Z1248 57),(R (R Z5084 u86 86) u120 120),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 Z2123 121),Z6040,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R Z3074 u64 64),Z7333,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R Z487 u78 78),(R Z4366 u91 91),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R u95 Z1476 95),Z5232,(R u95 Z1476 95),(R u95 Z1476 95)⟩,⟨(R u106 Z2280 106),Z6768,(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨Z3422,(R Z7528 u47 47),Z3422,Z3422⟩⟩,⟨⟨(R (R u15 Z727 15) u47 47),Z4662,(R (R u15 Z727 15) u47 47),(R (R u15 Z727 15) u47 47)⟩,⟨Z1815,(R Z5445 u91 91),Z1815,Z1815⟩,⟨Z2635,(R (R Z6958 u64 64) u128 128),Z2635,Z2635⟩,⟨Z3644,(R (R Z7832 u64 64) u128 128),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3881,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R Z1070 u86 86),(R Z4840 u78 78),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2013,Z5707,Z2013,Z2013⟩,⟨Z2869,Z7196,Z2869,Z2869⟩⟩,⟨⟨Z323,Z4226,Z323,Z323⟩,⟨Z1313,(R Z5108 u86 86),Z1313,Z1313⟩,⟨Z2189,Z6272,Z2189,Z2189⟩,⟨(R (R (R Z3179 u46 46) u61 61) u64 64),(R (R Z7391 u64 64) u128 128),(R (R (R Z3179 u46 46) u61 61) u64 64),(R (R (R Z3179 u46 46) u61 61) u64 64)⟩⟩,⟨⟨(R u4 Z555 4),Z4410,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1520,Z5296,Z1520,Z1520⟩,⟨(R (R Z2398 u78 78) u109 109),(R (R Z6805 u64 64) u128 128),(R (R Z2398 u78 78) u109 109),(R (R Z2398 u78 78) u109 109)⟩,⟨Z3472,(R (R Z7622 u64 64) u128 128),Z3472,Z3472⟩⟩,⟨⟨(R u65 Z840 65),(R Z4719 u120 120),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u68 Z1853 68),(R Z5491 u91 91),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2673,(R Z7027 u46 46),Z2673,Z2673⟩,Z3696⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R Z3992 u78 78) u91 91),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R Z1151 u31 31),(R (R Z4872 u78 78) u120 120),(R Z1151 u31 31),(R Z1151 u31 31)⟩,⟨Z2036,(R Z5807 u120 120),Z2036,Z2036⟩,⟨(R u121 Z2935 121),(R (R Z7237 u64 64) u128 128),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u4 Z353 4),Z4278,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1343,(R Z5175 u86 86),Z1343,Z1343⟩,⟨Z2228,(R (R Z6532 u64 64) u128 128),Z2228,Z2228⟩,⟨(R (R (R Z3237 u31 31) u47 47) u61 61),Z7439,(R (R (R Z3237 u31 31) u47 47) u61 61),(R (R (R Z3237 u31 31) u47 47) u61 61)⟩⟩,⟨⟨(R u68 Z592 68),Z4505,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R (R u96 Z1658 96) u128 128),Z5333,(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨Z2481,(R Z6859 u46 46),Z2481,Z2481⟩,⟨Z3547,(R (R (R Z7684 u46 46) u64 64) u128 128),Z3547,Z3547⟩⟩,⟨⟨Z924,(R (R Z4763 u78 78) u86 86),Z924,Z924⟩,⟨(R u117 Z1907 117),(R Z5528 u120 120),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2724 53),(R Z7065 u47 47),(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3741⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3809,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u4 Z984 4),(R Z4788 u78 78),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1964,(R Z5577 u120 120),Z1964,Z1964⟩,⟨Z2753,(R Z7125 u47 47),Z2753,Z2753⟩⟩,⟨⟨(R u65 Z207 65),(R (R Z4131 u86 86) u91 91),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1195,(R (R Z5058 u86 86) u91 91),Z1195,Z1195⟩,⟨(R Z2079 u120 120),(R Z5865 u120 120),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u57 Z3015 57),Z7296,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4344 u91 91),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1436,(R Z5215 u91 91),Z1436,Z1436⟩,⟨Z2267,Z6738,Z2267,Z2267⟩,⟨Z3373,(R (R Z7483 u46 46) u47 47),Z3373,Z3373⟩⟩,⟨⟨Z663,(R Z4605 u120 120),Z663,Z663⟩,⟨Z1777,(R Z5408 u120 120),Z1777,Z1777⟩,⟨(R u114 Z2602 114),(R (R Z6916 u64 64) u128 128),(R u114 Z2602 114),(R u114 Z2602 114)⟩,⟨Z3594,(R (R Z7768 u64 64) u128 128),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3861,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1023,(R (R Z4811 u78 78) u91 91),Z1023,Z1023⟩,⟨Z2000,Z5677,Z2000,Z2000⟩,⟨(R u53 Z2818 53),(R (R (R Z7171 u47 47) u64 64) u128 128),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z258,(R Z4182 u86 86),Z258,Z258⟩,⟨(R u121 Z1271 121),(R (R Z5088 u86 86) u91 91),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u106 Z2166 106),(R (R Z6100 u64 64) u128 128),(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨Z3087,Z7348,Z3087,Z3087⟩⟩,⟨⟨(R u15 Z505 15),Z4376,(R u15 Z505 15),(R u15 Z505 15)⟩,⟨(R u95 Z1487 95),Z5253,(R u95 Z1487 95),(R u95 Z1487 95)⟩,⟨Z2285,(R Z6776 u47 47),Z2285,Z2285⟩,⟨Z3451,(R (R (R Z7565 u47 47) u64 64) u128 128),Z3451,Z3451⟩⟩,⟨⟨Z758,Z4670,Z758,Z758⟩,⟨(R u4 Z1822 4),(R Z5452 u91 91),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2646,Z6976,Z2646,Z2646⟩,⟨Z3672,(R (R Z7842 u64 64) u128 128),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u4 Z148 4),Z3885,(R u4 Z148 4),(R u4 Z148 4)⟩,⟨Z1088,(R Z4846 u78 78),Z1088,Z1088⟩,⟨Z2021,Z5735,Z2021,Z2021⟩,⟨(R Z2883 u64 64),(R (R Z7201 u64 64) u128 128),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R Z332 u79 79),Z4242,(R Z332 u79 79),(R Z332 u79 79)⟩,⟨Z1319,(R Z5113 u86 86),Z1319,Z1319⟩,⟨(R Z2210 u47 47),(R (R Z6292 u64 64) u128 128),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R (R Z3183 u46 46) u61 61),(R (R (R Z7396 u47 47) u64 64) u128 128),(R (R Z3183 u46 46) u61 61),(R (R Z3183 u46 46) u61 61)⟩⟩,⟨⟨(R u4 Z563 4),Z4416,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R (R Z1551 u78 78) u86 86),(R Z5307 u120 120),(R (R Z1551 u78 78) u86 86),(R (R Z1551 u78 78) u86 86)⟩,⟨Z2444,Z6823,Z2444,Z2444⟩,⟨Z3505,(R (R (R Z7631 u47 47) u64 64) u128 128),Z3505,Z3505⟩⟩,⟨⟨(R u65 Z851 65),Z4725,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u68 Z1860 68),(R Z5500 u91 91),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R Z2690 u50 50),(R (R (R Z7035 u47 47) u64 64) u128 128),(R Z2690 u50 50),(R Z2690 u50 50)⟩,Z3722⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z3996 u78 78),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1156,(R Z4884 u78 78),Z1156,Z1156⟩,⟨Z2046,(R Z5812 u120 120),Z2046,Z2046⟩,⟨(R u121 Z2941 121),(R (R Z7247 u64 64) u128 128),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u68 Z367 68),(R Z4297 u120 120),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R Z1367 u31 31),(R Z5185 u86 86),(R Z1367 u31 31),(R Z1367 u31 31)⟩,⟨Z2234,(R (R Z6628 u64 64) u128 128),Z2234,Z2234⟩,⟨Z3317,Z7448,Z3317,Z3317⟩⟩,⟨⟨(R u45 Z609 45),Z4510,(R u45 Z609 45),(R u45 Z609 45)⟩,⟨(R u65 Z1700 65),Z5338,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2487,(R Z6875 u47 47),Z2487,Z2487⟩,⟨Z3564,(R (R Z7717 u64 64) u128 128),Z3564,Z3564⟩⟩,⟨⟨Z935,(R (R Z4767 u78 78) u86 86),Z935,Z935⟩,⟨Z1924,Z5533,Z1924,Z1924⟩,⟨(R u53 Z2729 53),Z7072,(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3761⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3787,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z964 u91 91),(R Z4773 u78 78),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R Z1945 u46 46),Z5540,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u117 Z2737 117),(R (R Z7081 u64 64) u128 128),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u68 Z171 68),(R Z4041 u78 78),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u95 Z1163 95),(R (R Z4894 u78 78) u120 120),(R u95 Z1163 95),(R u95 Z1163 95)⟩,⟨Z2053,(R Z5843 u120 120),Z2053,Z2053⟩,⟨(R u57 Z2953 57),(R (R Z7277 u64 64) u128 128),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u68 Z378 68),Z4306,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1403,(R Z5191 u86 86),Z1403,Z1403⟩,⟨Z2239,(R (R (R Z6700 u46 46) u64 64) u128 128),Z2239,Z2239⟩,⟨Z3327,Z7463,Z3327,Z3327⟩⟩,⟨⟨(R (R (R Z647 u78 78) u79 79) u109 109),Z4534,(R (R (R Z647 u78 78) u79 79) u109 109),(R (R (R Z647 u78 78) u79 79) u109 109)⟩,⟨(R (R Z1738 u42 42) u50 50),Z5362,(R (R Z1738 u42 42) u50 50),(R (R Z1738 u42 42) u50 50)⟩,⟨Z2498,(R (R Z6883 u64 64) u128 128),Z2498,Z2498⟩,⟨Z3575,(R (R Z7732 u64 64) u128 128),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3829,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u68 Z999 68),(R Z4796 u78 78),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1970,(R Z5582 u120 120),Z1970,Z1970⟩,⟨(R u53 Z2762 53),(R (R Z7136 u64 64) u128 128),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u65 Z218 65),(R Z4142 u86 86),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R Z1208 u32 32),(R (R Z5069 u86 86) u120 120),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R u57 (R u45 Z2095 45) 57),(R Z5871 u120 120),(R u57 (R u45 Z2095 45) 57),(R u57 (R u45 Z2095 45) 57)⟩,⟨(R u121 Z3037 121),(R Z7304 u47 47),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨Z440,(R (R Z4356 u91 91) u120 120),Z440,Z440⟩,⟨(R (R Z1469 u31 31) u61 61),(R Z5221 u91 91),(R (R Z1469 u31 31) u61 61),(R (R Z1469 u31 31) u61 61)⟩,⟨(R u106 Z2272 106),(R (R Z6747 u64 64) u128 128),(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨Z3382,Z7499,Z3382,Z3382⟩⟩,⟨⟨(R Z675 u46 46),Z4614,(R Z675 u46 46),(R Z675 u46 46)⟩,⟨Z1789,Z5416,Z1789,Z1789⟩,⟨(R (R u114 (R Z2610 u113 113) 114) u122 122),(R (R Z6931 u64 64) u128 128),(R (R u114 (R Z2610 u113 113) 114) u122 122),(R (R u114 (R Z2610 u113 113) 114) u122 122)⟩,⟨Z3632,(R (R (R Z7816 u47 47) u64 64) u128 128),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3874,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u53 Z1036 53),(R Z4819 u78 78),(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨Z2005,Z5700,Z2005,Z2005⟩,⟨(R u117 Z2843 117),(R Z7184 u46 46),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨Z281,Z4198,Z281,Z281⟩,⟨Z1299,(R (R Z5097 u86 86) u91 91),Z1299,Z1299⟩,⟨(R u106 Z2177 106),Z6176,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R (R Z3101 u122 122) u128 128),(R Z7358 u46 46),(R (R Z3101 u122 122) u128 128),(R (R Z3101 u122 122) u128 128)⟩⟩,⟨⟨(R Z543 u91 91),Z4388,(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1507,(R Z5281 u120 120),Z1507,Z1507⟩,⟨(R (R (R (R u45 Z2319 45) u46 46) u47 47) u61 61),Z6788,(R (R (R (R u45 Z2319 45) u46 46) u47 47) u61 61),(R (R (R (R u45 Z2319 45) u46 46) u47 47) u61 61)⟩,⟨Z3460,Z7581,Z3460,Z3460⟩⟩,⟨⟨(R u15 Z767 15),Z4702,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u4 Z1833 4),(R Z5462 u91 91),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R Z2661 u113 113),(R (R Z6991 u64 64) u128 128),(R Z2661 u113 113),(R Z2661 u113 113)⟩,⟨Z3682,(R (R (R Z7851 u46 46) u64 64) u128 128),Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3966,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1101,(R Z4854 u78 78),Z1101,Z1101⟩,⟨Z2027,(R Z5748 u120 120),Z2027,Z2027⟩,⟨(R u57 Z2920 57),Z7216,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u4 Z340 4),(R Z4254 u91 91),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1328,(R (R Z5144 u86 86) u120 120),Z1328,Z1328⟩,⟨Z2219,Z6412,Z2219,Z2219⟩,⟨(R Z3208 u128 128),Z7412,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨(R u68 Z580 68),Z4477,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u96 (R u95 Z1633 95) 96),Z5312,(R u96 (R u95 Z1633 95) 96),(R u96 (R u95 Z1633 95) 96)⟩,⟨(R (R Z2453 u79 79) u109 109),Z6834,(R (R Z2453 u79 79) u109 109),(R (R Z2453 u79 79) u109 109)⟩,⟨Z3536,(R Z7649 u47 47),Z3536,Z3536⟩⟩,⟨⟨Z885,(R (R Z4752 u78 78) u86 86),Z885,Z885⟩,⟨(R u53 Z1874 53),(R Z5506 u91 91),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2700,Z7048,Z2700,Z2700⟩,Z3730⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3793,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z969 u91 91),(R (R Z4780 u78 78) u120 120),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1952,Z5556,Z1952,Z1952⟩,⟨(R u117 Z2743 117),Z7107,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨Z175,(R Z4045 u78 78),Z175,Z175⟩,⟨(R u95 Z1169 95),(R (R Z4898 u78 78) u120 120),(R u95 Z1169 95),(R u95 Z1169 95)⟩,⟨Z2060,(R Z5848 u120 120),Z2060,Z2060⟩,⟨(R u57 Z3002 57),(R (R Z7287 u46 46) u47 47),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4316 u91 91),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1418,Z5197,Z1418,Z1418⟩,⟨Z2248,Z6716,Z2248,Z2248⟩,⟨Z3341,(R (R Z7473 u64 64) u128 128),Z3341,Z3341⟩⟩,⟨⟨(R (R Z651 u79 79) u109 109),Z4542,(R (R Z651 u79 79) u109 109),(R (R Z651 u79 79) u109 109)⟩,⟨(R u106 Z1749 106),(R Z5386 u120 120),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R Z2504 u128 128),Z6895,(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨Z3582,(R (R Z7753 u64 64) u128 128),Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3835,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u68 Z1008 68),(R (R Z4801 u78 78) u91 91),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1974,Z5654,Z1974,Z1974⟩,⟨(R u117 Z2787 117),(R Z7160 u47 47),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨Z242,(R Z4162 u86 86),Z242,Z242⟩,⟨Z1235,(R Z5077 u86 86),Z1235,Z1235⟩,⟨(R u121 (R u106 Z2112 106) 121),(R (R Z6028 u64 64) u128 128),(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨Z3068,Z7322,Z3068,Z3068⟩⟩,⟨⟨(R Z466 u42 42),(R Z4361 u91 91),(R Z466 u42 42),(R Z466 u42 42)⟩,⟨(R (R Z1473 u31 31) u61 61),Z5228,(R (R Z1473 u31 31) u61 61),(R (R Z1473 u31 31) u61 61)⟩,⟨Z2276,Z6759,Z2276,Z2276⟩,⟨Z3417,Z7506,Z3417,Z3417⟩⟩,⟨⟨(R u15 Z707 15),Z4619,(R u15 Z707 15),(R u15 Z707 15)⟩,⟨Z1808,(R Z5428 u91 91),Z1808,Z1808⟩,⟨Z2632,(R Z6943 u47 47),Z2632,Z2632⟩,⟨Z3639,(R (R Z7827 u46 46) u47 47),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3878,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u117 Z1065 117),(R Z4824 u78 78),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z2010,(R Z5704 u120 120),Z2010,Z2010⟩,⟨(R u117 Z2847 117),Z7191,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u15 Z301 15),Z4210,(R u15 Z301 15),(R u15 Z301 15)⟩,⟨Z1308,(R (R Z5101 u86 86) u91 91),Z1308,Z1308⟩,⟨(R (R u106 Z2186 106) u122 122),(R (R Z6232 u64 64) u128 128),(R (R u106 Z2186 106) u122 122),(R (R u106 Z2186 106) u122 122)⟩,⟨(R u121 (R u117 Z3142 117) 121),(R (R Z7376 u64 64) u128 128),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4406 u120 120),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1517,Z5293,Z1517,Z1517⟩,⟨(R u106 Z2386 106),Z6798,(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨Z3469,(R Z7594 u47 47),Z3469,Z3469⟩⟩,⟨⟨(R (R Z806 u78 78) u79 79),(R Z4715 u120 120),(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,⟨(R u4 Z1838 4),(R Z5479 u91 91),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2666,(R (R Z7015 u64 64) u128 128),Z2666,Z2666⟩,Z3689⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z3984 u78 78),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1135,(R Z4858 u78 78),Z1135,Z1135⟩,⟨Z2032,Z5799,Z2032,Z2032⟩,⟨(R u57 Z2927 57),Z7225,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u4 Z347 4),Z4269,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R Z1338 u122 122),(R Z5163 u86 86),(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨Z2224,(R (R Z6489 u64 64) u128 128),Z2224,Z2224⟩,⟨(R (R (R Z3233 u31 31) u61 61) u64 64),Z7432,(R (R (R Z3233 u31 31) u61 61) u64 64),(R (R (R Z3233 u31 31) u61 61) u64 64)⟩⟩,⟨⟨(R u68 Z587 68),(R Z4498 u120 120),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u96 (R u95 Z1638 95) 96),(R Z5325 u91 91),(R u96 (R u95 Z1638 95) 96),(R u96 (R u95 Z1638 95) 96)⟩,⟨(R (R Z2476 u46 46) u47 47),(R Z6844 u46 46),(R (R Z2476 u46 46) u47 47),(R (R Z2476 u46 46) u47 47)⟩,⟨Z3542,(R (R Z7672 u64 64) u128 128),Z3542,Z3542⟩⟩,⟨⟨Z917,(R (R Z4757 u78 78) u86 86),Z917,Z917⟩,⟨(R u53 (R u45 Z1891 45) 53),Z5523,(R u53 (R u45 Z1891 45) 53),(R u53 (R u45 Z1891 45) 53)⟩,⟨(R Z2717 u120 120),Z7058,(R Z2717 u120 120),(R Z2717 u120 120)⟩,Z3737⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3803,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u4 Z978 4),(R (R Z4784 u78 78) u91 91),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1961,Z5569,Z1961,Z1961⟩,⟨(R u117 Z2750 117),(R (R Z7117 u64 64) u128 128),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u1 Z182 1),(R Z4126 u86 86),(R u1 Z182 1),(R u1 Z182 1)⟩,⟨Z1186,(R Z4902 u78 78),Z1186,Z1186⟩,⟨Z2071,Z5852,Z2071,Z2071⟩,⟨(R u57 Z3012 57),(R (R Z7292 u64 64) u128 128),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4326 u91 91),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u96 Z1432 96),(R Z5210 u91 91),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2261,Z6733,Z2261,Z2261⟩,⟨Z3355,(R (R Z7478 u64 64) u128 128),Z3355,Z3355⟩⟩,⟨⟨Z657,Z4550,Z657,Z657⟩,⟨Z1770,Z5400,Z1770,Z1770⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6905,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3589,(R (R (R Z7765 u46 46) u64 64) u128 128),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3858,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z1015 68),(R (R Z4808 u78 78) u91 91),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1978,Z5673,Z1978,Z1978⟩,⟨(R u53 Z2809 53),(R (R Z7167 u46 46) u47 47),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨Z250,(R Z4177 u86 86),Z250,Z250⟩,⟨(R u57 Z1250 57),(R Z5085 u86 86),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u121 Z2125 121),Z6044,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R Z3075 u64 64),Z7341,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z493,Z4373,Z493,Z493⟩,⟨Z1479,Z5233,Z1479,Z1479⟩,⟨(R u106 Z2281 106),Z6769,(R u106 Z2281 106),(R u106 Z2281 106)⟩,⟨Z3424,(R (R Z7530 u64 64) u128 128),Z3424,Z3424⟩⟩,⟨⟨(R (R (R u15 Z728 15) u31 31) u47 47),Z4663,(R (R (R u15 Z728 15) u31 31) u47 47),(R (R (R u15 Z728 15) u31 31) u47 47)⟩,⟨Z1816,(R Z5447 u91 91),Z1816,Z1816⟩,⟨Z2639,Z6964,Z2639,Z2639⟩,⟨Z3647,(R (R Z7836 u64 64) u128 128),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3882,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨Z1082,(R Z4842 u78 78),Z1082,Z1082⟩,⟨Z2014,Z5723,Z2014,Z2014⟩,⟨Z2878,Z7197,Z2878,Z2878⟩⟩,⟨⟨(R Z328 u79 79),Z4233,(R Z328 u79 79),(R Z328 u79 79)⟩,⟨Z1315,(R Z5110 u86 86),Z1315,Z1315⟩,⟨Z2191,Z6273,Z2191,Z2191⟩,⟨(R (R Z3180 u61 61) u64 64),(R (R Z7392 u46 46) u47 47),(R (R Z3180 u61 61) u64 64),(R (R Z3180 u61 61) u64 64)⟩⟩,⟨⟨(R u4 Z557 4),Z4412,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u96 Z1527 96),(R Z5303 u120 120),(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨Z2432,Z6806,Z2432,Z2432⟩,⟨Z3489,(R (R Z7626 u64 64) u128 128),Z3489,Z3489⟩⟩,⟨⟨(R u65 Z843 65),Z4721,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u68 Z1854 68),(R Z5492 u91 91),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2674,(R (R Z7030 u64 64) u128 128),Z2674,Z2674⟩,Z3718⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z3993 u78 78),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R Z1153 u31 31),(R Z4873 u78 78),(R Z1153 u31 31),(R Z1153 u31 31)⟩,⟨Z2038,Z5809,Z2038,Z2038⟩,⟨(R u121 Z2937 121),Z7238,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u68 Z361 68),Z4286,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1349,(R Z5176 u86 86),Z1349,Z1349⟩,⟨Z2230,Z6540,Z2230,Z2230⟩,⟨(R u95 Z3256 95),(R Z7441 u47 47),(R u95 Z3256 95),(R u95 Z3256 95)⟩⟩,⟨⟨Z599,Z4506,Z599,Z599⟩,⟨(R u1 Z1663 1),Z5335,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2482,(R Z6860 u47 47),Z2482,Z2482⟩,⟨Z3548,(R (R (R Z7686 u47 47) u64 64) u128 128),Z3548,Z3548⟩⟩,⟨⟨Z928,(R (R (R Z4764 u78 78) u86 86) u120 120),Z928,Z928⟩,⟨(R u117 Z1909 117),Z5529,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2725 53),(R (R Z7067 u64 64) u128 128),(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3823,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u4 Z986 4),(R Z4790 u78 78),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1965,Z5578,Z1965,Z1965⟩,⟨(R u53 Z2755 53),(R (R Z7127 u64 64) u128 128),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u65 Z208 65),(R (R Z4132 u86 86) u91 91),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1198,(R Z5059 u86 86),Z1198,Z1198⟩,⟨(R Z2080 u120 120),Z5866,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u121 Z3026 121),Z7297,(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4349 u91 91),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u96 Z1438 96),(R Z5217 u91 91),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨(R Z2268 u42 42),Z6740,(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨Z3375,(R (R (R Z7485 u46 46) u64 64) u128 128),Z3375,Z3375⟩⟩,⟨⟨Z664,(R Z4606 u120 120),Z664,Z664⟩,⟨Z1779,(R Z5412 u120 120),Z1779,Z1779⟩,⟨(R u114 Z2605 114),Z6920,(R u114 Z2605 114),(R u114 Z2605 114)⟩,⟨Z3595,Z7797,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3862,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u53 Z1027 53),(R (R Z4812 u78 78) u91 91),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R Z2001 u47 47),Z5678,(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u53 Z2819 53),(R (R Z7172 u64 64) u128 128),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R (R Z275 u78 78) u86 86),(R Z4185 u86 86),(R (R Z275 u78 78) u86 86),(R (R Z275 u78 78) u86 86)⟩,⟨(R u121 Z1279 121),(R (R Z5090 u86 86) u91 91),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u106 Z2167 106),Z6108,(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨Z3088,(R Z7350 u47 47),Z3088,Z3088⟩⟩,⟨⟨(R u15 Z506 15),Z4378,(R u15 Z506 15),(R u15 Z506 15)⟩,⟨Z1498,Z5257,Z1498,Z1498⟩,⟨Z2287,(R (R Z6778 u64 64) u128 128),Z2287,Z2287⟩,⟨Z3452,(R (R Z7566 u64 64) u128 128),Z3452,Z3452⟩⟩,⟨⟨(R u15 Z759 15),(R Z4693 u120 120),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u4 Z1825 4),(R Z5453 u91 91),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2647,Z6980,Z2647,Z2647⟩,⟨Z3674,(R (R (R Z7845 u46 46) u64 64) u128 128),Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3886,(R u4 Z149 4),(R u4 Z149 4)⟩,⟨Z1090,(R Z4847 u78 78),Z1090,Z1090⟩,⟨Z2023,Z5736,Z2023,Z2023⟩,⟨(R u57 Z2914 57),Z7204,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R Z333 u79 79),Z4245,(R Z333 u79 79),(R Z333 u79 79)⟩,⟨Z1320,(R Z5114 u86 86),Z1320,Z1320⟩,⟨(R Z2212 u47 47),Z6312,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z3204,(R (R Z7397 u64 64) u128 128),Z3204,Z3204⟩⟩,⟨⟨(R u4 Z564 4),Z4417,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u96 (R u95 Z1581 95) 96),(R Z5308 u120 120),(R u96 (R u95 Z1581 95) 96),(R u96 (R u95 Z1581 95) 96)⟩,⟨(R Z2448 u109 109),(R Z6826 u47 47),(R Z2448 u109 109),(R Z2448 u109 109)⟩,⟨Z3527,(R (R Z7632 u64 64) u128 128),Z3527,Z3527⟩⟩,⟨⟨(R u65 Z854 65),Z4726,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u68 Z1862 68),(R Z5501 u91 91),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R Z2692 u50 50),(R (R Z7036 u64 64) u128 128),(R Z2692 u50 50),(R Z2692 u50 50)⟩,Z3725⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z4002 u78 78),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u95 Z1157 95),(R (R Z4885 u78 78) u120 120),(R u95 Z1157 95),(R u95 Z1157 95)⟩,⟨Z2047,(R Z5813 u120 120),Z2047,Z2047⟩,⟨(R u121 Z2944 121),(R Z7254 u47 47),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u68 Z371 68),(R Z4298 u120 120),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1394,(R (R Z5187 u86 86) u120 120),Z1394,Z1394⟩,⟨Z2235,(R (R Z6652 u64 64) u128 128),Z2235,Z2235⟩,⟨Z3319,(R Z7449 u46 46),Z3319,Z3319⟩⟩,⟨⟨(R u45 (R u15 Z612 15) 45),Z4511,(R u45 (R u15 Z612 15) 45),(R u45 (R u15 Z612 15) 45)⟩,⟨(R Z1706 u113 113),Z5339,(R Z1706 u113 113),(R Z1706 u113 113)⟩,⟨Z2489,(R (R Z6877 u64 64) u128 128),Z2489,Z2489⟩,⟨Z3566,(R (R Z7722 u64 64) u128 128),Z3566,Z3566⟩⟩,⟨⟨Z938,(R Z4768 u78 78),Z938,Z938⟩,⟨Z1931,Z5535,Z1931,Z1931⟩,⟨(R u53 Z2731 53),Z7076,(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3762⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33788 ok33788)
