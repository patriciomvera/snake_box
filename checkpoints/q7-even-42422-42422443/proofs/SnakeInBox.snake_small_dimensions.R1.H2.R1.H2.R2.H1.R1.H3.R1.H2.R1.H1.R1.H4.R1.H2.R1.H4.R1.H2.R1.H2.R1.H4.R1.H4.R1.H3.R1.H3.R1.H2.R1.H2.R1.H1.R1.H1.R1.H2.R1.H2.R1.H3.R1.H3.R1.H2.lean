import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1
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
private def s36331 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3522875) (lf 990906279847919676) (lf 90117)) (node (lf 125905692565667) (lf 8043600165833586163756) (lf 125905692565667) (lf 125905692565667)) (node (lf 4899528773) (lf 9372081021903331885156) (lf 4899528773) (lf 4899528773)) (node (lf 1007727) (lf 7674593210272011567118) (lf 1007727) (lf 1007727))) (node (node (lf 1006739467) (lf 3457383) (lf 1006739467) (lf 1006739467)) (node (lf 97318390243469) (lf 8855274924974350483510) (lf 97318390243469) (lf 97318390243469)) (node (lf 52232104501263) (lf 1022407285433204758) (lf 52232104501263) (lf 52232104501263)) (node (lf 13577312604388730732592) (lf 7674692293861860409366) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 7748434236364146507923) (lf 837769595309211702) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4093943829) (lf 9371873833230728282170) (lf 4093943829) (lf 4093943829)) (node (lf 16577667223) (lf 1022420481317765168) (lf 16577667223) (lf 16577667223)) (node (lf 17114783975) (lf 990899680899006496) (lf 17114783975) (lf 17114783975))) (node (node (lf 12684845197) (lf 1135020364855738446) (lf 12684845197) (lf 12684845197)) (node (lf 4228341815) (lf 113257751412814) (lf 4228341815) (lf 4228341815)) (node (lf 1876195) (lf 140752723689542) (lf 1876195) (lf 1876195)) (node (lf 3416479) (lf 7305757426680649449520) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1204363) (lf 3227975) (lf 999920076306759742) (lf 1204363)) (node (lf 1035920284480454790) (lf 7600977387255553949740) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 15638012101) (lf 1022405085738827788) (lf 15638012101) (lf 15638012101)) (node (lf 1859787) (lf 7674701296663068655630) (lf 1859787) (lf 1859787))) (node (node (lf 9887797105876965343236) (lf 3391859) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 3288686607) (lf 8855364996966898057270) (lf 3288686607) (lf 3288686607)) (node (lf 8781587041621250719886) (lf 1022425977399590938) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 9445818464106941382832) (lf 1153018271965249562) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 12282159251) (lf 918836587491065914) (lf 12282159251) (lf 12282159251)) (node (lf 101717107859607) (lf 1026922977675739194) (lf 101717107859607) (lf 101717107859607)) (node (lf 14564262040) (lf 114361558130768) (lf 14564262040) (lf 14564262040)) (node (lf 2072827) (lf 7010555471708161441828) (lf 2072827) (lf 2072827))) (node (node (lf 990895282853200012) (lf 139646903238740) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 4228358177) (lf 1080977168320561230) (lf 4228358177) (lf 4228358177)) (node (lf 9003074085041039229124) (lf 17181925596) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3211535) (lf 8191291214212866113584) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1105927) (lf 3260753) (lf 1153043563685855302) (lf 1105927)) (node (lf 12416524453) (lf 981879282807242796) (lf 12416524453) (lf 12416524453)) (node (lf 13893197963) (lf 140754333827084) (lf 13893197963) (lf 13893197963)) (node (lf 16980517101) (lf 7231862348601457147924) (lf 16980517101) (lf 16980517101))) (node (node (lf 3288473615) (lf 3416479) (lf 3288473615) (lf 3288473615)) (node (lf 401453) (lf 9371927874227233570870) (lf 401453) (lf 401453)) (node (lf 132505178595473) (lf 124809335013408) (lf 132505178595473) (lf 132505178595473)) (node (lf 2007219) (lf 1153049058291286042) (lf 2007219) (lf 2007219))) (node (node (lf 14563877013) (lf 102263507845178) (lf 14563877013) (lf 14563877013)) (node (lf 1531963) (lf 8855365009061525962828) (lf 1531963) (lf 1531963)) (node (lf 139103053766861) (lf 891816086956720188) (lf 139103053766861) (lf 139103053766861)) (node (lf 9445872513900345131228) (lf 999920074561929252) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 12819062927) (lf 1135032459349426276) (lf 12819062927) (lf 12819062927)) (node (lf 14161600707) (lf 1080990361923141716) (lf 14161600707) (lf 14161600707)) (node (lf 8781695141208057757862) (lf 1153011673955860492) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3195163) (lf 120958897029180) (lf 3195163) (lf 3195163)))) (node (node (node (lf 79791760605869320014184452) (lf 3318163) (lf 140753059414120) (lf 79791760605869320014184452)) (node (lf 12550758539) (lf 9371972904725949218860) (lf 12550758539) (lf 12550758539)) (node (lf 121510062301381) (lf 1022405086275698708) (lf 121510062301381) (lf 121510062301381)) (node (lf 909415) (lf 1153030366190682132) (lf 909415) (lf 909415))) (node (node (lf 14027071633) (lf 927836086473162759) (lf 14027071633) (lf 14027071633)) (node (lf 1080961228892078224) (lf 7600977394952135344186) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 14698569923) (lf 1044959919126413348) (lf 14698569923) (lf 14698569923)) (node (lf 991349) (lf 972878685319921696) (lf 991349) (lf 991349))) (node (node (lf 12550627475) (lf 112159112495180) (lf 12550627475) (lf 12550627475)) (node (lf 499771) (lf 8486529206778466173004) (lf 499771) (lf 499771)) (node (lf 1827023) (lf 936853182742134846) (lf 1827023) (lf 1827023)) (node (lf 9445881521099734106302) (lf 1153030367398641702) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 1319065) (lf 1135039056419192944) (lf 1319065) (lf 1319065)) (node (lf 1026932878448541828) (lf 9371981937213971415130) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 132506789404901) (lf 1153025967607234572) (lf 132506789404901) (lf 132506789404901)) (node (lf 3522863) (lf 140751448506448) (lf 3522863) (lf 3522863))))) (node (node (node (node (lf 155655) (lf 3440961) (lf 1153040264479834172) (lf 155655)) (node (lf 1026915284114751620) (lf 9297978762848117375020) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 5436416069) (lf 1135033558257041510) (lf 5436416069) (lf 5436416069)) (node (lf 811051) (lf 6936768483318561112078) (lf 811051) (lf 811051))) (node (node (lf 2885804043) (lf 3391851) (lf 2885804043) (lf 2885804043)) (node (lf 103915460010125) (lf 7600977392753112088630) (lf 103915460010125) (lf 103915460010125)) (node (lf 114912858300615) (lf 846759199962005526) (lf 114912858300615) (lf 114912858300615)) (node (lf 132507191877809) (lf 1153030366324899862) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 10182981044251920580612) (lf 100064618512438) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 11363716799950563344404) (lf 1080966172667183162) (lf 11363716799950563344404) (lf 11363716799950563344404)) (node (lf 16577716375) (lf 936845486160740400) (lf 16577716375) (lf 16577716375)) (node (lf 16577781943) (lf 990906277968871456) (lf 16577781943) (lf 16577781943))) (node (node (lf 12684894357) (lf 125353251864660) (lf 12684894357) (lf 12684894357)) (node (lf 8523341879) (lf 8855419053356566134862) (lf 8523341879) (lf 8523341879)) (node (lf 1876069) (lf 1022439175163199568) (lf 1876069) (lf 1876069)) (node (lf 3178761) (lf 8191201142220318539824) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1597587) (lf 3375437) (lf 1153030369411907652) (lf 1597587)) (node (lf 1384489) (lf 8855355984270085161004) (lf 1384489) (lf 1384489)) (node (lf 1663051) (lf 124806918930444) (lf 1663051) (lf 1663051)) (node (lf 9224444023323630321834) (lf 990906276760911886) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 13758472331) (lf 3252619) (lf 13758472331) (lf 13758472331)) (node (lf 4228259855) (lf 981884780365381686) (lf 4228259855) (lf 4228259855)) (node (lf 1712209) (lf 1022407286104293408) (lf 1712209) (lf 1712209)) (node (lf 958547) (lf 140749837647898) (lf 958547) (lf 958547))) (node (node (lf 1253401) (lf 102260219002885) (lf 1253401) (lf 1253401)) (node (lf 7010591510958326464662) (lf 1035930176930496570) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 12765696389844703002698) (lf 14765457507) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 2072701) (lf 846777896021753892) (lf 2072701) (lf 2072701))) (node (node (lf 10805797007) (lf 1026940570868416602) (lf 10805797007) (lf 10805797007)) (node (lf 175926021685280) (lf 9372081009808703979598) (lf 175926021685280) (lf 175926021685280)) (node (lf 9003074083391570215076) (lf 140753059471464) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3178773) (lf 8560262124484747264048) (lf 3178773) (lf 3178773)))) (node (node (node (lf 581639) (lf 3424597) (lf 999920077514719312) (lf 581639)) (node (lf 15637881001) (lf 94566053740588) (lf 15637881001) (lf 15637881001)) (node (lf 1679437) (lf 124806918946830) (lf 1679437) (lf 1679437)) (node (lf 15906676941) (lf 7674638249566820237332) (lf 15906676941) (lf 15906676941))) (node (node (lf 5435957261) (lf 3539325) (lf 5435957261) (lf 5435957261)) (node (lf 925745) (lf 9298185933928534933558) (lf 925745) (lf 925745)) (node (lf 941365585509941392) (lf 140754333990944) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 2023603) (lf 828753601639006240) (lf 2023603) (lf 2023603))) (node (node (lf 7969822190145161576596) (lf 1135009369739460666) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 94905178124558541550600218) (lf 981896874993287244) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 138553297944780) (lf 972880880249536572) (lf 138553297944780) (lf 138553297944780)) (node (lf 2089087) (lf 990888686185218086) (lf 2089087) (lf 2089087))) (node (node (lf 14966513807) (lf 1080990363332509798) (lf 14966513807) (lf 14966513807)) (node (lf 46734412161093) (lf 131949449314388) (lf 46734412161093) (lf 46734412161093)) (node (lf 62129454243941) (lf 7674638245168773726220) (lf 62129454243941) (lf 62129454243941)) (node (lf 3178789) (lf 936853188446388286) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1646727) (lf 3473761) (lf 1646727) (lf 1646727)) (node (lf 26941055082509) (lf 1080958476622889004) (lf 26941055082509) (lf 26941055082509)) (node (lf 130306155323533) (lf 846758100450377748) (lf 130306155323533) (lf 130306155323533)) (node (lf 16175194343) (lf 1153043560330412052) (lf 16175194343) (lf 16175194343))) (node (node (lf 1812111379) (lf 1026915281966759980) (lf 1812111379) (lf 1812111379)) (node (lf 417827) (lf 8486421110491804434490) (lf 417827) (lf 417827)) (node (lf 48933972254741) (lf 846767996055027750) (lf 48933972254741) (lf 48933972254741)) (node (lf 7852564565) (lf 7010609512704666730528) (lf 7852564565) (lf 7852564565))) (node (node (lf 14698373275) (lf 1144026464464650316) (lf 14698373275) (lf 14698373275)) (node (lf 8389107771) (lf 8855473095452583051340) (lf 8389107771) (lf 8389107771)) (node (lf 6376071201) (lf 140750239850558) (lf 6376071201) (lf 6376071201)) (node (lf 141304359002353) (lf 140752253665318) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 87650737709102135901454371) (lf 138547391594616) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 98531217785703672605851654) (lf 1135026961187274842) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 132506789388457) (lf 1153040261258608652) (lf 132506789388457) (lf 132506789388457)) (node (lf 3473717) (lf 140751985377368) (lf 3473717) (lf 3473717))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359043) (lf 1153049060572987452) (lf 77978150488493595035746308)) (node (lf 6912548903) (lf 837764094328520748) (lf 6912548903) (lf 6912548903)) (node (lf 7047094345) (lf 1144046255204139120) (lf 7047094345) (lf 7047094345)) (node (lf 1941731) (lf 846777894545358862) (lf 1941731) (lf 1941731))) (node (node (lf 11476770955) (lf 3285391) (lf 11476770955) (lf 11476770955)) (node (lf 6936768500368374268044) (lf 8486421108292781178934) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 131405666967751) (lf 1022435872735952918) (lf 131405666967751) (lf 131405666967751)) (node (lf 141303419314385) (lf 1153040261929697302) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 10256632912558071889926) (lf 1080963975053443126) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 11437260579116744491030) (lf 8412697184591615311930) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 1108004269683425430) (lf 1044959919931719728) (lf 1108004269683425430) (lf 1108004269683425430)) (node (lf 1693419988264583272) (lf 999920074293493792) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 14832607393) (lf 131948912214021) (lf 14832607393) (lf 14832607393)) (node (lf 8523341883) (lf 8855464089352839921742) (lf 8523341883) (lf 8523341883)) (node (lf 107598678076773038304280644) (lf 124809335472216) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3293449) (lf 7969849220534656024624) (lf 3293449) (lf 3293449)))) (node (node (node (lf 106501) (lf 3490125) (lf 8191327254005001420868) (lf 106501)) (node (lf 3288670245) (lf 927836086876094508) (lf 3288670245) (lf 3288670245)) (node (lf 6107521091) (lf 1022424876948422668) (lf 6107521091) (lf 6107521091)) (node (lf 7584194605) (lf 1044956069359321102) (lf 7584194605) (lf 7584194605))) (node (node (lf 1171471) (lf 3449251) (lf 1171471) (lf 1171471)) (node (lf 7449403407) (lf 100063611879478) (lf 7449403407) (lf 7449403407)) (node (lf 7583965261) (lf 124806919094304) (lf 7583965261) (lf 7583965261)) (node (lf 974899) (lf 7969930273233320935450) (lf 974899) (lf 974899))) (node (node (lf 2214797333) (lf 981886982274367546) (lf 2214797333) (lf 2214797333)) (node (lf 9076653869361651826838) (lf 9298239979323086733370) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 122610379350227) (lf 127558584041576) (lf 122610379350227) (lf 122610379350227)) (node (lf 1711436586065690684) (lf 990895283120865316) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 12819112087) (lf 119855828107354) (lf 12819112087) (lf 12819112087)) (node (lf 1597507) (lf 119854821228628) (lf 1597507) (lf 1597507)) (node (lf 108203214782563847118798918) (lf 1152999579327774732) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3326229) (lf 140752253747248) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1630343) (lf 3211609) (lf 1153049061915164752) (lf 1630343)) (node (lf 352291) (lf 8855419034664868462636) (lf 352291) (lf 352291)) (node (lf 59928820162629) (lf 936826794463068174) (lf 59928820162629) (lf 59928820162629)) (node (lf 15906480301) (lf 855785094202769428) (lf 15906480301) (lf 15906480301))) (node (node (lf 9731956877) (lf 3441023) (lf 9731956877) (lf 9731956877)) (node (lf 7583703057) (lf 9298194941127789690934) (lf 7583703057) (lf 7583703057)) (node (lf 1080978823225868432) (lf 846766896543399972) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 1859795) (lf 7674638256163890004000) (lf 1859795) (lf 1859795))) (node (node (lf 1270046982567772170) (lf 1144016568994218042) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 105016045559963) (lf 112158239785036) (lf 105016045559963) (lf 105016045559963)) (node (lf 8523604047) (lf 999902478013808700) (lf 8523604047) (lf 8523604047)) (node (lf 14093884496544365527102) (lf 882806693175001126) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 999887088542466190) (lf 1135033558861054054) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 97926681079912863791333380) (lf 139646433427540) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 62129454243881) (lf 891813890684928012) (lf 62129454243881) (lf 62129454243881)) (node (lf 3375405) (lf 140750643200068) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1646725) (lf 3391845) (lf 1646725) (lf 1646725)) (node (lf 90673421184014633310388236) (lf 1144008871808794668) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 8707800064226900869260) (lf 1022431474555158548) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16040911055) (lf 990879889018322966) (lf 16040911055) (lf 16040911055))) (node (node (lf 10403094675) (lf 1080958476085460999) (lf 10403094675) (lf 10403094675)) (node (lf 12282388643) (lf 9371864826031473524794) (lf 12282388643) (lf 12282388643)) (node (lf 12544308436063486509076) (lf 936839988602601510) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 16913440996) (lf 1153024869437767712) (lf 16913440996) (lf 16913440996))) (node (node (lf 14698373275) (lf 981897977524863054) (lf 14698373275) (lf 14698373275)) (node (lf 8389107757) (lf 9298239989218691383372) (lf 8389107757) (lf 8389107757)) (node (lf 193520355442720) (lf 1022439174357893188) (lf 193520355442720) (lf 193520355442720)) (node (lf 141304291885296) (lf 936849889374634032) (lf 141304291885296) (lf 141304291885296))) (node (node (lf 11476983971) (lf 139647037456504) (lf 11476983971) (lf 11476983971)) (node (lf 13893181639) (lf 1035953266674679908) (lf 13893181639) (lf 13893181639)) (node (lf 1049465172316979368) (lf 1153049057351761932) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3424567) (lf 140752388030558) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1138823) (lf 3260741) (lf 8191291221909447508030) (lf 1138823)) (node (lf 127004935774371) (lf 8855274919476792344620) (lf 127004935774371) (lf 127004935774371)) (node (lf 14564270279) (lf 1022395190134030348) (lf 14564270279) (lf 14564270279)) (node (lf 1958115) (lf 140749837549582) (lf 1958115) (lf 1958115))) (node (node (lf 13624270987) (lf 3457393) (lf 13624270987) (lf 13624270987)) (node (lf 8707709974640019669132) (lf 9371864823832450269238) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 113813078204559) (lf 846761398985261082) (lf 113813078204559) (lf 113813078204559)) (node (lf 9445818464107210014928) (lf 1153049058022850582) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 10268893331) (lf 1135007170581987382) (lf 10268893331) (lf 10268893331)) (node (lf 105015777091763) (lf 9298140900131284402234) (lf 105015777091763) (lf 105015777091763)) (node (lf 5973385289) (lf 124807187726396) (lf 5973385289) (lf 5973385289)) (node (lf 1024123) (lf 1153049058693939232) (lf 1024123) (lf 1024123))) (node (node (lf 14832607373) (lf 8926462036) (lf 14832607373) (lf 14832607373)) (node (lf 17114325179) (lf 8855473096552094679118) (lf 17114325179) (lf 17114325179)) (node (lf 134705812644037) (lf 140754334449752) (lf 134705812644037) (lf 134705812644037)) (node (lf 3244301) (lf 1153029268558086192) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1155205) (lf 3490127) (lf 1153043563551637572) (lf 1155205)) (node (lf 11879653543) (lf 8855364991469339918380) (lf 11879653543) (lf 11879653543)) (node (lf 14698520779) (lf 124809334849548) (lf 14698520779) (lf 14698520779)) (node (lf 8389501005) (lf 1153006176934510612) (lf 8389501005) (lf 8389501005))) (node (node (lf 927820697673220230) (lf 3187075) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 11142328850567661928462) (lf 8486484158687564480566) (lf 11142328850567661928462) (lf 11142328850567661928462)) (node (lf 114912858317001) (lf 1022424878290599968) (lf 114912858317001) (lf 114912858317001)) (node (lf 111830139851395718072385586) (lf 1153040262198132762) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10805780631) (lf 1035930177937129530) (lf 10805780631) (lf 10805780631)) (node (lf 12416630936) (lf 9372080998813587701818) (lf 12416630936) (lf 12416630936)) (node (lf 9224371956933029675162) (lf 855787289937690684) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 141304224653533) (lf 1153030367264423972) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 14966841505) (lf 1035953267681312868) (lf 14966841505) (lf 14966841505)) (node (lf 13356277955) (lf 1080989262411497556) (lf 13356277955) (lf 13356277955)) (node (lf 135805324288167) (lf 6493974566855176880140) (lf 135805324288167) (lf 135805324288167)) (node (lf 3277079) (lf 855787295641944124) (lf 3277079) (lf 3277079)))) (node (node (node (lf 598033) (lf 3440987) (lf 1153043564893814872) (lf 598033)) (node (lf 11611234467) (lf 8486529189186280128556) (lf 11611234467) (lf 11611234467)) (node (lf 12249124496039062568972) (lf 1022439170734014478) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 7584211023) (lf 140749837598740) (lf 7584211023) (lf 7584211023))) (node (node (lf 10805715085) (lf 819749699107340332) (lf 10805715085) (lf 10805715085)) (node (lf 131953275011240) (lf 9372026953419035902006) (lf 131953275011240) (lf 131953275011240)) (node (lf 6107586579) (lf 1022431475628900388) (lf 6107586579) (lf 6107586579)) (node (lf 2007157) (lf 1153018272367902752) (lf 2007157) (lf 2007157))) (node (node (lf 1269907) (lf 1080976068271767557) (lf 1269907) (lf 1269907)) (node (lf 9224227824150619963546) (lf 8855419052257054507084) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1827035) (lf 140750105632828) (lf 1827035) (lf 1827035)) (node (lf 141304358887647) (lf 7010609516003201613862) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 999903581216882830) (lf 131949449314309) (lf 999903581216882830) (lf 999903581216882830)) (node (lf 125907840344261) (lf 9371972930014716657754) (lf 125907840344261) (lf 125907840344261)) (node (lf 66527500738633) (lf 1044936278015803404) (lf 66527500738633) (lf 66527500738633)) (node (lf 3522861) (lf 972891881070067792) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1384601) (lf 3539301) (lf 1384601) (lf 1384601)) (node (lf 103915460059301) (lf 837769591886659638) (lf 103915460059301) (lf 103915460059301)) (node (lf 1695823) (lf 1044959918052671508) (lf 1695823) (lf 1695823)) (node (lf 13577312605488510992464) (lf 990888685111476246) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 12013723795) (lf 1144008872278605868) (lf 12013723795) (lf 12013723795)) (node (lf 837769598262853778) (lf 8486430117691059191866) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 16577716441) (lf 1044959919260631078) (lf 16577716441) (lf 16577716441)) (node (lf 8121147447) (lf 7969849211738563002400) (lf 8121147447) (lf 8121147447))) (node (node (lf 14832378011) (lf 1080977169327194190) (lf 14832378011) (lf 14832378011)) (node (lf 16980091067) (lf 9372081008709192351820) (lf 16980091067) (lf 16980091067)) (node (lf 827491) (lf 1022435875957178438) (lf 827491) (lf 827491)) (node (lf 3187075) (lf 1044936280431722544) (lf 3187075) (lf 3187075))) (node (node (lf 6778298403) (lf 6863008545114027376684) (lf 6778298403) (lf 6778298403)) (node (lf 127007486173379) (lf 9298240002412830916708) (lf 127007486173379) (lf 127007486173379)) (node (lf 893027) (lf 828750301896114190) (lf 893027) (lf 893027)) (node (lf 3391803) (lf 8560172059089269456956) (lf 3391803) (lf 3391803)))))) (node (node (node (node (node (lf 155653) (lf 3350935) (lf 8191291220809935880252) (lf 155653)) (node (lf 774711505958748292) (lf 8412535047308448284716) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 5436416071) (lf 1080990362460094566) (lf 5436416071) (lf 5436416071)) (node (lf 909387) (lf 990883187016384526) (lf 909387) (lf 909387))) (node (node (lf 1812045835) (lf 3539303) (lf 1812045835) (lf 1812045835)) (node (lf 103915728511117) (lf 837769594302578742) (lf 103915728511117) (lf 103915728511117)) (node (lf 100949364644900102929465414) (lf 1022408384944848918) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 132507192074449) (lf 1153024868766679062) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1220629) (lf 918834388467810358) (lf 1220629) (lf 1220629)) (node (lf 7852040213) (lf 981886979388637242) (lf 7852040213) (lf 7852040213)) (node (lf 14967005383) (lf 1130506872374657072) (lf 14967005383) (lf 14967005383)) (node (lf 2089207) (lf 1153029267484344352) (lf 2089207) (lf 2089207))) (node (node (lf 14832328845) (lf 1144027563976278094) (lf 14832328845) (lf 14832328845)) (node (lf 516155) (lf 1135020364117213262) (lf 516155) (lf 516155)) (node (lf 1892579) (lf 1022435876628267088) (lf 1892579) (lf 1892579)) (node (lf 3514795) (lf 7674692308155511570480) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1335435) (lf 3260743) (lf 140752253861950) (lf 1335435)) (node (lf 8486322021408760414342) (lf 918828887621337132) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 14564335817) (lf 1022407284762116108) (lf 14564335817) (lf 14564335817)) (node (lf 1859755) (lf 990896381156114446) (lf 1859755) (lf 1859755))) (node (node (lf 81000834017446539126980612) (lf 3424627) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 4228259879) (lf 927841586850152502) (lf 4228259879) (lf 4228259879)) (node (lf 8781650092566125297806) (lf 1022431474957811738) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 9445818463007429755056) (lf 936849887898239002) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 1237139) (lf 918836587625283642) (lf 1237139) (lf 1237139)) (node (lf 135802102669479) (lf 9298185936127558189114) (lf 135802102669479) (lf 135802102669479)) (node (lf 1794139) (lf 124808529903696) (lf 1794139) (lf 1794139)) (node (lf 2089211) (lf 7674638258362913259556) (lf 2089211) (lf 2089211))) (node (node (lf 990895282450497676) (lf 139646433132551) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 4228259873) (lf 9298239990318203011150) (lf 4228259873) (lf 4228259873)) (node (lf 9003074085041039229092) (lf 1044959923018727518) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3244303) (lf 8560226095687728234544) (lf 3244303) (lf 3244303)))) (node (node (node (lf 122887) (lf 3342673) (lf 990910679236673616) (lf 122887)) (node (lf 15637749925) (lf 1026915279752036396) (lf 15637749925) (lf 15637749925)) (node (lf 14698504387) (lf 1022405085873045518) (lf 14698504387) (lf 14698504387)) (node (lf 16175177933) (lf 1153012774004375572) (lf 16175177933) (lf 16175177933))) (node (node (lf 5435957263) (lf 3441021) (lf 5435957263) (lf 5435957263)) (node (lf 7583703085) (lf 8486529194683838267446) (lf 7583703085) (lf 7583703085)) (node (lf 132505178579145) (lf 1022439171941974048) (lf 132505178579145) (lf 132505178579145)) (node (lf 2056439) (lf 828752502127362080) (lf 2056439) (lf 2056439))) (node (node (lf 12416458905) (lf 102262634921991) (lf 12416458905) (lf 12416458905)) (node (lf 34638710399003) (lf 927853681478058060) (lf 34638710399003) (lf 34638710399003)) (node (lf 14832853197) (lf 1022425979681292348) (lf 14832853197) (lf 14832853197)) (node (lf 9445872513900345131196) (lf 140752253648932) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 14966546575) (lf 1144039658604183652) (lf 14966546575) (lf 14966546575)) (node (lf 8338874188302428700867) (lf 126451891093588) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 9076843046387410583718) (lf 7674593209172499939340) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3244315) (lf 999902483718062140) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1187975) (lf 3375457) (lf 1153049062854688862) (lf 1187975)) (node (lf 837764100167843978) (lf 8855473077860397006892) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 130306155323589) (lf 1022408384810631188) (lf 130306155323589) (lf 130306155323589)) (node (lf 8523735119) (lf 1153035863748902932) (lf 8523735119) (lf 8523735119))) (node (node (lf 14027202705) (lf 94566926155820) (lf 14027202705) (lf 14027202705)) (node (lf 1466419) (lf 918836584202731578) (lf 1466419) (lf 1466419)) (node (lf 14698569875) (lf 140752723410980) (lf 14698569875) (lf 14698569875)) (node (lf 8389566565) (lf 120958628397088) (lf 8389566565) (lf 8389566565))) (node (node (lf 14698111123) (lf 112159246712908) (lf 14698111123) (lf 14698111123)) (node (lf 4094124077) (lf 8855464088253328293964) (lf 4094124077) (lf 4094124077)) (node (lf 2089183) (lf 1022431477373730878) (lf 2089183) (lf 2089183)) (node (lf 9445881521099733975230) (lf 7969930279830390702118) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 1319057) (lf 1135039056553410672) (lf 1319057) (lf 1319057)) (node (lf 1026932878649892996) (lf 1080983765390327898) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 132506789404873) (lf 1153029266142167052) (lf 132506789404873) (lf 132506789404873)) (node (lf 3375413) (lf 120960776077400) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 548871) (lf 3473729) (lf 999920076172542012) (lf 548871)) (node (lf 1026915284316102788) (lf 9371765739143089799212) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 5973286981) (lf 1144040757646000230) (lf 5973286981) (lf 5973286981)) (node (lf 614443) (lf 7674638246268285353998) (lf 614443) (lf 614443))) (node (node (lf 2885902347) (lf 3441003) (lf 2885902347) (lf 2885902347)) (node (lf 130304812884133) (lf 918834385179476022) (lf 130304812884133) (lf 130304812884133)) (node (lf 122609573945547) (lf 1022424877619511318) (lf 122609573945547) (lf 122609573945547)) (node (lf 132507057856721) (lf 7969930271034297679894) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 10268876947) (lf 981884783385329718) (lf 10268876947) (lf 10268876947)) (node (lf 1387172460931350548) (lf 102262635135034) (lf 1387172460931350548) (lf 1387172460931350548)) (node (lf 1108007568621060294) (lf 1022431476434206768) (lf 1108007568621060294) (lf 1108007568621060294)) (node (lf 2023607) (lf 1153035864554209312) (lf 2023607) (lf 2023607))) (node (node (lf 14832378005) (lf 125353386082388) (lf 14832378005) (lf 14832378005)) (node (lf 1040447) (lf 981897976518230094) (lf 1040447) (lf 1040447)) (node (lf 59930430971973) (lf 1044959922079203408) (lf 59930430971973) (lf 59930430971973)) (node (lf 3211529) (lf 8560136023695180660784) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1597603) (lf 3391821) (lf 7969930296323065118788) (lf 1597603)) (node (lf 2751782949) (lf 918828890037256236) (lf 2751782949) (lf 2751782949)) (node (lf 5302231115) (lf 846753702403866636) (lf 5302231115) (lf 5302231115)) (node (lf 7584194661) (lf 1153035863346249742) (lf 7584194661) (lf 7584194661))) (node (node (lf 112711552835723) (lf 3375481) (lf 112711552835723) (lf 112711552835723)) (node (lf 2886000655) (lf 1026920777310175286) (lf 2886000655) (lf 2886000655)) (node (lf 5436465229) (lf 1022408385615937568) (lf 5436465229) (lf 5436465229)) (node (lf 958515) (lf 1153024869035114522) (lf 958515) (lf 958515))) (node (node (lf 1677910037) (lf 102263507550266) (lf 1677910037) (lf 1677910037)) (node (lf 9076653869361651925158) (lf 9298194943326812946490) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 12765696389844703002650) (lf 15235514552) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 1711436586065756268) (lf 120958628429860) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 12819112091) (lf 1035947770123173978) (lf 12819112091) (lf 12819112091)) (node (lf 1441185969645944864) (lf 1026940568519524436) (lf 1441185969645944864) (lf 1441185969645944864)) (node (lf 1892455) (lf 828740406157099020) (lf 1892455) (lf 1892455)) (node (lf 3195157) (lf 1153040263674527792) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1171591) (lf 3473749) (lf 1044956073788506192) (lf 1171591)) (node (lf 1400875) (lf 1135001672419541036) (lf 1400875) (lf 1400875)) (node (lf 44535388921925) (lf 846754801915494414) (lf 44535388921925) (lf 44535388921925)) (node (lf 15906676909) (lf 990888684977258516) (lf 15906676909) (lf 15906676909))) (node (node (lf 3288604689) (lf 3359103) (lf 3288604689) (lf 3288604689)) (node (lf 3288703017) (lf 9371972910223507357750) (lf 3288703017) (lf 3288703017)) (node (lf 8855378520966094717072) (lf 1022408385884373028) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 2056419) (lf 828759099197227040) (lf 2056419) (lf 2056419))) (node (node (lf 1269787) (lf 1144016568389681157) (lf 1269787) (lf 1269787)) (node (lf 94905178115550791936065562) (lf 1026932871938080844) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 1826911) (lf 1022435875286089788) (lf 1826911) (lf 1826911)) (node (lf 14093884496544902529118) (lf 1153018272770555942) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 14966841495) (lf 126452763656294) (lf 14966841495) (lf 14966841495)) (node (lf 55531042054213) (lf 1135039055815114836) (lf 55531042054213) (lf 55531042054213)) (node (lf 66527500755045) (lf 990888684440387596) (lf 66527500755045) (lf 66527500755045)) (node (lf 3309861) (lf 120959031246910) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1187973) (lf 3490145) (lf 1187973) (lf 1187973)) (node (lf 33538393350157) (lf 9298239971626505338924) (lf 33538393350157) (lf 33538393350157)) (node (lf 121509793800333) (lf 1022420479438716948) (lf 121509793800333) (lf 121509793800333)) (node (lf 17114734831) (lf 1153049057888632852) (lf 17114734831) (lf 17114734831))) (node (node (lf 5570207763) (lf 1026915282100977708) (lf 5570207763) (lf 5570207763)) (node (lf 417811) (lf 8855355991966666555450) (lf 417811) (lf 417811)) (node (lf 12544308436063486623812) (lf 1022420480646676518) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 958565) (lf 7674692299359418548256) (lf 958565) (lf 958565))) (node (node (lf 12550627475) (lf 1144026463994478599) (lf 12550627475) (lf 12550627475)) (node (lf 68723570860077) (lf 1035940072535146572) (lf 68723570860077) (lf 68723570860077)) (node (lf 6376005665) (lf 1022431477776384068) (lf 6376005665) (lf 6376005665)) (node (lf 141304291885296) (lf 1153043561538371622) (lf 141304291885296) (lf 141304291885296))) (node (node (lf 11208532131) (lf 138547525812344) (lf 11208532131) (lf 11208532131)) (node (lf 12027736542807803314182) (lf 1144034160576233562) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1080992019110461640) (lf 1044956069225103372) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3522869) (lf 122060556140638) (lf 3522869) (lf 3522869))))) (node (node (node (node (lf 1138821) (lf 3178821) (lf 1153029269497610302) (lf 1138821)) (node (lf 6912663591) (lf 8043618180232095678508) (lf 6912663591) (lf 6912663591)) (node (lf 7047159881) (lf 9372081028500401651824) (lf 7047159881) (lf 7047159881)) (node (lf 2056429) (lf 891813890819145742) (lf 2056429) (lf 2056429))) (node (node (lf 13624254603) (lf 3375473) (lf 13624254603) (lf 13624254603)) (node (lf 8707709976289488486564) (lf 8855355989767643299894) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 114912858267791) (lf 124809334931478) (lf 114912858267791) (lf 114912858267791)) (node (lf 141303419314353) (lf 999920073622405142) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 1252013892092182534) (lf 1080963975187660854) (lf 1252013892092182534) (lf 1252013892092182534)) (node (lf 11437512784544503578662) (lf 8486484160886587736122) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1108007568620961942) (lf 140752723509296) (lf 1108007568620961942) (lf 1108007568620961942)) (node (lf 1693419988264583256) (lf 1044956070567280672) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 12684796045) (lf 131950321729620) (lf 12684796045) (lf 12684796045)) (node (lf 8523341879) (lf 1026933972792016974) (lf 8523341879) (lf 8523341879)) (node (lf 107598678076773038304280612) (lf 1022439175700070488) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3326217) (lf 990896383437815856) (lf 3326217) (lf 3326217)))) (node (node (node (lf 172037) (lf 3359055) (lf 1153040265016705092) (lf 172037)) (node (lf 7046766629) (lf 8043708252224643252268) (lf 7046766629) (lf 7046766629)) (node (lf 6107521035) (lf 1022425976460066828) (lf 6107521035) (lf 6107521035)) (node (lf 8389501029) (lf 140752253468686) (lf 8389501029) (lf 8389501029))) (node (node (lf 9961593089371192508422) (lf 3473785) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 11142112670088564097038) (lf 1135007169977679926) (lf 11142112670088564097038) (lf 11142112670088564097038)) (node (lf 7583965257) (lf 846764697520144416) (lf 7583965257) (lf 7583965257)) (node (lf 811091) (lf 8191291202118238208026) (lf 811091) (lf 811091))) (node (node (lf 5972893717) (lf 981886982408585274) (lf 5972893717) (lf 5972893717)) (node (lf 9076653868811560468630) (lf 9372026955618059157562) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 122610379350219) (lf 17181376611) (lf 122610379350219) (lf 122610379350219)) (node (lf 14020088513050675347516) (lf 1153024869706203172) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 14966595735) (lf 1135026961925505114) (lf 14966595735) (lf 14966595735)) (node (lf 4765294659) (lf 1135026961187029076) (lf 4765294659) (lf 4765294659)) (node (lf 108203214782563847118798886) (lf 1153002877862707212) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3162391) (lf 8560289146082511536176) (lf 3162391) (lf 3162391)))) (node (node (node (lf 335877) (lf 3277145) (lf 999920078051590232) (lf 335877)) (node (lf 483371) (lf 981879284820557868) (lf 483371) (lf 483371)) (node (lf 44535388872717) (lf 1022431474152505358) (lf 44535388872717) (lf 44535388872717)) (node (lf 1957999) (lf 972878684514615316) (lf 1957999) (lf 1957999))) (node (node (lf 10805715087) (lf 3473791) (lf 10805715087) (lf 10805715087)) (node (lf 132503030833321) (lf 9371981917422762115126) (lf 132503030833321) (lf 132503030833321)) (node (lf 1728595) (lf 1022420480512458788) (lf 1728595) (lf 1728595)) (node (lf 1859763) (lf 7969786161343779700768) (lf 1859763) (lf 1859763))) (node (node (lf 1270064574753816586) (lf 927853682484691020) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 105015911211163) (lf 1135019264605585484) (lf 105015911211163) (lf 105015911211163)) (node (lf 69825364451407) (lf 1022439173821022268) (lf 69825364451407) (lf 69825364451407)) (node (lf 115457101795695841518534718) (lf 936849888703545382) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 999903581619568790) (lf 1135033558995271782) (lf 999903581619568790) (lf 999903581619568790)) (node (lf 97926681115941660810297348) (lf 1144052852273938516) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 66527500755017) (lf 936849886958714892) (lf 66527500755017) (lf 66527500755017)) (node (lf 3391789) (lf 936857586492899398) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1253521) (lf 3424613) (lf 1253521) (lf 1253521)) (node (lf 90673421238059478307651596) (lf 9372080991117006307372) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 8707854109071898132620) (lf 1022435872601735188) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 17114718415) (lf 1153009475603660822) (lf 17114718415) (lf 17114718415))) (node (node (lf 12013707411) (lf 94566926450732) (lf 12013707411) (lf 12013707411)) (node (lf 12282388627) (lf 927843783457488954) (lf 12282388627) (lf 12282388627)) (node (lf 14564352199) (lf 1022431475763118118) (lf 14564352199) (lf 14564352199)) (node (lf 2023543) (lf 7231979448788838760480) (lf 2023543) (lf 2023543))) (node (node (lf 10805797013) (lf 1026933973798649934) (lf 10805797013) (lf 10805797013)) (node (lf 8389107757) (lf 9372026965513663807564) (lf 8389107757) (lf 8389107757)) (node (lf 193520355377184) (lf 1044959921273897028) (lf 193520355377184) (lf 193520355377184)) (node (lf 17249059056) (lf 972878686393663536) (lf 17249059056) (lf 17249059056))) (node (node (lf 12013854883) (lf 1144052852743716988) (lf 12013854883) (lf 12013854883)) (node (lf 127007486189767) (lf 9298194966416557129828) (lf 127007486189767) (lf 127007486189767)) (node (lf 1080992019110232232) (lf 1153002877996924942) (lf 1080992019110232232) (lf 1080992019110232232)) (node (lf 3473719) (lf 140753059119208) (lf 3473719) (lf 3473719))))) (node (node (node (node (lf 1204359) (lf 3342661) (lf 1153035866567475262) (lf 1204359)) (node (lf 127005875314855) (lf 837764096744439852) (lf 127005875314855) (lf 127005875314855)) (node (lf 15638012103) (lf 1022398488668962828) (lf 15638012103) (lf 15638012103)) (node (lf 2056431) (lf 7010609502809062080526) (lf 2056431) (lf 2056431))) (node (node (lf 7453250302387237781643) (lf 3482023) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 8707709976289488437388) (lf 927841584434233398) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 131405532684431) (lf 1022420479841370138) (lf 131405532684431) (lf 131405532684431)) (node (lf 9445818464107210014896) (lf 828750302701420570) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 10268893331) (lf 1135007170716205110) (lf 10268893331) (lf 10268893331)) (node (lf 105015777091751) (lf 9371927876426256826426) (lf 105015777091751) (lf 105015777091751)) (node (lf 8120901717) (lf 103366442049596) (lf 8120901717) (lf 8120901717)) (node (lf 1040507) (lf 828753601907441700) (lf 1040507) (lf 1040507))) (node (node (lf 846764701211852940) (lf 8053751815) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 17114325175) (lf 1035941172046774350) (lf 17114325175) (lf 17114325175)) (node (lf 134705812644005) (lf 124809469722718) (lf 134705812644005) (lf 134705812644005)) (node (lf 3260685) (lf 1153030368069730352) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1220741) (lf 3178833) (lf 1153035867104346182) (lf 1220741)) (node (lf 12416524455) (lf 927836089292013612) (lf 12416524455) (lf 12416524455)) (node (lf 13758980235) (lf 1022439170599796748) (lf 13758980235) (lf 13758980235)) (node (lf 8389500973) (lf 828750302298767380) (lf 8389500973) (lf 8389500973))) (node (node (lf 1187857) (lf 3219847) (lf 1187857) (lf 1187857)) (node (lf 11142328850567259275278) (lf 8855419040162426601526) (lf 11142328850567259275278) (lf 11142328850567259275278)) (node (lf 132505178595533) (lf 1022425977802244128) (lf 132505178595533) (lf 132505178595533)) (node (lf 2023669) (lf 999920073890840602) (lf 2023669) (lf 2023669))) (node (node (lf 12416393367) (lf 1080966174076698682) (lf 12416393367) (lf 12416393367)) (node (lf 101717040758936) (lf 927853679062138956) (lf 101717040758936) (lf 101717040758936)) (node (lf 9224371956933029609626) (lf 1022421581634715708) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 141304224653501) (lf 7969930278730879074340) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 10403111055) (lf 1080989263820882020) (lf 10403111055) (lf 10403111055)) (node (lf 13624713411) (lf 125352379449428) (lf 13624713411) (lf 13624713411)) (node (lf 128108608413863) (lf 7010483400919983849484) (lf 128108608413863) (lf 128108608413863)) (node (lf 3293463) (lf 882808893406216252) (lf 3293463) (lf 3293463)))) (node (node (node (lf 335897) (lf 3473755) (lf 1153049062452035672) (lf 335897)) (node (lf 12550774955) (lf 8855464070661142249516) (lf 12550774955) (lf 12550774955)) (node (lf 114912724082885) (lf 1044959917650018318) (lf 114912724082885) (lf 114912724082885)) (node (lf 925807) (lf 990895282047123476) (lf 925807) (lf 925807))) (node (node (lf 11879456909) (lf 819749699241558060) (lf 11879456909) (lf 11879456909)) (node (lf 1080961228892078224) (lf 1135007169977974838) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 1794259) (lf 1022435873675477028) (lf 1794259) (lf 1794259)) (node (lf 8389599349) (lf 846777895753318432) (lf 8389599349) (lf 8389599349))) (node (node (lf 1269899) (lf 1080976069681348684) (lf 1269899) (lf 1269899)) (node (lf 9224218816401005428890) (lf 981896877006602316) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 14967070927) (lf 140752723607612) (lf 14967070927) (lf 14967070927)) (node (lf 141304358887615) (lf 990896382766727206) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 1318945) (lf 131950321795184) (lf 1318945) (lf 1318945)) (node (lf 918844288368394372) (lf 8855473103149164445786) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 66527500738601) (lf 140749837533196) (lf 66527500738601) (lf 66527500738601)) (node (lf 3359023) (lf 120960239206480) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1646745) (lf 3359079) (lf 1646745) (lf 1646745)) (node (lf 95119232770189) (lf 8043618185729653817398) (lf 95119232770189) (lf 95119232770189)) (node (lf 52232238784583) (lf 140752723279892) (lf 52232238784583) (lf 52232238784583)) (node (lf 13577312605488510992432) (lf 1153018271696814102) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 14161207443) (lf 1144008871808172039) (lf 14161207443) (lf 14161207443)) (node (lf 4094058533) (lf 8855364999165921312826) (lf 4094058533) (lf 4094058533)) (node (lf 14967054487) (lf 140752723427366) (lf 14967054487) (lf 14967054487)) (node (lf 8523800679) (lf 990896382364074016) (lf 8523800679) (lf 8523800679))) (node (node (lf 10403094669) (lf 113258624122958) (lf 10403094669) (lf 10403094669)) (node (lf 16980091053) (lf 981897974504915022) (lf 16980091053) (lf 16980091053)) (node (lf 843875) (lf 124809335324742) (lf 843875) (lf 843875)) (node (lf 3195139) (lf 140749837828144) (lf 3195139) (lf 3195139))) (node (node (lf 6778331173) (lf 7527091331768779194412) (lf 6778331173) (lf 6778331173)) (node (lf 15503843527) (lf 9372026978707803340900) (lf 15503843527) (lf 15503843527)) (node (lf 893003) (lf 1153009475066789902) (lf 893003) (lf 893003)) (node (lf 3440955) (lf 1153029269363392572) (lf 3440955) (lf 3440955)))))) (node (node (node (node (node (lf 548869) (lf 3375425) (lf 1153035866433257532) (lf 548869)) (node (lf 8412490009117514285188) (lf 8855256905078282829868) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 5973286983) (lf 9298240003512342544486) (lf 5973286983) (lf 5973286983)) (node (lf 909355) (lf 1153012773601722382) (lf 909355) (lf 909355))) (node (node (lf 2885787659) (lf 3309929) (lf 2885787659) (lf 2885787659)) (node (lf 130304812916909) (lf 9297996782744185028662) (lf 130304812916909) (lf 130304812916909)) (node (lf 100949364581849158054887438) (lf 1022413882503069718) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 141303419363537) (lf 1153025968278323222) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 5704425491) (lf 918834388602028086) (lf 5704425491) (lf 5704425491)) (node (lf 1387172460931465252) (lf 1026922976333430842) (lf 1387172460931465252) (lf 1387172460931465252)) (node (lf 16577716423) (lf 1022421580829409328) (lf 16577716423) (lf 16577716423)) (node (lf 17114783927) (lf 990900780410650656) (lf 17114783927) (lf 17114783927))) (node (node (lf 14832607387) (lf 1144027564110495822) (lf 14832607387) (lf 14832607387)) (node (lf 8523341883) (lf 1144027563506171982) (lf 8523341883) (lf 8523341883)) (node (lf 1859779) (lf 124809335406672) (lf 1859779) (lf 1859779)) (node (lf 3547567) (lf 7969840213335401267248) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1597579) (lf 3293511) (lf 1153043563148984382) (lf 1597579)) (node (lf 1035927981128999046) (lf 8043699245025388494892) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 15638077641) (lf 1022408384273760268) (lf 15638077641) (lf 15638077641)) (node (lf 2056363) (lf 1153025967741452302) (lf 2056363) (lf 2056363))) (node (node (lf 9887797121270329483268) (lf 3473779) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 3288653839) (lf 9298086854736732602422) (lf 3288653839) (lf 3288653839)) (node (lf 8781650092566125265038) (lf 1022435873004388378) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 974965) (lf 972878684917268506) (lf 974965) (lf 974965))) (node (node (lf 12282159251) (lf 927843786745823290) (lf 12282159251) (lf 12282159251)) (node (lf 135802102669463) (lf 9371972912422530613306) (lf 135802102669463) (lf 135802102669463)) (node (lf 52232909905947) (lf 118759604641880) (lf 52232909905947) (lf 52232909905947)) (node (lf 2056411) (lf 990888686051000356) (lf 2056411) (lf 2056411))) (node (node (lf 990895282853150860) (lf 139647037456468) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 4094042145) (lf 1135020364117508174) (lf 4094042145) (lf 4094042145)) (node (lf 8707908163813707907236) (lf 140752723886174) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3260687) (lf 1153035865627951152) (lf 3260687) (lf 3260687)))) (node (node (node (lf 188423) (lf 3375445) (lf 8560262142076933308496) (lf 188423)) (node (lf 12416589993) (lf 1035922479140995116) (lf 12416589993) (lf 12416589993)) (node (lf 14698504331) (lf 1022407284896333838) (lf 14698504331) (lf 14698504331)) (node (lf 16175177901) (lf 828759098391920660) (lf 16175177901) (lf 16175177901))) (node (node (lf 2214731789) (lf 3473789) (lf 2214731789) (lf 2214731789)) (node (lf 401449) (lf 8855464076158700388406) (lf 401449) (lf 401449)) (node (lf 132505178579089) (lf 1044959918857977888) (lf 132505178579089) (lf 132505178579089)) (node (lf 2023651) (lf 6936714450018637217824) (lf 2023651) (lf 2023651))) (node (node (lf 14563942553) (lf 102263642062906) (lf 14563942553) (lf 14563942553)) (node (lf 94905178124558541550665770) (lf 9298086866831360507980) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 16980353243) (lf 936852083230507068) (lf 16980353243) (lf 16980353243)) (node (lf 9445872513899808129212) (lf 828759099599880230) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 14966841499) (lf 1144039658134208519) (lf 14966841499) (lf 14966841499)) (node (lf 1613893) (lf 1135033558256894036) (lf 1613893) (lf 1613893)) (node (lf 9076870067985174806694) (lf 828759097855049740) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3277083) (lf 1044938479991849020) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1253511) (lf 3408225) (lf 1253511) (lf 1253511)) (node (lf 1417261) (lf 1035922480349102124) (lf 1417261) (lf 1417261)) (node (lf 114912724033677) (lf 1022413882368851988) (lf 114912724033677) (lf 114912724033677)) (node (lf 1040495) (lf 1153040261795479572) (lf 1040495) (lf 1040495))) (node (node (lf 1204243) (lf 94567060373548) (lf 1204243) (lf 1204243)) (node (lf 450611) (lf 8043699252721969889338) (lf 450611) (lf 450611)) (node (lf 48933972369477) (lf 1022413883576811558) (lf 48933972369477) (lf 48933972369477)) (node (lf 8389566549) (lf 999900283084193824) (lf 8389566549) (lf 8389566549))) (node (node (lf 12550627467) (lf 1135019265344110668) (lf 12550627467) (lf 12550627467)) (node (lf 8389107771) (lf 1026932873280389196) (lf 8389107771) (lf 8389107771)) (node (lf 17114587343) (lf 1022435875420307518) (lf 17114587343) (lf 17114587343)) (node (lf 9445881521099197104318) (lf 990906278371524646) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 1335331) (lf 1144046255673950320) (lf 1335331) (lf 1335331)) (node (lf 1630279) (lf 9298239996915272777818) (lf 1630279) (lf 1630279)) (node (lf 132506789404841) (lf 7969930265536739541004) (lf 132506789404841) (lf 132506789404841)) (node (lf 3391797) (lf 999917876880851032) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 155659) (lf 3522881) (lf 140752253845564) (lf 155659)) (node (lf 1368103) (lf 7527109346167288709164) (lf 1368103) (lf 1368103)) (node (lf 7047028805) (lf 9372081023002843512934) (lf 7047028805) (lf 7047028805)) (node (lf 109412288176133264657432618) (lf 990888684574605326) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 9597722763) (lf 3457387) (lf 9597722763) (lf 9597722763)) (node (lf 130303739076749) (lf 8043699250522946633782) (lf 130303739076749) (lf 130303739076749)) (node (lf 114912858300559) (lf 1022425977131155478) (lf 114912858300559) (lf 114912858300559)) (node (lf 141303419347153) (lf 1153035863883120662) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 83572884127876) (lf 1026920779524898870) (lf 83572884127876) (lf 83572884127876)) (node (lf 1499191) (lf 1135009369000935482) (lf 1499191) (lf 1499191)) (node (lf 999917878626533526) (lf 936845487771353136) (lf 999917878626533526) (lf 999917878626533526)) (node (lf 66528440295513) (lf 990910676015448096) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 12684894349) (lf 126452763508820) (lf 12684894349) (lf 12684894349)) (node (lf 4228341815) (lf 9298140911126400680014) (lf 4228341815) (lf 4228341815)) (node (lf 59930430971941) (lf 140752723771472) (lf 59930430971941) (lf 59930430971941)) (node (lf 3227913) (lf 1153024870511509552) (lf 3227913) (lf 3227913)))) (node (node (node (lf 7158066364012550996100) (lf 3440973) (lf 1153035866970128452) (lf 7158066364012550996100)) (node (lf 3288670247) (lf 9298077842039919706156) (lf 3288670247) (lf 3288670247)) (node (lf 6107537483) (lf 1022420478901846028) (lf 6107537483) (lf 6107537483)) (node (lf 8389533805) (lf 8560262105793049591822) (lf 8389533805) (lf 8389533805))) (node (node (lf 13758734477) (lf 3408249) (lf 13758734477) (lf 13758734477)) (node (lf 4228210703) (lf 1035927976699134006) (lf 4228210703) (lf 4228210703)) (node (lf 62127843434573) (lf 1022413883174158368) (lf 62127843434573) (lf 62127843434573)) (node (lf 974947) (lf 1153025968546758682) (lf 974947) (lf 974947))) (node (node (lf 2214797335) (lf 102260219002887) (lf 2214797335) (lf 2214797335)) (node (lf 9076653869361651925142) (lf 9371981919621785370682) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 12765696389844702937114) (lf 14765457531) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 14020088513050675347516) (lf 1044936279626416164) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 14966595739) (lf 1080983766262743130) (lf 14966595739) (lf 14966595739)) (node (lf 175926021586976) (lf 1035947767908483156) (lf 175926021586976) (lf 175926021586976)) (node (lf 65427989127239) (lf 6936615359831718608908) (lf 65427989127239) (lf 65427989127239)) (node (lf 3227925) (lf 999920075367235632) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1237127) (lf 3490133) (lf 140752254009424) (lf 1237127)) (node (lf 368683) (lf 1144008871808499756) (lf 368683) (lf 368683)) (node (lf 44535388921869) (lf 1022420479036063758) (lf 44535388921869) (lf 44535388921869)) (node (lf 16980484301) (lf 1153018271562596372) (lf 16980484301) (lf 16980484301))) (node (node (lf 5436088337) (lf 3383707) (lf 5436088337) (lf 5436088337)) (node (lf 7583703085) (lf 8855473083357955145782) (lf 7583703085) (lf 7583703085)) (node (lf 1080978823360118928) (lf 1022413883442593828) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 2056403) (lf 6936768493214165762080) (lf 2056403) (lf 2056403))) (node (node (lf 50031738707987) (lf 1144016568860000314) (lf 50031738707987) (lf 50031738707987)) (node (lf 94905178124557991190806554) (lf 1035940071327039564) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 6376087631) (lf 120958896332860) (lf 6376087631) (lf 6376087631)) (node (lf 14093884496544902529086) (lf 846777896155971622) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 14966841487) (lf 126451891093511) (lf 14966841487) (lf 14966841487)) (node (lf 55531042086981) (lf 1144046255204073556) (lf 55531042086981) (lf 55531042086981)) (node (lf 57731273498665) (lf 1153018271025725452) (lf 57731273498665) (lf 57731273498665)) (node (lf 3162407) (lf 140750240546878) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1253509) (lf 3514795) (lf 1253509) (lf 1253509)) (node (lf 33538124849165) (lf 9372026947921477763116) (lf 33538124849165) (lf 33538124849165)) (node (lf 8707854109071898132676) (lf 1022424877485293588) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16175194319) (lf 1153006177068728342) (lf 16175194319) (lf 16175194319))) (node (node (lf 1812127763) (lf 1035922481221517356) (lf 1812127763) (lf 1812127763)) (node (lf 3959873587) (lf 918836586618650682) (lf 3959873587) (lf 3959873587)) (node (lf 12544308436063486623764) (lf 1022424878693253158) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 958549) (lf 7969840204539308245024) (lf 958549) (lf 958549))) (node (node (lf 14698111123) (lf 1144026464598868044) (lf 14698111123) (lf 14698111123)) (node (lf 499757) (lf 9371981929517390020684) (lf 499757) (lf 499757)) (node (lf 5973352481) (lf 1022435875822960708) (lf 5973352481) (lf 5973352481)) (node (lf 141304291885296) (lf 846777896827060272) (lf 141304291885296) (lf 141304291885296))) (node (node (lf 11476967587) (lf 139646903238776) (lf 11476967587) (lf 11476967587)) (node (lf 12027736546106405347334) (lf 9372081016405773746266) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 1080992019110461608) (lf 140752253452300) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3359031) (lf 127558114279528) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1204357) (lf 3195205) (lf 1153030369009254462) (lf 1204357)) (node (lf 88859811120682653817520134) (lf 8412553061706957799468) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 13490512069) (lf 1144052852273938552) (lf 13490512069) (lf 13490512069)) (node (lf 1941707) (lf 936849887092932622) (lf 1941707) (lf 1941707))) (node (node (lf 10403045515) (lf 3408241) (lf 10403045515) (lf 10403045515)) (node (lf 8707655931444491223180) (lf 918834387595395126) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 122609573945487) (lf 1022405086678351898) (lf 122609573945487) (lf 122609573945487)) (node (lf 132506789224625) (lf 140752253534230) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 1252030384833748998) (lf 100064484589622) (lf 1252030384833748998) (lf 1252030384833748998)) (node (lf 11437512784544503578646) (lf 8855419042361449857082) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1108007568218308758) (lf 140754334122032) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 1693419988264484952) (lf 140752253616160) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 14832279693) (lf 131948912214023) (lf 14832279693) (lf 14832279693)) (node (lf 12819325111) (lf 9298185947122674466894) (lf 12819325111) (lf 12819325111)) (node (lf 107598678076771388835266596) (lf 1044959922616074328) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3178765) (lf 8191210149419573297200) (lf 3178765) (lf 3178765)))) (node (node (node (lf 303109) (lf 3408207) (lf 999920076709412932) (lf 303109)) (node (lf 7046832169) (lf 8412643133699505373228) (lf 7046832169) (lf 7046832169)) (node (lf 13893214411) (lf 1022431474018287628) (lf 13893214411) (lf 13893214411)) (node (lf 7315693645) (lf 1153043559927758862) (lf 7315693645) (lf 7315693645))) (node (node (lf 13892722831) (lf 3506553) (lf 13892722831) (lf 13892722831)) (node (lf 11142328850567661961254) (lf 1144014369366638646) (lf 11142328850567661961254) (lf 11142328850567661961254)) (node (lf 7583965201) (lf 1022420480244023328) (lf 7583965201) (lf 7583965201)) (node (lf 811059) (lf 1153035864151556122) (lf 811059) (lf 811059))) (node (node (lf 5972959257) (lf 1026922978548154426) (lf 5972959257) (lf 5972959257)) (node (lf 101717040758936) (lf 1135009369001230394) (lf 101717040758936) (lf 101717040758936)) (node (lf 122610379350171) (lf 17181728952) (lf 122610379350171) (lf 122610379350171)) (node (lf 141304224719069) (lf 7674701308757696561188) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 12819112079) (lf 1144034161180262490) (lf 12819112079) (lf 12819112079)) (node (lf 5570601027) (lf 1144034160575987796) (lf 5570601027) (lf 5570601027)) (node (lf 108203214782563297027211302) (lf 1153003977374351372) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3211543) (lf 1153043562209460272) (lf 3211543) (lf 3211543)))) (node (node (node (lf 204817) (lf 3359067) (lf 1044956074325377112) (lf 204817)) (node (lf 352267) (lf 9298140892434703007788) (lf 352267) (lf 352267)) (node (lf 12249124497688531386436) (lf 1022435872199081998) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 7584211047) (lf 120958628298772) (lf 7584211047) (lf 7584211047))) (node (node (lf 11879456911) (lf 3506559) (lf 11879456911) (lf 11879456911)) (node (lf 132503030833297) (lf 1080963974181027894) (lf 132503030833297) (lf 132503030833297)) (node (lf 6107603027) (lf 1022424878559035428) (lf 6107603027) (lf 6107603027)) (node (lf 1728691) (lf 990888685782564896) (lf 1728691) (lf 1728691))) (node (node (lf 1270064576834265106) (lf 112159112200268) (lf 1270064576834265106) (lf 1270064576834265106)) (node (lf 9224227824150620029098) (lf 1144026463994544204) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 14967070927) (lf 1044938474623098940) (lf 14967070927) (lf 14967070927)) (node (lf 141304358953199) (lf 1044936279760633894) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 999903581619568782) (lf 1144040758115811430) (lf 999903581619568782) (lf 999903581619568782)) (node (lf 97926681115943860034904068) (lf 8855464095949909688410) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 66527500754985) (lf 972878683977744396) (lf 66527500754985) (lf 66527500754985)) (node (lf 3440941) (lf 999907981276201030) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1384593) (lf 3457381) (lf 1384593) (lf 1384593)) (node (lf 103915728511147) (lf 7527109351664846848054) (lf 103915728511147) (lf 103915728511147)) (node (lf 8707854107422429315212) (lf 124809334915092) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1974385) (lf 1153011674626949142) (lf 1974385) (lf 1974385))) (node (node (lf 14161191059) (lf 1135001673023848492) (lf 14161191059) (lf 14161191059)) (node (lf 12550824099) (lf 8043708259921224646714) (lf 12550824099) (lf 12550824099)) (node (lf 14564352151) (lf 1022435873809694758) (lf 14564352151) (lf 14564352151)) (node (lf 8523817079) (lf 7305766425083811184672) (lf 8523817079) (lf 8523817079))) (node (node (lf 10805797005) (lf 1035941173053407310) (lf 10805797005) (lf 10805797005)) (node (lf 12685107373) (lf 1135019264605880396) (lf 12685107373) (lf 12685107373)) (node (lf 193519952724000) (lf 140752723673156) (lf 193519952724000) (lf 193519952724000)) (node (lf 17249042672) (lf 120958628528176) (lf 17249042672) (lf 17249042672))) (node (node (lf 8338730055520019054755) (lf 1144052852273938439) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 15503794375) (lf 9371981942711529554020) (lf 15503794375) (lf 15503794375)) (node (lf 1080992018976014504) (lf 1153003977508569102) (lf 1080992018976014504) (lf 1080992018976014504)) (node (lf 3522871) (lf 1153025970828460092) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 1335431) (lf 3162439) (lf 990910678028714046) (lf 1335431)) (node (lf 127005875298467) (lf 9297996777246626889772) (lf 127005875298467) (lf 127005875298467)) (node (lf 14027399365) (lf 1022399588180606988) (lf 14027399365) (lf 14027399365)) (node (lf 1958091) (lf 7231970431693979353102) (lf 1958091) (lf 1958091))) (node (node (lf 1155085) (lf 3539313) (lf 1155085) (lf 1155085)) (node (lf 3288686631) (lf 8043708257722201391158) (lf 3288686631) (lf 3288686631)) (node (lf 8781650092566125297862) (lf 1022421579353014298) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 8892402629997261095088) (lf 1153009475872096282) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 12282175639) (lf 1144014369836744758) (lf 12282175639) (lf 12282175639)) (node (lf 105015777091735) (lf 8486529196882861523002) (lf 105015777091735) (lf 105015777091735)) (node (lf 8120901705) (lf 124807321944126) (lf 8120901705) (lf 8120901705)) (node (lf 1007707) (lf 828759099465662500) (lf 1007707) (lf 1007707))) (node (node (lf 990879889287708812) (lf 9060679764) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 139650796044470) (lf 9298194954321929224270) (lf 139650796044470) (lf 139650796044470)) (node (lf 128108474179749) (lf 127558584336488) (lf 128108474179749) (lf 128108474179749)) (node (lf 3326221) (lf 7969930285327948841008) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1351813) (lf 3211601) (lf 1153040265150922822) (lf 1351813)) (node (lf 15637749927) (lf 9298086849239174463532) (lf 15637749927) (lf 15637749927)) (node (lf 13893198019) (lf 1044959917515800588) (lf 13893198019) (lf 13893198019)) (node (lf 7315497005) (lf 7010483405318030360596) (lf 7315497005) (lf 7315497005))) (node (node (lf 1140973581) (lf 3375485) (lf 1140973581) (lf 1140973581)) (node (lf 1450033) (lf 981884782378696758) (lf 1450033) (lf 1450033)) (node (lf 114912858316945) (lf 1022431475360464928) (lf 114912858316945) (lf 114912858316945)) (node (lf 2007267) (lf 140752253567002) (lf 2007267) (lf 2007267))) (node (node (lf 14563877015) (lf 1080966174210916410) (lf 14563877015) (lf 14563877015)) (node (lf 101717040758936) (lf 8412643151291691417676) (lf 101717040758936) (lf 101717040758936)) (node (lf 9224362949183415074970) (lf 882808887701962812) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 141304224522429) (lf 1153035864822644772) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 12819062935) (lf 1080989262411497479) (lf 12819062935) (lf 12819062935)) (node (lf 14161584323) (lf 1135032458745249876) (lf 14161584323) (lf 14161584323)) (node (lf 9076870068535266394310) (lf 7674566187574735667212) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3326231) (lf 936852088934760508) (lf 3326231) (lf 3326231)))) (node (node (node (lf 598041) (lf 3490139) (lf 1044957174105440350) (lf 598041)) (node (lf 11611234443) (lf 1026915281094344748) (lf 11611234443) (lf 11611234443)) (node (lf 121510062301387) (lf 140752723230734) (lf 121510062301387) (lf 121510062301387)) (node (lf 8523735143) (lf 1153024868632461332) (lf 8523735143) (lf 8523735143))) (node (node (lf 14026940557) (lf 837764097616855084) (lf 14026940557) (lf 14026940557)) (node (lf 131953275011216) (lf 1144014369366933558) (lf 131953275011216) (lf 131953275011216)) (node (lf 1728707) (lf 124809335046180) (lf 1728707) (lf 1728707)) (node (lf 8121131109) (lf 855785095008075808) (lf 8121131109) (lf 8121131109))) (node (node (lf 1532059) (lf 1080976068271767559) (lf 1532059) (lf 1532059)) (node (lf 9224227823600260169882) (lf 9298140910026889052236) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 17114587355) (lf 140754334220348) (lf 17114587355) (lf 17114587355)) (node (lf 141304358756543) (lf 1153025969352065062) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 270361) (lf 131949449314311) (lf 270361) (lf 270361)) (node (lf 8412634141899923931268) (lf 1035947769116541018) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 108807751488355205487591464) (lf 1153024868095590412) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3408175) (lf 999913478834339920) (lf 3408175) (lf 3408175)))) (node (node (node (lf 1646761) (lf 3408231) (lf 1646761) (lf 1646761)) (node (lf 103915460059277) (lf 8412553067204515938358) (lf 103915460059277) (lf 103915460059277)) (node (lf 44535523106831) (lf 1022401787874983958) (lf 44535523106831) (lf 44535523106831)) (node (lf 13577312605488510795824) (lf 846777895082229782) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 12013756563) (lf 1144008872412823596) (lf 12013756563) (lf 12013756563)) (node (lf 4094058517) (lf 927843785873408058) (lf 4094058517) (lf 4094058517)) (node (lf 16577667271) (lf 124806919225392) (lf 16577667271) (lf 16577667271)) (node (lf 8523800631) (lf 8560145022098342395936) (lf 8523800631) (lf 8523800631))) (node (node (lf 12684845205) (lf 113258758340686) (lf 12684845205) (lf 12684845205)) (node (lf 138551150198956) (lf 1035941170838667342) (lf 138551150198956) (lf 138551150198956)) (node (lf 811075) (lf 1022439174492110918) (lf 811075) (lf 811075)) (node (lf 3227907) (lf 7010609521500759752752) (lf 3227907) (lf 3227907))) (node (node (lf 6778363941) (lf 7600878308063751618604) (lf 6778363941) (lf 6778363941)) (node (lf 8486430125394151096454) (lf 1135032458745413732) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 892971) (lf 7674584203072756809742) (lf 892971) (lf 892971)) (node (lf 3473723) (lf 1153030368875036732) (lf 3473723) (lf 3473723)))))) (node (node (node (node (node (lf 90119) (lf 3408193) (lf 990910677894496316) (lf 90119)) (node (lf 1026913085091496068) (lf 819749698234925100) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 7047028807) (lf 9372026979807314968678) (lf 7047028807) (lf 7047028807)) (node (lf 811083) (lf 828759097989267470) (lf 811083) (lf 811083))) (node (node (lf 1812062219) (lf 3359083) (lf 1812062219) (lf 1812062219)) (node (lf 130304007577741) (lf 9371783759039157452854) (lf 130304007577741) (lf 130304007577741)) (node (lf 100949364644900102929465358) (lf 124806919012374) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 141303419363505) (lf 1153029266813255702) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 5704458261) (lf 100064484294710) (lf 5704458261) (lf 5704458261)) (node (lf 1387172460931465236) (lf 1035930175722389562) (lf 1387172460931465236) (lf 1387172460931465236)) (node (lf 14966907031) (lf 1022424879364341808) (lf 14966907031) (lf 14966907031)) (node (lf 2023655) (lf 1153030366995988512) (lf 2023655) (lf 2023655))) (node (node (lf 10805747853) (lf 119855827861588) (lf 10805747853) (lf 10805747853)) (node (lf 516151) (lf 8412697195586731589710) (lf 516151) (lf 516151)) (node (lf 1859747) (lf 999913473130086480) (lf 1859747) (lf 1859747)) (node (lf 3383707) (lf 990895283926171696) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1335443) (lf 3342663) (lf 990900782826569796) (lf 1335443)) (node (lf 1035927981061849222) (lf 8412634126500250615852) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 15638143177) (lf 1022413881831981068) (lf 15638143177) (lf 15638143177)) (node (lf 1663147) (lf 1153030365788028942) (lf 1663147) (lf 1663147))) (node (node (lf 11610988683) (lf 3539315) (lf 11610988683) (lf 11610988683)) (node (lf 7449485351) (lf 9371873831031705026614) (lf 7449485351) (lf 7449485351)) (node (lf 8781650092016033906830) (lf 124809334964250) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 958563) (lf 999900282681540634) (lf 958563) (lf 958563))) (node (node (lf 1499287) (lf 927843786880041018) (lf 1499287) (lf 1499287)) (node (lf 100617327796375) (lf 8855473085556978401338) (lf 100617327796375) (lf 100617327796375)) (node (lf 52232909840411) (lf 124809066774616) (lf 52232909840411) (lf 52232909840411)) (node (lf 2056379) (lf 1153018272636338212) (lf 2056379) (lf 2056379))) (node (node (lf 10805797015) (lf 1026940570734198874) (lf 10805797015) (lf 10805797015)) (node (lf 175926021685296) (lf 1144027563506466894) (lf 175926021685296) (lf 175926021685296)) (node (lf 9003056068993060733092) (lf 140754334498910) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3326223) (lf 990910677089189936) (lf 3326223) (lf 3326223)))) (node (node (node (lf 319495) (lf 3391829) (lf 1153040265822011472) (lf 319495)) (node (lf 15637815465) (lf 1080958476085788716) (lf 15637815465) (lf 15637815465)) (node (lf 8043708269824413548682) (lf 1022413881966198798) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16980484325) (lf 6936768486617095995412) (lf 16980484325) (lf 16980484325))) (node (node (lf 3288473613) (lf 3506557) (lf 3288473613) (lf 3288473613)) (node (lf 401425) (lf 1026920778652483638) (lf 401425) (lf 401425)) (node (lf 1080978823360118984) (lf 140752723378208) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 2023635) (lf 990882088712699936) (lf 2023635) (lf 2023635))) (node (node (lf 14564139161) (lf 1135009369605242938) (lf 14564139161) (lf 14564139161)) (node (lf 94905178124558541550665754) (lf 9371873843126332932172) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16980353229) (lf 1022431477239513148) (lf 16980353229) (lf 16980353229)) (node (lf 9335178535360133824700) (lf 6936768496512700645414) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 12819030159) (lf 1144039658738401380) (lf 12819030159) (lf 12819030159)) (node (lf 55531042021443) (lf 1144040757645852756) (lf 55531042021443) (lf 55531042021443)) (node (lf 1908841) (lf 6936768482219049484300) (lf 1908841) (lf 1908841)) (node (lf 3359011) (lf 140750106329148) (lf 3359011) (lf 3359011)))) (node (node (node (lf 1384583) (lf 3440993) (lf 1384583) (lf 1384583)) (node (lf 33538393350181) (lf 9371981911925203976236) (lf 33538393350181) (lf 33538393350181)) (node (lf 121510062301325) (lf 124806918995988) (lf 121510062301325) (lf 121510062301325)) (node (lf 909391) (lf 140752253517844) (lf 909391) (lf 909391))) (node (node (lf 1543675923) (lf 981879285692973100) (lf 1543675923) (lf 1543675923)) (node (lf 483379) (lf 8412634134196832010298) (lf 483379) (lf 483379)) (node (lf 48933972369429) (lf 124806919143462) (lf 48933972369429) (lf 48933972369429)) (node (lf 1024117) (lf 140749837697056) (lf 1024117) (lf 1024117))) (node (node (lf 14698111115) (lf 1144026463994478597) (lf 14698111115) (lf 14698111115)) (node (lf 4094124077) (lf 9371972922318135263308) (lf 4094124077) (lf 4094124077)) (node (lf 6376071249) (lf 124809335259198) (lf 6376071249) (lf 6376071249)) (node (lf 9408965512754617893054) (lf 1153035864956862502) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 2617548835) (lf 1144046255808168048) (lf 2617548835) (lf 2617548835)) (node (lf 12027628456416746422278) (lf 9372026973210245202010) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 132506789388489) (lf 1153035863212032012) (lf 132506789388489) (lf 132506789388489)) (node (lf 3424565) (lf 1044953873154637912) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 548875) (lf 3547567) (lf 1153043563014766652) (lf 548875)) (node (lf 3691323431) (lf 7600896322462261133356) (lf 3691323431) (lf 3691323431)) (node (lf 5973352521) (lf 1135039055815180400) (lf 5973352521) (lf 5973352521)) (node (lf 1958125) (lf 1153018271159943182) (lf 1958125) (lf 1958125))) (node (node (lf 10403029131) (lf 3506539) (lf 10403029131) (lf 10403029131)) (node (lf 130304812884109) (lf 8412634131997808754742) (lf 130304812884109) (lf 130304812884109)) (node (lf 122609573945543) (lf 1022431474689376278) (lf 122609573945543) (lf 122609573945543)) (node (lf 132507057660081) (lf 8191327228716233981974) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1237015) (lf 1035927978779656246) (lf 1237015) (lf 1237015)) (node (lf 34638307581975) (lf 1144016568389894202) (lf 34638307581975) (lf 34638307581975)) (node (lf 1108007568621060246) (lf 124809335144496) (lf 1108007568621060246) (lf 1108007568621060246)) (node (lf 13872496543863466164312) (lf 1153040262600785952) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 14832377997) (lf 126452897726548) (lf 14832377997) (lf 14832377997)) (node (lf 69823216705591) (lf 9371927887421373104206) (lf 69823216705591) (lf 69823216705591)) (node (lf 57731139018789) (lf 140754334384208) (lf 57731139018789) (lf 57731139018789)) (node (lf 3260681) (lf 7674701315354766327856) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1089541) (lf 3457357) (lf 990910678431367236) (lf 1089541)) (node (lf 7046766631) (lf 9371864818334892130348) (lf 7046766631) (lf 7046766631)) (node (lf 6107553867) (lf 1022421578413490188) (lf 6107553867) (lf 6107553867)) (node (lf 7584194637) (lf 1153040261392826382) (lf 7584194637) (lf 7584194637))) (node (node (lf 7527046280383705464964) (lf 3424633) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 4228177935) (lf 1080963973643927606) (lf 4228177935) (lf 4228177935)) (node (lf 7583965263) (lf 101165807984672) (lf 7583965263) (lf 7583965263)) (node (lf 974931) (lf 1153029267081691162) (lf 974931) (lf 974931))) (node (node (lf 5972893719) (lf 102263641767994) (lf 5972893719) (lf 5972893719)) (node (lf 9076626847213796245654) (lf 1080966173204283450) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 12765696388194831515674) (lf 124809469427806) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 1711436586065756220) (lf 140749837729828) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 10805764239) (lf 1080983766396960858) (lf 10805764239) (lf 10805764239)) (node (lf 175925887369248) (lf 1080983764853276756) (lf 175925887369248) (lf 175925887369248)) (node (lf 57731273252903) (lf 7674485122781442850828) (lf 57731273252903) (lf 57731273252903)) (node (lf 3277077) (lf 1044956071641022512) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1368199) (lf 3539285) (lf 1153043564356943952) (lf 1368199)) (node (lf 3959791659) (lf 8412697176895033917484) (lf 3959791659) (lf 3959791659)) (node (lf 42336231399437) (lf 1022424877082640398) (lf 42336231399437) (lf 42336231399437)) (node (lf 16980484269) (lf 846777894948012052) (lf 16980484269) (lf 16980484269))) (node (node (lf 5436219409) (lf 3408255) (lf 5436219409) (lf 5436219409)) (node (lf 7583703081) (lf 1035927977907241014) (lf 7583703081) (lf 7583703081)) (node (lf 1080978823360086160) (lf 124806919127076) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 2056371) (lf 7010555469509138186272) (lf 2056371) (lf 2056371))) (node (node (lf 50031738707979) (lf 1144016568389681159) (lf 50031738707979) (lf 50031738707979)) (node (lf 105016045559979) (lf 1080976068271833164) (lf 105016045559979) (lf 105016045559979)) (node (lf 8523604059) (lf 124809335242812) (lf 8523604059) (lf 8523604059)) (node (lf 14093884496544902398014) (lf 855785095410728998) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 855771900466610318) (lf 126452897874022) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 97926090784102505085681668) (lf 138546787582036) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 66528037642343) (lf 846777894411141132) (lf 66528037642343) (lf 66528037642343)) (node (lf 3309863) (lf 120959433900100) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1384581) (lf 3375461) (lf 1384581) (lf 1384581)) (node (lf 90673421238059478307651620) (lf 1135001672419835948) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 8117504253868195217548) (lf 1022425976996937748) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 17114718439) (lf 7010483406417541988374) (lf 17114718439) (lf 17114718439))) (node (node (lf 10134659219) (lf 1080958477495304236) (lf 10134659219) (lf 10134659219)) (node (lf 12550856883) (lf 9298077849736501100602) (lf 12550856883) (lf 12550856883)) (node (lf 12544308434414017740820) (lf 1022425978204897318) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 16980549861) (lf 8191201133424225517600) (lf 16980549861) (lf 16980549861))) (node (node (lf 12550627467) (lf 113258758045774) (lf 12550627467) (lf 12550627467)) (node (lf 1024061) (lf 1080976068808933452) (lf 1024061) (lf 1024061)) (node (lf 193520355442768) (lf 124809335308356) (lf 193520355442768) (lf 193520355442768)) (node (lf 17249059068) (lf 855785096081817648) (lf 17249059068) (lf 17249059068))) (node (node (lf 12013838499) (lf 139646433427463) (lf 12013838499) (lf 12013838499)) (node (lf 12027736546106338197510) (lf 8855473108646722584676) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 8855486620552901755048) (lf 1153043559793541132) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3408183) (lf 17181671608) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 1335429) (lf 3227973) (lf 990906279982137406) (lf 1335429)) (node (lf 100616656707747) (lf 8486340038001930223660) (lf 100616656707747) (lf 100616656707747)) (node (lf 14027399367) (lf 138001326563388) (lf 14027399367) (lf 14027399367)) (node (lf 1941675) (lf 999900281876234254) (lf 1941675) (lf 1941675))) (node (node (lf 11476787339) (lf 3441009) (lf 11476787339) (lf 11476787339)) (node (lf 8707709976289488486540) (lf 9298077847537477845046) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 131405666967695) (lf 124806919045146) (lf 131405666967695) (lf 131405666967695)) (node (lf 141303419117745) (lf 1153043560464629782) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 1252030384766599174) (lf 100064618807350) (lf 1252030384766599174) (lf 1252030384766599174)) (node (lf 93696104730988573316399126) (lf 981886981401952314) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1777753) (lf 103366441852988) (lf 1777753) (lf 1777753)) (node (lf 1693419988130267224) (lf 1153043561135718432) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 14832607381) (lf 131950455947348) (lf 14832607381) (lf 14832607381)) (node (lf 140200551866551) (lf 9371972923417646891086) (lf 140200551866551) (lf 140200551866551)) (node (lf 130307766132933) (lf 140752723837016) (lf 130307766132933) (lf 130307766132933)) (node (lf 3195149) (lf 1153025970023153712) (lf 3195149) (lf 3195149)))) (node (node (node (lf 565253) (lf 3457359) (lf 140752253911108) (lf 565253)) (node (lf 11342766245) (lf 8486430109994477797420) (lf 11342766245) (lf 11342766245)) (node (lf 13758980291) (lf 1022435872064864268) (lf 13758980291) (lf 13758980291)) (node (lf 7315693613) (lf 1153003977911222292) (lf 7315693613) (lf 7315693613))) (node (node (lf 13892706443) (lf 3539321) (lf 13892706443) (lf 13892706443)) (node (lf 11142328850567661961230) (lf 8412697182392592056374) (lf 11142328850567661961230) (lf 11142328850567661961230)) (node (lf 101553901283135817486237712) (lf 1022421579755667488) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 679987) (lf 8191327230915257237530) (lf 679987) (lf 679987))) (node (node (lf 10268893333) (lf 1035930177802911802) (lf 10268893333) (lf 10268893333)) (node (lf 12416630952) (lf 1144016568390189114) (lf 12416630952) (lf 12416630952)) (node (lf 9224371956933029675210) (lf 17181376635) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 141304224719037) (lf 1153025969217847332) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 14966595727) (lf 1035953267547095140) (lf 14966595727) (lf 14966595727)) (node (lf 97322144410151951708749891) (lf 1035953265466703956) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 131407277777095) (lf 1153006176397639692) (lf 131407277777095) (lf 131407277777095)) (node (lf 3227927) (lf 1153049059767681072) (lf 3227927) (lf 3227927)))) (node (node (node (lf 335889) (lf 3391835) (lf 140752254074968) (lf 335889)) (node (lf 3959775243) (lf 9371927868729675431980) (lf 3959775243) (lf 3959775243)) (node (lf 12249124497688531386380) (lf 124809334865934) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 8523751535) (lf 999900282278887444) (lf 8523751535) (lf 8523751535))) (node (node (lf 14026940559) (lf 3539327) (lf 14026940559) (lf 14026940559)) (node (lf 97318323159184) (lf 9298239977124063477814) (lf 97318323159184) (lf 97318323159184)) (node (lf 6107586627) (lf 936838889090973732) (lf 6107586627) (lf 6107586627)) (node (lf 9224480056518695862450) (lf 8560081971703559094304) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1270064576834265098) (lf 112159246417996) (lf 1270064576834265098) (lf 1270064576834265098)) (node (lf 9224227824150620029082) (lf 8412697194487219961932) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 17114587355) (lf 1044959920737026108) (lf 17114587355) (lf 17114587355)) (node (lf 141304358953151) (lf 140749837746214) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 999903581619536014) (lf 1144040758250029158) (lf 999903581619536014) (lf 999903581619536014)) (node (lf 125907840311491) (lf 1026940569861783642) (lf 125907840311491) (lf 125907840311491)) (node (lf 66528037642341) (lf 999900281742016524) (lf 66528037642341) (lf 66528037642341)) (node (lf 3457325) (lf 140750777417798) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1646737) (lf 3506533) (lf 1646737) (lf 1646737)) (node (lf 97318390292621) (lf 7600896327959819272246) (lf 97318390292621) (lf 97318390292621)) (node (lf 8707854109071898083468) (lf 1022439171136667668) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 62129454063665) (lf 6936768487716607623190) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 10403111059) (lf 1144008871808172037) (lf 10403111059) (lf 10403111059)) (node (lf 12550824083) (lf 8412643141396086767674) (lf 12550824083) (lf 12550824083)) (node (lf 14967054535) (lf 124809335062566) (lf 14967054535) (lf 14967054535)) (node (lf 8121147495) (lf 7674701306558673305632) (lf 8121147495) (lf 8121147495))) (node (node (lf 12684894363) (lf 1080977169192976462) (lf 12684894363) (lf 12684894363)) (node (lf 139100906021037) (lf 1144026463994839116) (lf 139100906021037) (lf 139100906021037)) (node (lf 1859683) (lf 1022431477910601798) (lf 1859683) (lf 1859683)) (node (lf 3162371) (lf 999900284157935664) (lf 3162371) (lf 3162371))) (node (node (lf 1351717) (lf 1144052852877934716) (lf 1351717) (lf 1351717)) (node (lf 13893165251) (lf 1080989262948466788) (lf 13893165251) (lf 13893165251)) (node (lf 909421) (lf 1153006176531857422) (lf 909421) (lf 909421)) (node (lf 3359035) (lf 990899682778054716) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1597575) (lf 3211591) (lf 1153040264614051902) (lf 1597575)) (node (lf 819747502366670982) (lf 9371783753541599313964) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 14564270277) (lf 1022401787203895308) (lf 14564270277) (lf 14564270277)) (node (lf 1958059) (lf 1153024868229808142) (lf 1958059) (lf 1958059))) (node (node (lf 9887652990688889487364) (lf 3359091) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 4228259883) (lf 8412643139197063512118) (lf 4228259883) (lf 4228259883)) (node (lf 8191291231262545068174) (lf 1022424877887946778) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 9445818464107209818288) (lf 6936768489915630878746) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 1253527) (lf 1144014369970962486) (lf 1253527) (lf 1253527)) (node (lf 135802505339063) (lf 8855464078357723643962) (lf 135802505339063) (lf 135802505339063)) (node (lf 12691900403601361141784) (lf 124807724597316) (lf 12691900403601361141784) (lf 12691900403601361141784)) (node (lf 1007675) (lf 6936768495413189017636) (lf 1007675) (lf 1007675))) (node (node (lf 990895282853200020) (lf 138547525812308) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 4228358193) (lf 9371981930616901648462) (lf 4228358193) (lf 4228358193)) (node (lf 134705543946405) (lf 17181728988) (lf 134705543946405) (lf 134705543946405)) (node (lf 3162383) (lf 990906279042613296) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1613957) (lf 3244369) (lf 140752253927494) (lf 1613957)) (node (lf 11879653541) (lf 9371873825534146887724) (lf 11879653541) (lf 11879653541)) (node (lf 14698537163) (lf 140752723214348) (lf 14698537163) (lf 14698537163)) (node (lf 16175177957) (lf 1153009475469443092) (lf 16175177957) (lf 16175177957))) (node (node (lf 2214731791) (lf 3391869) (lf 2214731791) (lf 2214731791)) (node (lf 3288703017) (lf 9298140897932261146678) (lf 3288703017) (lf 3288703017)) (node (lf 132505178595529) (lf 1022435873407041568) (lf 132505178595529) (lf 132505178595529)) (node (lf 2007251) (lf 1153043560733065242) (lf 2007251) (lf 2007251))) (node (node (lf 12416393365) (lf 102262634921989) (lf 12416393365) (lf 12416393365)) (node (lf 12416516248) (lf 8486430127586663841868) (lf 12416516248) (lf 12416516248)) (node (lf 9224371956382669815962) (lf 1022424880169648188) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 139104664395965) (lf 1153040262869221412) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 14966546583) (lf 125353252028516) (lf 14966546583) (lf 14966546583)) (node (lf 13624729795) (lf 1144039658134208596) (lf 13624729795) (lf 13624729795)) (node (lf 9076870068535266394278) (lf 1153009474932572172) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3162395) (lf 972880885953790012) (lf 3162395) (lf 3162395)))) (node (node (node (lf 598057) (lf 3539291) (lf 140752388325470) (lf 598057)) (node (lf 12550758563) (lf 9298185928430976794668) (lf 12550758563) (lf 12550758563)) (node (lf 114912724082829) (lf 1022399588717477908) (lf 114912724082829) (lf 114912724082829)) (node (lf 7449927759) (lf 1153025968144105492) (lf 7449927759) (lf 7449927759))) (node (node (lf 11879587985) (lf 918828890909671468) (lf 11879587985) (lf 11879587985)) (node (lf 131953274978448) (lf 9372080996614564446262) (lf 131953274978448) (lf 131953274978448)) (node (lf 1728659) (lf 1022439172210409508) (lf 1728659) (lf 1728659)) (node (lf 8121131093) (lf 936849888300892192) (lf 8121131093) (lf 8121131093))) (node (node (lf 1794203) (lf 1080976069815566412) (lf 1794203) (lf 1794203)) (node (lf 1548349) (lf 9371927886321861476428) (lf 1548349) (lf 1548349)) (node (lf 17114587343) (lf 1022424880303865918) (lf 17114587343) (lf 17114587343)) (node (lf 9445881521099734106334) (lf 1153029267886997542) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 270353) (lf 131950456012912) (lf 270353) (lf 270353)) (node (lf 1026930679425286276) (lf 9298194960918998990938) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 108807751488355205353373736) (lf 7674701295563557027852) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3457327) (lf 1044949475108126800) (lf 3457327) (lf 3457327)))) (node (node (node (lf 7379454317793767374980) (lf 3424615) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 103915728511141) (lf 8486340043499488362550) (lf 103915728511141) (lf 103915728511141)) (node (lf 52232238784527) (lf 1022405086409916438) (lf 52232238784527) (lf 52232238784527)) (node (lf 13577312605488242360368) (lf 140749837615126) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 14161240211) (lf 837769595174993974) (lf 14161240211) (lf 14161240211)) (node (lf 3422855189) (lf 9298086856935755857978) (lf 3422855189) (lf 3422855189)) (node (lf 14564253847) (lf 846773493613166640) (lf 14564253847) (lf 14564253847)) (node (lf 7986798647) (lf 1153025968949411872) (lf 7986798647) (lf 7986798647))) (node (node (lf 14832328853) (lf 1135020364721520718) (lf 14832328853) (lf 14832328853)) (node (lf 1564735) (lf 1080977167783460942) (lf 1564735) (lf 1564735)) (node (lf 811043) (lf 1044959921408114758) (lf 811043) (lf 811043)) (node (lf 3260675) (lf 7231970450385677025328) (lf 3260675) (lf 3260675))) (node (node (lf 88255274378863047984037892) (lf 819749695819005996) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1646665) (lf 1144039658134372452) (lf 1646665) (lf 1646665)) (node (lf 909411) (lf 6936723447322287325198) (lf 909411) (lf 909411)) (node (lf 3506491) (lf 7969930291925018607676) (lf 3506491) (lf 3506491)))))))
set_option maxRecDepth 524288 in
private def p36331 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x44d642a874b0f0e1a9489a5177919a2152898c71d0a5a14ac30191308ea31c6c3a851758cc61d4285ec727217945ce3358764a2e322fc460880690d71bf43a748578e32232c46787870f0222f442b91708f071e0c43551718a5a14ac2fd86a90e55442639382ef221145be2a38472a2db1c9c177839506ad45ae39383990ecd45a605a82d685bb091c16b42d985ba01d416c51678162128a8b2c72702e244b28b1c70b024e0cca8b0c8550f0e144e449867c8a1b144c363850ca2bf19948aec71b0dfa0e4c3a6515b8cda18a28acc441087a00b28abc71b0e56455688b91538e361bec32e874c8b6b15ec2da51518b0619c41fd87070b89453e3b48760a29b08f411b85a2a2971e1c443860c9113183415a888911821f728a4c60d117a233444351478b06161c110485d8f0621728a2c6392287154c38d91410e5622f43c38855119642ba8a0c553085e198c38d86a50d521d2c2668528a27f230442b513d888a44ee221802c887710ec21b802ca2731d2c266c4cd10ad44de1bb864f052544d645e872aa2670b3433d487f90fe2342898c6af0e9544be2c28587005944b626d85590a7d20be44d882ea25719ec894c8bf118222523bcc7790f3e02ca893d073112544964668892a24719448695121919e1e0442b88cb0f0e22f439586a90a51447e38d874ca23b0b3433e511b8b021bbc32385a2a233160432590d2a22b1c2c88a5117a1da232a88ac12706591f8636a85148f0b1e143f0487f916221fa889c2530569444612682c30569443e1bd829286730ce4306510d8c1a216c885c89b111944261ca8354a20f02b414c510585da0d12881c5fd0c1619f41508486a20318b487fc7190e5543f620f8520a1f7136c3858559024e145287cc4db0a6d1d2e38d874aa1ef21544668828a1eb051c19f50f3895e19f2878c25305920ad2877c85521db233445e47df91361f7a875c0ef0219087e027821ea1d322443c750e787720ff2872c03d046e07ac10350e3863a0cd2870c04f0472087a0abc31f067905560ab800d02a9437e07a80f30dad014e02b80530106027a86ec6c90daa142a86dc03b027e01fa86cc1eb0405435e0f88262a1ab105420b846ca1a71c9c12d8628a1a310d431450cf80720a3423480aea19b013c11d807e8a0b10e431445038a0a140c36b50cb80a2106c03f50c99e3219dc78550c78b061c8c38086d6a18b08dc02781eb0445207645c881ca1871e1c399c8bd0e65430612d829903060d6a85fc7210c8e1bbc3a150bb884a01fa85cc8a311621fea447c8310c1a1e0c447508389b61c94841853f08860ff2859c8cd0fed42c638d82ed0dfa0d3484c874ca153429c2b750a3919a218a266c781119d131e263807709994246255842b08ad419e833853e97df0fdc0164bdb8af21bac31b90908ff3301c3fc88bd117e1e1c3c0883310aa232c4328bc121761c6c5f78b6920de2f6c26a90af216642a45cc506f8e4a150c85c4befa16242ec38d8bef20f22f6c0af90a91732198c25587510ae6121c1bf81db016207525f7c42d08562f6c5cc815f21511fe63fc8c05180e1c6c5e086e506de1cba3fccc070ff21c84327837b21461b643778c0317de2f0428d906f0ee61d12837c5450a8e41bc5ed8b69216b215426a83cd0f0e211427550a38ff2301c38d864f0e420dec85d874720de215c3c088cf21691fe653190a3180a1fe48528bdaa177152c85d50a58a8a057c39090a4a173057c852c55920db136c29c47f994c6428c6028c070e36153c3fc90b920de215c3c088cf20da0dfc3328750a0db41bc42b8781119e1c848368b27049e21743c187ff10ae1e044678363214916862c085a0a17342e453150bd86ae0d6436086170e8d42e660390a3180a153c3fc836d0ee64032856c7b711521e8a855c70b0dad41b638d906d215542961c290ac8ff31c6c1af8379164e093c1c282e7068a1fe43ff87810f06233c42e874f0ea21abc85250a38c76301c85c8787117a1c6c1b890a30e5942e66038855119642c485d90b8a15705741ab50a9a16242a48558bdaa15342c485d871b215142ee2a7855117b62e64392815f210542e660390b78e3642d6332838b0ea142ce0a5815f0a562f6a858c54b0ab22f6c8578561173142be38d8663085e1d2c3578528a15b1c6c1a283490d62052c3a7854b0a9e15445ed8b9921571c9484150a998062f0437a84d50e9642963018528a0df1c6c2a28bdb0a9e41bc852480d8f0a2032853d07310c542962a2854717b62da42168528a1471b945e050a18e6217f41a2509f8e4a136c2aa843f0a6d427639284db0aaa10fc29f509b8e36426a84ac71b212a1e1c45e908d0ff21e04467909b8e9e1d4435285f70e5942361a386ab21194266467909791821fe284ac71b0fee232c1a386b10e9d424e1738344a12307f42ca508f895615ba846c3490bfa1cb2845c4210be5422638d885510ae1e1c3c088bd119e1cac2fb874aa10f096c1ac50858a361c4a841c43f09b614fa840c71b0cca09343a6907f8c1a233c19cc8c111110cde19c8079066d41f636d86390e5941ee3708712a0f31c7426a8528a0ef0b04332838b074e1d3483ac80520e7233446550718c760dc4398506f89aa2f02836c2ef159a1bf41c9874ea0d714f436a835aa0d314f4833c4e109c600b2832c7050ecd17b6039807905c117ae2f5807d0bd9) (ReplayFast.packedGroup 6 0x22c443948039006206a413c8031085205640188269023218444247cf90c21f3a3e5c8610f951dee45d877a8f9b22ec40a47c191761f023bbc8b90eed1f1e45c87cc8d73229c35c4793914a1ae23c8c89f0d711836445860c876f20441db41e98f8e07a2030c79300c11e2e3c880608f131e2c030477f8f120182008c77f00211df63be80108ef71dec008523f879a18d43748459013a0a640fb8594a2eb1c6c8ba43458e3e0d121a6c71f06990d1e38f834686971c7c1a547318e321cc283ec71920f91d4e38d87528a5b1c7429645298e3a14a2295c71d0a5514be38e852e8b2715e42c945958af21652915c0512455130632284c09ea31c8c7a851eb8b0647aa90ec4bb2439480e3219202a2f719448bd50878e4e421a271c72509c546be39391aea2e71c8c8b951818e46460289dc723227548f611b821ea29b16048a650eb807643aa873c05121cd44de12d9136a25b1c94896506d8e4a41b2867c0dd219d088602782208447013c1114227809e089a1fec05107f91d8e39187628ec31c8c3b047658e461d923afc7230ebd1d9e3918766a0cb1c8c8324225809e0892102c03d040914ee392853a8a731c9429c435d8e4e0d7229fc7250a7d14de39285368a7b1c9429e41f58b0e07d21e1c585078502e602580b88b8b160c2e240af807202ba086c03b0219168e2c085a28b4f16042d345c38b06170a2e0c5830b8116fe2c185be8b7b160c2de4203807a080a105c03d0415081e01e8206841300f410443dd807e0f721edc03f07b50f8601f83e087bf00fc1ef43e3807e0f8a1aac72706a90d5e393835686b31c9c1ac435b8e4e0d6a838c71920e116962c085a48b5316042d447478e421d1a3a2c7210e891d0e39087428e831c843a052298e3248a290cc03d243146663929198a28f013c8a3523b84d6099c6e047778eee004204cc0990c5129ae16482c114d548e61648c0ea46f1b5c080922ca46b188c130825f24671b5c918c4dd09be00b2917cef1200a15b4804522d8c46188404d912e811f06940cf808f015d48ae24483bf07f93b1678f83a31d8948a638e871f1631489e31b81fd04dd4896177839522c5488e028850ca06b10ac255848689830b542604f419c4a0a947ae4f01a0ba3d042c790349d8f3c042c78ec6971b15442a78b8ca443110405b809aa43f051c19a521d8cda486e21a84a2a433019c00e8206a42f01340278332a40719b425d869e898319b4260869e900320044079202a1871c6486152158af6198437f921491970e444655215842616ca465c6650fef1c6446547878f0e1fda399c6e30c661c6439952138dc618cc396c7190e591fa63f487d791361f5a78dc42f20f1220e1c382e50af2198437f82131e360c4c2e387f50b66203c4414f4f84263d3a908c25322091cbe38c872ea127094c849520f84ea18a2906c6690d3543b61cb8f5091971cb487688ca906f226c41b50c3a1861fda905c8c9101a0e9a8aac71922aa1cb2904c4f30dad481e330910a8fab07f43ea520585ce0c12901c8d722a548068d291faa3df00e401e91eea3ff0c1443ac87511361fa28fec24f06c644123eac6eb0af218dc160824d06da164c137887311621f528fdc2e5062547e630f869ea3ef1f7c3fe50b9a1721ae23edc8cd0fb547d60fe8cd2a3e708ac67c51d1a3a201828f8c06123a202928f7c25b23c147b6035806f05ad3d4633587609e3700f401f8f1b1eaa163c7a851eb8cd216fa8f4c5632301479e859880490ab215446688630add479687b8454a3c70bbc19551e186ea0a628efc89b10e91de60218778a3bb19742d8478d91521e3403051b9a37201828edc8731162230a8ecc13b00fd475e27b84ff03ad1ece45c87b2a383050c8e048a19182228435c51d589d21e3e3c780608f5722ec3d551d380c2027c8e8c7970f15473e0738112a39b0c548e5c8d10fe322c43f851c98dd6228e45888a30d711f9646087e48f3f22e43cf51c7870a0e24542479791761e5a8e2c127065d470e0a291c181be01fa8dfc0e100fd46f63cb88bb0f6946ee02287b5022526a61e284ea934f26a44d3807e8f1f1e3c08488910f5d46e63c688a9107d46de12282d6a36b270c4e3807ea367035c03f5075a0ea0e9a87cc14700fd1cae83c86e50bf61caa271c43f21f113868cc853d0c52138c270825d2363096401651af82ba421e1ba9086a35b0bdc17a843aa3572004407885ea30b1c8c380866f0ec1428e8518854a24b46143b048878c1a19e48928886907321b441c51a98c1a221c46688932265469e4078800a34b1fcc440c89b1101442e306910b0ff9232e46587f70e9b1c6c3a686b10689468e4328570a34342cc45e51058e3e0e04882519f81c613448cec07d05c120ce4668832a3371bec32e874aa3331884368853ca32f172433d51958bda464e122833ea32312ec250518f886a11b28c6c42100fd44f6393906906b641ac17a82f722791efe45c87bea1d343a403050698e4e189c12f826120d1462e213807ea31316ec2f847878f0e1f428c3c6430d3144c632b9130a30b1b241aa51838cae1d2a446c88d0c194606335875ea2ff191421f915aa2771c0c3af48bf8e4e1b5417a82f7227614fa3c0c781117d45f6256867ca26b0bbc88a51218e3a10b431c9120a2631c7442b9135226145b60ae916ca2f319448bc517b84b60dd48bcc0ad052d)) (q (ReplayFast.packedGroup 6 0x1bbc31486d7012e48c412c81b5269216c42a393568b631bdc38888b3110219842d8535794e20b049a5ced51f4e15b47cf53498dc21bb45e85347a462143a44cc073067d21fe37d915310fe22620abc4bb0c8610d49a1866d0d2609149a3807700e6035406d833d02ae128c23883190eba0ee43b793490e424d2c1ef53478d26190c25d866d26a64d1a9aac253056d4d4e391875d0eae140a8e7c07b0679140e1228051086a4d0c1fb83f100fe04ec28786bf0daa1b449a58503239d4d4642488d0a68f4d1c19b534f873a434c16b4c7d8166021c63e534d850208129a3c3190ede091425d8643086a19b419f807b07ee4d242a393468a07140c31484a304ee4d129a5c0510b02168c28186290dae07b4251809724614d1e1fb8721086a11cc236874705064d1425193470a054d2639a86ef07be11b29a3c58107bd4d1606a82d6a68700fc01c8470a6831b442b084a3038e143a99fc751214e15ca99ec63b0e614cee12d931b26731b041ad53378f561ed299ac6710c514cce3f38306a6631f4c403532fa2e24bba996c23321d14cae36d872ea6530bbc1cb8356a64f18d497853258f361eba991c07305bd4c862168458a63f0af41d64853a1d2214a98ec6f50e9d214e429851ea637193c1bb8742a63318e439853178d5e180c294531585ca0c52989c25b06ea0d52988c8d5118e1d443a785f70d4a43fa987cafb09562baa986c61f06b94c2e3278742a6130bbc36b530783ee164a982c6710e0e0fec2de5303884e17d2980c1fd0dd6164a97fc369113d4bf6332875091731b9439747618ec222e43a152fb8dee228a97cc2f104414bde06280a4a5eb07f418252f38c6618ec52d452b89aa14aa978c3cd0b294bbe1b783a8a5db0f9428852eba2b218a291ad23506b54ba621a92e78ce24a7a972c6070a514b8e1ae818506a94b86046802ca5bf1bfc37c8c02a5bb1c1c2e252db8e0e16fa8d2c6ff042648548d28312a163199c85852d984c20d6296bc5c70b7d4b56373872ea5a717e487f52d18db61b945e452cf8f2222f2966c07d00f21482965c6db24914b263138296a58f0bb41a346b98fd61ae2962c5c70b4522e6307861711711d8635d86c10ec2187c1aa52c385b24b061608faca57f0b041d352bd82860cf295dc78311694ae603984d0a4d30dd4934428b851618a295bc0730a414ad6372924921de424a959c16922794ac621c9298a55f05a429e52ad8c9e0dec3a352ab90921fea29ec4390a8614f2954c8490e2546e68dc84b6a54f217446a874ea1131bd436d9088a54b233c3c090fea54718cc37190fea543151c3a350bd86f242f2947c4d5251d4a7e1fd849ca53b0ef41ed529b8e0219bc3af52998ca202b423952978c760dc43965089a11214a42fd860321fe4a5688b874aa5271bb4451528f8dca1cac8448529119e4a3a948d0730a524a3e301874aa51b217429552878b7a170c307914d250e087a945d1170e594a260f78202a50f07ac2d15285879a13ac22a882f10954a0e33787010832109c2de52818cde1c042e285bd047a17d2783cf0b1e0e11f46fd527f847a087a93ec4e91cd149ee3729248a4f30f3c93bc80300c149d632386ef0e812106387884111550f6632483d90b4149ce45088cea4a7191c9295271879a4972937c781115949b60a38520a4d71b742e58710a4d3096c1ad51a38e56468a933c84910b1499636d851b0e5622b43895263845e1e32930d2590a59497e2e590e38c6a438a92ed1112125496e467913f21254966877872c8e5744fc3c0872aa4af1dec3d0525582221ecc3bf52538dde1682928c6150e81493e2c8924d89d6492e4268876a49318e487f5247a1de1cba922d0ef21fd490e339913aa483146c2b751f1879a40e28f4c64d0a8e1d028eec42d0a51473e1ef8470a38308fc105514f848e17ba892c42f0a514446275884310b1441e36f851b0e1d440e31c9156a1db136c29b50e3879a164286cc25306994306339875ea1630934439449f8c3a127a857c85d0a510aae1558872a143172c3875093885a41e2846c03123e1138639284e0a107199c88150778e4e4302835c71921411cae38c872aa0cf1c9483348cd807a4362460c719211922ee38d907691731c8c89248b180a2420a457c72720d522a62a990ae914f0e3c85848a58e4643b244fc71f2125226e02291ce913315ec8ee48918e4647a2446c2452381222e09d90e2910b196c888487b8ca2441a438c723229d21ae38d886a86931c7c1a445918af216422d8c57b0b6107fe01a81fe87a300dc1e843cf806e0f3a1e9c03707a5028e01880a2813f00c404f40a180620282052c0310149044e0228112822f011408b4115808a0452088c045022102ce02180b2842b011c10a43d5806e0f52084c03302110fa602483e887d701241f543e780920f9a1f7c04907dd0fb602483ec8e9f1c6c3a745b38af616ca3e9c8c10fa520ae460882a908f2304423486d918221c23c8c8cd0f210ede46683b683d323340f44841919a21ea3f6c8cd0fd9004644880109033224440c479b91221e6a3d2c8910f49208e448884090432244411477d91521df240bc8a9102d1ede45487b68f5b22a43d6480f915220823fac80f0fe91fae40787ea8fb3203c3ec484d90da2132418c86d106121ce44d888c90c3226c44c4849916222ba3f3c8b10fcd210e45888489037) (q (ReplayFast.packedGroup 6 0x4d4488f46b9a6820b9435c5403a3be216aa00c59108aa20c443b53ff8486082a9fec2e50f214fee32b838526fd4fe61e28454a7ef449442e88c70e614fd61c091fd27e7479c1d353f18cae18bc2588678a7df093c1a253cf8cae1bd42eb93cf223d4f7e9ef88d2a7db21b444a53eba6e223429f4c5d727cf164c9f18710a7cb175c2c853e390da22b2983d1df260d4f86839911ea7bf218433d53dda0e61d2a9edc6e727b30da439650a7a14e1d2a9ebd1270e954f560ae9268a7a716bc83053d182d214f626d853ca79f449c33c40fb8dca43fa07cc0fb01f21b5a9e6c3e70f4f20543d353cb818602843cc880f08fa0f9a23bc60f0c3a11c2237c4770c2a11ba9e4c2f504be0d6a8c5c24923154f1e09d823b278b0c8419d50d187be0f6c32490d0a5bb148403c92dd0be5165e01880c90efd118e2cb846307b94f0e2db849b07f94f060628031008a039c3c753bf8c2e189c239518d8286034c8c6518b803a005c0a3918a8d071094268868b0d0618a29dec1fb07a54eee40a87bc894b13a41d983ce893f127c25253b98cde1d9a9d9c38b07060e1c54353b18ada41628e7c07d239d4e7607184d0a707119c268532381ba133a958c0792645418e12282de967f150c9584a3d8c1e18742394a3190061ec2510cfb103163932470ce63113b03a49c145d1a16620141d4420f8592083a25ac67720c512ce03e8075099d083e381876324864a6c33a84b3098e4ebc2248fb527623eac21184cf00ea02ec07080d701ba3b647078dcd03ba020405087990f2a1edc3cf80b309023e6c1fe84ff005639ec110820f022912ce3818763276612cc25a8f0b036a38ac05e8de7031e4132259c7030ec64ecc25988e106fe44ec32985d1096218bc33e889d101a0eb23bcc0870ef1238633a84af1e16037c16f82451fc1174633a84b305b24ecc89d861d0c3e183c2e88f152532490c94d8b3f0e061d8c06f82df04720e6c54482131ed1174633a82d90ba2037c0c8818f05be08fc14c45d18cea0b6413285d105be091477345d181b603546df939d1bf512ce94d9243276644ec329861f0c1e1c0c3b18fa51db212bc25a84b109663ec40c78dcd1f6206440c582971c9a174409581b11cf517467d885d103220db47c645d1946e2384510908d0a8e174451e8a310dca44ae316912aa7674ecc7da93b78ad63e929d9c1df03ba19d416c826527660b7c1228ff10ad63f829dac4070f194ece06d80d52766413c6f78e35095e12c49cec081273a02ca9d9c56b0ad2379c715904d208e020404f87990f2a1edc3cf80b30a9a120481d84ff1d1a226c9c48e6302fe3ad2107c2c90cea131c22493af1e96011c10793b11f56108c26780750176038406b80dd1db2383c6e681dd010200c40508fb10f3211843c68f99081a17cc7db53b18a2e15a476c80e10362133c20b850ca75f038c26793ad80fa0b7a9d5c62d0dce43fa3f0c70b024e1f848b144698c2a189c149433188be11a4314432986621b2419453a982664e9e07381108633034418c53a5892602e277ec0e702113bde0f782068b37166c1034ef39de63be477e83ff0a413bd62ce83de9de73bec2058ef307fe101477a83b9081e3bdc9d1c46107b54e860748108a73b4e3c051538d812e02e277ed38d1df2102c779840f1dee0ffc03984131dfa101477a83b927424e742308efaa7434e3477c840b1de6101477a83b9081e3bdc2098efd00f20ffc873938b07b54e7e1fe85e1099d4e7626885e107b94e6e3da93998f5604229cbc3fd0bc2132a9cac0e7272704243d493918f66226a9c2c08127094e3e3cb87a0a66f4cdc089538d828e3b729c5c3fb097617ca9c2c0b3270a1e829c4c0ed02a6044c3db87c2a70f16641ef53858f2e02829c1c083013e054c3df87948e9b41cc859874ca7031b4c362832ea6ff1c7c9be88730ffa234c3a6537d8d5a1ad49bdd11f26f342641a25347887e156c29f4befa4624d1c285812317dd4dde12d926906ea0bd414b829926e708fc103512ba25643fa99ad15926694d0e1208204a6830b9418252c1825a4d8c076929f8f461edc089518d807e4632281c36f0e4e1c8418fc36d06c2287218cc08d015d055e9b484bb0cda190c281869d0492222c21a8561093a106c02884a32682055c9a18629012e21fc94f831f063211cc06890cb21b64d1c2718143038209640cf835f06fa1da49b98bdd181629942a792c0a6e74dcc28d9053208615ac7865373978e4dcc522537589b6143a9adc4eb108e22b218fc31f0eae0e7218cc31926b54dce37a88baa6e32124388529f872a0cda43fc66d097610d42b0929e8b6316c443f536f8bee447a85cd0b9113d4db6389936b8f2222aa998d331074d4d4e388934f8d620d12281c66d097610d42b084a3093a4d043218693048a03549b4850326a64d3a281c66d097610d425180d5093a190c18f8502a6d31c84391876ea6cf03b40885365827e0cfa9b1c08701654d863db81109c8300cc01b80351c814d7e33282530fed4d0633684bb0d8a10d49a0535d881e362a0abc4bb086a19b40ab84a1039a12722efc78b1022177a9adc5470edd055e18c8156a6b304ec19e53578b6229bc43fc365143516c61b8836316690c661cd833682af0dfc1f284bb0cda190c0ab869d0b8e21fc21a85ab083609242f88561094616040289343066e0c7c18c876f0e42) (ReplayFast.packedGroup 6 0x4d661019451040d0c961148d011a064d647b68321064a3d1c117822b1f1654e478f535984524d647b6553b8ada3b32a9cc0272a6f166c07c553584463d1aa99c4e92a630f6c7bf552f877210541ed552d88ca1322a95c18b1f0d54a606484530141549e04180a0aa4b1c0ca91c55f29e54e9e124807ea73704ac9cd93a6aa4308ec19a551f8c2a129aa8ec0bd08a611fc9c2551b883e01faa8cc081017a02caa8bc47909263e04a8ac3b307cd544e3828762aa23092419f53b580924ed2a87c015003601faa86c1ef05f1542e03980770a41542621180e10991541e23583daaa0b01241d99278aa0709242f855018ce216fa049c1312741024604880930c5153fe2ce83dca9fb11fc0594ef588423bd2466c237119953ee23e80b28f1f00cc3c754f9806604cc207878e8147020422980a2a9ef00e406c807e891b123424b8628a9eb108c26854f38ce61d9aa78c3610706227aa77c39b043d53b636d872ca9d70e14127874ca487157c92154e98dfa0e2483a911ea9cf0ef41f0449b8932126c31454e584d2028a3c5c047080e16bc3c587cf0429538e03b807507be00ac10354e1806a04bc02284132659537e12482410b454e560959394a177038c85d54dd806e102c874487d883a4e8a436c86d10f9536e1d183a11a01536668c83a519f9535e1d08d1c9acb35942b68d62a9ab025489754d3817e4b02a68cca50ada328a920c4d52481533e6678d190602319aa66c6771979532e6308133197d53262e78bb6a987114c06480a4a3ab01a403285209ae709044454c5f98be193c35e837b0e8e188c6b991d50306063c64a4d7398be193c35e837b0e8e530c0c780a7032a32c40a58623297a525c6b98292a98f04ac9d341218d8a1b4c1999217024248b2a62c6c50da606d40d78332a987193c311837b23ab530c14b4c5f8c9e0dec3118c5f23aa530ea5b8298a97f1e640ee878ca95b108c290549d90c2216a8f9c58323e652741e68b6f295317245b551f38bae172c5b483cd1781475632786bd06f6317c3a38623297a060c0538195050247546b98d190602333a8eacc671ae71b443698245067e019409d8101225d332ea568d730812362a639cccb23e63382632c6930bd5317e2c0864f0d7a0dec3a385470b0a0f8431194bd052e0a4c0538195298251f462f4c63826a04c46394c5fa97e33e462f8c65292e34c262fc619025204d4096813118e6317c29084ff084613ec34e8c6298cb47541d28c64a3ab52a4a61807d00ce01e4120912f0a4233f468f8ce701ca475469354c38b02161c10354c18b024392a5fd4971a314756065840d008e4752a5ec03d00720a62a5dc0c52973020c04f54b78b02161c9b954b582821482a59c0cf0182314aa58cd470ada352a665c233045e332aa57c037006a3352a56c411081a35aaa55c46b07c152a6019803718d931de06a82de98c71864310849d18c631daa53cd8b0ada3652a52c08d0171364ea05867a99f3364c688822d19f1364e11a822f19c9330e6c98cbf1986159c65e4d939b26360c2b48d889b2715b42b58d92a947051c63cc4190a4131be3dc811298c7160c63c8c7118ca318c33b8c6f08f616bc5cc489980ea2262a50c07b00fa0cfaa4fcd850cee343a9e7c62b279d52762c0858317922f0e5dd85c91785526e5a88b4d0b962d2aa4cc5810b0609242f8807b067d525e2c0858728d1525685987e2a927348c68f8453185152462c78cb8a91f04b4089548d90321ee2646c049008a3232a45c13b29131b1436885830b0a1444287848f07f9521e21385f0a90b02d425154838eba1dcaa40ccc128ff36142b68d90a8fb16042c38243040d493e31a83cd249d51ee6ba84e91b2d51e665c84e9197d51de2c0858507bd2046408878aa4031bfc1c3921504264802a3ac797013d51ce6cb8d8d0ada331aa38c461083a0f72a37c41d01ba1194268546d999e163c68f538381ba4e0aa35c0dd099151a61208206a8cf1bac2c78304a8cb08e411045ef8b02160c03d80790bdd518e3b49180a8c3109434a945f81c6133aa2ec37b28b71bbc3a3545982ce058c01654578ce6159483254558cae1bd488f518988364622a26c045289a37d2a29d0e5119a514632585a0a31308f48c4544f87720f7aa26c0471c0a4f1c70c544b8476088a875c13721d551261578f4686ab0bd412f8354a4ff171493f85bca88f16a412185a0a88b194414c53e58dba4f92a21c0db01c611c2853c51b0dea429c2b854418d1e1a24314543f809a012c0ec543d82e250ee45f817128720d7245fc6d5117d50e6313825f04c2419aa1bc39720c950061e69400a86b09240a1833ea8671bf488f5431886a12ec97353dda7ba22aaa17c4390a6d50163b49404a85b04f4290542b804e081aa14c7a50f89509e45587128d474a2c3a546a18d46183c3505425a1fe43bc89254238ce615948b5524190aa4492851d0a324814c263829308a8433e541d08f88a83f155c3b3541da81619e245fc53f088a22faa0dc4db0a1550661fd87070a1549f63258296a0b310ac2415039a07249f482c53098e4e4c22a0bc171268d4f9e31b81fd27cd50562e486552265504e11f82d6a8231584093850ca81f447c302834489cf1f9c42488a3060e139c389540d8e22502e424889684df0b34137540985de0d52899c6312265501e2f086690d315016335913aa6a3)))) (q (q (ReplayFast.packedGroup 6 0xa414d8f7f083e53dc03f8dc70176020c9da8799014211241ed429b809203dc74f84110066015caa58dc7010603248e895288233391c094812b1cee04647b6411b88464e5a08cc125067503e6723801b01f2046409881331d9a0a6c7c2411982324ef47c2411981f2433c723805701ca0054014811b02121ebc40c859f023211242cc8f7f081653742528f812196463476680bf019a38247c18493294946360a18f6c8233391c86780f90052046c072805702323e0ca7c80cd0293552c7664119829203e472390cf0052046c2cf8021015e11a407281090f5e015c00d8015004e1094a87918d1efe5374a1581190b5217d434887431f0e063c0c18ecd017e3824a52849520ce152208cd3cb02324cdaa15c4250c961a2c2fa53cb8d821afc09c817502014cde0ac819e82331b0435f8183023204028c6c02907b5167e02b80e501760374a7c8f828b3311ac7c3411b89d23dfc7c384212a0d03e672390cf1b8e463407c859f1f0a04cc08d805701ca0ffc21295470f1d046e6e3918d01ca391c07c859f1f0a04cc08487a90f661664a87811b022639da2ccc0e5026604243d790cf00ae00a405d94f929ba3e0c7bf85990bea13141ee459fa19e015c072801b002a00a421393871efe4cdc73b812b02121ea43d9954500fe02ec3c784091f064e5c2cf5337884e433c02b80e50036005409e807f01764cdc3c78401278713fc7c0533781ee3a7c0418015084e006c09e807f00ba04c476693972786034c7c18e0909fe3e041d993ca81f3391c6808d0301f204ac0998e772a6e3e1207ccdc7231a391c072801b002a042407c80bb018a03247668f83084a01fc09c93371ced03e66e3918d01ca391c867805700521e3c1ff953b089203e4205953081f3391c6e3918d2a76112486780e500ae1e3c1ff81090f521ecc0148f852a620ffc6808d03080210247c08f8309fa4e5c07c8ecd285639daa9dc0e502121ebc3cd80a101063a7c07b8e7701ca4cdc084518da19e391c0198057003600a49de8f85026613a47bf8f8708420f6c22484611f06032420787890f2e02840408f6d1c124634a9d50cf808a433c73b55378a0203e29dec05f1ed9167ea478ecc87930514290429b884e147a148c2910c2e0a6a0a4ce47029239dc2cf8ecd079204e40148ef51efe13a47c28851884e14821e4ce47029239dc42890cf0b3e3b3409c83c900ae039400d80150f1e02ec03f84251f064e96064954b1b8d21466808d03026621447c250cf804e04949d2459f805254fc0a48e77003600542cf90cf1f06109408c807ea74b01240238f8106463d1a2cfce470792167c7c190cfa19e4e7e2b68f84a19f052473b8d011a06214601385012a6d167e05d807300ee04c402b80e501ae3824021878f091313a42908f848793052473b93bd1f0221447bf840b09fe3e120a4ce4701ca00842cf8f81083621447bf8149081610247c28f83272e3b34aa493a50256102c7c2801501ca10247c1841b272e3b34aa490cb2a8a1ed401080271a02340c1e48dc7219e4e7c24484910c5209ec101539f8836009c01483fd0b6e4e7c264820504f60cc21e4c081079155262048f830256035c06e8e091b8e02041e487b5291d0f2602c87970f5602841e48108a72f0514070950e8293167c7c088511efe106c723812b008a00cc02b801b004e05249cb807301761dfc3c687b30f3250ac76694f701c2034c6e38f831c12028c1328202a72f04ac022803300ae00540138029219655143dc90e9272e081aaa2c1451d9a50ae072948ea72f0514766841b019a02fc7c18e0909264e7a0a4c59f1f0221447bf8e4702560114087805701ca008400a8f8509d250ac9cb9545219605243c795492a97063c7c355499b8e032405e8f83274b4e94704554589d204ac022805701ca02ec3c75397804e080c095804500ae03949cb878ea78701cca7b80e11b8e114c7c15397883600540148d011a0602ec86581431d9a031406680bf1b8e3e0c704827b09264f0c19893968b3f391c01493bd0b3e3e14aa2953eaa8f03247c155458256039401383b309d2081c2c483d32a86204a99bc0e5266d550e3d981128b3f4ef4a46859eaa7b02eca28d45100fd52361869451067a3db2a28c1471ed94ef620088511efd167e723812b0066167c7c288511efe0ecc213804500ae039400d801502224ef43da87b90b561f3441090e907ce02ec23c807f028a3b342f880c5019a16246e38f8307a21124a3553bd822246269dd83ea90a300a477a459f804e00a4a9f859f0b12081a02bc0571ed9167e27483b3275252341e9451f828a53da192c51f27322142191c5bb0445015e19b859f1e3e08cc7c5805f1a0634042cf8f1f04563d1c19182f30042009c00a801b04663e2c02b92310dae46242cc8f7f01ca0c9473b830d00b6514408840578b3e3c7c1198f8b00ae017e0a3951080af3e047c280e5064a39dc186805b02221ed43e687970b3e3c7c1158f47064608cc7c582f300ae3dfc1d9953d00be13a49de405780ae00a46808d0308420f7c1ed859908921b5c07f8e9f1f0e11aca938dc6aa8310841ef459f8e16167aa9fcef51efd54f67239539827e5442a28d4511f09167e6818d0105e6137c36b8229061a0c9473b805b01ca43d47c28111004e08a4103859f1efe51463da87ab00b60394a288e4709d20422a28c22926c9) (ReplayFast.packedGroup 6 0x46b40b0835aa40b1b8490251b18a8e51720b1c0ad0b0210e427084750c52058c0b383d72361552e1c193f329e155261bd8744aa8f469c464872eaa8b078c0f0807eaa8742cc1a243d98bce0f62a9fc4390a8614eaa9ed52f0b7954ee2a9852caa6f46ac1a545fd8bee17f49bd55358e121712a99c563277143e612290f8aa630f7401280aeaa5708fc14082e08fdf22843f7831280b30f6c02c83dea74b0d849d245c38e0e170aa8dc045025e1e32a8bc07d00ee0b5aa87c22f0b1e07fe0f381fe8133035405c938d0131541e2b0850ca9fb16ec1fe54fb8c2a128aa7cc59d040d53de322869c801700dc40b878d00160f3aa6ec61f0c4e129aa46c60f0c3e0a4aa2dc0d7017142ee12390ba8b6f038426844918b6e12441fe545188ca54baa15c0e305b54fd61dc887ca79712549e1c0d709914ef633684350c8618a29d2c2e729e2525418353a38c7210b422a51bf827246fa9cfc7031ea14e6e1b193f4a72f05949c9c161225d4e462158454a70f0b3494b9313a25219f2960c2c90cf543b620b83fca19f1e7c3d980b3001a044277ec65b056d3bd6323945a914f4c4c32786c10e8d1ea646b87508d47136c2ab85368b3f18b49ed45998db61a8a2cbc253114d122633485bc881f1564876427b8aba1d8a0a4c0e72735046e0d581b90a7503fe20483b308f60f9a07ec12b1df903e61ed952f07761272079c7972a4d009e31f85a2800b00140918e76802b020407c4005802a3b34002952b1c8d00160798f85025e009c072800502121ea43d980fc800b001403e802909d254cc2cb8f7e81fb03cc7c2812f01ca044a07cc0bd0141009e7c18027025e3e14079d2cd0009016632485a2804f009c72380152a563b3202bc27b0c51009e0198045000a015c02c802721d210447c582491ed9009e0648dc7029200560228057005204b400a8e9f01fe03f40788e470066009c7c180cd081e433a02cc7b91135009e00a8e9f01e2391c09680e5291e1ed43d5810901e6001403c807d09110056072948f0f72208400a8e09004e3e0c07c80590236545c079c0f31efd046e0028075004202e207cc0271f06011409680e5291e1ee400a8e09000a01f402b802901e63dfc01b90e9080210347c08f8b09260ff42f284b281e73e1c002807d00524e8a013c045025a0394a4787b90f6a1e5c002807d00ae00a40668f87004e3dfca838dc702320f6a013c037081243a200ac0bf258211e4072948f0f721e943da8797025a0114002807500fa015c0858f89002a3e0427b8f850ada53747c18f7f1f0e11842644015810e01d403e918d1f06132422480a11b8e119c7c3400580ae039401480f901de39dc022859f1d9a04b40028f83004e382405f80f31f0a005406e8dc70062046c7c0948f0f7243a42008f7f10fa3e1a08dc59f1d9a03e40788e9f01e63e140138e0901de39dc27b8f890217021c05f812d258215349c440f38b3e3b340138e09017e00147c180f901de39dc096804500ae03940148f8710fa03cc7bf4027800a3e0c07c80d7004e371c0ca8f86804f03e40028f83002a3e140138f7f01de39dc2cf8ecd025a011402b80e5018a03cea6e8c6e802b006c00a8141084601fa013c0051f0603e420e810b2a1d00162cf8ecd01f203bc73b80f501e6015c0728029081e340c6e39387006e3dfc00280d1273e006c00a81412a3500169c380051dea3e2c01480f901e603d4207859f1d9a03340778e77025a03c474f80e5004e38242cc8f81231a11f43d1880f0f6e0fa408d81108b334e1c01b8f7f005210541ed9387006e3dfc072805701f203bc73b859f1d9a00a407980f5081e340c2cc8dc6a70f00a407c80f301ea103c2cf8ecd019a03bc73b812d008a015c0728818a66f106403f518d810e53ea77ac02901f203cc07a840f0b3e3b3406680ef1cee04b4022805701ca20640148037006a3dfc77a8f1e881f0ffc20884031f16103c7c04d038062033409680451033550c3bf440f9a02340c204840f1efe3e149c384fd0dad167ea9580f882370c342cf41198892549a07cc12302363e1408c8e4701ca39dc07c8f7f09d24e4a07cce7702363e1408c8e4701ca03e47669393103252847b648199f0e00a4a9984610ada3e0a2cbc4611f0d03e673b804501f23e2c08d8f8508260464723805701ca00a440c93a90f6a1ecc3d581091f0e063c6e385971f0610742309532a19f4e443bf4819861a3db48c683348b3f16ac2d7953486771124050411b82363e0420c801b002a51440398c78853719d4263411b823203e47c58e470066015c08d8f8308460a6c73b80f7027a3a7ca8780bb01ae4ed470487a326c612042cf429b82363e0c211801b002a54f472380f91f16101c02481190066015c19d411b81f23e2c203804902363b3408c8e470066015c07280cd0efe1ecc40c829b1ced206608d8ecd0ad6167e27d8f8886771dfc3d980e505375234088411b823203e47c58e4700ae006c00a814502363e0c208829b1cee011419d8f810b3e53dc03f8dc70176034c2cb8e090f3e11f404080b28b3f107c7bf93a50066015c9da87991f0e063c0bc8dc71d3e020ca94433b853639dc02280f91f16046c7c18411028a046402b801b002a1064a7b807f1b8e02ec06985971c121e7c04084f729fa3e2214dd3c301ee3a7c07c8f8b02363e0c0a281191c8e00cc02b801b002a)) (q (ReplayFast.packedGroup 6 0x197c2178872824b049426f8100acdb08348f552fb8af64bea41dc83b09d5471638591c4acd7172c5b65393870e4afa0b7c6c505de0e54ac9816f242e4e4ab34c13b2325442612d83752211599e1608a70accb54bc2d046b5a1661ad2b31c6210dad598615e8292acbf040c0ce565d8ce216f235ac6090d6a0d12b2dc1f7057a0a52b2cc5c721c5595e0b895929077171c1e285a08ef31de441d5655885621cab29c66710e5594602780510b89593e1cc91aeac9b1ed43e08150ac970b04528560789aa581ab23c6f92c8d59262168456ac8f0b94273564583d60882b21cb1123be4f92a0dc703283556fe1e295beac83192c2d2563f8c921682b1ec033006e13bab1dc5cf0dee1c42b1cc6490b4958de16c8f86a61b0bbc1cb930d286d568e1cb95a2ac6b0dfc9dc563394ea4f9453e524ba4961652b18c103013a066a9a9c25307060e9c40488071092425c9a9562fa89e11ba963c381258d58b62bd865f10e558ae32f914aac530bcc0165599ab3244cab13c8cd05e2458a1a4c52f0c160d22b08c6df2c214f961e693e4a40b0d84902562587be11bab11c2d91ee958861bf83a6ac3f211c275561d80f6586e03c85f4a3ff1f5c13945938c6207f42eb93e90b261ac48ff5537aa6e3dbab05d60b1edd55d61b09574ac2b0b647b648858cb61f7c43088852c2a44caab5c4e70ff5364e31585d71b2655aab0cd52f24fd585e3ef8861056a19ecb0ac20d25ad584e12982c927e60d12b08c57b0dee566ab07c66f0e0216fab06c0f10219582e38f885910be228c8d386090699139e36f84e6ac13107c1ed5607885e14bab02c65b2bed580e30a862705315806166939aabff00f401c8290abfb1b7c1e6944527c64f92afdc20d0b7d1136226867cabf30ef421083daabef0f349f645058c861412af8d5f1232557d6a9785a4abe71c1c8f555f180f201cc16b55ef8c7a21caaf6c5cf240145f632c917cabd701d4039833cabd350e445f835a980b0db47b64bf9981e2fe42e58c04abcf175c60451a9849a18c432d91a8abcb0d7430f86270ece1b1c29f47ef8af61bfc10987eeabc7218433e55e18206076c0d255dd8dd20f34aee8f6f89aa3dbaa95d1df105e48fa9f4c62b27d13dbe216852e9dbb3ee47b783a51db9538e43d823f2a560b7ca7180e308dd4fb631585d727ca4fb433d55df8f2221baaeed4030b290eee1dd83e0abb7091419e55d9883e0f7aaebcd1703ee1ae2aeac6e90c56175c26a83cd085a1644a01852eaba7196c33d53f9a7f21682ae8d5952b520f6aae7c3bb07b557362e381f70b45572e16082c914d957260a0810cab8f0bbc88a92252b8b08ec11055c38c3a14fa8d4c5cf235157062e48c0ca82b18ac2e4941527da4c02adfc4a908dd34b66968d290f2156f62e78bf49cab3f8c72a84e91f9d56ee7b983a31dc156e626a852eab6f013402581d6ab6b54bc2d095b3883656aaad8c8cd0b72168aad7c5f30b4556b61ed95aba88e17cc2d055a9ab2a01f421082030b45569e0ae8358ab4b05741ab55a3a812187c83255a19f0a0e84769559f8c6209caaced13328165592acdc71d09aa2282accd40b0e1d565e0ae9592ab2b16a4a238202ab270bbc1ca835ca8670e24a1953dfa296224a983c5d70dba18ac9ef9455057a234c98382928fe70c4c15a87df0fe556462e3867aab1f0b249ef558d8bae4b02ac5c6fd20e642cc88f86052209562637a86fd1561561e31986e30b25201637a86db100e20143c0907326de1cb2960c65b2581561621c80ad2b07194423a43c180560f04aac55818c8a096c149557f8c8221c435d8742aafb09242fa53df8cae18aca2a85d727bd55ee1b081fd06ce525490255798cae0db416694e8aaef0db4160824d244d55d61c08fb8aae70e1c7dc55718b964852ab7c3650e5a22f485983850dfa4414302928aaa8722f43029542aadb096ca0451978592465aab5c6eb288b175cab253738ca251149b98296a4c310b4930540da81a19eaab4c15f0a7d559e1b9824d058641c491387d911914a2e945911ea7df4f6c8d092fe86cf0b9c1b393eea993175ca6455658df21c4296ec42725b94cd62c1933497df15845f752358e4e48d283fc71b20fd553e316954e864b04cc1925505880254123c5c22f0f154fde2a693f6a7cf1bac9f3538b88364e2aaa5c3612a954e1e3169386a58318b496054eb86c653aa2ccc6f50b31340e0768d02a78304b49e0537d8bfe4df22d8c7290b61497626a925ca4e31ba493855598cde5562a19c657286546fe02691be914f0dec453518d81864632a72c0c729c9558e09781128147030c0515561826204229c2c0bd2709129620284a4a4d71bdc93543b78afa0eda0f4c57f03d146c632491b0aa671c04a99552b81b654aaa7ec41b29f953e612194f888c710942314491883612422cdc2430b35557e124921ea9ff1084a7f4323847a0c8a9f2c62b27c95176323945caabb04fc08654078c7e501a99dc37726754d3611f934ca5e718b4979489b8256226a448c703112121c63358870914b1c14452538d81aa4e32a26c0432899513e20a944ea94b0344a5254578736515aaadc41f28ed4ee638093b8a457105c915523d83d648f2873c41521cd5566380927eaaaf17843b9507f8af641fc8a9555586c20b24aa5555386de482e164920b275555461cb9408aa9f4a94a19554d8876) (q (ReplayFast.packedGroup 6 0x2c9c1fd85c48eab146c1e08a250eea18bc258875514260b34b0f889710364f9458886ef0c8e26a23aac4b10a360f04512871d085a21542a5854d0eaa0e6ca2b93b9141e2be42bd91a88eab0f04512851b09aa4adc3aa9329059a1dd416c8caf288f1cf49fcc3371ee9215642a9092a6531dd432386ef085a1354258862f0a361b7c4fc86f9195e4fe439e88ab066e59ca3aac4b10a361dd450a8755059a1cf419b8f751fc63f6c2f694ac944b1dd41bc8a2525e305749944fff807e00f42d44a258eea0de436f8fff0a3656ac3778647144a2a4c5ac86f909aa1c4c456884709d60f141cc85a9288e0d541014a2586f24bc4512957315194bc61bc86470dde57f44fd82cd13f60de419b92f0abfb135428d86df0df21c4c456884709d60f140ae93c92b2956ae28d86df2b562a4c5ac8b632baf1be42bc8713115a0b94acd55ab8dbe56ac5128a8d16ae175cad6c65b2b3956ae28d86df2b5627ec54786310bae1c5c45991df260156ae26a871d0a360de436f86f90e2622b4455913f073205741ab835905c61b2430f87910ece181c2a58528a7d30db42c952f186da58527ffc77506f24bc4377864727d23ffc55d8a512ae70e6419b836d2ae53ffe3ba837925e232be25887750c8e1bbc28d89a92b5a32bcaf594df067a01ec0a38ffea7d3146cad584d50dbe26a4a868859115a3dbc423814b09d64f249f455ab8a3610b436f862f096251149fcc6df13521c5c41693f8a5e3146c1bc86df2bae56ac55d8a5117aa1be431e87131166477c0fe92f0ab5712c4ad5862f14022adc16693e50bae206c44b8680ab5712c4317851b0dbe1be4afe8713149e22cc16695aaac3f196c33e55d78a361b7caeb961f115a543636f87130df21bdca868accac3f135489f8847212613ac2a683cd1722578e1cc9524abaf146c26a86df256e511436f87132c761be4561950d873254caa22c4b10c5e10b426a88b3115a22d4417913f108e1e0c22b8f6f09da15d404e814b0206076c0cd53e9878a565295bc6df28890f063ba864f2c9e146c95b83c115d62b94b02886727d22b9c37789a8a7d3175caf143c1a56e1dd41e0964f06f6146c9f484b10956418a9f4d3e9195d51161e6924d27c94fa644c94a121163ffe2688ffea56f1dd41e0964f0a360dec32786df256e2bac5728a750e3a135437c8713115a211c27684eb078a4db457386ef0b520cdcaeb536d8dbe15e49f482ff2b354ade3ba83c12c9e146c1bd86df066e346c68b8caf09622c5454082e509aa349637c936c8eab1d540a5851b0dbe56dc31784b12a1a076c95b88b31a4a590a95bc7170e26175c37c8a7c9a4b10b426a88b3115a20bc42384572c6213b2657cfbf1f7a53d421192b687831dd4327964f078232bc69286ef288a2b9428d89a910b2515c57095d58a9a3c6aa22c51b2baa2c5426a89a910b251148ee55d58a365752b0cc39b2a65581e2e393049a4b34945758ae515ce146c2eb95e32c0b515c57084af0a9a15baaf1c6df10ce212438b4d258a36349458f8b1522c251162a69063a8ae2bea692c51b09620e6ca2b84c720c621a46929642a0c715d42b781db07420e942a58f8f03aa03548318fc89a4b1354434886523be44fc9f291dd0a9a2bda657d64f0eea193c36f94450dde578c5758ae514ea146c26a86f90e2626a44568897108e13ac1e285a1066e171c17296112b362ba42fc85ff1a4a4a0c33d83c9074a32baaf1c6ef0c9e1b7c28d95e3162a2a0426a86f90e2626a44568859108e4774275854d078a2bec2d494470b4219cc19b82e504025844acd821f164e34941fd92dcabc7146c377864f2bab26a4ad6c4b10c5e20b443388970aea0e9433e86810c064fe62e393f8a88b1b7cad68aeb15ca29d4573851b09aa1be42bc944527d222b4423959b05fe13b2ad6c51b2b5a56de36f8b1f15020f3437c8713162a22b426a961eab5b146c258950d074a56b4b028a7cab5b18bc36f86f90e2622ccad5c65b2bc526a636f884310921c5c38985c70d5e26a42d0550d8a361b7c258857510d2219c8ef88492c6649c637c8712a2c313549384755acee29f43aa8a8087830f040a5964f28ae45845758ae515c212bc2a695aaa2c30f04b279457098e056c1cd877506f645840bc950cab57428cb03550daa1a515c1cd95ad2466035405c550da8ae226405c92338736049c2b181d6a2c30dec32787470d82146c8b09043096212ac57d5161a22a422ea50926c8eab575453d43c1ac9e052c0ac815b0eea0dec62f864f0e46458419b96790dde3bd40bc8183246656b43aa908b07821c0457595ed15d11d56391861f0cde1d643aa94bd053256dca86823f04021b5c16f802d00ee0ef4ad543c18eea4584b3c86ef18be193c38183c0ab5b3b741cf83a11d950f06391908b078148ce3ba91612cf21bbc62f864f0e461d5c3ad908b2bfe48cc148508ba11600f4919d50d2b5a0804919508b8532168c2d48259048e586484543c18e461b7caff82912a1a56b410086d7005a0f041de85a10b8e5594456913f1ede48045895679acee2bacb3a8ae6acef1be4b3b84d5162a57f458856778dbe146c38988ad227e211c7b784eb079a2c428b0ca8114ea29ec3178f6f09620b2432d9160ab5b01a400f96512b5a4862b3ac2c90cb6364ab39c2e51a5959c642184eaa3ff18ec94b82c1049a47fc462566f8af6) (ReplayFast.packedGroup 6 0x41929d6c077275909ee382839b04f555f62b18762aaf719342a383790e8941a60b49068a277155c89d55738e0a0e6c7a8553f8aba0e640b895e4aa1b1c0c2b1916aa9c71574a23c15f2a7d51161e2935aa8170dc49c9535b8dbe4d6c93853fd89764bc621a8470a58f12ec21a9298a0cb0e6c832523f883a0f8a831d26f24e13f8e1cd856320c9229e1c088a724e13c960e7875d03a1229e45b880d0751164e96392ab24e109ce3ba82730c9a151c2c988a70dde46c477a83791e4a3f8c58a936d14a13f8e28d89a910b257543e990629e4b1b7c19b851b1e4a2c5455d8a5124e24aac8fe4f258a361b7c38e84d51a520f04692ca0526da2a02453c5471a4a146c453923f1fc63c9428d92f0a6db0b04aa552f187060e6c7e5908b20393c962e38705163e28642e581fd164e19bc2df82d921ca0b04792523f86f24bc2453c51b1a4a1c14326854706f602b4453923f26a70d84803908b1f8148fe28d8b1f1fc6171c2e5923f164d48569d295e1256d34962a383370a364d4c90a83611f820dec6928bd5157629441c0957a9a4b146c19b86df09aa34947f18ac5140a172c2b1957b2c6a2b329a9c51b066e151c1bc950d115a4d4c9b693e586da3f029b6c6df140a294452d86f905ca15e4acd52158dbe2c7c54095d71629164e3ba864d0a8e164c37791b11dea0d7c1bc95550a3648549b682cd05b24f929b6ca132146515c5074885874e22144055215866e555428d86df26da29ec50982e524e20b3490a88ad116e2c4c3f2880d060a0e9c0fb837f0b464ee42e385652b3a196457a536d8a361b7c38e84d5214634a44d48809078227e453b82cd2c4254921e0c3c124e1415642893048b271dd42c9955520a9428e257854d21465752933d2672ba9415628d90550a8e3f8c2e785471fc6171c9b6837b05b20b249f2cfa721163dd29b6c54726da0b649f282cd06da3e1a9f2d2f114294db6382864d0a8e02b44538b1d247f19bc99485bf289e4394b018474a0ab146c2a385d71fc5229e1cb88a69fc73f8ca50908b2afa41522c9d5550b253f8e9b68fe29a4b34a469245938dbe146c2c993e5247e2ada9f2d271116e2034b3a8b1105920e1c1d3836d2c9e293a2c9c7750c9a0cdc2a386df27ca1d1c1af837906f64ff453e859313f14f963ba85470e6e0cdc9fe851b1fc63f041b693e514fa4d4c50153fd89aa1c7428d86df24e234a41e053e58bae4db67f68851084e586a9a9d17b04b6538a1e0c8ab069b1be49fe42738eea0f04139935316b2146c9b68b630dde191c1a68a9328ae2d04aea89a910b10d3628d84d50dbe0e041768d25135218243fd89bd06994db628d84d50dbe15e46928a930736515c5a095d510b22124935953316d1349638f82ed1a494d4eaaa83c0a65319bc2de523f8c56175c38b88b310c2183616495d284e709cc306481b883e0f8a306c3c10c1a146c3ba923f1036094c38f8bd50af218d41e6932928ae2e22994c4ab0856199c447c88f27214ade1c183610ba253c291fc6df157649c43eec8ad0eab425ca78460d8a3621543ba860d0eaa0b643ee481b8dde191c3e947dd87060e6ca2b8a3906c60b0440d47558a361b7c327837b23761c1442a839b28ae48fc5c8460d8a36215421687750dbe183495b82d90eaa2a8450282c106c618f4a2382530706191c377871f0fba4c142e393528fbb33fc56695b50dee19847c08873067222cc3ee870f0b5e0ad23aac51b0dbe0e0417686f90eaa26f60a6814f137948fe21684d5079a4584275854b10961d9c8ef882f0c3e48fa95bc64f0a3618348ddc6ef0fa526f626a86df07020bb437c9271115a22ac423959b0fda58f4276857d0afe0c4c18a80471449183626a851b0e3e1b7c4de8ac504a60f348b0860d09d61534330884b15422b348ef9659260926f628d84d50dbe0e0417686f924e21d5445688ab029a053c423959b0fda58f427685790afa15fc18a89bd144b1dec09591ba90373e4c39e8f7c8fa753c44d487fa8c1b10b426a85790c6a0f34b38860c84e728941e092b70962146c3ba86df05b24ca41b182cd04e6515c2638f830e7a3e7a139c6df0a3648541279601059a0d8c258862f157219bc38083832266206c44288950ffa212c3e9834504e61adc22784eaa65312c431791331036225c2158849146649c4a2b8a00a56f1b7c317851b096210b440dd1332816206a90ac6550b9e1bdcacc51a98dde2e1e32385a895cf158c3b34a2587821dd436f864f0a3628945738caf170e1bbc258851b0c5e44cc4d48896970f12c431791a91166515c5c3842b103546a6317886122670b24b0f4caf8a361b7c9f285d7256e477c35788b30e1d2b9e1e08a250eea0dec65784b10a3618bc36f82c90cb619f4afb8897156e21249384a258962146c3ba837b0c5e1b7c216944510371c7c12982c90cb619f444a83390d5a1c4a3aac4d52c150f063ba86df078228943aa8aeb15ca283428d84d5103629d4b02886910ce218442184eb078a2b9c32d913295cf171c2eb925315cd206e26a851b0dbe1be438988ad108e13b427583c510362b9c37786470b42171cad6481b8df24db23aac3c1144a1dd428d8755162a206ca2b8afb10ab12ac2a688549037146c58a84d50dbe2a0437c95b70e261bbc32389a9116622b442c8881108e424c275854d078a2bec38185a90b4219cc91e85c7242a))))) (q (q (q (ReplayFast.packedGroup 6 0x5844aea85791a662db45a3975716cd103eb8288ad05ca1b7cb6b86f90a8e19343a386c11f8234a41b6959b2eb210e4207575996364f5452b5757ac861dcabaac435097611b2834c5671f7922be457854520d15d4e00887c502a15b9eb7388c2aea30bdc9755187897619b48c3574fab0e476c951486990d215baba6c5c722355d2e8e894baae9321843fe5747866e1dbc7e6574581ce1e3aba1c3371f995b5eb6b96f526915b5e1c096f505da164c37c83612c264844b698bcd0ff62f1c3f8884906265b5cab25741885a21cab9fd11b119a16fab5cc5812d7156ae38e95aaad7b0e64b5e563186f658c2282c7250a095c8e1c5958ea64f1ba499345b58df616d2abec7032af94ff632193fc82df188c0b750e38dd2438a980c637260155fe3b4957ea8d307bca3448af8a8a0de40b4835b0d825c8c457573d808e4952954c6e125515cee03a85f4a7c718dc2e5930127c649aab9cc1310f1d5ca631a9728ada70bb4b699210ae6f1c1cb685735884613223b2c7630eca1aec3078742aa93193caa453298e024ca2b99c4bb09395cc62548472ae5f0dfc438572d83e2089a41dc51b0dbe228441d571bae364a8ab95c6471ffd5a9e2a096a6ae530f349c84163abfe1c942a18162ae4f17842d25725918a20bc9c8525f8b96497c9f19106ae37172cb8d488f8856223a9c8c4ab27215c8e30a8746a83b19542e7941cae434684908571f8caa19e2b8ec08727115c6e9379106ae330f142e39252ae2f146c26a86df2b3620eaa0ed41d220d5c568bb95d490771e4445688451076441a2c9c3610b2545f61098be0937b094c1a248a78c5e45f22c9c9bd05da1be41c0970511561fb418a88ad212e146c36f88a70b260d140968257271126f6b8288ad0a361b7c37c82ed137a5b7ab78c7072de15c4e2a78baeae23153c5f2570fa3b643fab86c36106095bd61b096f4ae17096410f570987720f72b83c6df21095c1628d86df24e15c0e33684a0ae031acc8ee56ff8d524772b7ec4b10c5e19f282cc4ab20b14dbe45688ab0f0241cc9b752eb8cda4baab2ac6392ca913c618084f0a8331584a0c56fb8dc25592b7cd0732ddd2cf625784b116795bbe2a89174a81f5bbc2a9940eaccb19a4b3256f78a9e4772b7ac2ed0df24dea9e7c4b1279d5bce2a8908eade30fec28a56ef8cc6154c3a952518a7214ec35f9250aadf0bb41c7956eaddb185430e869aadd703c4ae456e98cd217021fac5e30e0e19a41fa85bc8b2f19942cb569987ca120a93ec25b24f944eeb4c913aadc717f494545f989aa17e2861c253218559ce33487070bc216f2ab8c671279259ca436d57110da497ab39c7072ce55afe00d96e2ad6b191434d50c3a1860d12b54c6692d6917e6b5f85f90bfe4f869f090fe82c75aa40b155fb8cde1c04afd56e78fce0c12b72c3590c3e5432b71c06502195b8612290daa543193495056dfa27e135429786072b354b3e2bc92cf25455b761fb83c2ab631aecad856658c7e1784b3256dba47a57d2999d33311855b662908510adaf171cb6ac7072cd94a1e2d0952f250d5b4e10987fb0fe20c4ab32d6650b815b4632086ef2a795b3e08f8850ad6b18fcb5a56cd884a1322aa7c6572a9d5b2e12996b2a837155ca0d56c9a3420d123b0c3790ec15b1e1bc95a6ad8b10e42a0840eabdf10acaf7525f8dbe497ab61c15f2d0d5b0611e8224a87705c42ac943aad7f1c6445088a3119e230c9b756bd8aba50f2b5dc6f52305589e37785a92c4e5652972c71d0e96234497288cead73160c2f58da8acbb1c24b2e48a58ed222929bdc3910cca094c9bd56b79146216429446a3a83e187435156b58bc21a6ab59c6670856452ab29c42f2ca55ac684f817921395abe30f8296a85f150ca1745998cca1662b56c63f0b415aae3228294a6df4dbc87f416782ce111429f56a98c3e45e22dac65d0b69232e1b5824f0c76232a9f6c3c527d9528e28794a30a295a9e21c86a2ab0b150cac2554786d2551ab52c7052cf956be10195a92b5d5a8e17796a182d249a2b4fc70b09b6049c2ac850eac530bc4b14569d8e7a3ef2b4dc15f2d1d42561c290948b471bbc2d156998c3a5a1ab4bc1712d1d5a5638186d6ad2753ac3e85691887e156c29d568f8ab241b2b46c6f511755a2e01f803b1ca95a2620e849c8a6f14dc0c2853eacfb1d8cb3e8766ad0f136c2ab853ead0b05a484e568389ce2342b40d171281559fe160939aa83f1c0ca0f567d8cd61dd2b3dd08b1f8d59e618a810f0a1d59de1fd87070ce249fab39c3fb24fd59c61c5960aa0ff197483f553d8cd254f2b2cc64f226e1a4c2d148898af619841098888a27344e484956438bc24c12a9ec5e12a7a1682b1ac85d212558ce733905709d240dab18c64d0a8e1d1cb15c6c127a958867e6873d1f95587e2a98f1aa5cb228c89f92e4ac3719b425d869caadf17f4ab7561586f245b288ec6312239582e332911eac0b1c248f556018cae18b494553e1a7c222f2afec7732af522ee1b688baa6630db4abb82c12661503e2669124a6fb0e1437a871b05ce0d849be84e70ff62344a07537d8c124df297dd2fb0ff5074e0eb81d3012a02e2aa3d547113d57de8048ffb09d23972af2c63b06e24a2aaf0c42128ed575e35f8514aba7143c28684dd07f956de0ce94a503a156b611c82d6ab5715ec217962aab3b06446ae55998aba) (ReplayFast.packedGroup 6 0x4c14a0c96cf2de116d602480470b69429e1fb8514900b20141d45089a22e22e2810c38926dd3c0633185530e953a4e5dc8bc90b962f025e1d4c917852cb64628861258120462e785c917f9177640885dc96575aec25890a89653424ca019326914f0b244534b278c721abc352924523b92c7689093110e9e217435796f690c72194431913f20e65bdc357874e962744a48994b07884a4e9a574c6e10e2110c621884332ea529fe257911c9273057c9a3465387365a921d6c39b2a2502d61d68b2b0ca602d459646538ac624e205acb29016a194c2a886f50e96233c89f8a7f24362c4a53fc3ad214a2caa1d6c3ad1651285e2ac942e875b0eb459680b50aa2194c37a86db0e9623444249085160d0eb650b8ae9016a0eb43358b291fc629fc37c94e3162615349328b0695f31be446188bd0fe221248bb9271224a145c35b9678942f285c59683ad0cd62ca47f192cb2c8e29fa50bc0b50ca6154459486f5252a4b2a49cc70328c60eb205acaf9016a24dc589421785ca1bb445040b5960e135405a8a7f15f215843298939086a085c5968703075a518c25d864316562ca428d970526b622b41e2878108e241c40568a16842f29fc3a483890a9e085c595839d0a8e408249ccb0715d202d453f8af90ac2194c49c8b2d075a2ca4b8288490e06518c461927b165524e637e87e18a9e44e205acaf90ca6515c59680b506fe1f845748b07126e2c4c2a7925b0ea124de0af909c8fc32be4a2b8b2d016a0dfc093830d0ac2194c3f0909f1626153c3a888cf227e2c1c26a852b1d2614a407684332c9a045a3f0caf9160e55c4a2b8b2d016a0dfc32982170a862c4a10bc54f0ea21cac46740b5824e158449b8939016a1f848b183f705e60bc458e40b5824e1c2c2b08937127202d411d8217222a1b54179851507ee2c7601680b702b6076205ad457165a049c38585610ca6451c11082f103d607c459390fb0a1a145458986bf09a62c1c05a81db1652153c85340b58e16049c178832d028e145c5899457165a158449b893903ae02d403f918b083e169c5948b1d0a9e45848448f0115d255c62a38b2a964f1c2c093832d127224dca2b8b2d0ac20fc4ab881d7016a01fc0a38b290a1e1bd436688bb2ce2126c50b88d30c9e1914325886116562c9cac68b1caae31c2c093832d028655c2419c14500fe1064351c423093d121e8399670875b1c0c2b183ad29e62be459386a315d2131c317842b0ac61c0ca798af9095e1d9c30e86532266224c24396c31625121e419871d0a9a40646c38487055a452a351c6a30c5618c43168b1d142e46c459546a38ac61c0ca798af92c561a8c595562b895e5a9c5899133112a44fc90dd5d5160d1a8e2b1870329e62be4ba888bd22ee2c1caea8b130a861a8a1d6c5630ca60e6c53f83ad038259645748b2705922c9c594820f0eb61dd4b15921b0cfe19f42eb8631163a46c450b521b895212bc90d8af8acb32c9c1649658ac5758ac44b43ad964e0b241cd837f0ac61c8c32989371272083c3ad96df15d20eb4595862d2b9a2c4cb8b9757118a230c3ef8861108644cc25484af15f2128c24e80b1016e071c0da8efd0496093450b86510936160436986d1198644bc58e851702021b8c583810309aa13b2babc62d2ea303ec58357178c5a10a421a8af90a9a12bc33e8895227e1e0429486a921fd573621c9686875b2c9c1648a7f2d4e2ca458983ad115a57321d6c847160e1b7c26a851b2e0a13b445b8103101a0eb41d381db06be151c0cf56df964e0b241cd8a7f0ca6596631784b10cfa225c42495cd1651194e329865b164d194e32985f70cca2cb42b187031fc6518c5948a7f16561b6c87f9647918658ae42495cdae0a2c1aab8c1e300fd555e9828a76a6371a7435086410edd4abe0f8821ea2fb0fecada508f883e00fc02580d521f13ffe0f3878a9e073eac72684e91f3134de7818f0f09d238fa699c6e10fce21249a095cd2df5346e1d18fcc89e313f424f44e78ede1a6a207c4d509d50f0620783c12dae139c2e3835f0dbe0de41bd8a1f09e24d043f588b72e0913c60fb81fd22362c92273c35f0dbe5b5cab288b7101a0de41bd9393143d103e3b783c106be0c3419b840f0e3234ccb2388c31171103e3b783c106be0c3419b96d716720dd453982e50df234dc69984e710124e4a1e0c6df061a0cdcb6b840f0ede34dc7e38d330a365c141e088b506de134c26a8783167227cc4fb8bed255e05a45bc909d2bd22ea42a5908e881f0c3419b840f26361dccb8288ad1166477c28d82e52dae1be42788ef50a8a346c58d88552c222c04b218b2c9a375b5c1868337081e4c6c3b986f905ca5c1445688b323be13c468d836d0c821bbc7ff858111561fb428d84490e421b7c8be84d510aa5844b6f935b02960f149e492532b2a555c12d926913ae5d445cf517d9dea15143778a572cb20c3491e83872cca45f48fd4d1b9dea151437786412e0a22dc40688ad0fca0b9436f86f91a36345c9a0971703ee2c6cb2c939314ad13c6423851b08921b7cab883cd09e23eec40d8fbeaae32c944e189c7115e2f6428d86df10aa5844b6f8b9717ea052cab844f1879a13c4993531bae0a22b417286df2dae1be47f78fc71a660db4acd854514ae2c6cb15931a881f0c3419b82e50dbe5b5c37c9705115a44fc2078af112d225b44578b5f2b36)) (q (ReplayFast.packedGroup 6 0x48c4b78473f8dfa0e248fd45dd93be2cbc2ee873e98070b04a74473f8e7e300c6094c0f8dee497a601c9e713ca22ba39fd6850e36152c2a891650c4e595c21481710a7a5a5c26d8977174625e45a08c0f2bd21cfca1d83770e0e0dfc51c87f90c7a22225e4c04d00a2145245fc97912ee00b22eecb2f13be152c5e485dd072a2b642a589e702e2279445f86e7268e5a845364bc9965e05c42a58c03287e50f484e8bc898072cbc1ca81711822233c3c081710a961544b42897912ee57a41af8c02982315448af8c0fa13a2a82601c1710aa222e484e8b7e97c7495c0594bc98aa225da597c9df1666154449b8afa93bf277c1cc8b2f214a2cc25b7d69d1fb52cbe4ef8399126e2bec1cd8a810a96511c1bf8aeb14d218e430a862705ca0dbc37393470e5a286446288c3119220bc3f3880d21220c141d3809d2cb529a60af912c8e7f57a445f873f2cc5277e2a584db0e0649124edc1712a7e1b2436a94388bbb2ccc4f389e5287914ee1d283a31fe911a60289336857314ec597846917c6277c4ed88af179217741bf8b6f14d214ec597846917c6277c4ed82b88bbb14ec597846917c617741cc8c110aa2300a5e4cbc90a762cbc2348be313be276c1c596bd18212f265b78a690a762cbc2348be313be276c5e4854b115e0ae660783732d7a0ae25e4c53b165e11a45f189df13b650f25d0c169210d2dbe29d8b2f08d22f8cb51853b165e11a45f189df13b622bc60787750a762cbc1ba976e8a7714ec23490a517c514ee5e48c0f17421b9429d8c1108d22f8c26d942f16de18e494a4ba188d215645f1453b84f61dd429d814b08d22f8c2ab854520d92b56b43861d283d14ee2ee827b08d22f8c2b18ad5174210fc29d85450ee92b5656a846917c611e4ae684c695ab11a45f18ad509b6496c19b8ea295ab11a45f18ad5180742745d04ad588d22f8c255853d16dd1776234815f17c509ee2348be30aba09ec94d8ad518064b7ca78838d04261fec3f891fa88d34b442348c110a9e17742a38bc916de424c72dc85d11aa42da2eec46925a2177453489d98ee655222eec5dd165e11a4608854f13b22fde1c292fc93bb3fdc72d84e9200d27662ee8b2f08d2304446790970d070e141b345dd88d230442a792d113ba27641bc8ef517ee09343758bc90bba57f45b744698d062cbc234964f14d111a623492d10d062cbc13282d906f20b041b685631f111e1ea7887872aed1a0e234900316de1a0c56a856307060e6ca2b8ba1098e12ac80c500388d24b442a383610ac6402c1bd92c314d11a0e23492d10d06151c2b1830d11470cdc7f54683979211a49688b6f2126217c8d38b6f0d062e8426384ab23fa29a41bd856306c2400a341c30d0abe47f4534837b066e0d847e144698a9a2e8433994572a1a2b5459784692cfe29a2234c54d174219cca868b2f28ae2b542a592d10e3a0dec5e484d505da53c41b086ed066e345caa587fb11460af43f392df2e1a11a434152d1a5a2153c2a68c112b1a2e82968d77314d2303c1b7977125a222f4859964f29e22cbabb9cc0f04ca0dcc3ba97712ee61d8e2b183990e061d8abb9c77506fa158c807577198220e2c15ccc1125fa445c96842b38572181415947f78cca1fda99cc64f06ee096c99c8746aedf0cdc1b78fc688d307dc23452d1a5a21cbab2fc09d2cbd168e2f085a2acc71c94b31853eaedb12b4a8952518a8a4942bb5c6ff2da54a4e26a92928883110405b84a6acf302a423a46b58e3e1cb446288bd0d6a59e28a4c5790c664524909460da9e25d24306576986c24dea9bcc5830b0217c29add35b11791fde3fb97690d564de2bb4d11f0d4a1fdabb3c62d0e595d9631a86e30e595a9642e88d510be469cb5256e384860812a9dc2f504be0d72444c24d05822222962c73b258a19ea158c42f2a750aae15882aaa54f4a9c29655438cea1dcaa42c6b70d5e1aa41b283850a8317f4b7195430e59046e21c8541023512f625e94848d0719c42c18707260a5a9c1fd92e70d9a17142538425047a59dc06b81f10d0618a49de86490be9223e2bc888eae6710d4b995267a4ce5c12bb1c6f70df22b42ae1c66b1fc550e6ae1876686a70d4ca1c527f8cd249fab65c71f2d955c6e37b971aaec3438c8ef88b30a36441c357924eaebf07b4131575da89e5d6e236819908e1476e8ed90e2aeb32ce42c98ade91635a7c87d841911615d5e54e96f515e95d462a88af4a6e31bd49b888c2a3b7476c93d57178cda1272948caff2dea2a92780d17725211336aea84cd1e015b7e31b90b0ad870fdc24e56bb91a259c2435c38910d55a9e2b09114ad4b0e149a75681a22e1d42988d07910ba4c429a7c7510e9e18149a7567984a6594ab2cd2a31186210c462882f09aa0f3495a93a30ace13aab26d2591e35223e1e68635111d591e26a83cd09dd223e255888e8bbb10b426a8635079a1c6c2bc8b292126458442d885923be20bc439884321c6116422a865d09de08cc20880c9026617728f2c62b079a10b484984b123c958ae32b8750ab1b1dd4921557189aa5092a89cb132491532687191db0e594e9e2e4971ea18315948605245a48a1d9a9afc74d117a22e29add07322bd4d1eb409296a52b0e44932c36526bd496eacc855d2b8549160af95c2a437230c42486f70db21c428b1c3650e5d44a631680faa23b4c1434892e6a22b) (q (ReplayFast.packedGroup 6 0x7f45ff54af8b0207f45df851b1b2a422c698549f9b2a4a84aad975a8aef05bc27386110d7a1d042a38576a7cf109c1ee457789ce184435e87410a8a15da9b5c6e92ec115de2c2858107c2184427386bd0e86317c2c18379269235d42bb8bbf17a22f1c8838a4c8aef160c2bb83cd16ee28bc5b691078dee4f9a2bbc5770b02160c5fa8bff17b22c9437b871d09aa0b9c9b59106a9271864308869b0d3e321669a824925850f76123937882df139c1ee884102de547c64286972926527c0939380a93f464c0a39480a927547c62f8c810c461b4c2c08583030606640ca835b299e422cae6946d06da522a642c6110d7a1d0c0cc874082df139c62f83dd02de21046428697236e34d2642c4e70b02161464283e10c4218448b74c858c421604308858308e23214b358b66990b139c62f83dd02de321416b546d94c20d8c5924c8587ba0914a494c818b02161ca4f43dd8b8e139c42086190c221a6c1ee8c8128da160c64284e6a8db1cf42c18c5f291616042c285472cd659e41f083cd1a0e30c41358d3e9903184427386190b8e210434e869b07ba32042c18c8598be522c2c08587041207f466e4c818b02160c2c2873d08ce59ac0c7967907c20f346838cb90bab0e9469f43dd89ce21042e386110c321a6c62f86230da616045308bff0baa0f74640873d03060d6c592818f06c653545df908b0a36352a640c58109ce184462f8a610d7a1d1c1bc89c5a6da2c922eac58109ce317c2e9c58704110f7630c86110b8e2104273869b18be160453083dd199a308c1358cd30e7a33721eecc5f0b0229841ee8c2704ce30b439e8c3887bb09a4136953f1a0105be2738c5f10820c3430c85810c22160c2c3858500ee01d405d82050be2571c0b7869d01ba131407083dd295e51b44e28bf514c22ffcbbb85d30baa077487487b9022a049c60e8c8504d23202a36c5810b0a01dc1ee858718be01d4102889928d905be03b85830b0201d42f8858709ce317c10288410c32188430880db01c61a640b7948b28ee510cb3594c90e7a5dfc2c78c3104da34fabbfccd91846114c66a416f8b020af4035816f2a962c92ae3c0770b06160403a85f109ce317c42097832efe2984bc086190c22571abc1c0770b06160403a85f109ce317c42086190c2229c4bc195c78d3a571c688578380ee160c2c080750be25e02bbfc0770b06160403a85f12efe5e0606f80e3198a01dc2c1858100ea17c4a8594a6aeff1b7403b85830b0201d42f884e718be210430c86110d3a344426295c7145e5d84526569d995a099c65a55c78b02161c03a80dd040a571a273c76f2d3a139c6d4569da9325a72bbec36116715dee06d8283236d5de66168d3f08a6351aa3dd47b18f55dde6108cad04d232a2bbac42726f15dce11e8220aee30d741be576f9a1e33741348c38ae97099416b56bd8b06161ca3256a3a552230a273c4e72d3b1dbc69a566bacd62ddab2bc37323e9522e53885cb14cd139e2e386111082186427396570ede522c42085c70c22186434c969d06de356ab4ed4cd19c6163c6ba9697883a51daa45c8410b8e184430c876f0d3209142c085830b0e2fd4a458d810b5e088467d548b8b02271c4e180e3048a105c8da90f9291559e65e385cb17a1596e9cb835aacaf16042c18c01181a172c60a53818b06161ca329380a923524465455fd830e05cc91655cda96232d2ae0d5c11801571e6708269187956f631086112cf146662c385852331564eb87859090831dcc420553f8e7a343aa8fc6110d7a06340c78746a9b301c403486c50da21b4c36586bd031605e491b48418b02160c2f5884129b236a2689cce31a2609a461f54fb8d8a1b4436986cb0d7a06c40d59236a9b3160ca6c5199a8b24662a6cd4d90bae172460554d98b02160cade8bfea9ab536465854cd8b02161c13f949f847e0812a13d49f1b394cde66294cd1959210699b8b3310821dc42c08bfb0b0e317c536820906da07f41bc8cd2908316042c18840a66f16042c19337108317ac4205337a66e1dc42c08bfb0b0e317c5368209199f07f466748418b022fec2c18841180d4cdea139336a99333742c78d6ea87318842c086110b0a1074a17c47307c11ebe65c8c31193e0314098974a801b18cc09880c50f1a43a484687990f5e532404f800d2ac1509e2c08bfb0b06301c15c85cb284e317c8ca53378b022fec2c18c07266e17ac15c85cb0b022fec3118611292e33840fe8a6d052a06646ce54278eda5ae299bd3370b022fec2c18c070572172c2f58d56a66f0d8c1b28a6d18be304a07bc0f729a9210615c85cb1b5116ce37b86dd0b9621042d953338ce20feca9a52dfaa164b4621184cea58710949bc525f8c2e187c34d49dfa26a277a8d9c4232365495e31d94eca48b3c54826856b20bd489678a90570ada413290bc2c91f61464630794faa26b01b49128395226a08ec19f4421884203e2243c487115542ae37a854f0dbe146c780942693bf48941ca913504761c2c1779217024e0574a50889906ba277caa282610172073a850d3330e59421eb1490aaa083183ca8f500b9c56120481d5007a09e410423e8e34a00719cc21a84a69d4719b4028804b086a46426efc6f72141370e33787012ca1122e336861509161a62608c41908461272597cdc31bbe374c18d823b043d277e0938561072a564ca9d82612b8e) (ReplayFast.packedGroup 6 0x2c46be955b28ee536422481b3270a35c28fac621031e06340c38d4f18ea35d494c85810b0e08246c4c30119b935f631085810c221614a174d758b0216141f04d71986e30d42b38c3a9adf1604a274d6d8d8a1b442c190e70a29327e6c4847d1af931b637186332b25313e23f84811aed2f869c7809e8bab1754636803b189e327c6b58be101de35bc0bf8195039248b26b5c6c50da2359602680510a2134fe07681129973019c0349378993f313c27d8be09917157c3b74be1991635bc2ea8c6d02fe062c64f8be1197130c602592e097c303b42ea8c6d032e065469f8c3101062f84a5d87950f7e0d840a84d5f8d2e4e72697c0ef225d347e0e4851099ab1a442f54c4f9ade33542ea8c6d1a0e35c42ea8c6d1ada15a462740f1809603c2683c141295933566b58d710baa31b42b58c4f831632e25f0c26504da09ac66a8c811a0d1ebe04180c7013d175668f87af189e32e45f08d6f1a0e06142ea4ced8102027a665c29506f9313ea668be08f5f2f842c085870f5e30c49a68181272d1ebe5f0949719aa0c0469f87af018a05dc65c47af97c247d43cb87af013e020462781c31ae2464c0a381431ada15a465c47af8f5e09946654be1a3ea1e5c64f8be1186234bc6768d069a5f031c9a194b899db33b465c8143232533b664f8be118621ebc8fa8797297609949a18d071997091407182e10d2e35d25f0cbe11aca0c04a3c4be1a92e33541808d3f17c25dec6834be197c2313c15282a919da357c18d944a97c332e401c87af02061b4436985870b0a012c046802d020204ec0e48d710ad252b46b647af82061b4436985870b0a4b0c6768d2f1a0e535c65c83a31abe0a94627804b2bfa1ebc01c808d17c200b23d7d5fd29ae4b0c6768d2f1a0e08b40238ccb006630c49a187aeabfb34bc68392c319da535c65c83a31abe0a940e08c4ea9af34bc68391f529ae1e5cafe8c31031e35baafed3432972327ca66c1791add4d0e2c0858704ca09a49a18cd49a5f47d4a6b87972bfa313ca668c31010234bc65c809f04ca3204b2b4d2fabfa313ca668c31010247d49618ced29ae011c6658d6b0f2e00cc0988d2f19aa0054115878d0f4612ac05954cd848a036ca66828305ad53362c38581299957f6a4b8cd52cb657f43108611050606642368318acb700cc9618ced292e33541158ccb008e595c1808d3f2cb609943d781851add596e06a91b6acaf3354afe81911add57f61808d3ea9af35ac2c08587019e03240668d07186232e40c694cda69a4e5e69f830119a94b0e11d914699970ffc66551f58f6a47d4961944a999716042c18ccaa3eb47d419b4ccbaa06332a8facced23ea0c749cb8d5f0d8a1864a4fc767071605ba20dc41b084e142aa3cd49719a94e5e18e8d5f055e072462751f5861a1ed48fa52c386420c348fad4c7191544ae023822f0f1119ee02680ef035e19ea883c3ff07ba332a6b2c18d1a7d34be6408265013d34760ad912e999f535c68c467b807657f2293c23d25850a9e2e585c9057105be0b78387054d05be0b7891d123e0a9c1bf86230da64ecc9cb835c854f527c69a816f0b060a9c5698581159634742e3867b06be333c56f8633242623144308d2f057a1a4c2938ad89a5f188c308816f0b020a9c5658ccf15be34742e3867b06be484c46291df2b0e07dc6978295293e06646954d2f82de16041538acb199e2b7c68e85c70cf60d7c90988c523be4c045054ccf9a3a317c153816f1416171c2c18ad30b022b2c8838adc8cf734740b782a7123e16045658587199e2b7c62f8a0b2dc619ec8fa4ccf8b8e05bc2c18ad30b022b2c371974f03ee333c15e869315b219548954d1d82de160c1538ad30b022b2c68e85cb15b9174e2c085d29a3b527c6984cfd9aca32da667c16f0b022b2c31186110526595c50542238b06161c11c822281e300ec2c38585012a03c40164be1838e040233dc67b18be0db41b088f909ce287a33dc36f13e60d842738b388a4f195433d42a782de0a9c1ce949f1a390a9e31186d3054e149c1ad94cd2cb6084c2c1858117ea1b4ca4f9269199e299a293c5830b0e05bc113949f19ce05bc2c19479042627549cb42a782de160cb2d9479042627549cb949f19fa1b4c311835b06be0d742c1858104262fd4a4f86c50da21af415382a5053a0b045338c5f181a1c6464b8c49039a34bcb31852717c1596e2c1858702de089ca4f8ce68a4f149c8a455cdaeb22f4aae3d5c71aed54fea9f8cbaa6bb4d7420984111b054d769ae8d94a8e316042c29470ab8f362c2d78cf2aa7f32ac2d78cc4a95f11241f04cfb99f636a2a25c5830b0e512a6c0cc31186e13a460d4cfb99f616bc6c0549f82de0cdaa48cb0f156a5b5c5e85479923e084c4eb4ce1a8f23182420cda91aea163c6714577a9223312273c6230da6596a0b7c8410aee524c2bb816f19c2139ca36c42710a201e49bc44e78b0a05bc2bb8ce10b022104348954109ce317c2c396e30c461b4ca4f873d0a8e52bc0c5817f2b9a0d6ca3695c72cd60654a9f566b949a0d8c58755c7945e0d8c578553f8dd20f34bb0977f1a0e099c53854afa932533aa4fd4991a55338668884e70582317c2c08a7114c2293436e9761145e151c6ce457782de139c62f88410c42160430886bd190215dc349869719c229c45308a4d0dba5d8428d949f145d33866708581295e)))) (q (q (ReplayFast.packedGroup 6 0x315c3e5c0390b0e161461847bb934e1eec36286d10f9614423ddc9a70f7602f406481df197a314c36286d1036e143a4d3c7bb018e02f406481df0d8a1b4c4d38cbd18a6342c0a296bd146a09140da8333067928d63dd80c91a46269e3dd80c7017a30644d38c47191a1b1436881b70a29269e3dd80bd0176306451a8c8d18e2316c21180510b0616141fe84f718b231240a280bb013618642c0824521f200f4b588c450b1e269c19a854f1fc605ba51ad6bd183a28d46244c1d848a0b7c34b8c5d048a531495e4c1988461eec06380bd03be02ec6218cad183212542678697198d306664686c50da214523ddcca51866077c61087bb09ee06dc60c80c3186a1f2e20b94888f7732946198051183a077c61080bb01361b1430c86210da2160c2c385850a1e328420c8c1b07fa226c3dd87cb1956306425180c1184e31c461e8cbb29f65194037803d184a308cba5950e9977026c1e286210c22076461f869702f211d4a7a4cab83be30843628619036a527c6174ca58d8a1b441f28ca50a961452652c1df184230ec65281b7183132966508c3903be30840608c27183606446168301296e308a650c1df1842062c61c4c9fa312226a646c49318e7160c2c290ec98e310948a74c37832a04022eac5810b0633521f0c5810b0e08a4118820719b908160628093264a549a07bc40321d103c620390e881371754aad85d52bc2160c2c380f10452026c6ca822f044233d2054c5810b0e33e49a68c72813703c4697822f0baa02a4a38809b01ee15b467940f781e208a48a340f18baa1604a278cbb1a3a327c07b8c370136175405494711b0603349ae8c8d01e21124a3b8205194a52fca9342058baa02a4a38935d01ee347461b8cbb193e323407884490136360c06685810b0e01f40bf8c630f121e5c0528265040a336c1368185296103de04d81df013632ec2ea80a928e24d746558c8d1a5e04d42c0858518e200cc3c4879707c2175405494711956026c2b68135007e1b14368844908d630d4650801518a6012c07b4c71813615b465d85d5015251c49ae8cab191a04d42c0858529560f846388c9f186a1124079c0f30f11327e01a8031193d323662792c3191934be04d85d5015251c4a534d1d8baa02a42c08585295533be074878e98e331c40bf8ca29977349c04d85d5015251c42b68d2281ef03dc2884cab9ade1752650c09b0baa02a4a3880c529a235dc04180310b0216149da87991975327e6119497185132560268d2e81531754b4b80a8992304d40968c90989f01240238cee81e335d42ea40a9a8fe026e2ea80f1013602a4a3b8c4f030e50e2647c6970ee9313e01f9477172a50e251bc73d0ee902a607885d5013605e40c7818b009600fc31185870b0a28dc01681af036e48846b6409b81e202a42ea803f0c42188c62b8179031e51dc04d806929b2048c89740f1815217542c0858518865504b4b8cc5189e32a41198035197a1044647955b197e328465680cf01e2546c64f40f181e232543cc8cc10b021614a5583e11842112404194e4994332f42c085851942032461094ab198132866278ca92d7a32ac647955b197e03c46628cbd082208cc01a804b007e161c2c28ca11842023401680e501de31fc097973d061a32c409f95da994332ac0238c95198a32f42088ca9046600d42c08585010632843c4879719770cec1f04ca1aab632fc0978c9fa1d631fa647ccc5197a10446308c9f184203246478ca1026632c48478cbe9943313c65496bd1956011c6628233006a00fc2c085850f121e5c6508c95295e549a650d6bd1956012c2c38585012a03dc0168c7f01ca5cf418781c1196d323e65e8c9f184203246308cc50822313c6548233006a012c01f86190c46184499b869d2eee0a544788c8f01ee31fc09585810b0a52bc8464c8f91e230846308c9529721e643c68133191d327e02585850b0e00fc046802d0da21b4c09187790201323eaad8cbe989f525c6584b9d8492436a5cac5870b0a012c046802d0da21b4c0d781a9020128de02586d10da61de40d78100946b1b1436881b707bb06bc28a436b8c32160430885830bd60f7434f40a98baa0dac51a85d528ee10742c1847921ce313c64f85850b0201a41f080b10baa358c01f86c50da21b4c36586bd0ef206cc91b8101015244ba51ac58308f2439c65d847d25c10dae2ea8581191e0daca278cba86d71754b4b836a8ef3056468e436b8baa16042c295411aee02c430c86210c461b4c2c085831ade12846bf8d711aea11240ba80ad031a547c6508d4306b628d43bc8b9d016a0dac51b4a35972a28d41b58af68ef3104406185c90ef212da6b8cd711ae935de2c0944f1aed323e2ea929925c25a5c6478d63830e062c6be4c8fabc25a5c6c5840707ca31c48fa8d631a46050c9c780df191e0abc6794c8f807e4334111841f061a0c846c18c8f27521ed43cb9378a71f358c1548d0aa3eb31c43108619016212842c18587271e5194ae3858312ea00fc8fa94faa71f00cc6c580430162342ca5982352ab6360c099878d0f324de62c0858507c23614224846b002a30d29a1c12b2e89453e2c08583229d4b86b4b8cbca29f1a548a752c38642512a94cc5d508064a6466095e10952030c2c0858528ee0f84224846b18420204050879d104e12dc33a93ad266d4a662ea84a90b0216148fa83e11ae3) (q (ReplayFast.packedGroup 6 0x240a13dc903184a005c0378071043e09ec380960f0bea158ca31427b86f201bc4818c250e5201c42f8827b0c821da4335869b057a552c62e894111fe02d446cc5cb240109ee1bc806f00da0cfc48188d911be24ec13d89110b26264a46fc071184a01bc2f8892511be3fca492d5551281237e46f8cd491b301bc1bc806d067e01c439e852111b25a2caaa899292431bac97a4903834630944e1890311f224940fe8920924b068c48188f9184a270c1bc8787129924860d1890311f20b048f6803d06da3c7a481c1a3120605bc0358039007a01bc327837b2bfe580c15e82df0d0e434caa5894c9207068c61289c300da00f4037833f090e3cbc7e381fd06f623e2474d72921ee575246fc5d70b962722465c6410cd61a6a1c9c63718890d3e217910d2ba9068e46f839303460e4c46f806b00de0d3c16f88cb007a44dcb4688ee8727237c035806f069e0b7c4658c25072600f4b91955518ba44dcb4688e891bf01bc1a78071119630942fa82b9137e0e2c46f89cb120658ac982855112f5240e4658c25137e01ac037834f05be00f446987d711c6250489b957711e5238e3aa88ce91bf18ac1c58665232e449c8a941a38dea232c612834f007600e44dd893b0af21b741c882e711ba582c1af88cf212e43644c9814b2b36068c2a289ac91970e4c1a789e10592232c46f806d00de0cfc7bd48df869e01ac03782de91970d3c3a4876c890f00ec01e8f2f060239621a7c48704ca47b4160838b049a19941c9871b007a0db4b4688cb0df627a43908c250c8226fc4e586370f0e07f42c18669188a250478f8f2108520d3c31448cb890e5a341c9967111a61f5cabb89e9184a26fa243c6650726232c46f86411206238caff94bd057a092c12d894118ba121c37a85c70b960e2cb3880b511a61f7cb6a82b491c723cc37a967111a2212483d851b11c5240e48188f3121f0b9c37a97689207232caff82bd2a95237e47a95ff0c8a0af4a5e825b2a96251a465c393119623d44f4864506be0e4c01c803d0dea237c4a3825b052a0e2cb3882bd20e9237e37a835f11bb0b9c9bd48cb86f6232a46cc06f00da0cfc01d803f1caa24aa243c3931282317437a86dd090e1c42465c8f307160d7c37a9671119e425c44f837911b9113e01e803f2c710e4e22791350725113e46f890f089e18b446588d9252a237246cc8df121e113c316865712aa24ac46c835f120610e421a89311b122492481c44f11be243c32b88d906be5d9c46288610c5a194401c803f08e212a489948d98ca218b401c803d007e0a44b0182bd08e212a498991009197237c487844f0c5a195c01e803f11960b0c8389567118a24d443086492b2216921c9c8d9089e18b41c9895511fd0e4e46f890f0725236646f890f089e19d4473890307262362487c6d90dca1b8c6b689889207113c161824d11be18b432b8039007e0e4c1c5929706e24e1caf29155118a12a4379890f08ee585a1c9c44f0726553a473c06b007200f4037865104b60b7c14a47f787221fda46fc44f0c5a195c48188e711be255449048df889e18b432b84b11206239c46f844f0c5a24ac4aac39127dd240e316803d007e234c46788610f0244a44aa84b12492348c33c86d918b1239e227915f13be18b448189071ae2237e3729512889f3b0c473803d007e3654227863f0b4a25844cc88e30b52171c4c6921b20e1113e6ca88e711c6239c373898906e2093433288df0e36484c8a488c523be47fc2278bda9b2b237c31c838b0dce49941b786e70cca0e2c46f863925161bd46bb894091bf239c6ca8ec30716237c01e803f1d8e18cc37389890b4a25844cc85c7131a1bd49f591529d8f1b9c76392a52c153b1e37a89988fef094c3fb4d9591ce19941b982c129d23652761c8e7132536563738907119644d44954d898dca154cb264d0b8c7e2582473c8e70dca36241c589150dea582c46888cf10921e049518d0a9b1344d41c58d8912821994129836526bd36261b786f51b070e2c844960a9afb0dbc45c4d778c8a47ba6b1c39125fd258601e803f2e4d239e473915f119e1e0493d86fd007e41c46b189612b0a23ca6bac2130e7d237e321864511bd358e46888490dca4212473cd630dfa1b941c48d771aea19941b795e529d2239c15e83752bfd35d61c486fd0dca35d26bbc6fd0dca24c46bac2e50bf1358e3728d629ae312c44814d6f91ea30944744d6d807a00fc32485a89ac71bf41b2956e9a8701149a14d2fa24e50ca691c6e32491347631f85a49a1700f401f890d122218fc2d285c70e2133d6022925499e707f4ba74cdb8d5e460a66ac5cf136d32366468474997b15e48e44cbb8c5a1cc2655c63924c1329676183011db532867638f12991b10d42674c618e064dd262ec935184a251a62dc90d184a246262cc5c70b4e2622624c91d078227b2622c57922961f449134c3da4de1c5a619c6e9249d30c61c29152984b1bbcb95480190020d9a611c04f009a1b543638332983b1054b844c198c6a500251acd0f0182315a4d3c6f50dca4dbc38847cb891e31ca3ddc7bb03be1f2c0c3819519811f2e3dd81df0f9605d40c18cc08f971eec0ef86d10da616042c381010f96269c6308c43018232b49a68ca9146a06641808cb4946b077c66049a78da21b4c08087bb0b02161c0c7818d134e0304687934d18ea36246a749a7831e) (ReplayFast.packedGroup 6 0x3bd2483c06500a2013403486bb0d7e5b6247cc60f0c2a128247ad0932806438a477c54d02a5239e2f2920c8ba309ac3d745a780122c1a079c03101e516463d288210166003c1f344cb876610041e944ad828243f2243c70b024e1442242c07700ea17ca1e7c32925f20cb21cbc6f50df62f721b9c6db0dca2ec2181c4231abd0b6e0629526858721243f886f92df60c4c2e395fa85430aa41528f5a853f383470182a31c450a763c38bbe84f70d8c2e88366840f346c77341a388160f3a038c035265901be3ff91a710ba2324297806d8bf61cc2035c64f007f0a4414b81ed040d00f66fc8ec9054a3b2a01cc009009a4762017c6e524b256e2009c03708a6102493c400980d601bc00482df002609ec036848712b600e447782c1005d00e6035806f00120b7c2c88039007a00fc0388651052a189c267847080772cb49d540138b22004c00489770cb609ec4bf863927560b244628861096219f2009c29d0c7a0934150842b0346002413d8013095a278438c837320e22314464962d101a27249dc801786fe4afa009c06b001201bc14f82db00e2164422484cb002602e401c803b0586121413480171b5d00ee31e824d00d60024037829f05b6199c21580710b221124265827b007600f46868e491e4634241818301067257bc44a88c50cfa1cb44f042a180d60024037829f05b612ac14e82c105410a7614f800904f623bc14e88f4854301ac03880090b22112426581a304f63e7c2ae8548802f00e400b8dc905520a94597429f8956002413d82a113c218e437387190cce01ac03885910892132c0d18013017201b403785a718a2492470a88c5117a5954b6582df066a24ec7058397053e38822d3c2a1001209ec4f086390dce1c6403580710b22112426585a705520ab447396b3117a4922473c00900d601bc16f8d088b4f002413d89e10c72068c9f7964f12751216004827b13c218e437387190cce01ac03885910892132c0d18013017200f466b8dfd2492231445e96552d960ab449d83991e690a8603580710012164422484cb095a0024035806f05420b7c227c2c91ee10a86036806f067d0a7631787190dce43fc256862f0cce10ac03580710012164422484cb0346004c05c801700de231445e883710c219f433c85c70542121462883e52d664ca414e82211c010a86256862f002e01bc15482a1054a5acc6788d61043e0c6c69041a3834600244f28591130609ec4f9862d0dce113cbb689688b23068c004859113ca09ec4f985a706fe554a2d3c591034600244f2827b13e64eac4628861258222f485994f1129a171c164806b00de0b7c01e803f11ce270c2d385a513421b0430b8c490ede0d74a0488f3830a3ec2473c1a304f627cc9d588bd216653c44a688c50fae00e401e9577110623e2227c1a304f627cc00489e5275622f485994f1129a231443092c10b8e1f5c036806b00de01c422788e7236a55dc47c45918b22121e164848691070dd41484591890e0af40048039007a164416088ef0522220c004827b13c223b637395468b2300241c3859091070dd449d4591a8ae2442017c33f005d121e037806d067e01ac00482df04f600be3ba8f7a801309ec0d1806d00d601bc038833f001227cc1b785910b8e00bc8da8487242623e445e8645216653c48f7894c8b2309ec0d189f306de27b437388831386342c2c8488384f6068c4f9836f0dce484c46188bd109242ccab294f1123a277c4a64591834609ec4f689f313aa1bdc38888ad06571e04397402f807a00fc68e4009807a00fc0178d1d00de01b419f8919001200bc19589cb002e08844df8633110624542c8894107064fba2c8c705072e478a195c36f0cd6005c0378d0b0e0247ac2de89bf043e484c45e90b329e225041cb943705de141c196402f80de01b419f89190012171c195802f137d0cae3738017007a00fc037863f1a1616a411089cb0d761b04900891506560dfc1cb9547128100be004836f090e23cc3229213117a42cca7891ef128100261b786e700de01c448385890c66484c46288c31192477c3f38849101a23b42e385f10e224c04ac385910e2e1ac40fd840b060e13a4486869100120ea4006c37f2a6500260178009007215b46e94009818a00340038009013e4c94ab0490da42623244068039005e376c94d918506fe0ea49e0800d1cfe01242838fd691db241c1b792131186212493588bd216624ac24394f111da593c05a4907807a00fc4838d1d120e0dbc335892b136e1bdca868fe3126a24341c196d2920f1b9c1b785c7124a19aca868fe31262342c4839201131924c649a890d29e24aacb7d49258a3630f445c491980de01b419f827b002e00f401f8919138218fc68585a50b5208844e885c70d761b049008c5b07360caa48cc27b13d21b84037806d067e24944a394f10ff62124335827b24d6274449585c72aca3f8c48c492b8e0219ac00b806f23d63f8c10f492584f6121c6bb88f491ff0b9ca7894952e19121e01e8265058207f48f68f1c84f701bc13d806d067e23fc2438fc692073e346e6826d1e4d23fe13d8903184a1ca4036806b007200f403780710ed217d416f833f052223fc4798d6f11de0b242eb8f7891ff09ec03789030ed201ac16f82c100da0cfc60248df873655f213dc06d1206005c03788df044209ec19f839b024e0ca246fc27b2c32))) (q (ReplayFast.packedGroup 6 0x3fec91f900494bf3074b4483e294bb1ba485a8f6e94b34ec48274875924221d45ed4a4f84da290e2c785e4944f4c3c25884af15c128567508eb50cee3b0214eca4d053a2c3a17cc56b0ad2411a0f7c1ef0b5100a6014802b05f1177e2c7840d0bbd280e1728a7491d70b9454345fb8bf61aa429445e5948617945308a5906fe23ac5278e0b14ba234437a89158a364aa2475cf4f142a23ac9e88a2691d73d3c50a88eb122a22bc52f49159e9e28542f28a610dca277c48a8a029e9f17945308a5d26fa290a52cca5d1e9e297c2f28a6114b21bd44ef8a150cca35c27a7c5e514c229745218a5926fa585450a4a5b936e216252cca590bca298450183892e8d296650185e514c2296450185e514c20e2447588af149e085c5214a59942a5bd452e45e594b6179450a815d0ac6179450a953b27724c3452c83371406089c1c38f4e94b717941cc8a148bcb29742b18a5b0bca29643379065211e280a862c6db22c5296e2b190c5142a296c501908f14b9296e52e929b14b21c148c08a5b0bd60b642e782c91f6d43161078a5b073245ca85dc379279142b617383610689179652e90ad2176296c2d585cf0bd6431452f836114b60b6416485e4a18b0d9497994eca15b42ec52d90ad118542ee3b48a5f14ba0d9436d872f117a42cc3299211140542b685685cf14b942b652e88490dee2ba2847c59314854226106915082d70bdc0b58356a10f4aec2b750858c5e12c4340483189aa10b41e693271652421443b856710621152842c3cd249a4c9a495d14d043d113632b824f059a0e141b194eb180e4dfc449844c8bfb24ac2fe88bd27b541d603d92b8a0d718bc258971e964f0bc45934cbd85ce32f2833c6eb0dda2eea7d7c08302a13d6e122824105213cd6320866b0ed21a62791c0bd29713c8601880c721d13b2606495269d8f1bd42a7874a86b70d6c9e486d305ee335248cc36912313b0e2a292ac8bff180c2ff96b69c9303b40a94e239c02153c9464e219c02153cb1a4e0b8a9e38043a7875110ba4c5a3a9c0330262032c3bf42178dfa380442e854f0e36135429486030c0e1d4c10b88ce9c07105c24993c2868f1adc1a34e018a9e235497e4dfd96424c0450d4df986f21522603c24f0cae0b34b49959e94cf15e418082fd2bbe16523e9cc1d29ce206c28546b587060d9435a42f18a960bc43e9866f20c91f4e2a582f10a9a515c2919065075a19ac5cd827316f90bce1c1836524150bc66fc854f13be02d41c182f111da3032178cdf913be02d417895550ff10bc62a5854f1bf215345cf812713be02d4390864105e2301c38587d2846f08dcb2242f18e16275c0b786d505e60bc428a8cd507ee4db462e825d14cd1f4e320854f0a9a2e7c3368c0b0e420e0c0b7854b0dae134c5e386df0a361f4c5fa8dfd16da12ec21a97332eba4a826fec42d0c6a30cc1e685c709d6212c427882f101a1154254856b263e4c6a3e9cbc70c821f4a603c70b0d7e1b0437785150a1e528c5fa83f10a420cbc3c3955500f208848728a67180e552c0f88645057a443a6fccdf90a9e15346fe89df16022e9c5c294f109aa1fec42187e710921bb4902851b0e2e07dc27585c70b1e446c5cb4dfd93be2c041c188ed17512f86a8c808117c137e62a58d889ba742b4a8c4daf812202ba2f2cfaf0e7a3e2a10dc21b0bca58120adc25d014e056c91043ab8756479c44f4d95884a13426c4c7090ce2594499983fb043a049c2208b2d0a2916e62dc90c49aef1c74ba046e3806a00dc31986e29ae30d941c2911f1232233a184c03500660c226b7c3832c2535b61c4940e9ac3437cae44d5f89aa58f2184c8430fce58f435b83088dc71b8c2ca4d2381da05423bcc0c7045a47443d7400980121de264ac0091929348600491b29a3b0024a7d44e78012139a68dc00923312e560048b949a170024aa24469801211a2678c009210d335e00492b286a700241a94833801220ca457c009115d335600492ea98df0024a1e4c61801257a262ec0092c51316e004943a98b300248df4c5180125532624c00921f131160049458987b002485d412180120482612c00926692fbe0048bee965f002491a4b2d801248c2047c009011d2c760049236960f0024916488d801222324f9c0092359138600484e093db002489e49e98012456221dc00908752796004912e93c3002483349db801243324eac009219500b6004802c80ff002403f49d19bba09a479946cf8e465a5217ac0090d9e0bdc17a825b25d5272e0ae83992dc9272608f81d6938715e437582e511412706b409766937f07ac140820293771ba4b2c40f7809203da4dbc71d2525218e2a78862935b153c58e49a18df20c524ccc6e52ae12536371894c897b10d425e48b18ab222c24c9c6e92c8d26361c6976a931318d4aee4983880254524bfc37124ad25ee2ab8c6091971da446549778732276a4b4c4dd2db90496179812492c3191cb13495b8dee50720b1c64902c5253638c92ce8bf31b942fc4947a8ee43424a0c2e72e1924ee38e9652926b18fca9e49318dc24fa2137c63104dd0d36370834c92570e24ac54013806e5412007d1f30135002e0048427048e470a003c45300161e640508007001e004a1dec3bd2a8103de06680f6924b114c16d491d8256039c2c88c6e92331e0484b82e720d524569ad924892231c1cb28490d86f2) (q (ReplayFast.packedGroup 6 0x575a2f7c561023e13fc3518520805300a490b43519bda399c7198e951ba6226a167cfa51cc236e204ac2071ef500a601480950382550c38195232a1602e2014c1770051075e24f81d7241100a60be802884f31c0c3b940298cea251c01441d78c421864251402983ae19d43ba873b0ee61d6c9198279037a0d440e2818106f60b3c5f9842710a217bc03c85f50be600a48c286cf0b5213cc46692dc97e73f4c78942cf88920b2416743f79c563cb20ebc27923ae075c1fb84f98ac2127a0ebc4f90a02075a4a3c7370ee90fde13c8675030205743b985630ece28f471d8bf284f3108c33a8dcb0ac21484a8587730eea01e483a87370e76400c1fb84f3271609e40c08c8c84f319cc391894728ee016436782792511372e33a92de859f372c73c8e0d1c9600548de889a81e3226c01987b50f721e5c16782cd25ee03c2724c0871c913cae16685e51f9e3fb42c78f2a896b413c25a8fb496c349d420f91c9103510ee5b0843a9b5b02fc0628daca4174f5c33e500b8c5618c42f2443ba9522d920fac4750c4e07d421d500781c24b42713ce272016401a100c2010b5147fe06180cf1c1d3c862038f208d871b0c2f251f788c206928fac42d005d47ce098812d1c6d47be0988e58a3db47dc9aa51e7817e03146d851e380ea0cd28e4c46f0c9a49d4239843707bd02ae0558f550ca209f43144f1da3923eda722cf1d1c89476635e86d30da22c728e8ce991cf619dc74651c99e9616bc7cd51c3ae1648f414a51bf861e3f328dac5491f2546ce5e48f7a9c5338a47cf4df19b9a37c433b8de6a193393473586771cc50a2e14592889f2741347d8867720c13d261648efc85434c949d0429f85420a7c7a48f929c0f432476c4dc59b8a4e1470351ad8cea1dd27b2c43f086a1522714cf65054a38a28ccc0b903a1431e29a85488b8b465c0ca8a3083e71714aac81f3218d465e308862108d9458e308862108e905ae1aa816b22c53d261578f489eab1b4c3688f54a31309644f04f1d9eda0c0478e5185a77219bc380952f07b6171401594eea307107cae741d38eb619cc0e951819eea0e8c7e54f79850a483a796cf2d1e3a08cc7bc4f139e263c22150c2a1053d455621a9582970f2e1c76f505d8c22188c14c4fdf8c22188c14b4fc98c2a4b227dcc60f2d5d2d862eb85cf16c10a2e13c828a8e2f194423947158e2a1a9438b4f4d8af215ec5fa428d9cfa3ee41878f4c80af0a3402b4e3b8cea5554513444f889e3f7a1e7c39b079d0eae33a8a2705920eaa652c127066d2fce76f8f7107463f22193c32703e6089a340cca51c75113e340844e87ab0f5472248119022579c5f94cef826233ba825c241067d3bde32395949da34d6477b8ed09b7b22642674dab9b7a032c6d54dbd9b56033c0638dbc9a2334448254fd38592369a688c56b20b933362bb97770bc9309e04d8291184e34046888a4f19990f3e38283ce9eab04044f24f139daa19dc7894b879f7a0e947b842438be617ac1218b869ca312047e943d587463942052c40d0b1e0f540524f2d846a08c47158f2c9da3161c36b4e2b8452514c198426784ce179252cc165005908e6027823900fd0f561ea879885f30be452c43d5902e0f52340c6750d012cf60668b3c9bb3379c6768e2a9ba33a846e689251f313726027807e81e337640788dd09b73383c9c28dcc9b5736ac06280cd1b9136ae6dc80c91da1369e7d6856b1f3d368602580d100fd2cf605f8e2a8d0345542eb8b3c8cff1a042fb867e9b1f0e1c1c18a82991b32342684cc9836214525e4cfc7074a3b9a521c46529fd1b0e2eb85c914c9029613480a48c4b09a452140f1809203c2060c0c1018e36aa30dc0dd09a1184e321975488371c84391841b0ede332220dc41b1b4d140e224854888374da46d08d8f0d9a1b0c5e4861b0c26063c0f1862500fe106c34c93ad0a05106e36686c3083518961af86250c263d54281c35f0c4a184c14b85029eab08fc14c85029b4f1c8c390876f2b3a36826c7c6cd0d8604e40a2850e9993363c664856b1b4d3d163ae876e9463184431084708f4f11f48c687a713050cc61988235045a3d52198cf45045e3de2057c331015d132e51884caa2e7558c9dd83eca2c74b6401651598dde191cad99252a15713548554e2389aa388a8aac2b9096212bc5a1514f890224725a0cb41169e57545ac514b880611ec48e5149a09a37b42299036a28f2b84aaa8b409cc3383c23e8f9a9c4f401c23f847b1c4d27466f9847d1cc1001e20480069207240c91d89d0a27b19cc2af96c290cf12ac2a6856f10ce2194424913f2dfe1c4a89bc71f04a6196c9ef9132a26b17fc972512f8c76093438c842f0cce44bc439885b118a44943549296a25f1acc3539424a253107426849c38a9e21ac37e89c3119d449e3178861105e1154b8c8678a21f1b9c881510d828603842d350f9a34e26f287bc71d096210b433e8895227e5c0419c4d2180963482170c23f04fe0b82871c275050a126a86cc47d231a1e9c1f44001808a433c05980010efd167606e841d2a590ef62ce9469077a1b5a868c0d70096051c2d350cd902a1e72865c0e7291d42d64248ae887570e0c1b083aaa11f15b475a4f4f8ada398a760cee71fd215b47f044a1886a19c42504329809a013c1944a8785ca1bf497241efa2a207c4b3b4029805257441ed81ee94c3) (ReplayFast.packedGroup 6 0x37ea518c09b078a28c20a4c38702913f1611a8fc4a3c7473c83a91e309a148361208202a3af01ec03984cea3933d6c19f50d9a1b24722847d08f1d3947466df856d1bcd436617c90d8a3930be478751b586c652e28cec5e90bce01fa8c4c41d2b9d36c604180871b61461674e85691d7d460630a861d0d391d163208744a2ff0e947bb515b81c61a546ca51499f7253da8a0c6170c3e1a7286ccf170ace3c2a867d0d91db514ee29d8f8d07423e5a724ce4928524d8a7d3c725087e46248134201819a032c7ce40038c960802000d0cf00021dfc3d1800326c101ae77a806a9dab3eb47d385691da944f621c843f098d01de03b973a9c5b0a94716501d883a105c1e1488f8c76223a048c62901225d7a80bc59315a13bee80e90170ada3bea89ac6f527ba1c4265ec71f197941261b68a1ea0871dcc3a24f1194960d8c5864f0d9e1a41242b4856b20853c367868f110ace3c22346c6850d19177e11985dea0a709640165049a09215b482951319e2a415c2b4905ea2230e8481150d99dba0e7c76550d78e4a45fa346c68d219303746d750a195fe12ac577509981ae5cd2796c6851e59409e322915aa00f5bd42c98bcc9fa7185430e869e9993158c6648766879f3f8c093866f079d13c63308c0a83af13c40eb4fcfa3023b8a1b5c6190c220dac34c4f9381360f1405691629ed3153c26a91349e83051c8c94f2d8d1a18a2057c0dd015d3cae09680ed05b646f40894f25884e108c34e4f19880610248134f138cda129a74cc42708461a826bfc09b081a10046bf4e79816a1bdc83d4e6bab9a3052725d3110e56180c46787508f53469c3d44e3b8096014424f421d843a00b2718c66b2a1938ae81f93d31ed138a6a788e0da3565752703c7310bf61cba6b6c6fd1ad9381638d86fb24e6466a036d485070a153c70596a5119e14a43c0806c9be3190cb0d4deb870626f26e9c4d5222257526e5d1410e5e22f48bb90731151208e41184b69b730e1434190991c1528a61608a289b570e2410b4d61919e382a447c6330bc911ce331888e886f10dc2394d1d8bda542c8ce8520805300a433a92b1275a148221bc4372c4932ee84e854898f3136c29b43519c6640fc826847d06a12fce3169130962738c49c28dea946f18b49898cba81575d6c2a44029805206440554a159e820a8c1548e048757100c64f420788064362055c029030a35840148199015504a62b1929a815719d4055842710a2051c50a94b5040e41d409484b107551116896909d088a02e2103c0ab10a2051c2138a15296a081a50ad6cf01550f5606b94f4859f0ecc20083ea840f1124094c207059e3b646df80c702510b3e73f8ddb17e63aa2103ca3709ee36ac1d58129040e073416482ce840f081c1ea8a151cf528de6d583ab025215ac7f84a159b9a347475043ab9bce3a347858fa507563ad2112c81d07d504a671f8dbf1d3a31e473940f18a9a4902055cd61044a19d496f8561084600a49c194b52a16134423084490a4204f40a38129260a0f24254835f030a151c055849301e217ccb1f88110c5a12d6589873081e33edc74c8f191cd6032c0784225805206440cc8675005228dc6f88225032e432401984fb096a13fc7038dab0262381c2b58fa5142a4142112c029033235840148df1030a06441124d61805219d451b4a15846a19dc81d93b50f320b341d194bb203606f450a4bf3875619d4076948f0f6a1e5c16d844929ea131c06b847917e50eae076948f0f6a1e5c16694ba844b381c50a83ab23a204b407681130f6a1e5c11294ba8757474409680ed0756044a68ec89b075712c41d54c79913646f4a934c5181da523a5f9d4d31c1d0bd636982f4800f032400349c18cae27025b0c1b51a392b9e38e966e91d70b9c47543098dda0c22226c62f0899025e04b90d692ef10f489e45a38c82168a0ffc22b03fd25a63369732911315744bb45ef887a25a22d0c65b2c2d140637792c481e70314079446f8dce428222fc387111109e63138c50844b0b347d24029a11600a47f740ab8ac217bc0e84029a35a02ac112818d00520b246d38eca815719d43ad4029844a0634211942d044a064c33a84232646158401481d1011a19d421193230926125c025861b08be51bc39b873b0e4202ac7aa848d06f2098c0f690d70b524b747958f74844b11bc014968f04f2168428091b5044a251e0a088508b4346b413cc50104f22d8493a846f044a05042d0870710a2452421d90608b4308942d095c901ea008487581412a16148420c85150ac202e213cc737044a050442885010cea09e4a1387211ac1168690b82250312089487580290cea3c943b9446f8a0208940a090fd08dd14066838224864f1c0c573422580520894193819d028a21447c9444f883e0f221d5d1bd05b5089633a8225075654943b943ab97e60c9c1128561028a06d463c849e864f2fcc14fc145295908965f9814510a219d44a381db0052401c11281b7036a034caa187030ece02e43078a3d004a58242d0877510a242f41d5844e844b2fcc33a9369128e00a41128db9009a06cc28084f502462c1c36b877327720c9c14f4db9844a19d401481d90eb7158c3b9422597e6051433a90070372550c381875b073645ac290807d083e4a0c2378e3b044a38a2646c0e1099d2fce014819c81f3107c07c46a3839e13ec0ea45f38d76)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1844633818318fa0a5c6bc80a51989319e61783311aa6066c30c86111e8a1dbc3ba869d08ce507c2a44c2f86625264a3e94ce8663354c9328c9d0f96349c0cc81911946318c0c2873d013600dc31186d30b023d141ae8d570a9211246658da321ca0cc462787890f2e30bc693809b192e56ec63384e91951368e3118611052a368a64ec73d0c32184434e8774985f30bca938c9ca4cb354c39e85d51d27355c62a4da38c461b4c7a297709aaf18647a2941f0edd354e30c86111aa61a6c58e4d538b061604a4985ea999f525ca6a4ccd8c22186434e8623052e026c1e28581184e33341d28cce963b026c1e2947b1a965ae2445c2450d8a1b4436986cb0d7a222c9a28b1c9a9716042c18bc31a9533ae63588408bdb33ac2c08587269a029c7aa9669299d0dae03d836b0bd9333e518809b078a16042c19779199e355c21d8b629a9716042c18e929a8f09149b24a4f949e354a66fc29319d530ee2c08587269a061c66e830118e9293e04d85811b4630ec5278cde9a6328c42a44cd38d8a1b2c6694ce78c46160430882952ede1792669c1b703664762021c09b006e1eec64387890f2e010c6144ccf8136334c2c78d56993734c41178ce6985b026c6a38c2d124a326a658cccf196134ee0c18f549a03139c18f4cbb99765cd2671d497032a30fe82e809b0b02356c6d48c3f149e338a63dcd5b18f60c046714ceb863e356a133c6230c220a4c04d83c50b02353c6878d9d19ba53241334ce1984e0c7c3124c458b0e16142a48c450335336604d83c50d8a1b4436585810d7a3b42654ccef196121063118611052a026c1e28581108131fe6938c7f0f76364466e8d9d192601c43dc95628aef32a42bb969d0bc932466138625074a33123bcc2450d2e50aa134c09b006e352c64d8c91185a334c6808ceb081609a40238778998b417404d8581198931ae04d83c50d8a1b4436585810d7a09047684625813616046168cd30c4a355a052c1830b02309c0ef8c6b014a18842c385850a92431c622925900d2018c2644c6b8306160461381df18d6029622483a5014931ae2c385850a9248b462240a58136352c6358c2d19a6355c27480a4989b536c1d28d3a988f077c0008c47074a31325dbcce10aee54fc5db4ca383be32b40638c2098fb431c0c18a3098ab026c1e286210c223362021c09b2972530c65140018086026c01b877f0f3e000463e4c539886314c2b68c54a41b45e42a44d798b0e4832665c6230c22525c6654d279af2026a18fc36f063d324665a81351a9531fe6488c7e997f32fc6934c6398c6532a670c09b078a33826c5cd9b1b0a15ac6604cd98e7a02aa61acc351b1633645278d46998b32a465a8c21149e331265fc135196131fe65f812f18fd320e0238045190548b6034806309a1024602b80909a270a04a0948419082344c2f24c87996204b464345f587160e0c57844a188fa499203bc5eb00ee17d44ea84250941423e31f959499ab48b41964023a11e3ae2010c0230032008412e8cd4a523105c70450d5883a1322704c46728d508f611e92ae9af310042058d78865f1c2c19743fda1aa0ff2151c2a31c114a3637a93510e254a2e92f96aaa4130ae456c83c1179937fe37c8dfe9e13482478485f2a41f479c9078dbea51315442a78b8a844f089c7d242b78cca0ada50aca151f2e3d2c1578e0ea3a347446f452838aa2153cbab42279f36383c7cc87a71d41087e113821ea3f3185c8fc527997d615345d34fd38a7a44b484e8fd32d9a5bb2473c69f0d4219a4b60422791ce089a7fcc5bb2ee52cbe28792090daa2cba68fc6f50dfa347a7acc6d50a2137fe37b8ad285470a8c6ff4e1b9eb23df41528e1a851f104c2058ff884fb09f41478628a4670b2415c50a7805a2cb485352098d761afc2874d1f8df62b3a285cd1f0a1513f627e92088937035c24d4ed38ace3b4a67ac0e719e93f269198b008937124c7e442638172098c24d447787ae11da8e6c3890dfa47348ae4dff855237fa777cc5f1ddd31ce6398a30a4e709645965069845a43a27e4c417099d3c2696684689ddf096c3278fb91f9218a2704d4491c11323620e8c8c807f194401f4eeb9dd612a4786873d1dde159c7764eeb9e121cf47754c6fa0d23efa2dbc4170b6d0fe637f866107f12ae61c18b3686a7156c21f94170cda31bc92c86d106a618a2194c06700ca0cfc1944a5b975a164c55c49bd94b63c6a3d4c3910f5226f2937c6e124e1499620191b8a4c34aa4468524d8366493292cc04b00a23c4a92bc6eb22694956199832d2942276a927c2dd0d3149360d784a2a4830e1c1d343f984260e1c17287f2843b1c24b2e950107f208727cac3871f2948ee8389319144548de99e932b263228aa877c17118c13d265c58593153938162bd8e048cfb4fec33e809d08525cc25fcd7492265297e9588c3c902320445fc48c184a60e0c7a445e38776297a1f9c5e307e50d1e3eb959e80df52141c2806f118243bc1a350b98e3e0b9c37690b8a46b4a445d25233974e2e142c98aa6a22f445c99552318dea582a6b7c7fd1bd50766058810f03b10d261768d6e85870b941614347868e0d22655c6e7195548b6ae2833298df05c4a1f8c6e87e70fccb2e446da42e11b2913c2e5070e1fba910d17f1dc9486e234849ea42f185430e86988917122cb81517fa2fe3f0a907d1e7017a) (ReplayFast.packedGroup 6 0x26c1b5851b079a2ff495a8d1b17ad0dae04d8001063a52046608d910ad2366c3e58d7b0766012409a81df1b3e103401b8d4b0d2e343c11a8061102a200c1e988530b960faa199c001290233046c885691b361f2c04d86c50da209a4198c4e90a2243ac63a431d854e00046ce42a780020a9c18dc5d51b3d0a9e0009480852b160c2c0843b16c60a9c5b442698b02160ca4d42238b0616042f58001013636446ce8c7509d2352a090c0011b3d010e2b1876e8003000403280690a4235ac000c5810c22160c35e8001008604840ca81970316088c62f874319023194662833318be293c04d85810ad630d2111c0010086062c09082231a0e323c18d42238086065413441218086062c0218121032a0a52090c1210086000430886bd128e065c3a185d519850486021818b0446010c0908295832e333c3118611052e16046484223824209a42ea822284d31b4c35e86d100021b14021817f2cc634c2111c1210c4618440218197052e161c2c096e30b0617ac273817f0c321a7c2938d0704d104860ca80438086088c14a8c5f1902063c0c881790242533a14ac22300860a540c8817909ce0484a5b8c1a82432234b5e91cf16c2531409042238086088c18e8c5f031e174ca6786c50da6050c19b889916c2049c92a431d8446188c2c08611052a0a5c18e85d3184e3404312431d8446188c3088295052e010ca1a8d011a310a560c7804284470644021c00100860cc41118c5f1902533c2f6831c8447000402182950662088c6478a311889088e111836a8663188400086d10a6e010c1988d3506663152198c33100860a5436286d3030a222c408433180860cc41fb83331a690fde62f862100021b4429b809b078a184405543318086000436286d12cd2528a18dcda5198e15a46cb42958086000436286d10da6184435e81990306598c14a831b06621a5c23387430a910cc60218001052a036c66192cd05ad0c768c9814719850c6e2c08587269a4654a6742958da61af436880010d8a060cb3180430b02161c9a681990c46317c43d854884474f9c6388cc28087188c2c086110446010c14a82970ba6324214ac04329aa010c00086c50da2188c36986bd0306598c14a85770ba50a56021822306620cdc36880010d8a010ca51831d0635010e021873d0ede0a5400086190d8a45ac1be42958d3a06640c2862100021b4429b86110446010c39e877501360f1436286230d96160435e8265052a3b4487283f71946026c1e28549259a11246f88cbf18e635fc627908d1b021de234ec1990c22088c00080430e7a188c63582950ede18641be9437066d15de62f920c844715dc02185d500021884368853718a9010e00086190c22010c1118c850d3631ec2e98fdf01ba119ca7a8b1c8447088c0cc8ceb1a69088e0008c85008736946c6856b198d0006000804304460cce34b8c8f18be151c8cf42239a6a00040218c71044617b46478ce3066517b630886bd0d390cce0008043044631c4647833306d752dc61f43338002010c647822309ce060c2f642238002065c0cc81852d7a1b1436986cb066e59a419981cd23b1010e021818f031605e4669404380021dac62f8c8106d621042c185810c221af43a18c6501360f148838bb7032a05fc8758cc52702088c64d8c8319621eec04d8037190e1e243cb8c2d0efe1efc0e68b07008603941b18c971f5e30a25dbc0010ed6317c640836b299e21063b5800118be57c23b5cbb706d6139c00088410ed63d146584c1ba0ba0c7c68c4bb780020dac27388410ed63d1436286d310230cdcb3496bd06651dae30c85810c22160c2c386991ab636a4408947306ca13dca328cfb01690dae00086190c221dac62f873d06d651cc42886991a391dae3b58e931a6921062c0858327ce3194a39476b830a066400081970ed51de66108c1f1836077c677476bad7a091436286190da61b2c3089499066e59a48ec83331e8a1a6463b469d98be1de43a145c581c6108c62440a5828e3482000c001014a06540cb818b0b8a535462f869c8b8b00040cb818b0aef5264a6a40a58002062c000809b078a186431086230c22161c052819502fe0a5c2bb8d07296a171403e84271e4a152410196870ed621022bbc0a529aa0004052819509ce15dc3118611052e1a762c09497192115de3118611032a0a5c0bf85810b0e5b8c2bb852704d30c7c13445778c2216042c185eb0c321a7c7a2831b196e32b41cf8cb48663188c308829301360f142c08576814b065c000c0a500020cc484594d486630cc4000873d211634d2198c0a500020cc427d869d0ba63f7c0538d3a8d3b000462186110c322edc34e8f25185e0cc427386230b020a4c6708c8b1c11310e3ba8c2f8662535419884e7000230bc6bc8fdf014e060c27d8f54985f18443118cde976f0cc400085810b06109ca8194d4866300041988bb7066200046178199030a368a617c19910822ede9668cd8866351b4000c001014b05e40c78cd280030cc4a6a80a50662526461787cb18be35e42a38581066e2264a5084c9279611e40008183192100066938c6301360f142c085830b0e0004ae28bb70637536c6268d0480030c3418e831b0f7633e40008c47188530be19880a518be354ca4c85470c22186434e8d790b06161c66694830632571467e8c53055e0aa467240a58662535461783310c46)) (q (ReplayFast.packedGroup 6 0x9e66f78dbf0ad237a2016c02d02c30bdc0b09268805b02b41ba825b26e609e488c887b22f608fc328802d24d21b0417783d70d121a1c1ec8d0b066e066ca5a8ec0805b02b41ba825b26e609e488c887b22f608fc328816102ca0f5c016868908ed0f5e13c92b105be043406f944303360f5c52c4b1d8ce2454422d914d255d299e5338b0791c62fda533c54f0aa22d6c49b8b4294bf083410991511811293e10982c1049a1fca51cd09310b2210c59483011325036e06d8d12946b0d0c6914a31a36a3eba515c2cd0d8528a624790ec93cb173c2e48b2091bb0d8446e49c3a5562ba24dfc04d244524861c191ed1bd51d861cc87608fd30db4abb87e912411ad61b282530d6a1a9c355893b1add26e6a1183990d920de4ad2426f8fae218413740278bc247ac4668026933309cc515488b8aca083a443c37910a71dcc85f421dacba014410e48418db61bd4b00483186ca094c88291a711924312413c6690bc25cfa408c5790bae221a3e5c365248e14a23ddc1b11e191ea61648a2909560b0451c45018dc24a32137c26f03ee14023cec25d20a51646061847d0b211de61198f328ed72d9cabb8a2e8daf0e7404a46d3957e2fa42c98b188917191424546d18c7e467434c46cf8fde02d2365c9e92d8600b2133c26727a91b1655a8bc708be293235ec6710b411a7e125861f0c4e459c77e469da86629ea346cf4915e919eead18185261918a637c93148c4b0b24b254623952a35b45a1462195c62d44b6b8a8a86d70dac15c46198c5e18d45dc40218dde1c2449a40018002008227ec00109f9098e000826284fb000413e461180023e9a300c001219117fe0008f2c8bdb000486b45df8002409a048c00101211756000868c815f000405745d380023de2145c0010515015e00080568b0f000487143bd80020ef22c2c0011b5d160e00086ce8b03000467845058002141204cc001013115de00093bc891b0004246453780025102293c00121bd139e000912289170004869445b800218a2221c0010dad0ff61d983ea87ef1b6c3728bd087c3000498443dd8c2e187c34c4025804a00ac22189e0876b4cac45c931916a10dae55790071611087e870821e86b719943d443538916127a037c36500dd0cce3818cc88663146c595431b8e4e0d4a17ac69514bd0a9e05e8be0852b0d9484a406d86ca01b2003c65b000d09a61b18c0684cf191417a42238dea37fa0e9c45b2311068e38e89c282df18bc87b41218dd6299a04dc09b25c9039601a85de81531c9c1ad409b8c0217fa009c6e91061003e3ac81d2801310148b94007870643c2000c00100d201942908d6b000302a4000809b078a188430880071a3651b46ce840d001e19d40908009031205cc0c38d4f194e11d461c80e501060c0c6c2867b08a60324a948c930f2a1e7407687bf104e05440a984b7068615346b381b91b3500260908007000202a40a2809b0d8a1864368950b259a11a4a568d7b1b0a00246648ca70ede1e9ca8f8c5719a60f72007d46d00023674054814501360f1430c86210b0214846a58423232e361414a800f096212ac5ea82b9172242ac608855f02dd001e054800101360f14003919722c6061c18d8012800f000468d8d910152026c30886bd000e36740d18189030e1d1c61c812101ca323c33d8d850f76324c2298567008a04bc134851b054d039600080e48347000468d80071b3a026c6c88c75044613a413481a31872114c6c281210d2e039607294971a55068e0008d9118ea04cc04d84e91b3a102c054803702ea06341988ca704ce03a408487ab298233dc199912a800f00046c880a90136188c2c086110b061af42f58675000e06240b981870e8e353c6538c3901060c6c6c28453019254a43cc879d1b3e205c4138c650346343c14b851b04d628aa003c0011b22026c2c0858318ea13a4099836b187204842ea8c651b0a343c1f0800686d702a4a8f812100021dbc69580a90d8a1b4c2c085830b0e540c8e78653073606cc66a41a38136102c2c08b4b16a22d245a981a3096e159c36e8633076a509218dc0010635004e0008d9d01360f148b191970892364405486210c22160c2c28c75044613a4099861307fa35ec090869700260cce5ca8a34866302a4000818d1876353a054c0010152330218ec58f137102a60548cb900a235fc02687bb009e0104000809b006e324c67b8d7b1b3a04b411783b30b5e0896112877e81cb000404d83c52992339a054c0011982077c072809b2a164b34bba831d00fe11a42118d7b1b0a362c02483b309f6324c09683310092026c0008d9d081a00dc2558453130630e440e877f046a08cc0548d0f137e3372198c0011b3a33040ef8cd9013610340008037078a532466e83d1046649da18ec001028e34aa153c09b0b020a9c1e68bfd256a2f5a153c09b081a00dc2c0858308762dd45b58b6516b6162c2e689992371039604d83c500020cc42248581063a52046cf82a70b0e33046c881df026a15a46cd87cb1af6012400984e918ea3e4cade89e5192a03941048c7e8027000404d8d4b00261a5c11a8d0e8663000418e948101361b143688cc11b2215a46cd87cb06660dac62f833101360004a408cc11b2215a46cd87cb1af60ecc024813503be367c2068037078a352c34b8d0f046a018440183d3299235e4695436b800216046608d910ad2) (q (ReplayFast.packedGroup 6 0x4f349b14057822a3b640598e0f00f23eac02b82211d41015e0598e0f01e63e9406b81151db2015c6e680c50062024c3cb80791f56079473d812d008a03b416d84491c063e6c20295630f7215a48748fb5039a125429d96cd1f6e01c41178f2703fe3d2a079c0791f5604542b68ed880af01e47d581151db204440598e0f044e03cc3dc882100ae380c7cc8f9b130611e4a52422780f23eac08a8ed90ada0c3c7d2422183861dfa079c1e51cf604540798ed88127079473d81151db21ed404980f3913631440798e4c822315b47d24093822a3b646e687b500f23eac0f28e7b0166383c2b48fb5038607347508f97044e04e203cc1151db2079473d812d0166383c03c8fa50ad63ed40e181cd1d423e5c07680930f6a04441108dcd044f020c1c08d23044e1f0a049cfb10126065404987970166383c08a8ed900f23e942b58fb5038612b46e840938f821eac3cb81e51cf602cc70781151db201e47d2856b1f6a070c75080ed0a2e393404986ed044237340418ec9124a49740a94221822a3b640598e0f00f23e942b58fb5039a3ec40cc853a80f302cc70780791a42051c7bd41e5822a3b640598e0f03923ed40f280b31c1e045476c81c91f6a01e409e8d21276d02ce0598ea111e6045476c80b31d4208840de8e7b017e3e347d8817f030639346e6808121961ed41b69474844302cc75081151db223cc29d40f584421f0a059c14b0162045413e81d10a9639ec0768ed9025a092405980870ac63144a69971d0f6a1f040a88341073a0f9c07a842f0cce045476c851f051205043e385208a3f1d5441a43e7822a02ccaae887b23650a267d584870ada5a6213ed0eb01650926059814b0162045487581ce816702cc73d8e4d01d2045476c824903963ed42b585691f4a3eac1f3942c8493045403c8f97012a0abc09d93c51e9502ce72680e9022a3b6404380bf044e1e8c3e180b302a2054c12487b50f5638a40494249822a314476c4227822a3b64110c7b718a107fe4668265051252ec6e641e58ad23eaa09cc12d26cd04560ff8fb5035a3a8409c8e7b01da04547d595630f6a07947d281b71c1e1ee43d2808723fe02cc255824883cb04e473d81ff1f6a06b475080ed022a3eacab187b9104206dc7078087008a01e411383ff084a107420b8f991f3600dc1d983fd002216ac78e81e50441089e0ff8fb50ac2038409c8e7b035a3a8407681151f56558c3da84c90892092208ac1ff1f6a06b40db8079028a1f1c08a80e123aa01fa08ac1ff1f6a06b40db87c700f204540288d0a822b07fc7da81b71f4a47fc09c8e7b035a383c7cd8227022a100c48e8b2883ff04e473d807903fe3eac0a2827d1c1e012c0698d2108d201fc7d28f9b083e3e6407f88150f7a17a213ec0b104fa07fc7d5851f0f8f108c20f8419044d147e03c8d0b04fa04e473d8ea100a23e6c240851f0f7217a644d8a208a3f1e944109519231a260c6e68fa500ae3e6213ec27d0352383c2f48fa508fe47fc0ff8fab027239ec03c812b01ce452c7cd80510832147c6e6929f2a3117a60d58f970352383c0ff8fab028a01e407084231b9229620ffc1ff1d4205cc0f087c683ff04e473d80ed2ac61ed43cb87c10bd2373404181ff02a206d47078fb11e4606441b18f8c8f8f06a470781391cf6145c2a580791c9a039c2b38fa501c20f9c4df807e8eff15a47da430f88ce3ec2124c7970f8217a46e680151c1e06d40ffcf97027239ec0418a3516c504567cd8e6108f606dc7da40799ef601e41208f271f6206540cc8e4d06023e32079c17b1d41015e2ce946f0cda015a03ccf7b0f923b641208f27006a01d403e807913b63d2c02382491f6e373408a830f0f8e3ed40e581c5039a39ec7508e0f01e6104c20381fe81e70314114807500fa1dfc68180f30f3e3e94224951908f213223e3cf7b0f923b642b492cd1f550c3e76c805d025a04d40988e7b1f5639340e581bd038e3ed475084ff1c1e3e6c78e8903090243341f641158f923b646e682411e4e00d403a807d00f2276c7a581e704923edc1148f9714b2383c08a8e7b039206ec7da8ea10ad23eac3e3830f026243ac72647c7880e13fc7cd430f94b2383c0628f4b008e1dfc07987c7089215ac1c382151f4a380c78e411580ea01f403c89db049209047938f4b0f923b646e68f97018a3edc096830f259a3eaca7087b902292ca62568e4c92073734a5d890310f7065c7d847c996c209047938f8d10f62ca22f4c18f1f610f9e72683ff0846107420b8fab1f323c0c7cd8133076612041f39399103d04e609c887b1c9a3ec43e485e8827306bc70781391f2e2cac7bd82af2a423d2a595cb2b1f2d2d8e7c68b6183223ec2595cf7b064229661578f4a90f7062c7d847c986023dec6b98f268bd306447c6427d82e639320ffcfab09ee3e6a077c0ef2ab9015e232841d2b9e119420e83e31a2a0374232841d10f6177c12c80571e4e09f47c684792d6a09942c496a90bd25dcc7a581ff0f921e7c52c8da11c1e0c04726818702f63b6475080bf26c5296668a80dd08ca107443d80651a16345402b8f2704fa3e3452c8b298602393252ccd1504fa04fc8d9487b8b0a18fca9846878c8a000223bc4771c2e3f7423e8fd488ef11dc709847b1c2911de23f8e50805b00b41ba815d27910f667a78e6487af0f5c7ee856d1fc90f5e2b585691fb1) (ReplayFast.packedGroup 6 0xb64a9292430ce60d242b2945704320fe401481e103c606d40d88f09011e53d42db9506811f19d423c9191093e56d41c68f9e805319d476a92cd2a1600a4a7a808f034205040e0921a87f312142f596c11b2a1bbc323917d1dea13e46d392dd06be06d47754219ab1a54942b294572cee45441fd93052d4e48f410c95f923524a0498184251daa06d427c438d896210ec58941f59f4607d47d943498e0602441c686730cea56343268723086a116c2b2916b29e60dfc1fc836d06910fe62b294f306fe19d4ac6867322d60e3439180910c9a10d422d85470cb60b241a4835f1dea364c2f24349abda0b2432d824b06920e9c05a880b0fbe218434f82b50952083496b867e871b19d42b28673093245ac919838d2a96286a1c6c6310aca19d4ac68499246653cc1bf8673071a1934391843508b6092c1b683f9074e16844054499871a19d4ac6870114ca0b341fcc09113724e6c05a438d8cea563404889b9071a286c1b0898c871b19cc33a958d0c9a1c8c21a845b0496024416683f884031d7c35d91e881231594a2b80912b1a0e3415c8201248609cc557438d812256344dc856501225634100888b28ae07b411e4347878a000a11ec23d068e12c431784a715060e34899857b1126126456744a78c5e12c41398a79071a44cc2bd8893155a12663ed85e8868f2a541398a8a847b2af41398aa88403151427141f58ad63b4a0f7c5eb1ee628ac7f341ed8ce60244ac6864d0e4610d422d945703de0244ac6952506fe19cca8694570e4607b404e864d086a116c12581f505722a0c1b090ad059202b43fe8347140d07d619b96c503ea2a0416480ad0a8e588a0fac1f52aaa2aec566836109aa15ec37b90b883eb555455741ed81225634339950d086a1594a2b847903da129c3268449066e151c23a944f23620b6469282c91b8907b6a2b8673012256343268723086a116cb9685650f0a1c0ca9280b7038e080425c84930a2a17cca8386d5165a137c26e92dd03da01642a381f484030244ac6864d086a45ba048c7030402159404894570ce645aca318adb2ec608f456843bb938653c211ec57b150a2acc38f8adb05ce53c41b0956a8403515c3398701040208f431f85e10b7a5b6c2df423da8ae159494d87690122080456d8ac9152e2accb03936a84031594a1840918e520244a2b95e3116a29e2048d5252b1a240c92186332bc6515c07d88c31086024434884bb260a08044df909f047a5c6c05a8a5b13762a4211eca9513762af2100c37f0c660802048c903248618cca92837f0e0656342b295e328ae19cc39189770122080628d93ef1505024631980fb118a477c37188c310921f9c421837f0b121bc4372820101224b3424c83bb086a3d94a438d1109e608f422144f389a613ac1e6858f14ea481454a44998c6603ec4618849260a50c42e391db0e2a2a52100c63301f6231c3c188c31086162437285750402576424c85ab260a4474b5383fb0b8e21447b284d309ea3c64636814509da0f1c7388c9f1e0912662c495d9259a487ca85863301f638ec461884906fe1bc437283bb1eca126424f81b51dc512662c483f109e612642f888331da232821ddd71709fa08f6171836f218639e454142019c7618cc07d88c310861624100823d2e2e128ca2780b7036a07040e38f0d225a143c4df825d0aee190c9fe81572ebe02ac0ca8680847b162421a83bb1eca24848174201a23a0fec7b287bb0a1902462c4867508f2076c7868f652e2e128c048944f0382071c2b580cd1d1e3adc818813907960f3441187b881231624b8b84a3289e07040e3902b1d623a2c1e583cd008a04e409687b50f721e5c16d8de50122190c32283188123116c0488f3b0b1e4114349823d04023e748348f62937f1b942a4893909a613ac490c3cd152a5c6c5484903ab1a578ca2b847911e62a0c53e851b1206230c6be4903909239e42f0955691e70d9445c88c1917a42cca7848b5870623b2454c36510f75c843974317886a0c5a270c56509c120d67c48f850ad23b323fac65104b2116a3f6c0ad22a91e1602580511c76400c916438d896210b489b43178ca2116a12ec65108b609749394311a4660b7a15dc10f06210766176838d04a61e143fa82bb03b20c5a3e4c62f09621a265fc94f08c230a9c46041678c8a1c940008610807f0d840af909d06de057c4a4831f06be2bfc01f8aef21421f2459c855d161a1a243359599166a2a1428d82e50df25c1445588b50fda1e0c2ba81db0742136c18a8167021e4664a85897a8d13157459884e18eea083a01fc543087219440568b3f007e1a2427047c9961a154425587c9071645d23e4c8d50f0615bc28d8b348f8f156ca2342ad8c72198c38c85512492231445e883720e640d48ba874b055a1ab4b59477f86de5df2344c6891f711d562a3954882c713542169284807f2cfcac2841d015a12cca2f8163007d19f61c58e0a8a27195425795ab0a2517a68a8820d000d16062a7885b11a6336c29444cb885e12bc89b43e79192381a134c6570c620b3412794eb06c609a4449867c861f0b3416fc2d900ad0a263858d650b0109f684480b48493216c46988a8844f02c449042218c7247d20ffce1900ca019c19f41e594d6015a08ac4cb0211044616f8056808f011c93140f386c23eba059c13d21f9024ea4787b50f2e1f040628a3080f3)))) (q (q (ReplayFast.packedGroup 6 0x8641bf8ea3009601441a985c72e0610fc1e481f513d626744d892b512c507d698e86f503ea23444678849227e1c3c1f1851b12ae44844c343e392ca26cc849899e8793012c028835311f2013c0338069063a45442f8421986fe010c10c825d12fa25bc98e88cf227e0f243a2837926fa249a1e4c5470a8a254c849897084bb010c320831d243201a400f83df00360194086804b03fe01440278041009a0974061847d13a23a247b090291e7204ac073840904561e3c274828d8a4240f212ec25d05190c7600e801f217e49d4377837b0a8e5742146c01f00d20f7c90c902d1e7a014481d804b03fe013c03380690be241441e4831c8433010c1468218879311f42d78f66851b010c02581ff00ca0144033833f05173f8423e8fd684330dfc4be8981263a1bd446888cf10921e04951897315d2501c4ba88cf0f0226044be86db00a2013c2e392491c56254c2a189710432260213dc04b03fe0144026903f1d2a413475e8f1508fa534a021c0430e52090c3b74263852a466c42b89328487158c0f9404383e6090c02181f304c60a2c3b4806500d214841e487210a96241c14493b3071a1cf41bd806500d2148477d828d03b624bc13d88e487930de4ad2832f80a201343648f58851707cc13187690a960194027804d00ce0dfc1458379067e0e34177832e871b01a4028804f003e0a344d286f50e9e23444248ae9120e171c95096e907b6263c929926b13150a3614683338dea1d3c48a88d0851b0f0448f428b84c6019403485210ed20144027804d00ce0cfc1ce832f0e163d62144c019003e308c14442438486098e3ad81f2848727ac12189cf04bb19a448842438ed227c437d824312fa267426690a51361090e3b489f10cba1bec028804b1d465c0c4b1843f13621f844ce42198e5625ba0fac6db0dbe267a0f9c051009a019403485210a1907be028804f0cd254d2088c67500c6019c164811081f718e4b9280fa82af19648794101885e1aac35b854d0f9503e62a69124815f0684b7581a480e701ccb78813d20a901ce982885109ea137c35f9305084e454438386712ca2362449b85ab00e6051c0a08145015e127497484210c2a27a40f585a92c3a03e4349810128c615247718feb0ad63f6a080c49d0c2a127c31381eb0ede04043a38379073a4eccb1041018ede1cf414981f32d8e4ecc76e40f991ce03e4ad6837b0e8502be35f93050e0e19c449b85ab015e50c4b2186910d161a541f1875f01f21d0c3a08df90dad03e62a48e67206e40fc74a84010766327a057c6cd0d7e4c14b0e9075086a192458e409785b2572c02b400183de00a4056800080b31784b07400181220b949fe856512d200a4a27921d07721054a9281c1038e06d41bf8ea30e4619cc18b879d049610d427387f50c8a0004381943104ba2fbc25692cd03360404145835f0d8201642e38097220a1fec69980af11da3022057c2e52349025e8d280b4805302442b286730e4603e421a8029243a12ec2bb92430ed2578c04b80af06fa0c7c05b81b5249a0a3205bcfc31f7a15ac76d40af81f200a42b2921d016e1c8c33984bd12d2190c92195e304c646dc6f895252316055a014c0292b1a024407c94570ce6543405782d90a8e4fe207cc1f501f200a404892430ed20ae449b8273043207d49218769126e00a415c82730ce654345844219a736291a0fac0912bc60864121935706ca07d2121c09104320e0407c93f32421086610c82430db60244af180f92a4a0dfc199934714190cce36d838d06e20ccc924438d874e45c483e4243926e086438c958d2bc603e404885b114362bb458b863b085a490ca92837f246e117c46280b50fbe45441fd9305041a1a4415980b109f1086649b95e315de2874ac6863d01222cd49148b19085a117c05a9643260a2c8c2e3936b161903e616080f90432578c04882431436283483e833391862124b828a10848703e410c80912422469c464923681f30b0407c95e30122287453785931495086607c95e326ae578c10c837106ca090c506421981f20862121c0910df20dc41b292cb11862124b838a1084330244af182c1143a07d62c98f1083e70c640da81c1033503e607c81ef8ed2490a07cd58d005202444dc80af85720b0450c8593148d023e38081f280530b2433a958d05b2490c1a4856528ae19cc39180290632023c07c844129ba02bc27c40f9863219d41f883fb0c3646442c295eb0cea1214a97950b22b23b5439e81f4811f0c640f18585232216dc82040298aca19d4ac692430f0a0b64a9283490ce600a439c873501f2078c0da81b1011e541c1f883fb0b6e54bcada82430946402c21481d708761b0c32d84b12dfa09346868d0927bd075e7d18fa90ace3eca07cd2430cea563401487350432160c39c873d0aca0b64339950d2a4a0d24a2b872303de4b34a85921f29ea13f407c81d70382066c4a3932924a607d65c39221096215ac21d8ed683df19d416c88350666541c1f883fb2a5e56d412181ef2bd613440fa86c306c6279405a41ef8cea0b640f78eca8667137c08f838c843319d4ac6802924861cf4381952506921594a2b86d504320ccc287811f02460e360de810d033507be33a92210ad207ba199c73d05b24b34a85921f29ea3b2c7b8856b22fd086638195250aca19cc0d883330a1e0fc41e4408fa59a20ca014c6752b1a) (q (ReplayFast.packedGroup 6 0x39cc2b68e8c8083174c1be401d8cea1ca4ac6401b8cae482a00cc04b008e007400d85470a8a010400c96f5133a007402580470036151c2a2804100320e3cb7a8a671c4226c200cc01d0096011c00d85470a8a006491680410e920e24026892f130e0de42a7838d1339013600e804b008e006c2a3854500820e2402689231c4224ca026c01d008e006400d8547245a0194034852106f2012c2a2804107121d24028804d00c60e342a5850c80c7085c4d8404192122414485801f8716388200dc04b008e0104032801b003e01a408680631212019c480933906f2243446d83df06da14844ee4067803a4df448b406380de0074025874900c60d041ce4063803a1bf4023804100c624bc99c88bb11c9018e025806700ca011c19a801b021a007c0348063121a0f7c2908e5480c701bc02080470096018c0338065066a006c086801d0032007c03491d5042e395449983db08ca046c0ce406f8082011c025806300ce019419a8fca80c700741bf8389070a42f4480404fa1521d2a025c06500ce0cfc8ea804f065e4712023c019008e012c03189d3003a1becb3888cf212e53c44a483950651018e0318051009e01a4a9a81ef00dd012e023801d00821d24032804b009a019c19a891b07121dbc4f581ff1d5239fc37096f501da021c0a887c30f6e1994ab1928c8217074c2ff4077a39635d2037c671099d011e00e80410e920194033876f067e01dc194837f008e0d9402581ff003a01440268919100e233c037806d21f626c2023c07706520dfc00e8395128a48c44678781008e4caa044c2e70dea150203bc01d0716007402587490ede07fc0338065067e010402686e706de1cbc45e88c920e62034037915f122d01be98e8ea91cfe042c1d4404182ba057c0f9854b02960074037804112660a544d940418a9601044a48bf310ae098c49e886b016a07bc4804041870a380442e8561008101be0f981c5035a006403294ad0e420064032806300a2013403380692a0e241c26784c9051247a42a383350d2e3f3a020c2b100de260200ec2430082006400e89d70ee6014402786912dd1007612189f100820064032804b0ede1dcc34b8691295a269428d801d0cc201dc4e385cb0b6638b47d44077803e01a492991b107b5007600e806711fa4f8c4e382032235011e1b783611291010e31a81628083010400c806300d2490c44884ce808301040218065008e214482b4047934a146c4f8404380a2013c2e18e2b13ad010602189f7003212a4023807713ae01044f3862d134a256c4f840418082010c00c89f1136a12a44d285490a3612ec078898480ef014402780770bc25ba203bc01900c6013c0349151099d011e02089b5008627dc00c84a900ca0144027804b00ce271c31992a3118a22f443091770a0625b44d295d5130a3a8c4f393a713ae19c403b85c0808701044da80190952018c028804f003e01a40218547099225b491683db134a10b4320831d138e1bb41e68c191ebe40a42d7915113ad010e00e80672a9249d447e8203138e07f47a1404180821554020843f0032018c034925920de1342020c01900c601a483784c88033010c02080470222086404489e30e42279c00d8019003a007c45f86630aa242944d7890723d2257c4cb913910aa388437e851706fe0a24489408993ce014400d8019003a007c0258219117e389c0448559135d02261b78dca808f0104021808903ea011c4bc41f58ac6083a044c04300a2012c2b18e26808f159471d4041808607d41458041273e012c02884f907162612020c04303ea4e7c0448719051607d40218051009e012c02089851d465c0c4b684290c7227c436d924903fe35a47ae82ab118901060fa80432036014480a8403009607fc061804f1eba01347428089051619d4020801d00ce0974a0396bf1cbe00cc0958047096e128441e822d04561e5c02b8f37002a080c1408de0808f014480a804d1d0a100c02581ff0186453c81280470f464d8c75689ad204614d488789aa808f18e40268e85025600cc0278f5d0f5a011c07e86e7134e455c4e7425d803e01a490c8f3704ba0f7c809425d809e3d74115803500a2405402581ff009a3a1402083b304ba5afc72f425d8806030c0958d4300c21284372881522060fa2044c28b03ea19d4021806500a2013c020801b003e012c026806903fe0a34320825d063a043490c83df1c820cf4742901b1eba405472f8f372026030c20180e70256079c11583b30f1e01843c484a10ef6205422583cd08a202241f4907f138d0cf6146825d07160d4a146c28d067a0ca448d433d809e3d740268e8500ca019c186833d237d0d4e1c38383123e58544a8428d870e0e2c1e489f68517014402181f5009607fc13d82af051909ee80d847d20290976320831d00ce01a46e185f11e6907d60fa854b03e507d6021806700d207d410c827b06a6370c12e89810c823cd418e85f084bb07d410c827b06a6010c12e95730516246a1e4d57312350d4e4fb825d13090a3602581ff00a2013c7b0847d1ecd09ee0288043009607d410c8353130a389c0ff804d037207147838b3d0ab226d413d828d08fa3a3475a808718a203b43da87970f8205441b2912f200a06646ec428d80ca0144034828d20750d4e0218890851b15b4146428b809607fc032805100ce0c3419e828a8433158471d41f58086) (ReplayFast.packedGroup 6 0x1fb2108c1d72c9e2c241bd856305721b841c194f12a964e9447f87fb057a07dc3f8948d20ca4e543148aae83af0dec4ec85470792075c108800d179a0ad4700885d2dee1acc12488530c310ad61bf8385235e2c22124c42d179a26544c8871d2dee14b426986af09ae13641e7851704922dfca0c83490ff10926b7b84d909ae10b4296871d0cc60ad412443cf979a0f3c5bf84ab0cc6013a1e7c3cf2d4e2f021e7cbcd132a26441a4d19b0cba234c15ac8730117022c12982512ea508460eb83c913b2151c1a484d5079e1ba41f195d5212614a45a0895d12b22dcc1ed860b0852180c2b08e011c161e0c42688d30fbe0f7c27584ed0ade15c41e581310952033497391b90ff20b1410882b487c70f3c0eb83c913b2151c42e83e316e60f6c70043e3a2c20f7e28d82b8879f075c1bd83ce87b70dfc1c291af15d50f3e15c8773217e42ac5fd41d786920dec0eb885317a9075e1a48be707b60dec4ec854716b2046c1e4864f03ae0f7c1e78b8887bf1c6c23943db86fe0e148d78b14879f0d242a38b5902360dec2b08773261642fc35d8bd50fa647c21e4c3c90a9e0d242a88b8906f627642a38b592e260ae43b9930b217e1afc5ea96a7181e1fe21e4c2b906f627642a38b73179a0d245f38773217e48245fd8c0f05e10d262a289d883af092c302860b0ea254ac469406b80d64ebc8d880ad0a8e193c9d6843680d702b42a3837b22f201ac25993be80fb0034164839b06921c142a386750c9a0b6403e908b11325284267934b03ae078412e94350366090488d9255086e1b040c692a080fb0e6c1a48705079e54cc2b1812700fa4b34ae941d78a8e4d2c1cd867520ca4ee451e818d1dea2f0c2f581d6821b149c08643778cea0b7e16482de867b20243778d3284d300341bb86750e921dcc32685472af649d419e826912622c1219ec6750e921dcc00685472a9255ec1bb8a11070a0cf21bbc6750e921dcc1bb875514910dde326957b16160dc62a38268867b563c0069555160a46c4b468a10801b003433a808905920cf416c877300ad0cf619e8ae306e22d4c1bb825b0c9e02245aa838b001a0f245a5930716a10f2619e8ae3011200341b88b530cea221a19ec089067a2d521b8c00d06de02245aa838b10822d42044c371167602245a84371801a0b242b1867508f212bc2638371214a046c2a68fa105b24ac4b278ae31fba0e0caed839b20310dc600682c916a618b4179815715c62254b2789cb0f020d7c91d4089801a0b2432d87030122508c1c386f92bda2b8c5a6825305da0f2202cc15f116100365a7800d0cd63f8c5a7800d0cd62a2c02c876916a22d4c418950d15c501665a78891001b00345a6866116aa1bec1c5805916a6022488f8ae311a2233c3f887811aea41c45459109144501665aa838b001a2d3419e8ae322a623443f88d752c2a2a2a006cb4f001a2d5419e8ae316a21bd4334968d2ce20e2c51188d10fe2212457485c725b608348fd910915150036334800d144601645a583711fc62a2a1b8c2e50fd100361ca8b5116a60dbc1b88b4b2426230c1ed8a8b001a0b0a1edc6691fc50dc65a9836f0c8a2d4437085e12ce6590ca978b3b0b4a07dc1b8811b2656230c45e87e722ee0c1435b80f880b3178431f805926522334afa43958ed204a21b8cb510cd22224acc8ae310622a2a044c9550c5a18cc5a58089169d0cf64878b5081130e1419e86d90dde2d4c5a8836101110cf61a0874906a62d3419e893486a70e144719152867b1c24310432f885a12c4893411b9762046c581832f121e2ed2197c11b16060e0caaa88ed175e0e345d9411b82360dc4197838d17690cbe08d83710c820cf419787430d821d145d8968d06a629040fb9076865f046c1b88bb10ed22ed4b46832f14810dc61b8839517690dc61c5874907b6046e1b889df02350dc65d98a4117620cf4160837112fe2324406924122da2aa219ec3df176a19941af837906ea2ecc52082c129d20cf455443df86f238c45d783df095e13845bd43df97660b2432d835f146d0f6e5da8bb1175e221cac78baa872b2ebc5d883db1606277c1cc8aa92a660e521edd555175d0f2684487f2872b57b45d6438d8ed222421a9c6f52d761b843f3832f14820db49a089df15510cbe37a9671119e1e041978bb32c2a046a19ac65914fd046e12d87271552593c0ae91af005a05841ba8bb524d20dfc5a493c90dfa1b2433283531766193c19a88d311a220dc43087f11aea2eb408d8b7b0aa2229c82c8baf07ca49fa1a9c6e70c724f8219ed071117a42cc34189df16050cbe39486e706de1cb45d9863b14820cbc45e907321662ecc19a8d6316050cd61ba916d22be2aa2197d2d5176501ce1fd8072861f3efc2b48fc282cf19d418740198032059a016c01900590ca600c86ca863b006436842678032099a012c01900490bd600c85c48563006488642ab8032429a14ac019165d0a3600c90ee8517006417a428980325b820b5c01902d502a600c80a88017006400542818032169a131c0191739097600c8d0a8487006466b422b803222ba10cc01918c107fe00c8c5c83e7006462d41ef803231220b1c0191879046e00c8c24822300645f7407f80322cb2037c019111901a600c89f280cf00644f6406580322782031c01921b5014600c807e809b0dbc995404b92fe1b6c83140479d22))) (q (ReplayFast.packedGroup 6 0x4a426a8273128624fc37682c92266049444a88930a9a20ac3ed8afd2c92515c11e82a71b1e0b943f7827d056504a6258862f161624a449686e12266225c424963b016a04942a582f1277229e41bf82c2824b18bc2589133112a44fc164865b085a05bc8ee852d04a2095426b84d92ea50446001862f04ca12c432d82c904a644cc0b788951126153441587db0c225922085d0af1c0103c6b7c8892813714ac21885288043042c0788021162e2c2c00187490cea026c576854713b1026e2a78657085a47942c0832f16410086078810b0006195c1bd864f05ce00842a78111085a18bc2588581105e218419784572dfa419c04e82bd052e092c6bb86b30d5a026a088c0030e9219d44ec854714cd008608d80030e9219d41bd8361015e27643b98bd70a8e008425883cd14c103c6078810b8a8a000c3a4867513b103c6001972301e21d2400180af2aaa2c12078c0030e9202bc855972326fa2c42057c0030cea0dec42940a7827e4722027c3d71dc23b7c2b38ee48043299c576400382524294027802100060e341bd864f015e19a407894912c6205749e480a927aa4ddc24586c9014e111c1df927e81e302bc001838d066e00841bd815901e22ffc0858b770a8e58c47e08361166d042e1c68add066e0dec32788e9174e02a408840f1871a0f0428d8acb01e22a649b588550b8e4c1455340f1871a58c40f680f0815f0e349a4802100060dec0858159015e58c40f680f10249042e55a8bd1177e23645e340af82b21c7426a810b07822b2c54c8c0f15a50086001838d06f6193c37791b100420764057815995820f045f540af815e05620ecc6ef0b4648f4b32415991d6135438e81250782088c569857b1075049619b8add02232cdc1ce9574815f1bb426a871d02ba4f24054892b2cca02bc085cadd244e302a057c3c10a36088c54c8867154d00861bd90bf23621bbc1c6864f0e42524455a800d02ba096c9e480a912560cdc5c2966509562f1c90082130b8e3d4c085925280070e341bd864f0e42585400180af03da05643708111004204945878bc711fe1bdc0fb974d0775049605781ed0e42193c1bd838d2c2a000c0ac811100421bbc370815b0a3626a43fd94f10a36135438e80b50af61bdc41d907b0e160b8c4568443108e01fc1a384ea82231c7433685611b1204942ef842903b213541088af102222c92108c3611e9a0e0c85c94f10dee1ff45b6952b17e907667a68b0f001a2efc5e3863529e2094c9034159815e19b40019615071a0dec327811b16361b7caa588ff057a07dc1498561024902be0019615071a0dec0938159161e02bc5c2800d09560d8437081d9272a4e920ecce7d1d02528444c84c8815f046c5c2842f0a9a0dec2a380ad25421afc333851f256e08440ed80af090d05660019615071a0dec36f8159163607642a380ad242907660018159071a2d7c1c6800302b22e3cb0a8b1b0a36193c8dd8bd90af218d4b9496cb1051056628d870b2c2a0e3407881592baa215442f808b15e1056626a871d0c9e2c045a38111172e1bbcb688b9f0af61bdc173883a8223146c60782f122c103c636f851b06f6151c05680f126a62c02078c0f12b7e374a001d615071a2fac59b8003174e38a45e8408ba34e53c2001c38d03da2ddc2169615157207b45bb815b0cda2cdc5e8837b0c9e1c8438581270ac2362409284f129e21ff43ef952b046e2ffc84594a129461bbc088929d0005013e09490a5009e2c1c045815926fa4a220acc08b26fa0762092c1270e16056c3138259055604440ac8125182252d211bc5df087a07fc8e2820d046e598488941d98a9e152c1c681d91b120e5c46e41d9957a1bf41a086652ce2165c1ce88d702960764106821322a22f72027d0a502520dec327804f0a9e15441898b1701522e2a189c08b056b1b7c28d838b0cca4a32027c129214a022c15a804f162e0e2c199404f81160dec32791af2c624424054837f27aa0b8c36486d506662d6c55e8b8b0cca42dc37e91cd0956234c087804f106e145c9769058856b04a4852808b06f6193c26a82b5235e58c488480a906fe38848558622856b04a4852808b21560e2c7108e0115da21740f6961f15f9022e1bd811b0a9e092415a808b001a46c4950963103da2c1435d8af30cca495c1c5842f0b8e172c70080b510720844244408b8dea153c18988370672022c26986e101350ce62a786b71cb64772189c8d3216d022e21684490dea153c38d838b0cca42dc70092a711a2233c42e87f110925bdc35486b309ae136418996150e16049c494892d01162ba483d83390b8e145c31a8511160a54bc37796ac86270dec32787130e22145c2e3831314f246bc9ea80a90d922a6c108851103964372189c51d13420c4cab1820d04261ee4af98821016a0fac054905916f90ad6124811b0a9e0dec3278b0b235e58c488493d501520dfc0068ab105c61b2436a8b810cca380421688632de6473441c8517021e084428842498236153c58340a982ba096c054421187ca4164241800d0952151c05691b12c5d07b62a392c683af3b0c2a2815f0aba1afc29c41298422075c15c964f214a04a458a8593157609cc46f412983ae158c852870306f60ae4108851b2c9e1c7426a81ed04e643040948765075a0dfc1248a9310aa2a82124c6df0b260b9436741ed8a36151c03581ed288a) (q (ReplayFast.packedGroup 6 0x84083801304aa45dc7b7814f029a0b9c37585790e3a13543c89093085a163c0fc858d006a0994138804309d610444258843105e230c990823f019252e44fa82738f32203c3be83b708f616b41f6427180420b9c009858d0b1e041c12a917721261bac2bc871d09aa1e44134842d0e1a159c22a882f118a08fc60a42698006041a12ac0030dd615e45aa84d50b1e16345bc83690e5a230c42184eb05ce1c7426a879104a31c345bb401384a6004a125c0eb01d214ba110c5230479004e00981070b12148c43788bd04424c9c11e823f86d24c62110c221046f000c5bc422186d21cca009c2e7020e42cc009800316f20da41108344802716242918635046e004c11ec10517a508de17386eb06d25b9c98c4221868217d2083c107044228bc3c38af084431624083829d0042171c05488e9147e4c14a454107820e08845bc837916ee2d541e0916d15310886517858920e223143eb876a820f148c0838213949a01dc5e99071042323143eb9576820f18d401080a90422041c0098a3909aa1bac2bc871d06020bec4c988450f2229c42e586f905e2282a108c5791ede262452e8859108608444c941078152008431a8013079a135431a842d0dd615e40838459105a210c4c984eb04230bfc4db870d14e1041e0a588f711f607045398379079a18d421686eb0b1215e404e81070086115428b882d1052210c8bb89932126040c17f854b033626dc37982950fa623a40d782a71c39041e04181fb06821bac20880c9013e1e643ca878d0f7e041c0b7884f0fd60c1c175815083830f3431a842d0dd60dbc3968221118a230c8ef882f10864c9c22c93a302de07ec04184110192474a054c63503fa004a010c0a900420704001803b16f107063ea8a2e8153008405486eb085a12c460c40a98042148c2c4810500762f4a010c6eb0042003431a81c117a633cc1b7872d118a477cac381f7001a0dbc39688bd216623144178bcd015229320f4c3752b0102a632294f1161e096c1ba80a905322e1404e9090838300842c48523020b01dc001829c8043070410881c10426259c4b584d50dd600845bc8633284a4a8cba78c6d23461cac46181fb07962194421856f09da033408391b88043259c4b584d50dd6000c517863703fa4c04010886f10ee21e41e583c722ee1e0c42687d92baa14a4276860b0866041c08285710ade033425b91b9107e20f43be879705d207a4a94822d04e1084e26a82110426000c517930110de477c4598b770dd615e438e834d1bbe0bc454c421384222de495188c310921c545bb42118a362dda0e0c4d50dd610b447a8c330ace30620b7c4d5079a264c09984ea8113000c04b407d8dfa22ea03bc07d011201dc5e680032c2a291c3328aaf06da300a03bd61506f2022408d800300ee2f445249589117501de0018077156a5a344ff4077800619040b7854f00ed05be1c38a4d06da4cc49c9833d177d01de37c82e500061c740b786bb0e0e4a84006842d03820844b4690b700ee2912108c387149a293c5e341c18bee1994362416f870e05bc2fb86030cca1b14526882726622efa0b7c6f9070e0b940b78a4d2662293c5df8827178d05be370968d216e44d446885c70fe235d439f966d1489022603e837901120e64abf40898006291c1b6837905b20b047b69615066d01f60018379059219d416c821103820ddc08d807d0dde24349508089096205bc33d83371ee200a4263416f8c8e1bbc16c875d0eb20d54ad48ef72ba24a741dc83e1011e0cdcad78f7100ea44a203ec2c90cea0b642f2836d0cb609347b6833700fa568c2a5816e8423070433a888717761794b468bbe83db1cf402b41d78cae10b419785808383070433a81d703b31dcc04b41d78236075c52481d900fa59d44ff41d98236075c52485d70dba18ac38e84b1085a0b24842865b112e2044424824b2aca27fc1bc955083af0b3433a82d90cb609340eb807d06f20cdc60241d78c5615e438e842d27be5bf20e0c11b0cae1d2433a81c10ee63b1c2eb88d310c24fc4abd800c838318ac2bc8a4904d210b44ef838b2b1242020d0c00314a504a63b48272824b09cc08d40afa94236f2035d6f7156d0086374924b09d5000e010964f000619d44ec806b0042000c33a81830ee64cea035c021000619d41bd87211dde4ac49d6825b0c9e0a6411f805101be038c3b991932a163b02010c0030cea0dec057802100d6151c2a2811b024a42fc1398128824b02bc03585450236151c001812502532d6c3e48b16824b15142a3812516221f245ab41258a8e1514657955515c901ae1bd8021015e000caa4945d024a01ac0eb867504e62d6c58b8bd709620d841e69001247e3fda035c06b0041049601080af03ae046a010c0af0042000c33a89d90a8e15145af87c916350446aea949d02ad02be0019555015d01ae001867500d6159409240af815e000c33a8111161600342a391b100d6196c1648b0527da1fb2088c021015e044429180030cea04a40d0855f00d50686291867515da09cc8519243228d04a60018675041e04941398aec824b000c33a837b0e42151c05691b1254201ac35d86730fda53cc18b944f29ba07040da81a08223000c33a89d90a8e2bc2057c021000610b43178111096204945879133112a20ac22a83cd015e2c92092c003022212c431784490e3a148c33a826503ea) (ReplayFast.packedGroup 6 0xd4644804500b60a7c6a280b30176037c06980d900c233fc6258c2b01de08c40518ce919a2099446640b3853e35140a281dd1026207401b80cf1a8203fc0598d50819f200c01a8c89008a016c20c8469045201840678cff03de345a0eec409081a35146aa82b11a2d03f640187b1006a32240ee80fd18d107764098037038300d464480450afe15f40c381731856326404180ed0eed02ce01a8c89008a15fc2be81ad036e326462580ed03f100d60ee90eb18d232cc01a8d3d0afa15ec2bc811f016635442b585691a8a35246ac84ff1a82012420083fd103e20743e683d108920c0c4288cff1aaa08d43a940b3a1d631a401a8d3d00b615e427d81bf0a0e352464c8d4109d203a408a4035838233fc01a8d510366072c0fd8cb2806b00d46a280b30ace3522059c0b303d632ca0f8c56b1aa107ae01a8d45038233fc2b5822c816700d46a2857d0af6069c0d78c991896081c27f8d40806b00d40598d48806b10741098035006600c46348c2b026e03740284035806a355420981c119fe08d40ee8cb3044a085201ac1dd1966070467f8127182e08741088ce903e2350401a82250462345c66881eb0b3616e41de4035806a0884668802b29f1089602480cb00b615f42bd8224845b35440e581fa844300d40188cd1148630aa0f8c3b90922118c0f8421d83ba32cc20282159a82141c2b48d5083e30c8c2dd81f12456116a109c1c119fe0774659821119d208ec68b4211854a312c0e381fb874634e20fcc0870eed07760e08cff036206bc69c82a9189505be122816e838359a468b416f883a038c01c4165881615f42bc84e907a503be116822f19fe002c6aa405b80b632cc0968c89026231a40778d1680b7016c68b405d890201e202dc33700b63524099805c80b7016c644812b00b90586041814f830e30aa0a6c17319310176634818b1a99016e186805d00b615fc2be857b09fe35041f588250f9e085467483211a2d048e32b8659175100860108bbe812f07741d440418caa503201dcbff24ea3052009c0130076025c2c4807f0081048625d866d0c86493c901407f8e4e15dc12f826102ba12ec33686430ac201fc4b48329289e0bdc091918f186e4ff2020c5890026008401d809702421dfc25d866d086a190c3b792030d32091c0a680410a36305459b8ab911d9053643f9486808340246cc80408243151c309944f0ac225a204bc02100261bb40908547012e053426a8161029e03e20b0c7871601053e1b681fd10b621648ef87e717b60c2c182894109d21ac49548b36829b0de4b0a833727c9025e00184d50dda28fc53880f90a360f048bb80971416585450f412180421bb40098121029a2ea483886330e5a28fc1b4802d16010536009802102424a8c217802109aa004c2bc871d01f2216c42f91a7029a5b7c539414d805a53c459c4121917a42cc1088107147e00b4a788b00820f5c5445e40978fc62114455920509d6163c38a40858e3a0d3a01dc085002602243b78097005a2ccc59c8b370bae00ea044c7730111021604295550f0e29b2042c0210dda02140018c130c560b9c1a0877f004213542c4857909962ea41c182531bd60b2485c860d0ffa1bcc35e95c080431624291823d00422c3c37580858c660da41738383218500860108523042500860168013820e004c0218b0f2212010c0068013161e041c0108ab505ca148c03b8bd30c6a10b44d186eb06de11bcbb288c5118622f4464882f0fce45dc406830528ce092c0fb81fb08b2115420880c9010a2f3433b9739075d021604e825b0c8a4782021c04311d2041c0a6816106ea096c0018043085a135401085c70b1204841779269029605947b7885b010a54ac5d48645043a570460941218dd6010c26a83cd0042041c0a6814f09d613bc1ba825b000618d4216871d0382175c386812102de477ca9593270c8a0bfc4a68c128383041c0018c150dd6010c0108107029a053c6af826513de07020b7c6eb0af223143c9931905ca2b7a0a7c37504b6000c1e68635085a13542e386eb0af21c7442588451086477c417952b22ee230c99393210c1e19147b781f7013a052c148926927920b8c36482ef0f2243842df814f0b921bfc56c414fa4f630320a6c043020e000c0098b390042252c132894f038102161e686eb10b6216442e91df1086231c99384ef06024c62021c013020e008457880430b1e162c0018b790dd60dbc39688c30fce4d048848a988087041c01086eb0086210c4618085000643fc5bc40858c6608da021c6eb00062de431980432e1e1652021c00316f218cc26a86eb09de13ac2bc830105fe1cb44618251136d004e08380210dd6004c2c68043117a021400193d916f1021602188bd108a20a401080130b1e07ec2c6803505ce041c13286eb0b1210b411f822109aa4c844c9816f09d611540648301082605343c487972972027c0429536829b000c4fa40438042004c2c781f90b1a00d408382650b1245dc12a842d0086268c12b822106d208fc65591dd118a05340a784d704e1095e02189a30042041c00982552166163c0fc858d006a0b9c13286eb0b1215e438e82690f22135c26c8525044210b41738369047e0d2c462825704e320bc3be845508b21e64064809e84d3268c21691770a461abc11e823f0a5e23140a6814f105e115422c8411019209cca5c404384d2))))) (q (q (q (ReplayFast.packedGroup 6 0x2e448e8ffc817301bcb3d900900923a0c0088e5d091e02ce80785691de2403407080b32729028eb3d90090022397402480b91d0501beb3d900900de403c2b3900501ae15a477880491d06004472e80e7025600cc02295630f6a1ee43d580c321d2028cafb81088147107405140c3acf640240248e8300223974073812b0a32042205cc519272901beb3d806f036e48ba051c2291f8e050c028406f81ae1254b3d80111cba0124741900d272a57dc23090d480bb01247418011272a397202dc4030b2100ae230805b099100460158ef100ba01bc755900d00923a0c804812d008a06546ee8031018a020c917801118a24e243da87b90a461e5c87482db2976112413282cb0a923e3485f915b202247043bc406f82fe403202ed00d1de20124741817f1d5603b402e84f71ffa145c2a5812d18a21ed43dc81950f2e1f044108ddd01060b6ca5d938902a2112431e8523049e152485f881b1ff6260c167892515ce21a202ecef100de403a024c049201e017477880a3027a01747788049201e15aca569004806b031401a8ddc811b0ec4b04406f8ad615a48028d072011017602e900900de40140248567201d01be02e9009009203840d38eab201a06bc0c58e5d016604cc07481090f5a01bc024900f035e023470f40b3abee074c20e846122521324a978f12811b021c3d187c311de546202ec05d084631640d781b11fea387c04682a900ad02361228fc680bb069c75584ff1ffa01248079005080606bc70f80c3231a1e9c02e87a11ff60ec43cb900d031e377408c960880df063c6ee404983660122030c26502cd01267e3813b21d6397427d90090a0e3ff420280491de204d403081bf03963aac7fa80e9074648bc7c6816f02c63fecafb9011022a33bc2ed832480c302fc0e48e1e8023102c2098405002215a47fd90111ffa403c2308c1d091e28a48ad96a9098d016e02d8ddd09263ff402280ed02261ee47e382b100de404402b82351e41016e02d818f2019016e02d831901a2023405c8495201e3bc403083d5014715a4804406180ae3bc424a900f092e5ad42b4900921a22f2202dc3191aba016a01acd5d019a032c05f90051f1a387c01a831900b709dc143848d294900d6066900508ce4032015c18b20190046202840b1ffa0ee47fd4009806a322402d8c6901ce028c6a495630f6a00ac69e80110af6018423c80091a82033ca288c2a80c315f42bf80351912016c63480e700c201143bd802b1a7a004420e859d185602046a68c4b08c24f0a051c05b0022036405980df1896028c0158d3d23ee426206cc0b3005634f4008950908c23532059c0d91a8200d4644805b18d215f42bd847901660fba06fc57d0afe00d4644805b18d2039c0308045014630ac0408a2481b300ac69e801127ea3532069d38d0a6d033e01a8c8900b631a407380610022011423c8493189602f404080d28147016c63480351912028c059c8150f7a226a051c02b1a7a0044a288d4101463554203857d0af60fa423c859c8147004406e8d17028e0a0202dc05b028252b4008405b802200ac69e8035191235246a693f51a82101402d818b102a32cc3de8c51016500460088061806600c40308c688023351406c8cb303e200446a6817f18d2028c6a48d45006a322427b80ce802332640088083185600d46448d45005634f46a6846b032a54bc63480cf819e3502008c0d9196600d464480ed008a15fc2be877b00221ed43e2813901b232cc01a8c8901da351430386b30c1215ac0a88153220a46ac29440d9805634f4051844f1a91033e2be857b0755028e0518cb31a8a033c634803519120364076814c81b335140518cb3019e31a406c817302c2326206cc035191201142bf857d2ac61ed43bd8031029d034e2bf857d17c5033e2b38d51006a32240738033008a15fc2be889b0f6a1dec6a6818f185602040418c4b03863262051c56d1a89016e2be857b07d500ae2be85790056033c6a4840b02ca0f4463480a3019e35240158d4d02ca31a401a8c890af605fc64c80ed01a6016c6a040d3aac64eec167405b81a600ac0678d4902ca31a42be857908160f442248d4d031632cc01a8c8902fe32640768037008a016c2bf8e03082e4a4462584c9185636b404380e30ef61ddc67f87890f2a0afc3d740d38056033c6a4816518d215f42bc840b07a211246a6818b196600d4644817f193203b42bd84790012350470194d31895033e0678d45084649b468b40cf805615f42bc840907a2033c6348d4d08a630ac0c78cb3006a32242be857b193e35042b584f71aa1033e015857d0af205044a38d55081a0f44a5680a2816705fc64c40a39a8a114c030cc2b032a3532015c8130f3e01841ff840b081210342008d491a8a35546a080a319fe02cc63480cf01ae03746258c2b2a320a9423c8ce929fa00ac7fc40b38f6602ca067c2631a2d02ce01a8c89298e0c34aaf8d16814701842008d41081a35542048d4507fe204c3cf86951a9a51849c1849b08f230aca8c8c4a80c3028c65980b31a92018406580cd19fe351417a8d1680c300dc40180b31a9200d4644804500b6018411490f51a2d02ce0518cb310061ec401a8c89016631a407384e92ac102ce40980a3196602cc64c817f1a9902ce3d9803518a23222051c813006e03f40518d4909d2070463440a383ba205c3cc8803006e) (ReplayFast.packedGroup 6 0xae40b182c90cde3f8c9cd8a948423003c001802116c9082e0078aec84131f2415c41f18dde429495091e917d6000c852876914a6021415c4133a14a151c4868b16821356841d18108826304c40998ef883d7003c58541d3801e2cda013c6ef0c8e009a0d0c00f246505ce16c87a900ad058e5768a6716ed04a600782b880370e9400d40eba03e40942b48efe815f0cdc7f74085849e0b34a78865b03a61ff2020c57b0cbe0212013c8272b625992010c707104d005ea0282d924663eb2007c01701d6003c444812900ed003e07580270042005c0018029008207ac57d836d0ac6429416c8b15049a0b04333871d0a9a10bc1c98f771f122c7ca508899066e1cdc39d8fe3024e537c12e800e8083005c01380210082000c0148a0f095e158c85282d914260b242a68fa1015e3dda020c01700421b841b682cd0c62010405a87010cde0b34a99837f110903ae00b8173002e00840138761000600a42b188df041e07bc19b8afb0a9a3fc2013c38d002d00869b69555002e00841c6800305ce1c7c1a086e102c60e6c852953314a253c453184d525f5008600b800300421bcc37c86f72aaa009c1cd8fe310e219bc5314027871a2812010c003002e1b84aaa83bb11fe4e94aa592b729e20b1416385c703ee0af409887fb2236232c2f288f10bb232f4075878e802f005c37a88dd002e000c8528021004e284c8558a10804f000c00b90a5041242ac03b4021ad1a005e01086ef0006005c0a6851b2e0e1c5437986f70b8e446c92981f7119a0f140d088872c2a009c11141a18a36429437081a1163602d46e995011601068637088fe829b000c85281a126da293200bc017214a053403b820a829b22b43f2814d078a211c370820703e1082e00b87dd115a1f940a683c5108e42943708b1b161e081e28d840e829b008437780030dc246a477b81f7029a4814824830483e30f044569097214a2b04b0a94f11635005e85286b105ce0684b8390a505ce005c0d0c077161d005e45b880d115a211c17386b700421bbc00186e10a3613ac27683c505fa3bdc0a688eb143e005c4b0414d82ba42ea010d0a5020a000c0108013029a0f0403596151389039e5b78fe081c7038c14592751dea039c88d40418dee01020a7c6ef24ea009c3b941058342041458b8b11040e2c6c0f880030c821da43358a13029e07f408d8f2f0a36422c79f420780065a3450941058006041410482072d1a2f5a104c077056a294a103c10506f201dcb46916d03fa0db42bc80b30e360cdc55e8f290dfa0b9435c820b10ea13949668fbe820b5854082833706f2000c0ae8399279242f4abf862505b20824722818b02c904160ac810483434db40d082070006243c52b4207840e000caaa8a50840f000c3b495730236164c50041fb85ae02520f8c1f1162d07e615c844d16b507c65888b151262000c50941ef85b2189402b40418b9e01020f5c00314310796115807683bb0e1440041d38c620d7c13741c18cea0b620d3c3792c6d00be21684d50dca00bc396814b118a230c417884308ae597c27641738aba057c928416f9cc640b42749046813302640e841678546386a0b2d0cf1dba0e841d18f6c82c70ae45238a190b262812069c4bb01a5058637a92611d8d053e9ff91c10d3505362f2801314ad04ae0098bfe823316d44e6404380862ffa089cb1b0a9a2c02036d28924f101ae00e8ac500d62b24036838d159501b6563806b1592429455b90ab155501ae035801d158a19ac381856302261d9a035c06b159500760368acb003a2b240488a9f158e0464aaa8a7c823308ac55b90a3155500760368acb0232007454f411980da2b2c08c8ab70a9a0bcc8978a7d2c9e179208cc06d159622241798a7c80db01b400185e5023229f42268a8f0c9a0dc2036c11914fa2b24036859e82331d2433a806b15920de400185e506da04563b9801080db22f4839838b28aa2b1a035c06b14fa01b408a9685156d04562a7811506fe392c555411580d629f40ae854f00da46bca9d85e520e222f4839919b2cee2b0a036c06b14fa2a7c0368ab7228a450c547802d111d01b654f806b14fa0464036906f151d01b62a89249117a41cc8ba837f03e501ae0368a8f023201aa036d06f00da2ada035d249117a41cc8bb82ad153e045455b806b0a9e134c8cd8561222a2b0a08cc6e5155504560af82ad213a2a7a089c39914fa0dfc4764109873e3bb207fce5f06023cda07ec36f002103be33a91d681cf1a5c17040e186de1db400840df827e583206cc643083e109c23640d78c8611c2068c27b1c4901ce2b08072819f0e3c17686fd0bf901ce1fd80732a0d033616c81e481970df418f801080cb14c4032408f8cde023a064c4bb28b5030e0658056817319d427040b38dc2419a051c71d1ed101be600801317d9017673a826d1b6901268e38e6a806b153cba8402b8ede1c0cb3e401180ba004401a8ef08023017405d967b00923a0c0088e5d02564e5480695f702f2063c7558ddd019202f48028e1f083a00aa02ed67b2012012474180111cba039c0378e1f00ba4014917900d02f2063c7558ddd2ac61ed43dc87970f4a3b24255951880bb01bcb3d900900923a0c0088e5d0166028c02e84a92cf640240088e5d2bee13a420e859d201a11842648a6101c242fc863819a814701bc70f80491d06004472e84790146)) (q (ReplayFast.packedGroup 6 0xc65d4257800639aa12ac003063d09460018c8e8157000c055424f8006431a126c0030ca5092e00197108493000cb3e423f800648e211ec00314d508de0019228846b000c5c6423180061dba116c0030ee908ae0018770844f000c542422580062afa110c00315fd08760018bfc842b000c537421180062dd2105c003174908260018b348403000c5f441fd80062c620fcc00317bd07d60018bd283e3000c55241ed80062b7a0f5c00315b507960018c1483bb000c59c41d7800630320e9c00315ad069e0018ba28347000c5d441a180062de20abc0031825053e0018b30829b000c5f6413380062f92095c00306f904a60018548824b000c5a2411980062dc2088c00316b904160018a9681cf000c57740e3800628b2066c00314a9032e0018bce8153000c55940a380062ef204dc003179502260018bc4810b000c525407f80062c3203bc0031705019600186f08093031c8e94043a94a066a020c0030e4a116c01f81710486098418d825f00ca285c264403b80061574329401f8086007c01d909f140201044ff403b93fa000c01d866b003e2824193950d2d360dfc4fc8a01140e040412983652d92431200fc03b13fe01242a1801f1401010601d801f8082000c26a8a090dca000c01d801f140a19ac217854d141254343e589f88093000c4ff803b141227ec2a4927b117a42cc44494f113f100ee0018a0b0092280449b89fd141200ec37289fe809327fc0018a0b0a9e282494786f5140d010e00f8a04808300a44fe403b80062824156906f13f5009e88088c510c220dc316854d095e509484186b31275007e33a801f0043000c8d6401f85be281200ec0030091005e00180ca8027000c60490170169003e00187710199000e00e838d0252004c001800f1492003c00f85470026000c8528a53003a00a42b180170a9a28ea00fc00f0cea007400980030052158c107801f004228ec0d0862f0221008600e8013000642940928a52803f00740098003214a266200ec013003a003c0018a48803b009c00e801f070a380442e854f09aa382c29488cf0c16425c856401f8026000c00f800f1435007e4ef801d004e079400f83790026000c010864d0a8e2434821838b1c022174aea807f001e28ea013c013000642940078a52804336ac4fd401d8026000c0078a708027004c00e814d0026003c0018029214a01dc5858b8100421da40948631095e1a22010c89103ea04a200ec013003a4294124401da14a01dc0f54013804e0074001800f0026008401d838d057218c41668029273604445cd9619154500862a38021007700ecaea885b0fae21840208335057101062a3876924ea55ecabb8b20807700ec3b4866b2af608042af8afc80770db42a3800305720b340d3800300522bf2010c00300420e3415c941500522e4c77a808524e90086173824f0af61534aea8041137a217c31886f3234e0ae4b97836680270074007836d0a8e009c0018729004216ac0218013025600ec4868773166e0b9c04d8ba72baa217c8d380888137158490e84f12cce089a044cab906cd010e2d586ed06da13542a7821503ba466c17582e911a623444678881061244fc08c809a8043009c00e800f0a8e0db4010812b1b56000c04486f3014636e4021957b06f21dcc0548f3103fa277c56340a9919a4ffc8f540438256000c33e88d3119e477c89f95d50085028e68f89df1b7202d2044c54706da0084095854f09aa02247808bf10fa255da044c6ed09aa000c2a78dab0146133478082e710de010cabd877300fe277c551404395fa581c6fe40218006243493a8773008600843768c0b016a0b9c051404380061ac4379814f181602d42a7835a804f00742a38027001e000c8528beb020a243493a8b170ee607740108bdc804f42943a4800f020a07c4099401d803a42940078105004e010c58b837913964294007810500862c5c1b687732e6e2f7404488d7101a42944ef9393157902265f5865d22ba277c55e4043a14a003c5ad80432e6e2f740ee876917d5010e0078208804f42940078b5b0c7a041400190bf06f22c5ca7887fd10c2009c15c81f9059a055c5f580291715009e852800f29e2469c46b87fd105e2d6c31e81052e6e2f7401383c527222e2c9218c3117d5009e85294f1020a46a40fb86ed0ff61f9c4a0401d804e585400e40278346007c01381a30c7a10b40e9824f01520224007804281135cdc04440a98e3a003c605857b09e2442ca78406b8dee5c1a013c1a3003a003c013876911bd009e15c84b100060b342b1802905b2131c0738fa106c6153457e401d83461354001801d0a9e5bdc42e88d5001e02a46d5806b2336075c15c8027159d00760d180a90c7a10b438e801d071a003c0018bff15ba009c22f8c0a803b003c15c81a3000619d425880e3059a00741b68029098e0b64073cf9f03da3e0a00ec2cd0cea000c009801d06da4e6c592837905b23db48f18f8281c7068c16684b10cea0db419b800301c6082c8cf80e6841707b47b640e39fb6038c7ba41a384161bb41b684d503460de400889cb0ee5068e007821d16d608441ca8b770346084a10ec00f0e3a08745bb88a5244e2a5210ec00f0cba153c543821393be2a52105c00f0416084c10e838d02c50876127800f00060ae40b18b6b059218c40148513168508562a78e048427082c3c38211001e) (q (ReplayFast.packedGroup 6 0x158437a809b034d02ae0538383029d01260248010814f277c0e980950266029c2b1856102ae069c37e809b899a026a053c9df03a60284053822b0732593c16c823d1f29029e4ef81d3012a04cc3b181570712085c04d40a1812a04cc050854d034d028604a826d0496055a04ac15f0142156404a84db1272069c83781190956131c1554095812a057c050c22d2275025626d81570aa224e40d340818ffe2174aea809a8027004c044406981025d2c04f40499f9a037c024836f007e0d840fe814b00fe388cabe826e80933f341af803106aa0914024820301fd01261af956d2e8500c602b80691bc209ac7e6835f0a763bfc845901f0286078c0189025009206bc0d48e851d5a04bc2e891bd1a7d012671282a708fe120450a901b202a105c4ed40319bc200c4845901f0286015c0d681b703663ab4a268db11d0a04bc1628a1500920ffc4ed406986be14ec77f818f204501063818399049100e601c8e31046100e60ae8341007201040c881b9036a063c0d88219066e3aa470c8ddb1cfe36c405e80ed02a21f143cd833b0251010619b8ee702ba3aa401c8341008201a47f84041866e3b9c0ae87270a9602542b48fe11fd2341c21180410332119ca3591b304ce19b4347860080d307340e58e191cfe021c07680f502a1010619b83411d523b9c6ed8e590106031407481510f8a1e6c0508449025201042ac8ff10ad23fa4a85825a80833f842ac80948073057401c86c906ae06441ae8261235e07cc0948041019207dc06a91f88083075428481ce807304248d7815d2a7601a40ed819103c60d640b5835704e6185c30f862703ee1b0436a84a9203a010405583b9211e04a40598121007215cc4328781014e223c87f40ab818e0f0a04acff10ad63b9a034c09500d2542c098406982ba46bc0f98129012a190c19b8727024207dc97183590daa01a4055845b0cd2439c09a86a31d8104d628592cd03f502560ae953b03e604a4321821f08920cdc393846708ba04d40ea80d3012904d619b815d1f9a3aa47738f571bb60b6c3cc87b718a20abc73f81c91c3104c619b8ec082131c0c1cc8f50814f0cdc037838b1f99014e1c1838b03b900e61b7823500dd00ae1b080e6800b059419b816500560c3401c83a3074204eca888f8b278e3d1c6e380c50062001419f82411d8a079c02995c9021204d42b4878b2842141c7c040538072059401593c700a606ec0cd40538742059a015c03907420e8c6e38e77025a031401883a100220e8c0b280531f0a017c87a833700563e2c120823b061a13dc7628f471ffe3e02029c3a100220e8c28b856d106a3e0c7c380a71d3e04c47c5841300a504c6348822c814f0e8c1d0817f1c8e05242748f7f08c2093a029c12d008a031401883a30742020c053879b29c243a40298f1f045e09944668f46814f1ee43e281390702348a01cc039014e0e940088165045a0cdcae18230814f015c116803902ca015c0538f8f0d0a0cdc7f18230818f118409440a79efa015c25480a7045a45248a095a704a9029e02f856d1f2100e67748165066e00e48b682548073059419b830d113252840538e3d1d9e36ec06380311de63d6c87a8039026239bc1628cf4814f0594053825522da0cda156c9df03ca0dbc118801106ea29c40f283f7268e2b7207fc0ff00210aae115904e854b22f4839867c85470dbc1488d60804b21f4230802502510a7e42f83e684ef0dbc402411382260dbc01d801f0aba222439180170256057c8378ad506fe48dc46188c90fce203411683370dce4bbc13b81db020602dc2ea819a8227044cae1802914662944257865906de189451b411394a6007c089866b106254345094113845a07ba01ac0350225067e0cd8467033d0a7635392d285330d9433282931ae222f4352872e852f0d9490886b510f61ffc42e85fa847f24644678369269e468484d41e983d219d4116823f06ea03f214ad27d21c907a633a81e88527094c1c886650e990a4689f87811c0d0a2e42e88c71af909ee12f811a84b308b43b141f7a3f20b741ee41e9845a0c42073c1f7037a2bc407384db1272154457040e781ce0dbc0f481bd15e2096437a8aec83d307a4073425981ce06f457882590e960cac46741f781ce0dbc0738ae5001a07dc53a81bd15e209ec2a5855315c2362405a86fb1b0509ee572800d01ce06f4578838b1c9509660de866515e107de576800d037a2bc407386db0dfa4084b8341e98dca00320dec0e703d22b9426d815f001a496c53a8d7d11862124b828aec82db1c0c2ae872304da00a434385ed213a549412c816d037a0aaa0f4c0e70ac62bb40f486db0cd62244015906506fe29d437c836f14061cbc46187e70fe2212413b83152e0e4e520f4caed15d609b457080e70db6009a0acc14d06de056452b827b06ea0454145814d02b2295c13d802d16be18e41b786e70e5a230c46487e7101a07a48848ac083d34d041d381f7057a07a2145c15914ae09ec143c37f235d09ee58d8253163605341b7827b215a469c464827d9172046a13dc383163505660a6836f04ca0564095827282b3277c0ac811a84ef0b94183427384620042138ce9501c3049c057400380060382015c0030055048e001812280df000c037426f80061dfa136c0032b1902e600180b8807f000c01f42698006297a131c0032469097e00186d284b7) (ReplayFast.packedGroup 6 0xddc01c40bb84aa02de2b1804081674cac45c8b8080eb4ecc1ce80ea80cb0664146803f04e5013e11880de807b538c00880b9002212c42578125004b025410f40218ac6008410740118aba04d4a0f8041002201940598025007e0c3c76d402580ca25ec26d81c7016604d4acc80410022057c03285230a7214fc30a81970332009405d80750256099409091c3009e02dc01e85691bae227472b40b79ca622746ea404f9d4a3a6c2b48ea6804b0044059806502be14fc21c8025009e132420b941a816704d4acc8336804b0064014401182be41b40af801103220862008c1910166057c0328135031e062c008875f007e0e6c19b8fc31f7e393c637802504a204ec7dd828f03623db40da84e91cfa3f140608d4280231d5c00840b3826a507a032d50b0aae0194428813d028a057c047c44503a1019609a80b302aa136c2ab941f259a542c12683992d3605b411e921f2e6a5a1c222803f2306075416b80651f8638447dd80b71f7a54740c78dce80cb0af4b9a824d04fe0644b2081d100ca13fc04784772a96039c05a8af314ee2bdc4368afc8167155c26d86272ad1028e118902281433dac81282af1c690026b2780038146000c05080090436000c10080cb09aa44240f58d6d03f6082a004c00901461bd400180a122124f541718665050e447c05988d1044a1fc4424873f1aea5bec10681f90b8e0582059c665066e1bd4370911f11a2233c3f888490e22171c059959b007234a2059c0a90e7e35d410681610111002605186e10012492445e9073050e48c2004c003014200b4004800c81430dd4b50824305de00e2004c02d01460a1c37a871b06ea4f5417185f901420024b4196708147086c0f291090145006e37c82e524de031c456400386ea0254001801a814707b41e081f48037025401683752a86006c05180c9029a0684216862f096202cc08881d7221207b4b7d88b3105e218422b8679210a027409182bd11060a548a84111a0d61bdc85a8896816702540d084b10b8e173c0eb9305053602ca064c02d0036028c32b8169022203240064169a35e195c016801b01461bd41bf911f11a6218416496fc814702540f282010422195c216858110c207a4b7e401b812a0dd408a96a102d22e8410c86c10d920bbc1bf854b0146079410881eb0cae18bc25886fd00364cfa051c0a3034207d40f684b10a36421c93740a3a8aa234442480a3020a5c1400640a3a8aa234c4308331279e4fc405185c70b9e192c943808881fb0dd401080fc802300fc008423d82be04a2117c231226108b6aa1837684570bcc57a421f85e6039a10dc36f06ea09ca10bc36f265e4b52086c10d0339081e373836f054a1cba04ac67504b100ee33a8094801f19d40074039807200ea069c0d3007507be33a81ee81af035c01d409b813600ea08ac6750229000e33a80028033006401d4203863a00ea0fdc267007507de7e9803a83e74a2c01d41e787e600ea0ecd217007507568c0803a83a719d489e41bd8bda00ea0ddd6b5007506a674c803a834f25a401d4173843600ea0b8d25f007505ae1fa803a82cf461c01d4165ac8600ea0b0d5f30075055e9fe803a82ab141401d414f898200ea0a5d21d00750526901803a8287179c01d413b8d2200ea09cc66d007504d6335803a8267191401d41318c7e00ea090c2d500750466262803a821312fc01d4107897600ea07fc2d3007503d6261803a81bf1a6401d40d98d4200ea06ac54f0545032628d8160816704a482640ab8dbe081a050c36f0221026e21180d8811704fc8254001800209b2040c38904ed00ee04d808106de0284040803b04da2dfc2a6912f148e593c584808b053d026e01d80a101022f342a780ab1612277c557809b0522233c8af40a786de09ca01dc0a1023600ec040836f016608ac00880c9068205c42ee80a681930284186836a81670204050888901662c2201dc0c909b60284040803b155e2f344ef8b09070a24e411f855116fd00ee050803b155d0326050811a818f1c643c0829d114102ce41882b881430204372836f0e5e230405040ab85320202050c08106de02cc05580a101021b9439788c5106e20bc444826d15f6199c2ae85dd0a46020438c815529c61f140de84c7144e1e6c31c90350856115c6c390b11e4502ce05580810dca02cc58a826d0e5e041c57d40b384b202ae04086e504561cbc00888bd20e6031c055822b01660dd433e81ee81572c54599854f0155031e04086e50e5e22f483980a102961774055822b0022029e115855922ca14f484e913d06ea05cc15540a181021b9405085dd014e08ac39788bd20e602ac0b88ebf1d7a14cc89640b386ea0762055d0b71665029e05088890aba09b42ee815f20de131c5138eb28143020437280a109aa029c26a80810dca1cbc45e91770a5603e42a5854f0156277c90440ab81021b9438c826d07324ee44ef8b99244e2a82053c72f117a45dc29580f90a9e2bec1368b3281432c540508129005a07bc12c822a81430204372872f117a41cc05090b717ce158c050815d1d75028604086e50e5e22f483980a117ce457c4ef8aba8143152c020409b86de020204ac6510e2e323423a40818102029c1b0814e8103026c053814f012a04cc050826d0736069c0e9808124210286053814f01422c1c0ab409b8572028404a8133045a02acabe902502ae)))) (q (q (ReplayFast.packedGroup 6 0x1a473f824100b90096000801b032209cc0c7818b035a06dc0dc81e3046200946f98e5f1c7236cc1a180ed017a0aa47d780570f8a1e6c15780691cb208ec72140258002006c0c88273031e06b40db81b9046200b40038df7004a00a2016c5590002006c0c88273031e0784118889b06021ed43cb81290892005400fcdc12096376a00dc001036e06e4118801b1c66408c000823103663a540008231035a3af404380ed005a09cc0c6801f20ae558c3da87970f8205441a08ded017a009c04f401f836606dc0f084f7295a0d4200dc001046206dc0d981ad037206240c3801b003e00a40178eb921163aa2017c001031209cc1188e95005b021c51a80ed0f861edc1c38116805338bc8458e18803f00041398231003e37dc6fa80259b62007200fc00104e608c475e808704e2007651a812f0f861edc69f401b8002028a00cc36f0039004e00088512e6a013a008c15f0ab60062003c00104623892000c003026a3f8c000801b000e032c004807f01520e041b094f1131a1fec16180888003001c00d8003026a004400f8009046e080410484d5064e3f8c1bf81eb04a60bb4000800f068a1bb491387ff002621740b295d50415000600d8007000600440048209026a3f8c0f582ed04a60c9c1bf820109aa08dc10e86e900020d7c1a287fb0ffe489c3f8885d002657541058269057601ca000c01b000e000c0088009041204d47f181eb04a60804000820b2baa217c8d3800f2209000600d821d000604d400380110012158c000800d0252178c1e6800f1fed007e00380090dbe000c00d80110052009400f402980521fec016800700121b7c00d80030022009618685930df25c1412f83371156135401282e51a5a0004094402d800e002400d8003026a0c9c7f1837f113e089a014c0070012006c001813500222124b828091003e0c9c7f1837f04be089c0f88e0d113d007e001801b000e002409a8fe306c2089a003c003026a3f8c00d8003026a0044014801f2a1a09ec00380852cfe01fa003c0250b26001c1058e0d23f9009610492670441007e00d802903e202a40018011044a575442f91a7003e04d4193950d06fe0d9c113401b800600441b7801b248600041da88c9101a230c42487e7118a20bc0068639025200b4a2b8091007654941bf86e7066e025c10b934103b615ac2b481df004a4e8c01792710276266c0728fec8077006c2af80030022515c0008129114500b6001801102360dbc45c88c31092006c01d80090122515cb82802d162d00ee014801b816e006a015ca3300962a7200dc02b00362e044798afc803700ec373802b000604d401e8af30a36135400d8fe314ed00f61b788c1265500ee0158003002204d408d8fe30d1900ae0158003002204d41938fe306fe00ec08d804d11862124b8288ed14f500ee0018135064e0dfc7f185630e0600ac36d842f0a9a00ec02688bd22ee449483c84d315f229e201dc003026a0c9c1bf854d06de040487c829e8057000c008813500563f8c016842f0a9a00ec55886e509aa1f2a01dc00300220a5c016c37311522af2015c00300222c5c585854d05163c6a013c265002d008621f855518f1003e1b08208800f007c2c98214800755540108007001e000c01095430592196c0308007001e009c0ee8053005600b40fe803b14d2003421f96fd01e20882016c4d50a9e042a015c42914d207f421782210c1610b42a7800d25fa02b446987df056e0a9c2b08dee804f001c01380772aaa01fc04a81f50056277c0429579015100ae04a81f5005a442400680a91a5e229a013c0b9045a001c013955500fd009e05c8002800f0084053803d0056001c0138158814f00ac003836f2ece22f4839838b2ddd00ae003836f0c5a1aa49fb86e5007a046a003c03d00560dcc055802106de0454aa1803d005605643169767118a22f43ef9073071607bc4e0915706ea152c05391511b120834003869c815700f4010802b02b20dbc1b99767117a41cca198a9d13be08aa053c7f7016900ae010836f0c5a550c08a82f30e6223144618861108600ac32d8377059244cc02b96fd09520a14141800d040e2c0458792f1078a02ac59b403d814e00ec00684b106de00f408a9543014e00ec132815f0a46031c16880c10332065c06f8eb511c2379a06fc1d314d103268c28eb88183057cb4880c0818f0dbc32d8a36807b0dbc316803d0969029e291836f014e005c09595430172538c01e811303820a6c1668f82814f0254116403b967e02b421c85430e4a057c50b87c70d7e1b1c01d80ef021901060ed819f05f100ae04a954301fa0dda012c1291fb5003601580250342158c02080e7014e04d4832800d0421029e01580250342158c020955501cd0036082859300190096012802b116a039c0538375145e41c4464880d018e502c54c40a7804a029a063c8b513be039a060c29b2099023ea85808e804b00341b786e5004a004439788c310920304b8288bd22ee2d6c26a80f91686578c43d80e6818300941b7800d0dca004439788bd22ee04d40488fe315125754546402b8182233c3c080c7005503060608665071645749188212818f1b9c015836f0e5d0306073838501ce23b4015c0c1020a00ac03e80e28057030408282e50dfa0024073802b26f503063a489df02c6039c9be800c817702ec118825522da0cdc7f7916d0462) (q (ReplayFast.packedGroup 6 0x46c1b7801b1172277c45e82930069006e11a85510a9e4a0c004802a802b006c2a8854f003a00542b4851b0102046cb4f8a9a803b000400d855106de000c036969b2d3e00e455180cf15f900561b786f50029006e2a88003046a5a6cb4f803904c50056b5180b2800f001c00a801b000200ea00dc001002a08c46f68001000a08c40ba818d04e600b4017802320bd00560008007046200540c78183032a066400d8e73000208c40c78ca51dcd006e002810f0086074200ac001046236fc0f08191031609cc6d98301003d001e00080050462076c00a801b000e00746f78db504f215ac09e94ad1bcd00760008005046200942b5803108ce0074746403180020664139800502520a3401f4025800200141188e97003a00040328128803b00040cc81830462000c02080ad027a1484a8b81a88037000400281db046244c49228423285a3a5200ac0010462005400d817f02f637b200dc0010462001400a801b04e6057c0ae801d030637bc011c3610069007600081db000a08c49229131034a108ca3580ad002d006e0c281811bd90056000810f03b6001411881d1002a09cc00d801d033209e48458dda803b0014adb401b832e064c6f640158002076c002823106be00540218007248a4264898401586be076c00280430002076c1188003000e44c404d94b4800f076c0ca8def04f215ac6838de6800b0004118800300360014003801502fe0654012801d1b7e31046f491d11b6e00c407a845d08c204640768de3006e102c01191e701a6030a011c12d008a206411480631bb500760008007002a065c1398003046206540128005003606540bf8003003a00a4011803101ea04641d28ea90512015a00ecf0f1d3a04bc01880831a7e112400e87b51dfe1e5c0e6920f2a4d00a60768092802b00040148007000a006c11880150ab204a4224803304e606140cc803d1b663cac71c403da72a226c3da804908c2011c2748eb9007a37a2024d1d1007a008a023ceaf007a378a019c0330ada011c233846b07b205bc9ca404786be066c0e2835f07420122019c4491cca226c3da8fe90f2e0cdc4ef801704ca02b497b8de8802b00040148007000a006c1188e3f0ab24e5444d81291a6e1ed4224846108d61e5c8e88f0b002a3b246fd81c31d3900a6000801b046200a48458ee680530004118803300be051c01440338002001c2ac812908920014087823123e613dc72c8fd711361ed43cb803300f6011c7f08e091bb600f400a8ea903863862023c89b0f721ed402d8e19038607347548fcd007a0e847e381991bb500ce44d87b910421ed43e6803321fa148442894ad1fa20ffc7f98fe107660b3c07b85cd07a1001e00080070462422c7f740078002001c002801b046248947339395113658cc3da859d015e1e5c0ce89df0386005c9078e3304ca33b46f6403b84623c52003c001003608c478a8001000e08c47f7402f801202ea016c067007d001e0038947000205041188029a95a000c7a080d8800f00040148007000a006c11892250b3a03747f7813f01160a0401680bf294a38ca016c12d008a00b475c90331e7e416c07680370466103440c402d825a011475e90371e864184628840b00e21ee2014c00104623fbc0019539066e351c01481712b2d00a600195390116351c0f98016800f000411881c502fa44441394005800208c40038005037e38dc0bf8e94800b00040038231000a38dc01481951d2900a600080070462001471b801b1ce6000c74a819704e60094023803101ea04641d28057051239fa012cd07095a251c2ac81290033076406b4005800208c407080010032009411881cb000a065c72f83a300ae049c08f95db1cb100160008231003609cc0cd81370396049c1d080052bb63f3200cc001000608c400d81cb1dfe38fc014819704e6049c01c8018804b0004118801b004a38fc0ca8028804b0094014c00104620382012c0010462072c0ca8199005a397a003c0250052000411881c9003637ec0e58007024e047c1d180572bb63862014c559000208c40128df5039a3a1400d8e73005e00a4016402f800208c40128103003639cc01d8e6d033a36d473f908b02523a440178046807b020c07487970f8252ec0a882650682005a01dc1bf038637d2012c001003608c401281c5037e39cc7428e95030a00b61d08272804b0004058801b04620094139802d039e00ec0cc80e0807702c400d86a30002040c00d819d046202c40e78003007600f477f403b8002040c00d819d0162073c118803b1d5a0e8c02b8127023e576c754403b800208c4001803b1bc200f60938039276500ee2ac8001016208c400181270a0e00e4094844905b64e143cc93b301a2205c80f901508c21294809402d800200941398103003608c40e58e731cda00a40ce8db5005a3a44023802f00631564094402f8892118410284e91d0d00b605f81cb09ee3a240178e8d084600b2017c47d08061e9c9c280791d0e1124046402da4da39fa014c1991d2900960008103003608c41af819b004a072c73983a500ae0c0406d8e74804b006c05881cf000208c40128fcd2cd200c2012c0010162006c118802507423b9a012c00104624f1cb348a148037000411881e3037206dc0d681b3003606440c5818f04e600947428df51c6e39b46da8087068603a405e82a91f5e015c3e2879b013e) (ReplayFast.packedGroup 5 0x3964754802904ca47bc15094ba801700241b7800508f200c4005854f002a06240c681770322399c6f68ebd010603a40a987c30f8a1edc3d2889b2a323a540d78e32802b000c00486db000a00540b3800d2492230c424800b00323c542b486f520f500660018031000a00540b380210251005600480310016152c002800f001a171c00d400f80060524083814b034e091c20d858722d1002e37a8009001617dc88b874a80171664004c0050ac2000c00280090a2e009c005803d0252041c86c400b8012007400284790a2e002c01a905f0a9e00b2004c02700160074002803b0012277c6c4800f0a9e0062007c00b0cca1d44467909700161404007889f0411002601d8027001600542a7822504f6002c004801e805b408c0d581b1036a3af474a8e332e3a01547244027926e001200fc07d019900761c5800a80371b6c9b8907c803307e41a981fc8017007c005801b004e0072005c00b003d004e0018131027204240a180008017000c0058559024e057c02c969f02e605ac12e808e8017006c0018005001600b40b2801300d622b4b0882e713be0062014d7070a3600a4b038714807b04a4001803d020e001201ec03b031e000c0f181e1004a001409c81a702ae080ca27403b8ac2001201bc025015d0006000804e806b0004117403380020ab2018c00104e500be0008158805b0004037402b800209ba014c0010445009e00083c0804b0004118402380022cda00fc00103e9007600081ec803700040f2401980020772009c00103ad002e000814c800f00045e84005800208c4002800b20be000400380050462000c0948013001600140038129000208c4b4f8014800f002c0038005003a006c000823108920274001801f0032051c7f8401990a243f400c401f800208c482790d90322062c0bc82731cd23afc76480e90f2a1efc079401b800200740058007000a08c4001811901ea118400f802503c2062c0118e97036206bc00d4025800208c478b84610006009474b8127007201d2012c0010462008c0cb817f04e600a475f40239cd240e49ca401f800208c49368ff0803b000400282310016417a00dd0251c6a0aa4050823900ad005619b8ff080170004005801500da05642a681a3170a013446188492e0a2a9c03582f0802b00040058007000a08c40018523288e057cb4d800d00265a7c01c82571f9252441b780fb04e60f140c881971a6e032406285691cca009c44e401382be44b430e8615288e1c94a8581f70026078400e400b800200141188003002a542c00d8725288e057cb4d912d03ee096c30a861d03b2004c005801d823e026200dc001002a145c2a7806d046a))) (q (ReplayFast.packedGroup 3 0xdbc13e4001802a277c00180090db6001409c8017000206ec2e38149001a49244618849002a002c008802f0e221bdc59340018006001400b814f0266005409c80ff001e0144009810903ce0004a4389d52821003e001800b005600240028017006209d40de802f2656232440688c5105e03fc15e8015023a07840ad800f0952041c00693a3078a0e9c38585610bde0dfc4e481ff065a02940949130801f000c005802b000a005c0188275037a04cc09c800103c21584922800f025100560018015007202ba00ac00906de00c400a8191006d0056002800906de4cac461884900620cdc057812b030a065c0cc8ee71bb6) (q (ReplayFast.packedGroup 1 0xe2c06a8003162e0a4c45e400780160024000836f000e22e445e90b329e2008a005c0010066277c00480010716199406a8003117a41cc8ae8abc8007) (ReplayFast.packedGroup 0 0x940028937000e002c000800906de)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36331 : (runProg 6 (evenMask 217) (s36331,get4 s36331 0) p36331).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1.H2 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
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
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z187 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z192 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z627 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z741 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z750 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2727 := (m.upC 52 0 [54, 60] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2739 := (m.upC 52 1 [53, 60] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2743 := (m.upC 52 1 [54, 60] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4132 := (m.poolC true [21, 26] [2] 0 1 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4147 := (m.poolC true [21, 38] [2] 0 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4152 := (m.poolC true [21, 41] [2] 0 1 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [2] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 59] [2] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4381 := (m.poolC true [28, 41] [1] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [2] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4409 := (m.poolC true [28, 59] [1] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4497 := (m.poolC true [37, 55] [1] 0 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4573 := (m.poolC true [41, 55] [1] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4709 := (m.poolC true [55, 59] [1] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [1] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [21, 38, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [38, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6305 := (m.poolC false [15, 27] [48] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6495 := (m.poolC false [27, 29] [60] 0 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6509 := (m.poolC false [27, 39] [48] 0 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6519 := (m.poolC false [27, 45] [60] 0 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6531 := (m.poolC false [27, 63] [60] 0 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6661 := (m.poolC false [39, 46] [48] 0 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h23 h26 h28 h32 h46 h48 h64 h78 h79 h87 h90 h96 h106 h107 h112 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u43 := (R u107 Z2189 107)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s36331 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3596,(R Z7755 u46 46),(R u1 Z4 1)⟩,⟨Z897,Z5094,Z897,Z897⟩,⟨(R u4 Z1822 4),Z5862,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2727 53),Z6965,(R u53 Z2727 53),(R u53 Z2727 53)⟩⟩,⟨⟨(R u1 Z176 1),Z3789,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1114,Z5427,Z1114,Z1114⟩,⟨Z1995,Z6178,Z1995,Z1995⟩,⟨(R Z2885 u64 64),Z7251,(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨Z436,Z4316,Z436,Z436⟩,⟨(R u26 Z1305 26),Z5541,(R u26 Z1305 26),(R u26 Z1305 26)⟩,⟨(R u107 Z2225 107),Z6454,(R u107 Z2225 107),(R u107 Z2225 107)⟩,⟨(R u121 Z3036 121),(R Z7464 u46 46),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u78 Z686 78),Z4548,(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R u32 Z1554 32),(R (R Z5714 u106 106) u124 124),(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6650 u64 64),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3331,Z7645,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3645,(R Z7791 u46 46),(R u65 Z28 65)⟩,⟨(R Z966 u87 87),Z5127,(R Z966 u87 87),(R Z966 u87 87)⟩,⟨(R u68 Z1860 68),Z5970,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2747 117),Z7003,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R Z250 u14 14),Z3835,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨(R u23 Z1132 23),Z5460,(R u23 Z1132 23),(R u23 Z1132 23)⟩,⟨Z2026,Z6266,Z2026,Z2026⟩,⟨Z2910,(R Z7342 u64 64),Z2910,Z2910⟩⟩,⟨⟨(R u79 Z531 79),Z4374,(R u79 Z531 79),(R u79 Z531 79)⟩,⟨Z1375,(R Z5574 u124 124),Z1375,Z1375⟩,⟨(R (R (R Z2294 u106 106) u112 112) u124 124),(R Z6509 u28 28),(R (R (R Z2294 u106 106) u112 112) u124 124),(R (R (R Z2294 u106 106) u112 112) u124 124)⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7503,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u78 Z702 78),(R Z4586 u106 106),(R u78 Z702 78),(R u78 Z702 78)⟩,⟨(R u32 Z1609 32),(R Z5747 u124 124),(R u32 Z1609 32),(R u32 Z1609 32)⟩,⟨Z2607,(R (R Z6700 u46 46) u64 64),Z2607,Z2607⟩,⟨Z3384,Z7675,Z3384,Z3384⟩⟩⟩,⟨⟨⟨Z88,Z3692,(R Z7831 u64 64),Z88⟩,⟨(R u68 Z1010 68),(R Z5149 u106 106),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u117 Z1913 117),(R Z6028 u64 64),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u117 Z2781 117),Z7087,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u4 Z340 4),Z3875,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u32 (R u23 Z1184 23) 32),Z5487,(R u32 (R u23 Z1184 23) 32),(R u32 (R u23 Z1184 23) 32)⟩,⟨Z2066,(R Z6334 u46 46),Z2066,Z2066⟩,⟨(R u121 Z2934 121),(R Z7397 u64 64),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u68 Z587 68),(R Z4410 u124 124),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1447,Z5659,Z1447,Z1447⟩,⟨Z2382,Z6541,Z2382,Z2382⟩,⟨Z3205,(R Z7561 u46 46),Z3205,Z3205⟩⟩,⟨⟨(R u79 Z745 79),Z4686,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u65 Z1700 65),(R Z5779 u106 106),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2662,(R Z6805 u64 64),Z2662,Z2662⟩,⟨Z3443,(R (R Z7693 u28 28) u46 46),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3756,(R (R Z7851 u46 46) u64 64),(R u4 Z158 4)⟩,⟨(R u117 Z1069 117),Z5182,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1961,Z6110,Z1961,Z1961⟩,⟨(R u53 (R u23 Z2819 23) 53),(R Z7157 u64 64),(R u53 (R u23 Z2819 23) 53),(R u53 (R u23 Z2819 23) 53)⟩⟩,⟨⟨(R u68 Z378 68),Z4147,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R Z1234 u96 96),Z5521,(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨(R u121 Z2126 121),Z6394,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 (R u26 Z2950 26) 57),(R Z7439 u28 28),(R u57 (R u26 Z2950 26) 57),(R u57 (R u26 Z2950 26) 57)⟩⟩,⟨⟨(R u78 Z631 78),(R Z4502 u124 124),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R u32 (R u26 Z1501 26) 32),Z5693,(R u32 (R u26 Z1501 26) 32),(R u32 (R u26 Z1501 26) 32)⟩,⟨(R u107 (R u79 Z2445 79) 107),Z6577,(R u107 (R u79 Z2445 79) 107),(R u107 (R u79 Z2445 79) 107)⟩,⟨Z3259,(R Z7617 u64 64),Z3259,Z3259⟩⟩,⟨⟨(R u79 (R u78 Z785 78) 79),Z4714,(R u79 (R u78 Z785 78) 79),(R u79 (R u78 Z785 78) 79)⟩,⟨(R Z1763 u106 106),Z5831,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2693,(R Z6855 u64 64),Z2693,Z2693⟩,⟨Z3543,(R (R Z7722 u28 28) u64 64),Z3543,Z3543⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3616,(R Z7762 u64 64),(R u1 Z9 1)⟩,⟨(R Z915 u90 90),Z5100,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u4 Z1831 4),(R Z5866 u124 124),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2732 53),Z6972,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u1 Z187 1),Z3803,(R u1 Z187 1),(R u1 Z187 1)⟩,⟨Z1119,Z5443,Z1119,Z1119⟩,⟨Z2004,Z6193,Z2004,Z2004⟩,⟨Z2895,(R Z7277 u64 64),Z2895,Z2895⟩⟩,⟨⟨(R Z462 u14 14),(R Z4332 u106 106),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R u26 Z1313 26),(R Z5547 u106 106),(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨(R u107 Z2234 107),Z6469,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u121 Z3040 121),(R Z7475 u46 46),(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨(R u78 Z690 78),(R Z4566 u106 106),(R u78 Z690 78),(R u78 Z690 78)⟩,⟨(R u32 Z1560 32),Z5728,(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨Z2560,Z6662,Z2560,Z2560⟩,⟨Z3351,Z7649,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3671,(R Z7802 u64 64),(R u65 Z32 65)⟩,⟨Z970,Z5134,Z970,Z970⟩,⟨Z1871,(R Z5986 u28 28),Z1871,Z1871⟩,⟨(R u117 Z2752 117),(R Z7023 u46 46),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u78 Z263 78),Z3854,(R u78 Z263 78),(R u78 Z263 78)⟩,⟨(R u23 Z1137 23),(R Z5465 u106 106),(R u23 Z1137 23),(R u23 Z1137 23)⟩,⟨Z2030,Z6294,Z2030,Z2030⟩,⟨(R u57 Z2917 57),(R (R Z7352 u28 28) u64 64),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z546,(R Z4381 u106 106),Z546,Z546⟩,⟨Z1388,(R Z5578 u124 124),Z1388,Z1388⟩,⟨(R Z2316 u46 46),(R (R Z6517 u28 28) u46 46),(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3158,(R Z7512 u28 28),Z3158,Z3158⟩⟩,⟨⟨(R u79 Z733 79),Z4628,(R u79 Z733 79),(R u79 Z733 79)⟩,⟨(R (R u32 (R Z1629 u28 28) 32) u64 64),Z5752,(R (R u32 (R Z1629 u28 28) 32) u64 64),(R (R u32 (R Z1629 u28 28) 32) u64 64)⟩,⟨Z2611,(R Z6710 u64 64),Z2611,Z2611⟩,⟨Z3412,Z7680,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3710,(R Z7837 u46 46),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u68 Z1016 68),(R (R Z5154 u106 106) u124 124),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1924,(R Z6058 u28 28),Z1924,Z1924⟩,⟨(R u117 Z2785 117),Z7112,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u4 Z347 4),Z3879,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u32 (R u23 Z1191 23) 32),Z5497,(R u32 (R u23 Z1191 23) 32),(R u32 (R u23 Z1191 23) 32)⟩,⟨(R Z2078 u112 112),(R Z6348 u64 64),(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨(R u121 Z2938 121),(R Z7412 u28 28),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z595,Z4416,Z595,Z595⟩,⟨Z1471,(R Z5664 u106 106),Z1471,Z1471⟩,⟨(R (R Z2395 u106 106) u112 112),Z6549,(R (R Z2395 u106 106) u112 112),(R (R Z2395 u106 106) u112 112)⟩,⟨Z3211,(R Z7574 u46 46),Z3211,Z3211⟩⟩,⟨⟨(R u79 Z749 79),Z4694,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1723,(R (R Z5783 u106 106) u124 124),Z1723,Z1723⟩,⟨Z2667,Z6823,Z2667,Z2667⟩,⟨Z3488,(R Z7699 u28 28),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3761,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1088,(R Z5187 u124 124),Z1088,Z1088⟩,⟨Z1966,Z6129,Z1966,Z1966⟩,⟨(R u117 Z2833 117),(R Z7171 u64 64),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u1 Z392 1),Z4166,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u57 (R u26 Z1244 26) 57),Z5527,(R u57 (R u26 Z1244 26) 57),(R u57 (R u26 Z1244 26) 57)⟩,⟨Z2151,Z6409,Z2151,Z2151⟩,⟨(R u57 Z2954 57),Z7444,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u78 Z635 78),Z4510,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R u26 Z1507 26),Z5698,(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R u48 Z2461 48),(R Z6597 u64 64),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3292,(R (R Z7629 u46 46) u64 64),Z3292,Z3292⟩⟩,⟨⟨Z833,(R Z4722 u124 124),Z833,Z833⟩,⟨Z1788,(R Z5835 u124 124),Z1788,Z1788⟩,⟨Z2705,(R Z6877 u64 64),Z2705,Z2705⟩,⟨Z3568,(R (R Z7726 u28 28) u64 64),Z3568,Z3568⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3621,(R Z7768 u64 64),(R u1 Z18 1)⟩,⟨(R u23 Z924 23),(R Z5105 u106 106),(R u23 Z924 23),(R u23 Z924 23)⟩,⟨(R u4 Z1837 4),(R Z5870 u124 124),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2738 117),(R Z6982 u28 28),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u65 Z207 65),Z3823,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1123,Z5449,Z1123,Z1123⟩,⟨Z2009,Z6214,Z2009,Z2009⟩,⟨Z2902,(R Z7286 u64 64),Z2902,Z2902⟩⟩,⟨⟨(R Z514 u15 15),Z4354,(R Z514 u15 15),(R Z514 u15 15)⟩,⟨(R Z1362 u28 28),Z5560,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u107 Z2239 107),Z6486,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R (R Z3074 u28 28) u64 64),(R Z7483 u46 46),(R (R Z3074 u28 28) u64 64),(R (R Z3074 u28 28) u64 64)⟩⟩,⟨⟨(R u78 Z694 78),(R Z4573 u106 106),(R u78 Z694 78),(R u78 Z694 78)⟩,⟨(R u23 Z1568 23),Z5739,(R u23 Z1568 23),(R u23 Z1568 23)⟩,⟨Z2581,(R Z6674 u46 46),Z2581,Z2581⟩,⟨Z3357,Z7655,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3677,Z7809,(R u4 (R u1 Z36 1) 4)⟩,⟨(R u4 Z982 4),(R Z5138 u106 106),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u53 Z1888 53),Z5998,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u53 Z2757 53),(R Z7032 u46 46),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨Z281,Z3861,Z281,Z281⟩,⟨(R u23 Z1148 23),(R (R Z5470 u106 106) u124 124),(R u23 Z1148 23),(R u23 Z1148 23)⟩,⟨(R u48 Z2044 48),(R Z6306 u28 28),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u57 Z2922 57),Z7383,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u4 Z557 4),Z4390,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1392,Z5582,Z1392,Z1392⟩,⟨Z2322,(R Z6526 u28 28),Z2322,Z2322⟩,⟨(R (R Z3182 u46 46) u64 64),(R Z7527 u46 46),(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨(R u79 Z737 79),(R Z4640 u124 124),(R u79 Z737 79),(R u79 Z737 79)⟩,⟨Z1659,(R (R Z5765 u106 106) u124 124),Z1659,Z1659⟩,⟨Z2634,(R Z6730 u64 64),Z2634,Z2634⟩,⟨Z3420,(R (R Z7684 u46 46) u64 64),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3726,(R Z7842 u64 64),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u53 (R u23 Z1036 23) 53),Z5168,(R u53 (R u23 Z1036 23) 53),(R u53 (R u23 Z1036 23) 53)⟩,⟨Z1936,Z6077,Z1936,Z1936⟩,⟨(R u117 Z2789 117),(R Z7119 u28 28),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u68 Z361 68),Z3883,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u32 Z1202 32),Z5501,(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨(R Z2082 u112 112),Z6361,(R Z2082 u112 112),(R Z2082 u112 112)⟩,⟨(R u121 Z2942 121),Z7428,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R (R Z620 u14 14) u15 15),Z4420,(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,⟨Z1476,(R (R Z5669 u106 106) u124 124),Z1476,Z1476⟩,⟨(R u48 Z2409 48),Z6557,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨(R Z3235 u64 64),(R Z7580 u28 28),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u79 Z753 79),Z4702,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1735,(R (R Z5787 u106 106) u124 124),Z1735,Z1735⟩,⟨Z2673,(R Z6832 u28 28),Z2673,Z2673⟩,⟨Z3527,(R (R Z7711 u28 28) u64 64),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3776,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1099,(R Z5191 u124 124),Z1099,Z1099⟩,⟨Z1973,Z6146,Z1973,Z1973⟩,⟨(R u117 Z2844 117),(R Z7198 u46 46),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u65 Z418 65),Z4175,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 Z1276 121),Z5531,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2162 u46 46),Z6425,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R (R (R Z2998 u90 90) u106 106) u124 124),(R Z7452 u64 64),(R (R (R Z2998 u90 90) u106 106) u124 124),(R (R (R Z2998 u90 90) u106 106) u124 124)⟩⟩,⟨⟨(R u79 Z641 79),Z4524,(R u79 Z641 79),(R u79 Z641 79)⟩,⟨(R u32 Z1515 32),Z5703,(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨(R (R u48 (R Z2477 u46 46) 48) u64 64),Z6618,(R (R u48 (R Z2477 u46 46) 48) u64 64),(R (R u48 (R Z2477 u46 46) 48) u64 64)⟩,⟨(R (R Z3314 u96 96) u112 112),(R Z7637 u28 28),(R (R Z3314 u96 96) u112 112),(R (R Z3314 u96 96) u112 112)⟩⟩,⟨⟨(R u65 Z849 65),(R Z4728 u124 124),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u107 Z1796 107),(R Z5854 u124 124),(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨(R Z2716 u124 124),(R Z6883 u64 64),(R Z2716 u124 124),(R Z2716 u124 124)⟩,⟨Z3575,(R (R Z7731 u28 28) u64 64),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3637,Z7784,(R u65 Z24 65)⟩,⟨Z947,Z5111,Z947,Z947⟩,⟨(R u68 Z1853 68),Z5954,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2742 117),(R (R Z6991 u28 28) u64 64),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u65 Z214 65),Z3829,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1127,Z5453,Z1127,Z1127⟩,⟨Z2016,Z6253,Z2016,Z2016⟩,⟨Z2906,(R Z7292 u64 64),Z2906,Z2906⟩⟩,⟨⟨(R u79 Z520 79),Z4362,(R u79 Z520 79),(R u79 Z520 79)⟩,⟨Z1368,Z5564,Z1368,Z1368⟩,⟨(R u48 Z2253 48),(R Z6494 u28 28),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7488 u64 64),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u78 Z698 78),(R (R Z4578 u106 106) u124 124),(R u78 Z698 78),(R u78 Z698 78)⟩,⟨(R u79 Z1595 79),Z5743,(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨Z2600,(R Z6688 u64 64),Z2600,Z2600⟩,⟨Z3375,(R Z7666 u64 64),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3686,(R Z7816 u64 64),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u68 Z1002 68),Z5144,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u117 Z1905 117),(R Z6014 u46 46),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u53 Z2761 53),(R Z7067 u64 64),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R Z330 u87 87),Z3866,(R Z330 u87 87),(R Z330 u87 87)⟩,⟨(R u23 Z1154 23),Z5483,(R u23 Z1154 23),(R u23 Z1154 23)⟩,⟨Z2057,Z6318,Z2057,Z2057⟩,⟨(R u57 Z2929 57),(R Z7391 u64 64),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u68 Z577 68),Z4404,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R (R (R Z1443 u90 90) u96 96) u124 124),Z5586,(R (R (R Z1443 u90 90) u96 96) u124 124),(R (R (R Z1443 u90 90) u96 96) u124 124)⟩,⟨Z2344,Z6533,Z2344,Z2344⟩,⟨Z3198,(R Z7551 u64 64),Z3198,Z3198⟩⟩,⟨⟨(R u79 Z741 79),Z4676,(R u79 Z741 79),(R u79 Z741 79)⟩,⟨(R u65 Z1689 65),(R Z5775 u106 106),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2648,Z6781,Z2648,Z2648⟩,⟨Z3427,(R Z7688 u28 28),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3737,(R Z7847 u64 64),(R u4 Z154 4)⟩,⟨(R u117 Z1056 117),Z5178,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R Z1949 u46 46),Z6090,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u53 Z2809 53),(R (R Z7127 u28 28) u64 64),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u68 Z371 68),Z4130,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R (R Z1230 u87 87) u96 96),Z5505,(R (R Z1230 u87 87) u96 96),(R (R Z1230 u87 87) u96 96)⟩,⟨(R u57 Z2102 57),Z6378,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z2946,(R Z7433 u64 64),Z2946,Z2946⟩⟩,⟨⟨(R u79 (R u78 Z626 78) 79),Z4497,(R u79 (R u78 Z626 78) 79),(R u79 (R u78 Z626 78) 79)⟩,⟨Z1497,Z5683,Z1497,Z1497⟩,⟨(R u107 (R u79 Z2440 79) 107),(R Z6565 u64 64),(R u107 (R u79 Z2440 79) 107),(R u107 (R u79 Z2440 79) 107)⟩,⟨Z3245,Z7588,Z3245,Z3245⟩⟩,⟨⟨(R u79 Z757 79),(R Z4709 u124 124),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1750,Z5827,Z1750,Z1750⟩,⟨Z2680,(R Z6837 u28 28),Z2680,Z2680⟩,⟨Z3534,(R Z7718 u28 28),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3783,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1107,(R Z5421 u106 106),Z1107,Z1107⟩,⟨Z1977,Z6162,Z1977,Z1977⟩,⟨(R Z2880 u64 64),(R Z7234 u46 46),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u65 Z427 65),Z4186,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1282 u90 90),Z5537,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u107 Z2221 107),Z6442,(R u107 Z2221 107),(R u107 Z2221 107)⟩,⟨(R u57 Z3003 57),Z7456,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u78 Z682 78),Z4540,(R u78 Z682 78),(R u78 Z682 78)⟩,⟨(R u78 Z1536 78),Z5707,(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6634,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3318,(R Z7641 u28 28),Z3318,Z3318⟩⟩,⟨⟨(R u26 Z873 26),Z5088,(R u26 Z873 26),(R u26 Z873 26)⟩,⟨Z1803,Z5858,Z1803,Z1803⟩,⟨(R u53 Z2722 53),(R Z6935 u28 28),(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3591,Z7746,Z3591,Z3591⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3613,Z7756,(R u1 Z5 1)⟩,⟨(R Z911 u90 90),Z5096,(R Z911 u90 90),(R Z911 u90 90)⟩,⟨(R u4 Z1825 4),(R Z5863 u124 124),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2728 53),(R Z6967 u46 46),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u1 Z180 1),Z3792,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1116,(R Z5428 u124 124),Z1116,Z1116⟩,⟨Z1998,Z6182,Z1998,Z1998⟩,⟨Z2891,(R Z7256 u64 64),Z2891,Z2891⟩⟩,⟨⟨Z440,Z4322,Z440,Z440⟩,⟨(R u26 Z1308 26),(R Z5543 u106 106),(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨(R u107 Z2226 107),Z6456,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u121 (R u107 Z3037 107) 121),(R Z7467 u64 64),(R u121 (R u107 Z3037 107) 121),(R u121 (R u107 Z3037 107) 121)⟩⟩,⟨⟨(R u78 Z687 78),Z4550,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R u32 (R u23 Z1555 23) 32),(R Z5715 u106 106),(R u32 (R u23 Z1555 23) 32),(R u32 (R u23 Z1555 23) 32)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6654,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3337,Z7646,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3647,(R (R Z7793 u46 46) u64 64),(R u65 Z29 65)⟩,⟨Z967,(R Z5128 u106 106),Z967,Z967⟩,⟨(R u68 Z1862 68),Z5974,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2748 117),(R Z7005 u46 46),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z251,Z3837,Z251,Z251⟩,⟨(R u23 Z1134 23),(R Z5461 u124 124),(R u23 Z1134 23),(R u23 Z1134 23)⟩,⟨Z2027,Z6270,Z2027,Z2027⟩,⟨Z2911,(R Z7347 u28 28),Z2911,Z2911⟩⟩,⟨⟨(R u107 (R u79 Z532 79) 107),Z4376,(R u107 (R u79 Z532 79) 107),(R u107 (R u79 Z532 79) 107)⟩,⟨Z1376,Z5575,Z1376,Z1376⟩,⟨Z2295,(R Z6510 u28 28),Z2295,Z2295⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7506,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u78 Z703 78),(R Z4587 u106 106),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨(R u32 Z1614 32),Z5748,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2608,Z6702,Z2608,Z2608⟩,⟨Z3385,Z7676,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3696,(R Z7833 u46 46),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u68 Z1012 68),(R Z5151 u106 106),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u117 Z1914 117),Z6042,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2782 117),(R Z7106 u64 64),(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u4 Z341 4),Z3876,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u23 Z1186 23),Z5494,(R u23 Z1186 23),(R u23 Z1186 23)⟩,⟨Z2068,Z6338,Z2068,Z2068⟩,⟨(R u121 Z2935 121),(R Z7400 u28 28),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u68 Z589 68),(R Z4411 u124 124),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1450,(R Z5660 u124 124),Z1450,Z1450⟩,⟨(R u78 Z2383 78),Z6542,(R u78 Z2383 78),(R u78 Z2383 78)⟩,⟨Z3206,(R (R Z7563 u46 46) u64 64),Z3206,Z3206⟩⟩,⟨⟨(R u79 Z746 79),Z4690,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1706,(R (R Z5780 u106 106) u124 124),Z1706,Z1706⟩,⟨Z2663,Z6812,Z2663,Z2663⟩,⟨Z3445,(R Z7694 u28 28),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3758,(R Z7852 u64 64),(R u68 Z160 68)⟩,⟨(R Z1070 u87 87),Z5183,(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨Z1962,Z6118,Z1962,Z1962⟩,⟨(R u53 Z2820 53),(R Z7162 u64 64),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u68 Z379 68),(R Z4150 u106 106),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1235,(R Z5522 u106 106),Z1235,Z1235⟩,⟨(R u121 Z2128 121),(R Z6398 u64 64),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z2951 57),(R (R Z7440 u28 28) u46 46),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u78 Z632 78),(R Z4504 u124 124),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R u32 Z1502 32),Z5694,(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨(R u107 (R u79 Z2446 79) 107),Z6578,(R u107 (R u79 Z2446 79) 107),(R u107 (R u79 Z2446 79) 107)⟩,⟨Z3260,Z7618,Z3260,Z3260⟩⟩,⟨⟨(R u79 (R u78 Z786 78) 79),Z4716,(R u79 (R u78 Z786 78) 79),(R u79 (R u78 Z786 78) 79)⟩,⟨(R Z1764 u106 106),(R Z5832 u124 124),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2698,(R Z6862 u64 64),Z2698,Z2698⟩,⟨Z3563,(R (R Z7723 u28 28) u46 46),Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3617,(R Z7763 u46 46),(R u1 Z11 1)⟩,⟨(R Z916 u90 90),Z5101,(R Z916 u90 90),(R Z916 u90 90)⟩,⟨(R u4 Z1833 4),(R Z5867 u124 124),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2735 53),Z6976,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u1 Z192 1),Z3805,(R u1 Z192 1),(R u1 Z192 1)⟩,⟨Z1120,(R Z5444 u106 106),Z1120,Z1120⟩,⟨Z2005,Z6202,Z2005,Z2005⟩,⟨Z2897,Z7278,Z2897,Z2897⟩⟩,⟨⟨(R u78 Z467 78),Z4340,(R u78 Z467 78),(R u78 Z467 78)⟩,⟨(R (R u26 Z1314 26) u28 28),(R (R Z5548 u106 106) u124 124),(R (R u26 Z1314 26) u28 28),(R (R u26 Z1314 26) u28 28)⟩,⟨(R u107 Z2236 107),Z6470,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u121 (R u107 Z3041 107) 121),(R Z7478 u64 64),(R u121 (R u107 Z3041 107) 121),(R u121 (R u107 Z3041 107) 121)⟩⟩,⟨⟨(R u78 Z691 78),(R Z4568 u106 106),(R u78 Z691 78),(R u78 Z691 78)⟩,⟨(R u32 (R u23 Z1562 23) 32),(R Z5729 u124 124),(R u32 (R u23 Z1562 23) 32),(R u32 (R u23 Z1562 23) 32)⟩,⟨Z2572,Z6666,Z2572,Z2572⟩,⟨Z3352,Z7650,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3672,Z7803,(R u65 Z33 65)⟩,⟨(R u4 Z973 4),(R Z5135 u124 124),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u53 Z1874 53),Z5989,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2754 53),(R Z7026 u64 64),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨Z264,Z3858,Z264,Z264⟩,⟨(R u23 Z1141 23),(R Z5467 u106 106),(R u23 Z1141 23),(R u23 Z1141 23)⟩,⟨(R u48 Z2032 48),Z6298,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u57 Z2918 57),(R Z7361 u64 64),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4382 u106 106),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1389,Z5579,Z1389,Z1389⟩,⟨(R Z2318 u46 46),(R (R Z6518 u28 28) u46 46),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨(R (R Z3179 u46 46) u64 64),(R (R Z7518 u28 28) u46 46),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R u79 Z734 79),Z4632,(R u79 Z734 79),(R u79 Z734 79)⟩,⟨(R (R u32 Z1630 32) u64 64),(R Z5762 u106 106),(R (R u32 Z1630 32) u64 64),(R (R u32 Z1630 32) u64 64)⟩,⟨Z2613,(R Z6720 u28 28),Z2613,Z2613⟩,⟨Z3413,(R Z7681 u64 64),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3712,(R Z7838 u46 46),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1023,(R Z5155 u106 106),Z1023,Z1023⟩,⟨Z1925,Z6061,Z1925,Z1925⟩,⟨(R u117 Z2786 117),(R Z7114 u46 46),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u4 Z351 4),Z3880,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u32 Z1193 32),Z5498,(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨Z2079,Z6350,Z2079,Z2079⟩,⟨(R u121 Z2939 121),(R Z7423 u28 28),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z599,Z4417,Z599,Z599⟩,⟨Z1472,(R Z5666 u106 106),Z1472,Z1472⟩,⟨Z2401,Z6550,Z2401,Z2401⟩,⟨(R Z3232 u64 64),(R Z7577 u64 64),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u79 Z750 79),(R Z4698 u124 124),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1726,(R Z5784 u106 106),Z1726,Z1726⟩,⟨Z2668,(R Z6825 u46 46),Z2668,Z2668⟩,⟨Z3495,(R (R Z7701 u28 28) u46 46),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3762,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1090,Z5188,Z1090,Z1090⟩,⟨Z1968,Z6130,Z1968,Z1968⟩,⟨(R u117 Z2834 117),(R Z7172 u64 64),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u1 Z396 1),Z4168,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u57 (R u26 Z1245 26) 57),Z5528,(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,⟨(R Z2157 u46 46),Z6410,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u57 (R u26 Z2955 26) 57),Z7447,(R u57 (R u26 Z2955 26) 57),(R u57 (R u26 Z2955 26) 57)⟩⟩,⟨⟨(R u79 Z637 79),Z4511,(R u79 Z637 79),(R u79 Z637 79)⟩,⟨Z1509,(R Z5699 u124 124),Z1509,Z1509⟩,⟨(R u48 Z2463 48),Z6606,(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨(R (R Z3311 u112 112) u124 124),(R Z7631 u64 64),(R (R Z3311 u112 112) u124 124),(R (R Z3311 u112 112) u124 124)⟩⟩,⟨⟨(R u65 Z840 65),(R Z4724 u124 124),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1789 u43 43),(R Z5836 u124 124),(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R Z2713 u124 124),(R Z6879 u46 46),(R Z2713 u124 124),(R Z2713 u124 124)⟩,⟨Z3570,(R (R Z7727 u28 28) u46 46),Z3570,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3632,(R Z7775 u64 64),(R u65 Z20 65)⟩,⟨(R u23 Z935 23),Z5107,(R u23 Z935 23),(R u23 Z935 23)⟩,⟨(R u4 Z1838 4),Z5871,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2739 117),(R Z6985 u28 28),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u65 Z208 65),Z3826,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1124,Z5450,Z1124,Z1124⟩,⟨Z2010,(R Z6218 u46 46),Z2010,Z2010⟩,⟨Z2903,(R Z7287 u46 46),Z2903,Z2903⟩⟩,⟨⟨(R (R Z515 u15 15) u43 43),Z4356,(R (R Z515 u15 15) u43 43),(R (R Z515 u15 15) u43 43)⟩,⟨(R Z1363 u28 28),Z5561,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u107 Z2240 107),(R Z6490 u64 64),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R (R Z3075 u28 28) u64 64),(R Z7484 u46 46),(R (R Z3075 u28 28) u64 64),(R (R Z3075 u28 28) u64 64)⟩⟩,⟨⟨(R u78 Z695 78),(R Z4574 u106 106),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R u23 Z1571 23),(R Z5740 u124 124),(R u23 Z1571 23),(R u23 Z1571 23)⟩,⟨Z2582,Z6678,Z2582,Z2582⟩,⟨Z3359,(R Z7656 u46 46),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3680,(R Z7811 u64 64),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u4 Z986 4),Z5140,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u53 Z1891 53),Z6002,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u53 Z2758 53),(R (R Z7033 u46 46) u64 64),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R Z303 u15 15),Z3862,(R Z303 u15 15),(R Z303 u15 15)⟩,⟨(R u23 Z1150 23),(R Z5471 u106 106),(R u23 Z1150 23),(R u23 Z1150 23)⟩,⟨(R u48 Z2047 48),Z6309,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u57 Z2926 57),Z7385,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u4 Z561 4),Z4392,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1393,Z5583,Z1393,Z1393⟩,⟨Z2323,(R (R Z6529 u28 28) u64 64),Z2323,Z2323⟩,⟨(R Z3183 u46 46),(R Z7530 u64 64),(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨(R u79 Z738 79),Z4644,(R u79 Z738 79),(R u79 Z738 79)⟩,⟨(R u1 Z1663 1),(R Z5766 u106 106),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2635,(R Z6747 u64 64),Z2635,Z2635⟩,⟨Z3422,Z7685,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3729,(R Z7843 u46 46),(R u4 Z150 4)⟩,⟨(R u53 (R u23 Z1038 23) 53),(R Z5169 u124 124),(R u53 (R u23 Z1038 23) 53),(R u53 (R u23 Z1038 23) 53)⟩,⟨Z1937,Z6078,Z1937,Z1937⟩,⟨Z2806,(R Z7123 u28 28),Z2806,Z2806⟩⟩,⟨⟨(R u68 Z365 68),Z3884,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1221,Z5502,Z1221,Z1221⟩,⟨Z2083,Z6362,Z2083,Z2083⟩,⟨(R u121 Z2943 121),Z7429,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),Z4472,(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨Z1487,(R Z5670 u106 106),Z1487,Z1487⟩,⟨Z2415,Z6558,Z2415,Z2415⟩,⟨Z3237,(R Z7582 u28 28),Z3237,Z3237⟩⟩,⟨⟨(R u79 Z754 79),Z4704,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1736,(R Z5788 u106 106),Z1736,Z1736⟩,⟨Z2674,(R Z6833 u28 28),Z2674,Z2674⟩,⟨Z3528,(R Z7712 u28 28),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3778,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1100,Z5192,Z1100,Z1100⟩,⟨Z1974,Z6150,Z1974,Z1974⟩,⟨(R u117 Z2846 117),(R Z7201 u64 64),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4178 u124 124),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u121 Z1277 121),(R Z5532 u106 106),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u107 Z2217 107),Z6426,(R u107 Z2217 107),(R u107 Z2217 107)⟩,⟨Z2999,Z7453,Z2999,Z2999⟩⟩,⟨⟨(R u78 Z679 78),Z4532,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R u26 Z1518 26),Z5704,(R u26 Z1518 26),(R u26 Z1518 26)⟩,⟨(R (R u48 (R Z2478 u46 46) 48) u64 64),Z6622,(R (R u48 (R Z2478 u46 46) 48) u64 64),(R (R u48 (R Z2478 u46 46) 48) u64 64)⟩,⟨(R (R (R Z3315 u96 96) u112 112) u124 124),(R Z7638 u28 28),(R (R (R Z3315 u96 96) u112 112) u124 124),(R (R (R Z3315 u96 96) u112 112) u124 124)⟩⟩,⟨⟨(R u65 Z851 65),Z4730,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1797,Z5855,Z1797,Z1797⟩,⟨(R Z2717 u124 124),(R Z6900 u64 64),(R Z2717 u124 124),(R Z2717 u124 124)⟩,⟨Z3577,(R (R Z7732 u28 28) u64 64),Z3577,Z3577⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3641,(R Z7786 u64 64),(R u65 Z25 65)⟩,⟨Z952,(R Z5112 u124 124),Z952,Z952⟩,⟨(R u68 Z1854 68),Z5958,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2743 117),Z6992,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨Z225,Z3830,Z225,Z225⟩,⟨Z1128,(R Z5454 u106 106),Z1128,Z1128⟩,⟨Z2022,Z6254,Z2022,Z2022⟩,⟨Z2907,(R Z7296 u28 28),Z2907,Z2907⟩⟩,⟨⟨(R u107 Z523 107),Z4364,(R u107 Z523 107),(R u107 Z523 107)⟩,⟨Z1372,Z5565,Z1372,Z1372⟩,⟨(R u48 Z2254 48),(R Z6495 u28 28),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7490 u28 28),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u78 Z699 78),(R (R Z4579 u106 106) u124 124),(R u78 Z699 78),(R u78 Z699 78)⟩,⟨(R u79 Z1598 79),(R Z5744 u124 124),(R u79 Z1598 79),(R u79 Z1598 79)⟩,⟨Z2601,(R Z6690 u46 46),Z2601,Z2601⟩,⟨Z3376,(R Z7672 u64 64),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3689,(R Z7822 u64 64),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u68 Z1004 68),(R Z5145 u124 124),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u117 Z1907 117),Z6018,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2762 53),(R Z7071 u28 28),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨Z334,Z3868,Z334,Z334⟩,⟨(R u23 Z1155 23),Z5484,(R u23 Z1155 23),(R u23 Z1155 23)⟩,⟨Z2059,Z6322,Z2059,Z2059⟩,⟨(R u121 Z2930 121),(R Z7392 u46 46),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u68 Z580 68),Z4406,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R (R Z1444 u90 90) u124 124),(R Z5653 u106 106),(R (R Z1444 u90 90) u124 124),(R (R Z1444 u90 90) u124 124)⟩,⟨Z2345,Z6534,Z2345,Z2345⟩,⟨Z3199,Z7552,Z3199,Z3199⟩⟩,⟨⟨(R u79 Z742 79),Z4678,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u65 Z1692 65),(R (R Z5776 u106 106) u124 124),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2649,Z6784,Z2649,Z2649⟩,⟨Z3428,(R Z7689 u28 28),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3738,(R Z7848 u64 64),(R u4 Z155 4)⟩,⟨(R u117 Z1058 117),Z5179,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1951,Z6094,Z1951,Z1951⟩,⟨(R u53 (R u23 Z2810 23) 53),(R Z7133 u46 46),(R u53 (R u23 Z2810 23) 53),(R u53 (R u23 Z2810 23) 53)⟩⟩,⟨⟨(R u68 Z372 68),Z4132,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R Z1231 u87 87),(R Z5506 u124 124),(R Z1231 u87 87),(R Z1231 u87 87)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z6382,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u57 Z2947 57),(R Z7434 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u79 (R u78 Z627 78) 79),Z4498,(R u79 (R u78 Z627 78) 79),(R u79 (R u78 Z627 78) 79)⟩,⟨Z1498,(R Z5684 u124 124),Z1498,Z1498⟩,⟨(R u79 Z2442 79),(R Z6566 u64 64),(R u79 Z2442 79),(R u79 Z2442 79)⟩,⟨Z3246,(R Z7601 u46 46),Z3246,Z3246⟩⟩,⟨⟨Z758,(R Z4710 u124 124),Z758,Z758⟩,⟨(R Z1760 u106 106),Z5828,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2681,(R (R Z6838 u28 28) u64 64),Z2681,Z2681⟩,⟨Z3536,(R (R Z7719 u28 28) u46 46),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3784,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1108,Z5423,Z1108,Z1108⟩,⟨Z1982,(R Z6166 u64 64),Z1982,Z1982⟩,⟨(R Z2881 u64 64),(R Z7237 u64 64),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u65 Z428 65),Z4187,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u26 Z1293 26),Z5538,(R u26 Z1293 26),(R u26 Z1293 26)⟩,⟨(R u107 Z2222 107),(R Z6446 u64 64),(R u107 Z2222 107),(R u107 Z2222 107)⟩,⟨(R u57 Z3010 57),(R Z7457 u46 46),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u78 Z683 78),(R Z4542 u124 124),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u78 Z1546 78),(R Z5709 u106 106),(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6638 u46 46),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3319,(R (R Z7642 u28 28) u64 64),Z3319,Z3319⟩⟩,⟨⟨(R u26 Z879 26),Z5090,(R u26 Z879 26),(R u26 Z879 26)⟩,⟨(R u107 Z1808 107),Z5859,(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R u53 Z2724 53),(R Z6945 u64 64),(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3593,(R Z7747 u64 64),Z3593,Z3593⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3614,(R Z7758 u64 64),(R u1 Z7 1)⟩,⟨Z913,Z5098,Z913,Z913⟩,⟨(R u4 Z1827 4),Z5864,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2729 53),(R Z6970 u64 64),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u1 Z181 1),Z3799,(R u1 Z181 1),(R u1 Z181 1)⟩,⟨Z1117,Z5429,Z1117,Z1117⟩,⟨Z2000,Z6186,Z2000,Z2000⟩,⟨Z2893,(R Z7264 u64 64),Z2893,Z2893⟩⟩,⟨⟨(R u26 Z450 26),Z4324,(R u26 Z450 26),(R u26 Z450 26)⟩,⟨(R (R u26 Z1310 26) u28 28),(R Z5545 u106 106),(R (R u26 Z1310 26) u28 28),(R (R u26 Z1310 26) u28 28)⟩,⟨(R u107 Z2232 107),Z6458,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u121 Z3038 121),(R Z7470 u46 46),(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨(R u78 Z688 78),Z4552,(R u78 Z688 78),(R u78 Z688 78)⟩,⟨(R u32 Z1557 32),(R Z5716 u106 106),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6658 u46 46),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3339,Z7647,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3649,(R Z7795 u64 64),(R u65 Z30 65)⟩,⟨(R Z968 u87 87),Z5130,(R Z968 u87 87),(R Z968 u87 87)⟩,⟨(R u68 Z1863 68),Z5978,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2750 117),(R Z7008 u64 64),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R Z254 u14 14),Z3839,(R Z254 u14 14),(R Z254 u14 14)⟩,⟨(R u23 Z1135 23),Z5462,(R u23 Z1135 23),(R u23 Z1135 23)⟩,⟨Z2028,Z6274,Z2028,Z2028⟩,⟨(R u57 Z2914 57),(R Z7348 u28 28),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u107 Z535 107),Z4378,(R u107 Z535 107),(R u107 Z535 107)⟩,⟨Z1377,Z5576,Z1377,Z1377⟩,⟨Z2308,(R Z6513 u28 28),Z2308,Z2308⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z7508 u46 46),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u78 Z704 78),(R Z4588 u106 106),(R u78 Z704 78),(R u78 Z704 78)⟩,⟨(R u32 Z1620 32),(R Z5750 u124 124),(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨Z2609,(R Z6706 u64 64),Z2609,Z2609⟩,⟨Z3386,(R Z7677 u64 64),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3707,Z7835,(R u4 (R u1 Z90 1) 4)⟩,⟨(R u68 Z1013 68),(R Z5152 u106 106),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u117 Z1917 117),Z6046,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 Z2783 117),(R Z7107 u28 28),(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u4 Z345 4),Z3877,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u32 (R u23 Z1187 23) 32),Z5495,(R u32 (R u23 Z1187 23) 32),(R u32 (R u23 Z1187 23) 32)⟩,⟨Z2072,Z6342,Z2072,Z2072⟩,⟨(R u121 Z2936 121),Z7401,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u68 Z590 68),(R Z4412 u124 124),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1469,Z5661,Z1469,Z1469⟩,⟨(R u78 Z2384 78),Z6545,(R u78 Z2384 78),(R u78 Z2384 78)⟩,⟨Z3208,(R Z7567 u28 28),Z3208,Z3208⟩⟩,⟨⟨(R u79 Z747 79),Z4691,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1712,(R Z5781 u106 106),Z1712,Z1712⟩,⟨Z2665,(R Z6818 u28 28),Z2665,Z2665⟩,⟨Z3446,(R Z7695 u28 28),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3759,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1076,(R Z5184 u124 124),Z1076,Z1076⟩,⟨Z1963,Z6122,Z1963,Z1963⟩,⟨(R u53 (R u23 Z2821 23) 53),(R Z7166 u64 64),(R u53 (R u23 Z2821 23) 53),(R u53 (R u23 Z2821 23) 53)⟩⟩,⟨⟨Z387,(R Z4152 u106 106),Z387,Z387⟩,⟨(R u57 (R u26 Z1239 26) 57),Z5524,(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨Z2138,Z6402,Z2138,Z2138⟩,⟨(R u57 Z2952 57),(R Z7441 u28 28),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u78 Z633 78),Z4508,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R u32 Z1504 32),(R Z5695 u124 124),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R u79 Z2447 79),Z6582,(R u79 Z2447 79),(R u79 Z2447 79)⟩,⟨Z3261,(R Z7619 u46 46),Z3261,Z3261⟩⟩,⟨⟨Z811,Z4718,Z811,Z811⟩,⟨Z1765,Z5833,Z1765,Z1765⟩,⟨Z2699,Z6869,Z2699,Z2699⟩,⟨Z3564,(R Z7724 u28 28),Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3619,(R (R Z7765 u46 46) u64 64),(R u1 Z12 1)⟩,⟨Z917,Z5103,Z917,Z917⟩,⟨(R u4 Z1834 4),Z5868,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2736 53),(R Z6978 u46 46),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u65 Z202 65),Z3806,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1121,Z5446,Z1121,Z1121⟩,⟨Z2007,Z6206,Z2007,Z2007⟩,⟨Z2899,(R Z7282 u64 64),Z2899,Z2899⟩⟩,⟨⟨(R (R Z490 u90 90) u106 106),Z4346,(R (R Z490 u90 90) u106 106),(R (R Z490 u90 90) u106 106)⟩,⟨Z1341,(R Z5549 u106 106),Z1341,Z1341⟩,⟨(R u107 Z2237 107),Z6471,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z3060,(R Z7479 u46 46),Z3060,Z3060⟩⟩,⟨⟨(R u78 Z692 78),(R Z4570 u106 106),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨(R u23 Z1564 23),Z5730,(R u23 Z1564 23),(R u23 Z1564 23)⟩,⟨Z2573,(R Z6670 u64 64),Z2573,Z2573⟩,⟨Z3353,(R Z7651 u64 64),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3674,(R Z7807 u64 64),(R u65 Z34 65)⟩,⟨(R u4 Z976 4),Z5136,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u53 Z1879 53),Z5990,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2755 53),Z7029,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u78 Z274 78),Z3859,(R u78 Z274 78),(R u78 Z274 78)⟩,⟨(R u23 Z1143 23),(R Z5468 u106 106),(R u23 Z1143 23),(R u23 Z1143 23)⟩,⟨Z2033,Z6302,Z2033,Z2033⟩,⟨(R u57 Z2920 57),(R Z7369 u64 64),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u4 Z551 4),(R Z4383 u106 106),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1390,Z5580,Z1390,Z1390⟩,⟨(R Z2319 u46 46),(R (R Z6519 u28 28) u46 46),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨(R Z3180 u64 64),(R Z7520 u28 28),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u79 Z735 79),Z4634,(R u79 Z735 79),(R u79 Z735 79)⟩,⟨(R (R u32 (R Z1631 u28 28) 32) u64 64),(R Z5763 u106 106),(R (R u32 (R Z1631 u28 28) 32) u64 64),(R (R u32 (R Z1631 u28 28) 32) u64 64)⟩,⟨Z2621,Z6721,Z2621,Z2621⟩,⟨Z3415,(R Z7682 u46 46),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3713,(R (R Z7839 u46 46) u64 64),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u53 (R u23 Z1027 23) 53),(R Z5156 u106 106),(R u53 (R u23 Z1027 23) 53),(R u53 (R u23 Z1027 23) 53)⟩,⟨Z1928,Z6062,Z1928,Z1928⟩,⟨(R u117 Z2787 117),(R Z7117 u64 64),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u4 Z352 4),Z3881,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u32 Z1197 32),Z5499,(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨(R Z2080 u112 112),Z6354,(R Z2080 u112 112),(R Z2080 u112 112)⟩,⟨(R u121 Z2940 121),Z7424,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z618,Z4418,Z618,Z618⟩,⟨Z1473,(R Z5667 u106 106),Z1473,Z1473⟩,⟨(R u48 Z2403 48),(R Z6553 u46 46),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨(R Z3233 u64 64),(R Z7578 u28 28),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u79 Z751 79),(R Z4699 u124 124),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1729,(R Z5785 u106 106),Z1729,Z1729⟩,⟨Z2670,(R Z6828 u64 64),Z2670,Z2670⟩,⟨Z3498,(R (R Z7704 u28 28) u64 64),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3763,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1093,Z5189,Z1093,Z1093⟩,⟨Z1971,Z6138,Z1971,Z1971⟩,⟨(R u117 Z2835 117),(R Z7187 u64 64),(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R u1 Z398 1),Z4170,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u57 Z1248 57),(R Z5529 u124 124),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2159 u46 46),Z6418,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u57 (R u26 Z2956 26) 57),Z7448,(R u57 (R u26 Z2956 26) 57),(R u57 (R u26 Z2956 26) 57)⟩⟩,⟨⟨(R u79 Z638 79),Z4512,(R u79 Z638 79),(R u79 Z638 79)⟩,⟨(R u32 (R u26 Z1511 26) 32),Z5701,(R u32 (R u26 Z1511 26) 32),(R u32 (R u26 Z1511 26) 32)⟩,⟨(R u48 Z2472 48),Z6610,(R u48 Z2472 48),(R u48 Z2472 48)⟩,⟨(R (R Z3312 u96 96) u124 124),(R Z7633 u28 28),(R (R Z3312 u96 96) u124 124),(R (R Z3312 u96 96) u124 124)⟩⟩,⟨⟨(R u65 Z843 65),(R Z4726 u124 124),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1790 u43 43),Z5837,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R Z2714 u124 124),(R (R Z6880 u46 46) u64 64),(R Z2714 u124 124),(R Z2714 u124 124)⟩,⟨Z3572,(R (R Z7728 u28 28) u46 46),Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3633,(R Z7781 u64 64),(R u65 Z21 65)⟩,⟨Z941,Z5109,Z941,Z941⟩,⟨(R u68 Z1848 68),(R Z5872 u124 124),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2740 117),(R Z6986 u28 28),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u65 Z212 65),Z3827,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1125,(R Z5451 u124 124),Z1125,Z1125⟩,⟨Z2012,Z6234,Z2012,Z2012⟩,⟨Z2904,(R (R Z7289 u46 46) u64 64),Z2904,Z2904⟩⟩,⟨⟨(R (R Z518 u15 15) u43 43),(R Z4358 u124 124),(R (R Z518 u15 15) u43 43),(R (R Z518 u15 15) u43 43)⟩,⟨(R Z1364 u28 28),Z5562,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u107 Z2241 107),(R Z6492 u64 64),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R (R Z3077 u28 28) u64 64),(R (R Z7485 u46 46) u64 64),(R (R Z3077 u28 28) u64 64),(R (R Z3077 u28 28) u64 64)⟩⟩,⟨⟨(R u78 Z696 78),(R Z4575 u106 106),(R u78 Z696 78),(R u78 Z696 78)⟩,⟨(R u79 Z1591 79),Z5741,(R u79 Z1591 79),(R u79 Z1591 79)⟩,⟨Z2585,Z6682,Z2585,Z2585⟩,⟨Z3372,Z7657,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3682,(R Z7812 u46 46),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u4 Z989 4),Z5142,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u117 Z1900 117),Z6006,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u53 Z2759 53),(R Z7035 u64 64),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u79 Z316 79),Z3863,(R u79 Z316 79),(R u79 Z316 79)⟩,⟨(R u23 Z1151 23),(R Z5472 u106 106),(R u23 Z1151 23),(R u23 Z1151 23)⟩,⟨(R u48 Z2050 48),Z6310,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u57 Z2927 57),(R Z7387 u64 64),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u4 Z564 4),Z4398,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R (R Z1441 u90 90) u96 96),(R Z5584 u124 124),(R (R Z1441 u90 90) u96 96),(R (R Z1441 u90 90) u96 96)⟩,⟨Z2325,(R (R Z6530 u28 28) u64 64),Z2325,Z2325⟩,⟨Z3196,Z7533,Z3196,Z3196⟩⟩,⟨⟨(R u79 Z739 79),Z4648,(R u79 Z739 79),(R u79 Z739 79)⟩,⟨(R u1 Z1668 1),(R Z5767 u106 106),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2639,(R Z6763 u64 64),Z2639,Z2639⟩,⟨Z3424,(R Z7686 u64 64),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3733,(R Z7844 u46 46),(R u4 Z152 4)⟩,⟨(R u53 (R u23 Z1039 23) 53),Z5170,(R u53 (R u23 Z1039 23) 53),(R u53 (R u23 Z1039 23) 53)⟩,⟨(R Z1945 u46 46),Z6082,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u53 Z2807 53),(R (R Z7124 u28 28) u46 46),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u68 Z366 68),Z3885,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1224,(R Z5503 u124 124),Z1224,Z1224⟩,⟨(R u57 Z2089 57),Z6370,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2944 121),(R Z7430 u46 46),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R (R Z622 u14 14) u15 15),(R Z4474 u106 106),(R (R Z622 u14 14) u15 15),(R (R Z622 u14 14) u15 15)⟩,⟨Z1495,(R Z5671 u106 106),Z1495,Z1495⟩,⟨(R u107 Z2438 107),Z6561,(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3242,(R Z7586 u28 28),Z3242,Z3242⟩⟩,⟨⟨(R u79 Z755 79),Z4706,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1738,Z5824,Z1738,Z1738⟩,⟨Z2675,(R Z6834 u28 28),Z2675,Z2675⟩,⟨Z3530,(R Z7715 u28 28),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3780,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1104,Z5419,Z1104,Z1104⟩,⟨Z1975,(R Z6154 u46 46),Z1975,Z1975⟩,⟨Z2859,(R Z7214 u64 64),Z2859,Z2859⟩⟩,⟨⟨(R u65 Z422 65),Z4182,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u121 Z1279 121),Z5534,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u107 Z2219 107),Z6430,(R u107 Z2219 107),(R u107 Z2219 107)⟩,⟨(R u57 Z3000 57),Z7454,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u78 Z680 78),Z4536,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R u78 Z1534 78),(R Z5705 u124 124),(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨(R (R u48 (R Z2480 u46 46) 48) u64 64),(R Z6626 u64 64),(R (R u48 (R Z2480 u46 46) 48) u64 64),(R (R u48 (R Z2480 u46 46) 48) u64 64)⟩,⟨(R (R (R Z3316 u96 96) u112 112) u124 124),(R (R Z7639 u28 28) u46 46),(R (R (R Z3316 u96 96) u112 112) u124 124),(R (R (R Z3316 u96 96) u112 112) u124 124)⟩⟩,⟨⟨Z859,Z4731,Z859,Z859⟩,⟨(R u107 Z1799 107),Z5856,(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨(R Z2718 u124 124),(R Z6916 u64 64),(R Z2718 u124 124),(R Z2718 u124 124)⟩,⟨Z3579,(R Z7740 u64 64),Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3642,(R Z7787 u46 46),(R u65 Z26 65)⟩,⟨Z958,Z5113,Z958,Z958⟩,⟨(R u68 Z1857 68),Z5962,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2744 117),Z6993,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨Z228,Z3832,Z228,Z228⟩,⟨(R u23 Z1130 23),Z5456,(R u23 Z1130 23),(R u23 Z1130 23)⟩,⟨Z2024,Z6258,Z2024,Z2024⟩,⟨Z2908,(R Z7306 u64 64),Z2908,Z2908⟩⟩,⟨⟨(R u79 Z525 79),Z4366,(R u79 Z525 79),(R u79 Z525 79)⟩,⟨Z1373,Z5572,Z1373,Z1373⟩,⟨(R u48 Z2259 48),(R Z6498 u28 28),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7501 u28 28),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u78 Z700 78),(R (R Z4580 u106 106) u124 124),(R u78 Z700 78),(R u78 Z700 78)⟩,⟨(R (R Z1601 u87 87) u96 96),Z5745,(R (R Z1601 u87 87) u96 96),(R (R Z1601 u87 87) u96 96)⟩,⟨Z2602,(R Z6694 u46 46),Z2602,Z2602⟩,⟨Z3380,Z7673,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3690,(R Z7826 u64 64),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u68 Z1006 68),Z5146,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u117 Z1909 117),Z6022,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2763 53),Z7073,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u4 Z335 4),Z3873,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1182,(R Z5485 u124 124),Z1182,Z1182⟩,⟨Z2060,Z6326,Z2060,Z2060⟩,⟨(R u121 Z2932 121),(R (R Z7394 u46 46) u64 64),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u68 Z581 68),Z4408,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R (R Z1445 u96 96) u124 124),Z5657,(R (R Z1445 u96 96) u124 124),(R (R Z1445 u96 96) u124 124)⟩,⟨Z2346,Z6537,Z2346,Z2346⟩,⟨Z3200,(R Z7556 u64 64),Z3200,Z3200⟩⟩,⟨⟨(R u79 Z743 79),Z4679,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u65 Z1694 65),(R Z5777 u106 106),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2660,Z6787,Z2660,Z2660⟩,⟨Z3430,(R Z7691 u28 28),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3739,(R Z7849 u46 46),(R u4 Z156 4)⟩,⟨(R u117 Z1059 117),(R Z5180 u124 124),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1952,(R Z6098 u64 64),Z1952,Z1952⟩,⟨(R u53 Z2817 53),(R Z7136 u64 64),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u68 Z373 68),Z4134,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R (R Z1232 u87 87) u96 96),(R Z5507 u124 124),(R (R Z1232 u87 87) u96 96),(R (R Z1232 u87 87) u96 96)⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z6386 u46 46),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u57 Z2948 57),(R Z7435 u28 28),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u79 (R u78 Z628 78) 79),Z4499,(R u79 (R u78 Z628 78) 79),(R u79 (R u78 Z628 78) 79)⟩,⟨Z1499,Z5685,Z1499,Z1499⟩,⟨(R u79 Z2443 79),(R Z6568 u64 64),(R u79 Z2443 79),(R u79 Z2443 79)⟩,⟨Z3247,(R Z7604 u64 64),Z3247,Z3247⟩⟩,⟨⟨(R u48 (R u32 Z777 32) 48),(R Z4711 u124 124),(R u48 (R u32 Z777 32) 48),(R u48 (R u32 Z777 32) 48)⟩,⟨Z1761,(R Z5829 u124 124),Z1761,Z1761⟩,⟨Z2691,(R Z6847 u64 64),Z2691,Z2691⟩,⟨Z3538,(R Z7720 u28 28),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3786,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1110,Z5425,Z1110,Z1110⟩,⟨Z1984,Z6170,Z1984,Z1984⟩,⟨(R Z2883 u64 64),(R Z7238 u28 28),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u65 Z430 65),Z4188,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u26 Z1294 26),(R Z5539 u124 124),(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨(R u107 Z2223 107),(R Z6450 u28 28),(R u107 Z2223 107),(R u107 Z2223 107)⟩,⟨(R u57 Z3012 57),Z7459,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u78 Z684 78),(R Z4544 u124 124),(R u78 Z684 78),(R u78 Z684 78)⟩,⟨(R (R Z1548 u90 90) u96 96),(R Z5712 u106 106),(R (R Z1548 u90 90) u96 96),(R (R Z1548 u90 90) u96 96)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6642,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3321,Z7643,Z3321,Z3321⟩⟩,⟨⟨(R u26 Z882 26),Z5091,(R u26 Z882 26),(R u26 Z882 26)⟩,⟨Z1814,(R Z5860 u124 124),Z1814,Z1814⟩,⟨(R u53 Z2725 53),Z6953,(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3594,(R Z7753 u64 64),Z3594,Z3594⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3615,(R Z7759 u46 46),(R u1 Z8 1)⟩,⟨(R Z914 u90 90),(R Z5099 u124 124),(R Z914 u90 90),(R Z914 u90 90)⟩,⟨(R u4 Z1828 4),Z5865,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2731 53),(R Z6971 u28 28),(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u1 Z186 1),Z3801,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1118,Z5430,Z1118,Z1118⟩,⟨Z2001,(R Z6190 u28 28),Z2001,Z2001⟩,⟨Z2894,(R Z7271 u64 64),Z2894,Z2894⟩⟩,⟨⟨(R u26 Z456 26),(R Z4330 u106 106),(R u26 Z456 26),(R u26 Z456 26)⟩,⟨(R (R u26 Z1311 26) u28 28),(R Z5546 u106 106),(R (R u26 Z1311 26) u28 28),(R (R u26 Z1311 26) u28 28)⟩,⟨(R u107 Z2233 107),Z6462,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u121 (R u107 Z3039 107) 121),(R Z7473 u64 64),(R u121 (R u107 Z3039 107) 121),(R u121 (R u107 Z3039 107) 121)⟩⟩,⟨⟨(R u78 Z689 78),(R Z4560 u106 106),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R u32 (R u23 Z1558 23) 32),Z5726,(R u32 (R u23 Z1558 23) 32),(R u32 (R u23 Z1558 23) 32)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6661,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3341,(R Z7648 u46 46),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3651,(R Z7799 u46 46),(R u65 Z31 65)⟩,⟨(R Z969 u87 87),Z5132,(R Z969 u87 87),(R Z969 u87 87)⟩,⟨(R u68 Z1864 68),Z5982,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2751 117),(R Z7021 u64 64),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u78 Z262 78),Z3841,(R u78 Z262 78),(R u78 Z262 78)⟩,⟨(R u23 Z1136 23),Z5463,(R u23 Z1136 23),(R u23 Z1136 23)⟩,⟨Z2029,(R Z6278 u46 46),Z2029,Z2029⟩,⟨(R u57 Z2916 57),(R Z7350 u28 28),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u107 (R u79 Z538 79) 107),Z4380,(R u107 (R u79 Z538 79) 107),(R u107 (R u79 Z538 79) 107)⟩,⟨Z1381,Z5577,Z1381,Z1381⟩,⟨Z2310,(R Z6514 u28 28),Z2310,Z2310⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7511 u64 64),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u79 Z732 79),Z4626,(R u79 Z732 79),(R u79 Z732 79)⟩,⟨(R (R u32 (R Z1628 u28 28) 32) u64 64),(R Z5751 u124 124),(R (R u32 (R Z1628 u28 28) 32) u64 64),(R (R u32 (R Z1628 u28 28) 32) u64 64)⟩,⟨Z2610,(R Z6708 u64 64),Z2610,Z2610⟩,⟨Z3390,(R Z7678 u46 46),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3708,(R Z7836 u64 64),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u68 Z1015 68),(R Z5153 u106 106),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1919,Z6054,Z1919,Z1919⟩,⟨(R u117 Z2784 117),Z7108,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u4 Z346 4),Z3878,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u32 (R u23 Z1190 23) 32),(R Z5496 u124 124),(R u32 (R u23 Z1190 23) 32),(R u32 (R u23 Z1190 23) 32)⟩,⟨(R Z2077 u112 112),(R Z6346 u64 64),(R Z2077 u112 112),(R Z2077 u112 112)⟩,⟨(R u121 Z2937 121),(R Z7407 u46 46),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u68 Z592 68),Z4414,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1470,Z5662,Z1470,Z1470⟩,⟨(R u78 Z2394 78),Z6546,(R u78 Z2394 78),(R u78 Z2394 78)⟩,⟨Z3209,Z7568,Z3209,Z3209⟩⟩,⟨⟨(R u79 Z748 79),Z4692,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1720,(R Z5782 u106 106),Z1720,Z1720⟩,⟨Z2666,Z6819,Z2666,Z2666⟩,⟨Z3477,(R (R Z7696 u28 28) u64 64),Z3477,Z3477⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3760,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1087,Z5186,Z1087,Z1087⟩,⟨Z1965,(R Z6126 u28 28),Z1965,Z1965⟩,⟨(R u53 (R u23 Z2822 23) 53),(R (R Z7169 u46 46) u64 64),(R u53 (R u23 Z2822 23) 53),(R u53 (R u23 Z2822 23) 53)⟩⟩,⟨⟨(R u1 Z389 1),Z4158,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u57 (R u26 Z1242 26) 57),Z5526,(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨Z2140,(R Z6406 u28 28),Z2140,Z2140⟩,⟨(R u57 (R u26 Z2953 26) 57),(R (R Z7443 u28 28) u64 64),(R u57 (R u26 Z2953 26) 57),(R u57 (R u26 Z2953 26) 57)⟩⟩,⟨⟨(R u78 Z634 78),Z4509,(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R u26 Z1505 26),Z5697,(R u26 Z1505 26),(R u26 Z1505 26)⟩,⟨(R u48 Z2459 48),(R Z6586 u46 46),(R u48 Z2459 48),(R u48 Z2459 48)⟩,⟨Z3263,(R Z7622 u64 64),Z3263,Z3263⟩⟩,⟨⟨(R u1 Z814 1),Z4720,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1787 u43 43),Z5834,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2704,(R Z6873 u64 64),Z2704,Z2704⟩,⟨Z3566,(R Z7725 u28 28),Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3620,(R Z7767 u64 64),(R u1 Z14 1)⟩,⟨(R u23 Z922 23),Z5104,(R u23 Z922 23),(R u23 Z922 23)⟩,⟨(R u4 Z1836 4),(R Z5869 u124 124),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2737 117),(R Z6981 u64 64),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u65 Z206 65),Z3808,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1122,Z5448,Z1122,Z1122⟩,⟨Z2008,Z6210,Z2008,Z2008⟩,⟨Z2901,Z7284,Z2901,Z2901⟩⟩,⟨⟨Z493,Z4350,Z493,Z493⟩,⟨Z1358,(R Z5550 u106 106),Z1358,Z1358⟩,⟨(R u107 Z2238 107),(R Z6478 u46 46),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R Z3073 u64 64),(R Z7482 u64 64),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u78 Z693 78),(R Z4572 u106 106),(R u78 Z693 78),(R u78 Z693 78)⟩,⟨Z1566,Z5731,Z1566,Z1566⟩,⟨Z2576,(R Z6672 u64 64),Z2576,Z2576⟩,⟨Z3355,Z7654,Z3355,Z3355⟩⟩⟩,⟨⟨⟨Z35,Z3675,(R Z7808 u46 46),Z35⟩,⟨(R u4 Z980 4),Z5137,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u53 Z1885 53),Z5994,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2756 53),(R Z7030 u64 64),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨Z277,Z3860,Z277,Z277⟩,⟨(R u23 Z1146 23),(R Z5469 u106 106),(R u23 Z1146 23),(R u23 Z1146 23)⟩,⟨(R u48 Z2038 48),(R Z6305 u28 28),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u57 Z2921 57),(R Z7376 u64 64),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4384 u106 106),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1391,(R Z5581 u124 124),Z1391,Z1391⟩,⟨(R Z2320 u46 46),(R Z6522 u28 28),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨(R (R Z3181 u46 46) u64 64),(R (R Z7521 u28 28) u64 64),(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨(R u79 Z736 79),Z4636,(R u79 Z736 79),(R u79 Z736 79)⟩,⟨(R (R u32 (R Z1632 u28 28) 32) u64 64),(R Z5764 u106 106),(R (R u32 (R Z1632 u28 28) 32) u64 64),(R (R u32 (R Z1632 u28 28) 32) u64 64)⟩,⟨Z2623,Z6725,Z2623,Z2623⟩,⟨Z3417,(R Z7683 u46 46),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3715,(R Z7841 u64 64),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u53 Z1032 53),Z5166,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1931,Z6070,Z1931,Z1931⟩,⟨(R u117 Z2788 117),(R Z7118 u28 28),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u4 Z353 4),Z3882,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u32 Z1200 32),(R Z5500 u124 124),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R Z2081 u112 112),(R Z6358 u28 28),(R Z2081 u112 112),(R Z2081 u112 112)⟩,⟨(R u121 Z2941 121),Z7425,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z619,Z4419,Z619,Z619⟩,⟨Z1475,(R Z5668 u106 106),Z1475,Z1475⟩,⟨(R u48 Z2404 48),(R Z6554 u46 46),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨(R Z3234 u64 64),(R Z7579 u28 28),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u79 Z752 79),(R Z4700 u124 124),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1734,(R (R Z5786 u106 106) u124 124),Z1734,Z1734⟩,⟨Z2671,(R Z6829 u28 28),Z2671,Z2671⟩,⟨Z3505,(R (R Z7708 u28 28) u46 46),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3775,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1098,(R Z5190 u124 124),Z1098,Z1098⟩,⟨Z1972,Z6142,Z1972,Z1972⟩,⟨(R u117 Z2843 117),Z7193,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u65 Z415 65),Z4174,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 Z1274 121),Z5530,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R Z2161 u46 46),Z6422,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u121 Z2977 121),Z7450,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u79 Z639 79),(R Z4516 u106 106),(R u79 Z639 79),(R u79 Z639 79)⟩,⟨(R u32 (R u26 Z1513 26) 32),(R Z5702 u124 124),(R u32 (R u26 Z1513 26) 32),(R u32 (R u26 Z1513 26) 32)⟩,⟨(R (R u48 (R Z2475 u46 46) 48) u64 64),(R Z6614 u46 46),(R (R u48 (R Z2475 u46 46) 48) u64 64),(R (R u48 (R Z2475 u46 46) 48) u64 64)⟩,⟨(R (R (R Z3313 u96 96) u112 112) u124 124),(R Z7634 u28 28),(R (R (R Z3313 u96 96) u112 112) u124 124),(R (R (R Z3313 u96 96) u112 112) u124 124)⟩⟩,⟨⟨(R u65 Z845 65),(R Z4727 u124 124),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1791 u43 43),Z5853,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2715,(R Z6882 u64 64),Z2715,Z2715⟩,⟨Z3574,(R (R (R Z7729 u28 28) u46 46) u64 64),Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3635,(R Z7783 u46 46),(R u65 Z22 65)⟩,⟨Z945,Z5110,Z945,Z945⟩,⟨(R u68 Z1851 68),Z5914,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2741 117),(R Z6989 u28 28),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u65 Z213 65),Z3828,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1126,Z5452,Z1126,Z1126⟩,⟨Z2013,(R Z6250 u28 28),Z2013,Z2013⟩,⟨Z2905,(R Z7291 u64 64),Z2905,Z2905⟩⟩,⟨⟨(R (R Z519 u15 15) u43 43),(R Z4360 u124 124),(R (R Z519 u15 15) u43 43),(R (R Z519 u15 15) u43 43)⟩,⟨Z1367,(R Z5563 u124 124),Z1367,Z1367⟩,⟨Z2242,(R Z6493 u28 28),Z2242,Z2242⟩,⟨(R (R Z3078 u28 28) u64 64),(R Z7487 u64 64),(R (R Z3078 u28 28) u64 64),(R (R Z3078 u28 28) u64 64)⟩⟩,⟨⟨(R u78 Z697 78),(R Z4576 u106 106),(R u78 Z697 78),(R u78 Z697 78)⟩,⟨Z1592,Z5742,Z1592,Z1592⟩,⟨Z2598,(R Z6686 u64 64),Z2598,Z2598⟩,⟨Z3373,(R Z7659 u64 64),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3684,(R (R Z7814 u46 46) u64 64),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u68 Z999 68),Z5143,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u117 Z1903 117),Z6010,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2760 53),(R Z7052 u64 64),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u79 Z322 79),Z3864,(R u79 Z322 79),(R u79 Z322 79)⟩,⟨(R u23 Z1153 23),Z5482,(R u23 Z1153 23),(R u23 Z1153 23)⟩,⟨Z2053,Z6314,Z2053,Z2053⟩,⟨(R u57 Z2928 57),Z7389,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u68 Z574 68),Z4402,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R (R (R Z1442 u90 90) u96 96) u124 124),(R Z5585 u124 124),(R (R (R Z1442 u90 90) u96 96) u124 124),(R (R (R Z1442 u90 90) u96 96) u124 124)⟩,⟨Z2342,(R (R Z6531 u28 28) u64 64),Z2342,Z2342⟩,⟨Z3197,(R Z7538 u64 64),Z3197,Z3197⟩⟩,⟨⟨(R u79 Z740 79),Z4674,(R u79 Z740 79),(R u79 Z740 79)⟩,⟨Z1680,(R Z5774 u106 106),Z1680,Z1680⟩,⟨Z2645,(R Z6778 u64 64),Z2645,Z2645⟩,⟨Z3425,(R Z7687 u64 64),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3735,(R (R Z7845 u46 46) u64 64),(R u4 Z153 4)⟩,⟨(R u53 Z1043 53),Z5171,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R Z1948 u46 46),(R Z6086 u46 46),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u53 Z2808 53),(R Z7125 u28 28),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u68 Z367 68),Z3886,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R (R Z1229 u87 87) u96 96),Z5504,(R (R Z1229 u87 87) u96 96),(R (R Z1229 u87 87) u96 96)⟩,⟨(R u57 Z2100 57),Z6377,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 Z2945 121),Z7432,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R (R Z623 u14 14) u15 15),(R Z4476 u106 106),(R (R Z623 u14 14) u15 15),(R (R Z623 u14 14) u15 15)⟩,⟨Z1496,Z5681,Z1496,Z1496⟩,⟨(R u107 Z2439 107),Z6562,(R u107 Z2439 107),(R u107 Z2439 107)⟩,⟨Z3244,(R (R Z7587 u28 28) u64 64),Z3244,Z3244⟩⟩,⟨⟨(R u79 Z756 79),Z4708,(R u79 Z756 79),(R u79 Z756 79)⟩,⟨Z1744,(R Z5825 u124 124),Z1744,Z1744⟩,⟨Z2677,(R Z6836 u28 28),Z2677,Z2677⟩,⟨Z3531,(R (R Z7717 u28 28) u64 64),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3782,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1105,Z5420,Z1105,Z1105⟩,⟨Z1976,Z6158,Z1976,Z1976⟩,⟨Z2878,Z7228,Z2878,Z2878⟩⟩,⟨⟨(R u65 Z424 65),Z4185,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u121 Z1280 121),Z5536,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u107 Z2220 107),(R Z6434 u46 46),(R u107 Z2220 107),(R u107 Z2220 107)⟩,⟨(R u57 Z3001 57),Z7455,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u78 Z681 78),Z4538,(R u78 Z681 78),(R u78 Z681 78)⟩,⟨Z1535,(R Z5706 u124 124),Z1535,Z1535⟩,⟨Z2507,Z6630,Z2507,Z2507⟩,⟨Z3317,(R Z7640 u28 28),Z3317,Z3317⟩⟩,⟨⟨Z864,Z4732,Z864,Z864⟩,⟨(R u107 Z1802 107),(R Z5857 u124 124),(R u107 Z1802 107),(R u107 Z1802 107)⟩,⟨(R u53 Z2721 53),(R Z6931 u64 64),(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3589,(R Z7744 u46 46),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3644,(R Z7790 u64 64),(R u65 Z27 65)⟩,⟨(R Z964 u87 87),Z5114,(R Z964 u87 87),(R Z964 u87 87)⟩,⟨(R u68 Z1859 68),Z5966,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2745 117),(R Z7000 u64 64),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R Z249 u14 14),Z3833,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨(R u23 Z1131 23),Z5458,(R u23 Z1131 23),(R u23 Z1131 23)⟩,⟨Z2025,Z6262,Z2025,Z2025⟩,⟨Z2909,Z7333,Z2909,Z2909⟩⟩,⟨⟨(R u107 (R u79 Z526 79) 107),Z4368,(R u107 (R u79 Z526 79) 107),(R u107 (R u79 Z526 79) 107)⟩,⟨Z1374,Z5573,Z1374,Z1374⟩,⟨(R Z2266 u43 43),(R Z6502 u28 28),(R Z2266 u43 43),(R Z2266 u43 43)⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7502,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u78 Z701 78),(R Z4584 u106 106),(R u78 Z701 78),(R u78 Z701 78)⟩,⟨(R u32 Z1608 32),Z5746,(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨Z2606,(R (R Z6698 u46 46) u64 64),Z2606,Z2606⟩,⟨Z3382,(R Z7674 u46 46),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3691,(R (R Z7829 u46 46) u64 64),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u68 Z1008 68),Z5147,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u117 Z1911 117),(R Z6026 u64 64),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u117 Z2780 117),(R Z7081 u64 64),(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u4 Z339 4),Z3874,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u23 Z1183 23),Z5486,(R u23 Z1183 23),(R u23 Z1183 23)⟩,⟨Z2062,Z6330,Z2062,Z2062⟩,⟨(R u121 Z2933 121),(R Z7396 u64 64),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u68 Z586 68),(R Z4409 u124 124),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R (R (R Z1446 u90 90) u96 96) u124 124),Z5658,(R (R (R Z1446 u90 90) u96 96) u124 124),(R (R (R Z1446 u90 90) u96 96) u124 124)⟩,⟨Z2347,Z6538,Z2347,Z2347⟩,⟨Z3203,(R Z7560 u64 64),Z3203,Z3203⟩⟩,⟨⟨(R u79 Z744 79),(R Z4682 u124 124),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u65 Z1698 65),(R Z5778 u106 106),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2661,(R Z6792 u64 64),Z2661,Z2661⟩,⟨Z3441,(R Z7692 u28 28),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3741,(R (R Z7850 u46 46) u64 64),(R u4 Z157 4)⟩,⟨(R u117 Z1067 117),Z5181,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1954,Z6102,Z1954,Z1954⟩,⟨(R u53 Z2818 53),(R Z7144 u64 64),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u68 Z377 68),Z4142,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R (R Z1233 u87 87) u96 96),Z5508,(R (R Z1233 u87 87) u96 96),(R (R Z1233 u87 87) u96 96)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z6390,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u57 Z2949 57),(R Z7438 u28 28),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u79 (R u78 Z629 78) 79),Z4500,(R u79 (R u78 Z629 78) 79),(R u79 (R u78 Z629 78) 79)⟩,⟨Z1500,Z5686,Z1500,Z1500⟩,⟨(R u107 Z2444 107),Z6570,(R u107 Z2444 107),(R u107 Z2444 107)⟩,⟨Z3258,(R Z7611 u64 64),Z3258,Z3258⟩⟩,⟨⟨(R u48 (R u32 Z778 32) 48),(R Z4712 u124 124),(R u48 (R u32 Z778 32) 48),(R u48 (R u32 Z778 32) 48)⟩,⟨(R Z1762 u106 106),Z5830,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2692,Z6850,Z2692,Z2692⟩,⟨Z3540,(R Z7721 u28 28),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3787,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1113,Z5426,Z1113,Z1113⟩,⟨Z1986,Z6174,Z1986,Z1986⟩,⟨(R Z2884 u64 64),(R (R Z7247 u28 28) u64 64),(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨(R u65 Z431 65),Z4314,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u26 Z1296 26),Z5540,(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨(R u107 Z2224 107),Z6453,(R u107 Z2224 107),(R u107 Z2224 107)⟩,⟨(R u57 Z3014 57),(R Z7460 u64 64),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u78 Z685 78),Z4546,(R u78 Z685 78),(R u78 Z685 78)⟩,⟨Z1553,(R Z5713 u106 106),Z1553,Z1553⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6646,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3323,Z7644,Z3323,Z3323⟩⟩,⟨⟨Z887,(R Z5092 u106 106),Z887,Z887⟩,⟨Z1818,(R Z5861 u124 124),Z1818,Z1818⟩,⟨(R u53 Z2726 53),Z6961,(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3595,Z7754,Z3595,Z3595⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36331 ok36331)
