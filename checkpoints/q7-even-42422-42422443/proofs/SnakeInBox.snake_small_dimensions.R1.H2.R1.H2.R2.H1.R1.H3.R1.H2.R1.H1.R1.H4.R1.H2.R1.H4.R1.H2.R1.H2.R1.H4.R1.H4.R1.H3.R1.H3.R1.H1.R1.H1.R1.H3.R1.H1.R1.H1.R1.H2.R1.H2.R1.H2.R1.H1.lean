import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def s28816 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 102265185689658) (lf 90119) (lf 90119)) (node (lf 3154468875) (lf 1035953269224816740) (lf 3154468875) (lf 3154468875)) (node (lf 123709085573321) (lf 1144052852273938522) (lf 123709085573321) (lf 123709085573321)) (node (lf 958549) (lf 7010609512704666730528) (lf 958549) (lf 958549))) (node (node (lf 11476885643) (lf 1026932874152804428) (lf 11476885643) (lf 11476885643)) (node (lf 170428463464486) (lf 1135033558256893996) (lf 170428463464486) (lf 170428463464486)) (node (lf 1777753) (lf 1507427) (lf 1777753) (lf 1777753)) (node (lf 17249042656) (lf 14496956504) (lf 17249042656) (lf 17249042656))) (node (node (lf 954846693886673028) (lf 6040158236) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 4228358177) (lf 963869282344288308) (lf 4228358177) (lf 4228358177)) (node (lf 1876069) (lf 7010609501709550452748) (lf 1876069) (lf 1876069)) (node (lf 3440955) (lf 118761215164496) (lf 3440955) (lf 3440955))) (node (node (lf 855771900802187414) (lf 1026938369496236060) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 1663051) (lf 8412670172889455689804) (lf 1663051) (lf 1663051)) (node (lf 2056395) (lf 720658410059857942) (lf 2056395) (lf 2056395)) (lf 3408241))) (node (node (node (lf 1597587) (lf 116557158711340) (lf 1597587) (lf 1597587)) (node (lf 11142328842320922066958) (lf 1008905279020367916) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 14295916739) (lf 15234875406) (lf 14295916739) (lf 14295916739)) (node (lf 17114783959) (lf 855780697230000164) (lf 17114783959) (lf 17114783959))) (node (node (lf 113810124972175) (lf 1008922873689800788) (lf 113810124972175) (lf 113810124972175)) (node (lf 105016045559963) (lf 1144016568389681198) (lf 105016045559963) (lf 105016045559963)) (node (lf 1008925627905638552) (lf 1022435876628267088) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 3244301) (lf 936853188446388286) (lf 3244301) (lf 3244301))) (node (node (lf 10268893333) (lf 138546786975772) (lf 10268893333) (lf 10268893333)) (node (lf 55531042086981) (lf 7822338323837052616762) (lf 55531042086981) (lf 55531042086981)) (node (lf 57731273252903) (lf 7305658328797149446158) (lf 57731273252903) (lf 57731273252903)) (lf 3391821)) (node (node (lf 123156108083344) (lf 1144052852273938460) (lf 123156108083344) (lf 123156108083344)) (node (lf 44535388921869) (lf 9371972922318135263308) (lf 44535388921869) (lf 44535388921869)) (node (lf 16980484301) (lf 7305757412386998288406) (lf 16980484301) (lf 16980484301)) (lf 3473785))) (node (node (node (lf 1171591) (lf 123154228576302) (lf 1171591) (lf 1171591)) (node (lf 12148170915) (lf 963882476215304236) (lf 12148170915) (lf 12148170915)) (node (lf 119311307415701) (lf 124806919045146) (lf 119311307415701) (lf 119311307415701)) (node (lf 1711436586065756268) (lf 107764488994884) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 14026940559) (lf 1144037459580928096) (lf 14026940559) (lf 14026940559)) (node (lf 8389107771) (lf 1026937269984591918) (lf 8389107771) (lf 8389107771)) (node (lf 52232909938767) (lf 7674485122781442850828) (lf 52232909938767) (lf 52232909938767)) (node (lf 3244315) (lf 140753059119208) (lf 3244315) (lf 3244315))) (node (node (lf 102815008776339) (lf 963872580610506780) (lf 102815008776339) (lf 102815008776339)) (node (lf 56630687948871) (lf 8265096210403906191418) (lf 56630687948871) (lf 56630687948871)) (node (lf 860261) (lf 17181032462) (lf 860261) (lf 860261)) (lf 3178841)) (node (node (lf 1026913085091496068) (lf 963869286907691060) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 1062963875027648652) (lf 9298194954321929224270) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 139654017630414) (lf 1044931880908816410) (lf 139654017630414) (lf 139654017630414)) (lf 3473791))) (node (node (node (lf 1646737) (lf 954865384644313146) (lf 1646737) (lf 1646737)) (node (lf 103916265447589) (lf 1008923970718318636) (lf 103916265447589) (lf 103916265447589)) (node (lf 12617996333166656897046) (lf 1022435873809694758) (lf 12617996333166656897046) (lf 12617996333166656897046)) (node (lf 1720444884831944766) (lf 12752126014) (lf 1720444884831944766) (lf 1720444884831944766))) (node (node (lf 12013707411) (lf 113260301500444) (lf 12013707411) (lf 12013707411)) (node (lf 16912982202) (lf 1135032458745249838) (lf 16912982202) (lf 16912982202)) (node (lf 123709622460577) (lf 7674566187574735667212) (lf 123709622460577) (lf 123709622460577)) (node (lf 3457325) (lf 140750239809598) (lf 3457325) (lf 3457325))) (node (node (lf 33537050976269) (lf 954876376337989660) (lf 33537050976269) (lf 33537050976269)) (node (lf 7047028807) (lf 8412724206189379584058) (lf 7047028807) (lf 7047028807)) (node (lf 909355) (lf 140749300727828) (lf 909355) (lf 909355)) (lf 3514795)) (node (node (lf 11342766245) (lf 963883580558852174) (lf 11342766245) (lf 11342766245)) (node (lf 936862535504150670) (lf 1008923970718351446) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 2007267) (lf 127553684439066) (lf 2007267) (lf 2007267)) (lf 116553869918215)))) (node (node (node (node (lf 1138821) (lf 117658348478550) (lf 1138821) (lf 1138821)) (node (lf 102266058326154) (lf 102258474074156) (lf 102266058326154) (lf 102266058326154)) (node (lf 1008921229322190992) (lf 9372081019704308629600) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 8389566517) (lf 107762877497376) (lf 8389566517) (lf 8389566517))) (node (node (lf 24740957921293) (lf 963883578881130574) (lf 24740957921293) (lf 24740957921293)) (node (lf 12416614568) (lf 1008905279020367918) (lf 12416614568) (lf 12416614568)) (node (lf 6510288981) (lf 17181376611) (lf 6510288981) (lf 6510288981)) (node (lf 3293443) (lf 1441886) (lf 3293443) (lf 3293443))) (node (node (lf 10256777027746147745798) (lf 138546786959388) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 21475344416) (lf 1008905279020679220) (lf 21475344416) (lf 21475344416)) (node (lf 107598678076771388835266596) (lf 114358605185036) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3350935) (lf 17181573200) (lf 3350935) (lf 3350935))) (node (node (lf 1318945) (lf 126450683035676) (lf 1318945) (lf 1318945)) (node (lf 5302214723) (lf 8265105227498765598796) (lf 5302214723) (lf 5302214723)) (node (lf 893029) (lf 101166882144278) (lf 893029) (lf 893029)) (lf 3506545))) (node (node (node (lf 106501) (lf 126450682658821) (lf 106501) (lf 106501)) (node (lf 1450152) (lf 918836583665713196) (lf 1450152) (lf 1450152)) (node (lf 963886882651390098) (lf 1022425976996937748) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 25233883240) (lf 140748494979108) (lf 25233883240) (lf 25233883240))) (node (node (lf 927828394321764486) (lf 1135023663256404052) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 105015911276715) (lf 1008918473160097838) (lf 105015911276715) (lf 105015911276715)) (node (lf 52232909840411) (lf 1044959922079203408) (lf 52232909840411) (lf 52232909840411)) (node (lf 3244303) (lf 13154844740) (lf 3244303) (lf 3244303))) (node (node (lf 10805780629) (lf 927840484519739420) (lf 10805780629) (lf 10805780629)) (node (lf 125907840311491) (lf 8486421110491804434490) (lf 125907840311491) (lf 125907840311491)) (node (lf 131407143297191) (lf 11812323342) (lf 131407143297191) (lf 131407143297191)) (lf 3359055)) (node (node (lf 12013838499) (lf 117658348077100) (lf 12013838499) (lf 12013838499)) (node (lf 12249124496039062568972) (lf 8412670173988967317582) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 1040495) (lf 891795195900248086) (lf 1040495) (lf 1040495)) (lf 3219847))) (node (node (node (lf 598041) (lf 126450682675207) (lf 598041) (lf 598041)) (node (lf 837768498751226002) (lf 1035940071326973996) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 972894631594852500) (lf 124806382223392) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 14020088513050675347516) (lf 12349472862) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 11879587985) (lf 1135032459349426276) (lf 11879587985) (lf 11879587985)) (node (lf 4094074925) (lf 1026938369496236078) (lf 4094074925) (lf 4094074925)) (node (lf 12913288357932668993614) (lf 7010429357724455305228) (lf 12913288357932668993614) (lf 12913288357932668993614)) (node (lf 3490077) (lf 891816086621175868) (lf 3490077) (lf 3490077))) (node (node (lf 102265185853578) (lf 1035930175722176540) (lf 102265185853578) (lf 102265185853578)) (node (lf 118211393151171) (lf 9371900854828492554298) (lf 118211393151171) (lf 118211393151171)) (node (lf 128108541542600) (lf 5903651739295679725588) (lf 128108541542600) (lf 128108541542600)) (lf 3440987)) (node (node (lf 6912548903) (lf 963872585442574394) (lf 6912548903) (lf 6912548903)) (node (lf 52232238784527) (lf 8486466160781729382484) (lf 52232238784527) (lf 52232238784527)) (node (lf 202317522370640) (lf 12349292570) (lf 202317522370640) (lf 202317522370640)) (lf 10604306460))) (node (node (node (lf 7379454317793767374980) (lf 1008908580172857402) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 134702591025317) (lf 123151745499180) (lf 134702591025317) (lf 134702591025317)) (node (lf 119311441748119) (lf 124807187660860) (lf 119311441748119) (lf 119311441748119)) (node (lf 141304358953151) (lf 936856486444400708) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 14161207443) (lf 123155906297884) (lf 14161207443) (lf 14161207443)) (node (lf 4228341807) (lf 7822257255745224917044) (lf 4228341807) (lf 4228341807)) (node (lf 123709555343520) (lf 846773496364630028) (lf 123709555343520) (lf 123709555343520)) (node (lf 3457327) (lf 13154107460) (lf 3457327) (lf 3457327))) (node (node (lf 88521357615255) (lf 1026933971449659420) (lf 88521357615255) (lf 88521357615255)) (node (lf 7047094345) (lf 8486529196882861523002) (lf 7047094345) (lf 7047094345)) (node (lf 109412288176133264657432618) (lf 103364025614356) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3457381)) (node (node (lf 11879653541) (lf 116558836482132) (lf 11879653541) (lf 11879653541)) (node (lf 1071970524325265550) (lf 8486511197877514797142) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 2023635) (lf 8560036935707285307424) (lf 2023635) (lf 2023635)) (lf 123151744991237)))) (node (node (node (node (lf 1138823) (lf 138549069389948) (lf 1138823) (lf 1138823)) (node (lf 11068532865973856059428) (lf 6040174636) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 5839167571) (lf 124806382059532) (lf 5839167571) (lf 5839167571)) (node (lf 16980549861) (lf 936836689732173856) (lf 16980549861) (lf 16980549861))) (node (node (lf 79174300680324) (lf 1008919575154917454) (lf 79174300680324) (lf 79174300680324)) (node (lf 1531963) (lf 927843783054671918) (lf 1531963) (lf 1531963)) (node (lf 123709622509781) (lf 15235252284) (lf 123709622509781) (lf 123709622509781)) (node (lf 3383707) (lf 17181311070) (lf 3383707) (lf 3383707))) (node (node (lf 711652314142883974) (lf 112155286683676) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 13356277955) (lf 9298167918430513791028) (lf 13356277955) (lf 13356277955)) (node (lf 128108474179749) (lf 127552744914956) (lf 128108474179749) (lf 128108474179749)) (node (lf 3473729) (lf 17181638744) (lf 3473729) (lf 3473729))) (node (node (lf 6509830169) (lf 1035951066443415580) (lf 6509830169) (lf 6509830169)) (node (lf 6107521035) (lf 9371909871923351961676) (lf 6107521035) (lf 6107521035)) (node (lf 8389501029) (lf 846777895082229782) (lf 8389501029) (lf 8389501029)) (lf 3424627))) (node (node (node (lf 1155205) (lf 102263507337262) (lf 1155205) (lf 1155205)) (node (lf 11879645328) (lf 102260621656108) (lf 11879645328) (lf 11879645328)) (node (lf 48933972254741) (lf 15234924564) (lf 48933972254741) (lf 48933972254741)) (node (lf 1024123) (lf 1044931881714122790) (lf 1024123) (lf 1024123))) (node (node (lf 2214731791) (lf 1035945568885194757) (lf 2214731791) (lf 2214731791)) (node (lf 9224227824150620029082) (lf 113255738097710) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 12765696388194831515674) (lf 140751984681048) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3195157) (lf 13960151120) (lf 3195157) (lf 3195157))) (node (node (lf 14563942553) (lf 1008905279020367900) (lf 14563942553) (lf 14563942553)) (node (lf 125908377247941) (lf 7896134307331279798330) (lf 125908377247941) (lf 125908377247941)) (node (lf 9076870067985174806694) (lf 936849887092932622) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3244369)) (node (node (lf 8338730055520019054755) (lf 138549069316140) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 112713566560397) (lf 9298122896727891165262) (lf 112713566560397) (lf 112713566560397)) (node (lf 7449927759) (lf 792721505682456602) (lf 7449927759) (lf 7449927759)) (lf 3441021))) (node (node (node (lf 1384583) (lf 139646432821255) (lf 1384583) (lf 1384583)) (node (lf 11363716799950764785700) (lf 1035941170838618156) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 1098997070629994644) (lf 124806382256164) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 1153060609606975724) (lf 882808892869345340) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 1204243) (lf 1135033558861054054) (lf 1204243) (lf 1204243)) (node (lf 8389107757) (lf 123151745499182) (lf 8389107757) (lf 8389107757)) (node (lf 53332689952801) (lf 828744804203675660) (lf 53332689952801) (lf 53332689952801)) (node (lf 3244321) (lf 12617236540) (lf 3244321) (lf 3244321))) (node (node (lf 18143888236557) (lf 954875276826345500) (lf 18143888236557) (lf 18143888236557)) (node (lf 8486430125394151096454) (lf 8486466146488078221370) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 128108541313192) (lf 828750302298767380) (lf 128108541313192) (lf 128108541313192)) (lf 3162463)) (node (node (lf 1035920284480454790) (lf 1144016570537721914) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 100949364644899552838074382) (lf 1144030862041104468) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 958547) (lf 104463939911706) (lf 958547) (lf 958547)) (lf 98964972404764))) (node (node (node (lf 1812062219) (lf 1135009369739460666) (lf 1812062219) (lf 1812062219)) (node (lf 9002857885867424759972) (lf 139646433181740) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 118211661586583) (lf 1859760) (lf 118211661586583) (lf 118211661586583)) (node (lf 1153061709118619838) (lf 936857585956028486) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 1220629) (lf 139648580960284) (lf 1220629) (lf 1220629)) (node (lf 8523341871) (lf 7822338320538517733428) (lf 8523341871) (lf 8523341871)) (node (lf 827491) (lf 11812306956) (lf 827491) (lf 827491)) (node (lf 3473717) (lf 936857580453101638) (lf 3473717) (lf 3473717))) (node (node (lf 105014166282391) (lf 116554273030172) (lf 105014166282391) (lf 105014166282391)) (node (lf 14564270279) (lf 9371981919621785370682) (lf 14564270279) (lf 14564270279)) (node (lf 1941707) (lf 118757188632596) (lf 1941707) (lf 1941707)) (lf 3457383)) (node (node (lf 15637815465) (lf 117658348109910) (lf 15637815465) (lf 15637815465)) (node (lf 5436465225) (lf 9371972927815693402198) (lf 5436465225) (lf 5436465225)) (node (lf 2056371) (lf 936845490254381088) (lf 2056371) (lf 2056371)) (lf 125353386082332)))) (node (node (node (node (lf 1204363) (lf 8925855788) (lf 1204363) (lf 1204363)) (node (lf 11068532865973856010252) (lf 138546786975788) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 6107619411) (lf 1022398488803180558) (lf 6107619411) (lf 6107619411)) (node (lf 16443547829) (lf 127554087092256) (lf 16443547829) (lf 16443547829))) (node (node (lf 1171471) (lf 1135020364721520718) (lf 1171471) (lf 1171471)) (node (lf 94905178115550791936065562) (lf 1008908577555300398) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 123709622493385) (lf 1022435875957178438) (lf 123709622493385) (lf 123709622493385)) (node (lf 3260681) (lf 972880885953790012) (lf 3260681) (lf 3260681))) (node (node (lf 2214797335) (lf 6040174620) (lf 2214797335) (lf 2214797335)) (node (lf 14161600707) (lf 9298194940028278063156) (lf 14161600707) (lf 14161600707)) (node (lf 8707908163813707907236) (lf 8559982882616152113166) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3227973) (lf 17181769832) (lf 3227973) (lf 3227973))) (node (node (lf 88521290481808) (lf 1135032458745249820) (lf 88521290481808) (lf 88521290481808)) (node (lf 13893198019) (lf 8412724216084984234060) (lf 13893198019) (lf 13893198019)) (node (lf 8389500973) (lf 972878684648833046) (lf 8389500973) (lf 8389500973)) (lf 3375481))) (node (node (node (lf 122887) (lf 116553870065669) (lf 122887) (lf 122887)) (node (lf 483379) (lf 1135009369000722476) (lf 483379) (lf 483379)) (node (lf 119311307530437) (lf 15234940950) (lf 119311307530437) (lf 119311307530437)) (node (lf 2072827) (lf 8560226090190170095654) (lf 2072827) (lf 2072827))) (node (node (lf 5436088337) (lf 1144031962022789206) (lf 5436088337) (lf 5436088337)) (node (lf 1548349) (lf 1135020364117164078) (lf 1548349) (lf 1548349)) (node (lf 69825498701915) (lf 2097275) (lf 69825498701915) (lf 69825498701915)) (node (lf 3227927) (lf 118759604600920) (lf 3227927) (lf 3227927))) (node (node (lf 50031738707987) (lf 1144013269854748700) (lf 50031738707987) (lf 50031738707987)) (node (lf 8412670172895966150788) (lf 9298086856935755857978) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 57731273498665) (lf 114358739402766) (lf 57731273498665) (lf 57731273498665)) (lf 3490133)) (node (node (lf 125905424130211) (lf 123155906297902) (lf 125905424130211) (lf 125905424130211)) (node (lf 1062963875027697860) (lf 1144027563506221134) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 7449731119) (lf 846773497304154138) (lf 7449731119) (lf 7449731119)) (lf 3359103))) (node (node (node (lf 1384581) (lf 1035926877187244037) (lf 1384581) (lf 1384581)) (node (lf 101716973740181) (lf 1026937269984591916) (lf 101716973740181) (lf 101716973740181)) (node (lf 52232775720983) (lf 15235055652) (lf 52232775720983) (lf 52232775720983)) (node (lf 1139548161054703804) (lf 103365904941116) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 1812127763) (lf 10603577372) (lf 1812127763) (lf 1812127763)) (node (lf 139100906021045) (lf 139646433181742) (lf 139100906021045) (lf 139100906021045)) (node (lf 1585320401457250336) (lf 84671790792716) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3309861) (lf 936853182406590526) (lf 3309861) (lf 3309861))) (node (node (lf 33537051025421) (lf 1026932871938015260) (lf 33537051025421) (lf 33537051025421)) (node (lf 1646665) (lf 1026922976333479994) (lf 1646665) (lf 1646665)) (node (lf 893003) (lf 101166882127892) (lf 893003) (lf 893003)) (lf 3408225)) (node (node (lf 1384489) (lf 112160789971020) (lf 1384489) (lf 1384489)) (node (lf 131405666967695) (lf 8486529211176512684116) (lf 131405666967695) (lf 131405666967695)) (node (lf 679987) (lf 8560226083593100328986) (lf 679987) (lf 679987)) (lf 112159246352412))) (node (node (node (lf 13624254603) (lf 954875280114745420) (lf 13624254603) (lf 13624254603)) (node (lf 9002857885867424645268) (lf 1144037459110920236) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1108004270019068054) (lf 103366441852988) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 17249059068) (lf 13960085584) (lf 17249059068) (lf 17249059068))) (node (node (lf 83418980840616371656237060) (lf 112155286667292) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 8523341871) (lf 9298086853637220974644) (lf 8523341871) (lf 8523341871)) (node (lf 1876195) (lf 846777894411141132) (lf 1876195) (lf 1876195)) (node (lf 3424567) (lf 13288325190) (lf 3424567) (lf 3424567))) (node (node (lf 105014032031887) (lf 1135023662652096540) (lf 105014032031887) (lf 105014032031887)) (node (lf 15638012101) (lf 8412643151291691417676) (lf 15638012101) (lf 15638012101)) (node (lf 1958091) (lf 140747421237268) (lf 1958091) (lf 1958091)) (lf 3457387)) (node (node (lf 3154485291) (lf 139648580960346) (lf 3154485291) (lf 3154485291)) (node (lf 5436448785) (lf 1135030259721961562) (lf 5436448785) (lf 5436448785)) (node (lf 9224480056518695862450) (lf 1044931881311469600) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 139646903238684))))) (node (node (node (node (node (lf 548871) (lf 112160790339660) (lf 548871) (lf 548871)) (node (lf 3959775243) (lf 1135032461027147876) (lf 3959775243) (lf 3959775243)) (node (lf 123709085573265) (lf 8486529217773582450784) (lf 123709085573265) (lf 123709085573265)) (node (lf 958517) (lf 103364830920736) (lf 958517) (lf 958517))) (node (node (lf 13624369291) (lf 1035940071326973957) (lf 13624369291) (lf 13624369291)) (node (lf 170428463464470) (lf 1144052852273938476) (lf 170428463464470) (lf 170428463464470)) (node (lf 53332287348821) (lf 1859768) (lf 53332287348821) (lf 53332287348821)) (node (lf 3162371) (lf 118759067730008) (lf 3162371) (lf 3162371))) (node (node (lf 954862087049461892) (lf 123151745122332) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 21475344444) (lf 8265105214304626065460) (lf 21475344444) (lf 21475344444)) (node (lf 57731139018789) (lf 103363488743436) (lf 57731139018789) (lf 57731139018789)) (node (lf 3473723) (lf 972891875030270032) (lf 3473723) (lf 3473723))) (node (node (lf 855771900802187406) (lf 1144031961552699420) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 5302231115) (lf 8486457149184428113996) (lf 5302231115) (lf 5302231115)) (node (lf 1663147) (lf 828752501456273430) (lf 1663147) (lf 1663147)) (lf 3441009))) (node (node (node (lf 1597603) (lf 117656804573228) (lf 1597603) (lf 1597603)) (node (lf 11142328850567594852366) (lf 1026919677798285356) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 14295916691) (lf 1044959917650018318) (lf 14295916691) (lf 14295916691)) (node (lf 16577781975) (lf 11812503588) (lf 16577781975) (lf 16577781975))) (node (node (lf 113810124955787) (lf 1008922873824018516) (lf 113810124955787) (lf 113810124955787)) (node (lf 103916399648939) (lf 927853678659469358) (lf 103916399648939) (lf 103916399648939)) (node (lf 977398781112287384) (lf 15235416144) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 3260685) (lf 972881985465417790) (lf 3260685) (lf 3260685))) (node (node (lf 10805780631) (lf 139646432821276) (lf 10805780631) (lf 10805780631)) (node (lf 97926090784102505085681668) (lf 7896125300132025040954) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 13208364209916567371846) (lf 8560036925811680657422) (lf 13208364209916567371846) (lf 13208364209916567371846)) (lf 3440973)) (node (node (lf 2617548835) (lf 10603577388) (lf 2617548835) (lf 2617548835)) (node (lf 44535388872717) (lf 9298194953222417596492) (lf 44535388872717) (lf 44535388872717)) (node (lf 138554371768524) (lf 7969840199041750106134) (lf 138554371768524) (lf 138554371768524)) (lf 3506553))) (node (node (node (lf 1237127) (lf 125353251864622) (lf 1237127) (lf 1237127)) (node (lf 12148170899) (lf 112156226453548) (lf 12148170899) (lf 12148170899)) (node (lf 134704738771093) (lf 1022435873004388378) (lf 134704738771093) (lf 134704738771093)) (node (lf 14020088513050675347516) (lf 114361558761552) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 10805715085) (lf 1035953265466703877) (lf 10805715085) (lf 10805715085)) (node (lf 33539064438813) (lf 1135023662652096558) (lf 33539064438813) (lf 33539064438813)) (node (lf 69825364451415) (lf 5682263784414951669772) (lf 69825364451415) (lf 69825364451415)) (node (lf 3277083) (lf 104466221613116) (lf 3277083) (lf 3277083))) (node (node (lf 102815008776331) (lf 102260621656092) (lf 102815008776331) (lf 102815008776331)) (node (lf 98530627489893313900199942) (lf 8412670162993851039802) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 860233) (lf 140747018584078) (lf 860233) (lf 860233)) (lf 3277145)) (node (node (lf 8412526037914533249156) (lf 1144013272002838580) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1695823) (lf 9372081009808703979598) (lf 1695823) (lf 1695823)) (node (lf 7315726417) (lf 140749300776986) (lf 7315726417) (lf 7315726417)) (lf 3506559))) (node (node (node (lf 1384601) (lf 963872583899070522) (lf 1384601) (lf 1384601)) (node (lf 103916265447573) (lf 1026938369496236076) (lf 103916265447573) (lf 103916265447573)) (node (lf 12617969311018801217558) (lf 15235072038) (lf 12617969311018801217558) (lf 12617969311018801217558)) (node (lf 14093884496544365527102) (lf 104465416568894) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 14161191059) (lf 116558836432924) (lf 14161191059) (lf 14161191059)) (node (lf 16912982196) (lf 1144039658134208558) (lf 16912982196) (lf 16912982196)) (node (lf 141302345441441) (lf 87970325725196) (lf 141302345441441) (lf 141302345441441)) (node (lf 3522861) (lf 7674737355146901635140) (lf 3522861) (lf 3522861))) (node (node (lf 10478020867438799962132) (lf 963883575726948380) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 5436416069) (lf 8486511182484352008250) (lf 5436416069) (lf 5436416069)) (node (lf 811083) (lf 846777894948012052) (lf 811083) (lf 811083)) (lf 3375461)) (node (node (lf 11879653543) (lf 113260301598798) (lf 11879653543) (lf 11879653543)) (node (lf 8781587041621250719886) (lf 1035945568885227606) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 2007251) (lf 17181130778) (lf 2007251) (lf 2007251)) (lf 116557292929052)))) (node (node (node (node (lf 1204357) (lf 10604306522) (lf 1204357) (lf 1204357)) (node (lf 33538124898317) (lf 112155286683692) (lf 33538124898317) (lf 33538124898317)) (node (lf 1008921229322158224) (lf 9298194966416557129828) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 7852564565) (lf 7674737335355692335136) (lf 7852564565) (lf 7852564565))) (node (node (lf 42334217805837) (lf 963883579015348302) (lf 42334217805837) (lf 42334217805837)) (node (lf 12416614552) (lf 1135006070465789998) (lf 12416614552) (lf 12416614552)) (node (lf 5973385241) (lf 17181728952) (lf 5973385241) (lf 5973385241)) (node (lf 3416479) (lf 15570698344) (lf 3416479) (lf 3416479))) (node (node (lf 118207768879251) (lf 139646432804892) (lf 118207768879251) (lf 118207768879251)) (node (lf 21475328032) (lf 1135006070466101300) (lf 21475328032) (lf 21475328032)) (node (lf 134706081112293) (lf 8560226075896518934540) (lf 134706081112293) (lf 134706081112293)) (node (lf 3375425) (lf 140751447769168) (lf 3375425) (lf 3375425))) (node (node (lf 2214830105) (lf 138546787336220) (lf 2214830105) (lf 2214830105)) (node (lf 6107553867) (lf 8412679180088710447180) (lf 6107553867) (lf 6107553867)) (node (lf 1024109) (lf 11812388886) (lf 1024109) (lf 1024109)) (lf 3539313))) (node (node (node (lf 172037) (lf 138547391594540) (lf 172037) (lf 172037)) (node (lf 11879645328) (lf 927843783054671916) (lf 11879645328) (lf 11879645328)) (node (lf 1744981) (lf 1022431474555158548) (lf 1744981) (lf 1744981)) (node (lf 25233883224) (lf 101166882275366) (lf 25233883224) (lf 25233883224))) (node (node (lf 927828394254614662) (lf 1144030862511161428) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 105015911276699) (lf 1135019264605519918) (lf 105015911276699) (lf 105015911276699)) (node (lf 12765696389844703002698) (lf 15235481688) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3260687) (lf 936857586492899398) (lf 3260687) (lf 3260687))) (node (node (lf 12416393365) (lf 954862082686615580) (lf 12416393365) (lf 12416393365)) (node (lf 125908377182403) (lf 9298077849736501100602) (lf 125908377182403) (lf 125908377182403)) (node (lf 9076870068535266394310) (lf 96766553473038) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3457359)) (node (node (lf 11476983971) (lf 10603937836) (lf 11476983971) (lf 11476983971)) (node (lf 12249124497688531337228) (lf 8486457150283939741774) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 909391) (lf 114359276273686) (lf 909391) (lf 909391)) (lf 3375485))) (node (node (node (lf 79791760605869320014184452) (lf 138547391594542) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 1482805) (lf 1135019264605519916) (lf 1482805) (lf 1482805)) (node (lf 1098997070630109332) (lf 972865487086747680) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 141304224719085) (lf 127555698294888) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 14027071633) (lf 1144039658604183652) (lf 14027071633) (lf 14027071633)) (node (lf 4094074909) (lf 1035945568885194798) (lf 4094074909) (lf 4094074909)) (node (lf 1843297) (lf 7231790286609372577804) (lf 1843297) (lf 1843297)) (node (lf 3522845) (lf 114361826410556) (lf 3522845) (lf 3522845))) (node (node (lf 102264984453258) (lf 1135009369000722460) (lf 102264984453258) (lf 102264984453258)) (node (lf 127007486173379) (lf 963872580879171642) (lf 127007486173379) (lf 127007486173379)) (node (lf 128108541542568) (lf 6936669407425293664276) (lf 128108541542568) (lf 128108541542568)) (lf 3473755)) (node (node (lf 3154436131) (lf 1008908581716361274) (lf 3154436131) (lf 3154436131)) (node (lf 52232104501263) (lf 1008922871206723668) (lf 52232104501263) (lf 52232104501263)) (node (lf 202317522337872) (lf 140749837647898) (lf 202317522337872) (lf 202317522337872)) (lf 9060057116))) (node (node (node (lf 1138699) (lf 1026922978548154426) (lf 1138699) (lf 1138699)) (node (lf 103915996881045) (lf 125351037190188) (lf 103915996881045) (lf 103915996881045)) (node (lf 135804250415303) (lf 104465416609854) (lf 135804250415303) (lf 135804250415303)) (node (lf 141304358887615) (lf 13154779204) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 12013756563) (lf 125354929586204) (lf 12013756563) (lf 12013756563)) (node (lf 8523341883) (lf 8486340042399976734772) (lf 8523341883) (lf 8523341883)) (node (lf 140752589619360) (lf 855780695619387404) (lf 140752589619360) (lf 140752589619360)) (node (lf 3375413) (lf 17181474884) (lf 3375413) (lf 3375413))) (node (node (lf 88521357615247) (lf 1035941170838618140) (lf 88521357615247) (lf 88521357615247)) (node (lf 7047159881) (lf 9298185936127558189114) (lf 7047159881) (lf 7047159881)) (node (lf 1958125) (lf 8560136008302017871892) (lf 1958125) (lf 1958125)) (lf 3359079)) (node (node (lf 12416524453) (lf 1008922875367522388) (lf 12416524453) (lf 12416524453)) (node (lf 1712209) (lf 9298167937122211463254) (lf 1712209) (lf 1712209)) (node (lf 2023603) (lf 101166882226208) (lf 2023603) (lf 2023603)) (lf 125351036682245)))) (node (node (node (node (lf 1204359) (lf 138549069406332) (lf 1204359) (lf 1204359)) (node (lf 11068532857727317475340) (lf 123151745138732) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 6107603027) (lf 1022425976460066828) (lf 6107603027) (lf 6107603027)) (node (lf 16980549845) (lf 118757993938976) (lf 16980549845) (lf 16980549845))) (node (node (lf 918813498284261508) (lf 1026933973664432206) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 94905178124558541550665770) (lf 954865381221548078) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 119311441764553) (lf 15235268670) (lf 119311441764553) (lf 119311441764553)) (node (lf 3178761) (lf 140753059053672) (lf 3178761) (lf 3178761))) (node (node (lf 963853893275631750) (lf 113254932529180) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 13624713411) (lf 9371954894725486215220) (lf 13624713411) (lf 13624713411)) (node (lf 134705543946405) (lf 17181016076) (lf 134705543946405) (lf 134705543946405)) (node (lf 3522881) (lf 1153049062452035672) (lf 3522881) (lf 3522881))) (node (node (lf 10625756950164750401552) (lf 1135030259721961500) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 13893214411) (lf 1008918473160212556) (lf 13893214411) (lf 13893214411)) (node (lf 7315693645) (lf 882806692101259286) (lf 7315693645) (lf 7315693645)) (lf 3473779))) (node (node (node (lf 1220741) (lf 112159112134702) (lf 1220741) (lf 1220741)) (node (lf 1466419) (lf 1008908577555300396) (lf 1466419) (lf 1466419)) (node (lf 12544308436063486623812) (lf 1022408384944848918) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 1040507) (lf 846777896155971622) (lf 1040507) (lf 1040507))) (node (node (lf 5435957263) (lf 1035945568885194759) (lf 5435957263) (lf 5435957263)) (node (lf 9224227824150619963546) (lf 1008919572671741998) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 104576584825607806998102042) (lf 1859678) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3277077) (lf 114361558089808) (lf 3277077) (lf 3277077))) (node (node (lf 14564139161) (lf 1026919677798285340) (lf 14564139161) (lf 14564139161)) (node (lf 7822338331541218279556) (lf 927843783860142138) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1908841) (lf 101164599984142) (lf 1908841) (lf 1908841)) (lf 3342673)) (node (node (lf 1351717) (lf 139648580960300) (lf 1351717) (lf 1351717)) (node (lf 114912724033677) (lf 1008919572671840334) (lf 114912724033677) (lf 114912724033677)) (node (lf 7449927727) (lf 6936696432321592819738) (lf 7449927727) (lf 7449927727)) (lf 3473789))) (node (node (node (lf 1646727) (lf 837768495797583924) (lf 1646727) (lf 1646727)) (node (lf 11363716799950764785684) (lf 1135020364117164076) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 1761367) (lf 1022425978070679588) (lf 1761367) (lf 1761367)) (node (lf 9445872513900345131196) (lf 891816092124102716) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 1543675923) (lf 1144040757645852677) (lf 1543675923) (lf 1543675923)) (node (lf 8389107741) (lf 125351037190190) (lf 8389107741) (lf 8389107741)) (node (lf 53332287299617) (lf 5903651734897633214476) (lf 53332287299617) (lf 53332287299617)) (node (lf 3277089) (lf 127555966140476) (lf 3277089) (lf 3277089))) (node (node (lf 33537319477275) (lf 963882476215304220) (lf 33537319477275) (lf 33537319477275)) (node (lf 8486466154191170060422) (lf 9298122885732774887482) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 128108407095464) (lf 6936696429023057936404) (lf 128108407095464) (lf 128108407095464)) (lf 3277151)) (node (node (lf 1035920284480454790) (lf 927853684028194892) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 114912858300615) (lf 8486511196778003169364) (lf 114912858300615) (lf 114912858300615)) (node (lf 958515) (lf 107762474844186) (lf 958515) (lf 958515)) (lf 98965106622492))) (node (node (node (lf 9597722763) (lf 1144016568860000314) (lf 9597722763) (lf 9597722763)) (node (lf 9002857885867424759956) (lf 1026943867054456876) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 135804116066455) (lf 11811971166) (lf 135804116066455) (lf 135804116066455)) (node (lf 1153061709118554302) (lf 108863463080006) (lf 1153061709118554302) (lf 1153061709118554302))) (node (node (lf 46732801187861) (lf 3087368220) (lf 46732801187861) (lf 46732801187861)) (node (lf 4228341807) (lf 918833286070501428) (lf 4228341807) (lf 4228341807)) (node (lf 843875) (lf 96766419255308) (lf 843875) (lf 843875)) (node (lf 3522869) (lf 8560226107782356140102) (lf 3522869) (lf 3522869))) (node (node (lf 105014166282383) (lf 1008922871206674460) (lf 105014166282383) (lf 105014166282383)) (node (lf 15638012103) (lf 9372080998813587701818) (lf 15638012103) (lf 15638012103)) (node (lf 1941675) (lf 9932881940) (lf 1941675) (lf 1941675)) (lf 3506535)) (node (node (lf 15637881001) (lf 1008923974879150166) (lf 15637881001) (lf 15637881001)) (node (lf 6510223439) (lf 9298194958719975735382) (lf 6510223439) (lf 6510223439)) (node (lf 1859795) (lf 972874287273410592) (lf 1859795) (lf 1859795)) (lf 126450682527749)))) (node (node (node (node (lf 1335435) (lf 98964972404780) (lf 1335435) (lf 1335435)) (node (lf 34637770743823) (lf 139646432821292) (lf 34637770743823) (lf 34637770743823)) (node (lf 6107586627) (lf 1022399588314824718) (lf 6107586627) (lf 6107586627)) (node (lf 16443416757) (lf 17181179936) (lf 16443416757) (lf 16443416757))) (node (node (lf 9961448974183116652550) (lf 1135020364855738446) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 94905178124557991190806554) (lf 1026922976333217838) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 123709622493337) (lf 15235334214) (lf 123709622493337) (lf 123709622493337)) (node (lf 3326217) (lf 12617973820) (lf 3326217) (lf 3326217))) (node (node (lf 5972893719) (lf 123151745138716) (lf 5972893719) (lf 5972893719)) (node (lf 14161633475) (lf 9371981916323250487348) (lf 14161633475) (lf 14161633475)) (node (lf 9003056068993060733092) (lf 792721504877150222) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3342661) (lf 140753058463838) (lf 3342661) (lf 3342661))) (node (node (lf 1008894837821472912) (lf 1144039658134208540) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 13893197963) (lf 9298167931624653324364) (lf 13893197963) (lf 13893197963)) (node (lf 7315497005) (lf 12349259798) (lf 7315497005) (lf 7315497005)) (lf 3408249))) (node (node (node (lf 188423) (lf 116557158711342) (lf 188423) (lf 188423)) (node (lf 3959840803) (lf 1144016568389681196) (lf 3959840803) (lf 3959840803)) (node (lf 119311307530389) (lf 124804636852246) (lf 119311307530389) (lf 119311307530389)) (node (lf 2089211) (lf 11140841510) (lf 2089211) (lf 2089211))) (node (node (lf 9731956877) (lf 1144031962157006934) (lf 9731956877) (lf 9731956877)) (node (lf 4094124085) (lf 963886874261880878) (lf 4094124085) (lf 4094124085)) (node (lf 53332690001999) (lf 2097403) (lf 53332690001999) (lf 53332690001999)) (node (lf 3277079) (lf 15570763880) (lf 3277079) (lf 3277079))) (node (node (lf 50031738707979) (lf 918836583665713180) (lf 50031738707979) (lf 50031738707979)) (node (lf 8412670172896167501956) (lf 9371873833230728282170) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 860263) (lf 1153035863346249742) (lf 860263) (lf 860263)) (lf 3359063)) (node (node (lf 125906229436579) (lf 125354929586222) (lf 125906229436579) (lf 125906229436579)) (node (lf 936861435992506508) (lf 8486511193479468286030) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 17114718439) (lf 855780696558911514) (lf 17114718439) (lf 17114718439)) (lf 3383707))) (node (node (node (lf 1646725) (lf 1135006071070359604) (lf 1646725) (lf 1646725)) (node (lf 103915996995749) (lf 1035944469373550636) (lf 103915996995749) (lf 103915996995749)) (node (lf 48934106488855) (lf 1044959919126413348) (lf 48934106488855) (lf 48934106488855)) (node (lf 2089087) (lf 1044938479454978108) (lf 2089087) (lf 2089087))) (node (node (lf 5570224147) (lf 98966650126364) (lf 5570224147) (lf 5570224147)) (node (lf 12685099188) (lf 1135030259721961518) (lf 12685099188) (lf 12685099188)) (node (lf 12986944728738332016672) (lf 792721504742932492) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3375405) (lf 118760007204926) (lf 3375405) (lf 3375405))) (node (node (lf 18143888187405) (lf 1035940071326973980) (lf 18143888187405) (lf 18143888187405)) (node (lf 4899528773) (lf 1035930175722438714) (lf 4899528773) (lf 4899528773)) (node (lf 892971) (lf 855780696156258324) (lf 892971) (lf 892971)) (lf 3440993)) (node (node (lf 2751782949) (lf 1008918477321011276) (lf 2751782949) (lf 2751782949)) (node (lf 113813078204559) (lf 9298185950421209350228) (lf 113813078204559) (lf 113813078204559)) (node (lf 13651140117477859147826) (lf 1153035864151556122) (lf 13651140117477859147826) (lf 13651140117477859147826)) (lf 113258757996572))) (node (node (node (lf 10403045515) (lf 963882479369502796) (lf 10403045515) (lf 10403045515)) (node (lf 4228276263) (lf 1035953265466703916) (lf 4228276263) (lf 4228276263)) (node (lf 9076770979996205891734) (lf 103366442049596) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 141304291885280) (lf 114361021218896) (lf 141304291885280) (lf 141304291885280))) (node (node (lf 117110136283283) (lf 113254932512796) (lf 117110136283283) (lf 117110136283283)) (node (lf 140200551866527) (lf 9371873829932193398836) (lf 140200551866527) (lf 140200551866527)) (node (lf 1892579) (lf 882806691430170636) (lf 1892579) (lf 1892579)) (node (lf 3473719) (lf 17181491270) (lf 3473719) (lf 3473719))) (node (node (lf 105014031999119) (lf 1144030862041055260) (lf 105014031999119) (lf 105014031999119)) (node (lf 14564335817) (lf 7896161338824648720460) (lf 14564335817) (lf 14564335817)) (node (lf 1958059) (lf 792721505414021142) (lf 1958059) (lf 1958059)) (lf 3539307)) (node (node (lf 3959791659) (lf 1026943870946803808) (lf 3959791659) (lf 3959791659)) (node (lf 101553310987325458780586000) (lf 1144037459110920282) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2007157) (lf 846777895753318432) (lf 2007157) (lf 2007157)) (lf 139647037456412))))) (node (node (node (node (node (lf 548875) (lf 113260301967438) (lf 548875) (lf 548875)) (node (lf 12550758563) (lf 1135033560538775654) (lf 12550758563) (lf 12550758563)) (node (lf 1008921229322191048) (lf 9371972933313251541088) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 8389566565) (lf 7969849211738563002400) (lf 8389566565) (lf 8389566565))) (node (node (lf 7453250302387237781643) (lf 1135019265209892940) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 170428463366166) (lf 837768490630152238) (lf 170428463366166) (lf 170428463366166)) (node (lf 5973401685) (lf 1507451) (lf 5973401685) (lf 5973401685)) (node (lf 3195139) (lf 1044953872617767000) (lf 3195139) (lf 3195139))) (node (node (lf 954862087250813060) (lf 125351036813340) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 175926021685280) (lf 9298122882434240004148) (lf 175926021685280) (lf 175926021685280)) (node (lf 107598678076773038304280644) (lf 104463000387596) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3506491) (lf 13959413840) (lf 3506491) (lf 3506491))) (node (node (lf 855771900802154638) (lf 123151745499164) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 6107537483) (lf 9298113888429124780108) (lf 6107537483) (lf 6107537483)) (node (lf 9224444023323630321834) (lf 7305658333195195957270) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 3457393))) (node (node (node (lf 7158066364012550996100) (lf 125353251864620) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11142328850567594819598) (lf 1135006070465789996) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 14430134467) (lf 1022401787740766228) (lf 14430134467) (lf 14430134467)) (node (lf 7852597337) (lf 1044931881579905060) (lf 7852597337) (lf 7852597337))) (node (node (lf 711647915559436422) (lf 1026937272199315540) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 103916399648923) (lf 954875276826345518) (lf 103916399648923) (lf 103916399648923)) (node (lf 1008925627905540248) (lf 114355853836368) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 3162383) (lf 12752191550) (lf 3162383) (lf 3162383))) (node (node (lf 12416393367) (lf 837768490630152220) (lf 12416393367) (lf 12416393367)) (node (lf 97926681115941660810297348) (lf 918836584605384762) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 13208364209916567371814) (lf 846773496498847758) (lf 13208364209916567371814) (lf 13208364209916567371814)) (lf 3457357)) (node (node (lf 11208532131) (lf 102265185058860) (lf 11208532131) (lf 11208532131)) (node (lf 12249124497688531386436) (lf 954876376740692046) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 1957999) (lf 103364159832086) (lf 1957999) (lf 1957999)) (lf 3539321))) (node (node (node (lf 1368199) (lf 126450682675205) (lf 1368199) (lf 1368199)) (node (lf 12550824099) (lf 1008918473160097836) (lf 12550824099) (lf 12550824099)) (node (lf 134704470204565) (lf 15234973722) (lf 134704470204565) (lf 134704470204565)) (node (lf 1711436586065756220) (lf 118759605272664) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 11879456909) (lf 1035953267547095140) (lf 11879456909) (lf 11879456909)) (node (lf 68723570860077) (lf 117653784674350) (lf 68723570860077) (lf 68723570860077)) (node (lf 69825364451407) (lf 5903624713299868942348) (lf 69825364451407) (lf 69825364451407)) (node (lf 3440925) (lf 107764756545596) (lf 3440925) (lf 3440925))) (node (node (lf 86871821664394) (lf 1008908577555300380) (lf 86871821664394) (lf 86871821664394)) (node (lf 98531217821732469624815622) (lf 8486457139288823463994) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 860201) (lf 1153049057485979662) (lf 860201) (lf 860201)) (lf 3359067)) (node (node (lf 1026919682362613892) (lf 918836589168787514) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 52232238784583) (lf 963886874530332756) (lf 52232238784583) (lf 52232238784583)) (node (lf 1657385143260479568) (lf 846777895350665242) (lf 1657385143260479568) (lf 1657385143260479568)) (lf 3539327))) (node (node (node (lf 1646745) (lf 102263641817146) (lf 1646745) (lf 1646745)) (node (lf 134702859493557) (lf 1035945568885194796) (lf 134702859493557) (lf 134702859493557)) (node (lf 12617996332616565440534) (lf 1044959919260631078) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 14093884496544365527102) (lf 1044939578966605886) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 10403111059) (lf 117658348077084) (lf 10403111059) (lf 10403111059)) (node (lf 1564735) (lf 1135033558256893998) (lf 1564735) (lf 1564735)) (node (lf 141302345375905) (lf 7231862344203410636812) (lf 141302345375905) (lf 141302345375905)) (node (lf 3359023) (lf 8560181070686570725444) (lf 3359023) (lf 3359023))) (node (node (lf 10478020865789331144716) (lf 113255738097692) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 7047028805) (lf 9298167921729048674362) (lf 7047028805) (lf 7047028805)) (node (lf 811051) (lf 12349243412) (lf 811051) (lf 811051)) (lf 3391845)) (node (node (lf 12416524455) (lf 1008919576832639054) (lf 12416524455) (lf 12416524455)) (node (lf 1071971074416656526) (lf 1135024762163773526) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 2007219) (lf 792724804620042272) (lf 2007219) (lf 2007219)) (lf 117656804573212)))) (node (node (node (node (lf 1335429) (lf 126454441230341) (lf 1335429) (lf 1335429)) (node (lf 33538124849165) (lf 113254932529196) (lf 33538124849165) (lf 33538124849165)) (node (lf 1008921229187940496) (lf 9371981942711529554020) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 7852564533) (lf 891800693458386976) (lf 7852564533) (lf 7852564533))) (node (node (lf 80999653353768227677749252) (lf 113258623877198) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12416516248) (lf 1144013269854748718) (lf 12416516248) (lf 12416516248)) (node (lf 6510288969) (lf 1022435875286089788) (lf 6510288969) (lf 6510288969)) (node (lf 3514795) (lf 2097328) (lf 3514795) (lf 3514795))) (node (node (lf 118208171548823) (lf 98959536537628) (lf 118208171548823) (lf 118208171548823)) (node (lf 1597507) (lf 1144013269855060020) (lf 1597507) (lf 1597507)) (node (lf 130307766132933) (lf 118756651761676) (lf 130307766132933) (lf 130307766132933)) (node (lf 3408193) (lf 14496284760) (lf 3408193) (lf 3408193))) (node (node (lf 2214830097) (lf 139646433181724) (lf 2214830097) (lf 2214830097)) (node (lf 5302214667) (lf 8486466156383682871372) (lf 5302214667) (lf 5302214667)) (node (lf 893005) (lf 1044931880640380950) (lf 893005) (lf 893005)) (lf 3359091))) (node (node (node (lf 303109) (lf 139647037456428) (lf 303109) (lf 303109)) (node (lf 1450128) (lf 954865381221548076) (lf 1450128) (lf 1450128)) (node (lf 48933972369477) (lf 1022435872601735188) (lf 48933972369477) (lf 48933972369477)) (node (lf 25233784920) (lf 855780697364217894) (lf 25233784920) (lf 25233784920))) (node (node (lf 1187857) (lf 117656670388310) (lf 1187857) (lf 1187857)) (node (lf 105015911211163) (lf 954876376337989678) (lf 105015911211163) (lf 105015911211163)) (node (lf 12765696389844703002650) (lf 124809066037336) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3326223) (lf 972886383511928902) (lf 3326223) (lf 3326223))) (node (node (lf 14563877013) (lf 963869282075574300) (lf 14563877013) (lf 14563877013)) (node (lf 117111747322053) (lf 9371864826031473524794) (lf 117111747322053) (lf 117111747322053)) (node (lf 9076870068535266394278) (lf 1044931880103510030) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3490127)) (node (node (lf 12013854883) (lf 123155906297900) (lf 12013854883) (lf 12013854883)) (node (lf 114912724082885) (lf 8412679181188222074958) (lf 114912724082885) (lf 114912724082885)) (node (lf 909359) (lf 936831192174034966) (lf 909359) (lf 909359)) (lf 3391869))) (node (node (node (lf 1187975) (lf 139646432821253) (lf 1187975) (lf 1187975)) (node (lf 29140480991253) (lf 1144026463994478636) (lf 29140480991253) (lf 29140480991253)) (node (lf 9002984002601856041108) (lf 15235022880) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 141304224719037) (lf 17181376688) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 14027202705) (lf 1144039658738401380) (lf 14027202705) (lf 14027202705)) (node (lf 8389107765) (lf 1135024762163740718) (lf 8389107765) (lf 8389107765)) (node (lf 53332690018385) (lf 81373255860236) (lf 53332690018385) (lf 53332690018385)) (node (lf 3178785) (lf 118759872987196) (lf 3178785) (lf 3178785))) (node (node (lf 837756402512576650) (lf 1144016568389681180) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 127008023109831) (lf 8265105217603160948794) (lf 127008023109831) (lf 127008023109831)) (node (lf 1049465172316979368) (lf 84672327663636) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3490139)) (node (node (lf 6912598055) (lf 1035930179480633402) (lf 6912598055) (lf 6912598055)) (node (lf 100949364644900102929465414) (lf 1035944469373599828) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 202317388120144) (lf 7010609509406131847194) (lf 202317388120144) (lf 202317388120144)) (lf 8925855772))) (node (node (node (lf 1006739467) (lf 1026922978682372154) (lf 1006739467) (lf 1006739467)) (node (lf 134702859460757) (lf 126450683035692) (lf 134702859460757) (lf 134702859460757)) (node (lf 119311441649815) (lf 124809066709080) (lf 119311441649815) (lf 119311441649815)) (node (lf 1153061709118619886) (lf 1044942877501489220) (lf 1153061709118619886) (lf 1153061709118619886))) (node (node (lf 14161240211) (lf 126454441230364) (lf 14161240211) (lf 14161240211)) (node (lf 516143) (lf 9297996781644673400884) (lf 516143) (lf 516143)) (node (lf 140752589553824) (lf 891809492638416908) (lf 140752589553824) (lf 140752589553824)) (node (lf 3391797) (lf 140750642462788) (lf 3391797) (lf 3391797))) (node (node (lf 105014166282395) (lf 1135020364117164060) (lf 105014166282395) (lf 105014166282395)) (node (lf 13490512069) (lf 9371972912422530613306) (lf 13490512069) (lf 13490512069)) (node (lf 1941731) (lf 107762072190996) (lf 1941731) (lf 1941731)) (lf 3408231)) (node (node (lf 15637749925) (lf 1135023664934125652) (lf 15637749925) (lf 15637749925)) (node (lf 53331750412365) (lf 9371954913417183887446) (lf 53331750412365) (lf 53331750412365)) (node (lf 2056419) (lf 846773497706807328) (lf 2056419) (lf 2056419)) (lf 125353251864604)))) (node (node (node (node (lf 1335431) (lf 139648581017726) (lf 1335431) (lf 1335431)) (node (lf 11068532865973856059404) (lf 125351036829740) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 5704933443) (lf 1022435872064864268) (lf 5704933443) (lf 5704933443)) (node (lf 16980549813) (lf 972865486751203360) (lf 16980549813) (lf 16980549813))) (node (node (lf 112159649513604) (lf 1035941170838618117) (lf 112159649513604) (lf 112159649513604)) (node (lf 94905178124558541550665754) (lf 963872580610506798) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 119311441764505) (lf 15235317828) (lf 119311441764505) (lf 119311441764505)) (node (lf 3211529) (lf 855787295641944124) (lf 3211529) (lf 3211529))) (node (node (lf 963857191877664902) (lf 116553870065692) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 14161584323) (lf 8486529193584326639668) (lf 14161584323) (lf 14161584323)) (node (lf 9003074085041039229124) (lf 140746884366348) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3547567) (lf 15570108510) (lf 3547567) (lf 3547567))) (node (node (lf 123705863954585) (lf 1144037459110920220) (lf 123705863954585) (lf 123705863954585)) (node (lf 13758980291) (lf 1035940071327088716) (lf 13758980291) (lf 13758980291)) (node (lf 7315693613) (lf 891813891356016662) (lf 7315693613) (lf 7315693613)) (lf 3539315))) (node (node (node (lf 1351813) (lf 113258623778862) (lf 1351813) (lf 1351813)) (node (lf 434227) (lf 1026922976333217836) (lf 434227) (lf 434227)) (node (lf 12544308436063486623764) (lf 1022425977131155478) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 1007707) (lf 936849888703545382) (lf 1007707) (lf 1007707))) (node (node (lf 2214731789) (lf 1135024762163740677) (lf 2214731789) (lf 2214731789)) (node (lf 9224218816401005428890) (lf 1026933971449659438) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 53332690034775) (lf 15571116136) (lf 53332690034775) (lf 53332690034775)) (node (lf 3162391) (lf 1044949475108126800) (lf 3162391) (lf 3162391))) (node (node (lf 1269787) (lf 1035926877187244060) (lf 1269787) (lf 1269787)) (node (lf 8412634141899923931268) (lf 8265069188806141919290) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7047274597) (lf 108861181181966) (lf 7047274597) (lf 7047274597)) (lf 3391829)) (node (node (lf 55528894341157) (lf 102265185058862) (lf 55528894341157) (lf 55528894341157)) (node (lf 130306155323533) (lf 1035941170838716494) (lf 130306155323533) (lf 130306155323533)) (node (lf 8523735119) (lf 87971265249306) (lf 8523735119) (lf 8523735119)) (lf 3506557))) (node (node (node (lf 1187973) (lf 954862085975212084) (lf 1187973) (lf 1187973)) (node (lf 103916265447603) (lf 116554273030188) (lf 103916265447603) (lf 103916265447603)) (node (lf 48934106587159) (lf 1022431475628900388) (lf 48934106587159) (lf 48934106587159)) (node (lf 1153060609606975676) (lf 936852088397889596) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 1812111379) (lf 1144052852743716988) (lf 1812111379) (lf 1812111379)) (node (lf 68723570810909) (lf 126450683035694) (lf 68723570810909) (lf 68723570810909)) (node (lf 1585320401457315920) (lf 792718206208000012) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3326241) (lf 17181409340) (lf 3326241) (lf 3326241))) (node (node (lf 15944730714125) (lf 112156226453532) (lf 15944730714125) (lf 15944730714125)) (node (lf 8486466157489772093574) (lf 9371909862027747311674) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 909421) (lf 7010483405318030360596) (lf 909421) (lf 909421)) (lf 3318163)) (node (node (lf 126455112851590) (lf 954875281792467020) (lf 126455112851590) (lf 126455112851590)) (node (lf 114912858300559) (lf 9298167936022699835476) (lf 114912858300559) (lf 114912858300559)) (node (lf 811091) (lf 8560181047596826542106) (lf 811091) (lf 811091)) (lf 102263507337244))) (node (node (node (lf 10403029131) (lf 1144016568994218042) (lf 10403029131) (lf 10403029131)) (node (lf 9002839869819446395028) (lf 1035951066443415596) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1108004270019068102) (lf 127558583976040) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 1148555360443678910) (lf 140750777352262) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 83417800140907063963435012) (lf 98959536521244) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 8523341883) (lf 8265060178308352278580) (lf 8523341883) (lf 8523341883)) (node (lf 811075) (lf 1044931879969292300) (lf 811075) (lf 811075)) (node (lf 3359031) (lf 1153035867104346182) (lf 3359031) (lf 3359031))) (node (node (lf 87421577519247) (lf 1026937269984591900) (lf 87421577519247) (lf 87421577519247)) (node (lf 14027399365) (lf 7822347340931912024140) (lf 14027399365) (lf 14027399365)) (node (lf 1958115) (lf 127553281785876) (lf 1958115) (lf 1958115)) (lf 3359083)) (node (node (lf 8560118009301034123428) (lf 1026938373388664918) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 5436465169) (lf 9372081014206750490710) (lf 5436465169) (lf 5436465169)) (node (lf 1859763) (lf 11812470816) (lf 1859763) (lf 1859763)) (lf 126452897726492)))) (node (node (node (node (lf 1597579) (lf 102263641554988) (lf 1597579) (lf 1597579)) (node (lf 34637770711055) (lf 837768490630152236) (lf 34637770711055) (lf 34637770711055)) (node (lf 6107586579) (lf 124806918946830) (lf 6107586579) (lf 6107586579)) (node (lf 1135041811574325428) (lf 140748226543648) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 9961593089371192508422) (lf 1144027563976278094) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 105016045559987) (lf 1035930175722176558) (lf 105016045559987) (lf 105016045559987)) (node (lf 1008925627905638600) (lf 124807858077766) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 3178765) (lf 140750106329148) (lf 3178765) (lf 3178765))) (node (node (lf 2214797333) (lf 125351036829724) (lf 2214797333) (lf 2214797333)) (node (lf 8338874188302428700867) (lf 9372080995515052818484) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 9003074083391570215076) (lf 7674566188674247294990) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3211591)) (node (node (lf 123156108132504) (lf 1135033558256893980) (lf 123156108132504) (lf 123156108132504)) (node (lf 927853687049044106) (lf 9371954907919625748556) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 16980484325) (lf 101165136855062) (lf 16980484325) (lf 16980484325)) (lf 3424633))) (node (node (node (lf 319495) (lf 117656670355502) (lf 319495) (lf 319495)) (node (lf 3959840787) (lf 927853678659469356) (lf 3959840787) (lf 3959840787)) (node (lf 117112149942421) (lf 1044959918186889238) (lf 117112149942421) (lf 117112149942421)) (node (lf 2056379) (lf 103366442483772) (lf 2056379) (lf 2056379))) (node (node (lf 10805715087) (lf 126450683035653) (lf 10805715087) (lf 10805715087)) (node (lf 4094124077) (lf 116554273030190) (lf 4094124077) (lf 4094124077)) (node (lf 69825498701911) (lf 5903597691702104670220) (lf 69825498701911) (lf 69825498701911)) (node (lf 3162395) (lf 2097336) (lf 3162395) (lf 3162395))) (node (node (lf 10404224881745549475850) (lf 927843783054671900) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 1630279) (lf 7896161328929044070458) (lf 1630279) (lf 1630279)) (node (lf 7047274569) (lf 972855591146553358) (lf 7047274569) (lf 7047274569)) (lf 3424599)) (node (node (lf 125906229469349) (lf 138549069316142) (lf 125906229469349) (lf 125906229469349)) (node (lf 1062963875027697804) (lf 9298167932724164952142) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 16040911055) (lf 11812421658) (lf 16040911055) (lf 16040911055)) (lf 3408255))) (node (node (node (lf 1253521) (lf 918836587625283642) (lf 1253521) (lf 1253521)) (node (lf 103915996995733) (lf 1144030862041055276) (lf 103915996995733) (lf 103915996995733)) (node (lf 52232641372183) (lf 124806382272550) (lf 52232641372183) (lf 52232641372183)) (node (lf 1720444884832075870) (lf 140750106263612) (lf 1720444884832075870) (lf 1720444884832075870))) (node (node (lf 10134659219) (lf 102265185058844) (lf 10134659219) (lf 10134659219)) (node (lf 138551150198964) (lf 1144037459110920238) (lf 138551150198964) (lf 138551150198964)) (node (lf 1585320401054597152) (lf 6936696424625011425292) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3391789) (lf 12751454270) (lf 3391789) (lf 3391789))) (node (node (lf 33537319477269) (lf 1135019264605519900) (lf 33537319477269) (lf 33537319477269)) (node (lf 5436416071) (lf 1135009369000984634) (lf 5436416071) (lf 5436416071)) (node (lf 909411) (lf 11812372500) (lf 909411) (lf 909411)) (lf 3473761)) (node (node (lf 7046766631) (lf 1026932875830526028) (lf 7046766631) (lf 7046766631)) (node (lf 131405532684431) (lf 9371972926716181774420) (lf 131405532684431) (lf 131405532684431)) (node (lf 2023669) (lf 118757591285786) (lf 2023669) (lf 2023669)) (lf 116553869918213))) (node (node (node (lf 11476787339) (lf 112159112249420) (lf 11476787339) (lf 11476787339)) (node (lf 3422871575) (lf 1135032458745249836) (lf 3422871575) (lf 3422871575)) (node (lf 1108004270018969750) (lf 104465953480766) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 141304291885280) (lf 1044949474571255888) (lf 141304291885280) (lf 141304291885280))) (node (node (lf 117110136316053) (lf 116553870049308) (lf 117110136316053) (lf 117110136316053)) (node (lf 12819316894) (lf 954862083089530932) (lf 12819316894) (lf 12819316894)) (node (lf 1859779) (lf 12349177868) (lf 1859779) (lf 1859779)) (node (lf 3359035) (lf 140750776680518) (lf 3359035) (lf 3359035))) (node (node (lf 7010483411371519295630) (lf 117653784674332) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 15638077641) (lf 954875277229064268) (lf 15638077641) (lf 15638077641)) (node (lf 1859787) (lf 828750302432985110) (lf 1859787) (lf 1859787)) (lf 3285391)) (node (node (lf 3154468899) (lf 1035951070201561184) (lf 3154468899) (lf 3154468899)) (node (lf 123709085573325) (lf 1035953265466703962) (lf 123709085573325) (lf 123709085573325)) (node (lf 1024117) (lf 936849888300892192) (lf 1024117) (lf 1024117)) (lf 10604306476))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 116558836850772) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12550758539) (lf 98959536537644) (lf 12550758539) (lf 12550758539)) (node (lf 941365585509941392) (lf 9298194964217533874272) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 8389566549) (lf 104464342564896) (lf 8389566549) (lf 8389566549))) (node (node (lf 1155085) (lf 954876379626373198) (lf 1155085) (lf 1155085)) (node (lf 101716906541208) (lf 98962086723630) (lf 101716906541208) (lf 101716906541208)) (node (lf 6510288983) (lf 127558584041576) (lf 6510288983) (lf 6510288983)) (node (lf 3260675) (lf 140751985311832) (lf 3260675) (lf 3260675))) (node (node (lf 1237015) (lf 126450682658844) (lf 1237015) (lf 1237015)) (node (lf 175926021685280) (lf 9371909858729212428340) (lf 175926021685280) (lf 175926021685280)) (node (lf 107598678076773038304280612) (lf 107761535320076) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3522875) (lf 127557308317776) (lf 3522875) (lf 3522875))) (node (node (lf 855771350710796430) (lf 125351037190172) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 5167996939) (lf 9371900864724097204300) (lf 5167996939) (lf 5167996939)) (node (lf 1941613) (lf 8560036930209727168534) (lf 1941613) (lf 1941613)) (lf 3482023))) (node (node (node (lf 1089541) (lf 125353386082348) (lf 1089541) (lf 1089541)) (node (lf 11879645328) (lf 1144013269854748716) (lf 11879645328) (lf 11879645328)) (node (lf 14430134419) (lf 124806918995988) (lf 14430134419) (lf 14430134419)) (node (lf 206715971502168) (lf 846777896021753892) (lf 206715971502168) (lf 206715971502168))) (node (node (lf 927820697673220230) (lf 1035944469373550597) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 103916399583387) (lf 963882476215304238) (lf 103916399583387) (lf 103916399583387)) (node (lf 1008925627771322520) (lf 124808529166416) (lf 1008925627771322520) (lf 1008925627771322520)) (node (lf 3211535) (lf 140750240546878) (lf 3211535) (lf 3211535))) (node (node (lf 14563877015) (lf 918833285130780700) (lf 14563877015) (lf 14563877015)) (node (lf 117111747289283) (lf 8265060181606887161914) (lf 117111747289283) (lf 117111747289283)) (node (lf 13208364209366475784230) (lf 936845489046421518) (lf 13208364209366475784230) (lf 13208364209366475784230)) (lf 3539277)) (node (node (lf 11476967587) (lf 116558836432940) (lf 11476967587) (lf 11476967587)) (node (lf 12249124497688531386380) (lf 8265096221399022469198) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 909415) (lf 846759199626461206) (lf 909415) (lf 909415)) (lf 3187075))) (node (node (node (lf 1630343) (lf 126452763508782) (lf 1630343) (lf 1630343)) (node (lf 12550824083) (lf 1026932871938015276) (lf 12550824083) (lf 12550824083)) (node (lf 1098997070630109380) (lf 1044959918455324698) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 1711436586065690684) (lf 1507504) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 14026940557) (lf 1035953267681312868) (lf 14026940557) (lf 14026940557)) (node (lf 68723570860061) (lf 1008923970718318638) (lf 68723570860061) (lf 68723570860061)) (node (lf 69825364418639) (lf 6936642381429482881036) (lf 69825364418639) (lf 69825364418639)) (node (lf 3473693) (lf 7969885255928744820796) (lf 3473693) (lf 3473693))) (node (node (lf 102265185853586) (lf 1026922976333217820) (lf 102265185853586) (lf 102265185853586)) (node (lf 127007486189767) (lf 9298113878533520130106) (lf 127007486189767) (lf 127007486189767)) (node (lf 128108608659625) (lf 828744804740546580) (lf 128108608659625) (lf 128108608659625)) (lf 3391835)) (node (node (lf 1368103) (lf 954865386187817018) (lf 1368103) (lf 1368103)) (node (lf 44535523106831) (lf 8412679184486756958292) (lf 44535523106831) (lf 44535523106831)) (node (lf 202317522370664) (lf 882806692369694746) (lf 202317522370664) (lf 202317522370664)) (lf 126452897726469))) (node (node (node (lf 1646761) (lf 1008908580038639674) (lf 1646761) (lf 1646761)) (node (lf 101716973625493) (lf 1135024762163740716) (lf 101716973625493) (lf 101716973625493)) (node (lf 119311441748167) (lf 15235219632) (lf 119311441748167) (lf 119311441748167)) (node (lf 141304358953199) (lf 140750240481342) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 12013723795) (lf 10603937820) (lf 12013723795) (lf 12013723795)) (node (lf 516155) (lf 1144052852273938478) (lf 516155) (lf 516155)) (node (lf 140752589619408) (lf 101166882062348) (lf 140752589619408) (lf 140752589619408)) (node (lf 3408175) (lf 8560226106682844512324) (lf 3408175) (lf 3408175))) (node (node (lf 10478020867438799912972) (lf 1008919572671741980) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 5973352521) (lf 9371954898024021098554) (lf 5973352521) (lf 5973352521)) (node (lf 614443) (lf 7010609506107596963860) (lf 614443) (lf 614443)) (lf 3424613)) (node (node (lf 15637749927) (lf 1144027565653999694) (lf 15637749927) (lf 15637749927)) (node (lf 1071971074416623758) (lf 1144031961552732246) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 2023651) (lf 7969741125347505913888) (lf 2023651) (lf 2023651)) (lf 9060433948)))) (node (node (node (node (lf 1597573) (lf 126454441500774) (lf 1597573) (lf 1597573)) (node (lf 11068316684945203691532) (lf 117653515911212) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 1728595) (lf 9372081021903331885156) (lf 1728595) (lf 1728595)) (node (lf 7852433461) (lf 114359947362336) (lf 7852433461) (lf 7852433461))) (node (node (lf 81000833945388945089052676) (lf 113258758094926) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 101716906541208) (lf 918836583665713198) (lf 101716906541208) (lf 101716906541208)) (node (lf 103971162662587912732344344) (lf 12617277500) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 3547567) (lf 127555160834142) (lf 3547567) (lf 3547567))) (node (node (lf 118208171532435) (lf 102258474074140) (lf 118208171532435) (lf 118208171532435)) (node (lf 4765294659) (lf 8412724202890844700724) (lf 4765294659) (lf 4765294659)) (node (lf 130307766132901) (lf 9396011020) (lf 130307766132901) (lf 130307766132901)) (node (lf 3440961) (lf 127557845188696) (lf 3440961) (lf 3440961))) (node (node (lf 6509830173) (lf 1026943867054456860) (lf 6509830173) (lf 6509830173)) (node (lf 6107521091) (lf 9298122895628379537484) (lf 6107521091) (lf 6107521091)) (node (lf 892973) (lf 140749300744214) (lf 892973) (lf 892973)) (lf 3391859))) (node (node (node (lf 565253) (lf 98964972404782) (lf 565253) (lf 565253)) (node (lf 11879645328) (lf 963872580610506796) (lf 11879645328) (lf 11879645328)) (node (lf 48933972369429) (lf 9932922900) (lf 48933972369429) (lf 48933972369429)) (node (lf 206715971502168) (lf 11812519974) (lf 206715971502168) (lf 206715971502168))) (node (node (lf 1140973581) (lf 1026938371710943318) (lf 1140973581) (lf 1140973581)) (node (lf 9224227824150620029098) (lf 963883575726948398) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 12765696389844702937114) (lf 1044959922616074328) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3178773) (lf 108863999950918) (lf 3178773) (lf 3178773))) (node (node (lf 12416458905) (lf 98962086723612) (lf 12416458905) (lf 12416458905)) (node (lf 125908377215173) (lf 7822347331036307374138) (lf 125908377215173) (lf 125908377215173)) (node (lf 9076843046387410583718) (lf 891813890819145742) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3178833)) (node (node (lf 12013887651) (lf 125354929586220) (lf 12013887651) (lf 12013887651)) (node (lf 114912724082829) (lf 8486466157483194499150) (lf 114912724082829) (lf 114912724082829)) (node (lf 8523735143) (lf 17181098006) (lf 8523735143) (lf 8523735143)) (lf 3416479))) (node (node (node (lf 1253511) (lf 139646903238702) (lf 1253511) (lf 1253511)) (node (lf 33538661720085) (lf 1026933971449659436) (lf 33538661720085) (lf 33538661720085)) (node (lf 1098995421161226388) (lf 1022408385884373028) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 141304224653501) (lf 855787295105073212) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 7674638256168252850316) (lf 1135033558256893957) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 4094009373) (lf 1144031961552699438) (lf 4094009373) (lf 4094009373)) (node (lf 53332690018337) (lf 792716007184711692) (lf 53332690018337) (lf 53332690018337)) (node (lf 3211553) (lf 972880879913992252) (lf 3211553) (lf 3211553))) (node (node (lf 18143888236565) (lf 927853678659469340) (lf 18143888236565) (lf 18143888236565)) (node (lf 7896134315035445444742) (lf 8412679170193105797178) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1049465172316979368) (lf 792721505279803412) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3539291)) (node (node (lf 92370185240710) (lf 1135009371282964538) (lf 92370185240710) (lf 92370185240710)) (node (lf 100949364644900102929465358) (lf 1135023662652145748) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 958563) (lf 103364428267546) (lf 958563) (lf 958563)) (lf 9060073500))) (node (node (node (lf 1812045835) (lf 1135009369605242938) (lf 1812045835) (lf 1812045835)) (node (lf 6936804533563976614036) (lf 138546787336236) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 135804250415255) (lf 1441891) (lf 135804250415255) (lf 135804250415255)) (node (lf 9445881521099734106302) (lf 140750643134532) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 7748434236364146507923) (lf 138549069316124) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1040447) (lf 9371783757939645825076) (lf 1040447) (lf 1040447)) (node (lf 1153045214162190496) (lf 936845488912203788) (lf 1153045214162190496) (lf 1153045214162190496)) (node (lf 3424565) (lf 114362497499206) (lf 3424565) (lf 3424565))) (node (node (lf 88521357582479) (lf 1144027563506122780) (lf 88521357582479) (lf 88521357582479)) (node (lf 14027399367) (lf 9298194943326812946490) (lf 14027399367) (lf 14027399367)) (node (lf 2056429) (lf 114359142055956) (lf 2056429) (lf 2056429)) (lf 3424615)) (node (node (lf 12416589993) (lf 1144030864188883028) (lf 12416589993) (lf 12416589993)) (node (lf 5436465229) (lf 8486529212276024311894) (lf 5436465229) (lf 5436465229)) (node (lf 2056403) (lf 855780696961564704) (lf 2056403) (lf 2056403)) (lf 125351036682247)))) (node (node (node (node (lf 1597575) (lf 139648581034110) (lf 1597575) (lf 1597575)) (node (lf 90673421238057828838834188) (lf 126450682675244) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 5704933395) (lf 15234859020) (lf 5704933395) (lf 5704933395)) (node (lf 16443547861) (lf 10738188320) (lf 16443547861) (lf 16443547861))) (node (node (lf 112159850864772) (lf 1035941173053407310) (lf 112159850864772) (lf 112159850864772)) (node (lf 94905178124558541550600218) (lf 102260621656110) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 123709622509721) (lf 1022431477910601798) (lf 123709622509721) (lf 123709622509721)) (node (lf 3227913) (lf 882808893406216252) (lf 3227913) (lf 3227913))) (node (node (lf 1677910037) (lf 117653515911196) (lf 1677910037) (lf 1677910037)) (node (lf 13624729795) (lf 9371972909123995729972) (lf 13624729795) (lf 13624729795)) (node (lf 9003074085041039229092) (lf 675618015739559950) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3195205) (lf 2097246) (lf 3195205) (lf 3195205))) (node (node (lf 123705863954577) (lf 1035953265466703900) (lf 123705863954577) (lf 123705863954577)) (node (lf 13758980235) (lf 1144026463994593356) (lf 13758980235) (lf 13758980235)) (node (lf 8389501005) (lf 936849887629803542) (lf 8389501005) (lf 8389501005)) (lf 3252619))) (node (node (node (lf 1613957) (lf 113258757996590) (lf 1613957) (lf 1613957)) (node (lf 3959857203) (lf 1035930175722176556) (lf 3959857203) (lf 3959857203)) (node (lf 12544308434414017740820) (lf 1022435872735952918) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 1007675) (lf 8560145025396877279270) (lf 1007675) (lf 1007675))) (node (node (lf 5435957261) (lf 1135024762163740679) (lf 5435957261) (lf 5435957261)) (node (lf 9224227823600260169882) (lf 1035941170838618158) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 53332690034767) (lf 2097379) (lf 53332690034767) (lf 53332690034767)) (node (lf 3211543) (lf 14497022040) (lf 3211543) (lf 3211543))) (node (node (lf 50031738724379) (lf 1135006070465789980) (lf 50031738724379) (lf 50031738724379)) (node (lf 8412670170696942895236) (lf 8486430117691059191866) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7047274597) (lf 1153030365788028942) (lf 7047274597) (lf 7047274597)) (lf 3424597)) (node (node (lf 88255274414891845003001860) (lf 10603937838) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 130305886822541) (lf 1135020364117262414) (lf 130305886822541) (lf 130305886822541)) (node (lf 8523735087) (lf 8560036932408750424090) (lf 8523735087) (lf 8523735087)) (lf 3539325))) (node (node (node (lf 1253509) (lf 1026919680013271092) (lf 1253509) (lf 1253509)) (node (lf 101716973740197) (lf 1008922871206674476) (lf 101716973740197) (lf 101716973740197)) (node (lf 52232775721031) (lf 1022435873675477028) (lf 52232775721031) (lf 52232775721031)) (node (lf 1153060609606910140) (lf 12617908284) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 3422724115) (lf 10603560988) (lf 3422724115) (lf 3422724115)) (node (lf 68723570745373) (lf 138546787336238) (lf 68723570745373) (lf 68723570745373)) (node (lf 1585320401457315872) (lf 6936669403027247153164) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3227941) (lf 114361960628286) (lf 3227941) (lf 3227941))) (node (node (lf 33537051025429) (lf 1008918473160097820) (lf 33537051025429) (lf 33537051025429)) (node (lf 8486466157489704943750) (lf 1008908577555562554) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 893027) (lf 87970862596116) (lf 893027) (lf 893027)) (lf 3375457)) (node (node (lf 126455045701766) (lf 963882481047224396) (lf 126455045701766) (lf 126455045701766)) (node (lf 114912858267791) (lf 9371954912317672259668) (lf 114912858267791) (lf 114912858267791)) (node (lf 811059) (lf 114359544709146) (lf 811059) (lf 811059)) (lf 102263641554972))) (node (node (node (lf 11476770955) (lf 927853682350473292) (lf 11476770955) (lf 11476770955)) (node (lf 9002857884217955877012) (lf 1135030259721961516) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 972895731106496662) (lf 17181311075) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 141304359002337) (lf 972891880533196880) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 83418980732527781374738436) (lf 102258474057756) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 69823216705583) (lf 9371864822732938641460) (lf 69823216705583) (lf 69823216705583)) (node (lf 811043) (lf 140749300662284) (lf 811043) (lf 811043)) (node (lf 3408183) (lf 972886377472131142) (lf 3408183) (lf 3408183))) (node (node (lf 105014032031895) (lf 1035944469373550620) (lf 105014032031895) (lf 105014032031895)) (node (lf 14564270277) (lf 927853679464792140) (lf 14564270277) (lf 14564270277)) (node (lf 2056431) (lf 17181081620) (lf 2056431) (lf 2056431)) (lf 3391851)) (node (node (lf 1400875) (lf 1144031963700510806) (lf 1400875) (lf 1400875)) (node (lf 6510223437) (lf 1035951066443415642) (lf 6510223437) (lf 6510223437)) (node (lf 1728691) (lf 96767761432608) (lf 1728691) (lf 1728691)) (lf 138547525812252)))) (node (node (node (node (lf 1335443) (lf 113258757996588) (lf 1335443) (lf 1335443)) (node (lf 11142328850567594852390) (lf 98962086723628) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 14430150867) (lf 1022435872199081998) (lf 14430150867) (lf 14430150867)) (node (lf 17114783975) (lf 101166882258980) (lf 17114783975) (lf 17114783975))) (node (node (lf 9961593105863934074886) (lf 1144027564110495822) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 105016045559979) (lf 1135009369000722478) (lf 105016045559979) (lf 105016045559979)) (node (lf 8265118743802991411352) (lf 1044959921408114758) (lf 8265118743802991411352) (lf 8265118743802991411352)) (node (lf 3195149) (lf 882809992917844030) (lf 3195149) (lf 3195149))) (node (node (lf 5972959257) (lf 126450682675228) (lf 5972959257) (lf 5972959257)) (node (lf 1613893) (lf 7600977394952135344186) (lf 1613893) (lf 1613893)) (node (lf 1892455) (lf 720654012013346830) (lf 1892455) (lf 1892455)) (lf 3375437)) (node (node (lf 123156108132496) (lf 1144040757645852700) (lf 123156108132496) (lf 123156108132496)) (node (lf 1679437) (lf 8486529206778466173004) (lf 1679437) (lf 1679437)) (node (lf 15906676941) (lf 1044936278686892054) (lf 15906676941) (lf 15906676941)) (lf 3449251))) (node (node (node (lf 581639) (lf 8926216238) (lf 581639) (lf 581639)) (node (lf 12550840499) (lf 954875276826345516) (lf 12550840499) (lf 12550840499)) (node (lf 134704738771141) (lf 124806382174234) (lf 134704738771141) (lf 134704738771141)) (node (lf 2072701) (lf 104465954111550) (lf 2072701) (lf 2072701))) (node (node (lf 11879456911) (lf 1035951066443415557) (lf 11879456911) (lf 11879456911)) (node (lf 4094124061) (lf 1008922871206674478) (lf 4094124061) (lf 4094124061)) (node (lf 69825498701903) (lf 792711609138135052) (lf 69825498701903) (lf 69825498701903)) (node (lf 3195163) (lf 17181376606) (lf 3195163) (lf 3195163))) (node (node (lf 10404368996933625331722) (lf 954865381221548060) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 56630151028807) (lf 954865381624414266) (lf 56630151028807) (lf 56630151028807)) (node (lf 7047274537) (lf 9530228750) (lf 7047274537) (lf 7047274537)) (lf 3490135)) (node (node (lf 810740302977712260) (lf 139648580960302) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 1062962225558880396) (lf 9371954909019137376334) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 17114718415) (lf 96767358779418) (lf 17114718415) (lf 17114718415)) (lf 3441023))) (node (node (node (lf 1384593) (lf 927843786880041018) (lf 1384593) (lf 1384593)) (node (lf 99517816152213) (lf 117653784674348) (lf 99517816152213) (lf 99517816152213)) (node (lf 12617996333166656897094) (lf 1022425978204897318) (lf 12617996333166656897094) (lf 12617996333166656897094)) (node (lf 1720444884832075838) (lf 972881984928546878) (lf 1720444884832075838) (lf 1720444884832075838))) (node (node (lf 10403094675) (lf 112160789856284) (lf 10403094675) (lf 10403094675)) (node (lf 138551150198964) (lf 1035953265466703918) (lf 138551150198964) (lf 138551150198964)) (node (lf 141302345441489) (lf 7010483400919983849484) (lf 141302345441489) (lf 141302345441489)) (node (lf 3440941) (lf 17181425726) (lf 3440941) (lf 3440941))) (node (node (lf 33537319477261) (lf 1144026463994478620) (lf 33537319477261) (lf 33537319477261)) (node (lf 5973286983) (lf 1144016568389943354) (lf 5973286983) (lf 5973286983)) (node (lf 909387) (lf 1044931880506163220) (lf 909387) (lf 909387)) (lf 3490145)) (node (node (lf 7046766629) (lf 1144026466142371916) (lf 7046766629) (lf 7046766629)) (node (lf 1071971074416656582) (lf 9298194957620464107604) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 2056437) (lf 10335535130) (lf 2056437) (lf 2056437)) (lf 116557158711324))) (node (node (node (lf 13624270987) (lf 1008918475643289676) (lf 13624270987) (lf 13624270987)) (node (lf 4228177943) (lf 1144039658134208556) (lf 4228177943) (lf 4228177943)) (node (lf 1108003719927611542) (lf 124809066774616) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 17249059040) (lf 140751448440912) (lf 17249059040) (lf 17249059040))) (node (node (lf 810731505810817156) (lf 117653515894812) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 17047216314) (lf 9371900851529957670964) (lf 17047216314) (lf 17047216314)) (node (lf 1859747) (lf 140749837533196) (lf 1859747) (lf 1859747)) (node (lf 3391803) (lf 1153049061244076102) (lf 3391803) (lf 3391803))) (node (node (lf 720663361889681550) (lf 1008923970718318620) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 15638143177) (lf 8265096220299510841420) (lf 15638143177) (lf 15638143177)) (node (lf 1859755) (lf 7969714098252183502870) (lf 1859755) (lf 1859755)) (lf 3375473)) (node (node (lf 3959808043) (lf 1144037461258649696) (lf 3959808043) (lf 3959808043)) (node (lf 114912858316945) (lf 1135033558256894042) (lf 114912858316945) (lf 114912858316945)) (node (lf 958565) (lf 12349341728) (lf 958565) (lf 958565)) (lf 10604306478))))))
set_option maxRecDepth 524288 in
private def p28816 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x70a19ac03706690cce01b8332867300dc19c4337806e0cda19dc03706750abe31e82ae856318f415842b38c7a0aca15ac63d0569146627c85188a3b13e428e46598c72196232bc6390cad194e31c86528ca318e432841d1808a0742341c683000d414e052807d00fe1612828c35309fa0c642fc504f8bf203bc824504d8afe081c10285f9209710942138024a09315fc2be80851f3d411e2d78524a08b16540da8210a087011c23b504187060fb41e7500d803a0e6c806503f8262068281ec14f02b6336281dc39307c940e66b9815b1a1d40de0088013028919263188648a06b3c743b1503389e616cc0e68524a06316dc3dcc6310f7140be30285910c8718c4321502d8116338a370c7870dc140ae1c58f22a05336c46a7815519b53dde0ff8fe88c8b18c43224f3183fe3cc26d9c419098612b23dcc6431eee1ee2395c7870e553376261865c99af1bf466e81551b651bf60a7815b19ad192632486fca04f1edc34783029f6f18c47db86428dbf06d436f50259fde4082811c1fb057a3fa236fc60d09e216540fc82c90a0e08443b3879f0dbd408611a8280a03f1ba438146e58f761b92632c1db18c91da67a4870a8e8b1d143dd875709a91a963c38768813b00e43d386a50139407601c809ca03716bc29146978f2e1a5c02546d58e66064c38486d4a0331d9c3cf87b0a02f11b40c247418e821ad63d386b4a02b1dc43a54fff825e3ffa3c7c7af0f1e176a809c45b1115400e0c990030d711ac63d486b0a023034c084500f824e0442806c35307d1402e17a82f315cd1be63cf86f8a0130b2c1678a248f231e7c3c885da8ddb1ebc37650078d9a40163d386a4a0071e5c3684ffba0063fec5f250038986131c5db50018ee21c0a34fc7a90d3d3ffe06480689ffb00ec35b81088d33012c34c87428daf1e5c36b48cd919623340344f1f818201a23a6cf1f0605199609980688293130c20c84ad0e9a1d8438287c3052e15843324147829200640a34ffb898a2ec2228cf230c0e156432044498892178c2284ff986320c442234ff780ca102a7fac59905a2191a383c7070e2a1d3a337c63b0c3e16ec33746618c6e0bd43304ff389b23d1e7a387449efb18e47be473d8f3e1cf2396c7610e593d4e31b81371ea53fc638a87069fdf1bec3b8c7870ee13e0e2b48f830e053e0631b82f51f013fb61778f8e8f731ee47c64feb9e921eaa7f4c63705ce3e027f3c419096a12aa7f2c06704613f8e2c785c89fc31eac394c7bb0e513e162798f849fbf16bc32e4fdd8682148a7edc5350b8d3f662a58fd783de0a3a7eac39307711af63d386bc9fa71a640254fd183da1542230c41908c13f1e2488fc69f9f054410a47798ef215a23d6c6210cd91a2e34587ac9f9b0fbc2e44fcb84523a227e4c33107713f1e20f84789f8b1eec3a24fc38abe1972331c6330cc53f06183875f8f5a1ebc386468d8d1a1d7a7dfc5a90cb91286309844a893b127403284a09f7b10842118024845b18f417d8674845308b402f822888fb02641f2447788fa17a423b465f8b6e18cc17c865e9f770e6c1cc80249f7318cc3208fb79f123ed631985af0cbd149e27985269f6713ec2de834d0c4614c23bac1e703c2145a0e8c4fb09fe0742348c6910eea15a27d8c68d0e993ebe24d80689f5b165c7d5c4c50c663ea432087ab0d221ee479e4fa9898a0e2c2da86330ba2197420484aa8e8f1ebc3a34fa7872e0e540124fa58cba102620487469f4700840a2431b81060c6c07680249f431dbc3df4f9f89fa13fc0124f9d898e1972392c7870e493e6e2d086569f330fac1f24f978b8e3e563d687af0f013e4e78e877e9f23163c7c385c70dca1eec3bf4f8f8b523e36319865e9f1713e4308859d0a2d3e267bb87b88edf1e7c3b74f8783f2087a145c28b0ad13e161a085269f071e1c3bc4f8184720a4a7bfc1ff04720a6a32ec6330cb93df630986509ef712ac1d387450f761c7a7bcc7451eef1eec3d546e98f0e1ba234cc77d0d3109e6188835084df09bc2f282789eeb03240d04f738d621ea43674f7181c603842fc4f6f847e0aba7b6c5eb0bee11d27b5c033025601a2294c4fb0a5216127b4c1a503813d9e023831707260d3a7b2c36d06de0ee27afc13306fe3d7a7b1c5bd1ec30e4c2c24f5f808a07940344f5d81be03fa7adc0df025603fa7acc04706e601a27abc4fb0c76187c2fc4091806202427aac1e1008a06940e946498d221eac3244f53853217642584f518c72167430886529e9f0df403445578aae19243d586910dfa1e3414985650bb5155e2ab855b0bb60a4c3c8879f0e013d3636f87231e66159c1d44f4b831e135a7a4c7bb0df93d1e3dd875688131a2c3de4405880a01842044f45869200927a1c3ed09b13cce2cd8f329e8308fc13b451589f2145279fc6b90f2e1aa279ec6330b6a197279dc7c50e270c1c347c68f0e250ca619480249e7313e4198851c9e6f18cc3304f358f7a1bfe3d786fe9e67022c10b4f31846e0a4a797c3ed09a9136e240818909b53cb61bc85509e5718cc3a287470d221a2c3d587bd0c82155432e4f298d4a1e9c3974f27891218aa3bbc65f0ad21ef4145c7af0eed0a26145806305113c96301862a9e4718d420984aa9e4316dc17883030cbe3c7e3858f1d8f761ee20cfc6130cb106760ce805d033d152e02e8063046115262a480670a95) (ReplayFast.packedGroup 6 0x32ba8b2c06500ce0a328afc05f22bd458e02f805d051d4586825847885ab182416a4fa19f6a3e843c3515f80ba0a328aec1ff0445456e032828c9e630db479851598eaa1efa8abc2bb05920b2c47b5155817e089a8a9c01d012145462cc8646a29f04b40824f899f12191a8a6c0c3012d04560918114a29702f405446b78d621ada8a4c5bd0b09451e03a8144a28b01ec0a251438176025a8a0c6ef04a544fe307913d846a44ee0798252a27317f4322511b8b26446a351c6a30d6544de11b82bb052944d61c283a8a2671d7426c5131846a0a0a897c57b056d44b630d85f8a25716f4311834d0a5544a61bf8552a24f06d43068506a24b16dc33151238c0e1912890c6150ca5447e2ad8642a23b104c256511b8642142288cc23f209a3dba88bc1e9045d445615285f8a227413415a50e18ce219cc2f590e0a2230ff4887c393216b16f485a510d8b3e442e30c8514829304dc0a451098bfa1902846c6092119441e3118530a20b121421951038b320b5c1085101839a087a87fcfa1206543f60e690331fdf3fbc14050fb89e61e4287cc23f056143de12281cea1eb081c15950f38a6614b2878c7550c5543be34a87aaa1db17f482e50eb84720a52874c1270229439e2cf81c08bb71bcc2ed50e583ca0752871c5330a2d43862bd82aea1bf112c22486170669437620f844aa1b704bc14650d9864e111a86bc2d30c8d435602e840ca1a708fc13950d182460442845c4112115433e02e84a6a19b0b6432c50cb857a07ec14b50c98eaa1c02863c23f0bf143167d890c38f863cda860c7bd0d16190285fc5910c0a190285ec2052177081c7de50b980ee024285bc41308a142d61a683dea167187c2dd866c9e5717f479550b18b320b443214f2b9e5612ac2ac855f1f8719047c4865c88a3181c2288f2b09561ef47e150af84663d5a856cf1d1f8612aa855c52b0a5e15ac850c7752142073a854c533214f120431350a5835206fa16ac0f305aa10dc32187390f69428e2d18584a143069428b509f86220d3a84ec6431fd60a5284dd08f0f3542662dd861f06e20dfc29550978e9212aa84ac5bb0c3e14c429581e70aa5424e20f8446a123079c0e7508f8e8e12aa846c2d50c851c2619187090095422e242845ea11316743088650a10f3f7431390858e761e62833c59d20cd420e03d80a4a1031a2c3cd507f8266129a83ec1f30aa141ee3aa8748a0f317f424484510f3618aa83bc419090a3c8c83ac45f0e7a1d22839c12b01fd41c67b880fe89db0ff4276506f8f7a1d1c3dd506d9ef2190a835c331088d11463a3868b08a141a630b8514a0cf184428a50658662107c2488617088d418e1fe83931f93167c7e4506187fa0e4c1ef505f870a1dea82ec5970c81416e2cf86170662145282cc59d1ef9414e2cb8ff5208f3de4320501b8b42194a808c5bf0f5940362d086509fff122426a4ff588323f9e1c284aa9f0f0e2c2554f7f8c0212243134f7b83e215427a9c5bf0cd90f862bc83e09e630c441a94f218d061a1a6d9c4850c4d1eee1c28f228f5f18d47bd47a98082414a3d3c01120191e7e1c28f52829318dc0a444518c6211423cec6331e411e5e2628f3c8f2b13cc82346fd82ba1bf23c9c6371e611e3601d90108f0f13cc80d478583de3ffa3bec6331b651dee31a8fe68ed718c47fa47658b5a3e1a179c2f31efd0a5e31b82968a0b13c428240f5805603d2291c4f30a4506de01681b6864700bc1914325805e0c92046c0290119023e014808e821300ec084409b8072026a04fc039013d03e601580f881ef00ac07b4345807e0d121a1c03f0685149627985248dbb1ebc36e47218f5e1c8239ac7af0e691d863d787648d2b1eec34a473b8f761daa38cc7bb0e751bd63dd86f4800f1df400346a38efa1a8a355c77d0d551c563cb87188d731e5c35c46f38e2a1bca371c7150dc51b2e38a86ca8e7f1d8439f47398ec21ce2364c7610d911de63c387788ecf1e1c3c247558f3e1e72377c79f0ddd1cde3cf87368e371e7c3b347098e121c6a399c7090e651b663aa86d88d0b1ea434247178f521c5a35fc7a90d7d1a0e3d386828ea31e9c3a845db8f2a176a34dc7930bb51a563c685da8ad31dec2b4404b8d36012a349c69500951a1e349804a800f1a1c00346898d12001a342c685000d0a4e31b8292853718dc14d42958c6e0a5214cc6370531190631886408c8f18c432344af8c6a12ba259c635096512ae31a84aa895b18d425644b18c6a12c2283c4f10a0d14262788508a01f010c80747ad8c761eb282bc0c50121067e31c819e8eeb13e43ba4279808e09e27cdc6391f353e762da8f9c9edf18f47b74f6983c23da27adc0331eb53d760198f5ca0ab01d404841cf808a073a0e9c04503a5075e02281d686a7011c1a94357808e0d5a1a8c04706a10d3e023834e86ab011c1aa46718c7619c2339c63b0ce519b631d866c8ceb18ec33a41d5808a07520e0c03503810ade31e82b68cab18e432a4095806202520d8c4ff03610c7627e831c820700cc08141018066040207fc03301fd029e02080a681570104055453189f614c2089c0430225045602181148153010405440a580820292049c0310125025e01880968223010c08841058066041228bc4f90a2d146e27c851a8a5f13ec297452d89f614b2295c4fb0a5506fe01a81be838b00d40e241c3806a)) (q (ReplayFast.packedGroup 6 0x421a87bd0810c553f0e39d87aa8b271ecc3b385c484f724642c9891b04a224842c5921104f619023cad21123d909ee3d987b10f561dc478e90f7081e1e5413d891e8f2b18f42d485931236094449087ab1e3a337448b90f70bd21f3c3e687950bee41342078fc30f663f143b3858b225614cc2e283eb216a0e042588135240e0ada87bc5a90f563c7466e89171f861e5431e9227123e13ec1a6912b0b7a188c29885f903ce43da913d227122a104c3d58f1d0f661dc43d8827b9f6a14ec13d52278b26246c7e185a90f563c7466e8917092248a4913891ea4530d343118474a44f0bbc7da51ed863e0cc48f6891c9f87164c48d82511242162c489924f0b52094449092111f851e5691485e30bba164c48d8795122a185c48e85412496493c48989190986245c2488475067a0d34913524f898a2462925c7710f42492a3cad2290bc617742c9891b04a224842c585a9242219043d987b10f561dc43aa8f1d1f1a246426184131f56245c489924f04f6247c1a690a708e909ee319921109e61e5413d8790a49f14cc895853b123d48a62c9891b04a224842c585a9242219743de868b2452190a926c5410c4d492e9088617123a49262a08628a4530b34486861b123242dc48a520b85720b64479890d0b1e48bc2e4853307d60fcc1fb8913122216841c992290432021c1de45938b52482c32e87bd0d16442449087c50d1e1efc3aa87c10ece132c32d92110cfe164c15c88f30b1e0c2c2e484d30c55164e2d48f51123a15042c94f6389f63d8a923c7bf0eaa189a922cf1d1fbd490e7f887c51f193ce630b8f38a48347c42834fb785a21664908924112460bbc8588fb70f56247c78e8f491e6e408c487863d0bf2188c48b84c312314906168859924223d5c48f923f8c8648f63d8923b8eaa48e629d8628a46f09444904cb9a3e2189a3b1c627210a148a254c5bf07bd094690884a90c2224741288677124616a42a086f18c521e843b38593a45e23ca128c4a90c222474309891504a23e6c48883210b2613c430a890d2422246431a84130de2142490e87628de306d447942518952193415c86110c2a24343098915123a23cc0da8595242208d427882510de21bac37986a50f4a1424315842d19721a5291acf8d0ac20a4a217c6ef0eaa1e44129842f0c5512a62548918a46748bc918c629245b1d543c144a9a35619dc49182ef235619dc49184a9121e48b42d48f8d0f8a1a3c32c82b9060548be2c785c6a45b16a490885730b0e167432788f3123a15042e387830efe1c6c78e85071f1a06d41728f6f121912a68d58677124616a41758f8d0f821d9c25485870b3a2474915c5410b8d12a68d58677124616a41758f8d0f7a1bfc91585670cb20ae414b84a91f9548ae8d586771246196490782b92432163c4795229836606d428b891ca44f1e1c48f52258d221b6a911d2110c5148868ac8f8ca43f08a41448e4c8bb745fc11a85da838b07b40e2521d846a1a5290cc5a905d61dda908d2192421486e18f83a4a43348642ce85ff123948662fd8603121a196415c82d9121e23cc90bc2e7204648563b48302a42716a42c683f70b8948462fe8920a41f07ec479520d8cee3df2905c4b9123142ee2fb91dd21760ad2904c3fd1fa9481e1728f8ca40b17ac13851eba3d61f02901c3310b3e1474135844ea40309ac22451ff847e3d04138812b020147f62c590d6a3f71d843c051f9a2f61efa884c58b221147de2a0850723e218a28fac41f094947ce2a08504a3e31d843cd51ef8dc61e2a8f6c5350a0947ae3b385c6a3d33e4c32e51e78662113a88cc63d223147963038640a3c7101420680c107d1042e00f8019021645828edcf7123b545261a9834f1ece45228f0c11323bf03a407385f8878301cc05d809087770f042b883ba8dab02e436a83faa3bb091410282b4a3b704a40804f61866e0ccc2cf8f60a20f12742538063220e15428ebc0b5005200ec06986930d62475a8ecc5730b060ef28ebc15b01ed475606a814f01ed0f9e30c851c87c30f841f351d38b7619d28e4d1c90aa14746066840ca39f08bc74651cd818e102a8e5c0672393018c25251c783de152c14651c5825e06828e1c37306a947060b983e4a07716fc81d51bf8bba17a422551bd826246dc8ddc061034146e62b58579077946de09884a4a36b46d425a84bb156146d656284b7155d46ce7a4870b060946c61bf8550a35f04cc14651ad80ce017c20551ab84523a3204ec071013946a6061903e9f2f162c7cb51a78b1618241668642876b0c2c2e387670e210ebe1d783b50b09469621c843f0bf1468e0758075054a052a8d0c0eb0bf1467e06980f6a33b097c07f519b83c2073a288c5110aa546662208100a32f11b4089519581be04028c9c0750125464604081448d4f01b480e808f0d3e1a9a07ac0f50d6e04228c7c34d0aa1463620586c180ba129235cc0d9027e042435c86c0a3173c747c647778c6e1ddc8c4c5d7230f3e348c2cf3505253d16825916108ea043c7a24f979f2e19028c1cfbb229146060f581c0a2ff08d4128517d823245bc06c86a90d720422512c2bd144945ee3aa86289e57130c7955179883210445e7517794660b445b25175890e12d422f51738d2a1e6280cd0190a0945c60588df0a2df01c480e516d817202cc68d516b86ce32a28b4c12b04ed459e64c8c610a42) (ReplayFast.packedGroup 6 0x27e1e4809e8e2b15c41f24323899a0f241fd4003805e1c5434b800306454c1e0629054a60b032c0d05303a12a1522980c1af04114bfe065903ea5fb04b42534cc383e2330a97dc0830102161297cc0cb08190e76041839ca5bf031c96f52f7848200928cdc1a52335431e31e90c6a42f0af490b52f58482090c7dd52f387060e92978d0b125df3e542e450efa11a08d487752ed93ee279c26089f8a5d704a40cc46c180c21b02974c5ad044549862ce9260a5cf3dbc30a92e58ae61962843c4fd09f20cda781c0c320a93bde24290869a7b34f478183c71ded4b8604883baa33f045c8cf52af820237dc07f4f6787c23cc496a8f670b7a0f92189c33325aa0c4c1ef51a1869e4abc1a940ed81da4682036c06d25c14b8e2a48f398b3e3ce2932c06324c94b86057808ea5bb167c28b52ab80c6017c0cc46bd805e0d8c7e9413f86e201a2084c071255502360a8806f005202e408c803b0d0e1a4c96e86b50d7a1a7c084813f027a0234047841920461c1c7f352df8766024a96ec0b909a200ec96dcfd30e2f1b4c0c943258e2e0c9296cc37306a54b5e0618090a5ab0c441b68332a5a701bc04752d18c42462a801c11920060422967c57107d14b3603680af20394b2e1b8834ea593039408952c783da3d6240bc0dd0225205640b881500d14b162df8672a587002c0098068a58306a412452bf8012004403452bd9ee20402134c26904ae17e295dc35d078a0fea95cc05d00c2129495bc41f094d4ad61898334a56700fc1878708a5630c44798834f255f16f4296507384c641ca8eac11d23a94ab6076814a9eb7098c7ad524b80ee01e42c241e183c2492a955c3c720391ace01586b2a55305e4841519981be4662953c6130ca94a9620f847ea54700c4061806887b30f541ec8584a5430dec26f840ca53f0d6c187834306461c5e38b871ca31716fc33a479385760ba43c94ff785d6462a288c2ef0e9a3e321eec3db07ba161210cc05d1fed083e107855b0431076e1bc8510836f076c0d181b6a53b07cc0f585169e9f017403084a281ef064c7b980f6998703347a746fd8dfa330c0a98cc6a537116c61e51d180f63e7a8bec0b122f92f6629d8bd898cb0dec8e84c5b8ece1d2a627cc4f18ca316a359cfd30d6603da94cc0bb00e60292046c0b500de023294bc0652375048609080dd02014a5627d84f903e6456c2a75169851245a41464c4f83be07746275293802201340495291a50e311a8ebc26723ad4a3e0f7828ca51b01cc053528ba45a171a62ecc7503ba3172942c06525094a2627c84fb0a822fba943c4f909f649fa616c119023a30dc92b8c2ca50b019c1475283825204123a0c1090e82123a940c0df020549fe29d8541132d495e0909256a3af13e427f91d6980714ec2a08c02a4fb0064049527b8232042293cc5e70be611e293bc0a107c949d627c84fb0a9149ce0f98c82a4e3328c2698caaa04b0bb481981cd20491f463e887d300d149a60199268a31b0dec8c6526f82560412936c375018e0ecc20642958f7a1bfc14a526b982e056c61851d783d6070a656c11d03ba475a61dcc9d195a116c61d526981be01d47cf526789f213ec03280630a99499602f81a0a4c70e2c25752618c22196292fc2e72366408a92ec4c309722d3292dcb4b097a2d5a34cc699091d49660d68248a32f049c8cb525781ba03fa92ac4230225494e188833688e311c423985f8a4a303740908112a49706940df52278c2640328bac41922e947ce1228205055d424629890910a5544b628e81ed0a292a8e1fb83f3154544862ff91f2a15f02f48414fdd808601040c34fb7819240fa791c2ef1e6e43c43df4451882613142284df789f6188c488491385b24482488c41f22591f363cc862a8de313cc7ee427b923224443e686f10bee103c13d8923242215ec2df8913071612dc46c891b05f6094415b8921026a162c3e7c6411ef212c23e6c6f10bd209ec4918df71f6e1eac7e286f10bee103c13d89230f9a1f3c1c584b31e4604d448a90bd24a20ada7dbcfb704a2442449050778c823de47c34fff8b7e08b27dbc91b04f6248c7db8917090e3ffc48850538ece48ba7ffd2110b7e16ec4899087123d3ede48d86f1081e09ec491841f122a24442df891307e63e1c48ecf471ffd244637885e904f6489c49146f18de2247c13d89230b76187c9134795a1623e5491746f1a15e247449086f1122e246413d89231f6e37dc29d85a709e6162c90884c106823f74843905320ee1db42408911122a1d8492587949f6f24747db8920a4a30bec46c50af923a24848578fb78bba17ac2f38fb711e5482e32090810c4d42be13d892312320e2c6fbc9130b7e489a3cac795088d24766fb89190de2245c128891b096a10649088487215e3d4448e85410c4e1e6c3a38fe71f362442857cdf705b2487a6fbc27b12462464378891704a2246c20c86352422121c6fb864d0c561e843cd86e10ece482c2ae85a70f1e42bc48f4df784a2246c378891704f6248c48c84b5045237dc46c82fb1cc60c0472c4df78452094448d86f1122e121c48c84b51bee46f47414df78452094448d8917096a37da927c5230c4e0cf424084748de3493c48f853b0b4e4844378524f84f6248c31085bb244f08b446c500f869a44ac914847f0a62403c0f39207803e073a8f6d22d0b89421e2d584f30a76))) (q (q (ReplayFast.packedGroup 6 0x4fce3748767043e171c9f8c1c721e54fbe0ff921505251b66279936c8d131b6434453ed8b76187c29653eb890a10d29f4c5bf27994f9e31b87490e9e1e447f88565053510be300842ea7cb0afc4c553e38c3e462a9e6c39327994f86300832123e349248f89120a76713c431b82392765273e33b89cea7bf071c29653dd87ca0e043bc43a1874217229edc2bf057a24220a6c01d02990cce18a837906654f661fe93d787260ef20a6c02102994f564e782bd13611a5634a86ea9d5b022c2cd82149b77356c6dd815519d535ae6b48d0302b6380a136cead04da35aa9e9c1611c0504ae0959194a04b14ec81253d1871612ca7e6c5ab1f994f3e3009373839a4dca9e3c53b0b8d09b61368677277e0bec9e353cd87fa0f929e5c2cf13614f1e9e388eea793428429653c784524f1a194c61906514f1e4d882cf1cad4f161648e3ca7870acc158857b278317ac33a426d84da0a849dfc2291cc109b6114826ca77b35746de815519e109b633b82e30c7a10ac9df8c711b7a398414f86690cd60bec9de84e31d0223bc1368c71086205547358cf107630ec41db8584a77f0b8c31e8c711b7a398433482fb277a23bc8a68cf102aa09b66ae826d23b54ef647793bba73e098c72353b988264ed29dbcdc91bfe054467e51f78b1247da9dac38509614ece8b992489ad735ac33c53ab818a025a9d4c56b0af20ee29aed35d05694df61bb83369ad74ea41148d6aa66f16849044d6ba6fa4dfc6b551818d1e1e926b5c42b1ad618548c0930d0cb2008c2c38339266e395c167899b12be0c84735533794fe293430585410642141435287a1276535ae21592811ad6395c9da93aa9ad729fc513890b0a8203cc9da8d6b266e358a9bed37f26fa08fc30a92e5a5ca0ad29dac2cf0596289a9d9d24914fd4ec62d685c6a7534ea493086788653167c28a83290a2d4ebe0dd81b09b7336e46f653ada43614527d1c01d1f4536c66d8815919b536e667481511b714eae1648938a7534e5c16c86788097012c39983faa74f145c28d836d0622167c19953a580c201940cc53a3890a18aa9d0c5330366145a9cfcdf51aba053c6de4ea585123a929cbc28926a14e366b28dc926d7055467e53518452391a756cead0cee4daa756cead271a4d449c8c2ed15cd4d9e03384a2a6a310ac172935127213ab67569367272d4e762c781f90a764d629cdc0c720a94e660f49154a72f3ab433c473b8e761dfa9cac0c903313ab616c8677271a4e42642c7990d2b321464086949b333ae46cc845d1d594e4e29d8c0ca7230bb450d8ae3224e2a32041c08300ea0ef29c7ceb71aca10c4754538da6d64e2e9bf9260a713104c2585387808601040c25385a5aa14541b99374a70710cc39c87a30c554e060668230a6ff08a416c937d8512391a9bdc73508654de62c781f926b14dde1999375a25a154428a53738b4e14ec29290850c514dc62c78214a6df0eec1de80371f4d4db631a84130f1d3cb628b8f2d0a394dae33c936785ca474c9b385a705da28642c786010a764c9a9b4d22d0c4d4d9e1768ae4a6cb0a3413a4ef78c023bda9b1c5a70a7648ca194c1bb06514d8628e912d037d15a61c285690ef23fc43a5879ea6bf337420c84c3211e1ef29aed32b23014d6e03a8094a6b348bc9abc6910efd4d562a085890d4a1b843b39121042a0e8c2e65353857a0afc47e5181847e46029a8c61523e608fc1589181a6a2037c7a0918104e54d4611f91ff0382018c0f5810104e51bee140821f0dd21bea902c5dd24094d3e29985c6a69b02841f0534b8c0a4d249169248a693150492d53479e3a3d247c685611fd14d1681787ab1e923c7414b85611f194d0e0a88306a4b716b492d5341806a01640198057051a09ba8b4d16904e14cfe012804726414cf60c484e8a677150499cd1f91f1d4cde942933583e6154a8f5c5a90b123e3c2a091eaa66716a41648510a6630b040ff902f1fd63fa2997c2c10c861eac7a482eb1fd215843dc532d86e60d3a306c60d24914cae00d801f02894ca62db8f3b0cc548960fc922504294c9e91885c6a24f165430685410c5247c48935317a2b23e3a5ecc54117b14bc615f9316a20f0dfc883518389f6460a889c63d222543062c590c0a567162c3dc40f7823a03da8c7c35b256541461b9918ea09b18f482647af808e41421b3c3850f5d0c8e1b38322a4bb162c978525b8b16171a801c0d92005023606c808ca407497492d410b80ae042a8e4c619240546c60f991b0a3130dfc8e4455d8aba46227c8c5ad1f214c8e11c9322a64316ec990410981660422958c36d256130b608f8c2c8d4f02bc35352e785b24b9a8ccc12d2331076e0f681daa243162489046f18b621bc28b8c0b322e11e3608b878c85e718dc179490f84f6243a992c1292329494e1b69252a51b02ec94651d38c3e474a921c5a1033d427e1b6909e84f30db413c4f69806a3da27c0c2f524863e02991c1fb05ea0a4a990c61f21211e4e15d8792a63f0b3481391a6a18343047c652f784864bda98ec58f14ad4c6e7d884b0a633196c33f479385d248543c9531785d604dc9218296a62b102433151878aaa156c8c3531386fe129a332c1ef0cc94b7619992dd066d4c460638096a61f185c28d530d8b42196221ec43d088a17e2297c6230a5d4c2e01d811b0d2d442e0df910b03814c2603380610461) (ReplayFast.packedGroup 6 0x18048785435891250ce30083f709ba43c43ad5431a7c22d8283fd28520fd50be2d6928aa7d710449f553fb81e64feaa16c755281950ae27985b107161de2136c4851b6609b4219542985da0c0aa13c2cd05a624e2a10c1f91d59507e92580948aaf0b0431882e70472155aa02cf490d394f1e1fe84e88d3b15942eb82928d071a0c34e42b3856e0acc11f82e2a6870bb448750a182aa338a136c533063e14520e5c26d0c7e072c33c4225807a00e4112501d9fd642c2803c5b90ef13dce1e28522839709b452481ca9e4307ec865934326e1292630382c10b16190c51ec7b70d1e149250fc045008e14c2459c5a7278d1496173830289170a2474d4417846a10ba1c3c2ed070d105630c90c6870f07343b24285826a07dc15b420f8b4e14ec29241cb841e09b40e5838705090eae858875f283d0e1e303838705ca0bb48e9841515a90e1e2c586070756105420b87b70d1e0e1a20bc64707f342c41fc44158b16169c29d923924661e6c345864707f30b4c47943aba6964dcc51e931f0a660fe43db868f283e0eaa1fcd0b1075729b45358a1f0b76187c296859f0c3242820e5c20f039609b4142c58b0c0e47943d887b70eaa1a3c91c828505da2922142d41f1461072e10781cb04da162c30386410f621edc3aa868f281a48e4314862b0a861514245828507f20e1a142c4810b1619043db868f0f661d9c370828505a60e1c17291d314da3ab4185856103120eac2e44387a83e5012142c4810b1619043db868f0f661d9c39284cb082a0b948e9890705a20c2c0c4838703261b441d5925d050a169434b86750c4222ca20ad41f11e50fe617291d317290eae1f584e8870f0fe405a85c90abe0e9a142c02f00520eaa0e5c26d0c0e28f42a285430a660bb49b985ad0b16132c32087b30f621eac3db87250dd21d9c39b86f90eaa1a3c2e4862b06060c2405c848b05a6072c4ad85bb0c3e14b40e382810bb20a120e5c0b90b5a162c31883ef050a17542ec8417082a10b414182810076072c790869104460e1c80e900703253c862b38201075200a479042858c0e10dc0c986d10d2e4c2c01e8284947b48c492d44ad9ee6064a21bc02b005e10da107ca3d04da181c2c586410f6e1a3c3d88755082618a4a06862b0a8614ec24584ad041e2924176941f06060b4c47b4a4994122a74a0e941e841f181c2c586410f621d54314853b0a66503492487b70d1e1cdc3d986e10826292448782d3280a507c18582e502a2053c8e9820f086e2b7c0d9831f2787167c28c4a49826a1edc34787b10df21ecc3b3858b099616b417685c9283e0c0c18480b905720b4c80193c3120e0a14334866b27bd1d461698948895b0e7c2c586410f6e1a3c3d58fc50f661d9c26584b1095a157c1c58a49073e162c26585c9121e0b4c185818d07f613243a8872ea67b2a4454a912b153929262c582ed0b920c0c18482d30da928f61368a3d0c0e162c32087b10eaa18a4a06862b0a6614ec240842b0c0e162c32087b70d1e2924a10822904f60b4c99e5405942e268c17d91d2a67b50140a8830a94931edc34787b30ece16b417685c9267a0c2251ec6070b1619043d58fc508264ee4258855f07161edc34787b10eaa181c26586291492503431585330a760b4c2408a3d24ba0c2c99ec3eb2679509629d925aa843181c2c586410f6e1a3ca108a29151e508e176941ea843181c2c586410f6e1a3c3d987672842507c17282ed23a62a72a10ca09146e28bc2d6912b0b920fbc515541f85a20c0a524c7b70d1e1ec43aa86070c52503431585330a8614ec2458a3d05a2497436a830a947b28f4520912b1491507617291d2a83704dc15f9414a8330bfc73053fb851249f69fd8d65026a4a0c0828103276e017493e5417a2aa05fa2cac4311c2514162ca8504a82b0b9c8755405a80a33c2a09c08b1a051c1e09b94070e0e0a5a6d9c6011b654da69b4922ea823152c082540f8e8e1bfc2588567052d503630093a2a20b104488246d98c021b62a05c5ab15dd50261909120990b32143145407826e4ee2a02c097229a025402e801900ea04049cf540380320402a00c16d03314ffe05c9002a6f71804130862b07ce1e6c18f937aa7fb03b40a553f980ca4fde0318552a7cf15842e351fb836a47da67cc5890a821712577c3ef0b8929362d585410b120c841f78a25a24247ec2e2426d84da33e416d8cf90512289433c826d149a1844577921727f2289a577ca3b15de449c5b64cf9944a19e4300826d0c2a293415c8cf905ce485c48582390c6e29c42098137266b43ac9f387010962158c3c84cf999f24d428adc08b19fa4eac7234cf9944a09b433c8615149a2534327915f04c6471c6ae8cf9253a436c9cf8df520aa056c6784cf996da1504745933503e6456a526c601261a33e411c82e7242e293448593f714e133e69868a3b165a4f845b6859d129a0b3c04593fd1c7a4eac67c53fda2be4a7404b823119d14fee6e492811ac94fe615d8e9aa7ef104c576c13715d94fd609b89f895db4f9c9dc4a2584da19dc9fa82dd05122bb411493f71c7a1e4c5124aed85ba28e457682c9045238f29fac60108564fd417393f927ed4fc62d686e90ece1d949f8922ea7f308e49ed93eea7ef485c50c53f594722a7c2d6937316de16ec30f92330a661504296852b16d6466c30c93a6a51716242a0928b0c19)) (q (ReplayFast.packedGroup 6 0x3b540ae81531aee04ac6f154578542098c6f1814f1aed5156a2882ef0ca618044c9827b0b6e4302a29c5a1289d51467fe94470b42194ca27c67f1225511e7fe89950c0230243ce82d30f6e1a3ca148adc9fb33cd4a0a4653a8763f6430a85a11ffa510c15c867f0ca5510ea1d932f85de50427ecc6011fb22d944a282d328853f66300932f0826176c7ec532f84720bac4c28bf9057e461e8c3932ea8871914a20c7ab1e3a3fb2a1dcffd16ce26542558bfaa2b710448ad45db8c02176a8add15b15db18dc37f8aeca86b19ec76f54338b6e3e32a18c7bd1f194e0e2db93828f3b0b4c322427d92622a2413e879ca83b0b243ce54118e9a3e3aa03c4091f0d48d638087bf246915762b2855ca7930b3c3ce53b3830a060403d80a6a70716d455952b38b6e0bc416992b2a6f7166416887b8a66b11e423b842506a149f60f18226a3030b0415e8a76a2b71e6ca0650f18a763e5a83fc0f31d7a49bc6bb4fd99fb2264a7fec65b1e8f06448d54a3d947a448a6f3c2fb0ce135fe153858495db1a743c745db8826155a2b1c6210459141e5229423155113de3009382895718042098fd8832306449cb427d859e0b2c510419183960e9c27b819104fa10d63008489086a0afc0c7825785ce095c3154435a42e240213ec1910912180413e818f0c561e9434784351896284221ac2ed061109f64a1827b12024da44c485bb0c3e18ac17693f10f41095e38987a4832304e40c886810b421a040c78489085609f412b825515d9095e11f8233082618d4300862b0f361d1c39a878f086a10cc2788563063e12ac25883e702ae095c63c427d831e122430a85db04fa0ae47a3427d88261804283827d0955312e167830a84fb104c300862b0f361cd421a843301e20c7c1398277225a466c14690db026604946258de71afe09f49b645db8c2a0b640c784890c0218ac2ed91808d0f1a3c18544ab953618ac17687a5044b1a3c18441918d02243c2d084ab03f2163c2d686850826122430082ed0c5648cc3d0879b0f4a150c2a286e90ece1d1c39a868f044a4ba4a1f8437061202c426881910d0e027488e44ab921e16b434284130912185430088f711f60b6411f82ed26e616fc28384ab120e2414299861f279113de0e584f7123a104c3008c851fb30afc09b863705ce08e499a47238e465052669d2fb27f9321690b890298cb058466944f7839613dc1d34af3a2be47123a2c2cf1465176e11f84130c6a1804315879b0e8e1cd421a80f102ae09dc86984b103d6466c14690db0ac604cc092878f1bce09f46bf44f78d021684215868126ba18545198659057213dc2428b4d0c422a6411482ed1ff913de300936916c6180431587a50d1e13d6a0e8302874f072c21584f70bb612241d384f50e8a0a44244842b125e0aec16d944289eb122421584f50e8b063c3a28c8515e51d160c7943489eb12244a1895507ee16348788783287e09ea1d3c3a70912104c300828909e90e9e244842b074e1d140c78c64990b03cc576926f20fe35c2632c28915db3adc6ff875ba07e04c403084a68e8b104c31a84890c022bb449343a78d0a104c244860107ee0e142c68745096a31940c784dd0eba1d6c3ac87250e6e1d1c1d3843502aa4ee2632c4130c6a18046328aed85122bb2632c92511b624b4a1d892895db320409d45db8856176c4ab8af501e62bb49378fd91ab92bb672394111ac9176e340842b0512176c4c28b0901e649f22edc2890c0218d42098c810bb6456c3008a431441176e1448c81120624c416491fb046a3a6c4c785db190a193432793a09487487411a82cb0dd644ea391d0c90c5513de0e5868115da13dc90b848902722404521818f286513de215935d09ee498415c859d26f63194391537b891224ec0c78f47a1e21c3c1854c65882612241fb937b1d623adc6328e4689ef50c490b944109ee29ac9f08a4289ef063c244860108263d1c9d984f69e8f0fdca038f4709b9510647c9447120950c6244860128625104167818f0c5646068c0830aa883251c9f0893aa86328a4a238a34a6bb0b64930935c95db1a04a18926105b2510448e921708261804522890305ce08e45765441964e5104519543188564d74a189217148a4f845395431a8622c9a9aec61505b24b9c11f865905f615cc9ae54439d9a41fc74d53f780fa0fa27fec60106063984388870f0cd64fc4a21413b827618aa48ed21714d11a161f984b7123a4eb227acc810c5d0a6e989837f27ed04ee90e879882731224209860105ce08e431790f10aca158c380874905361dec09c813b09e918be31b823922e618aa295c5bb0a5512ae31787a10f361e943b387470d1e171c2e583090ab2134425545078c0215042c4862f0f421e6c35287350a0e10d40d980f104ed13de90b8a4689eb104c30082e7047218ac3cd87990e6a4db437a8437086a13d427b8281050600f434281171ff951363b3875ca6d3169c29d9368a8971844a24c59d0a39511e24494458c0250242a08cb88e47122430093e10c562d643aa86110b3a1c8a3a2c7450f75510e3aa923916c551063408601286218442ce944123a64d8c5b154418cd219ac54c85ad26e648cc5b18533279150fe2d685c8a87b00dc01a851ca8770bec96854398c4211d2a1bd3e114e60b2458753ad896e40aa391c3f70b1a1c8c3c185c90b9a157c29993aca1e3) (ReplayFast.packedGroup 6 0x180421582390c6e1ae4317812b0d021224793813904ae1e6c160872320221274658878f08222f92391c62f0256095c35c93230deb0afc16089a08c5f1bd435c82e70c0208e43178525858250bc38685248c5f4c8c0e586010856300480890b317ca2ffc8bc848509e618ba37ac5db2646072c35c82390dea404485987230f361bfc36c902315011c8e300940d0c5214ec5f946f58956176c99189a10d732bb40958f270f361bfc811813904ae0afc4804257827208e41738f270f321bd4141879b0dfe1224300915b04ae1c8c1498119031e080c35c515b8c02456a576caed2646072c17386010472518c15c921727de29c4808915b1589518e32a86150512524c74e4aed88264c8c0e582e70c0208e4a3182b915da1c343cd83050c560624a4454638caa185490f53478c46518a991d32305ea3e3a991c7bd0dfe408c991934705ea4984a4c85ff120a43ac5355499a6464d1c93082f50f7e1ef437f90230eaa525c875924914d5525e9248904a92b19fc7a85493857e0aec4975323a64651ce1609472a6471ef437f902327b64c8c48450eb857e43aa06dc0db08aa046aa48c3110669523e5ed8f278c023c9aa46c5d51fcd429e1f985c89f5f0fac7e44a4b8b1a292a7a1c4bf1e851d0630b905b066214cc85384468237046c3a043f587ea0f32344c02d0d1206da197c617089e112c1978faea8ff186c223844b065a51faa45c44b089e126419a5489890213aaa43c6030c51521631b81fb0b1e1de2a41d121249a0c7c2408446a49b17fc92652358eaa48d25bcc3f307ee2de2a40c377089d41be8378662a80f51742629406a8ff03f4034547d863e113aa3dc747095d51e624884e6a8ef121c26a547588f2188c13c54738bfa461aa38c4b91fcd3f667c781371fb151be1e0817ea8db14ec3784f818b523e02a35c41f28d543ae09b90eaa68f0ae417a93470e171c2c181546b892248a2a34c5d50961519e09b93b4a8cb12240954f2f897e3cbaa31c34d08fd518625f945f87e61352991c2f521d64c8c09b8a6ea8bb16d42628662a8b707fc508518784720bd48c347878a761e1a136c60104d9516629d81cd1f21515e0fc8212a157188c855545585723d42512c54114494f7e2dd861f27bd514e08684a6a7d718049f554518ad646e41df83750815511e2bf857b0c7a158c31080ed2321510e11f827701be47fa617d26f185d50ee1a4831ca86f129c23d52d58db21e6c91c50ab8a2a4b54855543183f63e02a17c6ff0d16447c14942f38a760bcc8009032a847049408950c18b524302854c1ff215132e62a08cb92241503e16c8f6f0ae6244a9fdc1cd041d4f0629d8522a71f1df4204c40919b9446630a82d922314e0e2d48cdca6374bec0a553199e6a3e3a136c41104d942a62dc83830d21401e1c59006a08f44ac8549228a057411c81551818d0219ba880c58b0c8142460458cf6a0ff18842fc50319fee1b6a7a3c03700664e3a76fc6ff0d3a0a2a5ccc6810ce12d860fc91008ebf1d7ca114a498506041c23c412b8322196c095867f243d09f61a686230b7a4242095c12b0322196c13e869585b2185483f412b96c20b8c34a81910cb619ec0958b9914ee29244c94b9984fa2d8415c8695032218042cb8b9914260bbc8184b99a0ba1edc34782b90cb619ec17794231dbe3af4182945704f52d860c8865b0cf63b54329c65316c1292604587079a26141e04b805f00ba0a3475e419184fa04ac21581911e8e511c16c899527f62c4a20bd3c1056d0646383819117322c4c0958417149106463838b990a0e06447a88289286e3a72383cb990c2a1c1c83f51778c46444a83fc67f0ca91c1e3838b9897370b3476a4b99973219ec6048ed505a229e25ccc12b074e46aa5b0ca7705a6240a283cb6102562e74215850715ea064483f89568a0f04ac13e860105b2141a5b0c12b173a2d8457a8b9b03223d44554942f17312e6e57a8b9b059a122a5b0c12b173a1a54383c1910c2a195234ac12b0c02141e5cd8a4521621edc347850684fb50ec177827d0d2a50ec2d4812b164e28cc4a282b91f1a1f043709421153109f6a1d82ef04fa1a54a1d865b0cfe3d448f58b608d2b1a5415c943b22ee0bac90b8a691206104c09b8707281e1584a184695a8761a548bb82eb242e46047a88a7325e33e3c81a9408a3034c64a1d517785d604ac5c9841312ae291409b81fb21964bc4382855f263544f611c82e70c022bb4386830294932e7421592611d363014942832106763b124c7c79315511eee7d887ba84fb09f415c86010d2a2d9432287b70d1e50a454c469594922fe4255869484fb263c13e4ffd83de436a587c2d3057e2d924c7d18122ed1a564c989450bb6261213ec6811da904aea28812b1ffa180413e82b90d2a0bbc58782cb0cfe3d4499d898e961f3ff4095945104fa1a5417782b90c0219fc7a8933b161d322e20494348d2b2c4c20bc2cb132909f6a2885a10c7204ac14494430d2a18cc177913d04fa514c6458c891d4e105c14f87bf1f1a16942c283932705514e7fe867ea27b04ac1448ffd28a51a567fe8bfb08263ff40958b13046a0a2430089950d2a44f2a29c67f1d39514609582891ffa19ec75e465385a20b3c4c9412b8ca63ff4a29812a8a4f0cf40e68526a86b1314815412ba8a20bbc3298ffd085619eca2a94351d7a457c8e28e1b28ae)))) (q (q (q (ReplayFast.packedGroup 6 0x2dc459b8a9d05da1ca43b0865f031208943e24af7951a2d14594872305de3e343de868b245a082c5b74a8d84362dc2513c6ed09ad1d861fe87608e531ca45b7443586f60f82105cfed0b521804209842b0c661f043df87bd0f8a1a9439286e10df21d5421a87470d1e12042428489286a2d445b18b37144e2ca42c6838528122da42ce8611270a11dc08382ef0c520a0c29985d720ce0a2c18f8a37226a082c1814a278b4248249ec831f010e44845b4926105722a7451b878983f24dc23b0c4e909021d76209875d153910d630087370eaa10cc9268627063e10d45b4475d8c02446c32f8b690f7e1cdc3aa84330a4a189a394c58b16de1a4610d8b711292136e7f684d985a63e22184c68b0c8d086e3108a9d061219c410d867716de0f3e1768a2684371884184918b166e2d8c26c8b29080a16341c1862123162cdc1f98a9d0e4650fc3bf8b5b0e5218d425b8ed9194a0f3c10d869089b318848c58b3716c60fcc39184db0b122da44a48b5b031e12dc26c875d0eb21d9c3a385cb275a14cc82d8b4489b718848c58b3716c60fcc54e87230ec22d6c1c584b7287e1e043bf87890e8e1ca434693ad079e0f345a28099067a107c0c184db28711d8654e862116c6462c59b813507e62d6c1c584b7287e51ec3c047518cee4032386c7830f161d54347876086130b94391830916c61c343a88b6f144f17f41d58a368ea32ca42c686210cee2d6c7a9866d070a2cdc2b583ef241a2d149f08601264e12ac5b485330f02419c390921a8e1b1c8c3868b6f0cee433c8448aeb25162da2386c58b05ca1c343a886468e1b1edc347894905a60c0a184c2e5099646ac5138b290d020c24386879b0ec30c0c79382b924862d12184c5a10ec20c245a2841f0c26490c15c83030e1e1d54a418b69239213dc57543099e4e0c243d24a2785ca1c8c2c683f70b921e2c184c68f0dda0c22391c5ad15391bce25c90c5095d1bb60c789488dd7456466e469b86ee00dc02080bf0cc913de30186ef0eaa45fc9d0948689bb04a47ae433b8c020cec15c84dd09ee14cc31487a50d1e50a454644f789ba1a6c19d82891d76289c15c86ed0dd616743088515063e14ec58d84f70a2a0c7c49c842b15ee42ac379942d160d1bce045859b1e9913de30886f30256122427b841316191bce0e5900c8ddb06cc7c586eb8a822c5a26ec69b06760ae43008289046a1bac29986ed09ba45fc48581b3036a3e2c4cd46ed8de61e94793812b03963af2375c6010c521e6c376823509ba1bac64490b48dd7072c33f469b8c16487a19dc33b0c160a2474e869b059a0b2c4d0469b8676509c58e460b839619ea19dc33b12720a2474d82cf144d0cee3008235067604ac793879b0dda1374930899b09e242d226ec2cb22750cee11a84dd073e1804215828903963d4430582cb01e631ec63c913b1ac61bac8a79283020a040c940921d1d3237ec032805d0032371421681510676024c67d460b846a072c4c68f510c02266c27884130c6a1a6c352860b036a242a26ec28909ba1c8c57d812b27d6257a57dcf270f3608d457d50b5a6da263257dc4cb0c0226349b6867f19111c8e49c84dd8512447457b93eb0256063c2448f270f361e8c3a3868d09ba0fac58693ad0e6a2bec5838393216a2a343918b1aa7d7072c7cd511d85963a6a39ac4b5090a1e6c3d187470e6a1a3488e93eb029e135aa44c09526b6081c15a546380321b0e02e80fe800f001c361813ca8b710642608f86a4c704dc25b9262a4033ce41989200a1d7116422d84b30abe148a36cc5c50ece1c0a35cd3230d72516c36c82e7242a43aa36cd3230db1516e991921712151ae615f86b8a85f034c359511f8582447a22ac4550505407680e9022a7cb10642ab53db8bfa18ac3cd911f8dfe1a2c88f8fe8a7a70b3ca1053a782b64f4a979c2c127b5446e17891ea864702cc191409f8166027a085c04f0215105627c84148c17182c88d52d58c4219c2916c60720b93ede2718fb69eb33d64034804107c143be30490eea41f017c2a951ed883e12448355039a072385a800cf7720024fea7c1c1ff1f063dda8bcc1ff241d14ae30f852a8f231d243a787911fe2159414c517387d60ef2576c06515d9456e8cd93a6a27b06ac0eb50cf8c2a40327e6c72525e53db62ce943c99f301848674cb18b121504926922d14792bb602e840684af169c29d825694e31d6426a4a3d8b560fcc2e249978b4e1712391c53b27f642147bf45db8c7618842fc847f1eda049c088d1df0221149618f84358a66419a12bd1ed1efd06462789173249903d606980f48273064421a812b0272095c16093e489df07fc149443589de1c8c99181cb086a064451e852489df0b0415f9323039610d40c882390a4a13bc859899c8a4b18048598bff26e62b5a277c60125a912ae2c68fcc886b06441738601264608e421a8525180110d60c893230bb612ac4d04191832213bc21a812a8c5f16ac1f98cf889df08e417381912646072c4cb8a7122b618bc3008cb109de1bfc811945b052513be85986f70e1a1e6c14183050c56041c0c4848115da13ba658c2e704724fbc5624aed8c4211dc1b7933494e30afc15e8900932f4c8c0c886d9a42e29c20c8c601264608e425581390322072c39182b9057a1ae47a894970f364db436c84f12166265a391c41322791ae615e890a8c5f) (ReplayFast.packedGroup 6 0xe6c05183e89f0b163c9ac46498c6e190c3d987ab280a292214cc64905313dce27d84f90a9d1ee63dc8f8d0ba646127b4c137282919867d887c30cc13d36298852d062e4cb27a1c245040a0ada797d24b20ad3cae132827704e607ac86d4e378b7e38da76cc32b089d3a6633f92269c6f1a043394e1d8b623e126e2c64f21c6171a644c67f0cad31ee03a8024981b060403d81848deb1bd44a682d316e52d461ff9276968b099402c80350066015c9b2437383763da429883730a592bae30f85bb0a56456c29646158ece4ec2132c61504ca17ec30cc5890a82303230acb450c322d4457586150bba273409c89bd1bce2a7a63cc5bb16d12fc616093da94071a048d54619968a186238ed0b31405186e2788bf10efe2bba30cc61b0c2a2b0c13286190bf61c742c48c0c981f0afc8d98fe88bb317642594763868216c43b14c0da4624ec2577c5ab15dd2fc631b90a89733069c1044b5b8b22406485f4b5184ca2d445cc8b5a96a3099430a8aeb0b122e645a8878327622b9a5a8cb9916a12f6e2c183b8973315041324b71817e49f25b7c1cb1ea52da60e5866c96c74c5c92647638a6e1d8a5add0bf0f622d463aa85fb0c512d162fd82650a8242fc8bd87b0966f073471b4b29a6462d02577c54115dd2c6e05b8214962f15043914afb95f6137c2708e1c95f73c2c2718e1095d709942fd8ac095933f148564ac185de4cea55acfbf22b2493254ec2f1224929260ff9006946f0bac9a24a038a923c6a112c22520b91d7e11482ed1ccd1ca67b985c484cb1864132861b0bf61ca45608a5907f31d7c8584265946e1eac78e87b10eaa099439483f90c32292485b845109862a74501865f1591292651b87ab1e3a099430c8a48953b197c55a4a498cbe2b4a51bc7290bf64402501c5fb0bc6411a132c3f904ca280c0958a27839642ca1b9c37303da154a501c26507f2185426589998d0242ca3b0c5bd201d182e3ce82d3204d149e9dc8f792459099639486191336185453f82d70c16149c13282291c99149e1148e5c87f30fe439486190bf6149c2db876105e24dec482476187f2149c39485fb2565149e4cc861907f2303439485fb0ec21ecc3b88a03090212145f885b30bc617742938474940717ec30c8729133243dc3b049998cb618544cc89cd83961a024ccc3f90bba186439489990b6617ec8784999940204e46f3807087f318641fc812b13322b8c0e586190bba04e454d8de713752666394861915be0bbc2fd858b1f711d863ce899a87f30fe43b087b087f317ec39483f90c8925262c5853b24151e8e2c5820f1f861902394c6190c2a1ca45014739a1960af48d947298c3218543d18c0f0c362f6c39c85dd17320bec39447a38c32185430d8bdb0e7204ac570865f0f7e1d54a4747398c32185457086190c2a1ce46078999279229f23aec4c3262a1df239cc6150c32186c5ed85dd0cb6072c39c8b6b1bce280a39cc6150c32186c09c8bda8e5304e45b54723a3f23efa38ec54117b51c363d986ed8ece496a35fc13912851a461ef843386e20d4a1e7c0c9046108967ca943e80e327340388b5116b608945b885a919ba1f043b383cf16520d161c2935e844b08941a28b630cee422454e8b69146e16b42a085ff24650f3e1e7922f146d0f3e2198b450a6615041e7443396b608941a28b6308662ca40388b510d222dc433b900d1e2e17742608f53166d1a460388b51044a12143ae44838b524d7a219c07116a2104411284850c02120c219831f06422da42ce861120ce09b429987a10ece2a742c693b089071ce43d1860100e24e8c5a843678b36022c1b3434580e22d44243834516b612d482f8fc509050d165ad807116a20d145a28f270e6a25222adc4bd1f7d0d161a2855b166e2d6c0388b511f8a516a2adc4cb044a2ca4913867f068a1c64372807116a20e4c2df8b5b22ea0cf41ef83e907d62a7404c85ad05da088c386855b287d0d160388b51090e0d12246c2f126510d161128b29068a490c3cc84cb00e249347928b6915d6416c8c4920089071d5c51343cfa0b62da21a2c07116a22d1424187570dda01c45a884d7096a2d6a112c22516dd0c161768304849310642609076844b0f3c54e421b88323caa09ec38b0b6a4d7a038c13d16d2092430b807116c6124420f822504362dc45ad84c523da111c594831f1f7e16341f78fcd0f8109265ad8b45044a086c5b884c50e463e94a1a413d96b604f45b7859104362dc47d58224827b01c45b1813d0922107c309844704170c7c2ff91f0827b04f45b785910d2104f65a2821b16e2082c5ad407184362dc41248b6f044a12fc391865d0f7a1d1c5ad93ad168a114c20f807116521efc3aa86130f821a947d4874129062da2038c4bf0cba1ef43a3838b0f861a343e0872b07da4104a388f2f1e8612bc1e6841b083a123403883450e3a1afc0c7813c849309245b88723044a12fc32e87bd0d161ca2124c63f099608943108b990bfa0b945ad84b720f22d1420f82490e531dac51b42498f621eac37c87551f8a18ac7c384810bb22922112c72904362dc41128723146e2a742c786130cbe0be40fc87c123d61b843b38b690b8e167429985170366084415c819e844b08945ad41af8b0a06bc1244af786ea478a546c2350c1e1e3a112cb450e462bdc1128a8d16c60bbc7c687bf0ec31d5479342258436)) (q (ReplayFast.packedGroup 6 0x14de2f990870bc2112c2b6857d09f213f419a91b30779148601b85f309f213f40328063009e017409890870a420cd20cdc57d0aea02641f4857f0afa021401b85e70be617d42f684f90ada13ec27f84fd0bc2011c1b68f3120920cd41de83fd07fe14dc0cd810f1e8a3c7c82745378262042a191c099192a15d42be84fb07660c8c1f282788647027c1914521a8fe17cc2f0832d089604a496180fe864715f464a83b30aea02641f185210bce17cc6598c3b1e3e11d46228323073e326c64a84f909fa0cd41bc8cab09f213ec22b8bad175e14dc65a43239926325c64c86bb1e520c8a649cca302121ab43998323195530ee64a8cb30766030c27c84fd18760ddc19a839f188a326c65180b302121ab439992bb099640fa61dc5e10be613e427e844b06720e7c6558c451936328c1918f2902111aee059916e8a430ecc27d83c304f230ea1d9c4f909fa0dd41d9409f813232542ba857d09f614846268ca700ea4b7c1f282791876179c6538c7b0be613ec64a85750afa026403a92df07ca09e423f8037013e32cc64d845d1871027e2ba857d01320f942f3888b186232cc6518c390f1a278435d816d21821aac33a8c931662027c17b8ef8994f32542be85f309f215b427e85e11a8a421c19a844b077a327627092fe9877482465383c719392d6e3028b5a986f30ec61b845708b230d261bcc9908ba30da63dc04301ca31ea290ccb3192a313429091b3a366139465b45218afa02642ba84fb07ca09e49048f1f0be6179c27d827908ea037c01b84f90ada13fc27e8cab1936115c5d7888b1f3e020c19a806706f232d429081d318c548261e483cb192d11ee2f385f30086011c23d51f9825a0dec25251f189f213ec60151ed81ba3e7a8e8d403012146ce0949304a2b701048ad4c7b89fe13f40188c7aa30b00f40ee8692a2eb3cec7da516b8b8e3e5432241e389f613fc0f181d2a2b700cc27f84fd00f6037c01250e3a7ea23c277cd0e324ea3be46434c33986630f42908c34a2771ae44a65125878609e2650d12506d60da46505125a2d632ba1afc36106be32ba097c12f1ee94476099828d00ce129a87bc6b91691438e77c90e2a1e3098c14450e3a52a32d2862c26324dd43060a081431f3d42fe0f88f729fbf13e427d81f306f2153a113c05900aa089a1d9c3b306693c7e2208efe8a9b01842a64f0b8b4e1e5277fc377210d3be62a084f909f64e4a77ac0bd033138ee06184e3207d35162be85f309f215b427e85e106ea0ddc1de844b0671322e07291d08a9b017c2a648a199f221d61bd840a8943107c24884a090db04ac5eb486986f63c7a432c58b1f551b9e36e86e690c70bc473347158ad61c52430c12b1141217e1bc83128f9b12e4300946515921f3242ed4650c55207620f84a08f9f165c2fe853b0b264172293c5dd0bc641021f6c52707da21a402780470082014c3e784a30c26207442f83e109be1944429c56b259d2076293804f00a61f3c2518863009a011c02083c3103a489c203886509821dea40ec3ed10d2149c02780530f9e128c2d5861310c60134008848109c619dc43a84c71f3a2ad43e087bf10da1d9c3aa92611e4a214c40e80910fae163c81c826b1b891f3e29383ed10d21244430885d10be1f3c432485d8a4e0fb44348047008212041f08d4309be2174844944510d91f3e3e7887510e3322c3cb47cf808e010402880530cee42c403885510a763c6c6a283cb1dfd149e1f68869008e010424088710a4e350c42f87cf0922218443285fd08a221d4858894900e11f3e3e78041008e0fb443485271a86217c4318865098234fe7828d3f078e3be23e7c041008e0fb443485271a86217c71d87cf10c6130443247cf87da21a427080430082149c0238d4310be20040bf813510e2162c248886110ca17f4209838b0f9d38ee1f6886909be3c5a6a1c3fd07c1149e43883ed10d2011c020885d1a8621d471d885f07c2137c78b83ed10d20104023885f07c2138426f804310ca130c6a08daf1c36218c8be84910a4e218271dc85d009a014c1e183ef080e3bd471d8f0a9deb0fb443484e310024e1c17285fd2181350e6a188709c77011c0208d3b9a760f2c77a4d43a16201c42408a718bfa25223bdcf0b1dfa0f1c6a143ed89960fb4538887487db132c0278053094a21941f688710c72132c02680110082010c25c877b2082178c2f993fd100240fc0bf477b808e0114240862300e23f7c3df8ef91c761d54290862c87db2194023804107da21743bd84b9096e21d442f90b78b7e0e4c1f4477b87da2174023804109021dec42f83e107260fac1f484d50b7e16f43ab90b710e91dee240877b28bd29c60278053217e12923bdc38b008e010c3ac87570e8e3c747c3877b0f2e103c43188750c4211fa1f6c0470082120486283e110be12dc1f68a70a18b132c027805309020fac53884b50972218c43a90bf8c424adc8204a7194e21d1c3458fe70ba2417285bd24500e142d60278053094942c62dd861f143d42b61b8837b07bd42a62fe858b0b524c9a83cc035258d41de0fc8222a0430bbc810504785a216641788f8928654106021804708fd403e1fe83ba827f011c09f4fef84720b9c0e68e1d9fde38727f4c393064e50ea7e6c4b91f7d1ee62db87b89f87056c6804fb988324f427d4c4fb0c460d342de93470bf214c48ef92589f4b) (ReplayFast.packedGroup 6 0x99495e41098876110c2fc40cd825625ca062c533225601c2039c07304ca249406289470c220b7c4a586811735031613289250bf647ec47b407380e6099449285fb019a252c1668109128e185c49f91230f621d54314853300e603344a58109128e185c49f8265124a0b3416f80c5128218cc2fd85e30bba18ac240847924ae046c03884f30512358c21891231d2e1ec4289842f049a389a08dc93f225624f422889428213150485440cd80e6099449285fb0c26184449f8947249213c44a1879b0c66104c54640c580e618cc13289250bf603144a586130c2224fc4a38411090a13c409d40c580e6099431f82df124a0b3432d867905123a72039c265124a25342fd85dd00e6251c3088617129624fc8d387b10eaa48e463c807080e7099449285410b1201cc49f861312960b34323809f8f621d54a43407384ca1404215861d0bf61864128406d8afa15b41df406b861e0d0a024cc71009232540358f1f0afe0e7c77f842b013e047c60b80b5018a326c03680731889031664a806b0092305c2b68f1f0afe15f41de80cd073e13ec13c8c9307861a9c610406d813e32540358049182e02d41bb8f1f0afe42fc65a811f023a00ac066839f06c20314610806d0d3e461408d8c62818b32540358377009242fc65a8c17023e3bfc215809f006e01040f18c8b18c632b461c4073a3aa1a8c03740498092070c04f4049992a0ecc04f8c23260e32541d980cd00d63c7c2bf839f013e01cc6158c25018a306408486ad200a1ccc366819300920fec0cd83c71851042664a806b1e3e13ec084916f224a30a2062cc9500d63c7c039869b184d01ce64a80cd00d63bfc215809f006e031402080731f3e0ce606880f6818b32541d980cd00d63bfc215809f0672035464a806b018a00dc1bb8665260e310206ac0d501ed0ce604f811d192a01ac77f842b0086011c651833901a603da19ccc9500d63c7c2bf839f013e30d460d835d1839070e0e184d1196507461ae8fd2838732541d98ca2823f32540358f1f1861033664a806b1e3e027c9359307192a01ac78f88c7013d02fe05f92a880df0544969406b80d617cc2f08c9506720dd4843844b013e01bc0a8815f188a32447ad8c8280df074460b406ba4ea0ce40e884fb09fe01bc02f80cd03a601aa037c06f023713ec27f81d680df046c0e8806b982e317404f81d1189a0d6408f84f909fa325419c8375066a0e7c2f985e1210e112c01b84fb00520dac93c8f3106be311c349869f011e01b4035806f03863e7c06f8c3e83870104610411b86b2074427c84fb03c6070c021804708f61fd43f887e51866046c22d853906f2304a0e1c1e3192a0ce41ba908709f213f419a81d1006e070c60b837983c6027c1ac811f09f213f464a833906ea0cd41cf85f30bc2421c22584fb005202d41b592791e620d7c62386930d3e023c036806f1842456c622436b813e02d4014811f192a00dc290806b011e1a7c65a8c6306d646120e1c5f309f213fc0ec8c4f28fe070a1acc359192a3f7c63f43598be6178464a833906ea421c22584f909fa0cd41cf81d1182a027c05a87430d3e0d640148caf06f20d7c8b38c61091e46123a1c08f00da01bc60f915b1885123e60a84fb185a30dc13191d7191a315c106890686f3078c636435989f213f464a8375066a0e7c27d827919260f0c3538c1e867332ac04f8ca3192a13e427e856d03a215f41de833506da0d6419c842b0afe49c408f8c3b091e1d0c1bc80b9182e00a464d803f1fa6077c64191d718b10de664a84f909fa15b42be83bd066a0de465a4c3b992a13e427e856d03a215f41de833506da326c22b8cb283a3027c64a83b303a2308e05c8ca283a3314c65a9287192a17cc2f081d10896421c030809f20aa231e622814f186107466298c95076615d42be81d122b631ec934804708f60f8c4638c23023630ec44548c789f213ec2a0853b118d074664182891906027c13181d1188a054c64841d198a64a4464191d7192a0ecc629809f24e24a1c0e84521808647b20e8cc950766328404f803709fe13f46578521023e010c06e81d1004a01cc6114521813e325427d8c3d0a42400c2298f3098a732541bc92731ee5313605a8c1086bf0d7c64c836b193d311e01f803d18bd30de08f8c7e83a300e404f8c9509f6064c36686d3200a45bc1e1827903a23f4c0168c550212314a0e8c1d903a2313a60ec3c70da914866238ca9187a4ffc08dccaf2536327a04fcc95196e313460e809f0a4202f42f385f309f606640d0816f02d6132c27284e308f23cc461b811a994f4c8c4a0411b994215f427c856d09fa0f041de83390856046c29d9288823732bc62380d91879027e04f8c2081b3036408d4c1d992a027c6538fdf1839329e64a8ca706f213e427e83350afa15b41e083bc994f313405e8cb709ca499c0d04c9783e63daa649c3d704f128962c48a24987732a41e38c9e975b4c8c3eb40f5822e03d235dc5750afa0f922f6c117285d15fe2f984f909fa178419c833506ee112a191c0c325d5027e04f8c4c833702cc27d8279078602761fd809d0e5d027e04f8c950646066a29bc04f0341066e04c80370afa13e42b684fb09fa066c13c85210a6e014c1ac837506ee351482483bd01a2037419c842b2376132c61b8cab023630e229bc57d09f215b427e8335077a032c29b84e1207d))) (q (q (ReplayFast.packedGroup 6 0x26007800d001213c2018c3090f01009e37087b30c8d003e290800d8012003402c822700b60154299800f110a009c46485350a9e2342007c0550a66016c11380330386003c01a8037006220cc43b91a70b161ecc3b3943f07e621fc02b8881261e146c28c88790bba15ac5b440578a820152018c0550a66009c0188541104900c602a8533004e00c42a088428063070c2d68609006200dc92e83eb07750156143805500b208bc02d81c30012003c02b803505ee221441586df11923ce414788a9139a393217bc70d234d0a1e01981c30012212c41a86090b561e5440c422b9a5a399410e8e3080b7016c019822b106a16b400488990b2e070c0078035006e469c3d987670b92171c1fb85331122072c4439349261e224a02dc055006200dc02c805b045e1a4a02dc05500b208bc019805500b60e7c2038e7e8457015402d8033073e101c1f7805500b208ac1178e428457015c02c828e806700cc113c00f0012235442781c3234e1ecc3b3925b0a6600d401b822711964c3c19d4227801e213c00488d5234e1ecc3b393488067070c004805700aa016411780331096089c14382ed1c7e0bec3c9886e844f0024408803383860b3430491a70f621edc3aa868f006648e4181884705ca4f8a019c1c3234e1edc34787b30ece162c02c8057051e0b3402a822f078600240198031006e496ca1f83691c9a35647208ce706161a040ad83a3023a132c36a41c38012216c41782ed0bfa0eac40d419b883212c2005c2e50cdd0026004819b0c7e015c02a805900b64d042a9822f051e002c35385411c95002e004805900b6066c2a98055045e4d040058057051e4f142a2400b806200d47128cf5041a396a004c1c30336015c02a805b045609940d0800909fe129c43082270066002c17b842f107620841748739026a4e7a17bc05900b6154c3f685411bf1002e02c805b0aa6089c0c787ed0fbe15042448e848013070c02b80550456068411382d90016002443387d5031e052c17b454f839e4fb21afc5890c3508ae02c8057051e08ac0e1819b001a016c2a7864d0aa613fc25381cf27da0d7c7a38bd88a9f070c02b80550342089c02c828f1bd6016402b828f044e016c0cd85690a9e3b040198031006a00dc6ac8ce71c82387c0ad85030fd915a602c800d039e08ac0cd805b0b76187c2a9852c86bf00cc01b84491e8e20ec45288550dbe208217bc033006240a2115c00f038623043fc818f00ae01540d082271be9070e0cd82f7001e016402b805500b623343f681c31102154c018822b104a0d7c04588c50a7633d20e1c2f70336016402a87ed038600cc91390cf114a215c11580f31ab90bde02a8059045e0bda1b6c6350ad10d7e0e190b285ef070c0cd805900b6154c2a08e928387066c007805500b2016c33b88cb045e154c2a08e8a801f0bdc0cd81c3001e446c2bf836d104a50741af88568aff070c88d82f10afe1f1434787bd0dfe1f0437082f703361e4c42b9341104a0ae479087ec8aff197c0e1435f85b24d021acc58905e216dc7ed8f931f690d0e0aa8dc285ef003c415800f038616dc88d941d0cbe232442d87c104ca1d9c01a8037287a146c2c3934e8387070c17b800f109616a440c835905b20d0a1acc1c3103216a417b8265006600d47a08343a86220c217bc265006600d415c8f41264620c20e1c82f001e212c40c819b224e210a013c035006e4f0a007c00f0386009c2fd86070c0a1a8c4524027804e003c2d4883b1032181c177937a8387070c419800f0c3a20ea126c2f70d59003e88487ab1e3a003c126865f108109360e191090f563c747e6883e838717f4013d1010f563c7432f400f885600cc0188027001e00d401b805900b61b340e1857f089209341a18f390776154c1f583fd09be2bec1a78f1b1c5234546bc8eed023a3bf40ef80b5231d0d0e01980370892120436681c30afe09342d480350bfa0d6455a8533261e22020e1c6cd006600dc22481c30902093430b8ab506862202126c031006e0d7c807824c8d9b43b43d58f1d0d9a185c39946cd8d9a1eac78e86eb0e6715fc32f85a9107a0d1441f46eb8f661d9c2c585a904ca48ac42b46cd8d9a185c3d58f1d0f621d5432f860d10851b363d58f1d0afe1b3432f883e8d9b1eac78e85a9068a197c41e46ad83fe1ee2353c82b03362092351c035006e167c28e469f8582461a34dc5a90b8d1a4e73783a319ed19962d4922e8bdb00ec2f6461da88248b22cac5ff158115fe0198037083e124422645458a82215a29cc5a906890d6601980370892070c240887b0c4e1bac43e43438856196c02b8055006600c4013800f006a00dc02c805b1e7211241dd81c307d6137c1fe8553115e0d3c1ac8d1515f63c6c6bc8eed1dfa047405a8545231d093632d824d0685148611f8b448a270bbc1814501897e3cf227fc057006600dc02d844923ea113a1d9c3b3077d13c61709340891f121c658447b8bee113a228c5dd0bd2113a217c033006e10ba218cd57214236d2217ce090b2a355a1d9c39308150de66638d5302a2352a1b6c86b033621ba1b5c53b1efd0cee455833b168a1ae411f887286bf21ec261887c86b323342638892868722b4263888c849b093426184c11139093645c84c51111078ea328948838700cc01b84910891066e3088f6c827720242638804823f0db4a48411ba29e) (ReplayFast.packedGroup 6 0x1e7431485430c561be43de863308564b9c5118289046a44c463e80db0f1d1e762fe86030f3922263898a7f1f1e1efc3aa853b2152521c3ceca7d25ce288a389d1ab0e2629cc3ce889914f51e768e991ab0e2629cc33b8a7d0bfa162c44986430f563d24444888d14691c4e44a8a35142a1c4c51189af05f6474c8128a7a8e271c4c44a8a3505b228544d782fb23e6474c53d854903ae14ec1768b368e2729f450a8905031e0b4c2fe879d0f6e0bb4389489585ce3f2c53584b5096e298c5278895142a29ec0ff85ad01573ecc11c81c70df502a605580a90036017c0e748998cee29f42fe858b247e224e44c88931469226615c889914fa19dc42289ae91330b4c48248958a3e14ec448c5491121224e15f8904912308a4745488d9eee2852444c2fb135d221e33b92268c1f183c52148859e4a432489b4883848e0504158485d8c022172440c5ff22f521fe6aa815f199121f62c683f70b991dde2c7863503f216b42e487810e8e51a414543a18b5207ec17582bd1fee1fcc3bb877f07411bce1c286f290f7019486a487983da07cc13a48778b1a0fdc4cb48598b36172219bd48108950c5618a83368193032488b44d58b560fcc26a429783f6521438182968f77203425c87ba908b0bec8704829857e3dda406c4b921851fce0fd85a920624dc23e3c677241a1c9e2b5866c8dc70ba4371471f83fe0b042d6858b27e61c0c3d984ef0ba61912371c2c10c911b2e17486c385821b0a363cf3f25991b161be840c89ab1354a2685c48d87162c81386468c1303fc00f81be8ab7162c7c4855a8a130dd4203443787de08921d4c2e927dd059e0ca819700d1009e45e87f3004e0b3c4144027804e163c414402782ce009c30088a6804f059c2e88029005e10dc441838507521c7c3938fc50dc612c4a33813500e2009c3018858804f009c467802d05b208fc41482b503ee3cca21bc5fb004e233c2d09243086e17fc4614437805200bc01583311e72341c6b6826b26c2006c00f86c30121059e01388cf005200b4017802b02ce059436386c50d4a1c9439b8509226a230c4418437114e490c1988f391a0e35b46e9826b1eba017482a4437882610da0b3c027119e04d409b880d00e2059c44a860911a63ffc17d85eb108a0ac417682d91d49182609b8071004e233c014802d005e3fb43e087bf0d4a1c943778509226a45fc461888310b21844303c2d92619059e09b807102ce234c01388cf005200b401782ef280e517420987c10f7e229c39286ef226a45fc441885905b2490a0b3c13700e2203401388cf0f8e0bec422816728b622c43108867042f0bb47524167804e233c014802d005e00ac3a5874f0d4a1c943658509226a059c4618883031e18443a888be8427191c7bc945a804f084c44180271179084e41486070f66084c43b86448427162c30288c31052211410991ef042d181e370858b108a20a410bc029005a515a109c5ad0b16181c453934f20b5009e01380710b1600a4016802f070a0ea438f87270e4a3f1437187b30c8e417415c85d10c1212c442c8135047e0ad441481f70425009e01382c70fe5009e2c58029005a20a40fd8027042d21de16b87f290d307540eb806700460d42004c00910d121ce00490c0827f002409f432f80120cba437c0091eb121ae004917690cf002488c432980120ca2430c009267d216e00492f490af002497b48558012330a427c0092179212e00490ba908f00248c148438012444a420c00922c120fe004904a907b0024826483b8012412218dc00906351e160048784906b00247dd483380123e9a418c0091f7920be0048f9e905700247af402580120092034c00900d11d762db875c904b33c473c83a31cd5208672a8e53078e349240dc5f328fa0122350d4870d421e6240cc63b20fd1f3636092a08b2f132c3e642258b2e0892379c2ef0de50e9e32d83a68e1316b438441d1807e074208dc12d023520462c48aee8ec717fc3b147f98cb62da23f6c12b16511f7e31a8a488fab181c81541a3807a068a217c14f085d1ee62bc8f4c8f471804882479387262d423b2c65b144d1d862fe87a280d70d6c035403784ca00da019c37100651d0e2128fe88e730994869473384ca431a138c26504e109de132827684e70994139470d82d642ba384c58f24491a2631890ee8347068c34446eb8af2514236fd0871ec11b56311876087eb16ac1fa46cd84ca510a356c5ff19711a9e31a90068d47163c10846a18c064872349c5ff23ed18762ff9248811f00bc8c74005857a497a001c26523fd00061d180030d42023c00080050019074605c81d08c374f5416082d113490cee169833a8b8f16847b145879f7e40d4890457f809e011c02180530bba178c30994368ad3338c70783a31c11153e16c92608a8b116c69e45219b520f1c6d64519808e01047088d1f078e383227fc3fd20c20f8494c91b889e30b8417182a504eb099413a4109825a042408d442f8162035219dc2cd05a223d2184c1f90eca1b9c75642f78c7a08fc6fb428f80c2017c2a84287898e27c2037c0b500dd0a061b183691dc9089e2638ab483871d5437c9487050214cc9ef405b8846051202cc3f720be12d47e2875728ed015e00e8021029501561fb83ef166900de16c8f40806b0c5c96c403388da465c0108352801f181c8369388801b00bc1d183630e11)) (q (ReplayFast.packedGroup 6 0x4e025cdc54b17350d7e5a8835e9823304405b8c1286c70c7c02492b5214502360ec81d511a900ee1a984a88003000408c8d9a800300041b18ea8800302dc046800100763342046cdc71b26023467d4c139c8200046734c11823236225edc37b089e4ae41d94b9b8d823f942524b5196a23c1a5bcc3bb104a2aa44ed498f877620945548af5131e2c9a5b4d3ed24b23d5a5a8c4d11e292d161f083710d2d2cde0248c1118d231d42818c50940301ec1f242dd9c7e0b746f583011c790d762a0853b14010a061ae82808bc3178440d49cb9d42365c13f8e3488f7179423d435f93b6272c4dc89e506be27ea38bc57317b51af6077882e81733b1401dc0b90076046435e87168da720d42c240f9a33e03e2368ca7f01a91ad62a8854903da512234bc5bf07ca0f841cc835283a302e40c986d10da61a5c0e882808bdb00ec2f646af87963aaa069d19f01a61abc07b86b501721e34738845d1cf503e612780f884f34b4431091d304f12b0608e8ac084f309e423f40d59552357406a8dbc965318ec334829d0bf1229e453836306d239b2217caa9085d0c5e18b834e961b047c18891488bdb00fc01e8d84849f360c1278d9083bb353c6f28df903ba17b253eca7d1805045e08e81171af92c1e0998b0183ca0a32453ce7d06ca39a20f4c1e903de09ba2e6c11d01f21abc35a85cd016a12b22e6cccf19e633b422e88a6816f02dc05a80b919dd02de66d80b71be102be2e68d1b015e336a058c0b1160e2c024e9c3f707e6274a583c0b7016632f2580cce1015e3472058c0b5017202c46604afb8cf219a40c04aef9062113c07788ca8bdb37c46fc8d7b06d217b2560c1191a8d2aa674484d11cf12a8e22e929e951b070413a4a7fa2e245b46934a7d8a822de233dc8190cf529ee0bf8a23030529ce0f481ef04e9173605a80b1197d10be6fc8d5f1a5a10bc6e045cb86fe12922aac5cd0aaa172a535c58b0bfa45aa1d9c3b30819298e81786052031296613288791eae1542527c5e921620dcc4184a498a1a168a523c04100fa069c4184633954618cc5544a438aa242c40344a358032044a513c8190aea19d2511c63b022619a48ef4a1582664b224f8d1af03d609da256c11d095a03e24d7c1b11061265e84f834f06330c6422748b9818222e24a4c0c7081924ee09381128efb12f425a898c8e271df438946b7894a129c229842b0f1a1adc8cf49058c7619ee31c867a91ab38ac0ee8e4a91a743d401245978826165a37ec37902be1bf2468d157124a0af447a48cf82ae0564662437999ae0de2464c173229521667848d1307463baa2fbc77b07920f1469b4343868633da12fc13912c103d625c897c818b18dc0ff85ad26ae50fa02cc23f033e2514464894b1186092c2fb85f50bd608cc2f88859127616341fb8943070a01644a088cf0c3a251c2ce80c50f061e0437c872105060e9418f80f507ce097c13482291ab103162c684ab10fa22cc062893c919f0fdc2c687a10ece50fc4874859847e067c4a288c91296230c2fb85e50b42196415c83030e1e1d54793861d127e47244a3419f847e23244a588c30bd617940cf894d0ea219dc49d8f5311ee24f42d583ef10b21e0c3c587550d1e18741819455128d067e11f88c91296230c2f28f8f0f7e1d5430e89470b3a067c49f8601281a18a491c89410a6601c47c590ab04b64c320cfc19f119b0ae499748cb864e0092464c23f118617f41d588f6918f1d5430e48c58bfa0fe447b48c385ce4d0a3b0c1cd0ec123061f985ab07160f347f09100917f4c84104801d069d22f6195851a91730dd420648b1883241d4a2d47258a76493a292c58d0ece1c941d285250b8922be87f865e915b037c8a348ab8c6a0fdc1c285c90f021d1ca46828a8013010400441bf834e06fa454c5e50bee111a453c0d324f5229613290cc913b007c00c820886cf0fbc1b34899836200920e9c1ad03a5225687189d0912725fc261898490df4d344374757981a052a26bc75709ad22363a586e11d59222602281e700d121fe2d685ab0b4e2ada413c2af048e05123cec403080201a23c7c5710ad6010402383e88efb1df425c84bd16011df658484c316051c4e5898b0d096a2c1a297c4c3098a258a0b0c52f19be38040b08d548a5f14bc0ae887e8c670fbc559460f92ae0fbc4b345d18bd60aba281c20d0a06036a02ac055164e0fcc58f40f3858603ca016c02f005a00a4672436da57e4b0c0a540f383f6166c1b640db81b61e7453e40db94d6036c172871314fe1e3c51a860f144603cc15082651f1e1ef43a38135261a291c9dc8a59276a1df42e88a6305ee29ec9b98a148c1f241416580db05ca1c4ca088a7e81e72414535882714b2104c3898a7f0f3a29f43c78a350c66218c51180f30c1e30bc640486384ca08fc16c92e4904f1e7453e878f146a1c4c53f85a9120a1444511823f05b20ad42b9819e8a230b2c288479d8e2629fc50a865f0f7a1a2c8fe89048f1f1c4c9918a7e8a5f3f0c6b3442d8482070206dc71314fe0bbc9918a35085a036c33f8ea7281e0a22216c71314fe0bbc33c8ea7238e218c50a40db8e2629fc1778f8f0f7e1d549918a350f3a18a4299862b111229ec37c87bd0c66209c06d8a59281a298c311886714460a24810823518fa071c3c7852f085a494c74f40db89961c4c53f82ef1f1e1efc3aa9323146a) (ReplayFast.packedGroup 6 0xb600693970d8221d4132863b18b21a042d083bb077a0ddc1938397094a013c0938857186619a49d9400da72e0994121843b06c619dc01f800d0a6600b430f85bb18f2474c7ab822d05ca08cc047805922f24bcc14987030e021d9c3aa93b12445023e05a82291cad00b600683630cee4e5c121843b025a205c271849901f6110460a8265186a46c42a8802f0a923dec02881d903ce4dd42b88573063a00b49028271082a023c1348058811f023c05ac2bf05a60b3c51c408f816e10ac6fd818b104a39440478e52805b097417081b105f63034012400da72e090c21d8363025a205c33b84e30932099431d80b5001a098c133825922be471c01693b30cd22cdc2fc40b5893210ec132863b09f6187c9f68f570e66256c0d685a3117e0c5a006c00d272e090c1b1812d102e19dc2718499005a08a42568c37007a0b4c71e402d81f61104132863b26ea256c2b9866915f63dbc3ab400d86c619dc01f9397048610ec096881709c6132c07d844101e23054132842b0c760ae41358c7905c200b428d8c3505f630e414085a3270e30340c0882f026a13f4333839d061a391c8aa8b7103b217b4006927f1c3204640e880b525b5003675d803d0c8e1ed4364816302ca06340c58eb1001a3aa2256d27f1c950d8e12183630959256e22084f9188a4c3a256c12d0d82472c09f85cb0a564e5c2208c1504ca31643408b9b005646bc721894f14fa30da1b1cb9b272e0994121812d0b961104135851b04c61b0481f91cb027e14ac60a8e4b14fa2aa46fe4243a72e099460185e106c6090c61884ad04de07cc8d7426f84de09cc0ed847a895b138c60a8229016e30ec9cb86770996092c215895b160e07742568d5c92b708a461d8273033e09a69798e5684870d8c9cb91d3048646c4017826e84870d8c9cb9351048617ac4f84243a72e305460184e306c612048e993510bc2099431d8675045215ac2bd8f6f04d2090c227847b04ee07ac885801b255a256a121c63b234a457c121942318fd09a6132851720d210e41344363980619dc2718499272e099431d82e1047e0bec8e9938726a209848d88899142a199c228915f06c60a9c51a4a15980619dc17084e305f64d44116857b056628548af8c7e992332446fa489985f6145c45e857305662c1c0a08143113132b69308cac9807472c8d78c02995f073c8cd8c7c995b46bc2164cab89be47e2633c28918cd1ee60f087b89953427c1989094994349fc5a84c9f8776427c19890950d65326e4778bf111b932664688e3c992b274c73c4c039736391a554caa9180528d617d81830302029c0938a349927081c0534c9199e2056c6ae439d854e0e742c2456d8ada15f41dc4c8d982e30e2216c42d04e5232e19d8909059224da1b2c83311960d92619c81b1865234e8f9888311a510b6216826e9917383c765815f1a11320e6fa8e5702be33c24fdc2a105c1087610e8e2e93cb18ec07689fb19a51af62fa85f30d79055e0ab8db493b7215c1394339867235624e9c9d313b60fbc4f24c81825a46524f6c1cb13da2fc44e3436183a20d8496d4c7580ce31d263fc66b0b7e4eca63ec24104e9319653f865b18c931ee1bf855118eb018c2514c6583960352467c13326ce46ba37ed03d1a9a054466643798dfa0de44678c651a9113f663a8108807713f42be803a98f318ec27d861f1eae31d612e8c2e98db3cc42284c6982be3362631ce0319c605646da490d926624344929331126d317e2df8c5e98c323bc98f88da98bf478c2544c5d91be0fdc4744c5989c646f262bc4e3033931564a78e4298a701d402d4c519c864e7c4a74c4f81da0a8498d4c4d814e05fa623c1930d6531160968f71233a04224fdc2fb028927ce06f814a8ec727f44fd89f30ec62792621c6b306ba30de61b8e18988305fc60f835d15822d444744c3fa4861a0207bc0f71ab11b3e29d88ec8d6723b447588e50ec62382069cc3b01a6386205ac0b51a151ac62288674822f045c61a8549050200e4358927f14fe1acc6af46b18a9230fc0c9ce191da605746ba40f9a4fe045c6fc81930d9e1ac407c8d5e904f01d42bd866b251a4b240c28827028d30fe33a82e50c1600f261ec069258640dc116814a983720c460d40238046073a61dcc3b1ad6057c0ae8ccc9877355c9d38ce298730bec0c24c379da6057c6884b9f8a8214ec5cf4ac19c3237840a78d74862f426418b41179582045a4a7c60f07ee0fcc4a74c3586e20d52619d1a5077530c60938a22985f04b4838435f8cee1b0443a903f23123e2c60f835d06bd0cde09384a524aa0cda616c35d190d30ae1ae8e4a985346941dc43178c764fb429583170a51256e1dd939f104a256c4a989590ec6253a613c4ad1ae900c601885c881ab4e7c06a4c2589c637d2611d2c9030930861ae8eba983f0d7470c4c1d8b1217fc920924c9837185c76c802484ff364474a827f1c652c5629d854116293066309844e86cb0094418831c86c30d941b08ee2823b04746ac4c17824e4b22217c42f1be9292e7088d1d0796382a01fc58b0b1e292a01ec53b0a82302a01cc03f007a00e4690402f86fe3f42015d06706fe1ad2014c02b005e00a466540d39abe034c6c64c1589be1f320eec0b703b90a062a182811de60d6c77341198232367a08bc1171aa1276e4e989da982305fc1ae48a7914e30447214c13a35a))))) (q (q (q (q (ReplayFast.packedGroup 6 0x319c617400181f2137c24d800d0b7e000408980e901ce02b41dd9061087e3d5c01940ad98b2003407c84df0cee126c0008113004203a407380ad06f20344265842b0b7e034c2ee8265231608b414488d102f608a470180b101ed034e07c867718b2003426f849b0002044c01080e901ce02b41bc80430bc216fc53d8a231eae522c05082b108660cbc11483df0ae24a741398c98815b16fc17182e104ca0bec20b8f570b061a42000c0f90bc219dc26f8c59001a18ec0bf818115f6010405182fb04520b841bc800107760c9c8d288570231000662c80f90cee00340c082fb05c20de40bf804109361264050806903b208a405185e109be132c215863b0002099430b843f0512234448685a301a6380c72183dd1ab208240d380b9049d000607c867718b200340c082fb05c20de40bf82290082126c24c80a100d2028c57d85e109be132c2df863b000215c42d183df015a11ec22787af1062151c0dc930e815b02dc215863b0a1a10e48d2832b1e624ac442b81e516d20ce46f5400181f219dc62c800d03020bec170837902fe010424d8499014201a40ec822915f6178426f84cb085616fc31d80ad08f6113c89680d307ba291c13b828911a2380c0008e4281a70de4981909524fe034a056c2e106f208a42f080ad0233234472b40f998b200342df863b0d02184c07c812d102e12940c090ad0cd215c42be84fd0cb103e6340861318b200342df863b01f21f3492183930b42206c19b8bdb0b0a060421c829f0cd202a207cc6810c26003419b80f9022f0e4c2d083bc81f31a04309881b2396316400685bf0c7605fc0c080a30cd20bec07c837f2312154c930859d05b602b42278a4f0a3903e60068c5903020bec340861323962e6c2df80f90cb20de465692610ae223441ef8ded023e263a07cc00d18b2060417d86690d02184c40d91cb235e2e6c21585bf0c76193c16d80ad08f637ac13a919b11aa4e7c45340ad82fe010421c91a510b602a60bf804101461af42fc93010b0900fe82a8091003200fa006c00d00ef3d3c63a8231119e391a016c2e305c208fc8cd827480470e5c042400d801a0f04011812d102e00b4781807501be051461c814a805b008c0968443087600b47ab8817001a0f0471d817f23a618ec27d861f023230ba016c023025a205c00683c11c7605fc016848100ee0a0482d8c1f06ba1acc76981531bc101de0168023025a205c00683c1012e02548a693ab0d8200640bf867701fe09a40b2402d804604b421d88170882110c00683c1005a18ec2408c7900ee1c5c2b6828109fa416c2f58669056e061c62b8c1f18222d443b1867705c101de011843b088631e40968817088200341e08097012a4534360828f003201dc0bf867720e603fc170826b05664c3c6168b288047003401681dd0932090c0f4826f20aa017c056861f01520c5c894909527da008c96540ad84de077424d800d0486138c9649055015a017c98381e9099610ac140905b022e4cac8af81c101f20d740c9411783d20a0482d826f03ba126c006824309c6209c964905500be4c1c03a85e10cee0f04016842b0c7632340c2814b0cd2457c0ea80d101d603b446a91a50bf6045a137c1e90486077424c800d005a09bc30f80a9061a0c5c894909500be454c96543179e721ee47e4430d84de0774271800d005a10ac29592cb003a024482b80ad01aa37d2137c26f03d2090c0ee84e309020a0482d835d188d0a0601792e284df07742f084e3093600341e0802d085600fc53d8021003e006430b92cb0122415c990854d273e49fc2174269847e5222121c1dd0bc219dc006802d0c760b84171823f03d2090c4fd82a704d20ec435842698c7615ac2bc86671851090e0f481dd093219dc1718265132e0b8411f85e109c6126c00683c1090229ec121861f0b7614c484a919b1e71090e12188790aa1090e82d86b306ba2b020f4c1dd09c600341e0802d08564d6c9d58c25273e1b420eec00d005a1b04048801d25961b0404b8091072e006482a83c1207e00fc360903f23963f24894852b239644a48748c40807f24ec0bf402d89be4632006c02d007e077422883310c3e003424086b3005a00fc0068c5726a2471c64841dd805a003462b93970902077461d8c3f09be126464f41dd84ca18ec0ee84df0cee30cc11f82e083bb099431d86c10dd621d433a8c33023308fc17e402d823200340169397088210ec62b826509024d4413382591eae46c428d8c4283a3318c0e88d0302a2373a0e8c15318d1059630d8e56823300b421d939704ca31e4220826b04c6003408c84991c8e3dec28d8c2082c708a46384119805a10ec9cb826518f209ac006868105b20d7a054c5bb0c3e426413289970a5614c4137915f105500b6114802d272e00342dd861f2132305462b8265132e14ac84a85310a8e300c24d8a430152033a016c02d09364d44947800d18ae30549a891b1005a4e5c87484cb186a092c2158b07192207742e68d5c811f07441b08f06805b2e6c0068c1519290036006802d007f110465583ba805b003401f9099195200b426f83ba807f00349cb824b085630d401684cb0936137c24c84e30cee0eec1989303007e30ec93f808f238e02dc6138e18811f10b40f48e4a807f30d48ec82e1047e0bec15993870282050c9648365187200fc1308b07036100fe13a93991c8d) (ReplayFast.packedGroup 6 0x93e8cd81d7048209c210ec21d1c1d090e02281ad06c908766b7815b1a11081e06592a0840b47a42e441eb8b12163c06d40b18162036a0f4ce1b1a2605446f141e59e1236bc78b8efb1dd60f1455141dd8caa195c2ee872683b30dfc9ba85488233046477740ef9d1603bc67841bf8bee34ec3bd41b9837219c2000c001235506f617d8de7037319cc2f5912e83572f041c58bfe833f162c0b2d2ef0c8904661e58d3881ef407c8ae40ef9cae388c2818e6a81d706fc2c24073992201ca071c0e319d637bc0ad8d5881c70154174863281c3376468c83c71ba9035697988f705a2252a068c1ab039d02fe8ab82cf143902de1bd840c815b1bf421840779bae35bc0a78e0e80e720944ab403b9a520874730402f85660b82016cd61029e370a010c58307bd003612d90a4800300b4096802101a20034010802d025a3d3c00081050202099400c80e301c23d5c0528b44804300b4655800d005a000462b843b088618ec24080ad00ee126433b80210cd202dc2fa8c2f09fa034c0e8823f1935008601680ad00ee19dc24c800d0886110409680010b7e474c33a803b00e605942a4907d005e0b849ba92050ae203fc1ef8021086501ce00680770932474c01d8001045201ca056c00d0876110c09680010b7e037c7ae8147206e4cac7d18145047e20d403d8f5708660f8a03bc02d0882000400680d317362de4016812d094a1a0400085cb213211048338c57183d016e2d38070805b0004016814700b6137c24e805b09be00b400685bf0c76178403b87cd0726490c2d08d7e80ef03dc02dc02d0002051c02d8f4f000200b4841800d00b63d3c000802d015a1a04271903b168a464c8e9861f05ca01dc150826501dd01de2df908307ca15c42be839b13c9016e000802d001a17840a3932b023201ec02d80d50cd202fc03b87332106185c144805f039e44a49f68c2a81ab00b4006800101aa046403d814501d6016c2df81471f4619dc24c91d30cea10cc2ee906107be522c2b88583055e0b8c52c8517032708a409fc2611c8d046600685bf005a000406a8147206e4cac2f0867701a6315c1f28b450636474c30f82e513f61ccc077cc3b18c1035634086c10c2601dc30f8669027d02de31d85f91eae00ea03bc5bf0c761784076932b206e00fe0a28835140100b603b802d09be00fa016c02d00ee035405680010cb612044f6402d80ee3d3c06a8c750462138c0568001001a16fc31d802d06fe31ec7b981650aa6187c05b93cd253200ca05bc2e50b7e18ec05b9143014a1ea400e80190a1610a4594841501dd02de32d80d30396319447189d5205a269a016d1af005a16fc08c80a50cd2007400d807f039e42b48d083de805b2d149f6802d016d035603b803e816f47740e74077800200342df863b00ee19dc30986c1016e0dec3e684a50726490c2d0804f024e17842c290b9077e0c9c06a8193216e10cc17e91d2832717843d440d58546081c1028aee816f01dc33b91cb001a46bc0698b9b0002315c05b842b01aa37aa09fcb450b7e19d42f391d30c76114479883df0ae21ea208cc6750bce18ec08c841680ef08a400090e9090200340008c570d02137c03b80d305c20de464d4077801a1a0426f80d30bc2000462b85bf00ee41841dd91d91e6210fc21c84170c3e1ccc59482e501df0de46304077801a1a042f084df0932000462b807702ca04fc2f185e504ca185c07782e30a924c0c8ee82b50696081c430413f8cd216fc26f80d30bc2126431d813f0082067c171829d032621e48d7419f8bc24774425844f0bf2292415482470da5064e33485bf0c760b8c14e8b29053e21e413a84230aa2154c1b9850f108d04fe2f0849b093216fc31d80cf07c20f945a2813f111241e402385710b060e641cd8547161a522c23d89ae82cb16fc31d91d3082e2d1414781198ae61ea203bc00d0d02137c00085e100e7391c2df863b22be2c1c9f68b450f5202942b8801d0d2100fe0568680800301dc0398cab00e6137c1bd800d007e00042df863b0bc204643e684a523960e4c92185a1009e04cc1df858525f60c9c19882a705b6052c42b801f1519046603980f789be1a02039c00d0002316460b8073025a037c7ae80f9181a03dc973814a81f316fc0bc82fb07ca0e6c0a540f7801a000460b803f0b7e3164039812d0882110c1dd8681093203dc02380df0cea061460685eb0142052c114813f26a207ac7ad8c9711322094641827b12ba4d2c4ac40f79eba037c2df8fa507c20f7c0a581790b063dbc11480e99eb6391a039c001001a01cc1c980e880e7003400080e900e619dc60140e98b7e0f7c1f2817923a631b433a4073801a00042f08681093612642df8c59007e305c09a863b090215c41cc80e907b610cc0c28c390c3e0b944fd8cd31876099430b8073110a2432074c3990b0615c42df934d07c201040bc80690cea17742f585e929164a7407481bd04e903a611482e3055e0b72000c001001a00fe1e080d3193a031c01f40d3878216fc1f2903b07360252068c37b09be127a05cc22918e2046a058c535120d02b633b849c8003000403b4033877647641c983770dbe0c441ef400198b2003431d80f90996126424d84df0cee00042208443102e05fc0c08afb0082028405182fb00d208a417081d903a200cc07d882f021209640cf8e4325e6380c05c8da48067)) (q (ReplayFast.packedGroup 6 0xa22014d11d001b3af43408029001a18e4326802b0cfe188405b864d0c9e18e41e085e10cfe188420f844f234a41048d481830cd60bec92582db283e0c9c42b402b805246a4006802b00da048405d817e80570214326864f0c7200a48d4800d0cfe18840159143251a0e4c2548fff0b7e11b423380a8805719fc006802923520214326817f021a11b498984a70a564e7c0338377005602340ea8039015e38640478b510fd102be9cf927e811f4e7c53f808f1c31021601491a9001a0dec8e68949015e0deca298029001a51ba036c12d23a100a6014806d010a10ac2218441019e216465d8cb709fa11ac23781e4819f1a0431c844301da02de63884fc810b3a343408e8d005203b46388639023501b6014800d06f601b497c80b7080a0134060817f08de0374236883b0242110c27e80738aee16041f4406d8052021422080730d0210ac1cf845300da038c1eb83c31cde4a7c73a406d810a0034014807308823274036841f02fe11bc1239256810b00a41bd92fc80e70dec31c92fd08861104913806d01da13f2014cebd005200342298073010a0f0c067903f017a4d34236807481cf4c8c47b40cf810a00340148073019e107c072867f120a1a04310918b0b7e3ffc32780e702f60f6c05440cf87c211b40bf4085801a00a403985e1083e033c08e903f01ca19fc340805f009a02f440c86210c9e05c40c391d30cea043c147857b0af20a7c042894f02ea49fc75a41759e5a06a460d417180520474067800d00e6124c24a8171277a253c098cd6f0d6e36aa08ec0cf001a00a403980ad129e39e2067c00d005201cc2f0841f077647648dc843f064e033c81f867f026201342b1881900460472067c029001a01cc1dd8327087e107c18d91d90bc2033c098c041237219fc34086210cea0bec40c864f077a0e5c08ec85705b5033e2498495083e060c01180cf0cfe18840bf82fb10324104236810f10ae090c9608069260607d2039c5e10926107c039811d040e103402f804d018205fc0c1846d021e039433f8681089e18ec17d8c5f1032193c42d92b525823ea4796411d87fe40fc057c0af07ae19fc073c621231605ec95240af82fe11b485b867e80e70fac2f08493083e0ae403980e3081646b420280ad0306013418d82e50aa6039433f8681089e206431d862102fe19ac32783ad0466039c2368585035e14ac0fb805910fe49fc0f586d9052500a6746875b005101ce1bd80338196102a014c00d006606042378029069202b40718c51063a46e433a40338d020394014817b00820034056864f015e028c05086bd0cfe1884335822d023a00cc16d813100e605d414d81d907ce0dcc13e4175a25614546508df482630ddc189411d8c7201041bd83d707b204c4253847f00c6109441f80d126fa069c8838f8a815f18e40bd8041015a038c33f866b19f2313400d801900fa01fc9b78585129e328a014c00d015a02bc07286810c72193c0bf82a3021a11bc234846d021e20ec2fc867f19f205d4253931310ea019c1bb909903a600a428a82dd011a00e493f808f823a2d44047400d801a3af20bac10d08da10d4253413186f610342d083b281f31fb4436407599e2362c6ae80751a5101ee6898d771a8236bc03ac6c70f190036006816b02f205d403d8075092619fc31d86212316474c33a928d254a038c053857523720d4402f805703aa0a940848c91129e272a071c0c110e901d6006807b02f219fc310918b19f2029a006c00d02da04c40728075264a3d7420f825d0cfe18845134075801a03940b6816900ea107c22782790cfd01d63ad800d801a04b47ae8c8104ca097420f8075025a3d7464089fb092609948cc833909f61ad462480e3196a063c8f840e389f213ec93f8c8680eb0cac513867e801b003403a85e10672405c1f080e500ea178419c832b083e113c07191a30cf64692071c075083e178419c832b065e0034067867f0cea1bac07c80e3043903e64a788c31dad01d603a80ed8c4219fa03ac07501ca003448281770d7603b407c867e82ef01d44828177054219fc340866b0c9e015c62784fb0be611fc1b8835080eb003480b832b07c201d2195c46f030901d603a80e58c9a1a0203ac00d030a010c08680e508d20cac253814b06ee01d41dd8c9118a9003600685e106720cdc1a4d2d10cfd0ce633f86810c761884335864d0c9e313a19bd1ad001a107c202831b22520dec8e6867f23a63244461927f1cc90cbe31e9114801b0dec00688a0865718f4195400d894e33e433f868100c621ec326864f216e0d242339051001a4e6c1d9400da10e4b74006881886570a9443985f8863b392418e832b12de12e44b2432b896e12fc4c6431d932a259c262898480674f5c8dc856f0065091e39982e0835f17c412381ae8637185c8f343179e0a343c1d18ee886232eb43fd430d8d7228ea099c6130266167494e828c85fb0bf42978965098e25f217ec983131a13044b742dd877615a45cf8e18856b3e3c7c9869a85672e745c984c317110abe1e0825a855349440bf42a3808605fc3e44247864e469412282470546008c01240f581ea26543be898281eb224c3be80f4853f138c7db91a91b7a4dac6ae429d9da2377c0a98e1682af0a740ab8d5702a635320abc29d02ba055a14ecd691c06053c6e7426f9bbe35cc0a78e1684b7343c6ef81511c2d) (ReplayFast.packedGroup 6 0xb9407c82d50e8a0c0a16aca990c3e16ec38893f1146503e615f921501f10ace90b8a12850b0afc110c239075103e67b480f8838708d40e141b787422cd207ac0b3036e0bec1598221180e0b5411f8a770b1e38dc2d384f317f218d45f58bbd071651b43b6874705160a1407a42d58a7613cc5fc863517d610643508b1084430acc05981b705f638dc2c585fd0ca60882159c0b3036e0bec8c040e38b3e038a14cc1cd05da38720dbc0b3036e2d945878adb2002266460342218c861ecc3b887b1247608820dbc0b3161e17f40db8a990b16190c3d98771133209569fd8070836f17f42c586430f563f147a48239036d08862c585fd07962fa41248bba81eb03d412a41b781f204dc7bb8299158e159c0cd40f99eee2b4207ac37517d502ce07c81b7016626542d48221123603d432e87c112061ba43b3858f0b920bc483b8099019a0fac16c9243114a1c5430742218166265410ec2a5120506de16f80b3816606dc10e8e9910d906de10e839f01662fb41598bfb14f22b740fc824b18120b5c2cc85ad2272084c01887b30dc21ba43b3821522062c6c0b8836907f61cc439786d7200a4b341108541036d0ace0598c0914f2166410e8bed16262fec20c908d0f563f14a2d8bbf0566159434442b38726302453c8599211a1ecc37082d726e241148818087180a06cc2cf8f3917ae0efc18f82d4843b02cc07c831314f2087416782b30cfe08741448e4d275633fa159c23f05b2522415943138166087433e8706856708a4674425597d62fe47dc8bbc8437108486c40e38662185c9b040b381f2095407182d904ca086c33f901a813b02cc04e421b81f2038c12a82d9045209a418982cf19d2022c1598e5881c7086c2d483dd01c61c4c5108b090cba0b3c3e0938f26be1b842b3937102a2123454440e38b520f6c66e87bf0dde4ccc0718a5687bb16a412a83dd0e262c2432e84190f7a1d1c7f38e9915e90f7612a8e9926660c4a1edd33314d10dc61718ed484ab194c997421b96064ccc53040f9843603e2123d3d30dce2d8210dc24704362d9c12a85a90cba1ef43a38e9906e1091e991824687b318dc3c843cb97c22fdca368bb2876704dc7dc43ad8832519a1d1cf3528350e867bb8ab28437086c123439da05e190c2cc80da86f314ec53543778e9e3fc4a0d437597f213045de437385da2a6219cc3391da9086e9918b4d16ca086c5ab42df932a25fc4c9821b1309055e16f815686e32d345938ff516ad0a5617582950cc505760ae8ed486cb308c0c143638b163e2218cc4331e620c621b0c48709122dea180ce61060237d20a6c739029a276a1afc44906ea437a1aed25102ad0d2e7b28f668693031c98890b9075d0d0e2f484468673386c0af8d1282bb386c0ae8d76866f162c2c78908865f031c8c9406180c2483a195c53b00e10c76244848715750c4e5348a610a72291216ec5a9081212ca152d33312610a7e08f8af6853716a49c740d59392275c08e89a8816b02d406a428f9d9a380c2678ed085030a1c14084cf09a23c02143ce131c2e133470742819e0a134c78642799c363c442678f1684ab480c5b3424f89a23b7203cc3c1012a4c4403c83e4848f1ae45b3423785e23cec32f421d973a022c53c4207a64625120fac97b03c704e44a641d985d608dc91a8f24835f1ae45b941a98082011c1f0413385f64b52098c185054205fa096c18f12a1046e17484ee822340045e040e5a32a060203bcd411df63c241e3807a8063162c018400d8452003203ac3431ac100ae0958b7e80530f0482a8186801b3a34014800d09f613e42a4835d196900a60068075025a19fc08d8111083e188431d819d01ca1a0427e802b0c9e02b403b802901a6274a014c63b05020c6c2dd912900be00a2088c11b092a107c33f86210c7604b41bf800d00ea039427e813311c204449a3828118ba04c2099c8e911ce0fcc25b8f04823719fc096837f001a01d49898063009e15442dd863b0c42046c67c819d01ca1a043278133005202b499592fb035104ce47388e911c60e9c342910f11c104b633f86210c7604cc20f800d033a01d407284fd00564e7c474812d11c244ac0d7412d91d204b447341d391e24c8c46e4133801a067403a867f0c76188408d813325a216fc89580e50d02193c627939f11d206be3678b511be904ce00680750cfe18ec310811b19f2067407286810c9e04cc8e981af192241549cf41af91d2238436783f31e0d04ce31d819d0cd6313c9cf88e711d22384096c4b71d1101d6096800d00ea06bc20f867f01ca18ec31084fd02660d342ed41af86f60a3c140840c826746b4202831b225104b60068075083e0674240867f01ca1a0431d8621103200ac27e847b025a0c7c0d7912b0d9e1ab447581331d7506be1f5840511c2416c2d58a2511d504b6227926d015901d61bd84a719f22284096887b024e0f0c00684530cfe1a0431d85bf0b4200a43d48074835320fc01541a78bfa3e5a0c8d0e5049d05ee31a942a82ef164453141758cb62dba0b8c58f276104762c683a0821f162c51e40ed898a0a1a071c2cb227d033e31087f881770b0451b40b78c2e22f2057c5ad27e502a63088dc4811f1064875408da01a101a042c5ff032101b630081e28073169c3e7402b865e051a014d24b0121003600690f1001a00a420f85e11d1a039433f881904aa))) (q (q (ReplayFast.packedGroup 6 0x55c0b0822704da0a549e78a94852b0d042608485116109b633b90b300e24f3c5484227967a2cbc189946c82c342cc0388b3316963bdc59f41578cee184c3e392270bd209b209ec13d013600d40ab8b3b16aa2d242088b5f09823e1c3a487370eaa1e8c18f84851b664934299906716d9055e04d813d02ae058459888711679058620c84c30b5233743de87471f0e16a466e87bf0eaa50345974157813600d409e816116962ccc2d08f9d0f7e1cdc3aa8b3f090a089c0ab8b5882c300d404d813d0b522ccc14a8b3d16460e0c5268b4f02c21f047f642958b523e743e087bf0d4a1d5414a8383167e50240b08b58852b5034590413d806a026c14a8299071616ac154813d16aa130420c82f3147648bc847878085e714cc2a0905b16d904f62d5809b098a19743e08767027a0bcc3328a2e85e714cc2a0905b169d0aa61c585ab05522cb45aa83ef28b61d2c3b3852510222db2154c38b0b56131432e87c126be1d9c1c585ab16460fbc4088525169d0a6614a85ab16be2d2c1ee87c105322c94466924285331d9c255429596762cc42d48b3307ba130c20c87bd0f8a1d1c3478fe7163e490c15c8512813700d405986b9052a19dc859829902720aa409b809b242e296a04dc2f3157620e404d42a9957a2f147f78bcc853319dc8598139155a2e941bb8baa852b19dc30987c7244e17a4000826d888e0f8c27542238a8230720d7c5b5035d084e8429238835f04dc1c584c50529059e90c85c9010e0e048b9416187de14920a4c2bf05d605220abc61104d902762e78298806b02cc10983d9006a027454f8157168e18043b2937300e1055e5a9815716ba2cac54f8161065614cc54f82ed27da28e405a81c7061105862c685ad08320bb49d893270f061e042e986f90eaa1d1c141862d08b23f9a04ec3d9006a2dcc0598213153e059c01a80b304260f645a98161035e01c41cf82f10b6e0f0c32f87c10dd21d9c5ae875d26be159c2ac8223276250fc29e809c835f0bc45a385b70b7a418419e8b5d0986198c3df873d2115059e54f8b7305e22d4c0b08b470b6e2cac5ae84c320dd05865a98b5d0832130c0b08071153a1ef43a38fe71656418c1ac8b6a82c32d7426184190b7a0bc454e87bf0f7a1cf43a38fe716560ff49e69061067a117c24084e902e63b7201ac0b3035e0f6401a82bf085204e4217403587b2084c0d780b305ce059c15f800102c200d427282e11da900d62df803502e605ac8c585dd0bd2111c79883df1d86160c01740358b7e0f9438a83e10d2e00d4798930920d200f41708e5a82c306bc10980b302ae0b9c0008167057e0d1c20184010552028c8a182e102c205e40e842a98b7e1e9c04982a900ae4ab40a580df06bd0d1e0d78431016505867008d0102c205444f98dcc82cf0afc85990b123a60d740cb84e502e60f841a3816707ae0b8472b43d7a4fa07c49f6435d82ae42c4218835d07ae450c29583fb05c2320a1aec2e1086a0d740bf4435865e10ce1148c8288630004274442f958640045ef44298eca10961108ac285530aa4056440980ae05fa1fdc54b10a906be1ec9323035d0fd62c6853b05690f661ec83f505a617f432287b10f6e1d54347923909ea01c20abc5bf0c760ff49f4879320c206a405192e1063e0c9c79880490c3e474c0b9817909d24694220885702ad0fd616382030bfa19143d58f490442506c56243f18bfa189a1ecc3a30d721bd489c87b70d1e50a455043a38b16136a14ac2bf0cc2176414a42998baa175c1ec84b084ab1c0c08d42138746084c12a8b5316720a6454f43d1868251b43b687730e8e1cb439f84b307a2119409a8099020e061a189c76d0e8e516a14cc3f100e20c4c14c43f185da0fc405a830287e3187c2dd82ed0e224fc451c4377826e0bca12ac255050a2b3212ac28515ae0ddc55c42138746084c1f88b310bfa44043d987710ece2a541fa90b304a90fd632d89cd24b64d2459e84ab0a662d3c82d8b2287e30b1c1f883cd07ea05ec56543f58b16191c3d987670bfa0ba432488b317c50fc62c585bb0c3e0dcc562941b1fd6435a1e6c87f06f22eba109c2030b160b4c1e68213152e191c1f3c2ed204d0f3654883b38bfa0bb430542038bfa447c5f8855704720b9c37b845482f717f491e864481370d042d884f3083213041c583b30e961d2439587710e7a0f441e683f50de2117c23285c307e214fc98587df02f61aa4101809a87c7139c0cb850887b73b2476384591b410e8e1ed83a316aa2f9c5fa83a1858e0e847a4941a87470f8c5f28ffb176216d45a982f50746198a1f1c58b26462d2c7d58b3087b70f6c1f18bc316e630041bbc37707650f8e37a86b91676162c1098b5e87b70f6c9918b39098e3efc3de874728b62d721edc3db0b1616a426c83dd99ba3e7459943db85d60b1c1b1c3631f1d0ece26083b287973e3c3de868b23f90ea63aa860c87431eac89c40b38166023c642894505f6474c4c889030b4e14ec91787830ede40cc48d437385d21c7a07cc609089103d61769458811f02cc07a808f05f603e216fc38b09e64e7207cd2e7272d023e16f80f9011e01c429d837315320dd687e83138ba64dca047c0f9062614ec48e813704720b9ca0d87030e021c143b886f90eaa3ec4141808f0c590c4e90b8a7485bf2d3490b8a6085ab13041c584b3202a51b207cc0b323a6) (ReplayFast.packedGroup 6 0xada1abc8d3028600921a5d2210c550d1e2d093d8846f132411b8752801f0e2c007433f8662185c226432b85aa4372189c2ef05da0c2e35c8aa085e711dc023884085bf4c8c59f42dd87764ea41e093cc85ab17742f18478859716849ad411982320f141e48d3482073f1c08142a98676402214ac4b71181042e0958abe820b14ec2a08ade82070414081914f021502fe15f80be83db3b3c22d8da6838b06f401a40eb838a07b42cf80ea848f0ec422442378d564b3211ac04d0a6d05560aa8d7082e316cc0b8421590f64c12107cac909ad077e29d91011f2a043a0e4c533067a14ac0384027816600d401382fb0cee4b120d1c45708ba368a0afc41905b903a60748c90812b0254a31809682b70a249db40e380360064071810282a337d46de815119e1054e6b28dff02b633f20a7cdb102a6057c66a407594222a1c8938ad2809705bc1f2403da3d6036a013c035016600f4016865b05f64b148e9814f0452009c0e5804b15ae2b345728ac31432106429d85a726c648bc2ff87830f022b843b787550e8e418c291862d1556115c7f3404b809601d417681cd1c7e4394716418d8a76035e176837480eb18d41258bf3150200042d682cf0b1e07e417694291c7e393c6358e5f1cc61c44387826121ca098c22c87790df21d547108e2d1ab60a0c1c8838f0c3a035c0d1404b97fe03d45374027806a00f401685bf05f6474c1e182d300ea0ecc0bd82d3142e009c4248acb0b321dac02587b30f6e04d4370868f082e0c2c0fb8fce80eb01d456a8215142101d61698075055229b20a7c02d006a0a240a7818d05c608a454582cb1c79063617d8216829f0b4c171848a80eb44e43d98767284900b601a814f005a19e403a829505de4e4203ac67904523a4403a818d053228620c6c65f0f8a1a3c0e484c3031a299a0e4ca6f031b0b3c2894075845219e45738a83059e50a47268e5d0e22098c15086e100ea021c3c4402d874619e401e82d3078608a40c68acf109a214450d8ad90ed6012c3db802d0d0d063616991390f6e1a3c11480350ebe397417282a1060e370c016c135031200b40a8925128de33da0a7c1c9006a0634144867903be2c1430182cb046a0bbc74e8ea70542372c566865f046e1efc0a7914083bf0a2475f84c3161616a4123418d83922c7416582890cf206320e4c67905a60dc20c6c2e31d3905c60e682ed046a1bea01ec0350166022417d91d303be0bcc01e81b90ce604d42d2817117ca2ec45f98a67159a18d416f418b85da398a0b8c18b0656106416a817083172ffc5e08ae509820bb4770403d85f6474c32d803d116e22d45d88bf314ce16ac29d81cb059e163c91787830ede1d54107852303920cfc1da862d031a062c34c41ab986a0c4a01ec2fb23a6000401e853b05f6474c195822902e213041a08e8f238639ca0b8c53b1572294c0b887830ede4fea01ec32b083218d432d8bc103562a0426085ab03960b3c1b38bdf17462a041148ae51cb231cc0fc9201007a3e12195cbff176e29bc2d3853b28da1cec91743139ff20d5a179c1df011200d417d91d305e60cac1a382891d7e1304189432b97fe2b5c8128b0a85e7077c04480b3006a0bec8e982f306560d1e5668bf3204a2c12195c41905f6474c32d887f03960c4c1c584c107a20e2c58c8bdf212e1d541d49487181614cc82d8ba30956316c7f3431395f22ae48128bc085e72ffc5db8be5161614eca369085290d09262d5853b0e51077e04480b3006a0bec8e981df062619cc11485a5049218c42c585fd22020bcc3d9838b0ece31dc4598779159607e453242498b1617f488082490f661d9c459829505da2ada189c2fb23a6196c195887f05e60b4c0e58a6b006214cc2a0853b07de2fbc1898bc886570bec8e9858b0bfa440412487b30ece22cc55b83f914a10c4e82d8b8c85e70b4c1e641df85f6474c0ef8ac50ec22f8a10ac5fd0a763c2a0efc2fb23a6077c0dc814104520852154c5fd07f108560008e871d22116422b8d8f1cea044c032835483bf0bec16981df23a6196c2d5821514d614cc2a0853b17fa416c0e58bcc842b16ac16985fd0c8a29ac3d9853b0dc22e54536942115a9077e17d91d315621d845da40898cf246aa025c599083245443d987ab0f6e1b843b38fc50d1e066c9da85670abe1a8c10a922f0b92077c04483690096062c18542958452399a123c511180100d6059803501360a5402485bf0cee19b42ee875100f219dc11485bf0cda17743a890b300e219cc17282a909e6169c123863505e60e141899091279e2822189ca2d15260b3c045870885e72c849e78a8e848f28c454b824716490aa633b85bf0cda17743a885e90ce6483482c800109d6111c0b9811f10a5012602491aa827b022c6894049852a01245aa8299145d012601a80b301360a5409e8a3b03960b3c5a4804916be2cb431a8385011628ec550822918de1c2209ec0350166026c14a82f3027a0aa2184c2f128310bce01a80b3052a026c02482a98552130c20c8fed0f7a1d1c7f3829914510aa65188299859e4cba14ac0b3006a089c35c426da42e088450542278cee46aa0b0c1fb1d5a1b6c7e28f490f3d055e0fd888d075904f62d0839307fa4cdc9ec83c10696350a024c6390b42418c99b93d9063e0cb402483c11a864f342bd8b0c813700d4059809b027a19dc85980710002)) (q (ReplayFast.packedGroup 6 0x138c30984910996007c9cb804905ea0b641b88432803f007c33b89f9003e12c2045c603007f0bbc1a5401f8cee138c26f86390922132c00f803f05ea02542d0807501da096c13784412752119404e808b10c622546df409d8922137c2718677003e00fc26582f5012a168403a80ed04de11041dc838109050256240809d0986096c137829d08820254135853928962ad44ee409d93be02b424a809d02b6218c4d9815713a102764ef83850c260f041f087150cb20ae406a886301e6225404e89d081ab184c08b40ad8c26096c14e82af1bbe3c143278895076a229408b83e0811712442718677003e00fc26582f50832137c24085a100ea03b4137844107720e0424189c321363c9201fc67709c61244265808b028e00fc98382cb26b64154452807522c603b4724403f8996124426f84e30cee007c04581350832126424d8481007e062424a84c300ea277c4e193b520f63c9201fd0371f46051c2a788a505b24b9c2b585a1191630ec172833501be00fc07683b5062e47ac4ee408ba72e012445282d9059610ca00fc6770c261244265808b003e0dc4056939705b20122056c2cb028e314c45688a518324d6c4d489c10662449c4fa401f811619dc271849b0922132c17a89f7015a278407681af04de0a744e484410c9e007a056c3c10cee12444fb84df0c2601d41f080d510c6045a045c67709c6137c24d849109960b1404580ad03a2110432783bb05ea27dc06a801f8c26218c4d489c101fe449c00f936113e90bd69cb886300910b162409039031211041dd831713ae2e4455a80490a9e2e2a045c67709c61244265808b272e012416c8432811719dc24d8491028e125403a89a913ae0b3c0458d0319e20b647eb8cfc8313096c7ae9038822f01e404a85bd063103ce4528079136627444ef85a501e501d624883fd022e0f0417a402980ea489c1fe94790052243c26580bb07fa51e427384ed09363bd417a40bb804e00b203ac02907fa01d4888841f09224f1c0c482c5121e0b0c05d80c301a63c0c1e0832b076e0f849cb82ff08e61174550807106160b3c8ba42ff830e19e445282fe817701d424893c7064e0b0c196874307fa0e4c9ec834723721c541ef80bd033202ec33c432782520c9a162d06301b601d48888a170a6a0b0c18f83cb16b60b121e5d06301b601d48888a170a6a0ff406983c114360f8419e82ef1f410cae1918199064f048c1954075879601d4246906315c20b0c2ff8541063e0c9c282448d8052418c99b8677063e13ec2468aa089f716841d4c8a5272d01d61e580750cee286203ac02920c619e49219337063e286c24682d900ea283c26183a8891b2a5c54a84c309190ea650793830f7e123416c8a070752036a246c58715350f2e31f802907fa19e49f4863f0cf20f2c94c8229000213a448780bd0e1a066409493bc8797132c013890e864f1a943d0861c85eb418c1fe839309fe0f9438a8f650aee15ec24693a8810f177c2f7844a8053021c14883fd09960bd431c8117244e184c921867704a24e5c01a83c109224f1c40e83e105fe065c12e844d00510bd617a82bf0582248217ac2f5010e0ff41c984a927d20b0c196832701750bd690b8a1105ea2b9c8058fd9246d0bd690b906309f62b8c8c382f50796484227dc605230e286a05dc0bb02e613a41cec491000102ee8e992d106a5021e05d89bd13460ff408b9227010e19dc1d189be858b0d1c50c40bb858a26fc4db80bb026e236205dd063017626ea162d06307fa4fa494c83bb063e13ec16285fd073a1ecc3529121137513ee06d854116b5116e22d84591d5d13e6173894c89eb11ec0bf4495a5da1254076d2ed01da130c4f044f384ca45a2277c4d9153d11f60fb857b0b0611f497444db8b5a00c226cc18d00e1135e0c6897689a70b6442244d1851a1ce2264c901266624ba258c299135512b64908917121e48449f2891887b706344ce425f8b2644220f6c25f1279068e1ed81a303d9129e20f9438893f1ae45b6449581da278a141d25d1215058e083828281d7058c075434982c60d22246c163161911ee0b191e088e3058c4f2446f82c6313a236c16319a511ae0b1931a8763058c1d8446982c62062084c163021111960b18f2e88bf058c97d443d82c610f222ec1630e6511560b1924a88a3058c95e444d82c611c2221c163122110fe0b191de8877058c8ed43af82c60eba21cc1630b0910d60b185f886b3099411f8358885f10bc47844178b7e474c20b8f310b0612a2218c6b913a110be47284c311cd0d5e8f9835681b30a0c06c862a88530b4c9e5403fa65600fa208d2171211100e59c8285157110068b2907c87f729c422b83d08427084c1e843e38e4a01c21eec14707ba2d7c8718dda87bb2e5c1f78bb887b309ec32f86150f810f5e991893e87a3169c9e043cd839625e21dac9df07de279a1d9c2eb11b90eb6365893c85bb072c4bd42c387fa0b720afc4c302bd055e161815685770bb45b0408d89be02320ecc2bb03b102fe05f88d087470af43f94391a57e30f21c7c58d115502361bd808c854701041514377897a12fc4454161858605821bac053009a10321b8c2cb0cb10da6009804f02010c2e177830a86cf0b84649802e83bf17f40ef4209973231f4104435f9062112a0aacd0d02aa37720a7c14f1b710d760068000848f17841234359907a) (ReplayFast.packedGroup 6 0x4b1427284470896105c79881e907c1085e2df85630001081e17d92c50d0208a42df85630996009c0418fff0bd217748e9865b139a391c18084d70896098c72b4167870e01c2099c5a90b1e07ec7fb82bd07461dfc0b3412f88ee0b5420f9475212503de31087c681db088c0d780ed01ee04cc85987ad128a15ac09782b90cad03de076812b0006489c4ab8995040e0bbc48182a505ee0fd44c840ed8cfe033610b81af019a490c05980f7010632144a2805905f603b4144860f080a0bb475040f7829203da10bc1af04a20b6410e899505f6085c041421d84a20b6410e4251928a240c16d81fb035e02cc32682b9001a09447c0899484a303dc0a4825d21b9045686881150c4210fa0d7c9ad035e27fc14c88e8835f26e447482cf0b1e0944172945913fa16ec30f81af04ab1c44a144251a3a606344fe409d85d602720afc38502bd088e05988e8842317741a1420f84ba10d20f7c24b272d07a606f816b228907660ec8d331d660f1c75741d983b234bc1e28d3083b30f2435741c588b636620dac5211a2d06be0fc80ae831316f47d984390eea0342054c1c50151058e22f814482b70dbc29541578086410a0a4c41f0c2611a209ec3e911720f7a097c0832002264207bc12b0005037617480f70235000e451813d1682000c5eb80dd13d625cc079c2fb272e03cc04740dd94ae2f541688abf07ce1daa001d397027a2d0411f8265000627ac55f85b7114602cc0a48bd505b20be43318bcb0f7a1d1c06e886b0c4604d4366845d2336103c7d984b307162e9a06ec003157e0be42db86630f821ba45e982bb14ad000e09e8b4113d602cc4b9939702922f5411f82d9179613145d38a57157e16dc1678157000609c4366803701ba395c09781ef282d055e55f81f9263a06cc8cd82111f661b6c5e986e50575052652b9047157d04f655f8221057e25ca08bc2c103fe1b8c2e785d30d4e0952079c62110cd03b62df85630165035631b8f82815b498406d40a985ea00b204ec2bd0605022e4a9808b17220a6452040958972083a045c9d701162e3c04a8b2305f6254c16991390f6629043b385991166474c5c6408b92a64e5c04e8b2305f60b640458aa704520bb4727409da42e290204acb8f0bfa4074520408b859e2902042d1591efd020e487921711e501d648c9237121e162c173890f0472484448792370582190c3d8825100ea114c25640758df2243c91b9211122e01d448a841301061a7c4914083921e18dc90880cf0b7643ec48f407580ea248c31081631f8d01d64879473246d01261fb83f316ed007e309801f0caa4dfc00f92270a0e008424884cb006a051c309801f0ca2489c24d804903d213849ca8199017a1c540008e9101da0f72024c0210922132c01a801f009226ac0a38de3026e2692024c0210922132c01a801f244e04f44ec89d702922712010c4910002184c00f86550572489c82c84910902008402482d900ea020c2618ca6810724044a1811d12a901d655a80db12b204744a340498902007c82c92270c26195415c8491004216a403a804919ba130c3df8ab50eaa3c94499404991fe24b4024898080eb24044978987009306d411140219216257c4cd8541249a02143d0856120a5007e24886770042007c03a8135085e1204024886311e23efc3df87551e4a236a024c1350902012404183b31f1e1efc3aa808b1e4a02b4492408b812a235a041d0e3129901d62488677003e00842178075028e377a024c98d0092250a03ac4810922137c33b801f0042126404185a100ea2294217809d0116263204ec5a911c219743df87551e4a24bc496838b02bd020e217808310c6153c9738fa326b60cd4172831712be2d8c4ac4083885e239c04585a90cba1efc3aa8083070a057c792892c8117260c49c8419013a3c9483d84b281073c944934021803e19dc240808300422634024894310c61322024c5a903b20bac4978b631f1e01244c387c112020ae437087670b1e07ec35181b3015100860458491003e00840418095015a4cbc15c82c924c2094488d8932815b1204431894109862ad44a388cd24c102562d482eb1fee0af4385408b8922007c0108083090223fc9c187bf0eaa3c9447a886301cd0086041801f0cee138c26f849b09221204045890b130624e479287a50d1e1e6438c86030832184c31c82c9224e4da4181899b133e0b94930818105b6041c230846308f60bf419e85eb0b7a008415b408b803e19dc431913a810b49349aa87a08107007c33b84df0922120409a808b0c6a025405689830832020c9ad895f01aa1674327899b04461ab404281b3063e08cc13891c710490356452913a8107184c2d08083114a052c95680fb089e0c6c18f86ad133502761c08385013a257c4cd85a101aa0ee2056c481026a02b447f858f01e6045c4a9811d1282153c4c0854107b1045e47f85a90b42490c45282b912820bac2ae829681e70e041c289530b423f241dc898101ab0c7c35640ad826a0a6a04ac4810922137c33b801f026a022c04a89390902007c33b849113063c943cd874709be04d4045890b224e266c0cd809d87020e147e4895e812b0bbc5b18f8f0f7e1d54792892d1266057c1c083851f92249a045c98d0b520254045892e812b240402482d912860bac98c90ca80932404921926112aa261c08e8b6312860b94973401f8cee)))) (q (q (q (ReplayFast.packedGroup 6 0x1fdc00a805104e249840e040d181a2013c026805100a60304335866907220a8a077c7cb0f9203943eb90230e061ba407790b10fea0e1c04140ef8f920c44072c0d1018e1fdc027804d00a2014c17d82d90ff6020c3e5941d0fa103463f380e5009e01340d080ef0ff6020c1788047008201441178e671cc6139426280d081df42c43fa818d010503969c387c8818f031c31f8679018103461f087da819712440ab40c78bfa42c43fa853b1e161f2a060c04d00a2473a05fc5ab214d028e25b8f86814346fc86e844908ea185c08f40798106446c4754073823234fa034c677216500969238f8e801301e4895837f1f66079c31185bd143e02849a3812700d200249a686d4801302849a3812722564c4c31185bd143e0dfc7d981e700d20ffc004912923c601cc30b8399073610d421f8297004a09147d440a1a256107c989841f084e178c8958fb30c4616f450f80a107be443c42f8571106a069428e93f8814317bc2f1912b27f221ec1c9859f031101e6895837f1f66079c31185bd143e51ac830849722521e7443783df10be15c436a919b0bc61472030cd2b078e39ea013c099004e404433b826f04524b4417285bf0ac6188408d863b00f2018404180a104fa3ecc89581c7035a14cc7c88149074e23f2030d39704ca01840b3816d10b6110c21d93bc814307dc041406199060544327846e809723fc90b8940804f012c04c8027216619dc00080610165019e6c58e8908b23a02030c2291d0239e402fc4cd1d11012e04c8027216619dc08d804b018218ec04c811b004e42cc33b804b00be01842ce85bf0196187c43d861108f605fc22f847123a5017e04c811b004e42cc33b804b018e017c114861f0b7e18ec296852b233603441e985291f16193c14f80ee80971034362815a804f000408d8099004e19dc059804b0ae20e640338281252e49941a9869703aa154486d934d02de05cc4e581a123160fdc09485dd0bd2022c86f848726ee2e7c0aa40678ae2026433b80b30002046c2df863b042a21ec1ea836505f619a4033864d08de13d2033c65904060a3a025c0990236009c33b80b3000216fc31d813d029e462c2ee8211009615cc327859d043e028410a887b051e0d9405f80c1081a019c8b2842d24a20392050c3e5050202840b79265238a06840ea812904fe10b405f404b827a02cc21c8659227a028c94b9265042a012c35a937521b6272c1fb8b9f1d75028e059828110f60d9406080a3081a45941d4889d05b60404104414f8b7e046c04c80270cee01e431d82fb0cd2059c0a781d102f207da0e8c2fb0b7e18ec0a780990236009c33b81670cd201e40418179a72e0994114846d02a1053e04c811b004e19dc05980010b7e059c140887b0cd201e431d864b0c9e167423d8549029e020c0828c36829f02cc00085bf0236059c14082fb00f2053c1b7885302f207440fb40278002026431f85bf0cda19cc0ee85dd05f60ae432885710472009c05992370442136211cc4cb02ce09e210fcfff05f617420fbc4d9242e06344834167842a47020aac2291d0904f6798813c829f10348f180c106a630e4204411b813216fc2d0863b072610e405d86210c3e177408d8001029e059c18e86590f2607dc9c5889d2172020c2358155218a3ada0fbc001020a1524787416784220cc40828890829f17743a886210165046e04c85bf0f2602ec1148621000217743a882ed1d1a19a471f8e631cbe02cc8e284cf1bdd02ee2df80990b4218ec1c9843903ee08b47a9918b0cee0b9408d9217029e02ec0b382b9059e1e84921885d127d053e90b8a99029e0b3c041414fa42e0c0c388870f0dc21d54351861d1e4e06cc54d8f391525046e8c582e501323d4c33b85bf045a18ec3c982290b420e4c21c81f72172053c05d811b0407099405f414f8106284c504818f181d046e2d08393087202ec15c924308da046c09c9352823728cc47b8a2d029e12243ad926521b6391205dc18d0b5a07dc110830300e21c44374876708fa087c1f581c721e6155204cc0bb04a2026205dc2e70175026604c842b0176036412d40998b7e02ec12d809902360b9432d91ab0d02273426580d88237196c96892c5139a080c55d40dd85ce036611c82c10b1617f4101911f213a1bdc3cd86290a86036204cc2c10b1618dc2d681ff05d20a7432185cf0ba6037408d80990e061d9c3bc943f07023e6214ec1ff0b5a18dc3d987ab0dd21d9c7a492e9287e1a7404c83eb27b9096e128825b004e104405d429b90521da41824299958606345ef429784ca215c21a426f8082011c0d490b706e9096e2df87ad017607a412d40c587ee0e14062425b8452196c97982e10d02273412d851f0a76396c2008e3c84b70884572946b158500160c78004817702ec128c4cb1405088e0c782d31f8247f20b3c1f90b1e1ba40578166842f02bc03841a78a664cf205dc0bb0d02404405940bb83d202ec10b80710b1617f429d81a700ea18a484090d6834f1d8403840bb83d2085c9cb82650cb642cc34089cd0176069ca3588c50959069e2c58a930bfa16b49a58b43264e14cc57540bb817651ac8958a930a6616b40d3421783d22d942778765168e51ac013894a8387469c0e187b0840f0b5c26d41e9a72e3ffc2f485dd0b7e0bec96291d30ac6196c34084cb004e085c103808303d208760e584d683d3) (ReplayFast.packedGroup 6 0x4c04c8015004200b40888ab8805b004c04c828507422ac2010c0130132474c17282fb016a16ec30f8021005a01040c7822305362ae2020cbbd06e62aca016c65b0996072c06c8402804316ec30f8a2b1522005e9f88254802b0b4c15f8b38802719dc00991d305ca0bec2dd861f004e005401080170e061c440db818f060d008650682851455005e9f892171521005615f82cf1455004e33b8017002a009c009921701ea2a4200bc677002a01c4013921714a10056008939704ca0bec16c823f01e60ac47b78229004e511c0008015002e2ebc5da84b50315005e00a80f50025005611491b5155e121c7414013831a2832008c053009e005403d80110026005c0608677094a08d4047818f050d005e00880170082011c03d83e11176008409e80150022023c020804700f60f84445823502a9008600a801110124e5c020804700f60f844458013009a0144265809b05b208bc41082cf1045005e0098041008e01ec1f08011002a010c00b8805113e4e5c01084cb013600b416c81a3059e207a010c041008e01ec1f08011027a008400a8011011e0104023807b07c20182010c0112169005e00a8077272e004c020804700f60f840088043002e0084265809b005a0b640d182cf1059008600a8011011e0114010401780f6131c0268051045e005a010c011002a013c029808f094a008203bc041008e01ec1f08011002a013c026805100a6205409d8f9d00ee1f0c047868d00421204a30407780f6013c026819909d200b60098011009e014c00f84a280270104023807b07c2004400a804f009a0144029801300ee00b44028813102a2194405407780ee42c4020804700f60f8444b818d106d01de03d8047008201ca009c01309960104023807b07c2004400a807711160fcc11a812680ef0104023807b07c201dc25a84bb111d01de008800109960104023807b07c20054030c235031e053a010c07b008e010402183f3004206d2022c4cb0082011c03d83e1002204f445d84bb113d004e020804700f60f8400880150026222c44f889b0ab60b5c40f4013899601ec02380410cfa06fa008c01100f6011c02081a900e62012008c01302ae011427180cb06d2010c023807b0082114c0268011012201da022c0410026010c0bf80cb06d2013c026805100a60a341b693970082010c0988738802708d403d8015009e0134023801300220104021805100a602348588a43008a052c0bf880f1016200429d813701c20182022c04f009a0144029808d148642c411a84530082010c61c807b008a004c0088041008606bc40781450ffe14ec0e68e391bd2361c6918db707e645f2046c67f011a00340ab408d80f60104023808d07c2024c0df889a81270054049815707da0b1c76a4093a72e024c132823f009e004c00a8101083e11a4215863d255e08d403d804700820f842e083390c7a01ec026804700864a4c85c839f07620792049d397009e0144268408d8afe195203dc07b011a0dd42d080930afe055c0068658811b024c03d80ef011a024c27081568127013c02680930332024c0098011028a0542049c07b01520054027804d018e024c0d0804f009a0104021805100a60db40be4093802a02a403d80c7272e024c33f940e818f4e5c26592e70069024e03d8015018e4e5c04984cb0cee134c01a40c780f602a40098011028a031c0498677241a06e440381391001024e026805304de102a03dc15b1026013c028804d00a6057440a85a9023e004402080431016219440283fd0126200c1a28809019603bc1b4807a82bb056c40983eb2162203c2d3858b002a0b4c29d85930c8d056e08f80a9009a01449c384e5239d047e08f815b002600440a580a91fb9056e02680530816047c1378015009e014440988151002162c163824d0ffd047e026805308160fac00a811f03d2204c3ff82070ff9047e02680510cfa473a054c04d00a2014c08f840b04de08bc054867d1d1902a60268051023e014c20580a9009e0db43c7826f289e4e5a08fc0a9206e132c0ad80a9002a013c026805100a64e5c132836d023e0a840b38407261a00b406580ef06d205720b3c011002a013402380411a86024c3c7939704ca132c02780130cb230ec01680cb0201056e054804f009a5002054c015009e0134023804302a2056c26584e109ca11dc054819882b708d40a8c015009a0044028809104620542084c10904e505560c78518829f011c0218e0d1b02385428c9012827b00541bb808e824f063c525411f809e013400980110082010c0288053028a30e41b6408f811e06ba08cc5a9040903be26f815681cb168409940c7809a014c3c785a1080d0236275804d003e031c328878f011903461608030818f013c0298527094502160428fbe80c3010402383e1100900862a28ef0802f011c02080611ce50056027804d018e1fdc00a81990342005c07280210cee0c42010c015009a013c0d080c70fee014c06892271efa00843c7840709cd034600a80470086034464e84770fca1f8c06387f721121fc402880530aa615042428f1281a3011c02083e100e61f6a00bc04f009a00540d080c70fee020c00b867724c21fec88d87f0802f013406387f7002e01440298f51254e3e6c3f883350fc61f64190822f1cd5005606887fb0f9603bc02780511fda4ccc3e287d30d1e027402c828d018e)) (q (ReplayFast.packedGroup 6 0x2a7c0128aa1001a2a6431087c715261804034807126c62822006c0251542188402d8a9f0996020c4da818f2356004c2d583f3152e003425b9132804b009432d80f300e214ec3b386651411009601285a90c4600a454c85010f822a5c006c05b153e2a643b3862f1536184431c8685013a2a4c547841f24860cc421a800d115100a6311802500b62a7c31c80290f821efc35287670dde1d5454b88711526107c250861301e2520c21a8a9b046641949308a8f057209742c6940b150a3c943128252805300943cb8a96804b016c54f8453152200940148071267a188c888946b069a3ecc0048a8f152611d419980ef23364bc4a258a9a80530094548865b00b62a7c0368a93003e00a4547858d136a0214079c7c106263e3a042c53b0b521dc43b387870b8a0cf41f583e108ee05bc274406d8c0214ec0779338804b2a64036853b010a2a4c300848905de0092042ca99010a1f047e68a96810b016c54f8613083e10ac29d8a9908a61a943b887670f0e484c94f8a8f2242490c54d800d20d501b654c8a9100b62a7c31c845300e24cf431185bd069a3ecc2998a9703ce3f3425c87c1010a1d9c5499213083e184c5478435240e0e4c2e393f70485016e229858b01e62a6402d8a9323ca01b43d887ab0eaa3c7407a8aa10a02069c7bf40f580b62a4c079806d00e218fc4cc405b81e62a642c585fd0c7e107c54b86410f661ec43d587710ece1d5478e8fcd15420404548809901ea1b5402d41018bfa0a540ef81c9021d03d631080990daa0f8a079c0f50cb603cc189836281eb17f455080f51526107c2489439067a084c03891d305ca0eac50440f5954218840ba8a91039617f485980712202162c3d987710ece09243ea8a9681e70b4450440ef952e0c4c21582e501de042c3428a9125a22a5407991d300e103ce215810b06d61cd404140ef95260b9432d81cb25aa19bc9628a9500e23bdc54840eb87ee095a055d2570205001e2c683f7287e1e043a385ad070a0e3c7f384af03fa080420d841d000d01169cb80a9008a02ac47e85a1114a485c49f40c1918e1e0a055c2650c0e02aa05fc57b0cd63dba055c26501562d2451687510b1e000c06087110ece02fc597811b138d0306001818f189628b2055d0cf015619dc87b40ab8006063c018867f026e02ac009819d028e36d2055c3f324c612dc7f940a9808a13ec0f780a90b4204cc5748265119a4c32054d323145901160228b8701522e1455280ab164228fc88d941d1702153c57840ab8d7201164ea80ab018219dc5c284cb008a2dec04c8b7501c22e0c30f85bb23a608b417280d9164103064ea80c105f62a94590828512a10306060804500060d840008ea305da2a92060c9d522be45942068003008a0d840008027238e2dd41f98e7681572a9485980aa808b01145c280a9954a0bb40544045954a01140018069015706345c140a98bfa0eac51f4045825a275426580a916ea0fcc202804481532a942d686211ffe0bb40c68b21170607fc0554045815200c425b8e7b2612011475940a99c2212dc018409d870a0fdc29240318062030416f8bd0806325c455e80c117a202740608bd1157a197c3e086e1272e09940188a5527a64c345be4031a72e00c45e88abd05b202765e7904714a900c69bf809d000600c41f98ba5013227a2018cbcf157a16b415c8030813b02740548bcf157a0b6433b8afd14aa19bc0fc8171179902a6060863f01522f42060c0c113d103862fe83410425030655e80e1167e0bec8e980c081c32af41428970818306345e640a9979e17f455e8bcf0b6e0bc49bd8a54813b0bec4f44075892202744bd848100ea24fc05489770182089c4bc40c18b4e0b041bc40a980d22fc44bc4075892202744bd8621090201d405485330a7615044bb897500d2474c295897908ce105449582e5038502a626b80690c5a25e437687a0813b124424082ef013a0f5c05487991e3a3e347da89770b6a00244b040a99e4a0fc449580a912f1027624882ef090214cc0608f8d01c21efc3e289790eaa1a3c792892b015224fc04e88fc8153153c05440e1892217f429980c109020d2a060c5af0b6a25dc895896081532d8c4ba4009869a002203cc07911de03043d58f1d01523fb4478407980f2236c05488f12666235a03cc8d701c2237c05488f1023a23742a780a900f223c2070c0a903a6031e132860681831dac46b40a9818202a447782d111ad030605488ef11ae166432387b70d1e031a054c0c101c2167446b88eb0152187c47685ff26c502a606080a90f8e238a060c0c1035d038690680a911c5030646b80c1242e2372060c0c10522038446d826500b23d5c041818d11d90386164912711d61844065c59d09ee1c3c063d4290105030647380c711c61a1406088e0818f239c20f88e50002121c25a82291d05030604185bf015206bc176818d11da187c79387a127e2235a054c65b039646aa008c011052d026e00880f2812700441ab408f80220d62046c01106bd01ee008814c80ef0044469406180220ca2029c01110ad014600892a2809f0044427404d8022210a023c011107d011600887848087004441940419dae093c703402d884e058a010c3930b7e18ec82d8f39240203aa00ac0210026005411482fb013221fc73082ed15722adc1698378802b00840098099002a01c40c68a90802b) (ReplayFast.packedGroup 6 0x240519200813b416c299872280432404079898d0c7602744c585a1244e483406680c112fa121c01080a9130e123c3568965063e0e4c2df8fd506920efa010c09d1316489c079898d019a2404060897d090e184c2d0920d24860d7410d80090c06449c9b4898713123ce4010861f0b76078407840c18b424834921835d0c26052440e909304ba0cc40049127130d027648080c10bfa035c3ca809d01a90306079898d0b560302079c0851201035e15c82d12486262a06ac53320b6261a060c06d12c902ae47d83f300d1028604185b901aa0b846474075921601b6013807880d704d40364009801224e404288f4801301e40358075019a24dc004892d013224a407089350c3e16ec8e9822d05ca1b0c492407580ea0024496848700020a2475c4075801224b425a892e80d742cc041818d1269002603590b3001224dc8448b150a923c62004c06b0106002449789290cb6162c08b80d7124901ae00486210cb601ac00580ab039624ac03a841f01420cfc060893280d7020c00489290b5624bc1c584b70c6a196c079822911ea31cc9bc400981ea0404493858d125e0e1480883c30c42114c32d80cd01e60fdc1d3892b083e002449a85a710ee1e0c3c0876f0eaa1c841e88725074a0d6c18785ff064a01aa080c621017601e207ac09900f103ce0418533127214ec49a861f0b7614b42a0893323363e2c49b85fd07f223d206bc93901ae14ec07940d79272035c079c93500b619ba06bc0d70105030604180c10b1215049d840f18a624cb429640ef800606ba076d26521b63af2071c1070389032e2f180ca81a319dc0d740cd8cee0332067c63b0229000e00180b2810f021c12340cb8bd2107c22840c580ba03f40718090813718847e340898242495c222825d089a494200bca730461003e20f847908fe124c1a8400380164e5c31080170566003404d845d05f63ffc56d841f011e2acc568858b05a6003c00140178016022400b82cf0ca6026c519400f826a003a00bc08905da031426c8a330b760bb43108016818b0bec9df4089850a002e0768681120602242fe808526c60eac4ca800b132102be0d7818f00f102a6921835d2401028e913801f0cfd01a62d585fd0b160a0c034833b02c901a62d585fd000e497447c80690a6614ec2a0890701b616ec295910d20b60cf484f88fd052a033c09540698b16097a02dc2fb00f1001e05180cb0b56001c01c806900b63eb4072406993420214484405b8bfa0a0a01cc0a30196001c02d851f010600e41ed405b80b601a44ce85fd044a020a034c61f0b7608b403c405b80b6020c2d5806901a22672034c61f0b76474c17281ff0c6e0e0c2d5858d095602bc3c08703051602d434e405b929617f421b8082800f032c051839f0c7e02a40778069080a0224080806901e603c402d863f011212dc2c680f50fd61fbc6528083018a001a07ac6130c7e022425b859d1d66457c94e822f1cf503ce31f80890d0a03c6930898680d319dc7a892a701e225d403486010b1a48c4a0540ef8152032c07a80f324c203ba079c0371ea24a9c07940f58152525405180cb0c7e022407a80cb0c7e0224080c0c10c5d03d62c6899b097e0462034c06924fd02a6054864d04ca028c1cf8ebd1e12457c942840681e7266c526897a81df02147f687c10ece204406d40a98196028c1cf80a9080a16ac077835d0c7e02241409265079e39e2077c0f30cfe42244cd8a25063e03ba079c65b0cfe3c22054c0cb01524c8c01b9089242e036c078c0c1102102a606580a9057202147f687c10f7e1d9c40880db0b3a23dc16c84f711e903be1cf8859275639fa072c901010a2632065c0cb12da028c47d80e512ca0e1403681350eee020a072c93d242e23ea065c0cb0b5a020a065c0a30bfa497447d40a381ca0fbc4b283ef0f661dc40778963014625bc3d58fc501960fdc1cf894f1fea0e140cd8079026a03c40de83ad010503c603c896f03960fec4b591d305ca0bec06c893c81df0fbc051896f01960e7c4a783eb0c4203bc27381cb12c2107c050808308ba0eb2077c39f129e0fbc051896f0196120403a8a71039642cc4b540e5a1da032e1f7896d073e253c05180a9806e46aa051c3ef010a23ea044c0ed132502162c7808505de0ad2042d32f057202242a092610109022632d8088810b02144a3811d01ca2562042c58f010a4ccc49940858b52229443192e70b4204d41728959056a3e34299927f0f821d9c2558969225626040af8986806f19dc16e913b0522028c02c890b114a218c16c92e70a9e168416582e51336257c2a08693010a06cc106803704e213cc07e928f03e633d2051c9390c26242c05182c90196266a049c8830125027e166809f205d028620f812f24ae0282051d127121502762a08a6a801300249144095830e060405e80a680db218c9cb402980524d749cb405ba4c225d2014d397005200c42a780db17ba02a41c28483178e163c97382e51f1e0ad43e0853317b21d9c89584ab175100a62ca802914ba016c13282d9261a01b2042c5410b120c0c388876727ce4d52036cb8714ba25ec13482cf2825016e8938afe805300a41138002805301142a085ff246221f2012c5ff162d003654b8083001a2a540098a99096a1064243818f1e9602544da875915421d1c05180271521004e265800d010600d44da400d80b6))) (q (q (ReplayFast.packedGroup 6 0x498400c80130396005c4f7801f240227444ef816113f100ee9cb8265002600dc00c81cb002e132c01d80350062007c849820b093d00c6022803102c22d2201dc0130032005c2184019a6fe004c00b8019007602b200cc0170026072c01b926100324e5c97382e504d20b3c01e9413174100f62a0830311021c3a01dc5ff0c32286a00cc39f24860112009c01324c200ec01e4013802e4e5c32788a5003208a41848012807b0bbc01e403ba65e0b3c042402fa6ba1a52012c74d1e6d006e33c80170d01006635c80178032196c0e580170cee132c06e9217016a088450c40198032005c33b863b09960e7400d802f016a0b844a59397006a099431090dd212608a40128e3c805f162c05a86470f6e1a3ca1480128037005c00d85fd134a0fe4006401b802e273a00cc0190cb6072c00b86770996006c17380d90531006e26c8012803319dc32d81cb002e474c2dd861f05ca006c00c8b468037196c33b80170396474c17284cb01b2006c15f83cc803710945a34019802628b42c582d10ed607e40bd82170f65005e02780172556436c9a84017a72e006c027802f02d6006411f814302d2010c15382650cee02648e984e309ca005c04d808d0356018402d4017a3a6005c02e8082802f065c00b86770132474c27184e500c6019423b805b21ca00ea032c8690075018e0cb80170cee026427180631c8e459400a806506aa1884179406589ca01ca031c06104ea06ec2a481051d75018613090e5036100be00c804f032e19dc00d91d31e86075c0309397047e43e400b802f217200ec9de808280c3013c0cb86770132006c053807d056e08fc9cb4019809e065433b8099003601840318187012a007400c807d00ee03fc12e82b680c7494492b8621011d018602786770132006c8e984e309ca05a40b584dd264a099411f809b0356016c7ad82670126064404e8ffd016e3a2c01d810480b7016c0ec801512c5017632d821c809f013c9a8405b81c636646ce84571b29013e144804f00b60174114807900c2320c1318c9080c3457c82a405d80b60174027823f04e209d4456822901d201e202ec01b009e016c02e82a70102464406f807b22be415461d807880bb064c7b7405b809e050c33b801b047e0994114805b030a01842b1805d08d2511c08680bf0242011c09f84f1160206c2030c01b00b6061402781430cee474c0a08099182e13a49cd80671eaa08a4089925100ca018c0928aed0aa2054c030808324fe08aa033c01b00b606140278141047e19dc0899251024a13c413b405b8cee02640278143014e457c9a8404f803619dc87c8229009e02640c1836722be391a027c01b21f208a49dd8078808708fc795401b85f6006c02186770cd619a403c82ab05420ab411480690916013c8af90551905013e11480790c7604242748c83075e0cba021c01b008613a402d82fb0cd219ac1728677009e26f42fe83ab1345013e1f585ad009e06345028067085250a2033c71127e226c2027c5fd05a6067a021c05b003619a431d839d017208a49cf401ba72e0bec95590db0cd219ac31d8265047e010c21d873904ea0a84064801b277a01e200dd2d7229a006c87384548087010c27184e509960bec9d2866908ba108411f863b08860d3c0278265019e2324335865b045201fc039806680ff4534191808680870bec95593a509c61394334865b09960f0c0218265047e117406780a9084208a4069807f00cf33c46948e8900ce08da03fc63b0886436c05e80a525d601fc13a8caf089212a40ed91a081530bec13292ab21b618ec21d87390542034c9c6807880870bec95590db00864e54723404385f64aac86d86770a960b8c02182e31196395a051c265041d02860ce939725ce05b44314021804223f202ac13700a9027e6e88d0502b23b0a04ec27103e613ca03ac2ef09f101a6214807880bb107c234404385523a6a012c25908790086021800b00ea23ec2d583f300ba036c010831f1449008647d800b004a008403480ab121101a600580251216184c921835d2126123c47f405d80ea23ec021800b013a009448580210c2e0cc482d853300d20e5c050809f00ba086497040a192120cdc08784d50f0212043a3909328b623fa04fc3310c2e167c8968f39248602a41ae80f880d3416c198859f1f920efc1be91cc80870094485888712120cdc02188fb0586418c18f80db0a8244840bb871b0f0602d49d8827a8087009448588871212027c47f80a10086038448340438c2e009448580010662111c211821104363ce41e180210b7603c40d2806900863eba050c021004a242c04e809f11fe235c0f580db0bfe150438e867712120384483861f0b76474c11682e5010623dc05a8648813f00841c58025121618ec20f862120ca1f1c06d81eb1212150404f80090886117402c80b501410276012890b0042028c0058075013a23ec06d84c10181028e25a84b711fe01e447d862101750276012890b004201d447d84c111fe03dc041934b121101d603a80258042009426284b9098623ec00588ff20c644440518082804b0274484833701620092060d06511fd02c682d85331e720cc42d48fbf0bfa1f043df87670eaa1714313874107d612042118fc90776112402180c5037603fa012c02501b5028e48380b1115d027604e80db0bfe027458b80da813b490c32d809d0c06) (ReplayFast.packedGroup 5 0x4a5c33f862123a64cd4007875a801746ac00680130002000c0ce80050cfe499431092970246014431c939702d2002c06580a3013d002e000801324ca0f3c6dd40078186001a002c01300064a5c8db800b0cfe00140098003033a02cc93283cf006e004c001800924ca0f3c73d40058002004c001819d0166005425b84bb14be00145a5400b802603b400140098026000c94b819d0066009c00b400384523a3400580030011002e000818f1be9000e00980030061002600980d10cfd001e31c80970122168422a400180120004009800b120201e4013800711f61a1401040098026002c0048001003e0a44073401f803e002400088f70b2e00b4010401f80022402004c90b000300240008029127e00ac4bd801300161f843ee8079004e258401780828003009400f86b9003e00ac0008983129a0bdc4cf854f26c617fc4cd401f8002007c02582d92486022c0368006803f052402c82bd003e01e4013803904d900b603586f28057196c00cc013002f19fc8d5400988560004009800b0056519401a8009093a258c2cb8983004e067405782291be5002603c803503de0024300801328ca002c01580170b4210ac00c891303da009c0fa84b91e45006601a81ef0012005c2158019004e00b40f640358056004c342800a805f0ba401a402b802e00044be81ef001200ac35f802d8c4209942d0863905b208fc8d580bf08ba01342b1802c8057004c3009465131a16a401f4017802e07bc01786be802f00ac2cd8017008200f4075813900e101060158017004a010c02081e3074e42ca021c65b0f7601d4020c24b005d00ae009842b005646ac1d3859712bd00f60f7802e8063004c018402f8856004c01780088003230c000402583de0022000c03d01ca0094009800b08a6000424380431cbd00f601280130016114c01e8045237a1b04020837b00da102a022c013004a002c2438eda8087004c005854b1eea3814057802718260a0201ec019004a004c00584b51dc10096009800b008600f44068fb120be12f432d804511f2168464482b900490116042803c8043008447c404381e600f601e898d120201e417d9217128500f6009800b096a3f2a01dc013014100de02f8e80806b07ec15e86370b560fcc7f1858f0f021e2c37f86dd1dbe1a3c865829326e20e0c1c4838d060e08f411d868300dd00c633f8e8c801b0b9c176800c803f107c0a48621002618e4921835d094e11e440e808911510066009867e802f002c009d1ab003e006400980170619007e00980370032072c00b84cb0c724e5c132803b0b3a498400f80350062128407e80fb04d6097413192af1f163cb40f88e46803f)) (q (ReplayFast.packedGroup 2 0x4ebc023400d80060064009819d15e6009c0778009001a0124758400f8006004c00c8af3000a188493293970c72073c657919b048204a406580a309e50036001801900260004005819d15e6009c0b680091d6201546e4400b8032002c00280130006067401392d5001a007402b8094801b002c00280130006) (q (ReplayFast.packedGroup 1 0xa002c03b00074e5c00986390006067494b8009000a002c0b68173003218848d5866b000e003c00685a123b20eec1de8023072a0044029841f062a) (ReplayFast.packedGroup 0 0x11ab0036000c9cb82d9000208a40038269000a320a003d397018e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28816 : (runProg 6 (evenMask 217) (s28816,get4 s28816 0) p28816).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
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
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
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
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z345 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z347 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z352 := (m.upC 7 0 [3, 15, 39] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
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
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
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
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2597 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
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
  have Z2749 := (m.upC 52 1 [60, 36] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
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
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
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
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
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
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4009 := (m.poolC true [13, 41] [1] 0 0 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4011 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4012 := (m.poolC true [13, 41] [2] 0 1 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4021 := (m.poolC true [13, 47] [1] 0 0 (by decide))
  have Z4025 := (m.poolC true [13, 49] [1] 0 0 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4027 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4029 := (m.poolC true [13, 50] [1] 0 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4101 := (m.poolC true [14, 50] [1] 0 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4213 := (m.poolC true [22, 41] [1] 0 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4233 := (m.poolC true [22, 50] [1] 0 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4235 := (m.poolC true [22, 50] [2] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4249 := (m.poolC true [22, 62] [1] 0 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4251 := (m.poolC true [22, 62] [2] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4533 := (m.poolC true [38, 50] [1] 0 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4601 := (m.poolC true [42, 50] [1] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [2] 0 0 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4615 := (m.poolC true [42, 61] [2] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [21, 38, 50] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [22, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [38, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [38, 41, 50] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6153 := (m.poolC false [9, 45] [48] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6329 := (m.poolC false [15, 43] [48] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6457 := (m.poolC false [23, 30] [48] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6477 := (m.poolC false [23, 45] [48] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6481 := (m.poolC false [23, 46] [48] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6495 := (m.poolC false [27, 29] [60] 0 0 (by decide))
  have Z6497 := (m.poolC false [27, 30] [48] 0 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6519 := (m.poolC false [27, 45] [60] 0 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6661 := (m.poolC false [39, 46] [48] 0 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 63] [60] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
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
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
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
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h24 h27 h32 h46 h56 h60 h64 h78 h86 h87 h91 h96 h109 h110 h111 h120 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u28 := (R u60 (R u32 (R u27 Z1401 27) 32) 60)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u60 (R u57 (R u27 Z3003 27) 57) 60)
  have good : Claims4 f s28816 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4068 u15 15),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u53 Z1039 53),(R Z5042 u15 15),(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨Z2061,(R Z5837 u109 109),Z2061,Z2061⟩,⟨(R u60 (R u57 Z2949 57) 60),Z7444,(R u60 (R u57 Z2949 57) 60),(R u60 (R u57 Z2949 57) 60)⟩⟩,⟨⟨(R u65 Z218 65),Z4490,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R (R (R u27 Z1363 27) u28 28) u59 59),(R Z5185 u86 86),(R (R (R u27 Z1363 27) u28 28) u59 59),(R (R (R u27 Z1363 27) u28 28) u59 59)⟩,⟨Z2242,(R (R (R Z6517 u28 28) u46 46) u110 110),Z2242,Z2242⟩,⟨(R (R (R Z3316 u96 96) u120 120) u124 124),(R (R (R Z7678 u24 24) u46 46) u110 110),(R (R (R Z3316 u96 96) u120 120) u124 124),(R (R (R Z3316 u96 96) u120 120) u124 124)⟩⟩,⟨⟨(R Z488 u78 78),(R (R (R Z4760 u78 78) u86 86) u109 109),(R Z488 u78 78),(R Z488 u78 78)⟩,⟨(R u32 Z1609 32),(R Z5382 u109 109),(R u32 Z1609 32),(R u32 Z1609 32)⟩,⟨Z2560,Z6839,Z2560,Z2560⟩,⟨Z3593,(R (R Z7833 u46 46) u110 110),Z3593,Z3593⟩⟩,⟨⟨(R Z754 u111 111),(R Z4870 u78 78),(R Z754 u111 111),(R Z754 u111 111)⟩,⟨Z1871,Z5666,Z1871,Z1871⟩,⟨(R u117 Z2749 117),(R Z7199 u111 111),(R u117 Z2749 117),(R u117 Z2749 117)⟩,Z3827⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4150 u86 86),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1152 u24 24),(R Z5081 u86 86),(R Z1152 u24 24),(R Z1152 u24 24)⟩,⟨(R u121 Z2117 121),(R (R Z6086 u46 46) u110 110),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z3037 121),(R Z7503 u24 24),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨Z316,Z4562,Z316,Z316⟩,⟨Z1476,(R Z5234 u87 87),Z1476,Z1476⟩,⟨(R Z2291 u124 124),Z6654,(R Z2291 u124 124),(R Z2291 u124 124)⟩,⟨Z3375,(R Z7699 u28 28),Z3375,Z3375⟩⟩,⟨⟨(R u68 Z574 68),(R (R Z4782 u78 78) u87 87),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1729,Z5522,Z1729,Z1729⟩,⟨Z2623,Z6964,Z2623,Z2623⟩,Z3672⟩,⟨⟨(R (R Z810 u78 78) u96 96),(R Z4903 u78 78),(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨Z1928,Z5697,Z1928,Z1928⟩,⟨(R u117 Z2787 117),Z7250,(R u117 Z2787 117),(R u117 Z2787 117)⟩,Z3862⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z4226 u87 87),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u121 Z1270 121),(R Z5129 u86 86),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2177,(R Z6250 u28 28),Z2177,Z2177⟩,⟨(R (R Z3179 u46 46) u64 64),(R (R Z7635 u24 24) u28 28),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R u68 Z367 68),Z4670,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u32 Z1504 32),(R Z5271 u87 87),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨Z2412,Z6725,Z2412,Z2412⟩,⟨Z3445,(R (R Z7732 u28 28) u64 64),Z3445,Z3445⟩⟩,⟨⟨Z637,(R Z4817 u78 78),Z637,Z637⟩,⟨Z1782,Z5544,Z1782,Z1782⟩,⟨(R u60 (R u56 Z2677 56) 60),(R (R (R Z7033 u46 46) u64 64) u110 110),(R u60 (R u56 Z2677 56) 60),(R u60 (R u56 Z2677 56) 60)⟩,Z3725⟩,⟨⟨(R Z913 u86 86),(R Z4943 u15 15),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨(R Z1976 u110 110),Z5745,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R (R Z2857 u87 87) u120 120),(R Z7341 u24 24),(R (R Z2857 u87 87) u120 120),(R (R Z2857 u87 87) u120 120)⟩,Z3884⟩⟩,⟨⟨⟨(R u68 Z170 68),Z4384,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1325,(R Z5158 u86 86),Z1325,Z1325⟩,⟨(R Z2212 u59 59),Z6430,(R Z2212 u59 59),(R Z2212 u59 59)⟩,⟨(R (R Z3234 u59 59) u64 64),(R (R (R Z7656 u24 24) u46 46) u110 110),(R (R Z3234 u59 59) u64 64),(R (R Z3234 u59 59) u64 64)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4740 u15 15) u78 78),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R (R Z1550 u78 78) u86 86) u96 96),(R Z5301 u87 87),(R (R (R Z1550 u78 78) u86 86) u96 96),(R (R (R Z1550 u78 78) u86 86) u96 96)⟩,⟨Z2498,Z6787,Z2498,Z2498⟩,⟨Z3531,(R (R Z7795 u64 64) u111 111),Z3531,Z3531⟩⟩,⟨⟨Z669,(R Z4849 u78 78),Z669,Z669⟩,⟨(R u4 Z1828 4),Z5566,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2729 53),(R (R Z7117 u24 24) u64 64),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3763⟩,⟨⟨(R u68 Z999 68),(R Z5003 u15 15),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R Z2025 u111 111),(R Z5789 u109 109),(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨(R u121 Z2932 121),(R (R Z7393 u46 46) u110 110),(R u121 Z2932 121),(R u121 Z2932 121)⟩,(R Z4011 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4088 u15 15),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z1070 u86 86) u87 87),(R (R Z5059 u86 86) u87 87),(R (R Z1070 u86 86) u87 87),(R (R Z1070 u86 86) u87 87)⟩,⟨(R Z2080 u120 120),Z5852,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u57 Z2953 57),(R (R Z7464 u46 46) u110 110),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z242,Z4518,Z242,Z242⟩,⟨(R (R (R Z1442 u91 91) u96 96) u124 124),(R Z5201 u87 87),(R (R (R Z1442 u91 91) u96 96) u124 124),(R (R (R Z1442 u91 91) u96 96) u124 124)⟩,⟨(R u60 Z2254 60),(R (R Z6529 u28 28) u64 64),(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨Z3325,(R (R (R (R Z7682 u24 24) u46 46) u110 110) u111 111),Z3325,Z3325⟩⟩,⟨⟨(R Z515 u15 15),(R (R Z4766 u78 78) u86 86),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R (R u32 (R (R Z1631 u24 24) u28 28) 32) u64 64),(R Z5390 u109 109),(R (R u32 (R (R Z1631 u24 24) u28 28) 32) u64 64),(R (R u32 (R (R Z1631 u24 24) u28 28) 32) u64 64)⟩,⟨Z2585,(R (R Z6870 u46 46) u110 110),Z2585,Z2585⟩,⟨Z3613,(R (R (R Z7839 u46 46) u64 64) u110 110),Z3613,Z3613⟩⟩,⟨⟨Z758,(R (R Z4878 u78 78) u109 109),Z758,Z758⟩,⟨(R u53 Z1883 53),Z5673,(R u53 Z1883 53),(R u53 Z1883 53)⟩,⟨(R u56 (R u53 Z2754 53) 56),(R (R Z7227 u24 24) u28 28),(R u56 (R u53 Z2754 53) 56),(R u56 (R u53 Z2754 53) 56)⟩,Z3831⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z4169 u86 86),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R (R (R (R Z1230 u86 86) u87 87) u96 96) u120 120),(R Z5103 u86 86),(R (R (R (R Z1230 u86 86) u87 87) u96 96) u120 120),(R (R (R (R Z1230 u86 86) u87 87) u96 96) u120 120)⟩,⟨(R Z2131 u109 109),Z6142,(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨(R (R u60 (R (R Z3074 u28 28) u59 59) 60) u64 64),(R (R Z7565 u64 64) u111 111),(R (R u60 (R (R Z3074 u28 28) u59 59) 60) u64 64),(R (R u60 (R (R Z3074 u28 28) u59 59) 60) u64 64)⟩⟩,⟨⟨(R Z332 u87 87),Z4582,(R Z332 u87 87),(R Z332 u87 87)⟩,⟨Z1484,(R Z5251 u87 87),Z1484,Z1484⟩,⟨Z2310,Z6666,Z2310,Z2310⟩,⟨Z3385,(R (R (R Z7708 u28 28) u46 46) u110 110),Z3385,Z3385⟩⟩,⟨⟨(R u68 Z583 68),(R Z4788 u78 78),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1744,Z5527,Z1744,Z1744⟩,⟨Z2658,(R (R (R Z6978 u24 24) u46 46) u110 110),Z2658,Z2658⟩,Z3680⟩,⟨⟨(R u65 Z845 65),(R (R Z4912 u15 15) u86 86),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1949 u46 46),Z5711,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u56 (R u53 Z2808 53) 56),(R Z7275 u111 111),(R u56 (R u53 Z2808 53) 56),(R u56 (R u53 Z2808 53) 56)⟩,Z3868⟩⟩,⟨⟨⟨(R u4 Z156 4),(R Z4235 u87 87),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R Z1282 u91 91),(R Z5133 u86 86),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R Z2184 u110 110),(R Z6302 u24 24),(R Z2184 u110 110),(R Z2184 u110 110)⟩,⟨(R Z3183 u46 46),(R (R (R Z7640 u24 24) u28 28) u111 111),(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨(R u68 Z377 68),Z4686,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u32 Z1511 32),(R Z5279 u87 87),(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨(R Z2426 u15 15),Z6739,(R Z2426 u15 15),(R Z2426 u15 15)⟩,⟨Z3456,(R Z7751 u111 111),Z3456,Z3456⟩⟩,⟨⟨(R (R Z649 u78 78) u109 109),(R Z4821 u78 78),(R (R Z649 u78 78) u109 109),(R (R Z649 u78 78) u109 109)⟩,⟨Z1802,Z5550,Z1802,Z1802⟩,⟨(R (R Z2713 u120 120) u124 124),Z7053,(R (R Z2713 u120 120) u124 124),(R (R Z2713 u120 120) u124 124)⟩,Z3737⟩,⟨⟨(R u27 Z926 27),(R Z4970 u15 15),(R u27 Z926 27),(R u27 Z926 27)⟩,⟨Z1986,Z5756,Z1986,Z1986⟩,⟨(R (R u56 (R Z2883 u24 24) 56) u64 64),(R (R (R Z7349 u28 28) u46 46) u110 110),(R (R u56 (R Z2883 u24 24) 56) u64 64),(R (R u56 (R Z2883 u24 24) 56) u64 64)⟩,(R (R Z3976 u15 15) u78 78)⟩⟩,⟨⟨⟨(R u68 Z174 68),Z4396,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1329,(R (R Z5165 u86 86) u109 109),Z1329,Z1329⟩,⟨Z2219,(R Z6454 u24 24),Z2219,Z2219⟩,⟨Z3244,(R Z7661 u24 24),Z3244,Z3244⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4744 u15 15) u78 78),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u32 Z1555 32),Z5330,(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨(R (R Z2502 u110 110) u111 111),(R Z6819 u24 24),(R (R Z2502 u110 110) u111 111),(R (R Z2502 u110 110) u111 111)⟩,⟨Z3540,(R (R (R Z7812 u46 46) u110 110) u111 111),Z3540,Z3540⟩⟩,⟨⟨Z732,(R Z4853 u78 78),Z732,Z732⟩,⟨(R u4 Z1837 4),Z5572,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2736 53),(R (R Z7133 u46 46) u110 110),(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3780⟩,⟨⟨(R u68 Z1008 68),(R (R Z5013 u15 15) u109 109),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R Z2029 u111 111),Z5797,(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u121 Z2937 121),Z7421,(R u121 Z2937 121),(R u121 Z2937 121)⟩,(R Z4021 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4114 u15 15),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1098 u24 24),(R (R (R Z5065 u86 86) u87 87) u109 109),(R Z1098 u24 24),(R Z1098 u24 24)⟩,⟨(R u57 Z2086 57),(R Z5982 u24 24),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2977 121),(R Z7476 u111 111),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R (R Z275 u78 78) u86 86),Z4526,(R (R Z275 u78 78) u86 86),(R (R Z275 u78 78) u86 86)⟩,⟨Z1447,(R Z5224 u87 87),Z1447,Z1447⟩,⟨Z2269,(R (R Z6554 u46 46) u110 110),Z2269,Z2269⟩,⟨Z3341,(R (R (R Z7686 u24 24) u64 64) u111 111),Z3341,Z3341⟩⟩,⟨⟨(R Z540 u91 91),(R (R Z4772 u78 78) u87 87),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨(R u65 Z1689 65),Z5401,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2602,(R (R Z6879 u46 46) u110 110),Z2602,Z2602⟩,⟨Z3617,(R (R (R Z7845 u46 46) u64 64) u110 110),Z3617,Z3617⟩⟩,⟨⟨(R u32 Z777 32),(R Z4884 u78 78),(R u32 Z777 32),(R u32 Z777 32)⟩,⟨(R u53 Z1891 53),Z5679,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u53 Z2758 53),(R Z7238 u28 28),(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z3837⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z4198 u87 87),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R (R (R Z1234 u86 86) u96 96) u120 120),(R (R Z5107 u86 86) u109 109),(R (R (R Z1234 u86 86) u96 96) u120 120),(R (R (R Z1234 u86 86) u96 96) u120 120)⟩,⟨Z2151,(R (R Z6154 u46 46) u110 110),Z2151,Z2151⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7576 u24 24),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u4 Z339 4),Z4601,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1496,(R (R Z5260 u87 87) u109 109),Z1496,Z1496⟩,⟨(R Z2320 u46 46),(R Z6685 u64 64),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3413,(R (R (R Z7719 u28 28) u46 46) u110 110),Z3413,Z3413⟩⟩,⟨⟨(R u68 Z590 68),(R Z4792 u78 78),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1755,Z5533,Z1755,Z1755⟩,⟨Z2665,(R Z6986 u28 28),Z2665,Z2665⟩,Z3691⟩,⟨⟨Z859,(R (R Z4919 u15 15) u86 86),Z859,Z859⟩,⟨Z1957,Z5723,Z1957,Z1957⟩,⟨(R u53 Z2818 53),(R Z7295 u24 24),(R u53 Z2818 53),(R u53 Z2818 53)⟩,Z3876⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z4251 u87 87),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R Z1310 u28 28),(R Z5143 u86 86),(R Z1310 u28 28),(R Z1310 u28 28)⟩,⟨(R Z2188 u110 110),(R Z6354 u24 24),(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨(R Z3205 u110 110),(R Z7644 u24 24),(R Z3205 u110 110),(R Z3205 u110 110)⟩⟩,⟨⟨Z387,Z4702,Z387,Z387⟩,⟨(R u32 Z1515 32),(R (R Z5285 u87 87) u109 109),(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨Z2463,(R Z6753 u28 28),Z2463,Z2463⟩,⟨Z3471,(R (R (R Z7763 u46 46) u110 110) u111 111),Z3471,Z3471⟩⟩,⟨⟨Z654,(R Z4839 u78 78),Z654,Z654⟩,⟨Z1814,Z5554,Z1814,Z1814⟩,⟨(R (R Z2717 u120 120) u124 124),(R Z7071 u28 28),(R (R Z2717 u120 120) u124 124),(R (R Z2717 u120 120) u124 124)⟩,Z3750⟩,⟨⟨(R Z966 u87 87),(R Z4978 u15 15),(R Z966 u87 87),(R Z966 u87 87)⟩,⟨Z2003,(R Z5767 u109 109),Z2003,Z2003⟩,⟨(R u57 Z2917 57),(R (R Z7366 u46 46) u110 110),(R u57 Z2917 57),(R u57 Z2917 57)⟩,(R Z3986 u78 78)⟩⟩,⟨⟨⟨(R u1 Z186 1),Z4416,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1336,(R (R Z5171 u86 86) u109 109),Z1336,Z1336⟩,⟨Z2230,(R (R (R Z6478 u24 24) u46 46) u110 110),Z2230,Z2230⟩,⟨(R Z3260 u111 111),(R Z7667 u24 24),(R Z3260 u111 111),(R Z3260 u111 111)⟩⟩,⟨⟨Z440,(R (R Z4750 u15 15) u78 78),Z440,Z440⟩,⟨(R u32 Z1562 32),Z5353,(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R (R (R Z6825 u24 24) u46 46) u110 110),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3568,(R Z7820 u111 111),Z3568,Z3568⟩⟩,⟨⟨Z737,(R (R Z4860 u78 78) u109 109),Z737,Z737⟩,⟨(R u68 Z1853 68),Z5580,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2740 117),(R (R Z7163 u46 46) u110 110),(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3789⟩,⟨⟨(R u68 Z1015 68),(R (R Z5021 u15 15) u109 109),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u56 Z2036 56),Z5806,(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨(R u121 Z2941 121),(R Z7428 u24 24),(R u121 Z2941 121),(R u121 Z2941 121)⟩,(R Z4028 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4122 u86 86) u87 87),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1102 u24 24),(R (R Z5071 u86 86) u87 87),(R Z1102 u24 24),(R Z1102 u24 24)⟩,⟨(R u57 Z2095 57),Z6030,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2981 121),(R (R Z7484 u46 46) u110 110),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z281,Z4546,Z281,Z281⟩,⟨Z1472,(R Z5228 u87 87),Z1472,Z1472⟩,⟨Z2279,Z6634,Z2279,Z2279⟩,⟨Z3355,(R Z7692 u28 28),Z3355,Z3355⟩⟩,⟨⟨(R u4 Z551 4),(R (R (R Z4776 u78 78) u87 87) u109 109),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u65 Z1700 65),Z5410,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2609,Z6930,Z2609,Z2609⟩,⟨Z3635,(R (R (R Z7851 u46 46) u64 64) u110 110),Z3635,Z3635⟩⟩,⟨⟨(R (R Z805 u78 78) u96 96),(R Z4892 u78 78),(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨(R u117 Z1909 117),Z5687,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2762 53),(R Z7243 u28 28),(R u53 Z2762 53),(R u53 Z2762 53)⟩,Z3858⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z4213 u87 87),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u57 (R u27 Z1248 27) 57),(R Z5113 u86 86),(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩,⟨Z2164,(R (R Z6218 u46 46) u110 110),Z2164,Z2164⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7621,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u4 Z352 4),Z4618,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1500,(R Z5266 u87 87),Z1500,Z1500⟩,⟨Z2404,(R (R (R Z6699 u46 46) u64 64) u110 110),Z2404,Z2404⟩,⟨Z3425,(R (R Z7724 u28 28) u111 111),Z3425,Z3425⟩⟩,⟨⟨Z618,(R Z4798 u78 78),Z618,Z618⟩,⟨Z1763,Z5540,Z1763,Z1763⟩,⟨Z2670,(R (R Z7023 u46 46) u110 110),Z2670,Z2670⟩,Z3713⟩,⟨⟨Z894,(R (R Z4930 u15 15) u87 87),Z894,Z894⟩,⟨(R Z1971 u110 110),(R Z5731 u109 109),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u53 Z2822 53),(R Z7333 u24 24),(R u53 Z2822 53),(R u53 Z2822 53)⟩,Z3880⟩⟩,⟨⟨⟨(R u68 Z166 68),Z4293,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1317,(R Z5151 u86 86),Z1317,Z1317⟩,⟨Z2196,(R (R Z6386 u46 46) u110 110),Z2196,Z2196⟩,⟨(R Z3209 u110 110),(R (R Z7649 u24 24) u111 111),(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩,⟨⟨(R u1 Z398 1),(R (R (R Z4734 u15 15) u78 78) u87 87),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1533,(R (R Z5291 u87 87) u109 109),Z1533,Z1533⟩,⟨(R (R Z2478 u46 46) u64 64),(R (R Z6775 u46 46) u110 110),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3495,(R Z7784 u111 111),Z3495,Z3495⟩⟩,⟨⟨Z660,(R Z4843 u78 78),Z660,Z660⟩,⟨Z1818,(R Z5560 u109 109),Z1818,Z1818⟩,⟨(R u53 Z2724 53),(R (R Z7107 u24 24) u28 28),(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3759⟩,⟨⟨Z970,(R (R Z4994 u15 15) u109 109),Z970,Z970⟩,⟨Z2013,Z5774,Z2013,Z2013⟩,⟨(R u57 Z2928 57),Z7386,(R u57 Z2928 57),(R u57 Z2928 57)⟩,(R Z4004 u78 78)⟩⟩,⟨⟨⟨(R u65 Z208 65),Z4474,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1340,(R Z5177 u86 86),Z1340,Z1340⟩,⟨(R Z2238 u111 111),(R Z6493 u28 28),(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨(R (R (R Z3312 u96 96) u120 120) u124 124),(R (R (R Z7674 u24 24) u46 46) u110 110),(R (R (R Z3312 u96 96) u120 120) u124 124),(R (R (R Z3312 u96 96) u120 120) u124 124)⟩⟩,⟨⟨Z466,(R (R Z4756 u78 78) u86 86),Z466,Z466⟩,⟨(R u27 Z1571 27),Z5371,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6829 u28 28),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3575,(R (R (R Z7827 u46 46) u110 110) u111 111),Z3575,Z3575⟩⟩,⟨⟨Z745,(R Z4866 u78 78),Z745,Z745⟩,⟨(R u68 Z1860 68),Z5657,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2744 117),(R (R Z7171 u64 64) u111 111),(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3806⟩,⟨⟨(R u53 Z1027 53),(R (R Z5035 u15 15) u109 109),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u56 Z2046 56),(R Z5821 u109 109),(R u56 Z2046 56),(R u56 Z2046 56)⟩,⟨(R u121 Z2945 121),(R Z7432 u24 24),(R u121 Z2945 121),(R u121 Z2945 121)⟩,(R Z4046 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z4076 u15 15),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u53 Z1043 53),(R Z5045 u15 15),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z2065,Z5838,Z2065,Z2065⟩,⟨(R u60 (R u57 Z2950 57) 60),(R (R Z7449 u46 46) u110 110),(R u60 (R u57 Z2950 57) 60),(R u60 (R u57 Z2950 57) 60)⟩⟩,⟨⟨(R u65 Z219 65),Z4493,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R (R (R u27 Z1364 27) u28 28) u59 59),(R Z5192 u86 86),(R (R (R u27 Z1364 27) u28 28) u59 59),(R (R (R u27 Z1364 27) u28 28) u59 59)⟩,⟨Z2243,(R (R (R Z6518 u28 28) u46 46) u110 110),Z2243,Z2243⟩,⟨Z3317,(R (R Z7679 u24 24) u111 111),Z3317,Z3317⟩⟩,⟨⟨(R Z491 u78 78),(R (R Z4761 u78 78) u86 86),(R Z491 u78 78),(R Z491 u78 78)⟩,⟨(R (R u32 (R (R Z1628 u24 24) u28 28) 32) u64 64),Z5383,(R (R u32 (R (R Z1628 u24 24) u28 28) 32) u64 64),(R (R u32 (R (R Z1628 u24 24) u28 28) 32) u64 64)⟩,⟨Z2576,(R (R Z6844 u46 46) u110 110),Z2576,Z2576⟩,⟨Z3594,(R Z7834 u111 111),Z3594,Z3594⟩⟩,⟨⟨(R Z755 u111 111),(R Z4875 u78 78),(R Z755 u111 111),(R Z755 u111 111)⟩,⟨(R u53 Z1874 53),Z5667,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2751 117),(R Z7204 u28 28),(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3828⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4156 u86 86),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1153 u24 24),(R Z5082 u86 86),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u121 Z2119 121),Z6094,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z3039 121),(R (R (R Z7508 u24 24) u46 46) u110 110),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z322,Z4564,Z322,Z322⟩,⟨Z1478,(R Z5247 u87 87),Z1478,Z1478⟩,⟨(R Z2292 u124 124),(R (R Z6658 u46 46) u110 110),(R Z2292 u124 124),(R Z2292 u124 124)⟩,⟨Z3376,(R Z7700 u28 28),Z3376,Z3376⟩⟩,⟨⟨(R u68 Z577 68),(R (R Z4783 u78 78) u87 87),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1734,Z5523,Z1734,Z1734⟩,⟨(R Z2634 u59 59),Z6969,(R Z2634 u59 59),(R Z2634 u59 59)⟩,Z3674⟩,⟨⟨(R u1 Z814 1),(R (R (R Z4904 u15 15) u86 86) u87 87),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1937,Z5700,Z1937,Z1937⟩,⟨(R (R Z2805 u86 86) u120 120),Z7252,(R (R Z2805 u86 86) u120 120),(R (R Z2805 u86 86) u120 120)⟩,Z3863⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z4230 u87 87),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u121 Z1271 121),(R (R Z5130 u86 86) u109 109),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2178,Z6274,Z2178,Z2178⟩,⟨(R Z3180 u64 64),(R (R Z7637 u24 24) u28 28),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u68 Z371 68),Z4673,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1508,(R Z5275 u87 87),Z1508,Z1508⟩,⟨Z2413,Z6732,Z2413,Z2413⟩,⟨Z3446,(R (R Z7737 u46 46) u110 110),Z3446,Z3446⟩⟩,⟨⟨Z639,(R (R Z4818 u78 78) u109 109),Z639,Z639⟩,⟨Z1787,Z5545,Z1787,Z1787⟩,⟨(R u60 (R u56 Z2683 56) 60),(R (R Z7035 u64 64) u111 111),(R u60 (R u56 Z2683 56) 60),(R u60 (R u56 Z2683 56) 60)⟩,Z3729⟩,⟨⟨Z914,(R Z4951 u15 15),Z914,Z914⟩,⟨Z1977,Z5752,Z1977,Z1977⟩,⟨(R u56 Z2871 56),(R (R Z7342 u24 24) u64 64),(R u56 Z2871 56),(R u56 Z2871 56)⟩,Z3885⟩⟩,⟨⟨⟨(R u68 Z171 68),Z4388,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1326,(R Z5159 u86 86),Z1326,Z1326⟩,⟨(R Z2213 u59 59),(R (R Z6434 u46 46) u110 110),(R Z2213 u59 59),(R Z2213 u59 59)⟩,⟨(R Z3235 u64 64),(R (R Z7657 u24 24) u111 111),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4741 u15 15) u78 78),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R (R Z1552 u78 78) u86 86) u96 96),(R Z5302 u87 87),(R (R (R Z1552 u78 78) u86 86) u96 96),(R (R (R Z1552 u78 78) u86 86) u96 96)⟩,⟨Z2499,(R (R Z6789 u46 46) u110 110),Z2499,Z2499⟩,⟨Z3534,Z7797,Z3534,Z3534⟩⟩,⟨⟨(R Z675 u46 46),(R Z4850 u78 78),(R Z675 u46 46),(R Z675 u46 46)⟩,⟨(R u4 Z1831 4),Z5567,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2731 53),(R Z7118 u28 28),(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3775⟩,⟨⟨(R u68 Z1002 68),(R (R Z5004 u15 15) u109 109),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z2026,(R Z5791 u109 109),Z2026,Z2026⟩,⟨(R u121 Z2933 121),(R (R (R Z7394 u46 46) u64 64) u110 110),(R u121 Z2933 121),(R u121 Z2933 121)⟩,(R Z4012 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4092 u15 15) u109 109),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1084,(R (R Z5061 u86 86) u87 87),Z1084,Z1084⟩,⟨(R Z2081 u120 120),Z5855,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u57 Z2954 57),Z7468,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z248,Z4520,Z248,Z248⟩,⟨(R (R (R Z1443 u91 91) u96 96) u124 124),(R Z5206 u87 87),(R (R (R Z1443 u91 91) u96 96) u124 124),(R (R (R Z1443 u91 91) u96 96) u124 124)⟩,⟨(R u60 Z2258 60),(R (R Z6530 u28 28) u64 64),(R u60 Z2258 60),(R u60 Z2258 60)⟩,⟨Z3331,(R (R (R Z7683 u24 24) u46 46) u110 110),Z3331,Z3331⟩⟩,⟨⟨Z523,(R (R Z4767 u78 78) u86 86),Z523,Z523⟩,⟨(R (R u32 (R (R Z1632 u24 24) u28 28) 32) u64 64),(R Z5395 u109 109),(R (R u32 (R (R Z1632 u24 24) u28 28) 32) u64 64),(R (R u32 (R (R Z1632 u24 24) u28 28) 32) u64 64)⟩,⟨Z2597,Z6872,Z2597,Z2597⟩,⟨Z3614,(R (R Z7841 u64 64) u111 111),Z3614,Z3614⟩⟩,⟨⟨(R u32 Z770 32),(R (R Z4881 u78 78) u109 109),(R u32 Z770 32),(R u32 Z770 32)⟩,⟨(R u53 Z1885 53),Z5674,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u56 (R u53 Z2755 53) 56),(R (R (R Z7234 u24 24) u46 46) u110 110),(R u56 (R u53 Z2755 53) 56),(R u56 (R u53 Z2755 53) 56)⟩,Z3832⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z4182 u86 86),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R (R (R Z1231 u86 86) u87 87) u120 120),(R Z5104 u86 86),(R (R (R Z1231 u86 86) u87 87) u120 120),(R (R (R Z1231 u86 86) u87 87) u120 120)⟩,⟨Z2136,Z6146,Z2136,Z2136⟩,⟨(R (R u60 (R (R Z3075 u28 28) u59 59) 60) u64 64),(R (R Z7567 u24 24) u28 28),(R (R u60 (R (R Z3075 u28 28) u59 59) 60) u64 64),(R (R u60 (R (R Z3075 u28 28) u59 59) 60) u64 64)⟩⟩,⟨⟨(R Z333 u87 87),Z4586,(R Z333 u87 87),(R Z333 u87 87)⟩,⟨Z1485,(R Z5256 u87 87),Z1485,Z1485⟩,⟨(R Z2316 u46 46),(R (R Z6674 u46 46) u110 110),(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3386,(R Z7712 u28 28),Z3386,Z3386⟩⟩,⟨⟨(R u68 Z586 68),(R Z4789 u78 78),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1746,Z5530,Z1746,Z1746⟩,⟨Z2660,(R (R Z6979 u24 24) u111 111),Z2660,Z2660⟩,Z3684⟩,⟨⟨(R u65 Z849 65),(R (R (R Z4913 u15 15) u86 86) u109 109),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1950 u46 46),Z5712,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u56 (R u53 Z2809 53) 56),(R (R Z7279 u46 46) u110 110),(R u56 (R u53 Z2809 53) 56),(R u56 (R u53 Z2809 53) 56)⟩,Z3873⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z4246 u87 87),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1288,(R Z5136 u86 86),Z1288,Z1288⟩,⟨(R Z2185 u110 110),Z6329,(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨Z3195,(R (R Z7641 u24 24) u28 28),Z3195,Z3195⟩⟩,⟨⟨(R u68 Z378 68),Z4690,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u32 Z1512 32),(R Z5280 u87 87),(R u32 Z1512 32),(R u32 Z1512 32)⟩,⟨Z2454,Z6740,Z2454,Z2454⟩,⟨Z3458,(R (R Z7755 u46 46) u110 110),Z3458,Z3458⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R Z4824 u78 78),(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨Z1803,(R Z5551 u109 109),Z1803,Z1803⟩,⟨(R (R Z2714 u120 120) u124 124),Z7058,(R (R Z2714 u120 120) u124 124),(R (R Z2714 u120 120) u124 124)⟩,Z3738⟩,⟨⟨(R u27 Z928 27),(R Z4972 u15 15),(R u27 Z928 27),(R u27 Z928 27)⟩,⟨Z1995,(R Z5761 u109 109),Z1995,Z1995⟩,⟨(R (R u56 (R Z2884 u24 24) 56) u64 64),(R (R Z7352 u28 28) u64 64),(R (R u56 (R Z2884 u24 24) 56) u64 64),(R (R u56 (R Z2884 u24 24) 56) u64 64)⟩,(R (R Z3980 u78 78) u86 86)⟩⟩,⟨⟨⟨Z175,Z4398,Z175,Z175⟩,⟨Z1331,(R (R Z5166 u86 86) u109 109),Z1331,Z1331⟩,⟨Z2223,(R Z6457 u24 24),Z2223,Z2223⟩,⟨Z3246,(R (R (R Z7663 u24 24) u46 46) u110 110),Z3246,Z3246⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4745 u15 15) u78 78),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u32 Z1557 32),Z5335,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R (R Z2503 u110 110) u111 111),(R Z6820 u24 24),(R (R Z2503 u110 110) u111 111),(R (R Z2503 u110 110) u111 111)⟩,⟨Z3563,(R (R (R Z7814 u46 46) u64 64) u110 110),Z3563,Z3563⟩⟩,⟨⟨Z733,(R Z4854 u78 78),Z733,Z733⟩,⟨(R u4 Z1838 4),Z5575,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2737 117),Z7135,(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3784⟩,⟨⟨(R u68 Z1010 68),(R Z5014 u15 15),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z2030,Z5800,Z2030,Z2030⟩,⟨(R u121 Z2938 121),(R (R Z7423 u24 24) u28 28),(R u121 Z2938 121),(R u121 Z2938 121)⟩,(R Z4025 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4116 u15 15),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1099 u24 24),(R (R Z5066 u86 86) u87 87),(R Z1099 u24 24),(R Z1099 u24 24)⟩,⟨(R u57 Z2089 57),Z6002,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2978 121),(R (R Z7479 u46 46) u110 110),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R Z277 u86 86),Z4530,(R Z277 u86 86),(R Z277 u86 86)⟩,⟨Z1469,(R Z5225 u87 87),Z1469,Z1469⟩,⟨Z2270,(R (R Z6586 u46 46) u110 110),Z2270,Z2270⟩,⟨Z3351,(R (R Z7687 u24 24) u64 64),Z3351,Z3351⟩⟩,⟨⟨(R Z543 u91 91),(R (R Z4773 u78 78) u87 87),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R u65 Z1692 65),Z5402,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2606,(R (R (R Z6880 u46 46) u64 64) u110 110),Z2606,Z2606⟩,⟨Z3619,(R Z7848 u64 64),Z3619,Z3619⟩⟩,⟨⟨(R Z780 u15 15),(R Z4887 u78 78),(R Z780 u15 15),(R Z780 u15 15)⟩,⟨(R u117 Z1900 117),(R Z5680 u109 109),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u53 Z2759 53),(R Z7240 u28 28),(R u53 Z2759 53),(R u53 Z2759 53)⟩,Z3839⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z4206 u87 87),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1235,(R Z5108 u86 86),Z1235,Z1235⟩,⟨(R Z2157 u46 46),Z6182,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7578 u28 28),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u4 Z341 4),Z4603,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1497,(R Z5261 u87 87),Z1497,Z1497⟩,⟨Z2321,(R (R (R Z6690 u46 46) u110 110) u111 111),Z2321,Z2321⟩,⟨Z3417,(R (R Z7720 u28 28) u111 111),Z3417,Z3417⟩⟩,⟨⟨(R u68 Z592 68),(R Z4793 u78 78),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1760,(R Z5534 u109 109),Z1760,Z1760⟩,⟨Z2666,(R (R Z6989 u28 28) u111 111),Z2666,Z2666⟩,Z3696⟩,⟨⟨Z864,(R (R Z4920 u15 15) u86 86),Z864,Z864⟩,⟨Z1963,(R Z5725 u109 109),Z1963,Z1963⟩,⟨(R u53 Z2819 53),Z7297,(R u53 Z2819 53),(R u53 Z2819 53)⟩,Z3877⟩⟩,⟨⟨⟨(R u68 Z163 68),Z4260,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R Z1311 u28 28),(R Z5146 u86 86),(R Z1311 u28 28),(R Z1311 u28 28)⟩,⟨Z2189,Z6374,Z2189,Z2189⟩,⟨Z3206,(R Z7645 u24 24),Z3206,Z3206⟩⟩,⟨⟨(R u1 Z389 1),Z4705,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u32 Z1516 32),(R (R Z5286 u87 87) u109 109),(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨Z2472,Z6764,Z2472,Z2472⟩,⟨Z3472,(R (R Z7764 u46 46) u110 110),Z3472,Z3472⟩⟩,⟨⟨Z655,(R Z4840 u78 78),Z655,Z655⟩,⟨Z1815,Z5557,Z1815,Z1815⟩,⟨(R (R Z2718 u120 120) u124 124),Z7072,(R (R Z2718 u120 120) u124 124),(R (R Z2718 u120 120) u124 124)⟩,Z3754⟩,⟨⟨(R Z967 u91 91),(R Z4991 u15 15),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z2004,Z5769,Z2004,Z2004⟩,⟨(R u57 Z2918 57),(R (R Z7373 u46 46) u110 110),(R u57 Z2918 57),(R u57 Z2918 57)⟩,(R Z3988 u78 78)⟩⟩,⟨⟨⟨(R u65 Z202 65),Z4418,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1337,(R Z5172 u86 86),Z1337,Z1337⟩,⟨Z2235,(R (R Z6481 u24 24) u111 111),Z2235,Z2235⟩,⟨(R Z3261 u111 111),(R (R Z7670 u24 24) u111 111),(R Z3261 u111 111),(R Z3261 u111 111)⟩⟩,⟨⟨Z459,(R (R (R Z4751 u78 78) u86 86) u87 87),Z459,Z459⟩,⟨(R u27 Z1564 27),(R Z5355 u109 109),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R (R Z6826 u24 24) u111 111),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3570,Z7821,Z3570,Z3570⟩⟩,⟨⟨Z739,(R Z4861 u78 78),Z739,Z739⟩,⟨(R u68 Z1854 68),Z5586,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2741 117),(R (R (R Z7167 u46 46) u110 110) u111 111),(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3791⟩,⟨⟨(R u68 Z1016 68),(R Z5022 u15 15),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u56 Z2038 56),Z5809,(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨(R u121 Z2942 121),(R Z7429 u24 24),(R u121 Z2942 121),(R u121 Z2942 121)⟩,(R Z4029 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4126 u86 86),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1143,(R (R Z5072 u86 86) u87 87),Z1143,Z1143⟩,⟨(R u57 Z2100 57),Z6034,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 Z2982 121),(R (R (R Z7485 u46 46) u64 64) u110 110),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R Z302 u15 15),Z4548,(R Z302 u15 15),(R Z302 u15 15)⟩,⟨Z1473,(R Z5229 u87 87),Z1473,Z1473⟩,⟨Z2281,(R (R Z6638 u46 46) u110 110),Z2281,Z2281⟩,⟨Z3359,(R (R (R Z7693 u28 28) u46 46) u110 110),Z3359,Z3359⟩⟩,⟨⟨(R u4 Z555 4),(R (R Z4777 u78 78) u87 87),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u65 Z1703 65),Z5411,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2610,(R Z6934 u24 24),Z2610,Z2610⟩,⟨Z3641,(R (R Z7852 u64 64) u111 111),Z3641,Z3641⟩⟩,⟨⟨(R Z806 u78 78),(R Z4893 u78 78),(R Z806 u78 78),(R Z806 u78 78)⟩,⟨(R u117 Z1913 117),Z5691,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2763 53),(R (R (R Z7244 u28 28) u46 46) u110 110),(R u53 Z2763 53),(R u53 Z2763 53)⟩,Z3859⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z4214 u87 87),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u57 Z1253 57),(R Z5114 u86 86),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2166,(R Z6222 u111 111),Z2166,Z2166⟩,⟨(R u121 (R u117 Z3142 117) 121),(R (R (R Z7627 u46 46) u110 110) u111 111),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u68 Z361 68),Z4620,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u32 Z1501 32),(R Z5268 u87 87),(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨Z2406,(R (R (R Z6700 u46 46) u64 64) u110 110),Z2406,Z2406⟩,⟨Z3427,(R (R (R Z7728 u28 28) u46 46) u110 110),Z3427,Z3427⟩⟩,⟨⟨Z619,(R Z4814 u78 78),Z619,Z619⟩,⟨Z1764,Z5541,Z1764,Z1764⟩,⟨(R u60 (R u56 Z2671 56) 60),(R Z7026 u64 64),(R u60 (R u56 Z2671 56) 60),(R u60 (R u56 Z2671 56) 60)⟩,Z3716⟩,⟨⟨Z899,(R (R Z4931 u15 15) u87 87),Z899,Z899⟩,⟨(R Z1972 u110 110),Z5733,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u117 Z2843 117),(R Z7334 u24 24),(R u117 Z2843 117),(R u117 Z2843 117)⟩,Z3881⟩⟩,⟨⟨⟨(R u68 Z167 68),Z4306,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1319,(R Z5152 u86 86),Z1319,Z1319⟩,⟨Z2198,Z6394,Z2198,Z2198⟩,⟨Z3211,(R Z7650 u24 24),Z3211,Z3211⟩⟩,⟨⟨(R u1 Z402 1),(R (R Z4735 u15 15) u78 78),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R (R (R Z1547 u78 78) u86 86) u96 96),(R Z5296 u87 87),(R (R (R Z1547 u78 78) u86 86) u96 96),(R (R (R Z1547 u78 78) u86 86) u96 96)⟩,⟨(R Z2479 u64 64),(R Z6781 u24 24),(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3527,(R (R Z7787 u46 46) u110 110),Z3527,Z3527⟩⟩,⟨⟨Z663,(R Z4844 u78 78),Z663,Z663⟩,⟨(R u4 Z1822 4),(R Z5561 u109 109),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2725 53),(R Z7109 u24 24),(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3760⟩,⟨⟨(R u4 Z973 4),(R Z4995 u15 15),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z2016,Z5777,Z2016,Z2016⟩,⟨(R (R u57 Z2929 57) u59 59),(R Z7387 u64 64),(R (R u57 Z2929 57) u59 59),(R (R u57 Z2929 57) u59 59)⟩,(R Z4008 u78 78)⟩⟩,⟨⟨⟨(R u65 Z212 65),Z4478,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u27 Z1352 27),(R Z5178 u86 86),(R u27 Z1352 27),(R u27 Z1352 27)⟩,⟨Z2239,(R Z6495 u28 28),Z2239,Z2239⟩,⟨(R (R Z3313 u96 96) u124 124),(R (R Z7675 u24 24) u111 111),(R (R Z3313 u96 96) u124 124),(R (R Z3313 u96 96) u124 124)⟩⟩,⟨⟨Z476,(R (R Z4757 u78 78) u86 86),Z476,Z476⟩,⟨Z1595,Z5372,Z1595,Z1595⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6831 u28 28),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3577,(R (R (R Z7829 u46 46) u64 64) u110 110),Z3577,Z3577⟩⟩,⟨⟨Z748,(R Z4867 u78 78),Z748,Z748⟩,⟨(R u68 Z1862 68),Z5663,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2745 117),(R Z7190 u24 24),(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3809⟩,⟨⟨(R u53 Z1032 53),(R Z5036 u15 15),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z2052,(R Z5822 u109 109),Z2052,Z2052⟩,⟨Z2946,(R Z7434 u28 28),Z2946,Z2946⟩,(R Z4048 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),(R Z4080 u15 15),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u117 Z1067 117),(R Z5049 u15 15),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R Z2077 u120 120),Z5842,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u57 Z2951 57),Z7456,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z225,Z4506,Z225,Z225⟩,⟨(R (R (R u27 Z1366 27) u28 28) u59 59),(R Z5194 u87 87),(R (R (R u27 Z1366 27) u28 28) u59 59),(R (R (R u27 Z1366 27) u28 28) u59 59)⟩,⟨(R u60 Z2245 60),(R (R (R Z6519 u28 28) u46 46) u110 110),(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨Z3319,(R Z7680 u24 24),Z3319,Z3319⟩⟩,⟨⟨(R Z492 u78 78),(R (R Z4762 u78 78) u86 86),(R Z492 u78 78),(R Z492 u78 78)⟩,⟨(R (R u32 (R Z1629 u28 28) 32) u64 64),Z5388,(R (R u32 (R Z1629 u28 28) 32) u64 64),(R (R u32 (R Z1629 u28 28) 32) u64 64)⟩,⟨Z2581,(R (R Z6852 u46 46) u110 110),Z2581,Z2581⟩,⟨Z3595,(R (R (R Z7837 u46 46) u110 110) u111 111),Z3595,Z3595⟩⟩,⟨⟨(R Z756 u111 111),(R (R Z4876 u78 78) u109 109),(R Z756 u111 111),(R Z756 u111 111)⟩,⟨(R u53 Z1879 53),Z5670,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2752 117),Z7220,(R u117 Z2752 117),(R u117 Z2752 117)⟩,Z3829⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4166 u86 86),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1154 u24 24),(R Z5086 u86 86),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u121 Z2123 121),Z6106,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u60 Z3066 60),(R Z7510 u24 24),(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨(R Z328 u87 87),Z4566,(R Z328 u87 87),(R Z328 u87 87)⟩,⟨Z1479,(R Z5248 u87 87),Z1479,Z1479⟩,⟨(R Z2293 u124 124),(R Z6661 u111 111),(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨Z3382,(R (R (R Z7701 u28 28) u46 46) u110 110),Z3382,Z3382⟩⟩,⟨⟨(R u68 Z580 68),(R Z4785 u78 78),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1736,(R Z5524 u109 109),Z1736,Z1736⟩,⟨(R Z2635 u59 59),(R Z6972 u24 24),(R Z2635 u59 59),(R Z2635 u59 59)⟩,Z3675⟩,⟨⟨(R u65 Z840 65),(R (R Z4907 u15 15) u86 86),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1945 u46 46),(R Z5709 u109 109),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨Z2806,(R (R Z7253 u46 46) u110 110),Z2806,Z2806⟩,Z3864⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z4233 u87 87),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u121 Z1279 121),(R Z5131 u86 86),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2182,(R (R Z6278 u46 46) u110 110),Z2182,Z2182⟩,⟨(R (R Z3181 u46 46) u64 64),(R (R Z7638 u24 24) u28 28),(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨(R u68 Z372 68),Z4674,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1509,(R (R Z5277 u87 87) u109 109),Z1509,Z1509⟩,⟨Z2415,Z6733,Z2415,Z2415⟩,⟨Z3454,(R (R Z7744 u46 46) u110 110),Z3454,Z3454⟩⟩,⟨⟨(R (R Z647 u78 78) u109 109),(R Z4819 u78 78),(R (R Z647 u78 78) u109 109),(R (R Z647 u78 78) u109 109)⟩,⟨Z1789,Z5546,Z1789,Z1789⟩,⟨(R u60 (R u56 Z2684 56) 60),(R Z7036 u64 64),(R u60 (R u56 Z2684 56) 60),(R u60 (R u56 Z2684 56) 60)⟩,Z3733⟩,⟨⟨(R Z916 u86 86),(R Z4967 u15 15),(R Z916 u86 86),(R Z916 u86 86)⟩,⟨Z1982,(R Z5753 u109 109),Z1982,Z1982⟩,⟨(R (R u56 Z2880 56) u64 64),(R Z7343 u28 28),(R (R u56 Z2880 56) u64 64),(R (R u56 Z2880 56) u64 64)⟩,Z3886⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z4392 u109 109),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1327,(R Z5160 u86 86),Z1327,Z1327⟩,⟨(R Z2215 u59 59),Z6442,(R Z2215 u59 59),(R Z2215 u59 59)⟩,⟨(R Z3237 u59 59),(R Z7658 u24 24),(R Z3237 u59 59),(R Z3237 u59 59)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4742 u15 15) u78 78),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1553,(R Z5305 u87 87),Z1553,Z1553⟩,⟨Z2500,Z6798,Z2500,Z2500⟩,⟨Z3536,Z7801,Z3536,Z3536⟩⟩,⟨⟨(R Z677 u46 46),(R (R Z4851 u78 78) u109 109),(R Z677 u46 46),(R Z677 u46 46)⟩,⟨(R u4 Z1834 4),Z5570,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2732 53),(R (R (R Z7124 u28 28) u46 46) u110 110),(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3776⟩,⟨⟨(R u68 Z1004 68),(R Z5005 u15 15),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R Z2027 u111 111),(R Z5794 u109 109),(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨(R u121 Z2934 121),(R Z7411 u24 24),(R u121 Z2934 121),(R u121 Z2934 121)⟩,(R Z4016 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4101 u15 15),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1093,(R (R Z5062 u86 86) u87 87),Z1093,Z1093⟩,⟨(R Z2082 u120 120),Z5856,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u57 Z2955 57),(R Z7471 u111 111),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z249,(R Z4522 u109 109),Z249,Z249⟩,⟨(R (R (R Z1445 u91 91) u96 96) u124 124),(R Z5207 u87 87),(R (R (R Z1445 u91 91) u96 96) u124 124),(R (R (R Z1445 u91 91) u96 96) u124 124)⟩,⟨(R u60 Z2259 60),Z6550,(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨Z3337,(R (R (R (R Z7684 u24 24) u46 46) u64 64) u110 110),Z3337,Z3337⟩⟩,⟨⟨Z526,(R (R Z4768 u78 78) u87 87),Z526,Z526⟩,⟨Z1659,(R Z5396 u109 109),Z1659,Z1659⟩,⟨Z2598,(R (R Z6874 u46 46) u110 110),Z2598,Z2598⟩,⟨Z3615,(R (R (R Z7843 u46 46) u110 110) u111 111),Z3615,Z3615⟩⟩,⟨⟨(R u32 Z772 32),(R (R Z4882 u78 78) u109 109),(R u32 Z772 32),(R u32 Z772 32)⟩,⟨(R u53 Z1887 53),Z5675,(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨(R u56 (R u53 Z2756 53) 56),(R Z7236 u24 24),(R u56 (R u53 Z2756 53) 56),(R u56 (R u53 Z2756 53) 56)⟩,Z3833⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z4188 u86 86),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R (R (R (R Z1232 u86 86) u87 87) u96 96) u120 120),(R Z5105 u86 86),(R (R (R (R Z1232 u86 86) u87 87) u96 96) u120 120),(R (R (R (R Z1232 u86 86) u87 87) u96 96) u120 120)⟩,⟨Z2138,Z6150,Z2138,Z2138⟩,⟨(R (R u60 (R (R Z3077 u28 28) u59 59) 60) u64 64),(R Z7569 u24 24),(R (R u60 (R (R Z3077 u28 28) u59 59) 60) u64 64),(R (R u60 (R (R Z3077 u28 28) u59 59) 60) u64 64)⟩⟩,⟨⟨Z334,(R Z4590 u109 109),Z334,Z334⟩,⟨Z1487,(R Z5258 u87 87),Z1487,Z1487⟩,⟨(R Z2318 u46 46),(R Z6678 u111 111),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3390,(R Z7713 u28 28),Z3390,Z3390⟩⟩,⟨⟨(R u68 Z587 68),(R Z4790 u78 78),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1749,Z5531,Z1749,Z1749⟩,⟨Z2661,(R Z6980 u24 24),Z2661,Z2661⟩,Z3686⟩,⟨⟨(R u65 Z851 65),(R (R Z4914 u15 15) u86 86),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1951,Z5719,Z1951,Z1951⟩,⟨(R u56 (R u53 Z2810 53) 56),(R Z7280 u111 111),(R u56 (R u53 Z2810 53) 56),(R u56 (R u53 Z2810 53) 56)⟩,Z3874⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z4249 u87 87),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1296,(R Z5137 u86 86),Z1296,Z1296⟩,⟨Z2186,(R (R Z6334 u46 46) u110 110),Z2186,Z2186⟩,⟨Z3197,(R (R (R Z7642 u24 24) u28 28) u64 64),Z3197,Z3197⟩⟩,⟨⟨(R u68 Z379 68),Z4692,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u32 Z1513 32),(R Z5283 u87 87),(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨Z2459,(R (R Z6744 u46 46) u110 110),Z2459,Z2459⟩,⟨Z3469,(R (R Z7759 u46 46) u110 110),Z3469,Z3469⟩⟩,⟨⟨(R Z651 u109 109),(R Z4825 u78 78),(R Z651 u109 109),(R Z651 u109 109)⟩,⟨Z1808,Z5552,Z1808,Z1808⟩,⟨(R Z2715 u120 120),(R (R Z7064 u46 46) u110 110),(R Z2715 u120 120),(R Z2715 u120 120)⟩,Z3739⟩,⟨⟨(R u27 Z935 27),(R Z4974 u15 15),(R u27 Z935 27),(R u27 Z935 27)⟩,⟨Z1998,(R Z5763 u109 109),Z1998,Z1998⟩,⟨(R (R u56 (R Z2885 u24 24) 56) u64 64),Z7353,(R (R u56 (R Z2885 u24 24) 56) u64 64),(R (R u56 (R Z2885 u24 24) 56) u64 64)⟩,(R (R Z3982 u78 78) u87 87)⟩⟩,⟨⟨⟨(R u1 Z176 1),Z4400,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1333,(R (R Z5167 u86 86) u109 109),Z1333,Z1333⟩,⟨Z2224,(R Z6474 u24 24),Z2224,Z2224⟩,⟨(R Z3258 u111 111),(R Z7665 u24 24),(R Z3258 u111 111),(R Z3258 u111 111)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4746 u15 15) u78 78),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u32 (R u27 Z1558 27) 32),Z5338,(R u32 (R u27 Z1558 27) 32),(R u32 (R u27 Z1558 27) 32)⟩,⟨(R (R Z2504 u110 110) u111 111),(R Z6822 u24 24),(R (R Z2504 u110 110) u111 111),(R (R Z2504 u110 110) u111 111)⟩,⟨Z3564,(R (R Z7816 u64 64) u111 111),Z3564,Z3564⟩⟩,⟨⟨Z734,(R Z4857 u78 78),Z734,Z734⟩,⟨(R u68 Z1848 68),Z5576,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2738 117),(R (R Z7148 u46 46) u110 110),(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3786⟩,⟨⟨(R u68 Z1012 68),(R Z5019 u15 15),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z2032,Z5801,Z2032,Z2032⟩,⟨(R u121 Z2939 121),(R Z7424 u24 24),(R u121 Z2939 121),(R u121 Z2939 121)⟩,(R Z4026 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4118 u15 15),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1100 u24 24),(R (R Z5067 u86 86) u87 87),(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨(R u57 Z2091 57),Z6010,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u121 Z2979 121),(R Z7480 u111 111),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R (R Z279 u78 78) u86 86),Z4533,(R (R Z279 u78 78) u86 86),(R (R Z279 u78 78) u86 86)⟩,⟨Z1470,(R Z5226 u87 87),Z1470,Z1470⟩,⟨Z2272,(R (R Z6614 u46 46) u110 110),Z2272,Z2272⟩,⟨Z3352,(R Z7688 u28 28),Z3352,Z3352⟩⟩,⟨⟨(R Z544 u91 91),(R (R Z4774 u78 78) u87 87),(R Z544 u91 91),(R Z544 u91 91)⟩,⟨(R u65 Z1694 65),Z5403,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2607,(R (R Z6882 u64 64) u111 111),Z2607,Z2607⟩,⟨Z3620,(R (R (R Z7849 u46 46) u110 110) u111 111),Z3620,Z3620⟩⟩,⟨⟨Z791,(R Z4888 u78 78),Z791,Z791⟩,⟨(R u117 Z1903 117),(R Z5682 u109 109),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2760 53),(R Z7241 u28 28),(R u53 Z2760 53),(R u53 Z2760 53)⟩,Z3841⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z4210 u87 87),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u57 (R u27 Z1239 27) 57),(R Z5109 u86 86),(R u57 (R u27 Z1239 27) 57),(R u57 (R u27 Z1239 27) 57)⟩,⟨(R Z2159 u46 46),Z6206,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7582 u28 28),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u4 Z345 4),Z4613,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1498,(R Z5262 u87 87),Z1498,Z1498⟩,⟨Z2402,(R (R Z6694 u46 46) u110 110),Z2402,Z2402⟩,⟨Z3422,(R Z7721 u28 28),Z3422,Z3422⟩⟩,⟨⟨Z599,(R Z4794 u78 78),Z599,Z599⟩,⟨Z1761,Z5535,Z1761,Z1761⟩,⟨(R u56 Z2667 56),(R (R Z7018 u46 46) u110 110),(R u56 Z2667 56),(R u56 Z2667 56)⟩,Z3708⟩,⟨⟨Z882,(R (R Z4923 u15 15) u87 87),Z882,Z882⟩,⟨Z1966,(R Z5727 u109 109),Z1966,Z1966⟩,⟨(R u53 Z2820 53),(R (R Z7303 u46 46) u110 110),(R u53 Z2820 53),(R u53 Z2820 53)⟩,Z3878⟩⟩,⟨⟨⟨(R u68 Z164 68),Z4274,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1315,(R (R Z5149 u86 86) u109 109),Z1315,Z1315⟩,⟨Z2193,Z6378,Z2193,Z2193⟩,⟨(R Z3207 u110 110),(R Z7646 u24 24),(R Z3207 u110 110),(R Z3207 u110 110)⟩⟩,⟨⟨(R u1 Z392 1),Z4730,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1519,(R (R Z5287 u87 87) u109 109),Z1519,Z1519⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z6767 u24 24),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3475,(R (R (R Z7765 u46 46) u64 64) u110 110),Z3475,Z3475⟩⟩,⟨⟨Z657,(R (R Z4841 u78 78) u109 109),Z657,Z657⟩,⟨Z1816,Z5558,Z1816,Z1816⟩,⟨(R u53 Z2721 53),Z7073,(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3756⟩,⟨⟨(R (R Z968 u87 87) u91 91),(R Z4992 u15 15),(R (R Z968 u87 87) u91 91),(R (R Z968 u87 87) u91 91)⟩,⟨Z2007,Z5772,Z2007,Z2007⟩,⟨(R u57 Z2926 57),Z7381,(R u57 Z2926 57),(R u57 Z2926 57)⟩,(R Z3994 u78 78)⟩⟩,⟨⟨⟨(R u65 Z206 65),Z4420,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1338,(R Z5173 u86 86),Z1338,Z1338⟩,⟨(R Z2236 u111 111),(R Z6486 u24 24),(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R Z3263 u111 111),(R (R Z7672 u24 24) u64 64),(R Z3263 u111 111),(R Z3263 u111 111)⟩⟩,⟨⟨Z461,(R (R Z4752 u78 78) u86 86),Z461,Z461⟩,⟨(R u27 Z1566 27),Z5356,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z6827 u24 24),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3572,(R Z7822 u64 64),Z3572,Z3572⟩⟩,⟨⟨Z742,(R Z4862 u78 78),Z742,Z742⟩,⟨(R u68 Z1857 68),Z5653,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2742 117),(R (R Z7168 u46 46) u110 110),(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3801⟩,⟨⟨Z1018,(R Z5023 u15 15),Z1018,Z1018⟩,⟨(R u56 Z2040 56),Z5816,(R u56 Z2040 56),(R u56 Z2040 56)⟩,⟨(R u121 Z2943 121),(R (R (R Z7430 u24 24) u46 46) u110 110),(R u121 Z2943 121),(R u121 Z2943 121)⟩,(R Z4032 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4136 u86 86),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1146,(R Z5074 u86 86),Z1146,Z1146⟩,⟨(R u57 Z2102 57),(R Z6058 u28 28),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R Z2998 u124 124),(R (R Z7487 u64 64) u111 111),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R Z303 u15 15),Z4550,(R Z303 u15 15),(R Z303 u15 15)⟩,⟨Z1474,(R Z5230 u87 87),Z1474,Z1474⟩,⟨(R Z2289 u124 124),(R Z6642 u111 111),(R Z2289 u124 124),(R Z2289 u124 124)⟩,⟨Z3372,(R (R Z7696 u28 28) u64 64),Z3372,Z3372⟩⟩,⟨⟨(R u4 Z557 4),(R (R Z4778 u78 78) u87 87),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1706,Z5417,Z1706,Z1706⟩,⟨Z2611,Z6940,Z2611,Z2611⟩,Z3644⟩,⟨⟨(R (R Z807 u78 78) u96 96),(R Z4896 u78 78),(R (R Z807 u78 78) u96 96),(R (R Z807 u78 78) u96 96)⟩,⟨(R Z1919 u109 109),Z5692,(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u117 Z2784 117),(R (R Z7245 u28 28) u111 111),(R u117 Z2784 117),(R u117 Z2784 117)⟩,Z3860⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z4218 u87 87),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u57 Z1254 57),(R Z5127 u86 86),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2171,Z6226,Z2171,Z2171⟩,⟨(R u121 (R u117 Z3149 117) 121),(R (R Z7633 u24 24) u28 28),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u68 Z365 68),(R Z4629 u109 109),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u32 Z1502 32),(R (R Z5269 u87 87) u109 109),(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨Z2407,Z6716,Z2407,Z2407⟩,⟨Z3441,(R (R (R (R Z7729 u28 28) u46 46) u64 64) u110 110),Z3441,Z3441⟩⟩,⟨⟨(R Z620 u15 15),(R Z4815 u78 78),(R Z620 u15 15),(R Z620 u15 15)⟩,⟨Z1765,Z5542,Z1765,Z1765⟩,⟨(R u56 Z2672 56),(R Z7028 u111 111),(R u56 Z2672 56),(R u56 Z2672 56)⟩,Z3719⟩,⟨⟨Z905,(R (R Z4935 u15 15) u87 87),Z905,Z905⟩,⟨(R Z1974 u110 110),Z5736,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u117 Z2844 117),(R (R (R Z7339 u24 24) u46 46) u110 110),(R u117 Z2844 117),(R u117 Z2844 117)⟩,Z3882⟩⟩,⟨⟨⟨(R u68 Z168 68),Z4376,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1320,(R Z5156 u86 86),Z1320,Z1320⟩,⟨Z2207,(R Z6402 u24 24),Z2207,Z2207⟩,⟨(R (R Z3232 u59 59) u64 64),(R (R Z7651 u24 24) u64 64),(R (R Z3232 u59 59) u64 64),(R (R Z3232 u59 59) u64 64)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4737 u15 15) u78 78),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1548 u86 86) u96 96),(R Z5297 u87 87),(R (R Z1548 u86 86) u96 96),(R (R Z1548 u86 86) u96 96)⟩,⟨(R (R Z2480 u46 46) u64 64),Z6783,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3528,(R (R (R Z7791 u46 46) u110 110) u111 111),Z3528,Z3528⟩⟩,⟨⟨Z664,(R Z4847 u78 78),Z664,Z664⟩,⟨(R u4 Z1825 4),(R Z5564 u109 109),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2726 53),(R (R (R Z7114 u24 24) u46 46) u110 110),(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3761⟩,⟨⟨(R u4 Z980 4),(R Z4996 u15 15),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z2022,Z5778,Z2022,Z2022⟩,⟨(R u121 Z2930 121),(R (R Z7388 u46 46) u110 110),(R u121 Z2930 121),(R u121 Z2930 121)⟩,(R Z4009 u78 78)⟩⟩,⟨⟨⟨(R u65 Z213 65),(R Z4482 u109 109),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u27 Z1355 27),(R Z5181 u86 86),(R u27 Z1355 27),(R u27 Z1355 27)⟩,⟨(R Z2240 u111 111),(R Z6497 u28 28),(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨(R (R Z3314 u96 96) u120 120),(R Z7676 u24 24),(R (R Z3314 u96 96) u120 120),(R (R Z3314 u96 96) u120 120)⟩⟩,⟨⟨Z482,(R (R Z4758 u78 78) u86 86),Z482,Z482⟩,⟨(R (R (R Z1600 u87 87) u91 91) u96 96),(R Z5374 u109 109),(R (R (R Z1600 u87 87) u91 91) u96 96),(R (R (R Z1600 u87 87) u91 91) u96 96)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R (R Z6835 u28 28) u46 46) u110 110),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3589,(R (R Z7831 u64 64) u111 111),Z3589,Z3589⟩⟩,⟨⟨Z752,(R (R Z4868 u78 78) u109 109),Z752,Z752⟩,⟨(R u68 Z1863 68),(R Z5664 u109 109),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2747 117),(R Z7191 u28 28),(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3823⟩,⟨⟨(R u53 Z1036 53),(R Z5037 u15 15),(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨Z2058,(R Z5823 u109 109),Z2058,Z2058⟩,⟨(R u60 (R u57 Z2947 57) 60),(R Z7438 u28 28),(R u60 (R u57 Z2947 57) 60),(R u60 (R u57 Z2947 57) 60)⟩,(R (R Z4052 u15 15) u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z4084 u15 15),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u117 Z1069 117),(R (R Z5057 u86 86) u87 87),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R Z2079 u120 120),Z5845,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u57 Z2952 57),(R (R Z7457 u46 46) u110 110),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z228,Z4514,Z228,Z228⟩,⟨(R (R Z1441 u91 91) u96 96),(R (R Z5200 u87 87) u109 109),(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨(R u60 Z2248 60),(R Z6526 u28 28),(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨Z3323,(R (R Z7681 u24 24) u64 64),Z3323,Z3323⟩⟩,⟨⟨Z493,(R (R Z4763 u78 78) u86 86),Z493,Z493⟩,⟨(R (R u32 (R Z1630 u24 24) 32) u64 64),Z5389,(R (R u32 (R Z1630 u24 24) 32) u64 64),(R (R u32 (R Z1630 u24 24) 32) u64 64)⟩,⟨Z2582,(R (R Z6859 u46 46) u110 110),Z2582,Z2582⟩,⟨Z3596,(R (R Z7838 u46 46) u110 110),Z3596,Z3596⟩⟩,⟨⟨(R Z757 u111 111),(R (R Z4877 u78 78) u109 109),(R Z757 u111 111),(R Z757 u111 111)⟩,⟨(R u53 Z1881 53),Z5671,(R u53 Z1881 53),(R u53 Z1881 53)⟩,⟨Z2753,Z7225,Z2753,Z2753⟩,Z3830⟩⟩,⟨⟨⟨Z35,(R Z4168 u86 86),Z35,Z35⟩,⟨(R (R (R Z1229 u86 86) u87 87) u96 96),(R Z5087 u86 86),(R (R (R Z1229 u86 86) u87 87) u96 96),(R (R (R Z1229 u86 86) u87 87) u96 96)⟩,⟨(R u121 Z2125 121),(R Z6126 u28 28),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R (R u60 (R Z3073 u59 59) 60) u64 64),(R Z7512 u28 28),(R (R u60 (R Z3073 u59 59) 60) u64 64),(R (R u60 (R Z3073 u59 59) 60) u64 64)⟩⟩,⟨⟨(R Z330 u87 87),Z4569,(R Z330 u87 87),(R Z330 u87 87)⟩,⟨Z1481,(R Z5249 u87 87),Z1481,Z1481⟩,⟨(R Z2294 u124 124),(R Z6662 u111 111),(R Z2294 u124 124),(R Z2294 u124 124)⟩,⟨Z3384,(R (R Z7704 u28 28) u64 64),Z3384,Z3384⟩⟩,⟨⟨(R u68 Z581 68),(R Z4787 u78 78),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1743,Z5525,Z1743,Z1743⟩,⟨(R Z2639 u59 59),(R Z6976 u24 24),(R Z2639 u59 59),(R Z2639 u59 59)⟩,Z3679⟩,⟨⟨(R u65 Z843 65),(R (R Z4911 u15 15) u86 86),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1948 u46 46),Z5710,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u56 (R u53 Z2807 53) 56),(R Z7254 u111 111),(R u56 (R u53 Z2807 53) 56),(R u56 (R u53 Z2807 53) 56)⟩,Z3866⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4234 u87 87),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u121 Z1280 121),(R Z5132 u86 86),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2183 u110 110),Z6286,(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨(R (R Z3182 u46 46) u64 64),(R (R (R (R Z7639 u24 24) u28 28) u46 46) u110 110),(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨(R u68 Z373 68),Z4676,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1510,(R Z5278 u87 87),Z1510,Z1510⟩,⟨Z2418,Z6738,Z2418,Z2418⟩,⟨Z3455,Z7749,Z3455,Z3455⟩⟩,⟨⟨(R (R Z648 u78 78) u109 109),(R Z4820 u78 78),(R (R Z648 u78 78) u109 109),(R (R Z648 u78 78) u109 109)⟩,⟨Z1797,Z5549,Z1797,Z1797⟩,⟨Z2696,(R Z7042 u28 28),Z2696,Z2696⟩,Z3735⟩,⟨⟨Z917,(R Z4969 u15 15),Z917,Z917⟩,⟨Z1984,Z5755,Z1984,Z1984⟩,⟨(R (R u56 (R Z2881 u24 24) 56) u64 64),(R Z7345 u28 28),(R (R u56 (R Z2881 u24 24) 56) u64 64),(R (R u56 (R Z2881 u24 24) 56) u64 64)⟩,Z3954⟩⟩,⟨⟨⟨(R u68 Z173 68),Z4394,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1328,(R Z5163 u86 86),Z1328,Z1328⟩,⟨Z2217,(R (R Z6450 u24 24) u28 28),Z2217,Z2217⟩,⟨Z3242,(R (R Z7659 u24 24) u64 64),Z3242,Z3242⟩⟩,⟨⟨(R u65 Z427 65),(R (R (R Z4743 u15 15) u78 78) u109 109),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u32 (R u27 Z1554 27) 32),(R Z5312 u87 87),(R u32 (R u27 Z1554 27) 32),(R u32 (R u27 Z1554 27) 32)⟩,⟨(R (R Z2501 u110 110) u111 111),(R (R Z6818 u24 24) u28 28),(R (R Z2501 u110 110) u111 111),(R (R Z2501 u110 110) u111 111)⟩,⟨Z3538,Z7806,Z3538,Z3538⟩⟩,⟨⟨(R Z678 u46 46),(R Z4852 u78 78),(R Z678 u46 46),(R Z678 u46 46)⟩,⟨(R u4 Z1836 4),Z5571,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2735 53),Z7128,(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3778⟩,⟨⟨(R u68 Z1006 68),(R Z5011 u15 15),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R Z2028 u111 111),(R Z5795 u109 109),(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨(R u121 Z2936 121),Z7418,(R u121 Z2936 121),(R u121 Z2936 121)⟩,(R (R Z4020 u78 78) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4104 u15 15),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1097 u24 24),(R (R Z5064 u86 86) u87 87),(R Z1097 u24 24),(R Z1097 u24 24)⟩,⟨Z2083,Z5862,Z2083,Z2083⟩,⟨(R u57 Z2956 57),(R (R Z7475 u46 46) u110 110),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z250,(R Z4524 u109 109),Z250,Z250⟩,⟨(R (R Z1446 u96 96) u124 124),(R Z5223 u87 87),(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨Z2264,(R (R Z6553 u46 46) u110 110),Z2264,Z2264⟩,⟨Z3339,(R (R Z7685 u24 24) u111 111),Z3339,Z3339⟩⟩,⟨⟨Z532,(R (R Z4770 u78 78) u87 87),Z532,Z532⟩,⟨(R u1 Z1663 1),Z5397,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2599,(R (R (R Z6878 u46 46) u110 110) u111 111),Z2599,Z2599⟩,⟨Z3616,(R (R Z7844 u46 46) u110 110),Z3616,Z3616⟩⟩,⟨⟨(R u32 Z774 32),(R Z4883 u78 78),(R u32 Z774 32),(R u32 Z774 32)⟩,⟨(R u53 Z1888 53),Z5678,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u56 (R u53 Z2757 53) 56),(R (R Z7237 u24 24) u64 64),(R u56 (R u53 Z2757 53) 56),(R u56 (R u53 Z2757 53) 56)⟩,Z3835⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z4190 u87 87),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R (R (R Z1233 u87 87) u96 96) u120 120),(R Z5106 u86 86),(R (R (R Z1233 u87 87) u96 96) u120 120),(R (R (R Z1233 u87 87) u96 96) u120 120)⟩,⟨Z2140,(R (R Z6153 u46 46) u110 110),Z2140,Z2140⟩,⟨(R (R u60 (R Z3078 u28 28) 60) u64 64),(R (R (R Z7574 u24 24) u46 46) u110 110),(R (R u60 (R Z3078 u28 28) 60) u64 64),(R (R u60 (R Z3078 u28 28) 60) u64 64)⟩⟩,⟨⟨(R u4 Z335 4),Z4598,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1495,(R Z5259 u87 87),Z1495,Z1495⟩,⟨(R Z2319 u46 46),Z6682,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3412,(R (R Z7715 u28 28) u111 111),Z3412,Z3412⟩⟩,⟨⟨(R u68 Z589 68),(R (R Z4791 u78 78) u109 109),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1752,Z5532,Z1752,Z1752⟩,⟨Z2663,(R Z6985 u28 28),Z2663,Z2663⟩,Z3689⟩,⟨⟨(R u65 Z854 65),(R (R Z4915 u15 15) u86 86),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1954,Z5720,Z1954,Z1954⟩,⟨(R u53 Z2817 53),(R (R (R Z7289 u46 46) u64 64) u110 110),(R u53 Z2817 53),(R u53 Z2817 53)⟩,Z3875⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4250 u87 87),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1305,(R Z5142 u86 86),Z1305,Z1305⟩,⟨(R Z2187 u110 110),Z6350,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨Z3199,(R Z7643 u24 24),Z3199,Z3199⟩⟩,⟨⟨Z384,Z4701,Z384,Z384⟩,⟨(R u32 Z1514 32),(R Z5284 u87 87),(R u32 Z1514 32),(R u32 Z1514 32)⟩,⟨Z2461,(R Z6752 u24 24),Z2461,Z2461⟩,⟨Z3470,(R Z7760 u111 111),Z3470,Z3470⟩⟩,⟨⟨Z653,(R Z4838 u78 78),Z653,Z653⟩,⟨Z1813,Z5553,Z1813,Z1813⟩,⟨(R Z2716 u124 124),(R Z7070 u24 24),(R Z2716 u124 124),(R Z2716 u124 124)⟩,Z3741⟩,⟨⟨(R (R Z964 u87 87) u91 91),(R Z4977 u15 15),(R (R Z964 u87 87) u91 91),(R (R Z964 u87 87) u91 91)⟩,⟨Z2001,(R Z5766 u109 109),Z2001,Z2001⟩,⟨(R u57 Z2916 57),(R (R Z7358 u46 46) u110 110),(R u57 Z2916 57),(R u57 Z2916 57)⟩,(R (R Z3984 u78 78) u87 87)⟩⟩,⟨⟨⟨(R u1 Z180 1),Z4414,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1335,(R (R Z5170 u86 86) u109 109),Z1335,Z1335⟩,⟨Z2225,(R (R (R Z6477 u24 24) u46 46) u110 110),Z2225,Z2225⟩,⟨Z3259,(R (R Z7666 u24 24) u64 64),Z3259,Z3259⟩⟩,⟨⟨Z436,(R (R Z4749 u15 15) u78 78),Z436,Z436⟩,⟨(R u32 (R u27 Z1560 27) 32),Z5339,(R u32 (R u27 Z1560 27) 32),(R u32 (R u27 Z1560 27) 32)⟩,⟨(R Z2505 u111 111),(R Z6823 u24 24),(R Z2505 u111 111),(R Z2505 u111 111)⟩,⟨Z3566,(R (R Z7819 u46 46) u110 110),Z3566,Z3566⟩⟩,⟨⟨Z736,(R Z4858 u78 78),Z736,Z736⟩,⟨(R u68 Z1851 68),Z5579,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2739 117),(R (R Z7159 u46 46) u110 110),(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z3787⟩,⟨⟨(R u68 Z1013 68),(R Z5020 u15 15),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u56 Z2033 56),Z5802,(R u56 Z2033 56),(R u56 Z2033 56)⟩,⟨(R u121 Z2940 121),(R Z7425 u24 24),(R u121 Z2940 121),(R u121 Z2940 121)⟩,(R Z4027 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4120 u15 15),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1101,(R (R Z5068 u86 86) u87 87),Z1101,Z1101⟩,⟨(R u57 Z2093 57),(R (R Z6014 u46 46) u110 110),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u121 Z2980 121),(R (R (R Z7483 u46 46) u110 110) u111 111),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R (R Z280 u78 78) u86 86),Z4536,(R (R Z280 u78 78) u86 86),(R (R Z280 u78 78) u86 86)⟩,⟨Z1471,(R (R Z5227 u87 87) u109 109),Z1471,Z1471⟩,⟨Z2275,Z6630,Z2275,Z2275⟩,⟨Z3353,(R Z7689 u28 28),Z3353,Z3353⟩⟩,⟨⟨(R u4 Z548 4),(R (R Z4775 u78 78) u87 87),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u65 Z1698 65),Z5407,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2608,(R Z6914 u111 111),Z2608,Z2608⟩,⟨Z3633,(R (R (R (R Z7850 u46 46) u64 64) u110 110) u111 111),Z3633,Z3633⟩⟩,⟨⟨Z793,(R Z4889 u78 78),Z793,Z793⟩,⟨(R u117 Z1907 117),(R Z5686 u109 109),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2761 53),(R Z7242 u28 28),(R u53 Z2761 53),(R u53 Z2761 53)⟩,Z3854⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z4212 u87 87),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u57 Z1242 57),(R Z5110 u86 86),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2161 u46 46),Z6214,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7603,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u4 Z347 4),Z4615,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1499,(R Z5263 u87 87),Z1499,Z1499⟩,⟨Z2403,(R (R (R Z6698 u46 46) u64 64) u110 110),Z2403,Z2403⟩,⟨Z3424,(R (R (R Z7723 u28 28) u46 46) u110 110),Z3424,Z3424⟩⟩,⟨⟨Z609,(R Z4797 u78 78),Z609,Z609⟩,⟨Z1762,Z5537,Z1762,Z1762⟩,⟨(R u60 Z2668 60),(R Z7021 u64 64),(R u60 Z2668 60),(R u60 Z2668 60)⟩,Z3710⟩,⟨⟨Z888,(R (R (R Z4929 u15 15) u87 87) u109 109),Z888,Z888⟩,⟨Z1969,(R Z5730 u109 109),Z1969,Z1969⟩,⟨(R u53 Z2821 53),Z7330,(R u53 Z2821 53),(R u53 Z2821 53)⟩,Z3879⟩⟩,⟨⟨⟨(R u68 Z165 68),Z4290,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1316,(R Z5150 u86 86),Z1316,Z1316⟩,⟨Z2194,Z6382,Z2194,Z2194⟩,⟨(R Z3208 u110 110),(R (R (R Z7648 u24 24) u46 46) u110 110),(R Z3208 u110 110),(R Z3208 u110 110)⟩⟩,⟨⟨(R u1 Z395 1),(R (R (R Z4733 u15 15) u78 78) u86 86),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1520,(R (R Z5290 u87 87) u109 109),Z1520,Z1520⟩,⟨(R (R Z2477 u46 46) u64 64),Z6769,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3491,(R (R Z7783 u46 46) u110 110),Z3491,Z3491⟩⟩,⟨⟨Z658,(R Z4842 u78 78),Z658,Z658⟩,⟨Z1817,(R Z5559 u109 109),Z1817,Z1817⟩,⟨(R u53 Z2722 53),(R (R Z7078 u46 46) u110 110),(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3758⟩,⟨⟨(R (R Z969 u87 87) u91 91),(R Z4993 u15 15),(R (R Z969 u87 87) u91 91),(R (R Z969 u87 87) u91 91)⟩,⟨Z2010,Z5773,Z2010,Z2010⟩,⟨(R u57 Z2927 57),(R (R Z7384 u46 46) u110 110),(R u57 Z2927 57),(R u57 Z2927 57)⟩,(R Z3996 u78 78)⟩⟩,⟨⟨⟨(R u65 Z207 65),Z4470,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1339,(R Z5176 u86 86),Z1339,Z1339⟩,⟨(R Z2237 u111 111),(R (R Z6489 u24 24) u64 64),(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨Z3293,(R Z7673 u24 24),Z3293,Z3293⟩⟩,⟨⟨Z462,(R (R Z4754 u78 78) u86 86),Z462,Z462⟩,⟨Z1568,Z5362,Z1568,Z1568⟩,⟨(R u57 (R u53 Z2525 53) 57),(R (R Z6828 u24 24) u64 64),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3574,(R Z7824 u111 111),Z3574,Z3574⟩⟩,⟨⟨Z743,(R Z4863 u78 78),Z743,Z743⟩,⟨(R u68 Z1859 68),(R Z5655 u109 109),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2743 117),(R (R (R Z7169 u46 46) u64 64) u110 110),(R u117 Z2743 117),(R u117 Z2743 117)⟩,Z3803⟩,⟨⟨Z1023,(R Z5028 u15 15),Z1023,Z1023⟩,⟨(R u56 Z2044 56),(R Z5818 u109 109),(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u121 Z2944 121),(R (R Z7431 u24 24) u111 111),(R u121 Z2944 121),(R u121 Z2944 121)⟩,(R Z4044 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4148 u86 86),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1151 u24 24),(R (R Z5080 u86 86) u109 109),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R u121 Z2112 121),Z6082,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z3036 121),(R (R Z7501 u24 24) u28 28),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R Z306 u15 15),Z4552,(R Z306 u15 15),(R Z306 u15 15)⟩,⟨Z1475,(R Z5233 u87 87),Z1475,Z1475⟩,⟨Z2290,Z6646,Z2290,Z2290⟩,⟨Z3373,(R Z7697 u28 28),Z3373,Z3373⟩⟩,⟨⟨(R u4 Z564 4),(R (R Z4779 u78 78) u87 87),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1712,Z5521,Z1712,Z1712⟩,⟨Z2613,(R Z6943 u111 111),Z2613,Z2613⟩,Z3671⟩,⟨⟨(R (R Z808 u78 78) u96 96),(R Z4897 u78 78),(R (R Z808 u78 78) u96 96),(R (R Z808 u78 78) u96 96)⟩,⟨Z1924,Z5693,Z1924,Z1924⟩,⟨(R u117 Z2785 117),(R Z7246 u28 28),(R u117 Z2785 117),(R u117 Z2785 117)⟩,Z3861⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R Z4222 u87 87) u109 109),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u121 Z1268 121),(R Z5128 u86 86),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2176,(R Z6246 u24 24),Z2176,Z2176⟩,⟨Z3158,(R (R Z7634 u24 24) u28 28),Z3158,Z3158⟩⟩,⟨⟨(R u68 Z366 68),Z4653,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u32 Z1503 32),(R Z5270 u87 87),(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨Z2409,(R Z6719 u24 24),Z2409,Z2409⟩,⟨Z3443,(R (R (R Z7731 u28 28) u64 64) u111 111),Z3443,Z3443⟩⟩,⟨⟨(R Z621 u15 15),(R Z4816 u78 78),(R Z621 u15 15),(R Z621 u15 15)⟩,⟨Z1771,(R Z5543 u109 109),Z1771,Z1771⟩,⟨(R u56 Z2673 56),(R (R (R Z7031 u46 46) u110 110) u111 111),(R u56 Z2673 56),(R u56 Z2673 56)⟩,Z3722⟩,⟨⟨(R Z911 u86 86),(R (R Z4936 u15 15) u87 87),(R Z911 u86 86),(R Z911 u86 86)⟩,⟨(R Z1975 u110 110),Z5737,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u117 Z2846 117),(R (R Z7340 u24 24) u111 111),(R u117 Z2846 117),(R u117 Z2846 117)⟩,Z3883⟩⟩,⟨⟨⟨(R u68 Z169 68),Z4380,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1322,(R (R Z5157 u86 86) u109 109),Z1322,Z1322⟩,⟨(R Z2210 u59 59),Z6422,(R Z2210 u59 59),(R Z2210 u59 59)⟩,⟨(R (R Z3233 u59 59) u64 64),(R Z7655 u24 24),(R (R Z3233 u59 59) u64 64),(R (R Z3233 u59 59) u64 64)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4739 u15 15) u78 78),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1549 u78 78) u96 96),(R Z5298 u87 87),(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨Z2497,Z6784,Z2497,Z2497⟩,⟨Z3530,(R (R (R Z7793 u46 46) u64 64) u110 110),Z3530,Z3530⟩⟩,⟨⟨Z666,(R Z4848 u78 78),Z666,Z666⟩,⟨(R u4 Z1827 4),(R Z5565 u109 109),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2728 53),(R Z7116 u24 24),(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3762⟩,⟨⟨(R u4 Z986 4),(R Z5001 u15 15),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R Z2024 u111 111),Z5781,(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨(R u121 Z2931 121),(R (R (R Z7392 u46 46) u110 110) u111 111),(R u121 Z2931 121),(R u121 Z2931 121)⟩,(R Z4010 u78 78)⟩⟩,⟨⟨⟨(R u65 Z214 65),Z4486,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u27 Z1358 27),(R Z5182 u86 86),(R u27 Z1358 27),(R u27 Z1358 27)⟩,⟨(R Z2241 u111 111),(R Z6514 u28 28),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R (R (R Z3315 u96 96) u120 120) u124 124),(R (R Z7677 u24 24) u64 64),(R (R (R Z3315 u96 96) u120 120) u124 124),(R (R (R Z3315 u96 96) u120 120) u124 124)⟩⟩,⟨⟨(R Z487 u78 78),(R (R Z4759 u78 78) u86 86),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R (R (R Z1601 u87 87) u91 91) u96 96),Z5381,(R (R (R Z1601 u87 87) u91 91) u96 96),(R (R (R Z1601 u87 87) u91 91) u96 96)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R (R Z6838 u28 28) u64 64),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3591,(R Z7832 u64 64),Z3591,Z3591⟩⟩,⟨⟨(R Z753 u111 111),(R Z4869 u78 78),(R Z753 u111 111),(R Z753 u111 111)⟩,⟨(R u68 Z1864 68),Z5665,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2748 117),Z7197,(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3826⟩,⟨⟨(R u53 Z1038 53),(R Z5041 u15 15),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z2060,(R Z5830 u109 109),Z2060,Z2060⟩,⟨(R u60 (R u57 Z2948 57) 60),(R (R (R Z7440 u28 28) u46 46) u110 110),(R u60 (R u57 Z2948 57) 60),(R u60 (R u57 Z2948 57) 60)⟩,(R (R Z4056 u15 15) u87 87)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28816 ok28816)
