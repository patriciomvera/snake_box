import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s35146 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3440987) (lf 96767090343958) (lf 90117)) (node (lf 29140078338083) (lf 125353251864672) (lf 29140078338083) (lf 29140078338083)) (node (lf 5973352521) (lf 119854284357678) (lf 5973352521) (lf 5973352521)) (node (lf 7584210991) (lf 1135033558256894048) (lf 7584210991) (lf 7584210991))) (node (node (lf 7379454317793767374980) (lf 8926167047) (lf 140749300875302) (lf 7379454317793767374980)) (node (lf 1351139264859242508) (lf 1135006072748081204) (lf 1351139264859242508) (lf 1351139264859242508)) (node (lf 62128917192781) (lf 9371972909123995729972) (lf 62128917192781) (lf 62128917192781)) (node (lf 17114783927) (lf 124807187480602) (lf 17114783927) (lf 17114783927))) (node (node (lf 46732801122323) (lf 100064484048942) (lf 118759873036376) (lf 46732801122323)) (node (lf 31339772796951) (lf 102258474074156) (lf 31339772796951) (lf 31339772796951)) (node (lf 14564384969) (lf 8486421110491804434490) (lf 14564384969) (lf 14564384969)) (node (lf 3195139) (lf 15235268796) (lf 3195139) (lf 3195139))) (node (node (lf 14698373275) (lf 102263641866298) (lf 14698373275) (lf 14698373275)) (node (lf 16980091061) (lf 1035947767908483116) (lf 16980091061) (lf 16980091061)) (node (lf 128108608413863) (lf 9371972922318135263308) (lf 128108608413863) (lf 128108608413863)) (node (lf 3440943) (lf 140752253452300) (lf 3440943) (lf 3440943)))) (node (node (node (lf 1335435) (lf 3506533) (lf 936845489851727898) (lf 1335435)) (node (lf 56628003282983) (lf 1144039658604183652) (lf 56628003282983) (lf 56628003282983)) (node (lf 6107521035) (lf 7527091336166825705524) (lf 6107521035) (lf 6107521035)) (node (lf 958515) (lf 124806382059532) (lf 958515) (lf 958515))) (node (node (lf 13624369291) (lf 10604306516) (lf 12617908318) (lf 13624369291)) (node (lf 3691421747) (lf 102265185370170) (lf 3691421747) (lf 3691421747)) (node (lf 14430134467) (lf 918834385179476022) (lf 14430134467) (lf 14430134467)) (node (lf 17248887001) (lf 124809335013408) (lf 17248887001) (lf 17248887001))) (node (node (lf 100615985504407) (lf 138547391594542) (lf 1153049061244076102) (lf 100615985504407)) (node (lf 105015642841239) (lf 98962489376812) (lf 105015642841239) (lf 105015642841239)) (node (lf 1126020317460381850) (lf 9298122885732774887482) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3195149) (lf 127558584090728) (lf 3195149) (lf 3195149))) (node (node (lf 14832607387) (lf 112159112200268) (lf 14832607387) (lf 14832607387)) (node (lf 1597507) (lf 1144052852273938476) (lf 1597507) (lf 1597507)) (node (lf 15638257865) (lf 125351037239380) (lf 15638257865) (lf 15638257865)) (node (lf 3440955) (lf 882802293517877262) (lf 3440955) (lf 3440955)))) (node (node (node (lf 188423) (lf 3375473) (lf 140749300826144) (lf 188423)) (node (lf 7046766631) (lf 100066161770540) (lf 7046766631) (lf 7046766631)) (node (lf 12248998395249496195084) (lf 837768494254080052) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 2056419) (lf 103363623280654) (lf 2056419) (lf 2056419))) (node (node (lf 1140973581) (lf 10604306544) (lf 1044943977013116998) (lf 1140973581)) (node (lf 12550824099) (lf 10603987028) (lf 12550824099) (lf 12550824099)) (node (lf 65427317923927) (lf 963870382258569270) (lf 65427317923927) (lf 65427317923927)) (node (lf 2056411) (lf 124807187578918) (lf 2056411) (lf 2056411))) (node (node (lf 5972893719) (lf 1026919680013271092) (lf 5972893719) (lf 5972893719)) (node (lf 3825639465) (lf 981886979388424236) (lf 3825639465) (lf 3825639465)) (node (lf 1585320401457315872) (lf 1035930176393625658) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3162391) (lf 15235514462) (lf 3162391) (lf 3162391))) (node (node (lf 990895282853150860) (lf 117656804573268) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 97926681079912863791333380) (lf 1135007169977434158) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1958125) (lf 981902374027870294) (lf 1958125) (lf 1958125)) (node (lf 3342661) (lf 846759203250028564) (lf 3342661) (lf 3342661)))) (node (node (node (lf 598057) (lf 3219847) (lf 120957017243680) (lf 598057)) (node (lf 3154485291) (lf 10603888686) (lf 3154485291) (lf 3154485291)) (node (lf 8707800064226900869260) (lf 8043744285419708792884) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16980549861) (lf 1044959918052671508) (lf 16980549861) (lf 16980549861))) (node (node (lf 7674638256168252850316) (lf 6442811397) (lf 120959031246904) (lf 7674638256168252850316)) (node (lf 99517816152213) (lf 1144034162723766362) (lf 99517816152213) (lf 99517816152213)) (node (lf 1108004270019068102) (lf 1144014369366736950) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 2089087) (lf 124809066709080) (lf 2089087) (lf 2089087))) (node (node (lf 14564139161) (lf 1035927978779656246) (lf 14564139161) (lf 14564139161)) (node (lf 105016045559987) (lf 117653516222508) (lf 105016045559987) (lf 105016045559987)) (node (lf 107598678076771388835266596) (lf 8486466156383682871372) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3195173) (lf 7674566187574735667212) (lf 3195173) (lf 3195173))) (node (node (lf 1318945) (lf 1035945568885194757) (lf 1318945) (lf 1318945)) (node (lf 14430052551) (lf 112157702848558) (lf 14430052551) (lf 14430052551)) (node (lf 8389533805) (lf 1026940568519573594) (lf 8389533805) (lf 8389533805)) (node (lf 3375445) (lf 120958896734228) (lf 3375445) (lf 3375445))))) (node (node (node (node (lf 548871) (lf 3162463) (lf 891816090379272214) (lf 548871)) (node (lf 55528894308389) (lf 126452897726560) (lf 55528894308389) (lf 55528894308389)) (node (lf 14027399367) (lf 138546787385390) (lf 14027399367) (lf 14027399367)) (node (lf 17114718439) (lf 1035953266137808996) (lf 17114718439) (lf 17114718439))) (node (node (lf 2885787659) (lf 10603560967) (lf 104465954111544) (lf 2885787659)) (node (lf 1360147563759878182) (lf 100066162016310) (lf 1360147563759878182) (lf 1360147563759878182)) (node (lf 12396716465226405969936) (lf 1144013269855240244) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 17249001705) (lf 140747823931418) (lf 17249001705) (lf 17249001705))) (node (node (lf 83418980840614172431630340) (lf 112159112134702) (lf 120959568166982) (lf 83418980840614172431630340)) (node (lf 11437233557518980268054) (lf 119852807602220) (lf 11437233557518980268054) (lf 11437233557518980268054)) (node (lf 52232909840411) (lf 981886979388637242) (lf 52232909840411) (lf 52232909840411)) (node (lf 3416479) (lf 114361826566224) (lf 3416479) (lf 3416479))) (node (node (lf 120409073868947) (lf 1035930177802911802) (lf 120409073868947) (lf 120409073868947)) (node (lf 140200551866527) (lf 126450683084844) (lf 140200551866527) (lf 140200551866527)) (node (lf 9076870068535266394278) (lf 1135019264605814860) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3424565) (lf 792716007318929422) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1597603) (lf 3424615) (lf 104466222366746) (lf 1597603)) (node (lf 100616656707747) (lf 1135033558861054054) (lf 100616656707747) (lf 100616656707747)) (node (lf 13758980235) (lf 8412535051706494795828) (lf 13758980235) (lf 13758980235)) (node (lf 811091) (lf 1022435872064864268) (lf 811091) (lf 811091))) (node (node (lf 9887652990688889487364) (lf 117658348478550) (lf 114361961414736) (lf 9887652990688889487364)) (node (lf 3959873587) (lf 1135009371282964538) (lf 3959873587) (lf 3959873587)) (node (lf 981902380672499858) (lf 8412634131997808754742) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 1153056760913527000) (lf 1022408385884373028) (lf 1153056760913527000) (lf 1153056760913527000))) (node (node (lf 118208171532435) (lf 837768495663366196) (lf 120960775340120) (lf 118208171532435)) (node (lf 135801968320663) (lf 837769590141796396) (lf 135801968320663) (lf 135801968320663)) (node (lf 16980353229) (lf 8486484160886587736122) (lf 16980353229) (lf 16980353229)) (node (lf 3326221) (lf 1022435875957178438) (lf 3326221) (lf 3326221))) (node (node (lf 12684894349) (lf 963882476215304199) (lf 12684894349) (lf 12684894349)) (node (lf 13356277955) (lf 1026919677798285358) (lf 13356277955) (lf 13356277955)) (node (lf 1049465172316979368) (lf 139646433230932) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3350935) (lf 1153022669206519822) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1237127) (lf 3482023) (lf 972880884343177248) (lf 1237127)) (node (lf 11342766245) (lf 117658348077100) (lf 11342766245) (lf 11342766245)) (node (lf 121510062301387) (lf 7896125296833490157620) (lf 121510062301387) (lf 121510062301387)) (node (lf 1728691) (lf 124804099981326) (lf 1728691) (lf 1728691))) (node (node (lf 5435957261) (lf 8925855788) (lf 114361021218896) (lf 5435957261)) (node (lf 29140480991253) (lf 139648580960340) (lf 29140480991253) (lf 29140480991253)) (node (lf 103367511432038939215151174) (lf 9298122883533751631926) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1711436586065756268) (lf 124809335062566) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 3825475609) (lf 1035926879402246196) (lf 3825475609) (lf 3825475609)) (node (lf 12416639157) (lf 102262098051116) (lf 12416639157) (lf 12416639157)) (node (lf 843875) (lf 1144016568390123578) (lf 843875) (lf 843875)) (node (lf 3293463) (lf 17181925596) (lf 3293463) (lf 3293463))) (node (node (lf 88521357582479) (lf 9060483156) (lf 88521357582479) (lf 88521357582479)) (node (lf 125907840344261) (lf 963872580610506798) (lf 125907840344261) (lf 125907840344261)) (node (lf 1941675) (lf 1135024762163822678) (lf 1941675) (lf 1941675)) (node (lf 3260743) (lf 990879888884105236) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1384583) (lf 3441021) (lf 120958091558948) (lf 1384583)) (node (lf 3154468899) (lf 125354929586222) (lf 3154468899) (lf 3154468899)) (node (lf 14027415751) (lf 963869283820683316) (lf 14027415751) (lf 14027415751)) (node (lf 8523800679) (lf 124806382141462) (lf 8523800679) (lf 8523800679))) (node (node (lf 1812127763) (lf 125351036813317) (lf 107764891746372) (lf 1812127763)) (node (lf 134702591025317) (lf 138549069316192) (lf 134702591025317) (lf 134702591025317)) (node (lf 1108004270018969750) (lf 9371972910223507357750) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 1720444884832075870) (lf 17181311075) (lf 1720444884832075870) (lf 1720444884832075870))) (node (node (lf 1270046982567772170) (lf 1135007170716205110) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 103916399583387) (lf 7516880940) (lf 103916399583387) (lf 103916399583387)) (node (lf 128108474179749) (lf 981896875395989580) (lf 128108474179749) (lf 128108474179749)) (node (lf 3162407) (lf 7231862344203410636812) (lf 3162407) (lf 3162407))) (node (node (lf 10805829785) (lf 117656804786262) (lf 10805829785) (lf 10805829785)) (node (lf 15503777987) (lf 6443139118) (lf 15503777987) (lf 15503777987)) (node (lf 7315693645) (lf 1026940569324912730) (lf 7315693645) (lf 7315693645)) (node (lf 3539285) (lf 140752253517844) (lf 3539285) (lf 3539285))))) (node (node (node (node (lf 548899) (lf 3408225) (lf 990900779739562006) (lf 548899)) (node (lf 125906229436579) (lf 139646433230853) (lf 125906229436579) (lf 125906229436579)) (node (lf 14564270277) (lf 1144039658134208558) (lf 14564270277) (lf 14564270277)) (node (lf 13577312605488510992464) (lf 1144039658134306916) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 9597722763) (lf 98966650789940) (lf 1044936280431722552) (lf 9597722763)) (node (lf 11142328842320922066958) (lf 1035927980457377846) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 114912656949392) (lf 7896044233139708969014) (lf 114912656949392) (lf 114912656949392)) (node (lf 16577798329) (lf 124806382223392) (lf 16577798329) (lf 16577798329))) (node (node (lf 810731505810817156) (lf 119855827861550) (lf 7674737355146901635140) (lf 810731505810817156)) (node (lf 101717107957911) (lf 138546786975788) (lf 101717107957911) (lf 101717107957911)) (node (lf 12765696388194831515674) (lf 102262098264122) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3383707) (lf 14765490275) (lf 3383707) (lf 3383707))) (node (node (lf 10805797005) (lf 1135009369605242938) (lf 10805797005) (lf 10805797005)) (node (lf 1144019321196298398) (lf 125351842578476) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 62129454243941) (lf 117654187327572) (lf 62129454243941) (lf 62129454243941)) (node (lf 3359031) (lf 792721504877150222) (lf 3359031) (lf 3359031)))) (node (node (node (lf 172037) (lf 3211625) (lf 7305658338692754096160) (lf 172037)) (node (lf 819747502366670982) (lf 1144040758250029158) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 14698504387) (lf 9371765743541136310324) (lf 14698504387) (lf 14698504387)) (node (lf 2023669) (lf 140752723214348) (lf 2023669) (lf 2023669))) (node (node (lf 1171471) (lf 10603986951) (lf 891820490170613828) (lf 1171471)) (node (lf 3959840787) (lf 981896879556739148) (lf 3959840787) (lf 3959840787)) (node (lf 12544308436063486623812) (lf 9371864823832450269238) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 1153056760108089528) (lf 124807187562532) (lf 1153056760108089528) (lf 1153056760108089528))) (node (node (lf 7895918115861830975622) (lf 918833285130780679) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 9076626847213796245654) (lf 100062001020972) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 69825498701911) (lf 1026922976333529146) (lf 69825498701911) (lf 69825498701911)) (node (lf 3260687) (lf 1022435876628267088) (lf 3260687) (lf 3260687))) (node (node (lf 14832279693) (lf 1026932874152804428) (lf 14832279693) (lf 14832279693)) (node (lf 14161633475) (lf 837769590141796398) (lf 14161633475) (lf 14161633475)) (node (lf 892971) (lf 126451354222676) (lf 892971) (lf 892971)) (node (lf 3522881) (lf 1153030365788028942) (lf 3522881) (lf 3522881)))) (node (node (node (lf 204807) (lf 3391859) (lf 7674728328156437577760) (lf 204807)) (node (lf 11879653541) (lf 126454441230380) (lf 11879653541) (lf 11879653541)) (node (lf 114912724033677) (lf 8486421107193269551156) (lf 114912724033677) (lf 114912724033677)) (node (lf 8389566549) (lf 1022405086275698708) (lf 8389566549) (lf 8389566549))) (node (node (lf 11879456911) (lf 100064484048940) (lf 118759067730008) (lf 11879456911)) (node (lf 11363716797751741530148) (lf 117658348290134) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 103367511432038389123694614) (lf 8486484158687564480566) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 208915598835820) (lf 12617908323) (lf 208915598835820) (lf 208915598835820))) (node (node (lf 10805780631) (lf 1144013270325116980) (lf 10805780631) (lf 10805780631)) (node (lf 12416622745) (lf 963882476215304236) (lf 12416622745) (lf 12416622745)) (node (lf 1892579) (lf 1026932871938080844) (lf 1892579) (lf 1892579)) (node (lf 3244315) (lf 792711609138135052) (lf 3244315) (lf 3244315))) (node (node (lf 105014032031895) (lf 8926396500) (lf 105014032031895) (lf 105014032031895)) (node (lf 1026932878448541828) (lf 1035930175722176558) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1958059) (lf 9298185951520720978006) (lf 1958059) (lf 1958059)) (node (lf 3375437) (lf 104465417011220) (lf 3375437) (lf 3375437)))) (node (node (node (lf 1384581) (lf 3359103) (lf 990910676283883556) (lf 1384581)) (node (lf 12550758539) (lf 139648580960302) (lf 12550758539) (lf 12550758539)) (node (lf 16040730767) (lf 981883682330198068) (lf 16040730767) (lf 16040730767)) (node (lf 7986798647) (lf 1022431474689376278) (lf 7986798647) (lf 7986798647))) (node (node (lf 14161191059) (lf 126450682658821) (lf 12752224350) (lf 14161191059)) (node (lf 6936804533563976614036) (lf 1144039660281905252) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 53332287348809) (lf 1135007169977909302) (lf 53332287348809) (lf 53332287348809)) (node (lf 1153061709118619886) (lf 124807187726392) (lf 1153061709118619886) (lf 1153061709118619886))) (node (node (lf 10671579283) (lf 918836587625283642) (lf 10671579283) (lf 10671579283)) (node (lf 9224227824150620029098) (lf 117654187327532) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 9003056068993060733092) (lf 9298140910026889052236) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3326247) (lf 882802293383659532) (lf 3326247) (lf 3326247))) (node (node (lf 2617548835) (lf 119855827910746) (lf 2617548835) (lf 2617548835)) (node (lf 1646665) (lf 139646433132590) (lf 1646665) (lf 1646665)) (node (lf 7315497005) (lf 9298194960918998990938) (lf 7315497005) (lf 7315497005)) (node (lf 3490135) (lf 7674566193072293806102) (lf 3490135) (lf 3490135))))) (node (node (node (node (lf 1138823) (lf 3375461) (lf 990879889286758426) (lf 1138823)) (node (lf 8412526037914533249156) (lf 1035953265466703877) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 15638143177) (lf 138546787516462) (lf 15638143177) (lf 15638143177)) (node (lf 1657386792527921232) (lf 1144052852273938544) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 10403045515) (lf 112160790323276) (lf 108864269058118) (lf 10403045515)) (node (lf 1450128) (lf 918836589168787514) (lf 1450128) (lf 1450128)) (node (lf 6107619411) (lf 8486340043499488362550) (lf 6107619411) (lf 6107619411)) (node (lf 17248985273) (lf 1022424878290599968) (lf 17248985273) (lf 17248985273))) (node (node (lf 84023517546404981246148614) (lf 126450682675205) (lf 120959433162820) (lf 84023517546404981246148614)) (node (lf 101717107859607) (lf 918833285130780716) (lf 101717107859607) (lf 101717107859607)) (node (lf 1126020867820241098) (lf 963872581281824826) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 3260681) (lf 127558584074344) (lf 3260681) (lf 3260681))) (node (node (lf 12684845205) (lf 1144016568860000314) (lf 12684845205) (lf 12684845205)) (node (lf 21475295264) (lf 1135033558256893996) (lf 21475295264) (lf 21475295264)) (node (lf 62129454227497) (lf 1026940568519524436) (lf 62129454227497) (lf 62129454227497)) (node (lf 3277113) (lf 1153011674090078222) (lf 3277113) (lf 3277113)))) (node (node (node (lf 1220741) (lf 3391851) (lf 972874287273410592) (lf 1220741)) (node (lf 1035927981061849222) (lf 1144052852743716988) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 42336231399437) (lf 8043618184630142189620) (lf 42336231399437) (lf 42336231399437)) (node (lf 2007219) (lf 1022407284896333838) (lf 2007219) (lf 2007219))) (node (node (lf 10671497359) (lf 126454441484390) (lf 107763951452228) (lf 10671497359)) (node (lf 12148170899) (lf 112160790151244) (lf 12148170899) (lf 12148170899)) (node (lf 12544308436063486509076) (lf 100063075008566) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 1007707) (lf 140752723410980) (lf 1007707) (lf 1007707))) (node (node (lf 1253401) (lf 963869285229969460) (lf 1253401) (lf 1253401)) (node (lf 3825655861) (lf 1144014369366392876) (lf 3825655861) (lf 3825655861)) (node (lf 53332690018337) (lf 1144016568389992506) (lf 53332690018337) (lf 53332690018337)) (node (lf 3227925) (lf 124809335472216) (lf 3227925) (lf 3227925))) (node (node (lf 990879889287708812) (lf 112159246647372) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 46734412161093) (lf 100062001020974) (lf 46734412161093) (lf 46734412161093)) (node (lf 811083) (lf 139646433362004) (lf 811083) (lf 811083)) (node (lf 3195205) (lf 140747018584078) (lf 3195205) (lf 3195205)))) (node (node (node (lf 335889) (lf 3539315) (lf 8560181050895361425440) (lf 335889)) (node (lf 15637815465) (lf 98966650126382) (lf 15637815465) (lf 15637815465)) (node (lf 121509793800333) (lf 981883680853753908) (lf 121509793800333) (lf 121509793800333)) (node (lf 7852433461) (lf 1022431474555158548) (lf 7852433461) (lf 7852433461))) (node (node (lf 14026940557) (lf 9060384812) (lf 17181671600) (lf 14026940557)) (node (lf 101716973740197) (lf 1026940572411920474) (lf 101716973740197) (lf 101716973740197)) (node (lf 119311441649815) (lf 1026920777310273590) (lf 119311441649815) (lf 119311441649815)) (node (lf 9445872513900345131228) (lf 15235268784) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 12416393365) (lf 100064484294710) (lf 12416393365) (lf 12416393365)) (node (lf 1414197357163462698) (lf 1035940071326973996) (lf 1414197357163462698) (lf 1414197357163462698)) (node (lf 57731139018789) (lf 1144026463994544204) (lf 57731139018789) (lf 57731139018789)) (node (lf 3244321) (lf 7231790286609372577804) (lf 3244321) (lf 3244321))) (node (node (lf 855771900802187414) (lf 981902375571374166) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 12027736542807803314182) (lf 112155823800366) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1663147) (lf 9371981935014948159574) (lf 1663147) (lf 1663147)) (node (lf 3178833) (lf 140749300727828) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1646737) (lf 3473791) (lf 936845490657034278) (lf 1646737)) (node (lf 1351139264859291684) (lf 98966650486836) (lf 1351139264859291684) (lf 1351139264859291684)) (node (lf 130855844003982) (lf 98963563479092) (lf 130855844003982) (lf 130855844003982)) (node (lf 2023639) (lf 1022405086678351898) (lf 2023639) (lf 2023639))) (node (node (lf 12013756563) (lf 139646903238700) (lf 108864268386374) (lf 12013756563)) (node (lf 9002857884217955877012) (lf 138549069316208) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 12691792317210438565912) (lf 7896125300132025040954) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 17249067261) (lf 124809335210040) (lf 17249067261) (lf 17249067261))) (node (node (lf 12550627475) (lf 963872583899070522) (lf 12550627475) (lf 12550627475)) (node (lf 9224227823600260169882) (lf 1135024762163740716) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 108203214782563847118798886) (lf 112157703012428) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3457325) (lf 104466222252044) (lf 3457325) (lf 3457325))) (node (node (lf 11476983971) (lf 1035947770123173978) (lf 11476983971) (lf 11476983971)) (node (lf 7047028807) (lf 117655261069358) (lf 7047028807) (lf 7047028807)) (node (lf 138554371768524) (lf 125351842578528) (lf 138554371768524) (lf 138554371768524)) (node (lf 3277145) (lf 103365905399830) (lf 3277145) (lf 3277145)))))) (node (node (node (node (node (lf 548869) (lf 3473755) (lf 140749300744214) (lf 548869)) (node (lf 55528357404707) (lf 125351037239303) (lf 55528357404707) (lf 55528357404707)) (node (lf 7047094345) (lf 1135026961187029038) (lf 7047094345) (lf 7047094345)) (node (lf 8523735143) (lf 1144040757645852768) (lf 8523735143) (lf 8523735143))) (node (node (lf 1138699) (lf 126452897726469) (lf 1044938478783889446) (lf 1138699)) (node (lf 25841409253391) (lf 1144013272002838580) (lf 25841409253391) (lf 25841409253391)) (node (lf 62128917192777) (lf 1035926877858742324) (lf 62128917192777) (lf 62128917192777)) (node (lf 16577781975) (lf 1022435873004388378) (lf 16577781975) (lf 16577781975))) (node (node (lf 46732801155093) (lf 100059182383111) (lf 14765490270) (lf 46732801155093)) (node (lf 31339772698647) (lf 112155286683692) (lf 31339772698647) (lf 31339772698647)) (node (lf 14564384921) (lf 918836586081779770) (lf 14564384921) (lf 14564384921)) (node (lf 3227907) (lf 107764756799556) (lf 3227907) (lf 3227907))) (node (node (lf 102815008776339) (lf 1026922976333217797) (lf 102815008776339) (lf 102815008776339)) (node (lf 138551150198964) (lf 119854284357676) (lf 138551150198964) (lf 138551150198964)) (node (lf 131407143297191) (lf 1035940071998275660) (lf 131407143297191) (lf 131407143297191)) (node (lf 3457327) (lf 1153049057351761932) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1597579) (lf 3539301) (lf 120958091477018) (lf 1597579)) (node (lf 30239724199971) (lf 126451354222597) (lf 30239724199971) (lf 30239724199971)) (node (lf 12175256454401242972170) (lf 819754093865517108) (lf 12175256454401242972170) (lf 12175256454401242972170)) (node (lf 974947) (lf 103363489062924) (lf 974947) (lf 974947))) (node (node (lf 7453250302387237781643) (lf 117658348077061) (lf 127555966730344) (lf 7453250302387237781643)) (node (lf 3959857203) (lf 1026922980225876026) (lf 3959857203) (lf 3959857203)) (node (lf 14430134419) (lf 7896125297933001785398) (lf 14430134419) (lf 14430134419)) (node (lf 17248886969) (lf 124805307940896) (lf 17248886969) (lf 17248886969))) (node (node (lf 118208171548823) (lf 139646903238702) (lf 990910679236673616) (lf 118208171548823)) (node (lf 100617327796375) (lf 1026919677798285356) (lf 100617327796375) (lf 100617327796375)) (node (lf 139103053766861) (lf 9371909862027747311674) (lf 139103053766861) (lf 139103053766861)) (node (lf 3244301) (lf 1022435875822960708) (lf 3244301) (lf 3244301))) (node (node (lf 10805747853) (lf 112155823800327) (lf 10805747853) (lf 10805747853)) (node (lf 4765294659) (lf 837768490630152238) (lf 4765294659) (lf 4765294659)) (node (lf 15638257833) (lf 126450683084884) (lf 15638257833) (lf 15638257833)) (node (lf 3473723) (lf 120958091378702) (lf 3473723) (lf 3473723)))) (node (node (node (lf 319495) (lf 3408241) (lf 990893083829141536) (lf 319495)) (node (lf 3825541157) (lf 102265185058860) (lf 3825541157) (lf 3825541157)) (node (lf 12249124497688531386380) (lf 9297996781644673400884) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 2056403) (lf 1022431474152505358) (lf 2056403) (lf 2056403))) (node (node (lf 2214731791) (lf 138549069389948) (lf 140750777352262) (lf 2214731791)) (node (lf 12550824083) (lf 126454441230420) (lf 12550824083) (lf 12550824083)) (node (lf 52232775720983) (lf 8412679167994082541622) (lf 52232775720983) (lf 52232775720983)) (node (lf 2056379) (lf 124807321796646) (lf 2056379) (lf 2056379))) (node (node (lf 2214797333) (lf 1026919677798285319) (lf 2214797333) (lf 2214797333)) (node (lf 3825639449) (lf 102261024309292) (lf 3825639449) (lf 3825639449)) (node (lf 1585320401457250336) (lf 9298194943326812946490) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3211543) (lf 127558113624163) (lf 3211543) (lf 3211543))) (node (node (lf 88521357615255) (lf 119852807913477) (lf 88521357615255) (lf 88521357615255)) (node (lf 97926681115941660810297348) (lf 1144014369366392878) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1941731) (lf 9371927891819419615318) (lf 1941731) (lf 1941731)) (node (lf 3162439) (lf 792718206744870932) (lf 3162439) (lf 3162439)))) (node (node (node (lf 79791760605869320014184452) (lf 3375485) (lf 103365905514532) (lf 79791760605869320014184452)) (node (lf 3020251171) (lf 117658348077102) (lf 3020251171) (lf 3020251171)) (node (lf 8707854109071898132620) (lf 963869282746941492) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16980549813) (lf 140752723279892) (lf 16980549813) (lf 16980549813))) (node (node (lf 1204243) (lf 8926265388) (lf 990899682509619256) (lf 1204243)) (node (lf 103916265447589) (lf 125354929586272) (lf 103916265447589) (lf 103916265447589)) (node (lf 972895731106496662) (lf 8486529194683838267446) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 14093884496544902529118) (lf 14765391971) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 1269787) (lf 100064484524086) (lf 1269787) (lf 1269787)) (node (lf 105016045559979) (lf 119852807913516) (lf 105016045559979) (lf 105016045559979)) (node (lf 130307766132901) (lf 963882477960216652) (lf 130307766132901) (lf 130307766132901)) (node (lf 3227941) (lf 990879888347234316) (lf 3227941) (lf 3227941))) (node (node (lf 6509830169) (lf 1035945570965700694) (lf 6509830169) (lf 6509830169)) (node (lf 15503794375) (lf 1135019264605519918) (lf 15503794375) (lf 15503794375)) (node (lf 7584194637) (lf 1035947767908532314) (lf 7584194637) (lf 7584194637)) (node (lf 3424597) (lf 103364025892884) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 155659) (lf 3318163) (lf 972880883672088598) (lf 155659)) (node (lf 55528894341157) (lf 8926396512) (lf 55528894341157) (lf 55528894341157)) (node (lf 14564270279) (lf 139646433230894) (lf 14564270279) (lf 14564270279)) (node (lf 1958119) (lf 9298194966416557129828) (lf 1958119) (lf 1958119))) (node (node (lf 5033271307) (lf 10604306476) (lf 936849889374634040) (lf 5033271307)) (node (lf 11142328842320922066958) (lf 981884784928833590) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 12396716473473078722576) (lf 9372080995515052818484) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 17249001689) (lf 140752723329050) (lf 17249001689) (lf 17249001689))) (node (node (lf 10268876947) (lf 8926167086) (lf 118760007254104) (lf 10268876947)) (node (lf 11437512781245968695334) (lf 6442827820) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 12765696389844703002698) (lf 102261024522298) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3482023) (lf 124808529936464) (lf 3482023) (lf 3482023))) (node (node (lf 120409073868939) (lf 102263507779642) (lf 120409073868939) (lf 120409073868939)) (node (lf 140200551833759) (lf 7516979244) (lf 140200551833759) (lf 140200551833759)) (node (lf 9076843046387410583718) (lf 1144026463994773580) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3473717) (lf 7305586271203111387150) (lf 3473717) (lf 3473717)))) (node (node (node (lf 7158066364012550996100) (lf 3457383) (lf 936852086921494554) (lf 7158066364012550996100)) (node (lf 127004935774371) (lf 1144040757645852677) (lf 127004935774371) (lf 127004935774371)) (node (lf 1663171) (lf 8486322028001467220020) (lf 1663171) (lf 1663171)) (node (lf 811059) (lf 124809334849548) (lf 811059) (lf 811059))) (node (node (lf 9887797105876965343236) (lf 119857371717722) (lf 14765506736) (lf 9887797105876965343236)) (node (lf 3691405347) (lf 1144016570537721914) (lf 3691405347) (lf 3691405347)) (node (lf 48933972369429) (lf 8486421108292781178934) (lf 48933972369429) (lf 48933972369429)) (node (lf 1153056760913526968) (lf 124806382256164) (lf 1153056760913526968) (lf 1153056760913526968))) (node (node (lf 118209782145171) (lf 837768495797583924) (lf 17181671518) (lf 118209782145171)) (node (lf 7010591510958326464662) (lf 918834384642424876) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 138553297944780) (lf 981886980865081402) (lf 138553297944780) (lf 138553297944780)) (node (lf 3162383) (lf 124809335324742) (lf 3162383) (lf 3162383))) (node (node (lf 14832377997) (lf 963882479503720524) (lf 14832377997) (lf 14832377997)) (node (lf 13624713411) (lf 98963563118638) (lf 13624713411) (lf 13624713411)) (node (lf 909421) (lf 125351842578516) (lf 909421) (lf 909421)) (node (lf 3375425) (lf 104466222268430) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1368199) (lf 3506545) (lf 120958896832544) (lf 1368199)) (node (lf 11879653543) (lf 119857371365420) (lf 11879653543) (lf 11879653543)) (node (lf 114912724082829) (lf 8043699249423435006004) (lf 114912724082829) (lf 114912724082829)) (node (lf 9224480056518695862450) (lf 1044959917650018318) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 5436088337) (lf 98959536521221) (lf 1044949474571255888) (lf 5436088337)) (node (lf 31339638464533) (lf 981902377114878038) (lf 31339638464533) (lf 31339638464533)) (node (lf 103367511432038939215151126) (lf 9371909859828724056118) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 208915598884980) (lf 1044959919260631078) (lf 208915598884980) (lf 208915598884980))) (node (node (lf 5972959257) (lf 98963563118597) (lf 5972959257) (lf 5972959257)) (node (lf 12416639145) (lf 1135009369000722476) (lf 12416639145) (lf 12416639145)) (node (lf 811075) (lf 963882476215369804) (lf 811075) (lf 811075)) (node (lf 3326231) (lf 127558583386206) (lf 3326231) (lf 3326231))) (node (node (lf 105014166282391) (lf 125353251864660) (lf 105014166282391) (lf 105014166282391)) (node (lf 918844288368394372) (lf 981886979388424238) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1958115) (lf 1144031961552781398) (lf 1958115) (lf 1958115)) (node (lf 3293511) (lf 792723704303091732) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1646727) (lf 3473789) (lf 140749300858916) (lf 1646727)) (node (lf 3959808043) (lf 126454441230382) (lf 3959808043) (lf 3959808043)) (node (lf 14027415695) (lf 9371909858729212428340) (lf 14027415695) (lf 14027415695)) (node (lf 8523800663) (lf 103364160151574) (lf 8523800663) (lf 8523800663))) (node (node (lf 10134659219) (lf 125353251864620) (lf 108864403374150) (lf 10134659219)) (node (lf 134702591025301) (lf 139648580960352) (lf 134702591025301) (lf 134702591025301)) (node (lf 1108003719927611542) (lf 1035927977370370102) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 14093884496544902529118) (lf 17181728944) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 1270064574753816586) (lf 1144014369836744758) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 105015911276715) (lf 138546787287084) (lf 105015911276715) (lf 105015911276715)) (node (lf 9003074085041039229124) (lf 8412697194487219961932) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3211559) (lf 792724803277864972) (lf 3211559) (lf 3211559))) (node (node (lf 10805829777) (lf 1144031961552699397) (lf 10805829777) (lf 10805829777)) (node (lf 127008023044291) (lf 125351037141038) (lf 127008023044291) (lf 127008023044291)) (node (lf 7315693613) (lf 9298185953719744233562) (lf 7315693613) (lf 7315693613)) (node (lf 3408215) (lf 792718206879088662) (lf 3408215) (lf 3408215))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473761) (lf 120956346155030) (lf 77978150488493595035746308)) (node (lf 125906229469349) (lf 139646903238752) (lf 125906229469349) (lf 125906229469349)) (node (lf 15638012101) (lf 126451354222638) (lf 15638012101) (lf 15638012101)) (node (lf 1657386792662171752) (lf 1135033558256975974) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 10403029131) (lf 100066162417718) (lf 140749837828152) (lf 10403029131)) (node (lf 11879645328) (lf 100066162245686) (lf 11879645328) (lf 11879645328)) (node (lf 1728595) (lf 8043618185729653817398) (lf 1728595) (lf 1728595)) (node (lf 16577667257) (lf 1022418281220735008) (lf 16577667257) (lf 16577667257))) (node (node (lf 1237015) (lf 6442827781) (lf 8560181070686570725444) (lf 1237015)) (node (lf 105015777091751) (lf 139646432821292) (lf 105015777091751) (lf 105015777091751)) (node (lf 104576584825607806998102042) (lf 1135009369000935482) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3178761) (lf 15235514556) (lf 3178761) (lf 3178761))) (node (node (lf 12684894363) (lf 1135009369000722439) (lf 12684894363) (lf 12684894363)) (node (lf 139650796044446) (lf 1135032458745249836) (lf 139650796044446) (lf 139650796044446)) (node (lf 62129454243913) (lf 1026938369496236116) (lf 62129454243913) (lf 62129454243913)) (node (lf 3408183) (lf 990879888481452046) (lf 3408183) (lf 3408183)))) (node (node (node (lf 303109) (lf 3309929) (lf 828759099197292576) (lf 303109)) (node (lf 1035920284480454790) (lf 138547391594608) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 14698504331) (lf 7527109350565335220276) (lf 14698504331) (lf 14698504331)) (node (lf 2056437) (lf 1022398488803180558) (lf 2056437) (lf 2056437))) (node (node (lf 1215980696489771014) (lf 10604306528) (lf 936856486444400708) (lf 1215980696489771014)) (node (lf 12282405043) (lf 112160790020172) (lf 12282405043) (lf 12282405043)) (node (lf 12544182333624451366932) (lf 981884780365381686) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 1153055660596461752) (lf 1022431475628900388) (lf 1153055660596461752) (lf 1153055660596461752))) (node (node (lf 7896026202252887867526) (lf 98964972666932) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 9076653869361651826838) (lf 1026920777309929516) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 69825364451415) (lf 1035930175722487866) (lf 69825364451415) (lf 69825364451415)) (node (lf 3326223) (lf 124809335406672) (lf 3326223) (lf 3326223))) (node (node (lf 14832607381) (lf 1026932871938015239) (lf 14832607381) (lf 14832607381)) (node (lf 8338874188302428700867) (lf 918834384642424878) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 909411) (lf 1135033558256894036) (lf 909411) (lf 909411)) (node (lf 3547567) (lf 1153035863346249742) (lf 3547567) (lf 3547567)))) (node (node (node (lf 598023) (lf 3424627) (lf 990899680899006496) (lf 598023)) (node (lf 12416524453) (lf 10604118060) (lf 12416524453) (lf 12416524453)) (node (lf 130306960662733) (lf 918833287546896436) (lf 130306960662733) (lf 130306960662733)) (node (lf 8389566517) (lf 124806382125076) (lf 8389566517) (lf 8389566517))) (node (node (lf 14026940559) (lf 100064618266668) (lf 140751985311832) (lf 14026940559)) (node (lf 11363716797751741530132) (lf 1135024764445753430) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 119311441748167) (lf 981884781841825846) (lf 119311441748167) (lf 119311441748167)) (node (lf 141304224719037) (lf 15235252400) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 12416393367) (lf 837769595174993974) (lf 12416393367) (lf 12416393367)) (node (lf 833265998702641304) (lf 981896874993221676) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 1859779) (lf 1035940071327039564) (lf 1859779) (lf 1859779)) (node (lf 3277083) (lf 5903624713299868942348) (lf 3277083) (lf 3277083))) (node (node (lf 105014032031887) (lf 138547525812308) (lf 105014032031887) (lf 105014032031887)) (node (lf 1026932878649892996) (lf 102262098051118) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 1859787) (lf 9371972927815693402198) (lf 1859787) (lf 1859787)) (node (lf 3440973) (lf 936845489449074708) (lf 3440973) (lf 3440973)))) (node (node (node (lf 1646725) (lf 3383707) (lf 1044956070835716132) (lf 1646725)) (node (lf 102266058326154) (lf 837768497341087796) (lf 102266058326154) (lf 102266058326154)) (node (lf 130855844004038) (lf 9371927873127721943092) (lf 130855844004038) (lf 130855844004038)) (node (lf 7986667575) (lf 1022435872735952918) (lf 7986667575) (lf 7986667575))) (node (node (lf 10403111059) (lf 8926396460) (lf 120959433932868) (lf 10403111059)) (node (lf 9002857885867424759972) (lf 126454441312358) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 53332287348761) (lf 1144014369366868022) (lf 53332287348761) (lf 53332287348761)) (node (lf 9445881521099734106302) (lf 124807321944120) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 10671579275) (lf 102263507550266) (lf 10671579275) (lf 10671579275)) (node (lf 9224227824150620029082) (lf 1026938369496236076) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 9003074083391570215076) (lf 9371927886321861476428) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3375405) (lf 936845488912203788) (lf 3375405) (lf 3375405))) (node (node (lf 11208532131) (lf 1026940570734198874) (lf 11208532131) (lf 11208532131)) (node (lf 4899528773) (lf 981902372551442478) (lf 4899528773) (lf 4899528773)) (node (lf 16980484325) (lf 9371981937213971415130) (lf 16980484325) (lf 16980484325)) (node (lf 3178841) (lf 990879889018322966) (lf 3178841) (lf 3178841))))) (node (node (node (node (lf 1204359) (lf 3391845) (lf 103365905432602) (lf 1204359)) (node (lf 1026919682161262724) (lf 125353251962980) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1663051) (lf 139646433361966) (lf 1663051) (lf 1663051)) (node (lf 974965) (lf 16845865059) (lf 974965) (lf 974965))) (node (node (lf 11476787339) (lf 10603888645) (lf 114361827197008) (lf 11476787339)) (node (lf 11879645328) (lf 102265185271866) (lf 11879645328) (lf 11879645328)) (node (lf 6107586627) (lf 837769593765707830) (lf 6107586627) (lf 6107586627)) (node (lf 16443580633) (lf 1022425977802244128) (lf 16443580633) (lf 16443580633))) (node (node (lf 10256777044238822162438) (lf 126452763508782) (lf 1153049061109858372) (lf 10256777044238822162438)) (node (lf 135802102669479) (lf 98961684070444) (lf 135802102669479) (lf 135802102669479)) (node (lf 1126020867820241050) (lf 8412679170193105797178) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 3293449) (lf 17181409379) (lf 3293449) (lf 3293449))) (node (node (lf 14832328853) (lf 1144016568389681159) (lf 14832328853) (lf 14832328853)) (node (lf 2621472) (lf 1144040757645852716) (lf 2621472) (lf 2621472)) (node (lf 13282128667113555558440) (lf 119854284357716) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3309881) (lf 1153012773601722382) (lf 3309881) (lf 3309881)))) (node (node (node (lf 1351813) (lf 3441003) (lf 120958091526176) (lf 1351813)) (node (lf 1384489) (lf 1144052852877934716) (lf 1384489) (lf 1384489)) (node (lf 59928820162629) (lf 837768493180338228) (lf 59928820162629) (lf 59928820162629)) (node (lf 2023651) (lf 1022408384407977998) (lf 2023651) (lf 2023651))) (node (node (lf 10671480971) (lf 126454441230343) (lf 1044942877501489220) (lf 10671480971)) (node (lf 12550856883) (lf 1135019266887614540) (lf 12550856883) (lf 12550856883)) (node (lf 1761367) (lf 1135007169977679926) (lf 1761367) (lf 1761367)) (node (lf 1007675) (lf 124806382272550) (lf 1007675) (lf 1007675))) (node (node (lf 1677910037) (lf 981883683739484212) (lf 1677910037) (lf 1677910037)) (node (lf 31339772813353) (lf 918836583665713196) (lf 31339772813353) (lf 31339772813353)) (node (lf 53332689952801) (lf 1026922977138868282) (lf 53332689952801) (lf 53332689952801)) (node (lf 3277077) (lf 124809066037336) (lf 3277077) (lf 3277077))) (node (node (lf 990895282853200020) (lf 1135019265209892940) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 55530505183301) (lf 1026920777309929518) (lf 55530505183301) (lf 55530505183301)) (node (lf 811051) (lf 1144052852273938516) (lf 811051) (lf 811051)) (node (lf 3227973) (lf 1153049057485979662) (lf 3227973) (lf 3227973)))) (node (node (node (lf 598033) (lf 3252619) (lf 990906277968871456) (lf 598033)) (node (lf 15637881001) (lf 100066161770542) (lf 15637881001) (lf 15637881001)) (node (lf 130306960629901) (lf 98962489638964) (lf 130306960629901) (lf 130306960629901)) (node (lf 2072821) (lf 1022435872601735188) (lf 2072821) (lf 2072821))) (node (node (lf 11879587985) (lf 117656670355500) (lf 127555160834142) (lf 11879587985)) (node (lf 101716973740181) (lf 1035947771666677850) (lf 101716973740181) (lf 101716973740181)) (node (lf 135804250415255) (lf 1035927976699232310) (lf 135804250415255) (lf 135804250415255)) (node (lf 9445872513900345131196) (lf 124807724531780) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 14563877013) (lf 100062001020935) (lf 14563877013) (lf 14563877013)) (node (lf 1414197357163462682) (lf 112157702848556) (lf 1414197357163462682) (lf 1414197357163462682)) (node (lf 59930162274341) (lf 8043744298613848326220) (lf 59930162274341) (lf 59930162274341)) (node (lf 3277089) (lf 792716007184711692) (lf 3277089) (lf 3277089))) (node (node (lf 855771900802187406) (lf 117656804655190) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 98531217821732469624815622) (lf 963882476215304238) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 9224444023323630321834) (lf 1135024762163953750) (lf 9224444023323630321834) (lf 9224444023323630321834)) (node (lf 3244369) (lf 990893083023835156) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1384601) (lf 3506559) (lf 120958091575334) (lf 1384601)) (node (lf 11068532857727317475340) (lf 1026919681690992692) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 130855843971214) (lf 1144013269855109172) (lf 130855843971214) (lf 130855843971214)) (node (lf 2023607) (lf 124806382174234) (lf 2023607) (lf 2023607))) (node (node (lf 14161240211) (lf 139646432804871) (lf 972891881338503248) (lf 14161240211)) (node (lf 9002857885867424645268) (lf 139648580960368) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 12691760790363645214744) (lf 8043699252721969889338) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 17249059068) (lf 1044959920468590648) (lf 17249059068) (lf 17249059068))) (node (node (lf 14698111123) (lf 981886982408585274) (lf 14698111123) (lf 14698111123)) (node (lf 12685107381) (lf 1144031961552699436) (lf 12685107381) (lf 12685107381)) (node (lf 108203214782563297027211302) (lf 1144026463994642508) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3522861) (lf 882808890453426188) (lf 3522861) (lf 3522861))) (node (node (lf 12013854883) (lf 119855828041818) (lf 12013854883) (lf 12013854883)) (node (lf 5436416069) (lf 1135024762163740718) (lf 5436416069) (lf 5436416069)) (node (lf 1957999) (lf 1135032458745249888) (lf 1957999) (lf 1957999)) (node (lf 3342681) (lf 104465417027606) (lf 3342681) (lf 3342681)))))) (node (node (node (node (node (lf 90119) (lf 3490139) (lf 990893083158052886) (lf 90119)) (node (lf 29140078370853) (lf 125353386082400) (lf 29140078370853) (lf 29140078370853)) (node (lf 7047159881) (lf 1144034160575987758) (lf 7047159881) (lf 7047159881)) (node (lf 7449927727) (lf 138546787516512) (lf 7449927727) (lf 7449927727))) (node (node (lf 1006739467) (lf 10603560965) (lf 972868785286086694) (lf 1006739467)) (node (lf 61026049777679) (lf 837769596852715574) (lf 61026049777679) (lf 61026049777679)) (node (lf 62128917192721) (lf 9371981916323250487348) (lf 62128917192721) (lf 62128917192721)) (node (lf 16577781943) (lf 124809334964250) (lf 16577781943) (lf 16577781943))) (node (node (lf 10182836929063844724740) (lf 102263507337262) (lf 17181671612) (lf 10182836929063844724740)) (node (lf 65424767508519) (lf 5637521452) (lf 65424767508519) (lf 65424767508519)) (node (lf 119311374549144) (lf 9298077849736501100602) (lf 119311374549144) (lf 119311374549144)) (node (lf 3260675) (lf 124807724630084) (lf 3260675) (lf 3260675))) (node (node (lf 102815008776331) (lf 1026922978548154426) (lf 102815008776331) (lf 102815008776331)) (node (lf 105015911309471) (lf 1144034160575987756) (lf 105015911309471) (lf 105015911309471)) (node (lf 135805189808295) (lf 9298194953222417596492) (lf 135805189808295) (lf 135805189808295)) (node (lf 3522863) (lf 792714907807285262) (lf 3522863) (lf 3522863)))) (node (node (node (lf 1335443) (lf 3359079) (lf 96767358779418) (lf 1335443)) (node (lf 56628540203047) (lf 126452763590758) (lf 56628540203047) (lf 56628540203047)) (node (lf 1679563) (lf 7896026217641687826484) (lf 1679563) (lf 1679563)) (node (lf 974931) (lf 124807187365900) (lf 974931) (lf 974931))) (node (node (lf 1155085) (lf 117658348462166) (lf 17181409456) (lf 1155085)) (node (lf 3557187619) (lf 1035930179480633402) (lf 3557187619) (lf 3557187619)) (node (lf 14698569923) (lf 8043699250522946633782) (lf 14698569923) (lf 14698569923)) (node (lf 17248755897) (lf 1044959918857977888) (lf 17248755897) (lf 17248755897))) (node (node (lf 118209782161559) (lf 139647037456430) (lf 120960238469200) (lf 118209782161559)) (node (lf 105015642742935) (lf 98963563118636) (lf 105015642742935) (lf 105015642742935)) (node (lf 14832853197) (lf 981886979791339578) (lf 14832853197) (lf 14832853197)) (node (lf 3260685) (lf 124809335308356) (lf 3260685) (lf 3260685))) (node (node (lf 12684894357) (lf 963882476215304197) (lf 12684894357) (lf 12684894357)) (node (lf 5033730115) (lf 918833285130780718) (lf 5033730115) (lf 5033730115)) (node (lf 15638241481) (lf 7516979284) (lf 15638241481) (lf 15638241481)) (node (lf 3506491) (lf 1044931880103510030) (lf 3506491) (lf 3506491)))) (node (node (node (lf 581639) (lf 3441009) (lf 882808891795603488) (lf 581639)) (node (lf 7046766629) (lf 112160789856300) (lf 7046766629) (lf 7046766629)) (node (lf 12249124496039062568972) (lf 9371783757939645825076) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 1859795) (lf 1022435872199081998) (lf 1859795) (lf 1859795))) (node (node (lf 5435957263) (lf 139648581017726) (lf 972891880533196880) (lf 5435957263)) (node (lf 6863008549520194945170) (lf 10604118100) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 48934106488855) (lf 8486466144289054965814) (lf 48934106488855) (lf 48934106488855)) (node (lf 2072701) (lf 1022425978204897318) (lf 2072701) (lf 2072701))) (node (node (lf 3825410069) (lf 1035926877187244037) (lf 3825410069) (lf 3825410069)) (node (lf 11511025036863824265240) (lf 1026922976333217836) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 1585320401054597152) (lf 9371981919621785370682) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3227927) (lf 127558584336488) (lf 3227927) (lf 3227927))) (node (node (lf 88521357615247) (lf 119852807913479) (lf 88521357615247) (lf 88521357615247)) (node (lf 97926681115943860034904068) (lf 918836583665713198) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 2056429) (lf 1026938369496318038) (lf 2056429) (lf 2056429)) (node (lf 3211591) (lf 792721505279803412) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1187975) (lf 3391869) (lf 104465417142308) (lf 1187975)) (node (lf 3959791659) (lf 119857371365422) (lf 3959791659) (lf 3959791659)) (node (lf 8707854107422429315212) (lf 8412679166894570913844) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16443547829) (lf 1022405086409916438) (lf 16443547829) (lf 16443547829))) (node (node (lf 1543675923) (lf 6442811399) (lf 990910677626060856) (lf 1543675923)) (node (lf 103916265447573) (lf 126454441230432) (lf 103916265447573) (lf 103916265447573)) (node (lf 1108004270019068054) (lf 1026920778115612726) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 1720444884832141422) (lf 15235514544) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 50031738707987) (lf 100064618741814) (lf 50031738707987) (lf 50031738707987)) (node (lf 105016045559963) (lf 6443139116) (lf 105016045559963) (lf 105016045559963)) (node (lf 134705812644037) (lf 9298122895628379537484) (lf 134705812644037) (lf 134705812644037)) (node (lf 3260709) (lf 792723703766220812) (lf 3260709) (lf 3260709))) (node (node (lf 6509830161) (lf 1035945571099918422) (lf 6509830161) (lf 6509830161)) (node (lf 127008023060679) (lf 1144026463994478638) (lf 127008023060679) (lf 127008023060679)) (node (lf 7584194605) (lf 119854284406874) (lf 7584194605) (lf 7584194605)) (node (lf 3473749) (lf 104463537520660) (lf 3473749) (lf 3473749))))) (node (node (node (node (lf 548875) (lf 3342687) (lf 103364160110614) (lf 548875)) (node (lf 88255274414891845003001860) (lf 9060614240) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 15638012103) (lf 125351842578478) (lf 15638012103) (lf 15638012103)) (node (lf 2089199) (lf 9371981942711529554020) (lf 2089199) (lf 2089199))) (node (node (lf 1812062219) (lf 10604290094) (lf 120958628528184) (lf 1812062219)) (node (lf 1360147563759878158) (lf 100066162114614) (lf 1360147563759878158) (lf 1360147563759878158)) (node (lf 14027432137) (lf 7527109351664846848054) (lf 14027432137) (lf 14027432137)) (node (lf 17249001657) (lf 1022407286104293408) (lf 17249001657) (lf 17249001657))) (node (node (lf 12147925139) (lf 9060384814) (lf 14765506654) (lf 12147925139)) (node (lf 11437512781245968597014) (lf 125351036829740) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 12765696389844703002650) (lf 1026922976333430842) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3514795) (lf 118759873077336) (lf 3514795) (lf 3514795))) (node (node (lf 8043618172539877081226) (lf 102263641997370) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 105015844192414) (lf 138546787385388) (lf 105015844192414) (lf 105015844192414)) (node (lf 9076870067985174806694) (lf 9372081008709192351820) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3506485) (lf 675618015739559950) (lf 3506485) (lf 3506485)))) (node (node (node (lf 1089541) (lf 3539303) (lf 140747823890458) (lf 1089541)) (node (lf 127005875314855) (lf 1144040758115811430) (lf 127005875314855) (lf 127005875314855)) (node (lf 1794251) (lf 819754095744565300) (lf 1794251) (lf 1794251)) (node (lf 679987) (lf 124803965763596) (lf 679987) (lf 679987))) (node (node (lf 13758472331) (lf 119857371734106) (lf 12752126046) (lf 13758472331)) (node (lf 3691405331) (lf 112160789921868) (lf 3691405331) (lf 3691405331)) (node (lf 48933972254741) (lf 918834387058524214) (lf 48933972254741) (lf 48933972254741)) (node (lf 1153056760913395896) (lf 1022418281489170468) (lf 1153056760913395896) (lf 1153056760913395896))) (node (node (lf 118209782210711) (lf 918833285130780677) (lf 118209782210711) (lf 118209782210711)) (node (lf 9076653869361651925158) (lf 100061195714604) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 53332690034775) (lf 9298140900131284402234) (lf 53332690034775) (lf 53332690034775)) (node (lf 3211535) (lf 124807858077766) (lf 3211535) (lf 3211535))) (node (node (lf 14832607393) (lf 112156629106695) (lf 14832607393) (lf 14832607393)) (node (lf 14161584323) (lf 1135006070465789998) (lf 14161584323) (lf 14161584323)) (node (lf 893027) (lf 1135032458745249876) (lf 893027) (lf 893027)) (node (lf 3408193) (lf 882808890587643918) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1630343) (lf 3539313) (lf 103364831199264) (lf 1630343)) (node (lf 12416524455) (lf 10603986988) (lf 12416524455) (lf 12416524455)) (node (lf 121509793849485) (lf 918833286473154612) (lf 121509793849485) (lf 121509793849485)) (node (lf 2007157) (lf 140752723230734) (lf 2007157) (lf 2007157))) (node (node (lf 9731956877) (lf 98964972404780) (lf 140751448440912) (lf 9731956877)) (node (lf 64324987297813) (lf 117658348159062) (lf 64324987297813) (lf 64324987297813)) (node (lf 103367511405016791359471638) (lf 981884780768084022) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 208915598884972) (lf 140752723427366) (lf 208915598884972) (lf 208915598884972))) (node (node (lf 5973155865) (lf 98964972896308) (lf 5973155865) (lf 5973155865)) (node (lf 12416639129) (lf 1144016568389681196) (lf 12416639129) (lf 12416639129)) (node (lf 811043) (lf 981896874993287244) (lf 811043) (lf 811043)) (node (lf 3162395) (lf 17181728862) (lf 3162395) (lf 3162395))) (node (node (lf 105014166282383) (lf 125351037140999) (lf 105014166282383) (lf 105014166282383)) (node (lf 8412634141899923931268) (lf 102261024309294) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 2056431) (lf 8486529212276024311894) (lf 2056431) (lf 2056431)) (node (lf 3342663) (lf 828759098391986196) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1187973) (lf 3506557) (lf 990893084097576996) (lf 1187973)) (node (lf 3154468875) (lf 10604118062) (lf 3154468875) (lf 3154468875)) (node (lf 16040730823) (lf 981883681256456244) (lf 16040730823) (lf 16040730823)) (node (lf 8523800631) (lf 124807187447830) (lf 8523800631) (lf 8523800631))) (node (node (lf 10403094675) (lf 125351036813319) (lf 114361961513040) (lf 10403094675)) (node (lf 103915996881045) (lf 1035953269224816740) (lf 103915996881045) (lf 103915996881045)) (node (lf 1777753) (lf 9298194941127789690934) (lf 1777753) (lf 1777753)) (node (lf 141304358953151) (lf 17181925552) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 1270064576834265106) (lf 1144014369970962486) (lf 1270064576834265106) (lf 1270064576834265106)) (node (lf 105015911276699) (lf 139646433132588) (lf 105015911276699) (lf 105015911276699)) (node (lf 9003074085041039229092) (lf 8486484170782192386124) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3227943) (lf 828759097855115276) (lf 3227943) (lf 3227943))) (node (node (lf 88521290481808) (lf 1144031961552699399) (lf 88521290481808) (lf 88521290481808)) (node (lf 15503909063) (lf 7516880942) (lf 15503909063) (lf 15503909063)) (node (lf 8389501005) (lf 9371972930014716657754) (lf 8389501005) (lf 8389501005)) (node (lf 3424599) (lf 792721505414021142) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 1204357) (lf 3490145) (lf 140752253534230) (lf 1204357)) (node (lf 810740302977712260) (lf 139646433230855) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 14564335817) (lf 1135033558256893998) (lf 14564335817) (lf 14564335817)) (node (lf 1657386792662171728) (lf 1144040757645934694) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 11476770955) (lf 102265185673274) (lf 12752224432) (lf 11476770955)) (node (lf 1450152) (lf 1135007172259708982) (lf 1450152) (lf 1450152)) (node (lf 5839167571) (lf 837769592691966006) (lf 5839167571) (lf 5839167571)) (node (lf 17248985321) (lf 103364831240224) (lf 17248985321) (lf 17248985321))) (node (node (lf 10256632912558071889926) (lf 6442827783) (lf 990906280384790596) (lf 10256632912558071889926)) (node (lf 105015777091735) (lf 819754091852234796) (lf 105015777091735) (lf 105015777091735)) (node (lf 121510733439179) (lf 1144016568389894202) (lf 121510733439179) (lf 121510733439179)) (node (lf 3211529) (lf 12617277534) (lf 3211529) (lf 3211529))) (node (node (lf 14832378011) (lf 1135009369739460666) (lf 14832378011) (lf 14832378011)) (node (lf 139650796011678) (lf 1144039658134208556) (lf 139650796011678) (lf 139650796011678)) (node (lf 62129454243881) (lf 1144031961552699476) (lf 62129454243881) (lf 62129454243881)) (node (lf 3424567) (lf 1153009475066789902) (lf 3424567) (lf 3424567)))) (node (node (node (lf 565253) (lf 3342697) (lf 103365905481760) (lf 565253)) (node (lf 8486322021408760414342) (lf 139646903238768) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1679437) (lf 837768492375031860) (lf 1679437) (lf 1679437)) (node (lf 2007267) (lf 1022399588314824718) (lf 2007267) (lf 2007267))) (node (node (lf 1215997189164187654) (lf 125354929856612) (lf 972885283463430212) (lf 1215997189164187654)) (node (lf 12550840499) (lf 1026932875830526028) (lf 12550840499) (lf 12550840499)) (node (lf 12544308436063486623764) (lf 100062001266742) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 1024123) (lf 124809335046180) (lf 1024123) (lf 1024123))) (node (node (lf 7896026205551489900678) (lf 98961684070407) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 9076653868811560468630) (lf 100063074762796) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1576329145255452758) (lf 102262098362426) (lf 1576329145255452758) (lf 1576329145255452758)) (node (lf 3178773) (lf 124808529166416) (lf 3178773) (lf 3178773))) (node (node (lf 14832607373) (lf 1035940071326973957) (lf 14832607373) (lf 14832607373)) (node (lf 1613893) (lf 100061195714606) (lf 1613893) (lf 1613893)) (node (lf 909387) (lf 1144040757645852756) (lf 909387) (lf 909387)) (node (lf 3490115) (lf 1153040261392826382) (lf 3490115) (lf 3490115)))) (node (node (node (lf 204805) (lf 3473779) (lf 8560172043696106668064) (lf 204805)) (node (lf 15637749925) (lf 138549069316140) (lf 15637749925) (lf 15637749925)) (node (lf 121510062301325) (lf 9298077846437966217268) (lf 121510062301325) (lf 121510062301325)) (node (lf 7852564565) (lf 103364025933844) (lf 7852564565) (lf 7852564565))) (node (node (lf 10805715085) (lf 102258474057733) (lf 14765391966) (lf 10805715085)) (node (lf 11363716796102272647188) (lf 1144031963700510806) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 119311441748119) (lf 9298140897932261146678) (lf 119311441748119) (lf 119311441748119)) (node (lf 141304224653501) (lf 12617908347) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 14563877015) (lf 837769595309211702) (lf 14563877015) (lf 14563877015)) (node (lf 1531963) (lf 112156629106732) (lf 1531963) (lf 1531963)) (node (lf 1859747) (lf 112157702914124) (lf 1859747) (lf 1859747)) (node (lf 3178785) (lf 6051198665889813790732) (lf 3178785) (lf 3178785))) (node (node (lf 105014031999119) (lf 139647037456468) (lf 105014031999119) (lf 105014031999119)) (node (lf 1630279) (lf 1135009369000722478) (lf 1630279) (lf 1630279)) (node (lf 1859755) (lf 1035945569556414550) (lf 1859755) (lf 1859755)) (node (lf 3457357) (lf 120958091427860) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1253521) (lf 3408255) (lf 828759099599945766) (lf 1253521)) (node (lf 24741897609229) (lf 98966650388532) (lf 24741897609229) (lf 24741897609229)) (node (lf 114362766901390) (lf 1026919677798645812) (lf 114362766901390) (lf 114362766901390)) (node (lf 2089207) (lf 124809334931478) (lf 2089207) (lf 2089207))) (node (node (lf 12013723795) (lf 138547391594540) (lf 107764756758596) (lf 12013723795)) (node (lf 9002857885867424759956) (lf 1135033560538775654) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 53332287332425) (lf 9372080996614564446262) (lf 53332287332425) (lf 53332287332425)) (node (lf 1153061709118619838) (lf 1022431476971077688) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 12550660251) (lf 102263641767994) (lf 12550660251) (lf 12550660251)) (node (lf 9224227824150619963546) (lf 1035945568885194796) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1892455) (lf 1026932871938179148) (lf 1892455) (lf 1892455)) (node (lf 3391789) (lf 120958091362316) (lf 3391789) (lf 3391789))) (node (node (lf 11476967587) (lf 1026940570868416602) (lf 11476967587) (lf 11476967587)) (node (lf 5436416071) (lf 117654187327534) (lf 5436416071) (lf 5436416071)) (node (lf 15906676941) (lf 1135026961187209306) (lf 15906676941) (lf 15906676941)) (node (lf 3211609) (lf 7305658333195195957270) (lf 3211609) (lf 3211609))))) (node (node (node (node (lf 1597575) (lf 3424613) (lf 104465417060378) (lf 1597575)) (node (lf 1026919682362613892) (lf 1135032459349426276) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 6107537483) (lf 1144052852273938478) (lf 6107537483) (lf 6107537483)) (node (lf 958563) (lf 1022405085738827788) (lf 958563) (lf 958563))) (node (node (lf 13624270987) (lf 10604290132) (lf 118759873708120) (lf 13624270987)) (node (lf 11879645328) (lf 963872585442574394) (lf 11879645328) (lf 11879645328)) (node (lf 6107586579) (lf 9297996782744185028662) (lf 6107586579) (lf 6107586579)) (node (lf 16443580601) (lf 1022431475360464928) (lf 16443580601) (lf 16443580601))) (node (node (lf 87421443301523) (lf 126452897726510) (lf 8560226107782356140102) (lf 87421443301523)) (node (lf 135802102669463) (lf 963869282075574316) (lf 135802102669463) (lf 135802102669463)) (node (lf 1126020867820175514) (lf 8486466146488078221370) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 3326217) (lf 124808529952848) (lf 3326217) (lf 3326217))) (node (node (lf 12684845197) (lf 1144016568994218042) (lf 12684845197) (lf 12684845197)) (node (lf 21475295264) (lf 138546787516460) (lf 21475295264) (lf 21475295264)) (node (lf 13282160193960214593576) (lf 1135026961187029076) (lf 13282160193960214593576) (lf 13282160193960214593576)) (node (lf 3359035) (lf 828759097989333006) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1613957) (lf 3457387) (lf 96767761432608) (lf 1613957)) (node (lf 2751782949) (lf 10603577388) (lf 2751782949) (lf 2751782949)) (node (lf 44535388872717) (lf 8412553066105004310580) (lf 44535388872717) (lf 44535388872717)) (node (lf 2023635) (lf 124806382075918) (lf 2023635) (lf 2023635))) (node (node (lf 711647915559436422) (lf 126454441500774) (lf 140750643134532) (lf 711647915559436422)) (node (lf 12282388643) (lf 1144026466142371916) (lf 12282388643) (lf 12282388643)) (node (lf 52232775721043) (lf 1144014369366638646) (lf 52232775721043) (lf 52232775721043)) (node (lf 2072827) (lf 1022418281623388198) (lf 2072827) (lf 2072827))) (node (node (lf 2214797335) (lf 98962489376773) (lf 2214797335) (lf 2214797335)) (node (lf 3825655849) (lf 102260219002924) (lf 3825655849) (lf 3825655849)) (node (lf 53332287299617) (lf 9298185936127558189114) (lf 53332287299617) (lf 53332287299617)) (node (lf 3293461) (lf 1044959922616074328) (lf 3293461) (lf 3293461))) (node (node (lf 990895282853200012) (lf 1144026464464650316) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 55531042086981) (lf 1035927976698888238) (lf 55531042086981) (lf 55531042086981)) (node (lf 614443) (lf 981902372954128470) (lf 614443) (lf 614443)) (node (lf 3260741) (lf 5903633724897170210836) (lf 3260741) (lf 3260741)))) (node (node (node (lf 335897) (lf 3449251) (lf 8560226086891635212320) (lf 335897)) (node (lf 8560118009301034123428) (lf 102265185058862) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 8707854109071898132676) (lf 98963563380788) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 2007269) (lf 124809334915092) (lf 2007269) (lf 2007269))) (node (node (lf 14027071633) (lf 117656804573228) (lf 17181311070) (lf 14027071633)) (node (lf 103915996995749) (lf 119857371545690) (lf 103915996995749) (lf 103915996995749)) (node (lf 118211661586583) (lf 100063075106870) (lf 118211661586583) (lf 118211661586583)) (node (lf 9445872513900345000124) (lf 124807858749510) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 12416458905) (lf 1026920779524898870) (lf 12416458905) (lf 12416458905)) (node (lf 1414197357163397146) (lf 1135019264605519916) (lf 1414197357163397146) (lf 1414197357163397146)) (node (lf 107598678076773038304280644) (lf 963882476886474828) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3326241) (lf 792718206208000012) (lf 3326241) (lf 3326241))) (node (node (lf 855771900802154638) (lf 1026938371710943318) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 12027736550504451858438) (lf 981896874993221678) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 1941613) (lf 1144031961552912470) (lf 1941613) (lf 1941613)) (node (lf 3260753) (lf 104466222317588) (lf 3260753) (lf 3260753)))) (node (node (node (lf 1646745) (lf 3539327) (lf 96768164085798) (lf 1646745)) (node (lf 1351139264859291660) (lf 1035926880945750068) (lf 1351139264859291660) (lf 1351139264859291660)) (node (lf 130855441318030) (lf 1026919678603984948) (lf 130855441318030) (lf 130855441318030)) (node (lf 17114783975) (lf 828747000475746330) (lf 17114783975) (lf 17114783975))) (node (node (lf 7748434236364146507923) (lf 98964972404782) (lf 114361826525264) (lf 7748434236364146507923)) (node (lf 1499191) (lf 1144052854421438588) (lf 1499191) (lf 1499191)) (node (lf 12691792317210438467608) (lf 918836585008037946) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 3162371) (lf 140752723574840) (lf 3162371) (lf 3162371))) (node (node (lf 12550627467) (lf 102261024309253) (lf 12550627467) (lf 12550627467)) (node (lf 139100906021045) (lf 119853210615852) (lf 139100906021045) (lf 139100906021045)) (node (lf 135805324288199) (lf 1026932872743518284) (lf 135805324288199) (lf 135805324288199)) (node (lf 3359023) (lf 936852085981970444) (lf 3359023) (lf 3359023))) (node (node (lf 12013887651) (lf 1135026961925505114) (lf 12013887651) (lf 12013887651)) (node (lf 5973286981) (lf 1144031961552699438) (lf 5973286981) (lf 5973286981)) (node (lf 7584211047) (lf 1144039658134208608) (lf 7584211047) (lf 7584211047)) (node (lf 3359067) (lf 936845489583292438) (lf 3359067) (lf 3359067)))))) (node (node (node (node (node (lf 155655) (lf 3539291) (lf 104466222333974) (lf 155655)) (node (lf 55528357437477) (lf 126450683084805) (lf 55528357437477) (lf 55528357437477)) (node (lf 13490512069) (lf 7516979246) (lf 13490512069) (lf 13490512069)) (node (lf 8523735087) (lf 139646433362016) (lf 8523735087) (lf 8523735087))) (node (node (lf 1812045835) (lf 10604290092) (lf 103366442483768) (lf 1812045835)) (node (lf 1360112928808026126) (lf 918834390145531958) (lf 1360112928808026126) (lf 1360112928808026126)) (node (lf 12396644407632368042000) (lf 1135006070466281524) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 16577650871) (lf 124804905287706) (lf 16577650871) (lf 16577650871))) (node (node (lf 10182981044251920580612) (lf 102263641554990) (lf 107764890976324) (lf 10182981044251920580612)) (node (lf 65424767508503) (lf 117653515911212) (lf 65424767508503) (lf 65424767508503)) (node (lf 1794139) (lf 9371864826031473524794) (lf 1794139) (lf 1794139)) (node (lf 3326211) (lf 108864268427334) (lf 3326211) (lf 3326211))) (node (node (lf 120409073901723) (lf 1026922976333217799) (lf 120409073901723) (lf 120409073901723)) (node (lf 140200551866551) (lf 125351037239340) (lf 140200551866551) (lf 140200551866551)) (node (lf 9076870068535266394310) (lf 9371981929517390020684) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3375413) (lf 1153002877996924942) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1597587) (lf 3408231) (lf 140749300776986) (lf 1597587)) (node (lf 88859811120682653817520134) (lf 1135033558256893957) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 14698520779) (lf 819754094670823476) (lf 14698520779) (lf 14698520779)) (node (lf 974899) (lf 1022425976460066828) (lf 974899) (lf 974899))) (node (node (lf 42334217707533) (lf 117658348077063) (lf 107764891648068) (lf 42334217707533)) (node (lf 3557187603) (lf 102265185501242) (lf 3557187603) (lf 3557187603)) (node (lf 14698569875) (lf 918834385984782390) (lf 14698569875) (lf 14698569875)) (node (lf 15638143161) (lf 140752723378208) (lf 15638143161) (lf 15638143161))) (node (node (lf 100615985488019) (lf 819754097153851444) (lf 1153049061915164752) (lf 100615985488019)) (node (lf 135802505322647) (lf 1144013269854748716) (lf 135802505322647) (lf 135802505322647)) (node (lf 16980353243) (lf 8412697184591615311930) (lf 16980353243) (lf 16980353243)) (node (lf 3293453) (lf 140752723673156) (lf 3293453) (lf 3293453))) (node (node (lf 14832378005) (lf 963882479369502796) (lf 14832378005) (lf 14832378005)) (node (lf 97322144410151951708749891) (lf 98962489376814) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 15638241449) (lf 138546787385428) (lf 15638241449) (lf 15638241449)) (node (lf 3522875) (lf 140749300678670) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1171591) (lf 3457393) (lf 936852087324147744) (lf 1171591)) (node (lf 7046897705) (lf 10603888684) (lf 7046897705) (lf 7046897705)) (node (lf 12249124497688531337228) (lf 918833285667848244) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 1859763) (lf 124809334865934) (lf 1859763) (lf 1859763))) (node (node (lf 2214731789) (lf 139648581034110) (lf 120960239140944) (lf 2214731789)) (node (lf 1482805) (lf 138549069316180) (lf 1482805) (lf 1482805)) (node (lf 52232641372183) (lf 963870383332311094) (lf 52232641372183) (lf 52232641372183)) (node (lf 1711436586065756268) (lf 1022431475763118118) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 5972893717) (lf 1035926879268028468) (lf 5972893717) (lf 5972893717)) (node (lf 101717107974297) (lf 1035930175722176556) (lf 101717107974297) (lf 101717107974297)) (node (lf 827491) (lf 1135009369001164858) (lf 827491) (lf 827491)) (node (lf 3277079) (lf 17181728988) (lf 3277079) (lf 3277079))) (node (node (lf 105014166282395) (lf 6443139077) (lf 105014166282395) (lf 105014166282395)) (node (lf 125907840311491) (lf 102260219002926) (lf 125907840311491) (lf 125907840311491)) (node (lf 1941707) (lf 117655261151318) (lf 1941707) (lf 1941707)) (node (lf 3227975) (lf 6789122476433113088020) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1253511) (lf 3416479) (lf 882802294994272292) (lf 1253511)) (node (lf 3020251147) (lf 10603986990) (lf 3020251147) (lf 3020251147)) (node (lf 8707854109071898083468) (lf 8486466143189543338036) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 2023543) (lf 1022408384944848918) (lf 2023543) (lf 2023543))) (node (node (lf 1812111379) (lf 9060483116) (lf 1044956072177893432) (lf 1812111379)) (node (lf 101716973625493) (lf 10604118112) (lf 101716973625493) (lf 101716973625493)) (node (lf 9076770979996205891734) (lf 9298185933928534933558) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1720444884832141406) (lf 127558583976040) (lf 1720444884832141406) (lf 1720444884832141406))) (node (node (lf 50031738707979) (lf 1135007170581987382) (lf 50031738707979) (lf 50031738707979)) (node (lf 103916399648923) (lf 125351037141036) (lf 103916399648923) (lf 103916399648923)) (node (lf 134705812644005) (lf 9371909871923351961676) (lf 134705812644005) (lf 134705812644005)) (node (lf 3309861) (lf 846766899294666764) (lf 3309861) (lf 3309861))) (node (node (lf 1297089471455625232) (lf 117656670568534) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 14430036163) (lf 119852807913518) (lf 14430036163) (lf 14430036163)) (node (lf 8389501029) (lf 1144034160576036954) (lf 8389501029) (lf 8389501029)) (node (lf 3490133) (lf 990899680093700116) (lf 3490133) (lf 3490133))))) (node (node (node (node (lf 548883) (lf 3375457) (lf 120959030968342) (lf 548883)) (node (lf 99517145063587) (lf 138547525812320) (lf 99517145063587) (lf 99517145063587)) (node (lf 14027399365) (lf 1135032458745249838) (lf 14027399365) (lf 14027399365)) (node (lf 62129856913489) (lf 1135032458745348196) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 5033287691) (lf 98966650126341) (lf 101166881685560) (lf 5033287691)) (node (lf 1360147563759845390) (lf 1026920781202620470) (lf 1360147563759845390) (lf 1360147563759845390)) (node (lf 14027432081) (lf 837769591886659638) (lf 14027432081) (lf 14027432081)) (node (lf 16577798361) (lf 1022408385615937568) (lf 16577798361) (lf 16577798361))) (node (node (lf 12147957909) (lf 117656670355502) (lf 17181671614) (lf 12147957909)) (node (lf 105015777091763) (lf 7516569644) (lf 105015777091763) (lf 105015777091763)) (node (lf 12765696389844702937114) (lf 1035930175722389562) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3547567) (lf 124809066807384) (lf 3547567) (lf 3547567))) (node (node (lf 10805797013) (lf 1135009369000722437) (lf 10805797013) (lf 10805797013)) (node (lf 139650796044470) (lf 139646433230892) (lf 139650796044470) (lf 139650796044470)) (node (lf 1908841) (lf 981902372551442516) (lf 1908841) (lf 1908841)) (node (lf 3522869) (lf 1153003977508569102) (lf 3522869) (lf 3522869)))) (node (node (node (lf 106501) (lf 3178857) (lf 990882088712699936) (lf 106501)) (node (lf 127005875298467) (lf 1144040757645852679) (lf 127005875298467) (lf 127005875298467)) (node (lf 1663115) (lf 9297978767246163886132) (lf 1663115) (lf 1663115)) (node (lf 111830139851395718072385586) (lf 1044959917515800588) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 918813498284261508) (lf 10603986949) (lf 17181425840) (lf 918813498284261508)) (node (lf 3959840803) (lf 963882481047224396) (lf 3959840803) (lf 3959840803)) (node (lf 64327403610133) (lf 9298077847537477845046) (lf 64327403610133) (lf 64327403610133)) (node (lf 1108019664322756792) (lf 103365099675684) (lf 1108019664322756792) (lf 1108019664322756792))) (node (node (lf 6715326495144419672198) (lf 918833288956182580) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 9076653869361651925142) (lf 981884780365135916) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 69825498701915) (lf 9371927876426256826426) (lf 69825498701915) (lf 69825498701915)) (node (lf 3244303) (lf 1044959921408114758) (lf 3244303) (lf 3244303))) (node (node (lf 12684796045) (lf 112159246516300) (lf 12684796045) (lf 12684796045)) (node (lf 14161600707) (lf 1144013269854748718) (lf 14161600707) (lf 14161600707)) (node (lf 893003) (lf 1144039658134208596) (lf 893003) (lf 893003)) (node (lf 3473729) (lf 1153029266276384782) (lf 3473729) (lf 3473729)))) (node (node (node (lf 139271) (lf 3359091) (lf 7305793446681575456800) (lf 139271)) (node (lf 15637749927) (lf 125354929586220) (lf 15637749927) (lf 15637749927)) (node (lf 121510062301381) (lf 8412634130898297126964) (lf 121510062301381) (lf 121510062301381)) (node (lf 8389566565) (lf 140754333843470) (lf 8389566565) (lf 8389566565))) (node (node (lf 10805715087) (lf 98965106622508) (lf 120960776011864) (lf 10805715087)) (node (lf 11363446580124630417428) (lf 1035945572643422294) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 103367511432038939215052822) (lf 8412697182392592056374) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 1711436586065756268) (lf 124806919225400) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 10268893333) (lf 1135006071070359604) (lf 10268893333) (lf 10268893333)) (node (lf 12416622761) (lf 112155823800364) (lf 12416622761) (lf 12416622761)) (node (lf 1876195) (lf 112156629172300) (lf 1876195) (lf 1876195)) (node (lf 3195163) (lf 140753059471464) (lf 3195163) (lf 3195163))) (node (node (lf 87421577519247) (lf 126450682986501) (lf 87421577519247) (lf 87421577519247)) (node (lf 1026930679425286276) (lf 1026922976333217838) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1958091) (lf 1026938370301657174) (lf 1958091) (lf 1958091)) (node (lf 3195211) (lf 103365905383444) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1253509) (lf 3539325) (lf 882808892064038948) (lf 1253509)) (node (lf 12550758563) (lf 138549069316142) (lf 12550758563) (lf 12550758563)) (node (lf 14027382927) (lf 8486484157588052852788) (lf 14027382927) (lf 14027382927)) (node (lf 7986798679) (lf 1022425977131155478) (lf 7986798679) (lf 7986798679))) (node (node (lf 12013707411) (lf 125353386082348) (lf 118760008024152) (lf 12013707411)) (node (lf 134702322458773) (lf 1135032461027147876) (lf 134702322458773) (lf 134702322458773)) (node (lf 53332287348821) (lf 9371981917422762115126) (lf 53332287348821) (lf 53332287348821)) (node (lf 141304358887615) (lf 103366441852984) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 1270064576834265098) (lf 918836587491065914) (lf 1270064576834265098) (lf 1270064576834265098)) (node (lf 105015911211163) (lf 981902372551442476) (lf 105015911211163) (lf 105015911211163)) (node (lf 8707908163813707907236) (lf 981896876469731404) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3309863) (lf 103365905317900) (lf 3309863) (lf 3309863))) (node (node (lf 1335331) (lf 1144031962157006934) (lf 1335331) (lf 1335331)) (node (lf 8486466154191170060422) (lf 138546787287086) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 8389500973) (lf 1035947768579670106) (lf 8389500973) (lf 8389500973)) (node (lf 3473751) (lf 6789122477532624715798) (lf 3473751) (lf 3473751))))) (node (node (node (node (lf 1335429) (lf 3514795) (lf 792721505682456602) (lf 1335429)) (node (lf 1026913085091496068) (lf 139647037456480) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 15638077641) (lf 1144040757645852718) (lf 15638077641) (lf 15638077641)) (node (lf 1657386792662138960) (lf 9372081023002843512934) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 13624254603) (lf 102265185689658) (lf 107764757430340) (lf 13624254603)) (node (lf 11879645328) (lf 1144014371514466358) (lf 11879645328) (lf 11879645328)) (node (lf 6107603027) (lf 8412553067204515938358) (lf 6107603027) (lf 6107603027)) (node (lf 17248985305) (lf 124807187529760) (lf 17248985305) (lf 17248985305))) (node (node (lf 10256777027746147745798) (lf 125353251864622) (lf 8560226106682844512324) (lf 10256777027746147745798)) (node (lf 135802505339063) (lf 837768490630152236) (lf 135802505339063) (lf 135802505339063)) (node (lf 121510733439131) (lf 8043744288718243676218) (lf 121510733439131) (lf 121510733439131)) (node (lf 3227913) (lf 127555966140515) (lf 3227913) (lf 3227913))) (node (node (lf 10403094669) (lf 1144016568389681157) (lf 10403094669) (lf 10403094669)) (node (lf 2621496) (lf 126451354222636) (lf 2621496) (lf 2621496)) (node (lf 62129454227529) (lf 119853210615892) (lf 62129454227529) (lf 62129454227529)) (node (lf 3473719) (lf 792723703900438542) (lf 3473719) (lf 3473719)))) (node (node (node (lf 1155205) (lf 3359083) (lf 936845490254381088) (lf 1155205)) (node (lf 1035927981128999046) (lf 139647037456496) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 44535388921869) (lf 7896044232040197341236) (lf 44535388921869) (lf 44535388921869)) (node (lf 2007251) (lf 1022405085873045518) (lf 2007251) (lf 2007251))) (node (node (lf 9731956875) (lf 126454441230341) (lf 120959433834564) (lf 9731956875)) (node (lf 12148170915) (lf 1035940075085283404) (lf 12148170915) (lf 12148170915)) (node (lf 12544308434414017740820) (lf 1026920777310175286) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 1040507) (lf 1044959919126413348) (lf 1040507) (lf 1040507))) (node (node (lf 7896026205551422750854) (lf 98965106884660) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1515577) (lf 1135007169977434156) (lf 1515577) (lf 1515577)) (node (lf 53332690018385) (lf 1135009369001033786) (lf 53332690018385) (lf 53332690018385)) (node (lf 3195157) (lf 140752723771472) (lf 3195157) (lf 3195157))) (node (node (lf 846764701211852940) (lf 112159112429644) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 55531042021443) (lf 981884780365135918) (lf 55531042021443) (lf 55531042021443)) (node (lf 909355) (lf 138546787516500) (lf 909355) (lf 909355)) (node (lf 3178821) (lf 140752253468686) (lf 3178821) (lf 3178821)))) (node (node (node (lf 204817) (lf 3506547) (lf 990900780410650656) (lf 204817)) (node (lf 12416589993) (lf 139648580960300) (lf 12416589993) (lf 12416589993)) (node (lf 130306155323533) (lf 9371864822732938641460) (lf 130306155323533) (lf 130306155323533)) (node (lf 7852564533) (lf 124807187431444) (lf 7852564533) (lf 7852564533))) (node (node (lf 11879456909) (lf 102263507337260) (lf 127558114213992) (lf 11879456909)) (node (lf 103916265447603) (lf 119857371414618) (lf 103916265447603) (lf 103916265447603)) (node (lf 135804250415303) (lf 9371927874227233570870) (lf 135804250415303) (lf 135804250415303)) (node (lf 141304224522429) (lf 16845865136) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 10805780629) (lf 918834388467810358) (lf 10805780629) (lf 10805780629)) (node (lf 32439015923739) (lf 1026932871938015276) (lf 32439015923739) (lf 32439015923739)) (node (lf 1876069) (lf 1135019264605585484) (lf 1876069) (lf 1876069)) (node (lf 3211553) (lf 792714907673067532) (lf 3211553) (lf 3211553))) (node (node (lf 720663361889681550) (lf 981902375437156438) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 12027664485213765386246) (lf 1144016568389681198) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 2056395) (lf 9298194958719975735382) (lf 2056395) (lf 2056395)) (node (lf 3490125) (lf 96766956126228) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1384593) (lf 3441023) (lf 103365905530918) (lf 1384593)) (node (lf 1351104630041640972) (lf 963869286907691060) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 1071971074081079438) (lf 1035926877187604532) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 2023655) (lf 124804636852246) (lf 2023655) (lf 2023655))) (node (node (lf 14161207443) (lf 139646432804869) (lf 972886383780364358) (lf 14161207443)) (node (lf 9002839869819446395028) (lf 1144040759793533030) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 103971162662587912732344344) (lf 918836584202731578) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 1148555360443678910) (lf 1022435875017654328) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 14698143899) (lf 963872583764852794) (lf 14698143899) (lf 14698143899)) (node (lf 9224218816401005428890) (lf 117655261069356) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 57731273252903) (lf 1035940071327137868) (lf 57731273252903) (lf 57731273252903)) (node (lf 3440941) (lf 140749300662284) (lf 3440941) (lf 3440941))) (node (node (lf 12013838499) (lf 1035947767908483077) (lf 12013838499) (lf 12013838499)) (node (lf 5973286983) (lf 1035945568885194798) (lf 5973286983) (lf 5973286983)) (node (lf 16980484301) (lf 1144034160576168026) (lf 16980484301) (lf 16980484301)) (node (lf 3227993) (lf 747680007824130070) (lf 3227993) (lf 3227993))))) (node (node (node (node (lf 1204363) (lf 3457381) (lf 882802294323183642) (lf 1204363)) (node (lf 1368103) (lf 1135032458745249799) (lf 1368103) (lf 1368103)) (node (lf 6107521091) (lf 6863008549512073887796) (lf 6107521091) (lf 6107521091)) (node (lf 958547) (lf 1022407284762116108) (lf 958547) (lf 958547))) (node (node (lf 11476885643) (lf 10603888647) (lf 14765490352) (lf 11476885643)) (node (lf 1466419) (lf 981886983952089146) (lf 1466419) (lf 1466419)) (node (lf 14698602707) (lf 9371783759039157452854) (lf 14698602707) (lf 14698602707)) (node (lf 16443449529) (lf 1022435873407041568) (lf 16443449529) (lf 16443449529))) (node (node (lf 100615582834835) (lf 8926396462) (lf 1153035867104346182) (lf 100615582834835)) (node (lf 105015642841255) (lf 981883680853491756) (lf 105015642841255) (lf 105015642841255)) (node (lf 9224362949183415074970) (lf 963872582355566650) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3178765) (lf 15235514558) (lf 3178765) (lf 3178765))) (node (node (lf 14832328845) (lf 112155823800325) (lf 14832328845) (lf 14832328845)) (node (lf 21475295264) (lf 139646433361964) (lf 21475295264) (lf 21475295264)) (node (lf 15638257893) (lf 1144034160575987796) (lf 15638257893) (lf 15638257893)) (node (lf 3391803) (lf 103365905334286) (lf 3391803) (lf 3391803)))) (node (node (node (lf 122887) (lf 3285391) (lf 1044931881311469600) (lf 122887)) (node (lf 3825541159) (lf 98966650126380) (lf 3825541159) (lf 3825541159)) (node (lf 12249124497688531386436) (lf 8486340042399976734772) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 2023603) (lf 1022418280012775438) (lf 2023603) (lf 2023603))) (node (node (lf 1187857) (lf 10604290160) (lf 120959568052294) (lf 1187857)) (node (lf 12282388627) (lf 119857371365460) (lf 12282388627) (lf 12282388627)) (node (lf 52232775721031) (lf 8043744286519220420662) (lf 52232775721031) (lf 52232775721031)) (node (lf 2089211) (lf 103365233893414) (lf 2089211) (lf 2089211))) (node (node (lf 3825410071) (lf 98965106982964) (lf 3825410071) (lf 3825410071)) (node (lf 3825655833) (lf 963872580610506796) (lf 3825655833) (lf 3825655833)) (node (lf 1585320401457315920) (lf 9371972912422530613306) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3326229) (lf 140752723837016) (lf 3326229) (lf 3326229))) (node (node (lf 990895282450497676) (lf 117656670355540) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 97926090784102505085681668) (lf 100063074762798) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 109412288176133264657432618) (lf 8412697199984778100822) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3293509) (lf 6789077440436839301140) (lf 3293509) (lf 3293509)))) (node (node (node (lf 598041) (lf 3187075) (lf 990910676015448096) (lf 598041)) (node (lf 1400875) (lf 112160789856302) (lf 1400875) (lf 1400875)) (node (lf 8117504253868195217548) (lf 1144013269855010868) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 2007221) (lf 124804502634516) (lf 2007221) (lf 2007221))) (node (node (lf 14027202705) (lf 119855827861548) (lf 140753059053672) (lf 14027202705)) (node (lf 103915996995733) (lf 1135026963469008986) (lf 103915996995733) (lf 103915996995733)) (node (lf 135804116066455) (lf 1135007169977778230) (lf 135804116066455) (lf 135804116066455)) (node (lf 9335178535360133824700) (lf 124808529838160) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 14563942553) (lf 1035927976698888197) (lf 14563942553) (lf 14563942553)) (node (lf 11585104749883086422042) (lf 1144026463994478636) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 107598678076773038304280612) (lf 8412679180088710447180) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3178789) (lf 792721504742932492) (lf 3178789) (lf 3178789))) (node (node (lf 855771350710796430) (lf 1026938371845161046) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 12027736550504384708614) (lf 112156629106734) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7584194661) (lf 9372081014206750490710) (lf 7584194661) (lf 7584194661)) (node (lf 3342673) (lf 972880883537870868) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1646761) (lf 8925855751) (lf 1044931881714122790) (lf 1646761)) (node (lf 11068532857727317475340) (lf 98966650617908) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 1712209) (lf 9298185932829023305780) (lf 1712209) (lf 1712209)) (node (lf 17114783959) (lf 103364428587034) (lf 17114783959) (lf 17114783959))) (node (node (lf 1220629) (lf 100059182383109) (lf 120960776110168) (lf 1220629)) (node (lf 31339772796967) (lf 98959536537644) (lf 31339772796967) (lf 31339772796967)) (node (lf 12691792317210304249880) (lf 8412634134196832010298) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 3187075) (lf 12752224355) (lf 3187075) (lf 3187075))) (node (node (lf 14698111115) (lf 102261024309255) (lf 14698111115) (lf 14698111115)) (node (lf 16980091067) (lf 1026940568519524396) (lf 16980091067) (lf 16980091067)) (node (lf 135805324288167) (lf 9298185946023162839116) (lf 135805324288167) (lf 135805324288167)) (node (lf 3408175) (lf 990899679556829196) (lf 3408175) (lf 3408175))) (node (node (lf 1351717) (lf 1144034161180262490) (lf 1351717) (lf 1351717)) (node (lf 7047028805) (lf 119853210615854) (lf 7047028805) (lf 7047028805)) (node (lf 8523751535) (lf 126451354222688) (lf 8523751535) (lf 8523751535)) (node (lf 3391835) (lf 120958091444246) (lf 3391835) (lf 3391835)))))))
set_option maxRecDepth 524288 in
private def p35146 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1cde4308736a4ff0ff427f527d80c602a493dd26f0e2949e60728116a37305540974721a3721c8293bc2a3055230ba3cac85d0f2949d632b885390ba214c31752738eaa1cae42f872a8fef1fdc938c85b0eb149be4308720a4db04b4198526b82be49a606d8080a4cf1054354526581ba0202931c72110c21d0a6dfc52f1b7d49861da84b093eb27d44f980809403280450280808e331c64083883f0e75497e12b82928ec71cbc42d8762a4bb034c040525ba27e0e5a92cc1610101495e132835ca4ab04fc0a684ca8d8f451432885af0d8d494e3d387b3100d494635d91368dd31ae429786e8a49f036c0f647ed90ba1fb2904c5ff0a6619ac904524d81be0202925c7b30f4d20ae424882a90e321c43ce86e58d6e1b943138358a49320442a05247a30a218a8eac6bb23a9491624c852d0a15490e03f829ca48319a430186e2a47f174c322851ea47b1644309523b884a117291cc41301010b0e361913306ee44d416082c324091d3642f874ca383470403151338d861764137827122651e6e405879aa46f126426547118e221dca91ac5ff0dc520f641e85bea46719fc37852038d6a19ac37348658d86192416082c324061482384c70910c948c615d832ea45f0a5486a522d82ea488a915c8730ff947ee35c850f0a1a16d48fd52298d6e1ba28bcc6c322f120561cd886510ce1eb2386c70d102904de0798136a44f17fc33686e2a3af1b0c15d91d6a44b13bc26552238d860aec1c28372a4431b0c1c486f68533472c3be4295853201dc14a521f816211e28a6c6c3030e453290ec687025a0cd2274c77304f9138e274863d09c5486e30392198d6e19b43725217885e10ac01552158d6e1b1c909c78524231adc33486030dc915ee2a4857aa41f154430583ed0d061632906c5ed0da31944368520b849e09242b65209a2921b8a41bc711106e16fa41cc5bf051220e4433877ea40f15442aa8232900b1c3440251eb8d8647aa3ffc8670ffd48162199203886200aa900c6e3230346043ff51ff81420ec407d802aa3fb179443887111082184a8fdc6250dc547e62a9855500551f5642487d4a3ef11fc23c51f58c2647ce432886710851bfe37f872b01650c3619f830d027a0e728f8d13d108147be2f291dd0c2647b63be8873108147ae1bf86dea3d317fc8f3c6b70dc947962fa85daa3c7153c33085f30ad9478623f80b108ed0cbe343812d065d1e168e588708e1f1c3c3c247838d6e1e0a8efc7811053217441451dd84c20a228a3d1470b7d476e23f8614a3b3035c14d478384c21baa385c5bf1006212441e46eb8dd621e438587830511475e1c28370a3ab0aa41ac51d3892a1322371c6b70dc547463fe88730fa1473e1358288a39b1ff48e5c87310c547264248782a38f1e0c4248878a38b03ac0884231809608c28e1c0630f32470641f8718a37f00ec12481f304310bee18a835285e30bc431c82faa37b012c1258230a3771cdc8dcc8610ead05be24f851a82db05bc005816ca36f03c4077864aa36b0ad41b851b3825e1a1c09851b185660cba8d7c63f0c9213828d6d033048e40fa8d5c03902b202028cec581081a46728d4c5510b06176a8d3c66505e941760f98216a0ab197c17a5051a0a241541fd905ca09f413c82c83f320a9413e1fc83ff209d46961b781f904e5414620183ff20a1468e30591a1884a176a8cec04b2339467e025824d0101467611a802907dd466e026840d010146662a886bf0cfa192a8cbc353232b197c17c476190c21d828c8c2492321464e0ae81eca323012c0f9823480030034002800100c60f5c38987c390be1f0a367c71110c61b3a8c7c6bd0be6198436d518da31a1b3c43187110f3a213c1ac85bb0c5d46362d685b10c5e0d648c5c85310ba1e828c4c0750a09461e24a84ef09914616439879ca30745cc29f51818e1221d2898d1310a4145fe1f3802aa2b7151c32b85eb22b545f615a82f8a2df1ff424b83bd0e221f84258479f972e45bc7098af30f3e37bc8aac52702ee1af4216851ca27313bc29f479f972e45bc7098e150d6e14bc3cf91390ffe1c2443a9154a2f7153c2b5517986e60dd431c85c90dbd1e7e70a8b9722de384c297879f220545c63a2885b0e5d320e343864a8f3f1adc1bf83811a82320c13282a306b21e7c3d287090e1a21d440286e70dd218948b8516f8bde38548bc871110c61adc8b786c8a2f32bcc70a887122f214bc2988def1baa453e3608177229d45e670a86b722ab455437451718b6a142a89cc6b70a4e37bc297913922e145de43e839b0f631c3c3d8517588221aa28b9d13d101d45c629385291bde360c20e850aa2df19446d8516d8d9a16c41ac516b878e00aa8b4c6c1093e10b428c51678d82453a8b2c6530bde1b228b1c6b70dce1ba430d85ab0d9145661ad862122b1458643a915f90ce1e7a8aec2a306b1456e1058560a2b30d742d886c8a2af1adc3fe87ff0e221c2443188750d8e16ac37151558c0e304a8a9c72b10be1f628a8c6b70dce21d438487ff083a17c48a586290a15453e216914d893e14828a5c6b70c0e098437291498b7e21d48a3c8671071451635c84970a15450e1d484070cba0f3a8a0c607072e1b9489fc7ab227b21cc438513b8bde1b3289cc4971b6144de33686e6a26b147c3248376a267147c898c4a5094e00aa897c6810ded44b603a807b0539) (ReplayFast.packedGroup 6 0x463489852fd90ea1ffc89852fb8bde1b22363c7ff0e121b1a97cc02301794bde1de84ef092a195425852f58e021cb2979c11925e31d0438352ef8cc245ea976c6750de14bae20e883aa5831574945c4b10fce208293cc5ed0d9149a63069232a4af17dc29486d8a48b1074285520984a208728e5c2590b51463625887e3100145b6079812ea2bb138c27084a3025d45661de855ca28319d489dc60d0de111d62e78474a26f0ea41f751358dfa1c1a898c41d228921ce32b92c090cf1ad494548618d6e4822375c6b70dd5217e35a918c90bb1ad48b6409d808e0272363c6b50d8d216e360913090b31ad48ac48578d6e45022b5c54f0ad51e0e303878290ab1b0c89a41258cf20492427c6bb22b921260209278908f095c934483f8d6e472a41ec6bb24ad20ee35c9244906b1ad489d42fb82a60bea412c60123b9206e35b913686bb1aec1ae455d8a8e1572082c03102090836019820c878300d41e043bf806a0efa1e1c035078502a601780a8815700bc05541198082046208bc041022d046e020811a822b010408a410980620422059c03f016502d601f80b4844f010c11343c5806a0f12083c031020d0f6602283d887b701141ed43d7808a0f5a1efc04507bd0f7602283dc8dcf1adc37345798a9215e23bac8670ee9205e433881a8e3721cc38d47dd90e620923c8c8730f211c1641f87048f7b20fc3de4765907e1d92392c83f0e491cc641f87308f9320fc3ee47c7907e1f22381c85b0e051eee42d87ba8edb216c3b6474590b61d1239cc85b0e711ece42d87c68f1f1ecc3c7477b8f661dea1d3c817074d1fc640b87f08fcf205c3f347d7902e1f5a419c8491079207642488468f1321743c447e390ba1f8a406c85d10391ea63d4880c8f831ea43e0480b8f5220d23fdc7a90ff51f7e3d487de8f9b1ea43e64809901620ca3b7c80b0edd1d9e405876688472184211470190c21c023dcc8610f711d3e430874e8dfb217c37e47cf90be20223b4c85f0ed118be42c862e8f6b215c317471d90aa18ba38dc84f0c5d16fe41d85be88471f3c21143a78f6a0e9a031c71d00c51c5638d80628e271c5403147078e26018a009c70700251c1638280128e071c0c00947018e02004a1acc6bb06b10d6e35d835a86bf1aec1af46cd8d6a1b32287c6b90a1d144e35c85128a171ae4285450d8d721432288c6b90a21157e2a3855e8ac3151c2b051b9809246e2919c6bf246546ce02491b2a5d30924118520b8a9e482a8e2c039238904de024813682df1b040b751b58d8646d282ec24920b9469604f91a4a33b093c8ce4233809608ca11ac04b046908e6025823887df01341f746f58d7e1bd2379c6bf0de51bc635f86f08def1afc37b512f8d7e44ba11bc04b046d085e01d82168a3b1b0428e451b8d82146a1bcc6c306f1148636085208a331b0428c451f8d82147a36ec6bd0db90ece2a983b28b1b15442c64131809204c2099c049026504d60248134817b011c05e40af806e02ba088c039022104be024812e8adb153c2b645718a9e15c22c5c5510b1516262a885888b0f15442c342158076085210ec03b0439086601d8218843700ec10d43cd807a0f321e5c03d07950f4601e83d0879f00f41e743d3807a0f4a1b8c6c306e10dce361837286eb1b0c1ba43778d860dda8b2c6b522c915be2a7856e8ae7153c2b946df8d7a1b7a36dc6bd0db51b6635e86d8a5af1ad496b523f8d8248fa903c04b240d450e01e91428dfb1bf4009409d817a026c04e85daa5cf018c08287370e294b961f78553075e192a971c64b01fa4b72970c5d504e209bc32592df8942128c01552dd8baa4b72941c147006a4a0a96ec5d3014647e296dd077210e0c0c7fc52d9838206ec04980aea5af1ae435d8d2ca5ab17ac1058278a43b0aec1c2921ca5a701342714e0b8a8e152470552a1869a4a82092c34d024a0cc22b5c65d22ea15aa817c12525911ace8298559205d1ac635886310d654b4621780bb01454b3e0aa81530d594b360b08352a597109423c52c98a06138a950c34b01010cd6024804b06691e9e3d387b325411b3e35a86cea58b1524302867125894b1e1358870a58b08942bc48718c0e1e7635a88708e231c443ce52c3a3be0a22960c54710321e1c2af82d10b1e0cdc35552bf8c9e179c364c6b50d914af616882790f161de64248778a577395c75882cb1de14ae61bd92b7807200ec32f917ca56b19cc8c652b38e9a05a2958c26b23a91b2e35a86caa2bb09ac8ae51cb893214cc28648718d92472c43852af8a661b8a367c6cf0f394ab643792ab8f620e5a941c4ad25054aa6269864aa537082c94d52a7858a192a949c65f25254a9615a829f13224a8e35d826b06b14a8643e9210a53f0ad41bd82f8903f207c424878aa53b09948ea529b8cae151c2f582610abe09e494cc81d10ba1dda94bc2a106720c2a94ad1c90f45462e8c5862ea52700e401d82b325251df6439877ca5270d2417b4ecb847a3b2a93dd27b00c54a468c287aa8ffb1ff4439880f0a7d47468e8843ea51f01b40388292a51b212440f46ff807e1bfa38bc85b0e2e018a3aec7df03ce1ea43ae528b8c9e179c2a382f703fe157c3649289903a2174434528782a602023fbc7f709f94a163f9874190be1d02934c15d24d1214643388510c5d1c6638c8062a4e3079c9388744a50749fc08392818fea)) (q (ReplayFast.packedGroup 6 0x1764137827110b5531e1c3912ea98b0ef4a4d54c3884e1462a60c7310ea5455e335849922ad52fe1059358a97b054409854bb8c1a4882a5cd2fb23e65282a5bc2a10ce61c6aa5ac02504612196290843310c952ce24f84e0a9630fb434184e0a55f19ac95753998cf64e628d1c55123454e663619398a95f44f492054ada49621f48f354ab8b2217f4a5054a984a20a4aa53c12d09c552968f385b706b1528e15d8370a9431794309549f90661c729acc2d105424d62a4ed28d1005526e2ae843f29331f5c410517587a6104c8ba549784aa0872a4ac5ff27e5524e13293eea923167c357548f900a21b4366548da5220e5aa45c6bf0d025226159864aa90f09941ac54858d0a192a40bc8171085520e06e81eca9030ae408682f4a8ff17d422e846522f603642d385a5010151f62c8855ca8f718f435751b18cf60d248d85479a3e21b8a28fc181093e147a8dac6c3236951de3cf8dfea8eb04c41c58132a8e71244069847ca8e303d407b868f8d361a3c325546f826651b607b80f50c9551ae1eb87338f9a1ccaa34c02128cf033ca32c1c90179518e0aa84d90261518625680e50211119e2e085cf08c1116e23385c708bd113622d844d0bb51d76065875d090d517e15b82bd06a55176160826f06ed50de1f983a3020e50dc1df545b8eb2079a8d0c3cf079617d48d05459805e032438354578afa135c1f754558b921764231545382ba033c91c5451882e1242a27c2e702215136332857288f71f343a5447588ea11eaa25c6090ded51261df87c10e51511e06f8490a88b115424854438536510603f943f80f61412a14d429092150f6a1b8106a877183496554398b82173c23154378f821cfaa1ac08d0dfd0886110859523dd4fa62f093e8a8670fe438b54318bc250be32986c8a7cb0acc9f2542d903a1ebaa15c6630dbd50a622584570bb50cce1218033008204fc8e0432b866618fc1955427828e03942628118a84b096414b542390561c729f0c0cd27c1508607c864aa83f039408342ef84aa00948db82ef283b159c10c541b8bea506632e856ca82f12ec2825415863a0c4432554138ad20f3aa08c44f0795503e0738106a81b167c1e6540b8e86502639b8106a80f0394a02c1070e6a500e3a088488ebf089c3b4875e8e7b1d9c39e5401860607c411353fd810a4ff29ffd26f0e594ede08293b7022d4ff605993f90e591d46074816b022e1d143a853fb8aca0f3a9fcd26f01551b9689e91850dc94fde3d687ab22be44f437253f58c8e18ec19853f38d764fc441987a310f21b929f8c6230c564fbe8f393eda2c20d629f5c42d0a414f2696f93c909c204a48bf53e9a3ea1b229f3c253042d0b46150833905a14f9633d832ca7c704f49e880e90e5e1d1408b5239807a48e29f0c091015d4f7e24f84e4a7bb12a432550fb893212546ce5049a20243ec29d9048a7b714c42998de0a7b316ac8f353d7a316213a9eac62706b14f4e0748114a7a3023405950b588020fec85a53cf81ae497a9e6c715101216729e5c67110bd4f2696f84e4a78f18fc32484e4a78b09ac1465137880e44da6dfcdd31b7e37129e1c0d1052545ce91491730a854f0636182bb19054efe24a84b4a77b054409a53bb8c1608bc2c653b9820a4ede39b8742a76b182c2ed53b38c0e1b8a9d8c2a126c94ebe12291c0a75b194497d437586e60dd431f85d10de54dfe2f4937ea7571c9439d53a985460d6a9d3c3af09514e9620e8444a7474a1427d53a1a5c20dc29c4c67b27114e7e0798130a73b18942da850aa7370d249c7516390f621b48b153998576192a9c4c65f27114e5e1da85728dd7181c37553958c161a0c1f68586a727082c32b855ea723181c914538f856641529c6c6510d954e2e32d86aca7130d24356538785660d2417953858cca192a9c1c5e70bde2e429c0c4970a194dfe1de8560a6c70dec9b151b5856a4b848da436786ce192a9bec6c90f0a1b9a9bdd2e106ed4de6212933b8c164cea9bbc66522f54cb632e932ca6eb16e428546f58cea1bd29b9c09100554dc633b858ca6df0a8432993649bab19c43398dd4a6db053c097536b856a0dda9b4c22505114d9e2f78b68a6cb15243388852a6c70ad41b953618b1e16229afc6530d954d7638b872ea44b1254912535b82aa04d29acc78f0c5d4d5e1268236a6ab163c2b6535380ea12429a8c2b505e94d3e0a8812ea69b1cdc389534b8bea0f3a9a4c65124f2473489853478b5e1b229a2c18105854d0e24a84b0a68319ac27786e722e6150228fc4270a4a147a99fc2b50c954cf629486dea2f30dfc8bc532f892e4cba996c67726594cee1f68472a6730eb41e553378cfa18243785157a2ae142c2d785b5266b1b243c286e2a6671964429532f8ca21b1c8ab850b10ea4cba998d13d0a164cbe2da86e2a65b167c991532b900a1432991c5870b161704905932304614ca63c286c8a64f07dc10a53258fce21b2991c1f30ad94c86923835aa63f17a42778655092a4c761de84b1087e4c6e3ea87e48fe31fc43da5319849e08c298bc25f0bb54c563ff850aa627197c1a95311877e1f04031530f8be6198436c456b8b4a15aa1e4c5f5079245ea986c85110e94bbe2f992eea6170ef48c65309813202f2983c65b24ad4c1612d85a8a49313bc3639248a6070dec1bb530184ae0d4a97fc20b10e545662f49158a31b) (ReplayFast.packedGroup 6 0x91c83b906321460ca4ab9457f847655dc84381530afe0d4a932c01b002a103c93255778476009411f9575846241daab9d51b28d9541634f946c8d2303ac2bf80f520a915feab990a30d2208ec7698ed70afe0c643429077283a08f4831457f8d2203dc7698ed70afe41dc11e950520c515fe0a9957321461a4407580f504763b4c76b857f283a465aab9c69101ee3b4c76b8245048e418c84395058cee0b62348c23b004a1a448518241048e41dca8290868d233b4c76b86910cbe51b2ab8c53d23751a4607580f50c621a4417a541d81ee0094a3682d9283955be11a9076aadb12b4ab5c3cb212d55a61d484070795559e2088504aacb069c84f5563819210f40555561810e02aaaafc67f2a5955761fa83d6a4e304f49388116aab7096c040540b82be033c0f64ecb8276502c7655559849a0d4aaabc5c708f94e7e0e1939eaaab10440405553810a554606080b2aa9f51b4098554d86420c9c325554b8d424292a9ac1cf2a69552623790992a8f0e8c18bc4c707ad0c3e18b830f0c95231e12a919a918b231c4628080a8670114a195545802a006c04042e983ee0b1216cc2e905b2192a413c851104e15eaaa1c45907954c4633c867707dd0bae02283a326210b6e08882db05d6192a89bd1372a83182c2c440978286503a04ac095012e176aa09c4132825535e12494d6aa7f01dc03f80af00460f2a38cc0310e3154f6018814708021c62a9dc3a30aee0f62a9cc1d3261154de229952eaa6b05549cf5533806e0354040553188d611c42ed552f882a1242a96c60d0ded54ae1c58230aa53099437255278cda0ce492d91e6aa4b0eb41e855238a5606848c75521898a045aa8fc0d90896025c057551d81ce0b2c082428180520fa4119427784ee16c4140551b8ace46faa8cc13d01d249c408a5517820e4a0427b551581e646e28c4c0792311544e01080bcaa2308f40f8820ca80f04eca0351bb83ce46ec083550f806a0ff48e04f4b881e504279ecf3d0a723d2a9f1c0c327c554362e585d300d6011c0268065092211daa85c04901e647e40b9812eaa1339440a38e9eaa0f04ec765c0e502293aa67548ecb1d6d396e0a581431cb5541618c8234aa07033404880bcaa03031ca7fc087015153f6785853d1e1d53ee1de8f049d5309141208ea8a9f31cbc05954f785ce3e52a7acee704823aea79acf351d3e3a8c29b8e9c9e6b53d479885391e6953d629e853b1e7553ce3a38116a9e3039c94147218e42079a7cac54f0aaa3e5274cc5591d3153be09e8116a9db1ef43a354eb808a010473754e98c76191427254e7817211e2a72cea11e6614f479c54e38a9e155412a8218a58317a41de92c0a9c33a642568e9ea9bb14b4a6ac4990a1951162a78553079d4e8e2a7855123963baa948c8090e29499e19b83969f773cfc79b853d1d4d3ee62c88f4e9f6b3adc73082cb1df53ece20780d908a212427d8c54f0aa236bc6dc85911b693ebe3d3884e9f530364a224f9b8c76191c2a8855500f6058411983309f3318ec31a841724cd3e5612982189e5b3a4c74682cb1ca139de7968f3b098a39da7c7c24b04653e1e33086de82f705fc0bd802a939b18348974881a53a4a441cd46b18a6614bc68c45859a2e14c4692458386a60bf49d18118800f01040038f8e89bf1f1c3fc43e583f60b12029c15509b204ca003c4df0cbe010c7cd800706323ea426f80451f6247147c380531f6a450c32e869b1f5e46fc2c28fba80a747147c380431f36001c18c8fa909be0f9425680531f5d0f960218f9b126a0b2c7cc865d237d014e26f804522863ec2003c4df008a3ec400391431f5d001e4e68f8707ca01147d8858309b23ed47dc84bb09be010c7cd84ad1102001c49a80530d62155c8df8f990ab20b2c7dd869d1f51014e02485390a6e3e547d9815101ba02048cf82491f520b2c7cc4007895a3ee425d8009000e014402982c70cc6042439d873f0f7a1fec1df84f7086a14e47db8f950a56393e0ca9166939b137c32f91c492870ea41e743e5808a3ec42c184d91f6a3ee425d84df00863e6c1f2840d0812101c8c88fbb1f663ebc7cc85370ab21ac42568f87238a199450146b18012014402984f707861ef43fc458389be010c7cd80451f6246747dd89431f6a1ac403e807f02660094075858304691ac64a18fb5008a3ec40218f9b233a3eec4e686b10265273626f80451f62009c01280eb07de160e7c380451f62010c7cd85830c62197c8a1865d29aa3ebc7cc84ad0ab227324a1c0451f62010c7cd919d1f76137c0aa813301d6197c8a1869f0cba3e1c7d78fa9237e16167cc82cb0ab2250a26fc0431f3601147d88e4f1c9a137c0aa84d908165374099802728da16141f754dd80920ca419183190d56160497254d9885a11e226fc0451f62393c72694e109be53740228fb1008653647cd44df89ba137c32554e180863e6ca7080451f620c8c0fd94d9046953861258fa6a9bf1d5c39b8104a9bb010c7cd80451f62537c8ce94dd0d63054c35854df86520c6435654dd8266467401286b129b7093411a54d98b02161435451c5829e4712a6bc1f30429535610c91bf04aa16221b8c2c104de0dc298cc58d2632161aa69c57304aa45eaa68c68d0d32192a161c1810a4a0b0aa67c049008e077aa65c18710ca532aa66d4c906ed532e0c394c906f121963248864a993))) (q (q (ReplayFast.packedGroup 6 0x4b32a6fced31dae537c7fc953da14a54ce34b868b28d9537e022811d21460fe47e78031281a0b648d3903501964b36383874101c6045417e804505b2047485183f9281a3f3c01891c10e76038c08282c706724b3484351a7a81a04748518fcf05b2006c00a815f234e426c20194df1ff20104a9e90992a66104484b958500620b64a198723213e06ac0ca8f6f2036021cab1553da9be3fe4020811d2146469c84d840302be503416c801b002a102ca99d53301023dbc05f80cf28b23e7c39580850165537e0af94df2132541620582eea9bf03cc80d811d2146469c84d815f281a3f3c01882d90036005401394df212e1044a9980811ede02fc04394330e4602ac21a83caa9bf0114079901b080600c416c957b1ede49ee04380c924f6558aa0ec72f27a150367e7813b028e05147fc909d2336421a8d3c415234d466e7698ed709f31a4ca82411d9f9e006c08e84f90286051c81a919b21394e160a8815d25b5467626190a089f304747e7802709f2552c84e8567895a425c84f84132a8513e6abc80e31f9e041c39f87fb023a009c9c290970826159c27f84f907ee100425d909921361a44228940c8acf4e1484b811d233a3f3c16c80e30ace54f47d9909a8acf159c08e53859f9e038c083873f0ff61cec08e919d05b2543c93f8567a13e07940d59034823b047434a90a4823b3f3ca0e8f6f023a3f3c071801b002a041c2b380bf018e0324060903521363e7c20b91a7010242740a887db2b023fe22b3cf6f023a038c7e7919d05b2009c38c83f1270a10d42b383fd2ad5159e7e78f6f023a4e1421a919d01c60b6438c83f1020e1cd43a08027213a55ac1f880271da63b5c1f983fb2132426ca2b91a728da40d47fc86a70acd0eee21a83f10aae0eec1e69096a70b467407181070e761c947698ed70156021c042901b1f3e03cc07d80f91ff24e14a29c68f21394e1607182d9020e54f4ac0909b0fb711bc84c411da33a04748318fcf00620b64071801b004e552c84e8147095a425c84f8413079610d4227909b019210048e087130e2e1cec93787db020a02ac1658085210e3e7ca2990350a7a121a8cec041270a3fe28cdc41929bd0866256956d08b2425a08ecfcf04323fe408e80271da63b5ca09919d212d04767e782191ff250749c2811d206a05448cd82d901c6006c00a8719017e020420b909b2b0b0324abecf6f2af706ac84f541d828e051484e86a7210d4e160128027008a010cabe909920ee04ac206858107dd047e0228718823b009ca0e8fcf04323fe40a1919b05b2038c00f801b002a00949c2957b2136105c0408155023a047c84e84ad2afa1c6406180bd1f3d55f60228043213215fc83b557b9f9e55c4abd909caae3032c0a180e32ae14e167e782191ff2050c8cd80e3017e4e1484d957b213a55c62569570aaf70864a42cff91da63b5ca385385817e050c16c80e31da63b5c0698f9f007e1c648cec4ad28e242728cdc2191ff20fc4abd9099290a425c1fe909d02aa0bbe26c850484333f3c1779099290a425c10c83fb21360f1409d83fd213a00540718027081a55f48cd919d0e8e1cc4a2b805b004a3b4c76b93d1203603ec07c8215270a085a1dcc085077155f61fd909b00b604ec06980d91f3e3dbc04283b90e5a02ca1dcc05b24de1cdc05583b9020d469e0af80dd2a89086601282190d4e085410b82b9234d46760af903502c2159e071811329de045425d82fd233a4b6a10cc025213a086410a43c588de3e7a10cc2190ace155c7e782ef2132521484b84ad0276010401882d9003e005416382b928c20bd439d87bd23820f1405f8435233602bc0ae8f6f018e40d210cc2ef2132521484b8fcf0276010401882d9004a086416382b928c21cec8e09055002a02fc8cd802506a20862177cfcf004e55ec177909d2afa5072ac1c0c9213555f609d80e3004a0e8c256958128c20b1c10c8557078655f43db558181c61cd4abec7412a410bbeabd82ef05fa044c01286a72af955fe17e81130036005401280bf01020584abec23125b555ee1f99485212d0bbe7e782ef2af3552c84e54ed88f60f6aa42c02728250bbe0128027283a509c3a18737027653b4a308557058e086216cc2d9210e091c851824320c608fc83b823b1da63b5ca4280f105de18c434e548585b2421c11f907704760094a428232aaeb45c408a54ed895a0e8ca1394ed0785521616c90870486418c12390a3004a08eca42859f0431537e0af9532a90b0b6415c90548d3b00941188233057e52122c1c4fb28121fd216cc2d90d4642922bfc58104690b6616c823b004a428c12095748acb537c0f3431b8a72428216cc01f0036005401280271da63b5c15f82d920c608f4122907721460c6c2b285810d224b7c34e864a8acb0b64831823d20ee0c6c12290a3057e0bf42bf8ff900c2017411d80e31da63b5c84c834d06921a7435391b7213a3f3c2628583284e12b43a1909724de01640138ed31dae104c1e783cb0aca10d432580fb2036427cabbc4592ac23dbaab9c413079d0b6633d82d8a83b504c84b4691881a0fba16cced71da60afc348864b004a08ec16c865d04311a4617e80f11f9e01742bf8ff901c604543a187370d220b1c08246918476009410a457f84763b4c76b857f0d22421c18c831d20ee090411e90a3283a418a348c57f0d223b4c76b823f0486) (ReplayFast.packedGroup 6 0x540ad8415010103be0779097006a04640758ff9023e40d409e804105b21d643ad87172a1e0fc484e815b2a8903be001909b0232103c08595448007047c81a811901d63fe4076901b01e203bc16c80e3004e032c1e284c91ede15fc01a90970006033408e909d0a7a4674938411d803600540ad9554800715fc001840d2146009c08c80ef01e20f1408f9035019603ac7fc813d01da406c07180251f3e499484c93d10e5e1ecc3a283d9023a0452932c57f006a425c0138407079615fc01a909701c60b6408c80ed203603ac7fc811f206a009c07780f1078a13247b78459213d15fe013811901de03c41e2811f206a032c0758ff9027a03b480d804105b21c1c395857f27a23e7a2bfc11901d63fe408f9035027a010401380ef01e20f1406582d90e0e15fc84c80e301da406c2648f6f003600540669265213a056c93fc40b0101499616c811901d63fe408f9035004e03bc07883c5027a010406591c10eb6167629e81e68aff04640758ff901c6047c81a813d01da406c3a0811505fa1cac3e1840d21460b6401380ef01e20f142648f6f0196006c00a80252a424b3484e815b27a23e7c06680810822425c1d183d8881b009c08c80ef01e20f1408f9035019603ac7fc813d00820b640718ed31dae15fc3838741081a4264a9094528aff009c01a8033212e504c831440d881a038c16c811901da406c0758ff9023e40d401380ef01e20f142648f6f019604f400d80250e561d0408a82fd0afe4b6c8d593d1019a3e7a1e2c3f108060fd485183c521311326043802f019604f402087070e26552c3a0874d24de045408b816b02d254040558499253a494c92243c59da63b5c1fd8401212e42749fd94570c950c1e349869f236d047eab28118823b0bf4966411985b2038c00d80151f9e0474851940d099242742028119060e0f140a8859d213603749328081212e1024256811f2131167608c83c502a2132484e8fcf0b3a12b484b927f008a00fc84c8f9f080e033caa2527f9f9e0464079901b078a132484e859d060e04748518405281a00c416c80270e2649bc93f807901aa55b47b79385886a558293fcfcf003e0464079901b078a132484e909f281a0474851840505b20c1c01887070e5606ac7b7808701661c86a328f9e8b3b04641e28151060e047485184c9213a1014a068fcf05b2038c00d80150e32041c022803f000a1cec84c8f9f0e4a033c0408407212e558cabe43c5860e046408e90a309924274a068fcf206a0f1484d859d2ae2425a2cec53d01c646ec29e803105b2167420390992866516a2ced09f0a7a03cc80d80272ada086421a8f6f010e12ae39080aa878b046407981b71f9e0c1c08e90a309924274202940d05b2038cab59097095a1c64022803f078a4262183c119099242747e78027060e12b484b909f095640d406580c721363dbc20782188957054493281ab09550c1e1839099023a428c264909d080a50347e780e30b3a160a8d3d0990b3b12fc8504307899242747e78027060e12be2569097213e101cab48219089e12aeac18f6e860f50347e780e3020e02fc08c811d2146132484e8405281a006c00a873f0ff60c1c84b84070102054481a831b09fd0c1e264909d1f9e0c1c81a957101860f1484d43078e7e1fec08c90a1017e132484e940d02a25514204909b0a6e49fa08cc4c9213a50347e780e31ff2046484b84ad233a501208ccff9023a428c264909d281a3f3c071919d023240d4a028405060e467402084aa860f4674020803105b2103c84d80cb060d12ae84f840500620b64013956d0432113c7b7909b018e0c1e29e91c10ff213f208cd57d270a42642038ff90082047485184c9213a1014a068fcf00620b6407180270232421c0ae9545017e033c38987191f3e49bc8d34119a132101c202803105b2038c0138ed51da2160c25784ab2ada0f3c2ab811921360c06227909e8233010406494590e2a1d0440481190b3616741808303060e17f441353859ff2010408e90a309924274202940d1f9e0b640718027270a509c3a187410e6e041c84f81ab1ede516484d840f089e55b2ab7c7cd00c555ae013840f283b11441e55385804a047485182fd259a132484e8405281a3f3c071941d25b64e141a982c7020a1cd4a5ac7c307b9507617e94b4a807500c38352cd8aea15dcab751a7aada021421a80aa89930474851941d2136100c8d3903501964b3484c840b09da50347e7803105b213247fc80f302aa406caa2956b1f3e00fc3f8d35d27a11326065803105b2038c76a8ed100821c1c8e087190e821cec08286592a96045c08a84950ce6132415087f0aa97032c29d954aaad7033481a80cb1f9e00c416c90a10a76552c7fc80f3036d552e0209505a3821d6c0f3541da59a42642378fcf234e40d49669099004e102ca06811d214600c416c80e3003600547cf803f01865074040815502c23fe484394df212e0ffc38391c10e821cec08a83390209537e1e5843508a24ff47b7541da83a3fe406c8f6f010a030c059872f0e8a462425d8848a83b01d4a8252cda81a04748518fcf00620b64a6f909b082a4b347fc80f302aa406caa280bf01a650cca0e8f9ea59b3f3ca6f909b082a5034071801b002a009496680bf2afe020408a81610e86421c39b8105058e0b2c10a9062a59b3f3c08e90a307f20114a06803105b2)) (q (ReplayFast.packedGroup 6 0x11ca001ced31dae00547fc80032a7a4272001c0f7002a3fe40758fcf01e6406c001807f004e02d402783012ada13bc84d8435213e08647b780c92ac21ca407ac7df090d02d61fb80f52131013e07b91a7063600547fc80eb1f9e0b64071804f016a3e7c01f8718816b0c6c00a8ff901d63f3c071846f2136428429b81070e7e1fec27f404f800600547fc8077003e013c84d80cb018a1c8481a404f88de3e7c07b8027002a3fe485084c1097a013c0619035000601fc25d83ef00f602d411687db026902d6001807f004e03dc25d9311060d013e01380151ff203cc80d808d009e000c03f80f709760fbc2ba831b01d63f3c01882d901c63b547688ed31dae093c12a825b0afa41dc831908728da07c4165864d021215fc39a873b212e1cac3b486fd0eca02d411383a52a220a1414182ff0ab6527a07bc31b002a3fe40758fcf0062000c03f82d901c6047484c80f501ee428c127825504b6103483b9063210e427402182cb0776042439d873f23821fec27b90a10a6e426c84f8fa91ede11bc0608f9e8777000c07b90a3049e41dc021811d2132103484e80f5063600547fc80eb1f9e00c4079901b00fe0b6401384af0ace55b43898f6f086a0bbe937956081ef047484c80f5063600547fc80eb1f9e00c4079901b000601fc16c80e3004e03dc84e83bb212e0bbc12490770086160c257956d0e2610d484f926f2aed0bbe1dd909701ee427408e909901ea0c6c00a8ff901d63f3c01880f32036000c03f82d9004e418c17784af2ada10d484f84591ede558439187390e2e54740219087049a41da177c0f7213a047484c80f5063600547fc80eb05de3f3a1ddc0151ff203dc84e80eb1f9e12b408e909901ea0c6c177c0e30b0503de2c7811d213200547fc80eb1f9e000c03f80271da63b5c8cd84d9210e0fbc988860b28da16248a1865d0cbe092484b90630ab20b2c63240f5802a3fe4001807b00fe03d4851840505de427207ac027002a3fe407b80f5078a426c02d831b01d63f3c079901b000601dc071801f049e095412d907720c6421c165840d213a0c04084873b0e4a1d94a8883bb2ac20ff47b784f9212d103600a9484823b00547fc80f501ee3b4c76b840d07ee0fe408e440d802a3fe40758fcf0006103483b824d210e092483182cb063603cc80d807f05b2009ca8e87350e761f0c3b283d700220e8c8ce820c881b01140018077003e10347cf87b30179467684b8557079d1ece18d80151ff203ac7e78031000601ec03f82d90252072485090350f6647043ad81e70a72141484e47b3a06a0c6c00a8ff901d63f3c079901b000601ec03f80cb2136141484e83010a7213dc9408096881b00547fc840d0f66030c81a87db839642523d9c0151ff203cc80d8045063603ac7e7803105b21fc2206c0151ff2011418d80eb1f9e00c4001807b00ee0b64206801107ae1f0c38380c303da40d2206c045063600547fc80eb1f9e00c4079901b00060b6420683dd07ae15dc1d190a3212e095412d9063210e15fc8e0873b2a3915fe0018077003e0314060909b1ede13e622880ae881b00547fc80f320360234022831b01d63f3c018800300fe0b6407180270f8a1f0c3808707074603140609097213650747b7431b802a3fe40758fcf1da63b5c0a38145213a13e484340f9a522166a00ac00300fe005425d80f9287e4272183d54107dd047e07d942081f3467400a40ef810a0c6a00ac0f9206a0054ab28fce802b005484e814101de038c18081070e6a1d0408f4301800601fc01384ad2ada0c0484b411f802a42740a080e3022d00561839087027e03e481a80ef0226000c03d807700fe038c00f801b002a00940f681710a0a406c96f81170e8e1cc408f81df213e069c07e863f08de13aa18dc0c10155047e0e68f9f011a047a183c0f9206a000c03b80e31da63b5c84a9193038e07347cf831b022e04ec1838fce8637406c04687470e62047e84f81ab2aa23dba077d09b01de04ec09f81411f9e421c84e8ed71da60c1a08cc5f50ad903be0778fcf01f2559481a410b87465572077c0310082000c16c8027023e1d9408580ef2382425c20190a3049e095412d907720c6421c0f882cb041a155cab9410b81923dbc07c957b206903e602082d9004e04f4085901b01f603e40768fcf0062046484d80cb078a500a08fc74710910466085901b01da3f3c07c80fb01c653bc09e87470f8e00c4020800300fe0b640138ed31dae04647cf80c329be470484b83fd07fe047684e868f2145046623790990232425c1f9811e8217038ca7787470f8e4f8c7cf810b2136047402d811f0232425a08fd54921410476085909b008204f407194ef0e8e4f8c7cf82d90232425c01a91c107e61f6a08cd09f000601fc01394108217010409e80e329de1d1c3a1926f000601fc16c80270196427c07790972a863dbc9c283ca81df00d41fd91c08007047c81a811901da406c001909d02b6042c0778f9f01d63fe4a0b93e28007047c81a80ef1f3e030c001909b023203ac7fc813d01da406c02082d9004e427c7a59097006a0ff43f8410b823e40d40778f9f0186000c84d811901d63fe409e804105b2038c2048415081e426484e90972a42543c3a340ef8006426c08c80d301de3dbc0d8909e81df0464001909b021642740758ff9023e40d409e80c701de0c6c0f3410b8036) (q (ReplayFast.packedGroup 6 0x1e6e0c39554890f100c24347278f361c9aafec3392bc557ee5ca859117351f660628487286a1f62afcc043007e0a3a9d2c3bd274957de2c7941aabeb0e5c1cd8403048e032c0a49504abe70ce41cb55f1a48e4beaae6d3d102925732af7c67310bd57b6025804d0b1957ae3a1874f02d157a60b1850c8887107422155e7844a2092af2c1f3046552ce33f94b2abc74ab497d55e1816649ce93981e68957021c06384aaabbf17d48bd53b9a7720452aeec0e70209159607381430ac9576e0188035096d57662c795d4abaf17d42b755d597924e545e855d3852a427aae8c66526f5528e1c394a2ab9f163c35755cd88064d72ae5c5490cde1c6aae4c21f23dd571e216851ca54f009c01492a68f1b1f9c3c6558d8caa178cac69158a74b12dc9d280ff014a06daae2c6bb05524a74339918aab870e4c855460f877a19542a3841d0bc64a343ea883322b2183c21f53878cbe4e1aae0c0ff096956fe135835c8abb17ac94687790aba09f41da80a508b556f69fe827c8abb17ac2ae5499a9324e923e7c7cf0a6956ee25887b58fce1ed2adcc49f0c9556de01483c729a556d615f802aab671a142c555b18a2216f41ae44ff8bee13faad7c77904f95236a469460a3b7476c23151df8c02472440e882526c252822bcc28923be15e2ad6d1c9103a0a243099361843e4d82ad5c26b291a0d621afc4970c0209ac35d85e32b1e1c2c311862b06bd56a6304867d0b110d7e35d8801100e214c92585bb06bd569e20883ca8e17107438555a588f2106c41955a3886e1852ad0d44d0ada104c1e5559f8bc6177c6bf559d884a118a9fcd3f90e25566e013818cab33047c0c6559781ae02ba385c70b2b1d013e079804eab2b532443283768a37146c28e86490bb20dda8b5c66522d5564e1bc85d10bb21bdc31e8520ab231524338822509ed562e32a83bd2b16563e24b841d0a21563640b8612ab1752742b043d18b82173c22e43ab87560f421e7c411079d56263008612ab0f167cac2c6770b1145ae2fa917b22d615b2ac1c211005556060ff8278aae3534cab883caaaff0eac1e5557d872a0dca07ac0f500c555ee32e859f265a55e62b68571080e0ea42fa83ca81f3100c07c557782b604421f5c04d07d600aa872c5cf0a41438e2ef85912956205c9c947dd8fba2102098c15502613f6e8728fdb095a438aabac4970a210ec61d884a8a35f46bc8dc84eaaae3534c03f8413042a15b2a51d4a30ba244baab6c5e504f955ae0ba9554a2d708448b554d38ae6534c10a5565a19e3f5425690b6aaab0aec1c28378aaa34abc24c8533262a21d2aa5d4a12a9320dc420479784d60aa4112830b86160a248e48796aa8f163c30952c38c0a4b0aaa2c0b908e953360c394ccaa8703ac098553d8cda44f48c291e70b6e4752902c5e70c9e157a15cc6490572481429054538c02514a253d53b02f6146c28e84a7086600aaa9dc4a508621462961c225258651f2a6fc5df29be54863889460aa3b17fca93551784c24b52a87c26b257e491c8ea54df841652b61328278a4b3218c2db9258a95305dc290548784c2459496a94858ef621ba994d32923cd51fea179247109d51f62c892c4a8c30a8ca4348278a92209aa14c0d92851515e32e947ea6f71b0c9bd53a18d864e828a4c6b7229102862eb80a0a67f178499f43b982860ee22c1c1470b050bae1f982ea85b7056416d51bb828646ea9a0c53126814b8636192e0a5cb013497253778cda4dda7a5c4051e954d0e3289342895f178425754538bc2184a938c0e924e11a76903869c899303a426446b1827a079a2c2c6b10b0908862fe8220a7e316cc9f852498a5a49228c6c49723194c2e32a930aa3df18048f7544f8bfe48628a1c3f72285512e0a2951ca87f03149e85427818a02caa10c3ff2a75507e0a09520820f050c08353fd81824ff2a0ec14128c10e9e2a583a6a823035ca54479382aa1e4a27fc38109fd503620895429f3705547cd540582b2513a9f2c34927c94eee34293baa807094410b53838bc24e0a424c13b1091001e01f80069287101c4a149cd871627329fdc41128894e1633e944aa5d307cc974505d807641729bbd4ad23a945262a491492421028608f80a103194d2e95694308e530ae4394533fa6524862988cda50bca2d92966c1472a2d4a46a46884ea503492c43786caa4cb07ac0f48080a4b346141ac520b884e149428e51a78b5616c49f7519d8d0a16328cdc25724b1454e12882148f27136c09944f790a21e4c1854119879604641e744df897e14dc8a184df09ed450e25f83d6a13308549bb8216a03719dc2c34f878b8e11e27a5c247029a1c5a76bc0350f761c5c00483be9dab0304042853b0166454c2434ecb8ba2176423e4c6583fa09ca3fdc67909d5027e050809f0bb51f7e21a95688fb7037ca1247b381ba12423b2d20b04651ca615b802a8e4b037c14b472187523d2a2bfc85b031200aa2bec5ed083a10fa2b3c6c3267d156e15b82b9242d13fe294942a89f305f40bc91f8895f4bec22fd1f30c2910369e880e92ae90f1639587410166002c08a43bb8c020a321d2c38526c50c6e2a485fd106d0c062f98f8685b321f49144285a696118a141c45f08c617d44a142198bbe51f20f8c20b20c5071e0728eca823b071c28e40f787f6551a05ac13b283d013e0a98315025d00561e595690756) (ReplayFast.packedGroup 6 0x34cc2f0914126961bbc5e896fd10d6472440e962b090234045a392caa69719d4a9652fd893e59ea08dc11b229e34a264cc2a10cb2214208dcd0f02365bd464c934b1a661b8429797091a860e3c294910c993334046878d3302363264b7a92fd26974d2c6a252fd8cda14bc900411badea27346a28d3302363404687914f1a5214bc97e9228823727346a28d33025a0bf4b7a84bb2e0645a4694852f245221d43ff8d0f092e4e04809850b01d21084af5811aae07343cb8189cd1a8a34ccb7a97090a4a34a2b84c52f2e0f48a43638874ae0b07e419857038a52350ab80c15f0102102c20a8474adff07fc8f156f98e121b329a5c67f269654b2965c47f25954d2eb7c8d32860b0ce49a542ff85fe0c1442956f997a235048a086ef2df23404b7d8d430bc21094b7e886b23922074b15847f08f22d1e05883bb04c22d1ab7ec5e10da2343ab7dc6f922815be66a091412dea178c240861510861c24b7b86f91a855bde41a8b46adeb35043008bd0ade7181c5e856f18cea1bda09ac135025e19e4a3656ef8d3e135432556eda1a63f6425690bc8213051c0738108add7135c23a5133a2b20ef4a4c44df87ee137a31cc6390a4e44cab74c7050ea605a2b73c58f23c55b9640e87a2adc7039438c55f1abe24a72b70c41d10655b3e24c92b4acc3478ca6b8588ab6f1af4b30559f8bea56da8abc52f22ad4dfe32a937ea2b319548ac53938bc2567a42ac5eb272518e6293837f03020ddc31c96cf10a916fe9b285beadbf09ac41c56dd8b821b6ab19c67d2c655b6e23f8462adb34ba4abc56d783f208e2b6ac6090cfa4ba42c4531ba6361112266c04500821332b69c5f32c4d5b463888358ad9f171c36f5247a48e4ac2b66c5fd0c215b2e1da858f25dd5b2609d93b781ca4edab63d15f25454c8699086ca98d3358c27f8c68ad5f1a0cb5756c59b3614bc6d256758a4e59d2b61ce050a5e37d21e6c3a907995b063149244ad7f12042f18614ad7b17fc3084b5d8bc62d729bec52f26f91b7635d860704d620ca331c6630db95aee2f58c7cad734e5470956b7885e11e29a6d24b10fa1e9440284990a661b8c2da851282134d3408456b58a5e4912b59c52f24a15ac63148510ad5f0fb427556ada42251dab54c2652d515aae21e84aaad5317fc9bb56a78e2209f2a11c54928464b12addc547077a56ea332d395154915b62fa866522f60f1c2b6821122d64b7c394810d02e204a407e414f829e04caac1c6652b055a968d39328ad47125c21956a184d616b213dc26104f5574634193228d9f0ad4ae845ad8d9e0d62219c4330b5a16cc994569f85525452b4ec5e10d914cf62fb933cad37178cad1827a8e1717c4385569987ce0eca991d17b2ad24c8ab4bc26526ed5a5624b84951b794dd6434886310a648ac9ba56938bfe4cfa957c177255d545613293ad248e0d6228dc37f0a354abe34183ed2962545427544338d6a2144429887510d210ca41fc83f23024abab48c66306fa46d2b47c5ff255d593635c86e310ee593443a568da0ba0cc2b45c5df27264a6496a56118d0a5842b44c20b2726207e40f82d4ad0f009c0129570a7df181c13593eead0b127c9e0542b870250aab41c5e50bc62d52b40c8531002142aa4fc6b70a92180ca4f567fa30a2062b3ec66307021b6a727ce4f22d159ee29294c288631924ada84310a414f6643487e3096910ce9ec86c882ff05fc219852090e309942f78870acf314cc56653478ffe1c249a3957486e30dc411956538cca594c17b56778bbe20caadac2bd2b6959d60bb816eace719fc3255671aa521dcaac1d6272b0559be16e864aacdb103c239566ba2be583c8a356698a320684290536984c24da228dc1810a4e146ab33c49f0a4155f60c082b5260655f42ec914caccb44f43b956638302459a17cc03b00720be2b30c6632911597e8c29460acbb19fc37b5543829e550ab2dc3ed0d06182c98c5659a5fa1b9ab2bd64915655956341937a907315243028225107148069009130aca7084c1088232aca32014898564f844a15eab26c8532c971ffc9ba462f8d6e18bab24c37f2459591e2f28614a65f14cc99756458c0e479ab21c29f06b152963d094a48c5f4fc431788532496529643b94a4a7e316ec9f8564181620a42940d281109d58fe2f79328874b05d41d2563d84960a4a921c07924850b0e1bd82c2a267060489955938712061cac9563b8cfe4882b1cc177241544be1c5912eac6f1834a6353b981ca04ec9dc52f1a5e2045a3c8c7910f5558d60af81ec868f0acc087834705e958ce3048586ac6310441e9562f903a204aae0c4932b8158b633085f30ae558ae3008614ac4f00f401d8572ab43153cb135583ab0656829b1c38926c558a614a909cac4f159c15a84a126f656840be821125bd58962c79394a617125c985562382b20442ad7c5ef25f60984ad7886aac4304ac25180fca4db1a1c936561f8d0e4b82b0ec1750729586e0ba8abca6c705d49b152b58d6a0aa495a56198572585e2e9864aabdf0aa432895eeac2b213c60d56138cf2197c15a92e126050ae615b82b8ac23182c2c3560f8b7618ac1ac4727868a1c9c05555ef892a57bab06c6fd0e3d582e0bb95c6ac0b163cb0256098982214ab03c67b0cbe0d243575605866e1abab01c65d29a551ee31b947aa6070ad4981560188061c5aaffc26104f1))))) (q (q (q (ReplayFast.packedGroup 6 0x25c60268047289a25c497a852f133a52be306842508f94bd6a268971009a011c2768475084a11fc23e853f0c1a182c40792f513395136026804708ea10d49b3c06500d6124298bd24102354bd6a57811aa29b01ac0338504941b1c2495f4a0b8816105423949e9ae5a58aa463c03b118d230612682308c7f18fc29885331bc918fe6e3852f1b81163613085ef0c0e1adc20e883510d6218c419913d0c4659122c3c26105190a46336929683130a442c3858d031218fc4608ddb0a623812460c37f0302230429889e713d25652460ca0b141a565231fce19146e28d431c4189885a453457c8679085a45348b38189117e062c46091f9093e1b0432d93990c7e192a2c6c5872cc616328bfc049009a13aa31fc63f009a0b048bf863e8b1b0a442c691af95f62b442988ae6905b550c9cd4433854210ca31fc63f235d16362c382910b1a5d641c28cf3105a322432983392bc62e7a416ca37030e28d4b97458d8b0e061c2c694cf299620b48b389e6905b061ca6794cb0a62282a2c6c587070a061c41688750e121632416c82d0a624bd490d916717f14bd68b38cc6905b301c90d8cdc8c7b4bd4059458d8d961b3432893668b0f0a446a48d350a62347c8a78aa68523564cb868389229e347c216860d131a262c5e9838b19361b04416847308fa5d0c0e980b910b64facae385550c6e124c31e8d110522046c2c3858d28a207e42299530852334d427785550c1a10b423e80b9016211cc33986c10a92181411296fb1a8e1ad4ba88c41289a34ecbad932510d6340c8e48453262e0a42a26c2112ebe17d4227944caebf51cca28840f0ae120b6ac9970d071234d48a78d1f071620b4b0585271a8e3444277975d1a764c942928d02aebb19742cf867c905b0f541c4838b1936453c68f867317a6046c30282250af620b438791dd16915d6e95f96fb1a8d5c365539593070e146c56288c1117e5cac5498af90ca2060498196f594fe57f45295593ab2654b4216863d2e19564e55395930cea5bd2ac9c63d2a5943960c395930c7e192487257599a922bec51b8a352995578604295e0aeaf0c0c113536d81d64db293fc04d24fd56ee32a95baaeab599c2e7965ca55f127c9574fe1a1e63f8425690feaea721d48af9460851f213c3889516850f0a3c2db8286aea30a8432c84f7867213dab9dc6052e755d3e132879d8c0e1e729a6c66b2699452630182650be24522ba6c40907dd5d2e15186530b59585e31086c88a431b04b0b8520ac33197c360849f0cfe5864b335749892a19ac31757478c7a1bc2ba2c22f23394cce24b933287cb154434183ed0c165abc325858d025a51b41f25641ac8211f2ba1c42f017611f2b3bc5472ced18ae314861d0c4618ac42f444781b25142220c4470b5e1102ba0c84f2dca5622b8ed71d10c55cfe435928d10a94fb6132879d8f3a5cfc31093ecae7f479c30d879cae7b201443d880724964f52b9dd2b1044a4a5414457398cbe4ba4118824d05e55cde12a8216ae6b0b0413783788007000c9b692daad4b098441c53558daa4d5430955b9812600aa92cc6c12b71148e31686250c3e469cb5292590d910476213852302395cce32f803b00720bdaa73c48f29cd5cc60ba9302a903197ca40810d27ce45f2b97d4c926055b6654f852d153919f633e86092db258cab96d42d07355b66b6c8588a6c318042f086c910d64724412936127d11c0e39c870300a20412872d0e50ded5cae1b794c8902b205497d572982ea2b22b93c1f504e55c7e22e81b508c14d76b8f9158853318049ae803f05315c962ec845cae47097caaa5721a17a1564835563d81a258f29a1d64514c94c961de920d264a4d0ab8fd28924195c7689e921aae37090c9024543ae36150c063827cae37032413e5331a4564cc2b8cd28d22b15c5e1f38472ae2b17fc3038becae27179c36853bf89de4efa13ac5bd04e94eee908811aa2c75abc1f6933b277604ac90b5145a28a20148b157118cd659129ead2290dce16dc9ea570f895a3f72b86c1810a414d2695f88690fc621ac3ea8497077a4d242be853709615c2e24a970a8e4f031c0f18726896f125c1de84b6ae1713bc2585499877a52649bf518b8d6e0aa48c591d4a3a3177c1de841d226212048e8532f8cd64cbab81c5ff24510a6613592bf05320a3261fcc3f24f15bf61549364ad9b1644b6656f789de434a9aec6010bbe4afc435886310de472440e91850f62473c9e2962b2b1256fc1cb839b048203142cb93d102924d729d2c29521494c6624b93a487d30fa498c56f58dee05dc87256f38bc21b42af5d58f239a4832accc3e709d54ace9598734aab7479c3c2938ca5970aa442851f390d62074a29427584ea11126a2d131293a4dfa552c60d08e5046e08d8aa49a8711cc6a0c40b07dd34ce21685189a3b19e4357409f813e5662687c0db053930fe8f9962a968f105caad411b9a662d1c08d8d1d1a8230fc407913d1a8930fe61f8d4109022d1c08d8d1d1a1e13bc29f85311a8535166948d43adf6351261fcc3f1a82046c68e913d1a523514b7d8b469a5314c4680c66b246930fe680811b1a3a343c2778495101e1f845a385f7187e12c41da85292c7234a4296853f08fe48ea61fcb470cb213fc61f4b479a862d1c43196f6968f34cc5a38d45023634743358531227a5bcc3714bd182ee4faa5a3cd431a82) (ReplayFast.packedGroup 6 0x60c2a88cef0a9e33a4433859119e5219e72681830a9e33a4790886719ea2ce478c8ecd1d6e3b5e105838118613b362a7855504360df41c748679c9a060c2a78ce91e324afc435928d240a07fc7668e4d0a9e33a40c286470c6a3ed44338c309d8715442aa824b04693b0632795f09d7b5ccc4a84ebb9dae1c8a492d73f257d0bd613285ac830724940c182f506f62c4c2a78c11030a155410d8ebd175d0bd649282f5183a153c608864f17ae57c45894eadadca4a7217ac183070224940c2854f0aaa086c17a8ead1d7630441058b129d770bd42a78185190215446428c890b223bec7678a2daec6509217ac1830aa20bd419c8c8485eb153c19c837f05e9060e78081831c9a0e3a17acc45164e320494e87a319122074a554183830a3bc475d8e4d03060ce44a896888307191c2ea83771de23aec2a886352e660bcc17a8183232228b275dc049009653ea516d36d29f524967268925071e3c042a885551c9a08e4492838f1d8608940c28ef30672321451683811c2d28b62a88e4d0aaa08e4492838f1d86153c1128e0d2a1e4f9a492cebb124a500c51682250aa2153c70686470baa0ddc0c2837b190a2e6c75ec33904163ab2516c6470baa24941bb85510aaa393411c81850a9e3af419c837f06f62c9c6428c81191609843028289141a1dfa492c5510aaa393411c89251d860d9476049259c9a15444928225145a13e275dce4d0aa23aec4928225145a53f40c183951db153f62a882251c9a06142ea864706f20e5476783392e62321275dc5510aaa393411c8ebaa9f739b41818ec0a7cf046c1128bd68f2f19c43028796830b061492ec54f288a250c2078fb18b96174c2394f9580fa01fc1a94e8f9d363a3c2bb8ea49e9f15542a7821685c70b8c7ca4f2387fe10147914f058aa21554a6d4ecd83663d12492c96d1462089449241858aaa153c9f385c30c6a06147668f4f1f621a9437d86df2ee63c142a781a71d623b4c74b855929c253f46fe4f4f9d9a5dd478c4ecd830a3b34792c6d70df53b360c286fb2eea3d140c283810d4a153c2a883711d9a174c2e195fb1e9e119492e8f251dca538612b87249e9f4f3c0d78fb89e4f53847284ecd830a5dd42a786fb1d9a3adcbb6975a9d9b153c708968b030a1bec7d8854f1c2218d436b933d29f5061677585511c9a155412b82352eea153c7a78f271d723b342ac8e0d19d208946084183830606148fc577584b61a8cbb1829d1dd55dce7878f05095a395a7dccfb91dc15dc6a788e7aaeb73844bad8c88ad1317543239688aedf07348c9567f90aa59fca30576d87023c62792ce2b1e6610f4792576b8a521192bb4ce251e0a10f478557679d56156476d57658aa2154c26c83ee9f1f15442aa8f8eaeb34ab495f568989f20dda9fac1b31dc93a662a885551f1e4fd2746ce991d194e8ea7e8e9682f715542a9817aa47f0a8c38d4e4d9c9a48fc37d525d8a9e15446c38d8121c6315a7dcce53095a3b6a726d3a30a9e154472693050d4e105c7dc8f3f1e6e14dc7a64fb9a74615442a7834924ba37f47018c7b21c62e3a726d25d0a9e15447268dfd1f72380a726d3a324ba0d2c77593cf053a034471880df1c9a3cdc24093fca74718ec31a968927461becbb286d72eb23b4abb2d7591dc95d8e2a785512ec301e403b85a8aebf12045c757598aa2153cb448259239601e414e56898c7618d43559689247f0a5476986d71dc905ee0bd923eabf7153c2a895faaea314b46f6572f86fe046ab86c5912b195a2631d863529871bec35554038a9e1554a01525da4ba3524b448c892e1a5d44a6185d50c8e170c31a86fb06fa0ddc9a8819b0dbd530e31d854f0aa218d4b97825529855d46b869689191249746a486470c6a0dec179570dae1a5a2616396891f2a5d44bac575b84162e7abacc54f1c222e7c1058eb8aea30b1cb448f950a9e384492e8d49173e082c758972d86fe1beab44d25d1a925a2437d82c70a9e38442aa8b9f0436082c1bf8eb0ad13153c708972f0b1e306c94d8b9ea4bb18ec31a968924ba5cbc9d1c6ad08324e8a92ed25d0df60b1c2a78e110aaa2e7c10d820b1d621b5c75a56d184ca0a8cb6892d4a4bb5a24644925d2e5a5cbcb9ac3810df55cbe31d86350d555cb6b9684190d424e8ab96cc8924ba0e0431d96890c6a1bec356525dad1249742a78e110c6a5a2431d86ab0d5e36e437d933d27f653eea7d8d8aae1b0d24644568b9d6a156479256898a9e38441a4959399122e7caabc28f1835530e35693a1883216a292ec58f0a9e38442aa8b9f2e6e17ac9c38c890cae4aec15180ff2d1148c630583ed23394876130968aa36b197c17c91b487d7105492e4369a7fa0a2a126c7750efd08ce1b48373070a48c409682bb243a0934343833502ea5cd41bc82332c3e09c431b86990d3e139c1f582952c42475e0d990d886d30dcc34382bb070a0cd4918812d2446475c9d083690c6e1a7c273437198be36d45b68db921c636ba119d73504650da60c1818506e648741c29231049a0da413783eb06e1077605c954501ba07727c3c5c11f0d0dce0ba8037002e00f4039921d070a48c412682bb025a0dcc1bc823303b217242e885d9035a11941f694732675320eada8c82a89b18c431b917ea5eb1704aab47fb8ff626024b8c49f29851fee026804912e225ec8a6849f0ff5267633f849f22fd)) (q (ReplayFast.packedGroup 6 0x22e41b988868adf226448789e70bc215bc48492c711ad2426464856f93ce17842ff856f27da2412438c03b007a184c96a858f2bae245a2b7c8b91132243c4f385e10bfe00ec01e8871252624a4364948710d6261440e85f52a8e15ba45cc899121e22e448488d0921f1934328864f2512272a45cc9e71172098444c85e10bfe00dc01e890925f612bcb1f921510d611fc333896108ce56b2484d69313cd22e64f385ff1216240446486510cda58fa455c933290e272a44ec8c92436234244cc97313ce226444e82b52e660cdc455865125822562455c9e70bfe4cfcaf188d0913b226444e89770ca6279c2f0803b242a5a4c4b089592af6257244ec89913ce17fc4d089570ca24cfa44cc97313ce4a4c44e892f115621d48f4866b134e0dcc44c48ab93ce22963849430913b4a4c4f3889d10ea1c2490694311265227633d890912e6279c2f085ff0d6e5c0c8f492110c36188c335889d137e278c45289d7117222aa452c90f0f362292487c5d126c2236a45cd20d10d61074af5883302c65c8a44ec97306e6227445c93950b1e167c9ae88b4921325cc4f385ff1212242c328920d10c644f499f91e9120219ac487497392e624244858905241a218c89e94c511fa242c9068863230a505a4bbc9e7124e24cc328969292e7279c2f0879d2c7a279c4b9920d10c644f4435881d0ca2178490a91e9023619ac4bb962528a558f64f385e10f3a25baa62c9e7289e50de9498900a84719aca11479d84d61e724f3c9e713a1508e29886e292bb25744688ff7124d505ea3088c8a7eb09ac372490f911a0dcc48749e7a7ea247c4b1941710c644f48c296450cd6279c949894d109e262c1b988bea82f4fd44b19293129a459447953f5923e181c33686512c7e23ca148c22505214f7e1508eb29fef0ef47fb53b78cba15c27dcc66d1f714e7e43c881d2d794cd647a8e3711d54bce19b9758a583496ca275289807600f42fa8572a4eb496c914525f8bfe184a91ac52f2e7a5ad28d5c58f231717fca504ff7a2ca4a248ad4fb984ca462a7c6c041273d3c868f8944e9e3b17fc2f093349deb19b48c54edf86fe24a24eec37313b93b1e20e95509d87010497946258c4a48d275ec42508c93ace2a392749d4717742f385e12c4e286a74ec5e10d993a6e21e80ee9d330e0c0e04e8f8342459a746c37d256d39c64a882b31d7939a69dc84ca9cb319fc9ef4e4f870606da725c9851c6e2642724c95d1c6e259a17ac5ef05e9391e2a388370ee64b52721c655258138fe99e86fa9c7b23e429888e29c771a1c32f82b324b138e61de915a9c6f1984b694e3587020be23d3c7a728c10be632f82b305f122ae4558533114938ce1d180630f9a505c1eb43cd880e0f326e6d00100863fdc01f963d1f191cf639e944a98474e5408d4a018ce2508a4fac5e92989029e053818513ea28040da8e969403061475049f5814e06ac0d48f1282af00dc2aa85531e41029e0c2805719ea0ed4b7189f502ae53a477d8a011dba3a447348ee1098a3b940d38e531f720394a1b80a716c1071e25681c69403280405f925e9403055c8e589f527cd055e4fa96e3018203240c280bf19ea191c31a8e9d1ce2390c76f8f311f1e3b1c6e68ef51d320c0c50081571cb2500c17b84ad1d660b2c6114dcdaede3c724fad6e313ea03240c28e9d02be030472180bf140307b40e68f1c93eb5b8c06084151b9a27d471e846f02be3a324fad6e3018202fc6e68e8f08de472c7258415009a3bec7248e3513ea3a6471f8ec31c760c0c500815f0c76191432386410c6a4fd497181a71c8d280667a854f007638dc4ae49f58976057c02b80bf19ea172c2a78257233646ac0f6803b1c66393c71c93b70ab20b1c50089f506a614bc89781829d1f057c20a8e8d8c76191427585049c6f156471c4dcdadc603040c28e371d2211bc0c291cb1f1e3a3c7528e9b1cca33d41da863b0c8a153c2a88ea309d6131c6e694031d195b8e71581851c3a06b471254eda9da2122b44c4c3022d57ee02d80591012166aadcc1d50179061614a8184a397105c8e5546587460f5a0c2c0cb030a519476f8ee508aa4f82755c23b048a3aaa9d5c0c7012e4eacab054ff87ea4702755c54f0aaa085c75554fd81a254e2177c2ef0e253c167628f0529d51c660738718a9f7153c2a885a8a937096c91c5465818e3882739c14b027a39ca762c04500863b12a12c01f024e02f273bce771e553bde0a48ef6a4bb079ca1a875499eb497467a53ff84b646aa0e2c6450c8e07240e280fca7eb07b4433c17110cd4f9e31d86350d5d4e7e09d96e2a397153c2a891ca9e0b0c647824e779e72131473a4e6f9cee4e7c25f84c31cdd4e7e79484c71ce54dce0a8939ea5cf01240798ef0a40b4ffc054517788165d927dac0c724e1139e31d8645009201342734f21808e4dca780c4150a093bee2a885532e993bce93794fe9de315542a980372b713b6e04894649db317a4a4d496d81ce25b276bc4bb10913b360e481ec9d6f06b436d4e4d81ca4b9a67ac2951db525b60a1810490cf05cc8fc4855a2ee48420c2c0c31c79060e726854f030633a475b8cf510ce163c4b692bf10d64a3490281ff030a191c31a8b39145a215461893f505ed3ade4b68e4d10ce060c2a78ce90aaa2ce4b9b8a2d1dae3aaa4b6ce4d030625ac4b696891c9a0e3c78048679c9a) (q (ReplayFast.packedGroup 6 0x1054a234899818e558244ac3fb0806444a449c031005e3d4a448c5e52bfd22366d7828f17e121fe1fe83be8973054c9898134809f074402744b380664eba039c141022d01c61be917c80df12e430f84b280db1e94925880510de144401ec5af0d9900ee0a384c309fa4a144244039802e0124943403789b2014c01383ee805b0994b5392b0802f01b4016865f007600f400b8905111a240401b89170ae2232448f929d0b3e1e8c48d881d0bfa21fa01bc06d002e241444689010072193caf888c8802f005c01c826b005a197c7518893257e1b24310865125461e8c40e89d11396180443f4017802e01b446b401780e600e401b806d005a005c0388891130a193cbac83372e660acc118898b0c0252e42c795a900dd224e016886310de46143d88359072e0a7c19b97329123098401c85ef005a2244af186c9066e218cb9991852c85224603980390ca2193c4e5407380e600b432f80390bde01b44c5860110fe5be44214073805a00e42f78073112257c4364896310de0acc3d892672e65224601d803d005a197c2b8858f0c424a8c3d192930b3e20ac4b192c5144901ce01d803d005a197c2b8858f112200e201bc06d007200b432f8037007600f4491899911f201cc5108571146a163c448c60110fe52e442186212d8d01ce01b8039005a0b1c03992f31ce101ce01c806d006e2664491950f12d501b695c802c807300b432f803900764a7c0398991111a259c03880170462248401b8a3904ce28a4ad4859f00da28ca446d2930059221ea16839680db01b4038829b00e600b49498a1d0bbe221c2c78073124200dc51c95891086457c44686a3228122360398921005a4a94b99488780e6259c03880170462248401b8a392b5228a42c8822520fd21ce8f99430886f1704379406f931216444c2402d80de00dc51a80731472248c016943110d62074a29858f007600f421b93b7144110e60d090d8886f00dc4918073147250c443587792a2e23e21dbc675244101be016807300de01b4038829b076e248421b89cd06a6259c19c908907124a444c8443780e6230c1dbc60d005a19d41db85e1286221bc3d88397067210dc30689cd24422404a3f8952886f1784446889328fe531c44a43b78cea00b448f83b72522262ca5d88be876f00b419c8963139a22fa016c8fd112200dc4a889cd124e01c400b82310c1a2534039894f005a19d4a5d89290532099c4a09587128d0be6a30820b230a21ca133c26b2e7501ceb7d8037142638dc510806d00e623e494782f904ce082c4a884ff1c6a4adc4de8491071e28d424090a885f300dc47c8e371442248c1c0837f12a20a3c4cc4267a51e00ec83142638b1e5c6201bc2f904ce09ac44c860704c610e49498037266a23342ef884f0f46492c9fb839b103a21f4471962b052f14ecb81403785f2099c135835511320a5c71b86070bca54a4a4a87731082106cab6962b086e11fc01b83b7136100de01b803d0bee118221cc26706aa0be444c806d00e20a6c14b8e370c0e098c370803b007a0e3c83290a70872210444388eb2d2e3922443c5df0ab2562221cc26705f2181c89e95291139099e17c889900da01c414d82970c0e098c370803b007a099c74692931c96235c1c7895320ca429c90d855923f9099e13382f900da01c414d82970c0e233446b952711a20dfc84a8385110d099e44c85e505f20984036807105360a5c30386b7006e00ec01e826720c63dbc84b8ed1114a082c2ac954b083610e449785f72ed5229614b806d00e20a6c44c8267212a38dc1318e4b1282547472483851169099e14b8263114a099c1bf8e4a914b3b7c14b426785f201b4038829b052e00ec01e929b0416099cb90489980da01c414d82971c6e0be430386b7006e00ec01e8a1b1132262c746894d11e609842f5929b04165c847b2906720c6391c36b86d50872106c23289b691330a5c71b8a1b05f222644a6828f11e5226617c8607252623ccb4b896290e3177c303923d23e2484214bc29700da00ec038829b10e241aa14bc87104c622644a7829711e922660368071053642bc370929325720e3a14bc87104c628cc17c86070d6e01b401b803d00e209842f2820b052e287485e8f771dd2197443f9289108626ec21c914690ff00ec01e96270ae21774aa347f78fee079a438c6e10df515be15193ee876f0be41308607125e25bc96a86e50ee50dce1658fd885f30dcc1318921123e17fc46482f906fa2414b4b943685f30dcc464891f0bfe197c01c803b05f245f4480969712090dce47e8263124238dc48b806d007601c414d88c9041641ac83182678dae41a2131c9e70bfe226448788b906e6242c94988fd11924594435881d0ef24a3443f806d00e20a5c2f08039006e00b401d94b9095e21c42c7826704c6242448b820b22b63d947e583b72ac60404b064373917215bc1b9837b05f10dce2b788b91132243c4f385ff114a4fa42c78373290e236c48488ab13e622d499789dc921300ec01e95d691b722944f38373290e17842ff8899121e22e42b7969d10d6207430a847f006e00f421384610b9217d43cd88b486e7279c2f085ff1132243c45c856f2d3a21ac40e861508fe00dc01e83731276109c23085c90f3622421b9c9330ade22e4997893906e62242452c9e7119a236c452887491b7279c370890911b638f468049098ade) (ReplayFast.packedGroup 6 0x7c41058ddf20d21b5c835410f8566043c17b435f8d0a163c2c0929b06620acc635428b8d0a08b42d1858883bb45c4aa94127812a02ba07dd6110c16467410f858f128a377407d842512ce11f423980b108fe0a2c093826b0d86348a093c47f0b1e12bc12f828a81f725146ca89451bba359c24080fb2c22182c8ce824f2e8a1a14af681270172514423985d7137a1a740ee85a10101077689686952199049e6b38ddd049e11f423a85d7137a105c093869d0922193406e81dd03ae0e140b1835f1a4503ee30597452c22251434295ed0a0e03ec23e847513a20ec42128417024e1ecc0eb40fb928a182c3219611233a087c2c780b108d6266423980fb0bb21094aaa8d671a4609ac6ee8481051511ae05c80b12c22182c8ce821f0b1e251423f846b095e097c6ee828b8c020a2c8f68616895f11fc0c185db28a217dc2fa8ddf1ba637745bd864f0c0212ba4a2c6850c1657b491883ed272a08bc127812b13e610bc99d847d082e034c817808082574e54918824f045e0fb4342860b2bda392427096af025605544de83eb08f92466297852d182e1a1430595ed17fa29c491883ed025a08bcba189f309d523c629f962f0c21235613585e10c021b34435886310de472440e91850f620eec144962b2b1256fc1cd8397018a0904ae6432d81620e5c1438337043e0cc40ea832c91971ae4b7048b78d161e3213dc5e504f5220e33a86ac90bb479c43a915f0e121b2c310885c90c300d44f090f2903f00bc01a841d0bc64c6c7b2478da36e55da331c0330062232c47488d50cae0a8c40f89b4859f220c22089f7116e289c31c811b00660b3c51588f11446099448f85ff2ce10b3e22089f7116e289c2938663128a0b3c3c688f08cc722dc513844113ee149c43086f90cc50b3e45b8a27088227dc2938861060228644418639023600cc01a803105460b3c3c5928d22b623c2430c883088227dc45b8a270c72046c293803300620e044a288f10546099413f8a2b0f1a0b3c3c58779123e288a3c6c8b7144e0cdc19c895f0cf6196c37c86ab14464c3c2c78a19243a246213fc265054600bc019803128c21e8c3d087790f1209fc16a861b234d1106430811b0882251415180330062273c24b86592bb61e3416a49e1805e00d40188f7f035e3f9a4dac033006a195c2b04441916e289c017803509fe26d450389e10882120451149e1916e289c4e78497140e13fc4da87d124565ad4b7d8a2a90c322dc513837f005e00d44788861128a273c24b86592bb61f9494687d522b62864330933d136a10742f8844490c323c445b8a2709fe26d42f889cf116e289c1bf8fcb005e00d427f89b5083a11143e8922b0fa61f8c4418f652b1e18740b193030df22d1c12f8a23145621844f04fcb916e289c27f89b5005e00cc8c78a1912c2273a7b2c4972bb522de4e78f65128a23c42f7802f00664eb4435877904fe097c132811b2e6222da7b2c8f10bde00bc019916510d61de413f8261123109ee017803304f53d4e35192ee90cf0c0c9dc4017802e219a1f5c01707d513e600b84f882f7005c0bd4edf802e5862751c01724c93a3600b927e9907005c6414e71802e4d12725c0172e55392600b91629c8f005cb804639802e18e22b6c0170ad91b3e00b86ce9c7b005caca4e37802e56d271ac0172ca910c600b84309b9b005cb484d01802e587a61fc0172b412d1e00b96128587005c1614a39802e45aa51ac0172995129e00b84a68573005c15c4a33802e53322adc0170ab51ca600b87288aff005c2bf4a29802e466a512c0172991288600b950a943b005ca2b4865802e219250dc0172791284e00b937a93e7005c96f49e7802e4b824f1c01725b1277600b92e293af005c96e49d1802e47fa4e5c017254126fe00b926a908f005c42349bd802e485a4ddc01723f1216e00b885a936f005c8cf402b802e00aa040c017010126c67ba90c7087a42da4d3c3f31c65268635f967293330ec425483af08e5264600b841524991c0e0188702931719549a449898bda30fa4c2c6792ddd241602289048077100401d49778d724cca4b9c2b5236909d62d8827492df0094a4049278bbe249a4b5c41729f5259e21294e6896f195425b49638bd244ca4b0c5e929312576328934692b317a4ac5490f8276243a4abc3f328c901c632f8070806f102c01b495381a256e24a8c38921c9253e2509698857f0afcb1043478cbe0d1a4a6c65f26a1159e32f8566928f197ca4542f38cbe0bca4a0c0411b9918ce31986350c6e18c416d493b8b7a5a6a49cc6512d4524ce35c9374925f19a4a4f492986f655f2493c5fd2479248ea2291a09243194c940491f8bca09e2307c6b90c1d02862e980a085d700d4175491b802e106412c926a922f509c29d9272921f0394082490b875a55ca484c65f2a35241606594fe920310f444c400d82760394263800d29e500ee29b803a91fb1c248af82a3285e16c41ac48f9ae3a49e247ac5f7234523ce32d91ea8dbf196c36f48eb8d0657b2471c37f0601236e0328019015d235e1de911491a317cca1548cda61e1a8497748c9a26252748ac4785ade61e1469448c38642192a17bc65f05ed22fe06194350e6922e60679192916b005c5a34731898e49c2177c02f05dd003639887c7016600341eb4715805e032438a48ab87f600d406581490e25229633d86ae913b)))) (q (q (ReplayFast.packedGroup 6 0x58021eec4c5283e11ec1ee4d0185763402461c4970659205601494d2801f1354461400ba50612b4005800f10291bc637c86750cb63adc36c85c10de13ade37c86750cb63adc378523d835a429275bc5c11d6d48c63069716a42f4a748b096b2a40b1aec13586012a9258aa388c265253a1c4448f4acf84d62b3a2d9c5b32c991bceb6e86f2a3ff103c24851fd84ca17bcb0b83588c23178c40e87d5087e5b2c30848b582ba037445a51f98cbe59ba8f9c7792392232c8f5c27d236b4ff414651a78bde5d3a8a3c6b90902107430a88430ffe5b048a343eb808e0faa0fec1fd0c950c5e1fa8316a34307d410a519f848e00c40a29432a33750fc39983d8a2fb15a482e516f81ca53ba8b5d46d2979160e26280e50b05132e0af8504873349541cc813d0296132a8b1c54f0ae6580c01281f727b944ce10592d525324dfa897c4ef1a5214c48c151138a6644c2527d2e5149e0fba87ac5c30db12e4e37090a71725439615182a918612e4e5c98b7ca14f429c297853116dd429e5c2852d16f5331633686690cd633125abc0d101012b2e5658b5715d5419e2b49496a0c7203c2a0502f8b2235da7f3c60b16193f8e025824f01013da626a8330879b0f34b3683d29ecb19548b7958e9c2f460cb814c6183ee086a5cac2a305f12e4e2998b709723171c2e08047009a11f25c3cb870a5e14c46304b8798da14cc6314b7f98f631cc2968c6a96cf195432c8c8096af59e456b4b45a1ea3f8c2569100911b317c5b6888d1a292b2e5658ae10a5a2b52565c5310a5e2b2a0e7c1cf036d2cce01a8033005e3da2591c5eb25fd2c3633b859f2cc1293e0138029058928d664b8225179d23e62ac83ff279923a664682a118650e161c28b868c3f16bc30f850a870b2d9c4748b95070a2dfc4538b57146a2d1424b852f08d6201428585b52e122e4c477c5f70a5223ca1c2ca35168a23a45ca838516ae3d945c9851f1c2d0e1651a8b4511de0e1431c8b92870b28d45a288e9172a19441c28b3311f22c3251acb87149e23a45ca8fe716ce28d459184ff16ae229c8aa8b7e96e7149cae34a35970e293c4748b951fce2e445b9967516fe28d44514fe797262d9c32888e9172a1b2c4318b0d1f97181c9fa4f7f8cb64cf27b2c5272c16293a774c2b7042d3b8e32f83490d5539261bf945c9c2f2dcc70b88750e124e345b34e178a6219ac9d98b0c972319ac29886e7146b21d48af884f161923b6151835891d319d44748a35168923a65c891410df22e4c58688e911da235251ad4bb149d0e164778a4f04660e145b99157146a2dfa6efc0250951326603a835298cf0acc1a482f69457058c5154c178c0a593a5fbc1ff066e0bca5bacb9f2ebe2d7a572c5e309021862567c601106d2ade24b841d077a4dfc6a28a2f104214dc3eb843e945f0ef4945937e9457179435c82610c02185442187ff2d62451a513c5ff04ca54a41af93f31082568a511c66d055254f48d388630d99286632c82a32e9100460088226940f01f49a949f784aa096c17b49e1866e0bda4e8c5f10c29273e2f6948f25d510ce3368432937b178c40e95a3106504ae24f916702564aba48cc6f924d122ee33c86ce8b6716d42d99680902b558c21e94488d3b03a40b54623809607cc25342058a9e197432542018cd619a41008233040a59246eb432d88d614bc99542058cd219ac1008233070a0aec333861b16ea4bec435886f23921ec41028bf7102a078419681da840b05d4100c66912322bd445d8a6b0c0e19ac56788bd0cda188c30d86b7168e294434e85ef25f6098440a95af10d6218c41b80c701161de48e4827923ba161c102820112bf089c3b694f8923319a445d866b159e22f415d86670cb60dfc50948bb8cd2060456d8ac312322bd41bf88ba923319a4561816312ba21d44518ae49177196c99e8ae5156e229e235852f2ca11a76615869d14f9228e297846b0dce48a4402939c8d3b08cc6334695848e5c6a326c2b305e518260ad95668b0303a4b4444e18cda11ac402852f0d6e125c28585b50b721b8c64c887488d714bc43d86e70a5e21ec2359228895f19dc2cf865d0d5511ae297887b24825c0c37094770c0e19ac336846a86b718b41ad446b977e25145fc444186fe14aa1afc2650bfe59c4ab6432b879a5494b1884e0859f1884b4e40fb81f60b3c304912f0a5a251419596fb15a50cae2968609225e251453194c7153a228c45388d515a10b3e07d860d298e046c4e688bb14d60b3c57988d52df62bd207dc0fb0a5a14bc6ec8af712320cac70b8233023628bc22088d51c290cae48c80fb0a5a14bc6ec8af71c2a1804119811b04d604b43438a310516321442792910f46461419b91c90f56473c1dd821f01620cc432484eb07ce0e6c71b81e102e6075a145c2b306920e0419882f302430924af240fb923214bc29680fb128a37746b385e30902107430086b92c56210c42087090242098441a8295106e3b446ef8ee90dae3b8a090c94516f5043eaa98085240903ee48c852f128a14b456a80fb07c61a1430595ed12ce0a2c040829b069a2dec296852f15aa09840908ddd0c021a14283835f1b7e0cac63582b3021e0cc40ff821f0512093448f432b9bba179434282c708d61624195858f070a5d04691446b8bea1604a6b941886bf14b42978ad502421a142ab835f0b1241740878c6b290e) (ReplayFast.packedGroup 6 0xec496f950328750ec68c480932c6a18340dc95032d6e02ba199c60d0d7e41cc04e80bd0b8e008c5058d4125410bc6324833081db40fc80b8f5f1d6e1c8cab040938126056c780809302b61134076811102ee18341d881d32de1024e8c486f9089a273430686bf012649348a6944120f21a84352807d0d161a5c0e98389034205dc00b852b084a50ec22784532bbe0bc42ed4093a31211344e6860d0d7e4d2c19981750dda074c0ce8093287612342288457295e510435086a51df61a5c8bd942905e30bc48d28589149d0cce9a58295089a074c376817702e605d40b886f91c8e273445581c107060b1c32f83b1082a4534a2091890d421a942488435295e28e4726894305ba1ca414086191eae3ffc19993fd121e3e121d8c65f0c1a11d423c9073009a0ec42ad9198889b250430686bf1c8e1be4226951f01b210542488fa9229a1a9483c8505015a115c3458697071205540ad8c6503ae03f40dd86492a620e0cb9382f6889b2504306907b27c21094505844d02b61412226c9411c8e1afc4e6860d20f64f842128473133207641c486ed141602ec02380fd10ce1134350827303f200a4183499982aa2664099486792821be472381bb03b20e241c1865f058e1bb4306907b27c210945058473052a2734a2086a10d4a393415b823110cd41ee72386bf03ae41ec23a8999a2ee54ca4a0c60d0df225040ad924d1e022662926c5051416409621684250a5526664e68941029e1be472395c7037a183435f81d703b2011c05d86ed07120e0c32f810d05be26ec4cc864a92831be4723860d0d7e4b848c490790d161a5c1c48941082a1244a9b8505084a05540eb8c65017619142ed8273005200947b6c5250951250637c92e120f20e2434b868b2312510414e86a50d42453472389cd0c1a06dc1c192e3084a11cc5058e4d249a2502726c6bf05ee5b54972494183ae02ec7c4842508e610d41c182c71f221ca414083a91c9a3db483a8f571d821d7429d894105de4092726d0751f12393481b52e3a29a14ac5e8842d094a0ae42398a0b05ee4ba418352e19c8e06e296fc45b28aa10942088923075211ca96ec4250bee118a632c1d7008e02ec07e864b18ca176a723c4cb23121a2c72352d985be192a049c093015d4b1e1c68273057a5c12960c37b071a319c159968c88534fec22e428588b6008c21482849c9b3e444498e4ca57310a4051507b83ae41ec0ed50118082404222ec5c30ba61172774c5c30ba61192178d0551dd20bc207ec6470c8a03f295bc72920a9053e075814ea0f70554a3a4fa19866120461d48679ffe3f54846886720f539367d08e4ca0a34144726cfc51fda01047264f8b80823e2a888c75922225412957c4112afd3fd683a8ff50e2d430601a802f1ee142ee20883ad0231415e1fa84032181414ea9d90ba915705544554fc984620c1a7b1cfc91ec6410c82d901920a6415c0a2804521212bb62c9859715d94a9e1b296f0a54b09645ab43ef8aa615442e983ef2543183489bd47315493efe5488591151d3e267df8f88a23f07d410d511d98c20ba41024a4f8d7e293c44a94af2a5d391e03f806b1c8e0734a96511187fe0fe48884fcd828605247e65117864607ec11c4b5d8bc217945ae4fc78be6534a7acc031006a00bc7ac4fbda23a0fcc88b4f8b808a3e2a7c4cf891f7a04fc7e350e7847608dc83a50cb823e02627aac031006600bc7aa50bb8046566a859c4151d7941ce23a840b11293fbe7f78243048e41ca858c5c92e4903f607e89baa0b3154c9534905939a540a44ac60d08f211d421583ee8eb3032c0f387590eb61c5c48288949feb01047fa4fbf82863efa7adc6bf0dda0d843254005808200140558f5a9d834164760506da0da42ec1f990c0a0db0ffc1fc90b098c3318410d85550c9541661fd840321753fd602280431fe940be8178d749fdf41b412290e69f4b012c12580809f4311fc828840307ea44dc82c4ecd819e05447664f9d8a7614f486840998132074c0c64f97810a509a7c4c145028604ec7f743338e6a1cec39595531f123e947ce8f971f420ffc1994f6d9eda3f4a5abc04716ad24068138f77120242f2845c04b01013b0686583ff21652b8e5268ae915422b8c7608a8ca0f34d2c37d4f6da1163ff443390789ed73dac89383f9223d3dae20183f522413d5e7ab8f771eb63dac35288671ed94a7e7d393fd1eed4a6632f834f0d5d3e467c880c701963dca7c8cf5f019240da30cc6191f2203047af5293841e0bda771c67b1dc54a3e75b872ea51754bc74694ae9f7f052409e8fbea513435429d90c6a50f011c06680809ea3094412b82f68c33031c0618f508c2f0cc482e859f2ca516ae30c85ab0c2d3af675e8490a50b17142eb8462824f17e40935281809a101c040527f81c202028cac04b23293e2e01f8f8aa4f70ffc76b51958e5200ac0f99194a4e715542e1864721320bda455c0f302651ef606c84908e331cdc45543bf8cba45ea004c143012e1c6439d80090f7a0efa5c3ceb70e452dfe5c38b7e9daf010401887070e823b5c282526b8d7e1af437d509187f649ea193c0eb064e550c848936ca4cb170c2e98460864f0c9c3c9525581921c1c3959552a123471432f800ea0ff197c170864aa06301140219030a0eb41fc83a8241212141fe11f824720fd46f60f991bca49b05547464eb7848e)) (q (ReplayFast.packedGroup 6 0xc861b083208b8b471426a865f05be3d2432543cfa1b2064c0ad800d05e2105433c86970d42069418f83eb047602ec23780470df641e435f81d509d6191425184a1116e28e41e782ed1666135e81d8f75217e41b485b80c71ebe0114719446d8d9a19449ec431f8df61afc0eb804901d6471426a89d725b10bc635e8679013e07e69fd8ee883eb07e40fa825c83f711d426c81d68327064c86c41dfa4c622620c9d0ab1f6e064c93585c50d421a5c00681cd039611d402684d309ae55a44ee836103be1bec37784790ab60e0a0efc1cd08ea01349358697039627741b0840b200a1be446681df18c20c7c75141dfab6e0e3a0c9cfb70d421a5c00680dd0d16077c02381cd039202ec237907901fa13ac35e86d503263e020efcfb702be105434580dd1c9a1a8434b800d03be1afca9686ef24421bc494594af039601a426983e713ba07ec72782138e520e0a0fdc9430232084c1c141df9f6e105434580dd0d421a5c00686fb2e6a1af436a8f81288a0bc4a6781df025a135409481fb0c950bc620a86fb11e603747c086bd0d163934350939503c2072c178806905d2134c1f3894308da55e44ee892303fe097c827839b0f5a1eac8af913d2c86046c9088b4ca09f179413c87790f5e0e6a174c4eb0c9242ec1c794d706610b1609d8ed683f71becb9a86d511e6140417482c51d4607ec12e5015879e250c25084ea863f097418f838e9fd34ce4ab484ea9f6f00340dc427388de54c427583630c9209ca7c0c415092217dc75e41dd9f023fa47db81dd2029003600690d883bb0774424503f83a242ba80cd0032d923f6230bc2b30c2e319a0c9d0bb13e607d4a98400d801a074c855400d832600320b8c475200a4aa2006c1990cf2003423a84d307ce140c0b850058ba6172c23c4171a4d61a5c23a804d08161a840ce817124fd0d9e361836682e301a40b88173002e00ac32581fb03ee0972178c68b0a061054247928b1d1a0204275804b05e20e3a7dec19d1d79003685581d106ca105425d86970a06003437c8fbd09224a2c03494af09a60f9c0b88173002e00ac4d082b707053ef606c903b1eea3ffc7d18fd52aa645c48b7400da1561a5c0e8800d009a0f9c26986fb0d7a0d940b980170c33320c1c7400d8d421a2c275819d082a18647de933900193ef621a8fbc85bb097416e82e881df3dd47ff8fa31faa03bc93188489f93423c80090db1fae42e4123927a9f7b3dd49fe8fa2801b3e8c7ea8fff21aa42fc836800c8d3b023434e45c5ab3a50e42e292de9f2740647c9904f0fe10f4621283d108e53e6e82b875c9f0b42347d18fd5218e435c01f93d100624a3a5c9cb93214e2e3a6dfcdbf27b65d446fe4f83a81606e27b6d1e923e2497a6a1c5530aa2174c2e58d428643076c0eb8321071d3d7e0a4813d20093ade9748239056e0bca74ccc4f0b223142727d0b30b924ae2139c38f2e0a09ca726c0dd2a5d391ea3c86149c43177c2f2838498cb2a0c51f8a8114e6469c52c4023804645025aec65b0db52bb688d843d1f05293e2f0845f2d39282e20893392c62569c32e905893c74a549e24999870a16445cc494182c21412433c07706a51d663ac950522223ef233ec3ad095117e688e81188b130ce439c896c891b10d494f43b18762437a226c6350c8e19144ee43ef870606ea1d8d0810aee430a1b7c23f21050db629590d886670ce4948424d82b6569c1e99339004e081416f8110813f196c04ac3810f19024eb9090de80fb168c04040238046056c3068505141610b40ad860d0d7e1a2c34b8505229a282c2e9842b085e46dc3c6872927b9008e049860d0d7e008c03e8415012a462428284912a6e44b434586972de209340d08ed30a4a027a126c4250c1a1afc1b6836f2612468c972847c812b008c04991892612183403e809300460254b78841523121244212868b0df21a8426590530d7e11f477d8d41060e46948d494290bea41741c68c671d31025603e84150126008c30686bf2312132c24896f1084a0d941b7930908fa3beca1481c080fb024c011860d0df2462404a924d0d4201f4345869706664c2412643338c1a531c1999309287502568c480230126183434586972de258d404a9539049b53640508478812b0d94984943b13c5008e049860d0d7e4624011841509221a84a208505086a1a5cb78813902aa02542278fa908a6577c126846f07620e347cd809c876358cc14e86bf298e027411b94eb29ea029c73d8ee715da0bbc710424d804610548c484910df21a8434b8095089e577c2298fa90c1a5bc4282815528821a2c21280932c6a1a9435f94af1df6176c126838d258e008410b8c671c9d09361b181b6812b46240499635012a540c0dc40958c1a008cb7884150a0a05548c4868b0922024cb1a86a50d7e52bc77d824d0762115ca148095258d0ec68c496350371093677d86bf037250a41b181ba8047183404986f90d421a948c496350d161a5cb7883b1249a01f41f7824d084a11cca1d838d017a008c00f8d41060e0c7c7b69198849b18342958b5d29b210b49f580b127c24a8432483af036e0c1c1c1821f05ee07fc226886b0d9a29545378aa90c024f141268890889b1de48e48287147a52b452e43efa8821834a638333084a50ec23980bd004600847e443338c1a1afc29583ef29b20274199867d0bf10ec6049860d0d7e) (q (ReplayFast.packedGroup 6 0x14d2002c4bb0d4a03bc00681b3036a06841d983cf0dae0764225852b086a10ac1c583891f1219e4002963309d619241c182c705ee46447ab84312d923f5c1e88fc2886340047f583d18a7612aa002c00d0dae03bc0d981b503423e441e783b30d4a3e240ec8501089614ac21a84bb08561a5c26989a107121afc2818679070647e415b8f552af240541e881e71d821d5c3ad926f000a470411d952b20e910ae7c884311f8a405c7f88f6108562122225c389050a0e0a218cf911ffa40847b98fd301ca53bc215d2632ac110a607494ee87670f3c35f86970a0619e41d9800f2abd0ece1e780ef001a1b5c33c83b309d6127c29583ef884a2a921d9c3cf001a1b5c352869701de06cc0da955f1f121afc7c885030cf2140425d84d31eb60e0c16391f9128e3d54abc901515c60ecc1e891ad20a10f4629d8fc887673ff4b648fd286c7134c026838d02ff05fc21840ef801a06b400686970d4a1b5c33c81b3034203bc1e786bf22ce1834aaf852b06c2114c224844f0bb645ec1b192c1070507f626a84d9076605ba077c00d034206cc35286d70a0619e428083cf0d7e459c306952d297614ac4b384530892176c0fe809b008e075423784eb01de0e0a1e7cf2500190dce043875086db4f8c7d343618cfe1afc0aa800fa8da003c09743278196245a0c6c14303190c7e9ab8eb685e3052c2c042ef8bca5622176c5e3144d08f611e940085d30dec4b742df885648c2142c99d1dbd0a0e215894e84e717a498c424d8c0256b2114c37b187d084e330935480070bf4001410980620422107c5b5127507e606382ee83271ae4385418d818e578204cc11b0b2234f200ac69f0a0626141888134801b003435290d8801b43640068015034a063437d809924d61a5c35081af079e3e448608ee5207622dc17682df02ae3fbc3ac89a0831b00549358679031902667728099001a140433c80150d42069424880bf01a6064c37d86bf049a12ec0cc869710c2557c45b832705da0b7c7f789a109a63e2c0fc90431f2604fc7f941f99ffe3e8c9f1902283271af40c6cee5013d026600a81af002a069434b85030d4219e4280800d05e207e437d86bf116e0f3c17682df02ae2ccc32584d3295e0fac11d84d6802b436400a819d013249ac34b86a1001a005433c81930df60634324950302e10636aaf8ee51eb6557c811818d120a0e320c6c1a920763f341748f8481df192417b89f3041e020200ad1690029028612a80ac802b436405080990cf2140400686a10d2e49ac9ca818d04261bec772955f0c1a0d941b083871eb603bc00a90e702e2134c7ac940b1ec63e44378421386fe0632077c50309aa13647d880ee831b026493586970cf200340c686fb07063b94aaf860d03f6432c7c141fb88ea05c423c804d0ab5063637c800d2b8502864b880992872140400680a128161094141847681df4e6409a40a181324a142808285287210a400680a10372436433c86970df6047c953818c8143026433c800d0cb617dc231837f014206e2056d06b20320dcc8494099a1b2003433c8501013203647d987bd0896067422b80ad129e03bc37d81fb0c8a45fc07e84d92a0652ba0fdc6fb0c1a557c35f86970a06520c33c809d0bb64a2c23e836300d2134c1f787290c9503be28080990f7a1a5c7d980ad033a112c06c80a5001a1af41bf86f90426140c28080ef13760afc0fd40ef80d203ba109c94f042505be281816e842719e4281850101de01a40fd82bf190638dc01584d504520cc20fdc391215503be4628081112e0d7c44540999dca0034281948303721a5c33c850103261bec04c91692abe0d9405092a109a60e0c4a3838c8133064c37d800d0a06520c0dc809906ca557a04cc435001a140ca4181b90d2e19e40c986fb0d7e047c25d91692abe0264a5784d901dd064e006837f0df2570a0b7c049026a135464141578d7e140c09a84d5128d003686c86a5001902560ed81d709aa13642e28192801b436404a81af012a00349f086970cf202540068091008e09cc0ab842902de10949188aa52976134c10989a0801b09cc04a81a9001a07ea139c095082a1ef4225815703520034281867902de52eca9681fd008e11bc048928703aa13ac1c18649252627ca0fec60d03ae136423e416f8df6055e37c800d012a06a40ab86d30daa1a840b793e1070209cc0fe42e98196431a139c09527c210a433c86bd001a136426981d90c960d8491d8091008e0ea430c41fd87a219e428086bd06fe07f409684d5025241642fc41fd85d207620b7c095035200340ed81d7025a0dfc1c74157812a06a404a8fb3082a1ef4225894f0da61b5435e800d02de012426d84d509b204a437c819303b602440ab802b03fa54c20c9c1d5064211f42e5864a82df02540d7800d03ae0764048804701fa1b5435e86790df209ca04ac68b001a05bc04a836d032606940c986a10d16025418f903b1f223b9493586fb0d2e140433c88b7049a0bb416f88611fde268426a875989a61bc6378804520211bc67af92890eb1025633c809503261ecc37840958da6064c33c8ee50d7a02523d9c63521e91bc635e809e8d170c7c0c9845b250a43641e7c411288a1a8434b88b705da0b7cb9a90bb13410c7e0c9800d082a0f3c3d9952f00ca034c0eb80eb13ae0c7a2e2c5cd0bae11f218fc4db238a197c1c0831f0b89) (ReplayFast.packedGroup 6 0x463201ec5230a5e228cb9e88750a161c2401e44498a5e125cb9e846b1146142c38687e710ea16f420d853f22be11fc1ac971f0c424982218d185254510ae1a7808085f304b48d842dda662203a006c001001a0b741bf837b0df609fc1e842dd85ba1a8437d97350dae45a421542dd801a000427682dd05f2149c8b4436795ba125c5738aa7246a2ae217cc38100020d9c17c8da51a22366c62e8b69084f51841e7d16111450be6000838106ce196c33c83cf1a5635bc5c18c710be2518415182f9249637a443e921107650f3e32d8381092e10c469a8d7918f22e2c20e82a30cb217c413282f9125e37e41d9cfe728ed0d9e32d86791a9237dc6c58c89173e0a8c2f882652c2a46141b38b2328ee3f9c70843678a921e8c465860518350b7613f84270a560c841b3912b2d8a0b749c68a2310c60ecc1e743679b7237dc24b8366801b003435086fb2e6a1b5c1bf92fd0857000421584339b7236946888b6908923172215c001085610cc69a8de518f2125c15186590c5e19a49ca9476886700042198d2b170631c4224d461249621f490893950f3d10ce29790d4885735246fb8b9f1912125c21587a12c2910ae32c84ed0fc612c460d83b5051e2334708400d80024c1c006837b0a3e0f46213823307a210ac6dc8da51b362da462e8cb90bde194c336937c885708cc328842b0892379463c8cdd092e10ca224c233271a218c89e843119a6486c60044318a5e4372215c651173e3224afe8cf287a338647028db71bea321c2708cf0801b0034983800107a2109e56283a195f22b7457d83a115cd0f46983800106420f446dc96c521b90f4600083d11a5637dc9c68a2310c60f3e1e78cd287a30004276849706ce0ece1d983a114464e3466e8863079f251489e96ac874314bc1d043b39a6a0b741d043678ca24e3443488630fc6461425a80ff1a9219e460d92b119e604b41b343a18d8e0db643a88a286cf0e0c1a486171dc50b7669a82dd1a910c8670c96c321b90bd617a85ad0bce0e1216ec52f1a550b5e2f58b94857f14bc56e427f85ae45a20feca1112fa238413f893c82df1094b8f40ef893e59a2056c5e123ea3a72006c49f084e59a2002c5e108be3a72000c295001a00142e186450ba64fec05686d7000259a40704001801a068400680ad0dae00149fd863b0c8a00048bf80b68003003405686d7000a174cb3381b30a5610d40d685011f52140c35293fb0d4212ec8bb80ef07d608ec7488cf502de0ffc0c28fcd00023b720b7c18519ea00d47308f2f02860252077c005001a02b42808fa90b961b5c37d863b0dee03b402481b30d4a4fec35089d7057e0e341bd8ee70c8a190431a854f0c7631842a88fbf2ece3b3c19c8a7a81db012409481d513ad0386b8f852a816f18ec32286470c6a1484295863b0ba6191432085c309d606cc0da971f08de1132056ceeb000b00340d6800481430fd4a76409b87ea466a007c08d064d001600681a101420014350800f0136028e0ea90ae8143003c04d84d909aa001434d86a103b619e493485c50642192a04ec3a307e60f6a04dc00d0342026a00ac53b03cd003e00681a10cf20014350869b0136003426a80150a06027429586bd001e42ba04ec0490cf21b0492c817f0269026e006809b000a06d435084bb01da410204dc00d000a1a840704015802a026c0028419001a3ea421a850307d61a8494f409b801a0054227800508323ea40d0844908a61a6c350809d1dda13640fe809b1d96028a04dd531013607f204ec0050d42005400684191f52114c21a929f00ee19e4238846f09d6190c04e4015802a001420c80a126f216a2050c005002a00340da80770142136423a842508e6119c97c957281430014350800d097606cc35380a0802b00142d386a10a0600340da801507d6123200ac00d036a17d400285a70d36140c20c842508c215a41e3801500921364040847308ea02dc2e6816e802b001400681b30d4e1a8425d80ac800b00340d68005002a4102000c0451eb20004389809524de02ac7b84095808a269a00ac501001a0b747d480ef09b2001425d836d2a5e02fc069801501290b5e747852a812b3ddc86190bd1f4e255c04287330165005626c85c524d2135433c9631255e197410286ab05ae0054a0a809506ce282a1b6c501001a0b747d480050366113c7ac843501de13642818fd91eee430c85e906d0286031c022929f07d608ec71942dd800a03bc86e84d9001a06cc28084bb06da06d47b58fd9028600c47c882dd07424334861853b008a079ca8287550b2a52d21d0d12722422bb429d83cb03ce0e843aa87c32ab90db686e843505bb3f640a182dd219903be00681a101dd077e22c956881df00148208005001a14040ef8fa901dd03b60768f7683bf0034070c0e1036a3dda077cf77097603b6801902701d253bc3a1926f113210d4a9780d306d9038682084bb204e4334801813d1f6a03a408b848103bd001600681ad01de1a5c352800d0dae140c28081b3036a06847c883cf0766001409484d5025a13644d09633222e0384baa852b086a42a41e8889320663f14818814501d90f467e690ad05bb14ec7cd40e180920e240ea80e105ba0202002c3cf07661b84077800d036a3e440d081b30d4a1b5c281850109763e240ec844b0a5610d42158005235a3f1481e8fed10923b5c3a584830f52)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x46848f2821c8d5b19e432d8b5d001a1ab2747c607051939ee7e89089059641921b7c24706dd389e27286310c92284a630d0491c4e3182730c02b13e65662318c6310c6e1392727ccf51cba3a14a788f388e174f3c38591d89c9b14dc81c4e3799b633744388cd88a07140c28080808b43167c1df407d8b4201f2713c5390a6e411a70cd101098a403264cc077193130fe0a38fc0897b12f4b0446f5a0f21bd23cdcc3f0f3529ee338860514f532fe1cd913f2c89320e998906298c343f429e904c85b30b649514c3f830e28921e4c65d0b4a0f225f9c4bf098e402a5cacc051be6089466b4b339eba407c21e9020964759148e391dc961f152430288ca95db02c41dd4ae3843e561a3c8c339044a0e5c3c8929689ef1524150822509ed29ee11282a106720c2a51cc67327bd28ce6e18bf3243632fa513c60526d128462f795fe8def197437b4865830e21945194a0b819203d2502c5ff12e127762f2826104f926be132826b161d269e33b859f2645115e2a484569343525430a80a508365b6a4ced6e52c55261613593f292e319ac29992008b471a4423a43e38c160f8c2d0901a845b19dc2d1822c90b309ac1dd43cd87560f32291c15328dd0d6e337849512e101b6291806d10b247341ad49718d760a8c32c93d692df43e487b84c32011253e0ff82f2927b2114ac4435b86b656c249dc2671b451f6620187d89273182cac2492f8672215a48bc87710ea592c4bb48f9814a4b72466d51d199922de32a89f491331b242f78384912f11fc2d544638ca2118a449c6770cba524217dc339054256420edc1db05f6075a445d64522c256fa433c66b198121867b3843d20dd20b62e58efb08f908b61169540902b08fc840444b8276503c22595dc8f7b3a749c68ac48f6733d41da92648f533e54503886709211d6612982148e4b1c94a70870b84b21aba37bc81522c51bc606e91928d8f19ec2fc469d88263f8a34bd5970042454a345c68d0d32054caa7464181821a74a6093d08c3f0a7c82a4619a1aa433c29c903a8c2f4e7cb8145f98cbe52222c1c4ad0b0517ae66484ef1975173613a860e8b6719acba986e68b5b196c9cc4581a7724efa2adc5ff0c0e2f4a2a2c4ef261514d62ff883e89af12048974433953a2b4455782ed149110aebb0945087a320b41d0c2b306924e1c33d968c86f3457c38491fc867f0d442154321a1fe412c29c910284ff0c8413f85390a76448a190d05f20c214dc82d42f9848a23e213fd1250a7a44a2124d12d2601060e061925c82f70adc9494171add605c20abcfff27723f52077c52f092e16ca076d03b018e3dd204accf507fe0fcc797400d8cf20034322917f012902de4e48a05077a26ba04ac095001a02dc070c52702f502de04a800d000213b41bf838101c21ecc35086f90866060c05b82f915cd02de00680e1002e02543d983810d421a9432286790a9e190431a8c6119ea12ec7a28fef1df23a141ff80b681c3025436b800d052a3baa05bc0b719ea00d40538e75008204fc07492f0816f172c8bb81292e8626ea04ac09504fe025400686450c82153c31a85030cf21404000837b18c202dc0708f470d421a942e5963b19ea00d432285510aaa45fca638a93052a08e4873825d010202fc75a8ec91e8a3be4021833f11f1038604a800d000214041bd86450cf2153c320863518c202dca2285d30baa191c2e185510aaa140c22081a101c20de41c38295047249a435086a504ba45fc2478080816f1bec14a83d0812b003404a85d301dd0256006854f0aa2000404a8da51c0a37fc6fc8d350ca2179c0ab92150305025614a800d1dca13b400080ed158a0e8400685cb25da1a9435086790c8a45fc1c18cf5006a1404a2285d30c8e170c28181b3034214ac0da80e1016e49cc17b8ee71cf610d423f9177047609241ff8ec515f24e34436870d0a8a06140f181f9012a389a076c501001a51142e586450cf20004190917f2de23b9400b81b501da02da190c55103061beca3b83210cd2180c7a6955b2d89123633682a1127111c68a286c70b6a21d491442d9a4960b62224c047009a11d21b3cd1106c72fb46d5950f19710d8620e914885f30d9c2fb8aa708922b72006c2950019055e32886cb10c646145738c072562213c66e82f918f100360ab837f02ae003433c800106c252ec562436182ae003433c800106c21a84a5d955f272a0e1c5498af915e629b49c6860510d647249b48a5286c349a40064157801a2464000847106c2055c5624361801a19e424f80ef0b9e48ccb2e869722d249641b081a106c613aa0abd2d708e20034000848d0a6a2a9c9c6886900022b743f186510cbe055c33c84ed092e135c25a8a9301fe0acc1a48c6706622514090453580022be2246caf9271a218c8c28aa7091a29b226bc2a90ca2125c9b28af324d21a849ca448d909e29fa238c00d000211c46db8d1117da248462e82f916d232e4923883488e30034238838302ee0a12238c00d00024b5c93489cd0d424e542468651271a21ac434886323924614238849709ae18ac29a8c132dfa2efa29ac26b256233ac3028b350bde47ca26bc9cd1936046c5e9860526d22d22246cd47183233c423bc2671c2511c66958c012562334a17cc38b05f109fe28f827e88cf1b3430f86ca88c7194c62d44578d6e19a49869240889b09945b2444b8cb2) (ReplayFast.packedGroup 6 0x1a3a215c00b27810f7600591b686cb002c2ed43358016192a17cc607092e48a443c8875239220743ff83bb2702142c2d795890fb258aa172c3a307b505fe0bf852085c7288c9dd42d980160ad4a68894c851710b49f584791f0e12942e88ec90b4509ce66291e684ab181c4c242298c0e0b620e3c607164507162768618821f037c8ff40c18182043a0e0c601239d06f601a8e32835300fc92a419d8caa09ca0c2c65f045104262f1914681fb052c3fb40e18caa2ada05bc67b0515029e1fb83dc812b1954517401781be1054514400b812a002c00b800d2299002e00b804d0092002c67a8e81014e02dc0d18f391e5639d42c18e5c816f029c67a83b5002e174c2e18465016d029e00b806901c2029c76740e1802e0134024800b09ce06ac3d98e6f138102de024804d09ce0d92053c00b035a069c323801700d215542a7821700ce012467a919705fa3c3c72b81c71cd9005e00b8095852a3b4a00bc00b002e057c0068f01002e00346a14017801618ec31a8095014e1abc0ae94830352005c0d2863b0ba617542aa92d11376286c0e2882c814f002c04a80dd19ea0ed42e18417035a06a475e40958016069404a80a7001606b467a83b508ba500c2a781a91e723d147998e2b1cba5a2c21e84ad1aa1029e5168095801606b4772400b852a002c769404fa312510a005c2951dca06cc00580a7001a013c06f9442809f15442a9800b014e00346a08415009e33d401a85cb0ba63bac3508095034206d473b80e1004651cc21a9441229a14147a7813902aa481ca7580fd1fea020c39180ab016d03867928eea816f387c17c8e2e814f18ec31a804f014e3a4435540a7801602dc0d080a6816f153c2a88ed6814f013c00586a1016e15442a9800d1a82029c67a8ea71e6e3ae47318e8b1dfa090c38c944a816f002c3508eea809f0684005804f082a00344a0404f80161a9c17186a50aa2154c0068d411e0a06d40278f8f1d5233d401a8ea71e6e398c7458e3102864242027c00b0d4a3baa005c0e100160664027400b81c202dc027800b27ce33d41da85c303420424a7240b7809e002c9f38647016e4154a7192bb127e005c53c40b7809e002c0d093e719ea0ed42e180b7021325ac20b80771f7902de67a83b509f2117405b404f80164f9c08491cb009e3b92084c00b27ce28b47698109009e53940058e930309042602794e5035e393a053cf8f1d89013e0538ed30366013c070ced3014f002c51693e6809f002c9f38cf50c8e277c4b591cb088e08ec12a89f71cee394c0278e9f1ca239e476e8f2d07fa24d4084404fa7ce15442a7842b086a472c71685391dc1002e005804f03320384789404f81c207040de80e1009e002ca7b815905ca471408894e901c63bec782819d0d463a0473280a71e723ad47a28e751e5612cc3a3941e8383038477b800a833b3d1c070c00b009e06cc385404f8016013c0cc8f130016066c027c00b009e0384a7281bd05ca4714732818599ea3a847998e852d5638aa070c00b01c206cc9d140e199ea0ed42e985c3009e118400581b32a1a38941a7810d13ad013e02780e11d41013e27c800b29ee33d401a854f030a013c35180e129ca3ce475a8f45029609142ac8a032a0903860d8800a809f002c0d88f4680171aa47508e730d5219140058e5b009e070473986a31dbe002c32286a91ce6396c02792e729d23bec74086a31d61013e67a83b50ba6170c0ce8465066a1be49b380e1002e1c94a74804f1e3d1c965658f40866b0b8c0c283350d460e0c67a80350aa2155416383510692536c5108ea929d2399c77d8e810e261cdc67a8f391cba507473a470ba9c23b4a354c00b29c219140d08ed28c8b1914354863b0c6a1c2c0dc46a99dca191631a8645001618ec3928ed28c8b191429485510a9e002c31d86350dae10ac3544645801638740db84550c893876005863b0c6a1c940da8ecb0016396c67a8e730d4639dc32284351c523a7c73c8edd1d4a38741fe95611d563aea714c4350d4633d41da8f3d1e463aac71685391d0638a40fc803f1e0a11bc7224e2d99ea397c79d8e871dce38b2322c63b0c8a191c31a85210a553b9e25693aa9d97002ca708e539ca633d2739cecb001733d41da84f900161174a728e73016f3b9c67a854f016e3bc40718ee91e7139ce727800b9e6a39cc77c819f00153be60d08e739e6a277c7394edf99ea0ed42e1855504a642624efc9df1d2333d41da85d30c8a170cb8f86d72cd214aa73bc1851d21277e7dd8e731f763b7a1b2ce7713810cd619a8364938333d42a789ab13820ef44ef4ef7835e3c4a765c63b0a9e154431a86a91f324c1274bc0d9015d3a067658cf493af275c9e18ed29c4b47147328cf5076a3a5cbb48e2509563a02005c4f919ea3c3c7858e250016395a774d2831cb93ac60538cf5076a3c6472b8eb11cda3f841228f8c9ce733d47878e5729e23a02729cee12ee2394a732ce731cc93a4e7498ef71d3d13e667a83fb07fa3cc21b2c37b09f201a40338352866b18ec32384f906ca0cd272dce5b2a113b9e67a8f391e6639740058e2a9dbf06d467a8f3f07fa33d479f8f371cc6002c7184edd99ea0ed47934ed784aa4e82223c455088d3b3e4b593e69d2705340a58e929ccb3a7c0a08e649ccf010c0208e669d970fcc1fe8f289d931544360842d27693b0600080229d6f)) (q (ReplayFast.packedGroup 6 0x369ca178863230a4a8c5f444898cf215421d7c1b305ed0d5e5f48cb52eba24ea186c3570a250be62f28779103a25aa148d18f07090a3618083848447088c2c0828d2cae329a146c22304de12242c0828d11c6149c6b482f91a9d0a3617e822304de19ac24491e910f220742c0951d189a0ba45aa918b0b1e0ad41bf851b205e19dc29084a900520ebcb9c858a844714342c0826f0a6219ac24491e910ee1fb443c91c90bfe0dfcaa885bd04462ab48c3912f07aa11fc23a8a5f01620a32111c5ff04de554420f84210b7a14d424c85310cd647a443b87ed06aa48b4148918709a2267c4d18bd9194203a437582232dd10a46137804507aa0a442ff826f2aa2106c2d785bd0cd647a443c881d23920c34897847f08e50c365ec962b23c20a32148d22d0a6a058c33591e910ee1e542e8973106ee0a7c305830d17b2328462382911aa50c362ff95510b5e14d424c85310cd647a443e87b110ee1e5443c881d239213bc452912f122e0794241892d174a3084628830d2b1114362c0851b04de14c4335848923d221dc3f6879506fe35348c383d5156248b46528bdd0a1a174430597311ada0a44625450d84de19ac8f488750ffe21e440e91c916a624c4af3858f203635b2244c58104de0d544dc86391ade35e433585330dce21ec38688750ffe21dc3f684990a1a142c6aa842109de4d0491291870a7e079407483f502d212243e487528f330a9c15296e88b031e642c0888304de35544d582c70cd635bc5ad853304ca1b9c43b88750fc61fb48af929d06b218844c28d789357220c293942b0b8e14740bb8ab88b031e64137866b23d221e443a887d0ef220748af87b1135616044d1870393522d3a2c0c26f0b0219ac8f4887d0f6221d48af8879103a1de45aa89ad13510be617c8bde8b0309bc24a858f0cd647a443e87b110ea457c43b87ed10f220743bc8883058e14c42779187099a0f544d489c104de19ac29891e910ee1fb491284ef10ea1ffc3f1887923922d4c461816702ca20ec20f912f2682160424281e3070a4bbc58183b510b2070403780b3081a088c381872e9383163c293942b11a217041c2901b0b222d624d5c26f0cd647a443a87ff10ee1fb443c881d0f32220c1c086b723162d3c24a8b550a62489408989310a4e23441d083851656151c32a92ca9263462c5aa826f16a620ec2d795891605160643b87ed0a6219ac91284950fc621d435b85470caa21441548580910709bc335888318a647a443c881d1262462c58c4931910609bc629866b23d221f43d8887522be21e440e877912622c644d4c5ff0bca09941af883d123e0e5c30a839b0486100c0a481f8934b26143108358910709bc50c866b0ade2f623ccc26f178a33f4303866b0a624ecc43c877923922cec681858727fa2772167c163118509be55788831ace26945ed82cf1aca0e046b1879919f25cc415a83a50ba209bc6518b512e7219b42f281c71eda08942c795851ac10b3e36282cf2e620ad41bd825f16a217bc4d789c2934b26944418d66934b269416789a51aca31245a8916510c644f44d48ca324362f6a4d4caaf16a24594431913d10d647243bc956b17b6097c2e896450c0e545c100828915c6357a4d2cc491aba2abc4d28cf92df6359c3ccc799138126964d586392c92356c65196fb1ace13846a548a5892e14bc64148838cea5bec16794bb155d1e661aa82cf17b6358c32d87991ace1be401193891106312419b92908f33357417e89a9134a1e642f28b508f33180413593f7073607941cb81490dca2104ac48615048e120c29d91c104521e641518344859f33e45ed89a51aca0b3c6af82991ac50b3e6b289c519f22f6c16788a5066e0d249488c48859f163c6b194531086457c38482cf2545229632e88a513ae359c8d38b5093af008c6b149c599f22f6c13589a9134a328c15491d50f4646148e4881d0f5627146b186010bc256ac133839b10b2514c30a833d0292030c07c49c599462f6ca878cf89383328c4e08b5093874e346a549c1ad52358a4ddd24128ed26be43787b110d61de413c8bf7072d26162968499244a13bc9dc84b48d0b1a14aa0496f989e0bb4640496b923e251e0ff821285eb26bc15482f4926b19443278daa905b19ec32f85830741081699c82048fef2f9462b8d812a2e2d7a11ac02904691fc68859107095a3f92363c6c71b351f6635c8d5719762fbc6898db3083a178cb6f47b382365a945a4478d91aa00fc42c45bf8a9216fa2ecc9bd10f1165612f85d10bb2487c1dd42f98bfe14ccaa885bd05f10c361128595061a1fc4143472597ce5c446c74719a89e324a385cbb11922046cb1295888d8f27144e18d0911aa2f9a355c60100091aa62cf95d08d1f44c4402887b2e051a2e2ff97068c97082c04a46478d7a17cc37b46458bc617c45cf463ba51a38e231ac96f17e638622fcc4971de9002e0058eb68a47002c29145db801655322eac00b0d15174e005907e8b97002c36345c3801617e22d6c00b29a1168e00585ac8b07002caa7409f8016027a093c00b024d159e005916a8ab3002c3c644b9801612e22aac00b2829154e0058e3a8aa3002c92c4135801604d22a7c00b2d091486005856689f3002ca98411f8016047a273c00b2a650c3e005830e85b7002c16d44b3801651b223cc00b128d1186005939888bb002ca3844478016) (ReplayFast.packedGroup 6 0x20540f78303044e0ec42b184f8819b028c801800f1f4e001c06690cd07d6056c7ec81d308de212486184c721b9074e31990410e821d5485281d3018e06d47bb41d38146400c31986b1208103360078fa7019a074c85740cda1ba028c80180cd1fb218cc82080cb204e1594a8c873124e2430c25d840b12820ce484940cda1ba033412d9026819b056c31990410146400c09e80cd1eee3ed425584bb087a182485e40cd8146400c0078fa70c66410400380cd250e3a3420890c3217a131c07b847b0851028e00780a31f4d06d60da90d8801f003c049425b83324292007c93b04b6400c7ec80e70c6641040a180c327a21cac3aa90dd214a079c0078539219a434c1eb8155001a141212dc63320820234061825b0dfe1d5212dcfd90c6641040a1808d0186079ca7c863320823f640a187390e8a025caee842901ea13bc163833909760bf4869909303f305847ca850483530fdc07e410b860603d609e93d2800f001c049d02708724292003c25b000e10d4049823b21a60534319904101ea3ddc00490d881eb18cc82084ab0a724372004c43508aa11640d890cd217a5bb47ec80cb216a0022003c0f5012608ec319904102920b147bb90dd000e11bc866853b095610f418e4007a082031c043802f000e3e9c19390cd2aa61cbc39690a50e2e43640d987211fb242f407383b881eb03d40854077808a08ec03b807f23820fd417540f583f2409c07a90c3012608ec03b807f058a3ddc0d48fa7122e43341fa84c90146400a48bc07f00ee03d424841a9829206a4175c491219906a61fa81a8858b245c86c41f9a1b240fc861819f02163ddc86e9003098e42bc0e98fa72aa61cbc3a2916f03363f6207ad0d901ea042e319904081eb042c7bb843521860114049823b0292031c07a90cd089e42f41f982eb03f2409c0cd96ed04b751040dec00d214903d6063802f218601141fa89ad01e9042e21a90c30126115422c90cd217a18cc8208149019601141fd803504761c1c3e182eb00f601fc08580f5037a5bda049c07b00ee01fc84989b704a6096c84090df0c664104162896b135226ac861892d086a436422c90bd01260e8c1e087b70f865082496d0cd04b625ac129906b00ee01fc03d89b72102436411d819f204e24b40a181b11fb124b6065803300861c1c395943f125926ae849825b058a25ac129906b006601dc03f807b136e42040218633208226a486680cb047626aca8289ad8a7643724d5c07700d201fc09e814b0286400c8698fd901d6272c02949a9858a01fc7d490d8930b065c813496ba1be100c1ff90cd1f6642f2162d0dd212618cc8208f77018e094c835803300ee01fc03d89b72102010c12d90df0476261486982c507fe0fe485e90c30752096c129807f0d3e0462162c23b2126096c86f807700fe01ec4db90810086094c83580330c6641047bb80c7130a434c857896b23821c4c39d875324de43644d4902703a2066c80182c51fb126a67bb80872a0242940d98fd901ce25b4a46816892d725ac82049858296101429c950492d7050c7ec893ba3ae42921ebcfd907e21054207840921a642f4b7690c3028e0e8c25f83d728121f1216dc4d505b5105e20b8fe2926348f4820492da7c23e9a48bc1b5214922960d990a491070684852400f8286003a319d23d21b10c76ab490bc86270914120906b21020c4c97443119dda052c0a4813d0286434c84990031fb24db40759543063a0c4431984d5066921960cf90d88db7098412642cf8cbe0b3c50945c7801a3472269c4d3093e003423985c7084a1b6c295800d220906a601781a88f37170c1598f688af3181411285788f071834ba38d32896712cc8dc46eba88e105c20496328b1b4b3c2c145818bde4beca4282788a2701249694463aad23fa428084e2889b278c951438b8df20dfc5ae83758b824bb2197c32f1a160d5c6d4838b15820e240ba837f0df20dd21c5cda71b4a0a541ab8da9065e342c2268387196a0c141c58c5a889b0d5c6d4832f1a161134b788cb50ba255ac560444d865e342c182909506f6316a1c5c3571b520cbc685936315810d5e2268da716ca0d5c2318be90c0e58fc1c5866b1b2111365608357065e342cb248cb518b654746d24357889a2b045f48607065e342c98889c90cbe0ad40ba837b074a5cc465a825f16ca19b43c186e3044a21e443a8da30ef247243ff8e350b0e36442898d97093216046d384ff06ad16062c695bc8a271134560832f1a160e945f48607196a19b437188750e122d944e48639106a369a226c44d1b2e14cc6c88ac1065e342c1198cb502ea2fa4303921b10f247241c58da706fe5174b2d8da326d22d921c5cbe915820cbc6858233196a486c43a870902ea27245a39311071511365608be90c0e0cbc6859311139218e43cd88651b4e32d41bd866d08c64ca21c5c4630d910d5e9228d4e865f0cbc65a82991b523694988944f10f2472440e8be90382562410f82250b1e24e46d1429985325bec6d34299865e36944e38be906ae0a646d0432f9b4a113462d82b31582144c2c7858107160d24b03832f004516066d285130b1e113462d8ee30df636a45b282ed09fe353a289cac1139a36a46d285ff2622497c420952916c9143617689a8889b14346d48da50bfe11344769377249632d443e921123d2368c33589451b211436b7d82a32622))) (q (q (ReplayFast.packedGroup 6 0x1abc19b95e316850f5e19786510c02273464a969d27d221ac2c791c9272a046caf38b42876f0ccc69b43b1866634dc19989cd192a0c1461d435b831214b469543338c1a0eda04ac9512c7202541eb83331a0a351c5ea84810bc62734b158c9d109a0ce4955433392a20254b1c83d702ee1aec1d8884f0f421e241998db7074a19648b389cd17a20b446ed849303fe28e41ad957b1c1d0cce21b8333139a32ba1d8c3b122ce2fea21bc5e309020a2e4ce884e850b289c08d409592a258e41428d051a8e2f5424085e3012a58ac19b8886850b0a140bb963907620a2c1d28601139a02546578337110e5afa1d2c9cd19e10a2e14281772c720ec415495ab066e0252142c177050a25446908bfb139a02546648337055256aa04ac17722ce2544b1c8437012a34846ed826f17f6180495896e52d7d02560bb84372b8e2f4432483af03fe129424989cd22ce18344a89639051626546898d051a8e13bc04a8023074a34f221bc1772b8e2f4432483af03fe129424989cd22ce1834b1c843712d232bc67885eb012a008c67383a5a8f65d7410886912e860e92145c1772c720ec45e8864922ce571c4a892b108721e8c8e4881d173a008c42c947b0162163c44b828a88734ac48c287ab0f461de4135839706660cdc1eb83af03fe224413c85f11b110ebe1d782f287631aec1d88c1917de2f8c1a384ef139a178c5e082a90ce656ec607975d182a17f45888ead0c2910de4e68cba87af310c62a8c87175a12042f189cd04d658ac93b83b9adca0d621d8c49327d50d6e6a38c871c2636dc60c854906b50e96216817710b50d1e5f1848118310c7648483348627125c20e931c86231e8c43c93d4860714bc40188790c4a142a175c5ff0bca0994a94835f10822682078c65f260634041bd8347074a1b0c416834906f64e6c36185cb01e24e1c33d83470cbe0aec98186cf0b9209c42c1958306620eb42d0812085b7091c30942c581aa07b212dc4370db108d613082f883bf12cc26d935a83a716f498a41bd8bfe1434a50411783a62bac0de8ae70bfe045c5508a4d04ca0bb41af85e52a52525455980a51082106c29485f723b5074eb7d81bd95d2045c55088b1115e299c46a8ae6822f045c1c581d3037a2b9a08bc32f11662bac57381b506fe18e432d8ad7267a2acc5028acd03be045c402887b289e2a345339645128a08020efc8b315d62b9c0da863915ae0cbc1bf865b267a2acc5028acd0cf22d1c5098a790576547454641d383a606d457541d3949a0dec53c8ae9065e1944b1b95fd151906f60da8aeb065e528c57486512d3a17845468a67060a29e415a8a4d04c226ba0dac6e103531bec0b0c295000d045e0b181812b1e2b5a066c0f3269d028e2b4890b0ba5024e07581330f260b6a03bc06500d20a6c003405b847e0c0c7614009801a4622003d0d9126242940038439204d001e85281b5127601dc7bb81630012434c00383111fb2039c0499003014603341f88415219a240426487230e8a016c08a40cd8012434c06689408147424c7ec8f770146024c8018077022e558421a8163120243340b0800921a603345038504822f1c8c0d4874501e9024e7ec807702c6002486981e1000e3bb40aa80932126045c0b0c0a302c6002486984150832102c86690df218624048cf872281270554349869f0b1a04d426a855480ef3ddc0b1800921a607840038eed082201dc80181550126045e282800d036d01de074800921a610441da80a300ee001c18880cd2882250430490931fb2045c0b0811502160bf484081a92ac210d4b1883cb095e08d20d4c5890e45058607480870e861d0493787370e9e1d54ab0816b03ce14b4225411781d2021c08b87512d921d0c24b865924de1d3c258950102d2597c3f040cd801206f486940a3800e028a03bc00700ee028e06380c31eee540c7d34077a1b2229403b409382b6550c9b680eb238a46cc26a85c280ef0024869800706223f6401880e7012e46ec39a873b0e9a437445f853b1f4e433402380d3082a11bc86195031eee021c9d5816b086a14b403b940701020554801405b867a424c85783130d4e437a007d46b27a1002600380090976437426190032a8612fc861853909da016c7bb800f0125016e86e8539000e0c4400484bb097e430c02d81e70eae1cdc26190032a863f642768865204e025cb7681df21b1016e06580c3219a11bc7d34009a1ba14e400383110012430c1fb80fd09fa032c06387f3219a3ddc3e18fb312ae42f2004d0dd0a7243640048883204d00264528fd909da039c0078f770012016c06592cd219a3eccb76400989da22940078f771fb2039c07e91bb00c25bb40049568801f3f6407380070622031c25591bb086a55a4b764007801e3e9c0b090cd08de001c86980a3200643742618633208214e40668f77018e06a48614161800e434c2008633208214f40668f77018e028c80190dd098603f2066c0cd000e434c051900309864372066c00721a618cc82080a3200604f40b087410eaa03340078fa702c21d1c3e38fb308de42f44ab90c282c3028c80186332082212421489851fb1033686680cb0b39001e3199041019a001c4d690cc800f003c7d3800707d6056c0b090931fb2003c7d390dd08de003c7d380a32006001c77690c3098e2124b648749058e0b2c3b7906b29ae087410a91a12102) (ReplayFast.packedGroup 6 0x335403ec52d052a434201bc9cd0c1a48cc03e8967017e03b411c81c507c20bfc23d8e0b063e453c33f80990d760ccc14a8e210342099401b80bb024605cc352850304ba4b6c0ff8cd517820c24448417389ca0564a3d81e11d460cdc1a78881291a30ba091d0a10d421a8c0ac909d25b6078429b89e9178102ee0068383143613943188173067e02ec32486af03ae16a40d289f6806f0f844e6860d12ce02fcaaf867f06661afc0e581d5006e048c26e943b010211fc0ac83830cbe4a6419a858f053e0ee42d541a196222e6459b8999042103b60e283e7139a183417f807d12ce02fc23d831f2abe19fc19986bf0042009414a80ed0396014c26e817b070605620bdc65f0e520cd20acd0a1213a14e481a40ed8c1a01f414a81c507c227344b380bf063e0bfc33f84bb0666250c07685a90a060204272947b06a205641c18fcf212e3fe484e84ad280d03b60e282ff0c1a250c03e829507c227344b380bf08f60c7c076829507c210d418f955f02f611bc7d481a103ae06b40e641a1834207367cf93fd1edd05ee3068967066650ec0e681f503660e0c19f817a83eb428481a853b213503b63068967066612ec85b83b7219e0ff41d8909f067e03b40bd41c58c1a48cc03e8967084a0c7caaf867f0d7e5d0c1f794af03aa138c2758ec10d421a9428189f3052a07d41b28453213d02feb2d920f07da0f8c115908b02464b2203ec31f0c1a48cc17f955f229e12ec04c8333139a0f342958347038a4e5435084e303aa0744091847500fa1bac05f9023216e42fc7d183f30746003a0e2c52b079a4e4c70581c508f6112c1eb8c1517c6303c2fe970c889711fc240844b1ae10f5e1358601240a185420d884108fa1df457643478c1a453c29582ff079a026419989cd07da0f840e283d7288e11ec1a3844b04d637c466a92c31bd511ee66f8c091c02044c6fd444b9c164e4c1a3826b061632bc6bf92c31b090d1e1a38be311ae303a21cc591116d0f5e4e683330c1a453c1f681c505fe0f3429584bb216e0f5c1db90cf07fa03b484f43d7aaca0ede760909e838b1f646ce40ed834a06bc81d81c501da03f21d8c383213d0c7e023804d089252bc9b342ffa29e026435d89cd055a0bfc66f8b3719aa2f0467685e504ca18042a483092ada247c0ff830b195e4ff42fa885928321c3c2c7884d29410c2e240841d24090c2630087730ef61df441b884d07761074b1580b1195e0c1623f943a85ff273415682df005a099c5cc42df982a300c58885490bfa1794132929d0e221e8c0ff881d11965284afb8be2805b180415485e5253a00b4133844d0f464ff4700881d09022742156c3ed26590aae05c81d6850b5644b028a00844313c438342118ce24b142bc88290b6224f2089d47d0fba249a04cc33302260ec404a8d2d0c1a273433a92d70422310c68984970cbe2f5464e82951696179414287af04420cdc04c811b2eba34f42a38655050e163cac491ef05fe2112143c675272a008c357409984c2179432f8601066626544e68c9d0cea18342ba8671044a579c2bc88390f02163c04c841d10521abc682857b00460f54ba1856c844309842f286011326263c1ce81e303ca0a1c08d8671044a15e441c82210616164c20f8421055a0aac89a428784c217943008287043e0a248f7870f0b1e21349ca962b00463e72143d20f2b52008c690858f1f3a14b427788f0850b09842f291c9049a0a12108cbd5193a0ce45a583970bca09843d78a7b049a046a0fdc24d0e39044e1d88333139a07ec089821117462ec432983392bc62c02108c0230bc20844182828710d65bcc61a42878c02472440e962b08fe3e84a1d80b10b0e2c5a108c601183e194ca188a4f10de1ec41cd82951f39044e2f09141139a183435f84bb229e044c3008211183e194ca188873149e21ac23f8481239220742ca8c8d0e1610942c883650bea325a108c6010bc20c1461a86510da24fa4435858f23924e5408d95e7162d044e25d86b517462ec45e38bcb0ca60a8419c9431092e21a43ca93b10236575490783ed0d42087c2718113061107ee8a08439229e0ec42f086750dea0ccc4e6860d089607ec1db86d110d621bc40e87b107ad07ee32f91410cea273435f800d0d421a943fd939502360c7c10881fb004e007c1ee92b6842319446478225052a41da0fdd1410d424e5408d87fb0d4a0034300865f0bc219d44e6860d0d7e5a749f4886b0b22472440e962b08fe0b7c0fd80b103aa02ec1438e610e5228d410882f2889712ec2f086b517622f1c5e586510da2125c43487e3089613b400686a10d4a12d4aea80ff0c3e4d92225c5e1178e1b44435881d0ca2241c25d865f08962f144b3847b0bfa4fa42c785910d5e2f3c1e4833e88f7241c25d811b2baa0fb403e812309c5112eb5f8ae50bfa576221cc3b10bc219d4199860d00460edc368886b10de20743d883d717921784368865110d21f8c9df80ff092a13bc4e68bb10ce621ac40e860d08722f144b39639179614b449990d1053e3d4414d4439ad7e4bdc2fe8bcf2eba046a1ebc65f0bc2514cb15858f08fe4a64357833706a20e740f08f9d04fe490c14d8b5712ce536429543b7978e18041db8cf7090200121dbc9750cbe259c056858f0d5e0cfc1f183c90236164468643b186660ec41db8bcd065e19441eb80230c0219d432f93e90b1e)) (q (ReplayFast.packedGroup 6 0x5c0c4fd4267809614c490789d884bb492c43e804b269a097429789db241e4844504425da49621f43d2880523f5077e03b806500d2077c036825d0536435212ec0770a5e2e449d4942b127d01b60368a0f1186274a0efc83d11bd01de2249367063e01dc0ef8513289a003471f41df863e275413389ff03be285c4f7914d0a5a13bc894825d0a5228ea133c31f0892019c032806900d61244b1c88c484bb0c7c51b85e10bfa0c7c224847f13aa117cb79424d8bd20c4a02dc13f00b508e62949366846f19dc2c5422b84c22c3a0fdc2a3045107d642096be83bf01340258a310c164dc20eec20102350736a948841231507162168519032a4faa0b9c671182d048e37c80ed1d824e92076c6750df24e2a05fc5f5077d00ae341860b2bda4e5420c920f049e02fcb5781550102251434d86a1055a03b424783eb22ea51cc2e28283085e11740ef844702f600ac16083e481db11ccaa285d7026902fe9ca8419241e093c341860b2bda251409580ed01021a8415686a7001a135432486430c6e12ec05f848f07d6036497a86ad20ba14ac179855903b903b626a92c8817f18dc26940b9866a05ec15b83e881335bec01b40958a76393203ec2f90f4500de19989cd0c1a00b403e914f013200dc64d8bbf1972334c135865119ba4e3443591c9012a17b44c58b0f19ca5d746754095977e32b44b380bf166a33acad78605236900de04c807d229e00b419989cd017202542ab836701da00dc5e940ed866600b403e860d229e026405c8095257e21ac8e489cd2a1e34d44c58d0312ce02fc08d8671144e05ca05ccd2b1802048c6cd409581320ccc03e914f25ae00b44e68095017203b469d8d032eba17b420e87b281db048c07682ad1b55068692386ca81732f4c5f68c0d0552194424b975d10be19c46094095813201f4306802d066627344b380bf012a2f4c5f68c130552194424b93ca812b18344b3842501320ccc03e914f25ae00b44e686bf017e0c7c05c89351a7636ac70482a904d6125c04a40b992ce02fc212865d0bea0f2414a836504be5b5c05c811b1b625a7c5cb40b98172099c19f8a7b188105ce5a48b690552194424b885e81730894338857920ee163c2e340998666183403e914f25ae557c01689cd1832351c1d2826b05520264707975d08ed02667028db71bea125c2ab86550132106c21283ab0a5636241de85e90172038488c84ed0a6e14e40ff911513ea1acc23481cb09c502e6add8e430ce2163cb5c40999832025470980bf07da02e423e40958c0a19c4112882726ca0f543c0964080fb00b419989cd00fa5d7404a8d47074a376c6db8e0f092a151c32a95c5173902564e6807d2eba00b419980951936347c6888d351a7619cc1ad84ef2e264c94434886d1a061fb4386842523a644e41ea847f154902564e6807d2eba00b41b1809517f2331ca878dce812b273403e975d005a24d41f1831f0c1a125404c8cdd177e3394277826b0bce4c9449096a108da32b4616829f01fe259c19f80948133125449a92b480fb00b4199807d1832351c23b83a480fb00b419989cd00fa03b404c8bf9198e048e923938c81db32e46d8826717d902663288495256a33745df8ceb271a09ac337892110be21a44378c2d053e1f8c3d893bf01fe499c04ac2f703fe160459a407d8d6a326c5e98d1f0236344469a8dd506b613bc24a82250ca213dc620867500fa4624a208237053641f203ec65f044a4214142912925d24d5c14f83ae806f303432782f4805b183404c802d00fa0a5401b802d0132273407696f310d6218c437928d103a46143d88397073605240918bbb11fe240c5dc869503ca044c00285ab0b6e165c8e18094824705242f0833d23aa16dc30986150806032c0898913122a5412089cf9d0a763b0485040ed97d62ed432795f11609025647691d5068901f62f086bb00f900de01680990bc21aec306803700fb1804135807d0d921874310844d254602c43d1881d106658ac20d91f680fb09ac30086bb10d6218c8e4881d230a0eecb15960f016211fcad2403782260264016867500fa0e6c1cb85e1012a00dc32e89cd024603b429585b7015a163c3578ec12ba5048e32e86750c1a10b48a78bd10046129435786910b4a44da089c099005a183403e839b072e00dc4e686bf084a17d41b2825f2c7203b60a485e10d763a744358863103a46141ae835923aa188415882af177223fc4818bbd176e07942fe831b02ce293c16d841f090644d203ec5e100f9025619b839700fb5be43d64037939a5d72016c099006e008c8a086f50dda01f432e8113012a02ec4e6975d005a2e6205dc2112c0a1e5a04ac03701da008c4e68cc9012a02ea089c0ed139a2f0403e8099012a5d7416f40ed981201f404c89cd19be5d740168b8c80fb00dc04c86bb139a183433a807d19be30246fd8dc908f60a64154826b0a8e177c33984950caa07ea03ec03701320254076807d17f62fbc60790fb0caa151cae28b1080fb025401b8023022637446f58dad09de01f2089c0ed013209ac15480950c1a19d401b86bb0bbe044c0b981231bae09343d1929d16f1048e089867321f6048a0b9c0ed0226177c04c826b0c1a19d46d9824d0f464a745b541238bbe151c306867509de1954add88510e3a1dfc421824d077658ac6c280b1060903b604a80370046273466480bb8bd6) (q (ReplayFast.packedGroup 6 0x3792166c52f022d06be1b58110805b2f4c0d78bc914ba00b48a78bca805b0b345ea8bcd005a2f5c297868b178d0b365e6802d17ae14bc2ff82cd09fe2f1c5e2913123a2107424088030c222f3a166cbcd005a2f5c29785ff17460fac5ea82cd0a522f145e391d1083a12045e7861106050fae5e6802d17ae14bc0d78bc90ca63c743368669023625145d842cd979a00b45eb82778a5e48ba0d7c02d17ae19ac5e68bd31a5221e443a8779103a1ffc38483eb179612649758bc5035e2f54b798bc6835f00b45eb8bd30bfe1adc32d933d09fe14a458082951746591c23f92dd014a06bcab682771faa16ec16682c910a10fae52e817707d62dcc5ea43eb86d200b65e991410df200b452e43e9928a2b2a1f3c30b17e10f9666c96b5199d0f8e30787e5096d0f8630583e887bb58ac60243d7844635ea13fca0704fd0f369c0850f083a07021dccf212d7d0ede1978dfd12b235ea136c437180909a62f184812c56210c3ff8601083a0424922850f04d209b424d849d2dd10ec62f185ff2aa214bc24088a708d6385c8b98617100a1f5c0a5840509f6079428784431de61fd21d5c6bd0b8657049c743a58d0e170a1c8c2231b150d9e29482ea86a70be443c41c19aaa2f641b38d59169e070467b83911aae17fc1d28879239220748ee918b043e163c49c83531aa50e9619783671ab235542ff9219242234a46508d53128a09ba0e0c3671ab207046aa439186ce0da636281a886cf355455691410df200b21b1c37f02390b0e1bd82c286a74da41a98ca086b7197c15a81112e6107060e08b4f039b17fc0e641c1934607046a986691aaa47a443c887510fa1de440e915f0f621c0a0e0cd55038235442cb85df0b322f6413585ff133e268c5a7835f27ee0e6c1cb8255018e022c0a493f8838319dc2c789a30cba35541ad8d570be64bbc99195692b662f6410f81c10efe4724387915f0eea1ebc426870286b735542f0879d17b10d4eb248aac868f10742408610868b09942c0433d868e0cce1998d09067a367c5b18d9b05da35342fb833d1b3e0ccc68482eb066634241768344868f367419986c6868b14a46a64333868a0cccb7d8d9e86672f9c6cd8601068a0ccc32d832f267a3534b5f8841227a486c659922d157d0d165f38b6304c2367435a83331b3618041a28c590ca64594a4382952b5e52e42c0886b1b323b444de858f03fe506c6a64345868a1bec9b18abe868b4e94199cbe7067a367c303837f06f6367462c8b632a4e32cc1998abe867b366cb7d833c867f188430d9492867b00b455f4333a2ca218c89e918528c23424119872480570fb4015431f83fe247a189d3fd0b0d02e61ee96228033006405c417b803205ea078c01901e10b3e00c82ce82ff00640bf40178032005a184c01911690c1600c8e2685ff006445d42f78032526a17ac01913210b7e00c891a85bb00649ff42db80323a8a161c0191ce10b0600c8e4a8573006471e42b78032560a14dc0191c690a6600c8dcc85270064680418580320612142c019168d0a0e00c82c284cf0064253425d80320ae211cc0190afd078e00c8a2883bf006451241d7803225ca0dfc019143906e600c9238823b006450941118032279a05fc019139502be00c89be815b006442340818032020204acf9d218901de7ce90c880db019cb7d8a9480d74bac24087fc80d313cc0f1854080cf296c300811700d22a1c0338a4104c220d4056886b0b1e1de48e495a913ba087c1b44069890226243288a8880cf2a442fe8a41106a02b4435858f1f7e1de405f865d079222441e381ff0231019681e8095206d01362ff8e46809714c43708d291375011e2ef96cc803b0b7429f401b9082591a00cc239003214a49b384488033011c11c806d00ce019400d801903be044400e804b00d22552025c07708920194035804a803b013403b80470dc200741aa838e803b01dc336823903be007449b833910ae243200ec01b00ce08e40ef811100da019400c801d00d224aa00ec0670472077c00d811100da019400c801d00d30dfc0df8f7f015d007619c804d00da08e4023806900ce077c1a9801b022201dc3708449003a01ac1c889810ff613847ed897b0796114408e81b8809b01b411c804700d2019c0ef835322f201340eb892b067243820ebc04d047201b40eb88d900ee077c0eb88e7119e138450c88df22ce23720ebc0770dc24a74b4b924b0bf6180c43e9251299e571c56588eb1179013611c806d22f2011c03b844900ca01ac4aa804b8922259446980498bee0baa023c047022e01b411c804700ce1124a41804b00ee0134334860308fe2284456852f009213b4277851311510136033801b0a4e077c08881b92416236a025c047009622f2023c23903be08e402580471412013403b96490236252415182291239013603b80fb0a6227e4b3a89e48093460c371404780da011c02481d700ee078442a404b809a012c305919c847301a4032829300ee1b8437d800683bf112427f936680db01b403b86e103be22b40c0825d072608e212ec4490a4a4d9a11cc04d009244348079109098e45a445441df80da058c03b811711862282036c16300ee0134024817702ea01b43fd897b09c625e441f85ff131901b60bb81630892077c11c807700da27f4488888b0c36189c99041df83be492c43e807704ba27c490889f904ce) (ReplayFast.packedGroup 6 0x39540a38f0d0d4e3c5c073805500a2017c02e854d0a9615242a380870e0220c42cd40f38a9a151c14e40bd817a3c340a380f2853b0b1c173829c817b02f4735813b01e50b2604382a78346388a152c18f1cfd0a761068eae817b02f40e5c1cb1dfd03ce72a80eb834e3c4205ec2fd00aa014402e854d0a96152414e8e41017a038c07980eb1cfe395404681450e023bbc3b58319044e3afa05ec2fd00be017409c8e1b0a9a152c2a494bd28c646cc25d84d51e0e170c1ed87cb0ede089c05e429d80be017409c8e1b0a9615240679425297a518c8d984bb09aa3c1c2e183db0f961dbc00f80bd9d7e0c6477791c5028a395200fc54d0a92089c17e80bd003e46e2126c31928d2230210ed70f21d1086e2ed838c8413163cae441578b7a0be2054c2b5059d002633c94c28003000404481a9015206a414a800902ae082c00080890aae23bc2948bd7243a438c2c7811b20d246fc49c415780022d3404488ef06d22e82054c5290bee23cc6a44009800231140448295000e23bc37d4001801231ec04483690012322c2fb85290dbe564c59380a9055243942ab8507150600045bf922e80031094000812d294e0a544a1861902ae068c23240a981122ebc13284352546180422687a30ef2027e9fe956c80130224ac985df06d25b445d086bd0bee14a400480a9066e0ce41658b390cb61b7c33d829516263f54ba0809f2b9d02a615195ab1625002604480a906d25b445d082a32b26177c1aa855716ce086c16a80090ac2082440c421b8f0e08268c28103909e2c4a004c4ad0a5208242fb86df00120e0c294810304120004a204209a19e48248384103843a0a7483440a98aae141c06080a91a2a317c32b85e705465a845f840a998be141c0544101883e108437e40c1879a36ea044c38b011203045af96d11a0d03062ab8089111a04041c580c1171e040c2838b7b214e1512081c58f272a2e6c2c88b9e818317a410580e106e234e2044c08907162d7c6ac84970202163c32b85470d7203046c6837f1b1616446c38103196252fc33993951acd040e9168abc81832d7c1c5855722ca21ac3bc87f681130e2c283808901532db41ab8dbb22ca21ac3bc951717e10226080838b0436030447d88f7077a17a420e86570aae563c4ac8f651006200410484050faa1f8c222843f075a0324389926f01520224307975a8183086c1c581010bd203040708b8e818323dc47d82a517420dfc1de84970bd2107432b85570a8e1ae406084450fa61f443f1922b096e12c489882c912ee12f43338b7b065643cc7bd8b8f035614e482240c182c623dc47d82a517420dfc1de85e9083a195c2ab85470d720294081824d087e13b43e987d10fc648ac25b913101fe0b240db8977097a199c5bd830506563b340608fac8207021c10483550cae100c06480a90e461c7c38b874d0686040c1d687e90f1e0b4c1538168854b0ef42f4841d0cae1b24af5886b10d24a343ea87e326fe11142be83ad0412021c20180c924f9086e1de85e9083a0e2c32b85571fee082c71c80e112b22584410882302c602943eb877b0f1e10fca8b82d1183a0dfca2e821b10c23384a9285a2820304041c58be525362d7a080c3b10716195c2a386b9083a10ac24b881f077a258c464915913ea390c40c8821090248ac3f3958f096e021c080842f097e13041d3871b05460a9450a96e8885f10ac1c583b1092e23247218657083a27d4240840122b220843f383ad09fa1f3c3f9442b87620e2c2838557079a36ec4398bf087630e2c1d8842b1b7624945b6442b8762155c28383cd82f222321d8cd8b092e0e2c32b85470d7210744b188c922b2390c4fa88191042100429b922b0fce563c25b83ad010e04041d887f90ea613f4260923f02d10ec606487c909150eb624b83bd096e051c258438b98be0e2c62b855716ce0934199c33319110e2e62b8c5f18f6155c5b383bd083a13bc635838b0a6e3b642c79395190a1644644438b98f6317c62b91d119110dc61329132866731ec2408c5685b319b449742b7883a0ec20bcc33302f20b6432f837d05fe0d5c5f6837124462da4b628cb90cda0ada1b8c17505fd0d5e17f82d902f24d8c6dc434788561a1c24995e902390bfe0bc8ac485b305e41c58db9158a3174b2497152a4e32e215bd33d22a207020bcd6fb06ae0ccc0bc8daf0bfe0e1432d8beb04c20cbc2978109056d05e632d833302f20cbc0be82b7885e07020bec5ff083a0d1c1814179ae520cbc5b681790bca17cc32d833306fe4cf4a2e8d592ae2534c20e8481076a0ea41d6843f08c21f5c996884b1b6a17f4b5f417986660df415a8371065e0f340bc82ff06ee365412f852d17e21804221417986fa0c048c785f30d7a13fc0bc817d03360adc4a682d9075a3d4a221c10909fe35621e6c32f0886058c297846b100a13fc1e644438a5e17fc1be82b508850dc61998357056a0df46d785ff065e14bc1b8816308870ddc12f810909fe07021b8c32f0a6a364c33c852109260cb21abc32f2df60ccc1ab8b6d052a05845f8860104c20fac6ac84ff16da18042ab86bd06e2317ca8b87770ef62034426915b2c8e23d41da847f223e42c436b81f087d7177c2a386b9083a5524b5f435786660fac1ab442f86fe4cf21f5c3eb10f20dfc2ff881d0cb65afc99e81c087d714bcb81436b859a2b6215fc2cd057e))))) (q (q (q (ReplayFast.packedGroup 6 0x1edc3e18035002639ac0298f0701ee3c52029c7c10f7e004c7358041001e15242a3840b1d1a08ec03180c51c823b4495295fb1e2d00e60af87bf0ede00fc3db87c31012004c73585490a8e037420a8081099608ec25d859b013a3c5c78383091fc600e201fc0131cd615241fe83fb07fe0fcc7868f091e2e3c1c0af80dd082e0c2401cc8c700673afc777823d1d5d009e3e0873f002639ac01380b51ca9009e3db8035003f004c73580410a9a152c0d1818f1c4639fc04380e90df9004e0098e5501d600e2009c0270072007c73f815100663c0c01a854d0a96039c02981c91c8200fc04686fd0e021edc39680511e1a004c780943f1e11004e0198f030a9600d40138039003e39fc07380530392390401f854d011a1bf43db80511e1a004c3e685490976136404e8f0680a7009c01c801f1cfe039c0198f03001e15249de84bb00a61f1404e8f0709b23c34256943d00a1014e0138039003e39fc07380331e0600d42a6854b0f72014478684d91e0e01147888701010e06ac71140399e2a00e402b8e95004e386c29c8f0d1e36055427381328073015c01c8e9500663c0c013854b0a92151c25d81291e2a14ec29c8f091e1a014c78383f305ca1f143dc83c1086a017e44e8ed080af00e402f80571cfd017e74a8039001e060c0798e4080af074477f40399d2a045c01c8f0d0a723c5201cc0271c3600e48dc403380663b4201cc4e71e3500ce0198f11089e043a019c057006600e425d8e951e123c3429e840101963c3407e8e948073017c720803f004e053c72a803100ae3a5478480331e1a14f420080cb00723bbc007945b001e3d2c38b8f17048608fc757917d1d7d017e02f8e230122254c77f405f804e053c02b8f090066029402f8e41013604dc0db409b829e073a02fce95004e053c72a8f0d0a7a0632019c0571d2a00e47778f09004e386c0aa841100663c5c12c92a50372390406b8e2300be1174099405f8a9612ec26c8f071f2e1cccaae403382aa032c013800f0a9a152c123840300663abc128808116ae035c7208e23007e00bca2c8085017a1bf407181328067091c0138033017a22ac0a78e7f1caa1cf4061405780723bbc013805f1e1a104416f80af019a3c5c1b782511d5e015c0e5935a80af00cc2a4854700ae02f4afd87ca80bf036c0a880391dde3c24007840101363e940408ebf0476096412880431e2e3abc02f8033101620240318715018a388c76d8e408137152c20984071e2e3c1c02f882f0f86450c78a40399e12009c70d854b0a92054c12b80d505ee00e49408f1708223c1c0988e95003e39fc25c809b03923902098c25700720fc4013854d0a9615242a381311caa053c25d91c507b60b1c17387c51d5e1d84122820c82633c24065804504ae00e41f8800f0a96152401881311c460f643e18707048a04e6a088eae826303fc7868f090a7a0784052818d1c82073c0f08153004e45b40db40d59e12036c06880d71d2a39047118085001e0c9c78a4027804e0c5477f40a387b23c1a02ec59b1e2d009e02e8ebf004e3c3417e854d0a923bbc11f82270ed61ee40518e5501aa3c0c028c3fd00a10356777805d1d7e08fc17e854d0a92089c3b58761014639540618eaf271e009c78687711016017c8338f16818715342a382cb0419028e0138f0d1dde0bf42a6854900ba3afc11f82270ee2202c02f8f171c36030c78191c50c9a19ec05140c385fa15342a4805d1d7e089c3b48043004e3c34007803507fa1c1c78881a703623a540638e2280bf15242a38247080a166a028c54b0a8e12b41e1402780a2009c0618ebf06323bbc9c7805f048e090c31b8f171d5e46fc0f9917d0ac616843b240c3804e08fc1208eef01071a9c78b402780a23954018815505fa003c2a6854900ba3afc02182270ed2020c74a80d5004e3904061870707e21412013c0d501060bf42a6854900ba3afc11387690ed6010c0288e550062152ca9a8e7f01ce1c040438e23004e03ce0ea8efe804f54d474a8e55006205540078131004e06eca068f031e023c2406583fb0e0d035617e854d0a92017475f82270ee21f342a580d481070bf42a6854900ba3afc11387710f9a152c04180d5897613641ef8f0681070bf42a6854900ba3afc113876b0086014472a80310a964dcc73f80e70e02020c04694671c81033612580ae817b13647838045001e015c1fc956e8127032c7848ed104960bd202fce1b047e091c1218ebf1e2e3abc19183290639015e2a585490976136478383f907b50146028805701d63a52028c0511dde055470d823b047e091c1218ebf1e2e3abc19491c50832174c04084d52311015e8e282fd0a9a152402b8769044e3afc02ec3251dfd015e028864d02aa003c3aa8ed104a20bd478480559e2a0056065801480a30c5418c93e52389003e2a6854900ba003c74a8143029204f472a8eef1cd6014417e8319238a3afc3af80f280a3003c74a813d1cd6050c72a81491dde052c78681391c36024a007c0bd001e007c735813b031e395200fc1c30199003e05e805700be152c73f801f1dde05340a2813f1e1a3954735936d029e072425d84d91c82003c783401f9cfe03ac72a813b1cd6051c78680e700aa014402e854d0a960a7471180d505a620bc3b486fd011a39040e4824d003e3afa169c6a71e2e017c02e85490a8e166a14ece7f01d6) (ReplayFast.packedGroup 6 0x5442051c5ff10f221f440e87b12c8e57d48c540a185da0124111409d8a3605e204dd7310729025e61e804912dd024e37c8c728123496c3734053903a472442c962b0dba031402940638332018a03bc077207902361f48ada810f0e140008b84810b3394040ca8f01020264674408180360e140408c9705da32a4041c5f706cd006e00d80851851006e65b801b19ce194404188631131006e27f8ca9070a336424085ff0106006a040c5ff19b20204673808310825afc4778ca8810b339c1c2916510c6020e89e85ff2e0648448f38ce30cd6330c0958ccf0a5e3362040c081192e020c667818122ce330c65b878519c9020e2978471196d02060428ca901060202042ca8f2c7200f46674081951e49e4431913d2456020466783e522ae14bc2498cc3248200c467140838ca232da040c17724f2218c89e9167198614c49c88bba80eb05d408b40738df24c1a036cdf700023842033c20507a5018e0cd95d280c302246c0405f8b223db202ec69d05ee0cc202cc65f061e4e3a02bc6bb159d015604c806680a319e4231403f8d0e1e6a01dc553125100e604c806c806b00a41f040338bd20382018c02b2961009e9ca920f049e0fb401584e3064a182c23e82310d06457403a9512803f19c43c840178d7203ba00ad0f121de43b47ee90eb21d2051c10e83a309bd004eaa1936d074a4712007c0151e0e004c735800f1caa152c2a48f15098e0f7c3e6874b1091005600f8f03004e0052007c01f1e060054207803502b6003c711845101b254fc040400f801e007c7818015002e3c5c1fc8f07004f1c847884017804e00d2007c00f0ed23b4401a815b003e3c0c00a840f002639ac2a4801701be0bd47d282510065003e01c80350062004c7358041001e15242a3882f0e0e031c74a8ed105be017201cc03502b6005411d82f51da100d600a801f1e06004c7358f0d00e63c443908f0707ee00d40d387cd1d2a1d2c2148056802b0054018c031005e00fc72a40159e12017c74a80cb00763c3400f8f03002639ac007854b1e2a14ec00a8e5503ce1d543ab875b0f861d843e4831700a23c1a00ac039002901461d49569086a1d7424380611e2e504c3538058802b39fc00a80871c46015439b874f00be3a540098e6b1e12007c781803b0b7218743148f1108b206c4ab48e551e0e025c02884b1098e1f8491591850a16583c0b6405580be3a54784800f0eae015200ac05f1d2a004c73580e9008215342a587010e0a1d5c3a1875301ea017c74a80131cd603a4784800f0b7218a42dd801502d205ac8ea92530a15017e00f8f0300763c342088f09002639ac020800f0a9a152c0af80631cfe03a40418e23005e032404387010dfa1c7c02f8e41019e020411d871307ea55843ef8f0680bf004c73580e900bd020e0d58f1080c7007c781803b1e1a104403184bb0995018e0098e6b003e3c0c0c78e551e1206540288f07128655a42fa81912b3901462a58549014100ee0288e951e1200ec72a80131cd6018c07482a480c73c240288e95007639540398063031e0b2473f4073802639ac2618f1480c7004c73580410a9a152c03987430e0200bc153405f818a004c735804100a500ee01d8f1480a715342a5863c8077004c01d8e6a80a33c2429e80cb0802007c78180131cd6003c0f387550f8600d47839569086a1d7201ac54b0a9213141ed401f8a96151c00f80351e1a0ff402883c11caa014c00f80351e1a014472a8f11034e3a540098e6b033639fc0748549014e3c1c2378e411e2a130c9f140599dde030c7574035806a3c2400f854b0a8e016421a83c107fe3c5c3ed8ed080b300d402f8f08806b007c01a80131cd60104007854b0a92151c1fd83c1087a3c4471180591dde06ac74a80cb1e361a8478b824701f101662a58547003e0fec1e0843d1c463c4402c81ab1d29016604180cb0a96151c00f83fb078210f47118035002639ac020800f0a9203e412281391da1015e0cd8e7e80a73c2421e803f9c4606c478840278d423c6a00fc7bf0f6e1f043b7872b0e7e007c1f8806107fa0fec1ff8f0d1e123c5c01f8e5500a6034c06c8026807f1d0401f4053802639ac2a6854902b60b747f18eef2eae3afa01fc0131cd6541c48783390d4e3bba013ce232aa6390200fc01f1d2a1edc3a080131cd6009c78680571caa056c02980cb012600fc7688f091d7e39fc00b810b1ddd014e76880131cd6010400787c1006a018c11d80271e1a015c72a815b0f6e1f0c2a5854905ea3c240298e4101a23a340514053804e3c3402b8e5502b61eec39187b70f8600d402c8f0700a6035c74d8e2280b3152c2a483d880af00d43e0801f1d2a009c78687b70e821f0c0098e6b0082003c2a6854b0a92039437e805900c6015c7208ed1010a388c06b808d1dde078c20580a2811b004c735950705fa090c11f8eaf237a3afa02cc01f1d2a1f0439f87bf0ece004c7358059018e032c7688e231e12005c4878eef058e3c4406184550d2e3aba02bc0131cd6212425d950705fa1cfc020800f00c63b4477f94fd1cfe25b4163833b03f23bba013c01f1d2a1f0439f80131cd6009c72a80e5095a041a01fc0c7032e388a013c7b7003e3a540138e7f0073066c78840278e82004c73582f11e29007e3db8035004e00e478684ad003e395201cc03901b63b4201cc0391e12057c3df876f007e)) (q (ReplayFast.packedGroup 6 0xe6c24084850f5e207400885992315023e0b086e10df61b5c14a81e10dc25c0c30c90ab001a0e4c8aa8584810719dc13085ff2a524fdc420839b2c8e021414b406382c21b8437d86d50dae006c438808302360bb4031408382c21b84b96406380360734a6f82eb07023a62021c02f011e010c0da801b02c221c436b86d51aee0bacb974043803600bc04780430cd619b4313826110e206d404187a306b2018a041c0430cce179404140438bfe479c0e3887900861de413d85e50bfe479c7b68cbf10ae21e42cc859702921de440e89dd1416591a055d20f04124e52047c1610dc2006c438802f05da1adc2ff8547007621e490c91e90cd61bec031c37f023632544a28d18807709843bc89bd13b900be00d826110e2151c2f285ff036a196c017918b0b1e00ec031808f01560bb49ca8e3702365474a278c7710f20ad446584891bc502ae00d802f0076018c8c5858f272a023c32d801b10e24cf46bb408f8dc2006c017803b00c619e48c585990b1e17fcb23865b10e25afc047887910ea21f43bc91c922be1ec4a8b95f9037a4cf4055811b1d3202ce14c961d050902aeb12918a811f121432d88710bfe4864b81852f0a7600443d7839d066e4cf468e802b1955004613085ff0d6e4724b3b88250776023c059872f0e5a1db4008842280c7196c031809b018a02ac43e40c58bfe486443391e88157462c2c7870f104a087c49c40638cb621c42a385e50bfe09cc662887910ee21d443e81c722961f543bc87e322be1ec402180ef2a2e06f40ff811b013631dc15a807105e60cdc1ce81e1267a146c03182231bc60674197409b8bfe5afc070403b803600bc8c585970b3217fcb23826110e21adc17e803b013621e40558779239259dc41283bb018a023c077820312bd03be32d820f01c34cf4111409b84c217fc8f497030c4e026c0ee40ab8bfe591c23f918b0b1e196c35e826110e221e443a887d0ef247248af87b12a2e0eecafc80b1037a046c15d82330526153c1bb82ff02c605c4b038c77118631ba01dc02f2316163c9ca803a81370d7c17693f7089a3b541cd403b8cf600bc8c5858f00360a54130803b010a47a4313866b1272182c82e91df270e07c43d18359186d02162f288790107182c36d403b8cf600bc8c5858f0cb61af42f285a3057600ec43c91c90db620942e085d1043e1b7c1bb82370a2e047c9d3403b805e462c2c786e100360a54b8189392c2208b482e8281045e4e1c0f88b7f0572062c2168238805f1b8432d801b10e217942ff8845108621044068775227a1df4a94951723d25c0c412861b0cd6087c01781dd128a1a142c7855f03fe4e1c5bf851b186d00be420877d104a087c89e91e90cd6186c2ff92190036210c3ba95172a52211440681610bca00bc420913d23d2199c2ff92190036210c3ba95172a5221c43708273023630ac0eb81af013500be49c920f0b1e1a8c6128c910abe0ad44a7401b836a002600485e50bfe006c132835f039a54a417693f7292a0e6c1cb88410116031c0a496470cb600bc99e80ab13662e1a00dc01b001200ec041851b245a0dac17f868f15b1020e01d85ff1a625afc5518841103a44f46948d1b2cea349c20e83028077006c004865b267a088c67f82331569006e00485ff010a513c43c8875103a1ffcb23803b0cb6006a01dc03b0bfe1204698832f0a3637844b8958f1b8a058c142403b8cb61b8499e822319fe35d40e0803b0cf20ad41678d6a8037513c43c881d2a3a00242ff8c752d7e4cf462740098bfe03bc004801b010a5474b4b8c7f06fe30f200dc009036a0dfc17e80e10bca1b840b086d70daa1b4c04b801b01e6260c4c3802d0106346c3358d290a62215c7b68cbf038e013443c887706860d040f2848301f214f48e487ed0e0e15dc1dd83c5099d020e041837f0012058436b86d30dc2025c079802d0daa006c2ff96751a4e14bc9c8927510f20cdc40e91ab0b8d03ce0e6948d0142163c19b85c6803734c417682eb1ae900261c08009003603d4a2740098cbe03bc07085ff0dc203cc07b8d3d039a4fdc2c78009072d03ce079823301ef03bc2ff80f523ce19ac1c08dd081eb21f43d8887522be21e440e877901de0e041bd8a1f037a34f2079c0ef01062bba077c6c50369002619b800881c30984132802d04c2097c1bd8ba92a3a0214ab58a6881071b841bf83851546020c07040e981d223bc69f40e9814a455457840a582c21b5cb7d80d92df61794052847f01d1029613285e525ba029413e8773230a213c60840e98516304206cc0eb0792037c13282a30d761b5c32d82c7052a2fc46028bc301d2196424b85490bfa29c417c871d084a19bc06c805d17f903ae132884f0c0201f2074cc05178603ec86a40e58dae1de447c956c81c717f418d81f481c32ad41768af081bf0ce4a4640dd81322b12068c5f301a255a42d040db884a0f2432d933d0a52036402ec67b025a003414a93c70c3207a40f5805d017e171a06cc67b0be6196c35e8fc72c5a06fc37b82bd29ae049206bc20b0ef2224401640d58c0619a4900817881a71a8c8f140d18b3e162ca6b91e2819f4a748b0881a808f16448ac8817008d03360bc8d14819705d472440c9ac8a00b2061c2231a0d02f624c86b9227a52dc658968f195902d65628a9b05da291a057c28f1809029e1328e8f239e09f413c95530ec6) (q (ReplayFast.packedGroup 6 0x21d43ff865b0a6212ec0428b17187212649228223267a00d46204041803a0064335853109761b9c43a87ff22be038424c9245044614a427f809700824a749588afe808301042ff86071755025e3708385012e31f2020c66b0a621b9c43a915f0ffe12649f886b710ee21e440e80f110a603cc1ae80f52cd6107c0b382af056203bc3f6887d0f620e64020924510f61c343bc928d01ee06f433181010e021edc3e28743022a48dc26884f110fe08641ec40f7883e1264020894b164a040438085430e8609e408a8207044248da07ace212d762c92079c5bd061903c6310833f25462bfa077c66b0a621b9c43a915f0ffe21dc3f687e3107616f42da93771349038600f866b0a621b9c43b87e3097602146f48c7109fe088c06bd2f70679007e33585310dce21f43d8887522be21dc3f68879103a1de425d8085067a13bc24a84d7099a088c0de84ff163d007600c866b0a621adc042801d003e0a8ca5286e710ea457ca3083851d66126419e401f8032007400f8085067a03562988499248a2014235401f803212ec111806311de02342ad80190a6219ac24c801f00824cc440c86b72846554441f88770b5e107c21089b50f323aca046c385001234ea00fc7eb0fda1ffc43b883b0b6a508a00ec66b0a6212ec27784950cb2286400f82230bee14a4031801d266211fc3f0970b076a48ea031c5290bee021447786df168234ac01ac01100c5007e24a84ef0cd614c426b801f0cb24c2c8c69201003a4cc41c2843b087a16dc274401f810a2e0c3258de880330cbc00c96fb003e01fc25d80d5011a088c2fb803481ab12ec04280d507ae035c5be8de500222ffa06bd113140a200c5c5863b1bf1035604288ef143234c46928b431a6a5a3c06b887880ff02146f380011bf9007eb7d8019065e196c25d85f302c200bc01a801f267a23bcacf807f1c0e2e3c0618d3880ff0cbc25d80850d7a28646928b431a6a0114b4785e50bfe19ec03d8879103a084c99382151bbe0cd201ac4bb18f60234111852911de01fa00fc32f0be6196c25d808507ae5a1c04d867d006a03540708d3908c2007a070c085140a03842d18d2481ab02147038de51a6a37fc31f80d4803f03847018c0b003e3382070c085140a2332046c08518f231b45028c7a806b196425d80852d2a1aec1518a19171e380c13285490cde1c7470385e50069015e03f8c7a808b34e461d8d352a3a3252017c0850c8e1a249774019adf600bc5c780851bce011425d84ff07ae0e041979695003234e4132800f00ae37f432a83e32b8a03fc9cd8ce080af2e3c0428de709fe0f5c00c8d390702003c132841d2d0600d43d1929d19c24e1c0ff891f0ee6015c6054035971e1de440e891f011a5bfa00ccb8f09fe0f5c0428de72d060cbc00c91311006207401a8dfd011a4bbcab480e11c06182c80d40e18456302a046c58f0b3e023430940d38702463c46880d3075d00d689888030faa0ef42e68d4480330ad427f83d7010a379c20e86b9171e0e0432d86bd15965cc40659649181617441388ce12e725a9470186770032561c01a82e9095100be02284bb09fe0f5c1c0832f010a19ac5028b7d05da349415a80e115965cc4065964917fe17446669739005e071cac382251bc5038625d84ff07ae0cbc0228a05010a2df41768d25056a17fc33583810dc621e48e4807506ee51742e880f117fe3334b9c802f2bce561c6f14045897613fc1eb832f010a379470385330cd6381c04296591bc90106022804109a1016635e8059071d031e0fd8b06818b545c01640c381d6302a05ad5571c21026e33b80d080ff30ec59082eb18f101ee33d807f00f6169c1a586af0b8e1412045c6f90cea1bca042c5270116026c8aa851b010a29cc04d915522d2045c28d84ff01862a6c5538aab09ae2a7204dd1550a3645a404d808b018a045c27f8a5314ae291421984d70169031604d9155010a28fa04dc08b22aa45a4042809b01422a0c27f88d1018a045c35d8ac9152e2bc456a8abd092a13bc15486732b75026e042916922aa026a062c38107a1026e53f8afb235e23441c080cf07a22a4a042c08522aa146c293916901162a9c57d91af15a216cc529408f97160b5c6fc408d8bfa380a042c0850a4e45a48aa851b011e02340508117149228f429881fa811f149c045408d852a0e4c84a8a57291a037c2f2946104ca0cdc1a187a3230a1de48e487ab123e09f41cd81ff018e39ecaa181991ff6407420683bb14e1022e37c8782810b146c8aa80850a360a5400386f9155502160168601052a0b1c3708393000e290c0089095046a3f9c43c93ba81070484936405f86fe17fc28d805f04c200bc2f98661267a020c0428879239220741dd918b2c8e02c42c7847f08ea55a41df40858dc2484469488a319a20ab45194083a67a146c370922d01064844b8188a30119020e15d85ff10f221d440e87ff2d7e026c558852f068d017e2ff805f00121984042933d010629ac9088879103a5afc52f405f8bca196c042933d010629ac334805e810b146c99e8083010a21e440e918b2c4a026a042d7030a5e2992041c51b2c922edc5d988a702f1018e00d837f005a010e2f285ff04ca0d7c0e682ed27ee52549bb94df011616641cb87270735004600d86e102c200bc02186fb00c60dfc041867710e217942ff808524325c0c297808f13d2) (ReplayFast.packedGroup 6 0x489c7b688790b1e47249ca8c51144e2e92030c11d02c60cb2027c67918a602a46c5402f803209bc00b8c4d00ea0a1200bc01904de005c0178d792df635eca8e8ca7008308cc08b402f802e00641378659092e5bec01784e100be2ae41198cac805f19e416386b9157a018411980d119622f9417d8d86802f00641378017005e01041518659092e013c6c1808d2df6362a046c52f08ad013e13285e529be5bec0b0804f03fe548413c404f81be0b1c02780092dce0732027c65b00c22af465885f323c615cc09686a12ad2138a020c02f002e196424b86b91aee01046ba8d79009e07fc8f1858f039a01aeb7d8d7a809f5a0c2a4826505464af413c83370eee048c42986691af5010601780170aae59fc8178d78805f005c163802f2df6026c6c080091af900be14794df17c1005e163801904de005c08d809b1a0633fcb7d8001003b0044016401799fa19641638497003a5bec67f8d070cd214bc00b86031a064cc447485e51082184c54c858f025a0144977401da1c6340a00cc04f058e006400e8041010a5bec017808d016a384403583cc816b006400e8041011a4bac401881d2df6191421a804f016a2e7c5ba962b162502d602092eb10061de4a8b80d31835023600c801d009e5bec01782c70082018432d8019003a013cb7d802f058e0104477933d011a00040748384811b2e7c05a8d48805f0b1c02084990d7212ec3308161017a23bc99e8fe7005e03741da8db91a92385432c970b0546023206ec4bb058e021401783b501ba033406c8b6c81bb1964b8587e50fc248ac8c2883b0b7a16d417c8103169902f606e81610cc217cc1638041097602141c880eb1a0e0dfc0bc800f2d0e00bc32c867d076a1184b8580bd0fc103ae163804109321ae425d82a301d6003c0e0809b005e19646c383b50cde1ed4b8540eb96be03ac5f240dd80824bac40088030c8a107421a85f3058e126429686b90976021435e80cf01ba13bc32c918d012e4ec41da8cf30cf61bda06ec041083a191497588031b72033e3bc87d5058e1204308843f0b6e17ec2fe83b5161a2e6c18f962c811b572c3f0407380023202027c019003a01cc046804f02c21be419980ce80d713bc296806a809f12ec06e8381009e006400e80410a5a428206ec019011a13bc1c09628819f010427784990a5a12ec29f8813102220743ff924510762d7c1c885b52c8d023600c801d008201cc0e080cf25d6201c925808502f20374276808d1536291c56486f927124a74544408d80320074020807303824bac403924b010a0234077929d01320332077d6fb16d9023600c801d00e6033c06e84ed01e202345b680ef165903c60428179019a323c077c6f92711023600c801d008201cc0e080cf07024bac4018779011a1be413280ee819f033c62f40dd80820704975922b101e010404281c102f24bac40188070ef2492c06e8c5f1a2a2db41c0826523aa03be65e8db901c30c7c9c340dd8a5a14fc24080dc819f026453a40738a52038498784ff003a12ec0398fe7190a00bc62f83b50a520384987801909de007402088e309fe31145938265019e0c0424c852d0cde17f417c87a30fca1fbc94e8e6900dd038627f801d01c201cc64040e1803213fc00e804100e6000206bc81d112e1572067c4ff003a01cc6444041810a010406784ff015e01cc63940af810a23bc98386f9170a37b40578d2e81ab12041ee40d38ef2207496a85b72d7d033e0b08041010a1be46fb8b851ae637b4240833d25ee4c7c3f285b501432074b23408d87024e92020c041011a024c0b086f9010a35cc1368df6812719842ab8085267a495c37c8b85014a37da046c661010a023427f809324ad023625d804102c2021435e86f91bee2e146b98c7304ca0e040258cd727364e1c2e5810d03fe19f448f92ef0ef6163c4268ae4809709948ea87110f4607fc40e91e30b1e2b92020c01f09760214020817909de02141bf918f0df235cc6fb8481170a17c433085f3180a1804b15884110961df4386853f159659248ee89a71729010604296fb1a5d007e33080850a52495c47186f91a5d007600c8085003a1984020801f011a012c294933d24ae238c5a080d31a55012e0468085067a12ec11184d7092a1b8435b809b012e31c456e8d2b00961964b2488772762334a046c661097602340508529267a495c471802f076a033c6888b3d01a717fc6948879046a00b2067c4990cd614c432c93310fc25c2a050c6e10976088c20e817d2aa2180c04bc09b0f3d023625d808d0136088c025918125d5023633088ef267a495c6208b170bfe34a443c81572aa1007e02080190cd614c425d86e710ea1ffc00f8499248a088c0468a1901dd0236294866b0a621b9c43a915f097602342b794611609023658d80a118b9007e042833d003201040428a19003e31c2020c01d003212ec27f8223010a010419e97151d8d010625d84ff044619ac29884ef09ae0354370808517062b740208d2b056a5924b9880d318024ba466985d1038e561c112879e80830e040428b8304ca1b9c067887710ea334c3f1915f069219ec1ac86210755007600c801d097623bc11180850082135c0bc4041897623bc111866b0a620214373887710ea1f8c3ff92eb01ae37a200ec01d003219ac02080c90976021443b88750fc61ffc04b84ff0446023497580d6812f)))) (q (q (ReplayFast.packedGroup 6 0x1c00b8019010a00bc023826f1ade329433c951d0166312a023c019000e005c0178085008e36f46f28ccd0cf254740598c6c808f00640038017005e02140238dc119a619e456e835b18e20b6460040478bfe5afc420913d289e017a017c0851b8600bc6fb4033808e37cc9ca858f2b1a16d445b402f810a379c6b984810be2335c602962b10821df451380ab1be5005e0038019010a005cb248ae105fa02140178d6900be35ba017c6b7052a02141bf82bb0cf6196c0198dbd1bca2ffc1b185ff04c2004401788e30136067c6f18f6f0a9217649084033ac92021417e805f15b9005e33d865b010a0162003c085000e00cc32d867b002e01661c386f90116110412d40178066001c33d865b00b20aec00b801900d6372c703837f06c6302c0b182610c02003c0c9406b8cf6196c15d801906fe592457d841d09022b545388a2b02390166019800700ea592408b4033802e00cc45396fb00b200040198007002e125c33d806b1a7e03446a4807704c200b2035c0072df601640198017003209940358001010a023404d806d00e610dc608408d8002125c042807715f601b40b0812d00a2019a03bc5f1083a1ae40718c8501f6383428580cf100501ae33d80010be2107435c8dd301a237740718dd880b300ccb7d80170be2006445380591a460e040078ddd06162ff202cc017000e00cc45396fb0be2107424b838100b2099403580fb0a16200c3bc9581270d01ae046806115f5016600380170066229cb7d8059011a352202cc8a71336265c07d802d04d23522019c019002e001cb7d803300b201ac61d80771a6238e4411877b018901de00b80072df60064019805900d625fc4be8d390cf6034469a80718236028c908406b80c2045a02cc117025a01641c083a1016e17cc02885a080b304b402c805100ce01fc1768c7906e237e2033c67b0be6580cb1692ef03ee07cc351833080b304b433d865b010a01642f9930f2a46463c2b586ad035a0aac05f405980fe0bb40478c78806701ac6e54007802e016400385f1114e00cc03880770cf2107435c809519e6019c70a4095811a33bc57b835b0236099494e804b0f46183c706408d890217c420e86b90bfa038c30a825f04ca098442187ff2b1e058c016837d26d501de2f8841d0d7200646ec8ddd01c62b5412f82652e62348a038c0070df20dd4b3e403380ee001c04682b506fa19dc00b8059114e197c04a811101020a6c0b1958f10021f8c04b8033096e07fc07f8070812f5cc45784095856a0df41aa8019010a27b44f58ddd15aa5cc4065825f0ba22ff4b9c860104d2561c1f58dbe811b005c02c88a7003201dc0468d2319963774132929d0f46012c3078dd2811b005c02c800700ee17c4453865f083a02040468d3f1c220e04240800f240a3042046c08d1a9233cc94e939504c61e8a046c41d0902589445b40818be61aa203bc6f9266d001e02c800700eb229c00b4007802e016400385f1083a1ae404296fb19e601b404b8067ad4a306a003c059002e120400396fb000201cc040833901be34fc1bf8295210e1ea484d400780ce17cc37c8b5d000e3b04896930101d9019e02c80170be2107435c80671862026c64296a5175d019e33085f30be2107424b86b90136033c3c587af0fca200c922806719de038c1308bc280cf196419c82d1073e07fc29c92610ae5016600b85f1083a125c35c80190cb60164b7d80670cf201d403b8659011a01fc67085f301a20a847038e030a9217f49d886710b7e4d643e981ff272e09d2046c01700b25bec00c80670cf201d42f8841d0d7202346fc8cdd180e0344b528dfe811b016400b96fb0032019c33c807500ee1964004881f2a3a03444ad80a32422336a03bc5f1083a1ae46138c7501a231dcb528ba680eb155c000807518f200445d340758caa38e410588230ef61e3ca8b82d11771019e6e58cc118c654746e340598702005c00c96fb00b2019c03a8679050a58740eb40759982371ca2785ff10f2045c8e4881d2e62591c5fa847f0b29019e00c806700d734641768dc680cf125c033806b05da17fc004958d0b1e1644611406b9bf234d466e85470caa3ee2033c0671a6a0d841568dfe80cf0bb42ff897d12fe3254051921880b30e042f8841d0d72381c6e58ce100b234e4132929d001e1e8c419860f0bfa37f41568e0280b319e4703828502c6563c40187d5005e37f41db860f077a09d2017c5f30309005e00b802f00b2313467e83811af2019c653929d249621f4a27806a80cf09949c3834903fe048c48f8d7b0ee617fc3724059805e005c24b96fb00b214bc0338c3304ca5cf4188850b0ef247242d785b523d62e92033d6fb00b200bc1c08067114621d48af807515324a745434075a70e07fc297849708d6228c40288790a161de42de891f1571019e00c826f07021af403383a5069204b425083a1016e17cc44995a70b41019eb7d80590a5e00bc032c295071e42b2030c12d128a02da02cc02f002e341c62b805900c20e0414a84ed2142056429c81a711024e6c6584059803209bc00b8c571b1600bc1c093a50cf21af414a909d0a021a8401590a31b0e16446c091e325de019c99c909505c20162030c3812ba5013e03280770a720252017c37f003209bc00b802f2df6013c0308c572c360a12030c5e50cf2196c24b852f0152018415d8c210cda) (ReplayFast.packedGroup 6 0x2d84004837f018e2cfa004c65b010a00040068b9300322dc45b78007267a2ddc004822280230214000800d172600645b88b6f000e13fc1118b7700122d82006c001010a00445c1800700020214008800d0036005c5a0401b8bfe02145be88ef2c922d4c1dc8b2e802f00040428017163e0004042801b289e484459789451701006e000808510ea457c4278b08802f021427f8b530036005c43c401b810a513c0308b2e802f02145be85ff103a5afa008c00d0cf2001c000801111ca23841978497002e13fc1ad8b5516862e2c20e85e300c22cc4a27887910ea1ffc288816702ca014c585401797160cbc5908659092e005c1198b43054618bc33489451711005ea8e8b308023001c008852f0002005c00d88ef167a2c6c15182291609006e0e0800116d2000415b4017800e004400084ff03820adc5b44011801a001c0008011002e08cc24b852f08d6229c451880510ea142c8af85bd00362cec4768b18803714a49174017892e14bc000801708d6228c40288750a16457c2de88ed23aa2c5200bc001114e005c4778b2909c22c5a00bcb2b09c22c62008c007001a19e400880610a5e0192008c37d015100360008a470002021452580070002045c00688a71489003616684ff11de28fc52181fb147900260be91d10709001e0008a57000202145c2801916f62db424b865b000e13b4006933d16be2dd45cf841d00562e6c2fe8439070a0a4430886a50d421f9497783b500a212c4037812d052a196407f9095164e25341c74007800200645bd8007025a00241c0960705660d249c383a10b3e020a004c001171e00645bd8007025a196c042808702c2019c0288529267a0f2402e40078002001c2948b5f167200645bd86790cb62db40428b85171e2e7c004835b169a00445cd808116260e14300826b07d500460008b3900322dec33c8b6d000e14a4004835b169a2e7c32d80bb162500265af8645173e02145c2841d171e125c35c8087164e034432c82a1019e2e6c2a486710e39001e000801916f619e40428b85052a42ac1c7837f11de0d6c044828c8003000400396fb002200241c084ff065e021419e81c1001e36e42f883e68023006400080072df6002413286bb010a1b146ca832f0182317c330867902c236e42f2801101b24cf2008c085067a0cbc0e080d1083a038c6da4009810a0332003c0010012001c0088017010a0cf41e7946118b9005e04281791a210046000800909fe35542f88085067a10740bc8d1104aa2fb2004c001000e17fc042800909fe0cf40e0841d0902028418140098022002404e8c348013005c0218008802f09942ff9529039a1dcc2c78046802317fc00882652a520734a6f87730b1e011c00d4011813a021419e801d02fa07042948085067a14bc98780110601001e19780018cb6001c99e88ef0032007c01a852909fe00040178049002e346400686f9008a04b44bf81fd09c60fb40384017800213fc47785290cb64cf402480332a3a02140258d1700c6324c00683c9002d012e2978011805a17fc130801106a64e42019c085187609dc61c402f8032001c00f8035000223bc27f85290df217dc025804d04ca4fc40198057005e337432c85f8806702140198c71242e30b2019c085084e00cc6e0404d810a34d46958c4109c2326a025c007006a006400f800111de0214025804d00b234d46958d3b0a5e00b4a8b966527210166a30924b10fa0164a30924b10fa021414786071bf21ba46f44059810a30044518c06809b012c00384ff006a006400f80010cb64cf44778529086a021463c8c69188231c44a580f5001a04b413284970a5e230c23588a32e7a0c440b2870d10ea142c3bc91c922be16d42a183590c4e44a48098bab012213d402d82888097001c27f80350032007c00088ef0a521be40428557009a012c63c8c7108d6125c29788050622142c3bc91c90b5e16d40538baa809b021469a82771a55012e3d383b28003196c99e88ef09fe14a437c80850002381c6a4806d1bba0f24026804b19e5013606f8c888097003432d801780f60a5416d86188003196c99e88ef09fe1be404280171b96370c6918c6b0002029200bc4ff0df2196c99e88ef002e01fc69c80c318f5005e27f86f9010a005c37c84ff0cb64cf40258001092e1ae42f288ef010a3f9c06d804d0cb2029464f811b0a9217f433893b126b221144a3404d988a30c46428265253a17f403e404b800203a40394035a60e001a00fc007260e001c00f8116805f17dc0428de51bce0bac692401f91de13fc29486f9010a007c017801798e6005c057402f8bee021454f82eb15b9007e32d933d11de13fc29486f9003e00bc53f8427154d00be29784970bee0bac01a85e51fce046c3349241009a21e443a847f03a6039200fc65b267a23bc27f808500022a0c55580a515f5005e049801e800f005c0038019010a00bc6e08d2b15ba00ce04282651802021448c8df70c0e4ddc6698061128a31c47d78dee805f001c00b802f0032016404280331a2e246469785ff2d7e210489e8719128a4eea019c007002e00bc00c80592df60bb424085e50cb602146e180331bda17cc0258cd701aa09944218775123e07fc5708573025a014202cc08504de33ec48c82651ae617fc0e695290086163c3b98d6b008f0c7c8f1402f810a35a46928de505da5bec6f34017adf6)) (q (ReplayFast.packedGroup 6 0xcc4a6c85670b061f6c50385250c310196029855300cd017633a805c807b57cc0284013802601244098803009614fc27780552cc6013424b93810a16058c2de841b2abe58dc013828500c9004e01e843500260134029826b10060064300804b092e142c2d7962b108621043ba877d278a027c0174067909e011201ec013009a014c13580190c02042401a401390261e8c29f84ed06aa014c35f804b09de015424f8e592966004c427967b008a55a432f821b0fe100463708011007a1ef4431913d00d6019c03683e904024d0a036d39114c9019e033811680d7045c01e87bd10c644f403580678a5e019a035ca8b289e2b7201ed6630023045c00888750e1201bc9c68a9b007a0cf42a98a231511004608b807100da01ac37088a3002101ae08b86e107d201aa038d21100e24e344319185093e459c018816302360b8c9d48a910aa629f2038c12b158501be384938d153623f453a406d80da0cf456d9213271901b62978025007a21d498b406b80ce2a7c02d8a6480cf00941b6406580a601140238a7b00a10186568852d15b9005e52380651492018c52b8061002e019c52289cf022d005e0328a4900c6295c030865127061b24431922b10da1c3443487e3070a151c24c8889110a1ad408b883b0a5a492489c93bf2e165374034841f084207941fd806b147e52dc00b806d2c6e290a036c06314ae01840328a490ca24e0c3648863110a2224915811710d21f8c9df94dd0a5a21b438680691076107c210924903ca5c2c89c83fb00d628fc2de918511d901ae07380ff058e041400a87350e765b3c37e91c1002e07bc11d821718cd019e0318a5700c219440328a490bea294c011969d10d221b43f1870d022e14b489c93bf2e1611fc07f83b502de2d12032c0650bc2294a032c11714a6018c52b86cd10d62074415860d00ca005c0338a51272a163cac48a3c80cf294c2fe8a3d2c5605ccb5f847f07aa0fbc522406580c6295c4448885298e28f446a8a4280c71b84003406180c2026452980631486222444288d51479018e0148a3f0ca619d435f860d085a54b4a6382c106ca005c2ee86c906724ab2014c1810051018604c8a4a80bf0e34aaf403b8c0200ea02dc6071f962174431861b0d9500ce13285ef11961e8c43592a30c424bea012c7ff0e12119a010ca9300322b14af78ad0803f340c0e0801f1a0e00cc010826f0f0a33f2010ca9919fa00cc3288021191a007c6838945023619a4012914f19f500860108cff003e341c019805b141a21d202dd21b005900962978f1c8043008459d860b2b0e087c00f8d070cda071c0164021803e341c08d86031676007c68380330cda58fc32881c0803f026454c401581ce4accaee400b802a002c0108029003d005600580150d321a341a486c1004209742a88523004a00a61bd82b8804b076404c838e804305dc0c0800b003f010c1a4838d0d1a54b200ac00b003e0054010834f1a1e42aa010c01f002a002c02d834905860e3200ac6990d1a002c1a8834f28be154401486c1004205ec012834900b61a943518517034e07b4378920b00f206b41e5945d232a0c1c1c68014803f016c00583510692099c16288b9035a065415c838d0d82002c1a883490d3204d4283801e80bb0e34a96405b8132010a005c00b0036254402140598d6a4dba000c0012049015e0008c6480ab00045694053800229ba028c001152901360008ade80970004563404980022aa2023c00115e901160008a80806f0004295403580022aea019c0011a0900be0008a54803b0004577400b80020e0c005401b8002002c1c181810d4a000421686c10df61834b1b81df0a3a32641248365232600cc22987a880171b0434686990d4a1a8c00580b9003654ec00e815d2c16493c16291930de201e408c8fe108b626c40e0401d8002006c02186a50642014a00dc52500861a3434c86a5005e00740bf804902ee065400d401d8002010c017834d0d321a34352849f0a2e00d40d580370d82141c92786f10ace428408b801d1ff100d628b849f008600bc1a586990d1a1b0405c80350d4a0cdc0db890503b6175408b804518c218d42048fa8805f000402385250d321a3436080b9008600d435286a30f520134028849f0a2e148c017804b18c2014e01b811680971b0429185250f523e54283815d035602b4025826f16663fe41b98f6e80a31a6434680470d4a1a8c00581c50a4a1ea42b886c10172318408b8001193214943608177295206dc2e78126809b1b042529058808f0004021803700861a94292956929661b0401a83370baa011a025cf952ab2148c183863480931b0434686990f520c3ca96404380021bea005c0010df61b04005825300861a64352800b02ee1a3435182670c4607dc2a880490642045a024d5a90de2464c45c80791129002eae3800104a61b0434686fb264e1d642d68021004a1454a0280992a5a1bbc005804927c23a5ca6c4049836e1bc445c94d8808f18d4022ca63153a4a4453b40438a2e4c9c2d6403583020ae2019c04f022d00be017900b02763f7a017c141187d007e7bc90291f561904803401da13a14dc0a084c320560dcc7be401b98c2045a00cc00115f1005e59a8001166e058402a86fa8023000456f8ae1153e288c545400d864a04ba004c00115f9001e0d48001adf60034000801900222c7400380851726) (q (ReplayFast.packedGroup 6 0x6002802d022e0004004800514e650c4435881d0ef2178443986010b1e5afc00f800d2bfe082c0ff941b1545002608b80010026001400488430e12002a004c005002600241a4801115561afc000800f0bc2197c00a8aa3002e1804ac496bf0b1e007cb03941b050e008c090803e802f0014009802c802b0014009802d0002002400785e12b12249c2c780172c0d00260028013001e000400a8aa3257e21ac40e8009003e00b430096bf022d0026004800c802f003c002801300222aac3328022801300040028013002a2a8c00780090032163c00b4019a57e21ac32780d70b6e52e200bc001001e0014009801515464afc435881d00222aaca55811b0cbe4bcc1434015800a004c542801115561afc32f8001002a163c00680170792577ca0d8a9b078e07fc328858104be18344914017822e0014009800f0002007c01684810d5500560028013001e002400086b5002a046c2cf800d002e007c74e8f43005a00ec4354017801e0014009800128362a6c0ff8651297216dc2c04015800a004c0078211005900460028013000200540088a9c802b0054431913d000a19ac064401580020014005d38d153500260098009002a017c00540158012001400085530f7a00dc54d886b086a19448e48945023600b40068605002d002e002800100222aaa004c00b00120b1c0028001022e004c54e8a9f004a204403487bd153621a443186510fc648ac9df94d51076108400a401386f64e940018042801700242928117005200043de886d0e1a001454e801f153644e4240800e801300240028525022e2b2c00196d880130014000800d106a21a43f1803700522a7400f8a9b022e1944b85802d2b5e10f4355800e800b00340048001022e002c0028ac9234e2982002c00106f221d413285ef06aa4e34431974b230a015c0028a7114c614c49ea400580024e3443487e30ca217bc3ce800515aa03fc9df400b86aa00241c9800104ca17bc0088ac914e21944a8a974b0016578c14f8a8303fe0cdc1d78043221d0026004889f1136000453088d5001d00260008651271a21ac43491c90fc6004caed80090f1a003a004c0010ca257c452d8019002600241328001022e4e34435881d0ef217bc007891f1d8207fc633960701fe06cc0d2858f08da16ac29e853720c10066000938d10d61de432895f10012099400c80e1001d006601c800e8027000431695148013002453a800f00024e3443591c9111e1e3452c400980024594b2f8862800b099400581ff10de1ec4431918506b20e5c14f89e0800300040034003852a0014b1b86e1001e02640048a5b147a3a7443787b100260e5c52c8337056a0dec82a82f325d2000a009c6532bf9001614a80130132045c0078601000a3a7443787b102260e6a009c6e101320022007c063001e36e404c8ac5001f0064328800f003a1ef44358863239246140098a6d0c5606844278a9314fe154c56e894515e618145298033002f0c4cad740138032007401587bd10c6461443487e310d61de4007865115a200849df80ff003229b44278a7f18ce07fc5088a52801f004c0b18007001e007455380190ca2005c15c400f800e003c04c8aa6801f001c04c80070026058c00c802b0ca22b743de849710d2218cb1b8017001e517400d8a7f050a018414a90a080372a4c00c86b5276252dc579965b15a1005e00c963706f65bd45494013803219440098189002e006c02186cb10c644f401381872059009e01693911a91006e04c80178026062400c8aa714da1ef4431886f227a1ec49c88afb0cea005c24f852114fe57ccb1b8a92802f00643de88630ca21ad456884952c6e06040148a9314fe52dc19c8e89003639f2009c02f003200ac00e8aa714da1ef44ae88630efe48aca6e93812aea2b44009841b2abe58dc0138a93002e289c579402f95ba34ac0ba829502c2010c1c4901c805700ac04c8116805700ac69a80191c0e016c603402b803200ac6bc920d10d200bcb1b8cdd022e25441c493631bca31e424b8030805f00640158d79241a218c89e802f1bca0d540c48e072722301a017ce07006a0062015c0190ca200ac6f2802f1c0e00d6021932f274a371c1bd8c79091a010466e402f805e4d2a018c059270a37fa017c389022d00ae1aa80190506062428f8c791b8e4d7c431913d2406381cb1b8cdd00320a0c63c95fd1715006600c801d8132001a009c2bf15f500260008008801b005c017400b8bde0d14aff862108621dca000c1170016000440e801900a61804b5f80350bea1de401782ef0b1e50640ff88908017000440e91c90032014c300801d0bbe249c30980470b1e56a410f8825005d000608b800b00921e8c029884f008a0064000800d08f2124c025847f0fca1ebc1cd92a303c214f431084b501fe4e6c7608295009d003602487a300a64ac4028400b801658dc3d78295007a01141bd90a0801700043d7853b073500063d78013001658dc9a58001009a00a401e80448003014400c80530c0214b402a8001008e00bcb2391ed144d000601883ed241e00ac01384a309c600340008425269e09fa005c0130f46002c026852d00aa557c1c6800b009a012400c805301f6152401785e5107a1424902400b8092006402986010d7e017434080650046183489d884f0016011432f82b32c0e163c2d588410efa473c9e2821f0162) (ReplayFast.packedGroup 0 0x70132003c0008003000d)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35146 : (runProg 6 (evenMask 217) (s35146,get4 s35146 0) p35146).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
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
  have Z175 := (m.sepC 4 (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z188 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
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
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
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
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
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
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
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
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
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
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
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
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3907 := (m.poolC true [22] [1, 2] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [1, 2] 1 0 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z4049 := (m.poolC true [14, 21] [1] 0 0 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4051 := (m.poolC true [14, 21] [2] 0 0 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4057 := (m.poolC true [14, 25] [1] 0 0 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4074 := (m.poolC true [14, 37] [1] 1 0 (by decide))
  have Z4081 := (m.poolC true [14, 41] [1] 0 0 (by decide))
  have Z4082 := (m.poolC true [14, 41] [1] 1 0 (by decide))
  have Z4083 := (m.poolC true [14, 41] [2] 0 0 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4085 := (m.poolC true [14, 42] [1] 0 0 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4087 := (m.poolC true [14, 42] [2] 0 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4093 := (m.poolC true [14, 47] [1] 0 0 (by decide))
  have Z4095 := (m.poolC true [14, 47] [2] 0 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4101 := (m.poolC true [14, 50] [1] 0 0 (by decide))
  have Z4102 := (m.poolC true [14, 50] [1] 1 0 (by decide))
  have Z4103 := (m.poolC true [14, 50] [2] 0 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4125 := (m.poolC true [21, 25] [1] 0 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4132 := (m.poolC true [21, 26] [2] 0 1 (by decide))
  have Z4133 := (m.poolC true [21, 28] [1] 0 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4152 := (m.poolC true [21, 41] [2] 0 1 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4161 := (m.poolC true [21, 47] [1] 0 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4163 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4193 := (m.poolC true [22, 26] [1] 0 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4195 := (m.poolC true [22, 26] [2] 0 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4216 := (m.poolC true [22, 41] [2] 0 1 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4225 := (m.poolC true [22, 47] [1] 0 0 (by decide))
  have Z4227 := (m.poolC true [22, 47] [2] 0 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4233 := (m.poolC true [22, 50] [1] 0 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [2] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [1] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4297 := (m.poolC true [25, 55] [1] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [2] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4349 := (m.poolC true [26, 50] [1] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [1] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 61] [2] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4473 := (m.poolC true [37, 41] [1] 0 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4475 := (m.poolC true [37, 41] [2] 0 0 (by decide))
  have Z4477 := (m.poolC true [37, 42] [1] 0 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4479 := (m.poolC true [37, 42] [2] 0 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4487 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4557 := (m.poolC true [41, 44] [1] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [2] 0 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [1] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4601 := (m.poolC true [42, 50] [1] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4617 := (m.poolC true [42, 62] [1] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [1] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 61] [2] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [14, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6249 := (m.poolC false [12, 27] [48] 0 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6289 := (m.poolC false [12, 63] [48] 0 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6455 := (m.poolC false [23, 29] [60] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6477 := (m.poolC false [23, 45] [48] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6693 := (m.poolC false [45, 51] [48] 0 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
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
  have Z7652 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  intro h15 h24 h30 h31 h32 h46 h64 h78 h86 h87 h96 h103 h106 h111 h112 h120 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u39 := (R u103 Z1977 103)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s35146 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3737,(R (R Z7235 u24 24) u111 111),(R u1 Z4 1)⟩,⟨Z869,(R Z4650 u112 112),Z869,Z869⟩,⟨(R u4 Z1836 4),(R (R Z5288 u87 87) u120 120),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2810 53),(R Z5845 u112 112),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u68 Z174 68),(R Z3935 u106 106),(R (R Z7577 u24 24) u64 64),(R u68 Z174 68)⟩,⟨(R (R Z1102 u24 24) u30 30),(R Z4950 u15 15),(R (R Z1102 u24 24) u30 30),(R (R Z1102 u24 24) u30 30)⟩,⟨Z2044,Z5407,Z2044,Z2044⟩,⟨(R u121 Z3038 121),(R Z6254 u30 30),(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨Z450,(R Z4194 u87 87),(R (R Z7760 u30 30) u111 111),Z450⟩,⟨Z1344,(R (R Z5059 u86 86) u87 87),Z1344,Z1344⟩,⟨(R u124 Z2276 124),Z5527,(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨Z3319,(R (R Z6534 u30 30) u31 31),Z3319,Z3319⟩⟩,⟨⟨(R u78 Z635 78),(R Z4396 u112 112),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R u78 Z1545 78),(R Z5167 u86 86),(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨Z2649,Z5697,Z2649,Z2649⟩,⟨Z3539,(R (R Z6880 u46 46) u64 64),Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3782,(R Z7337 u24 24),(R u65 Z29 65)⟩,⟨Z924,Z4690,Z924,Z924⟩,⟨(R u53 Z1891 53),Z5315,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u57 Z2918 57),(R Z5982 u24 24),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u65 Z219 65),(R (R Z4084 u15 15) u106 106),(R (R (R Z7649 u24 24) u30 30) u111 111),(R u65 Z219 65)⟩,⟨(R u57 Z1239 57),(R (R Z4972 u15 15) u112 112),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u121 Z2123 121),(R Z5444 u106 106),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u124 Z3095 124),(R Z6334 u46 46),(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩,⟨⟨Z525,(R Z4246 u87 87),(R Z7832 u64 64),Z525⟩,⟨Z1379,(R (R Z5081 u86 86) u112 112),Z1379,Z1379⟩,⟨(R Z2347 u111 111),Z5557,(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨Z3373,(R Z6594 u31 31),Z3373,Z3373⟩⟩,⟨⟨(R u78 Z688 78),(R Z4474 u106 106),(R u78 Z688 78),(R u78 Z688 78)⟩,⟨Z1659,(R Z5192 u86 86),Z1659,Z1659⟩,⟨(R u124 Z2700 124),(R (R Z5768 u106 106) u112 112),(R u124 Z2700 124),(R u124 Z2700 124)⟩,⟨Z3593,(R Z6974 u24 24),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3826,(R (R Z7433 u24 24) u64 64),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u4 Z980 4),(R (R Z4906 u15 15) u86 86),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R Z1946 u46 46),(R Z5336 u120 120),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u121 Z2939 121),(R Z6061 u30 30),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u4 Z335 4),(R (R Z4108 u15 15) u120 120),(R Z7671 u24 24),(R u4 Z335 4)⟩,⟨(R u121 Z1279 121),(R (R (R Z5014 u15 15) u106 106) u112 112),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2195,(R Z5474 u112 112),Z2195,Z2195⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z6410 u30 30),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u4 Z555 4),Z4290,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u32 Z1405 32),(R Z5107 u86 86),(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z5577 u120 120),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3422,(R (R Z6690 u46 46) u111 111),Z3422,Z3422⟩⟩,⟨⟨(R u78 Z704 78),(R Z4556 u106 106),(R u78 Z704 78),(R u78 Z704 78)⟩,⟨Z1735,(R Z5220 u87 87),Z1735,Z1735⟩,⟨(R u117 Z2737 117),(R Z5792 u120 120),(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3641,(R Z7043 u30 30),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3868,(R (R Z7483 u46 46) u111 111),(R u4 Z157 4)⟩,⟨(R u53 Z1027 53),(R (R (R Z4927 u15 15) u87 87) u106 106),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1973,Z5382,Z1973,Z1973⟩,⟨(R u121 Z2977 121),Z6162,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z384,(R (R Z4161 u86 86) u112 112),(R (R Z7701 u31 31) u46 46),Z384⟩,⟨Z1322,(R Z5035 u15 15),Z1322,Z1322⟩,⟨(R Z2236 u111 111),(R Z5493 u112 112),(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨Z3211,(R Z6474 u24 24),Z3211,Z3211⟩⟩,⟨⟨(R u68 Z592 68),Z4350,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1474,(R (R Z5148 u86 86) u106 106),Z1474,Z1474⟩,⟨Z2585,Z5675,Z2585,Z2585⟩,⟨Z3489,Z6787,Z3489,Z3489⟩⟩,⟨⟨Z758,Z4601,Z758,Z758⟩,⟨(R u103 Z1796 103),(R (R Z5254 u87 87) u120 120),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u53 Z2755 53),(R Z5817 u112 112),(R u53 Z2755 53),(R u53 Z2755 53)⟩,⟨Z3707,(R (R Z7133 u30 30) u46 46),Z3707,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3750,(R Z7250 u30 30),(R u1 Z11 1)⟩,⟨Z879,(R Z4656 u112 112),Z879,Z879⟩,⟨(R u68 Z1851 68),(R (R Z5296 u87 87) u112 112),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2843 117),(R Z5853 u120 120),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u1 Z181 1),(R (R Z4051 u15 15) u86 86),(R (R Z7634 u24 24) u31 31),(R u1 Z181 1)⟩,⟨(R (R Z1151 u24 24) u31 31),(R (R Z4956 u15 15) u106 106),(R (R Z1151 u24 24) u31 31),(R (R Z1151 u24 24) u31 31)⟩,⟨(R Z2053 u39 39),(R Z5414 u120 120),(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨(R u124 Z3083 124),(R Z6289 u64 64),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨Z464,(R Z4206 u87 87),(R (R Z7778 u31 31) u46 46),Z464⟩,⟨(R Z1362 u31 31),(R (R Z5065 u86 86) u87 87),(R Z1362 u31 31),(R Z1362 u31 31)⟩,⟨Z2310,(R Z5543 u106 106),Z2310,Z2310⟩,⟨Z3331,(R Z6545 u30 30),Z3331,Z3331⟩⟩,⟨⟨Z644,Z4402,Z644,Z644⟩,⟨Z1595,(R (R Z5173 u86 86) u112 112),Z1595,Z1595⟩,⟨Z2661,(R Z5703 u120 120),Z2661,Z2661⟩,⟨Z3566,(R Z6905 u24 24),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3787,(R (R Z7353 u30 30) u31 31),(R u65 Z33 65)⟩,⟨Z945,Z4702,Z945,Z945⟩,⟨(R u117 Z1907 117),Z5321,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u57 Z2926 57),Z6010,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R Z249 u14 14),(R Z4088 u15 15),(R (R Z7654 u24 24) u31 31),(R Z249 u14 14)⟩,⟨(R u57 Z1248 57),(R Z4977 u15 15),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2131 u106 106),Z5448,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u124 Z3099 124),Z6350,(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩,⟨⟨Z532,Z4258,(R (R Z7843 u46 46) u111 111),Z532⟩,⟨Z1387,(R Z5088 u86 86),Z1387,Z1387⟩,⟨(R u78 Z2394 78),Z5561,(R u78 Z2394 78),(R u78 Z2394 78)⟩,⟨Z3380,Z6634,Z3380,Z3380⟩⟩,⟨⟨(R u78 Z692 78),Z4479,(R u78 Z692 78),(R u78 Z692 78)⟩,⟨(R u65 Z1689 65),(R Z5202 u87 87),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2715 u120 120),(R (R Z5773 u106 106) u112 112),(R Z2715 u120 120),(R Z2715 u120 120)⟩,⟨Z3613,(R Z6991 u64 64),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3830,(R Z7448 u30 30),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u68 Z999 68),(R (R Z4912 u15 15) u86 86),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1952,Z5354,Z1952,Z1952⟩,⟨(R u121 Z2944 121),(R Z6090 u111 111),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u4 Z347 4),(R (R Z4122 u86 86) u87 87),(R (R Z7675 u24 24) u111 111),(R u4 Z347 4)⟩,⟨Z1296,(R (R Z5020 u15 15) u106 106),Z1296,Z1296⟩,⟨Z2210,Z5479,Z2210,Z2210⟩,⟨(R (R Z3180 u30 30) u64 64),(R Z6434 u46 46),(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨(R u4 Z563 4),Z4296,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u124 Z1424 124),(R (R Z5111 u86 86) u120 120),(R u124 Z1424 124),(R u124 Z1424 124)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z5583 u120 120),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3428,(R (R Z6700 u46 46) u64 64),Z3428,Z3428⟩⟩,⟨⟨Z736,(R (R Z4564 u106 106) u112 112),Z736,Z736⟩,⟨Z1750,(R Z5226 u87 87),Z1750,Z1750⟩,⟨(R u117 Z2741 117),(R Z5800 u112 112),(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3647,(R Z7078 u46 46),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3876,(R (R Z7508 u24 24) u46 46),(R u68 Z162 68)⟩,⟨(R u53 Z1036 53),(R (R Z4931 u15 15) u87 87),(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨(R u103 Z2004 103),(R Z5386 u120 120),(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R u57 Z3010 57),(R Z6186 u24 24),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4165 u86 86),(R (R Z7733 u30 30) u31 31),(R u1 Z398 1)⟩,⟨Z1329,(R (R Z5040 u15 15) u112 112),Z1329,Z1329⟩,⟨(R Z2240 u111 111),Z5498,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨(R (R Z3235 u31 31) u64 64),(R (R Z6489 u24 24) u64 64),(R (R Z3235 u31 31) u64 64),(R (R Z3235 u31 31) u64 64)⟩⟩,⟨⟨(R (R Z620 u14 14) u15 15),Z4364,(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,⟨Z1481,(R (R (R Z5153 u86 86) u106 106) u120 120),Z1481,Z1481⟩,⟨Z2602,(R Z5680 u112 112),Z2602,Z2602⟩,⟨Z3498,Z6798,Z3498,Z3498⟩⟩,⟨⟨(R u78 Z785 78),(R Z4608 u120 120),(R u78 Z785 78),(R u78 Z785 78)⟩,⟨(R u103 Z1803 103),(R (R (R Z5270 u87 87) u106 106) u112 112),(R u103 Z1803 103),(R u103 Z1803 103)⟩,⟨(R u53 Z2759 53),(R Z5824 u120 120),(R u53 Z2759 53),(R u53 Z2759 53)⟩,⟨Z3715,(R (R Z7169 u46 46) u64 64),Z3715,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3759,(R Z7274 u46 46),(R u1 Z17 1)⟩,⟨Z899,(R Z4669 u112 112),Z899,Z899⟩,⟨(R u68 Z1859 68),(R Z5302 u87 87),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R Z2880 u64 64),(R Z5859 u120 120),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u65 Z202 65),(R Z4058 u15 15),(R Z7641 u24 24),(R u65 Z202 65)⟩,⟨(R Z1155 u31 31),(R Z4961 u15 15),(R Z1155 u31 31),(R Z1155 u31 31)⟩,⟨(R (R Z2082 u112 112) u120 120),Z5422,(R (R Z2082 u112 112) u120 120),(R (R Z2082 u112 112) u120 120)⟩,⟨(R u124 Z3087 124),(R Z6302 u24 24),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨(R Z490 u106 106),(R Z4224 u87 87),Z7797,(R Z490 u106 106)⟩,⟨Z1370,(R (R Z5071 u86 86) u87 87),Z1370,Z1370⟩,⟨(R Z2320 u46 46),(R (R Z5547 u106 106) u120 120),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3341,(R (R Z6553 u30 30) u46 46),Z3341,Z3341⟩⟩,⟨⟨(R u78 Z680 78),Z4414,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R Z1602 u96 96),(R (R Z5179 u86 86) u120 120),(R Z1602 u96 96),(R Z1602 u96 96)⟩,⟨Z2667,(R (R Z5754 u106 106) u112 112),Z2667,Z2667⟩,⟨Z3572,(R Z6934 u24 24),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3794,Z7416,(R u4 (R u1 Z37 1) 4)⟩,⟨(R Z964 u87 87),Z4708,(R Z964 u87 87),(R Z964 u87 87)⟩,⟨(R u117 Z1914 117),Z5326,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u121 Z2930 121),(R Z6026 u64 64),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z281,(R (R Z4095 u15 15) u112 112),(R Z7660 u24 24),Z281⟩,⟨(R u57 Z1254 57),(R Z4994 u15 15),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R Z2157 u46 46),Z5453,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u124 Z3103 124),(R Z6362 u30 30),(R u124 Z3103 124),(R u124 Z3103 124)⟩⟩,⟨⟨Z541,Z4267,Z541,Z541⟩,⟨Z1391,(R (R Z5095 u86 86) u112 112),Z1391,Z1391⟩,⟨Z2407,(R Z5566 u112 112),Z2407,Z2407⟩,⟨Z3386,Z6654,Z3386,Z3386⟩⟩,⟨⟨(R u78 Z696 78),Z4490,(R u78 Z696 78),(R u78 Z696 78)⟩,⟨(R u65 Z1703 65),(R Z5208 u87 87),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u53 Z2725 53),(R (R Z5779 u106 106) u120 120),(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3619,(R Z7021 u64 64),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3835,Z7462,(R u4 Z145 4)⟩,⟨(R u68 Z1008 68),(R (R Z4916 u15 15) u86 86),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1963,Z5358,Z1963,Z1963⟩,⟨(R u57 Z2952 57),Z6110,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4130 u86 86),(R (R Z7679 u24 24) u111 111),(R u68 Z366 68)⟩,⟨(R Z1310 u30 30),(R (R Z5025 u15 15) u120 120),(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨Z2215,Z5483,Z2215,Z2215⟩,⟨(R (R (R Z3184 u30 30) u46 46) u64 64),(R (R Z6453 u24 24) u30 30),(R (R (R Z3184 u30 30) u46 46) u64 64),(R (R (R Z3184 u30 30) u46 46) u64 64)⟩⟩,⟨⟨(R u68 Z577 68),Z4310,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u124 Z1436 124),(R Z5129 u86 86),(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z5666 u106 106),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3445,(R Z6719 u24 24),Z3445,Z3445⟩⟩,⟨⟨Z743,(R (R Z4574 u106 106) u120 120),Z743,Z743⟩,⟨(R Z1763 u106 106),(R Z5230 u87 87),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u117 Z2745 117),Z5805,(R u117 Z2745 117),(R u117 Z2745 117)⟩,⟨Z3671,(R (R Z7109 u24 24) u31 31),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3880,(R Z7557 u46 46),(R u68 Z166 68)⟩,⟨(R u117 Z1069 117),(R (R Z4936 u15 15) u87 87),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u103 Z2013 103),(R Z5393 u120 120),(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u57 Z3014 57),Z6210,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4169 u86 86),(R (R (R Z7738 u30 30) u31 31) u111 111),(R u65 Z422 65)⟩,⟨Z1335,(R Z5046 u15 15),Z1335,Z1335⟩,⟨Z2247,(R Z5504 u120 120),Z2247,Z2247⟩,⟨(R Z3258 u111 111),(R Z6494 u30 30),(R Z3258 u111 111),(R Z3258 u111 111)⟩⟩,⟨⟨(R u78 Z626 78),Z4376,(R u78 Z626 78),(R u78 Z626 78)⟩,⟨Z1495,(R (R Z5158 u86 86) u112 112),Z1495,Z1495⟩,⟨Z2610,Z5685,Z2610,Z2610⟩,⟨Z3506,(R Z6821 u24 24),Z3506,Z3506⟩⟩,⟨⟨(R u1 Z814 1),(R Z4624 u112 112),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1818,(R (R Z5276 u87 87) u106 106),Z1818,Z1818⟩,⟨(R u53 Z2763 53),Z5830,(R u53 Z2763 53),(R u53 Z2763 53)⟩,⟨Z3722,Z7196,Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3775,(R Z7303 u46 46),(R u65 Z24 65)⟩,⟨Z914,Z4673,Z914,Z914⟩,⟨(R u68 Z1864 68),(R (R Z5308 u87 87) u120 120),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R (R Z2885 u24 24) u64 64),(R Z5871 u120 120),(R (R Z2885 u24 24) u64 64),(R (R Z2885 u24 24) u64 64)⟩⟩,⟨⟨(R u65 Z212 65),(R Z4074 u15 15),(R (R Z7645 u24 24) u30 30),(R u65 Z212 65)⟩,⟨(R (R (R (R Z1232 u86 86) u87 87) u96 96) u120 120),(R Z4967 u15 15),(R (R (R (R Z1232 u86 86) u87 87) u96 96) u120 120),(R (R (R (R Z1232 u86 86) u87 87) u96 96) u120 120)⟩,⟨(R u57 Z2095 57),Z5426,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u124 Z3091 124),Z6318,(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨Z517,(R Z4233 u87 87),(R (R Z7812 u46 46) u111 111),Z517⟩,⟨Z1375,(R Z5076 u86 86),Z1375,Z1375⟩,⟨(R Z2342 u111 111),(R Z5552 u112 112),(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨Z3355,(R Z6562 u30 30),Z3355,Z3355⟩⟩,⟨⟨(R u78 Z684 78),Z4418,(R u78 Z684 78),(R u78 Z684 78)⟩,⟨(R (R u32 (R (R Z1629 u30 30) u31 31) 32) u64 64),(R Z5185 u86 86),(R (R u32 (R (R Z1629 u30 30) u31 31) 32) u64 64),(R (R u32 (R (R Z1629 u30 30) u31 31) 32) u64 64)⟩,⟨Z2679,(R Z5762 u106 106),Z2679,Z2679⟩,⟨Z3585,(R Z6958 u64 64),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3803,(R Z7429 u24 24),(R u68 (R u65 Z63 65) 68)⟩,⟨(R Z969 u87 87),Z4730,(R Z969 u87 87),(R Z969 u87 87)⟩,⟨Z1931,Z5332,Z1931,Z1931⟩,⟨(R u121 Z2934 121),Z6046,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u103 Z316 103),(R Z4102 u15 15),(R (R Z7664 u24 24) u111 111),(R u103 Z316 103)⟩,⟨(R u121 Z1271 121),(R (R Z4998 u15 15) u120 120),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2162 u46 46),(R (R Z5469 u106 106) u120 120),(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z6398 u64 64),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z546,Z4278,Z546,Z546⟩,⟨(R u32 Z1395 32),(R Z5101 u86 86),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨Z2461,(R Z5571 u112 112),Z2461,Z2461⟩,⟨Z3415,(R Z6674 u46 46),Z3415,Z3415⟩⟩,⟨⟨(R u78 Z700 78),(R Z4500 u120 120),(R u78 Z700 78),(R u78 Z700 78)⟩,⟨Z1723,(R (R Z5215 u87 87) u112 112),Z1723,Z1723⟩,⟨(R u53 Z2731 53),(R (R Z5785 u106 106) u120 120),(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3633,(R (R Z7035 u64 64) u111 111),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3841,Z7472,(R u4 Z153 4)⟩,⟨(R u68 Z1015 68),(R (R Z4921 u15 15) u87 87),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1968,(R Z5374 u106 106),Z1968,Z1968⟩,⟨(R u57 Z2956 57),Z6146,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u68 Z373 68),(R (R Z4152 u86 86) u106 106),(R (R (R Z7684 u24 24) u46 46) u64 64),(R u68 Z373 68)⟩,⟨Z1316,(R Z5030 u15 15),Z1316,Z1316⟩,⟨Z2224,(R Z5488 u112 112),Z2224,Z2224⟩,⟨Z3205,(R (R Z6458 u24 24) u31 31),Z3205,Z3205⟩⟩,⟨⟨(R u68 Z586 68),(R Z4330 u106 106),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R (R Z1469 u30 30) u31 31),(R Z5133 u86 86),(R (R Z1469 u30 30) u31 31),(R (R Z1469 u30 30) u31 31)⟩,⟨Z2576,(R Z5671 u106 106),Z2576,Z2576⟩,⟨Z3471,Z6740,Z3471,Z3471⟩⟩,⟨⟨(R Z754 u111 111),Z4592,(R Z754 u111 111),(R Z754 u111 111)⟩,⟨(R Z1788 u39 39),(R (R Z5248 u87 87) u106 106),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u117 Z2751 117),Z5810,(R u117 Z2751 117),(R u117 Z2751 117)⟩,⟨Z3689,(R (R Z7117 u24 24) u64 64),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3884,(R Z7572 u24 24),(R u68 Z170 68)⟩,⟨(R (R Z1098 u24 24) u30 30),(R (R Z4945 u15 15) u112 112),(R (R Z1098 u24 24) u30 30),(R (R Z1098 u24 24) u30 30)⟩,⟨(R (R u103 Z2027 103) u111 111),(R (R Z5399 u112 112) u120 120),(R (R u103 Z2027 103) u111 111),(R (R u103 Z2027 103) u111 111)⟩,⟨(R u124 (R u121 Z3028 121) 124),Z6234,(R u124 (R u121 Z3028 121) 124),(R u124 (R u121 Z3028 121) 124)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4186 u86 86),(R (R Z7751 u30 30) u111 111),(R u65 Z430 65)⟩,⟨Z1339,(R (R Z5052 u15 15) u120 120),Z1339,Z1339⟩,⟨(R Z2265 u60 60),Z5523,(R Z2265 u60 60),(R Z2265 u60 60)⟩,⟨(R u124 Z3291 124),(R Z6518 u46 46),(R u124 Z3291 124),(R u124 Z3291 124)⟩⟩,⟨⟨(R u78 Z631 78),Z4388,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1499,(R Z5163 u86 86),Z1499,Z1499⟩,⟨Z2635,(R (R Z5689 u112 112) u120 120),Z2635,Z2635⟩,⟨Z3531,(R (R Z6839 u30 30) u31 31),Z3531,Z3531⟩⟩,⟨⟨(R u65 Z849 65),Z4632,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u4 Z1828 4),(R (R Z5281 u87 87) u120 120),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R (R Z2805 u86 86) u120 120),(R (R Z5839 u112 112) u120 120),(R (R Z2805 u86 86) u120 120),(R (R Z2805 u86 86) u120 120)⟩,⟨Z3729,(R (R Z7228 u24 24) u30 30),Z3729,Z3729⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3738,(R (R Z7237 u24 24) u64 64),(R u1 Z7 1)⟩,⟨Z871,(R Z4651 u112 112),Z871,Z871⟩,⟨(R u4 Z1837 4),(R Z5290 u87 87),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2817 53),(R Z5846 u112 112),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z175,Z3954,(R Z7595 u30 30),Z175⟩,⟨Z1141,(R Z4951 u15 15),Z1141,Z1141⟩,⟨Z2047,(R Z5408 u120 120),Z2047,Z2047⟩,⟨(R u121 Z3039 121),Z6274,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z456,(R Z4195 u87 87),(R (R (R Z7763 u30 30) u46 46) u111 111),Z456⟩,⟨Z1349,(R (R Z5061 u86 86) u87 87),Z1349,Z1349⟩,⟨(R u124 Z2278 124),(R Z5528 u120 120),(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨Z3321,(R Z6537 u30 30),Z3321,Z3321⟩⟩,⟨⟨Z637,Z4397,Z637,Z637⟩,⟨(R (R Z1548 u86 86) u96 96),(R (R Z5168 u86 86) u120 120),(R (R Z1548 u86 86) u96 96),(R (R Z1548 u86 86) u96 96)⟩,⟨Z2658,(R Z5698 u120 120),Z2658,Z2658⟩,⟨Z3540,(R Z6883 u64 64),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3783,(R (R Z7339 u24 24) u46 46),(R u65 Z30 65)⟩,⟨Z928,(R Z4693 u120 120),Z928,Z928⟩,⟨(R Z1893 u39 39),(R Z5317 u106 106),(R Z1893 u39 39),(R Z1893 u39 39)⟩,⟨(R u57 Z2920 57),(R Z5989 u30 30),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z225,(R Z4085 u15 15),(R (R Z7650 u24 24) u30 30),Z225⟩,⟨(R u57 Z1242 57),(R Z4973 u15 15),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 Z2125 121),Z5445,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u124 Z3096 124),(R Z6338 u111 111),(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨Z526,(R Z4250 u87 87),(R Z7833 u46 46),Z526⟩,⟨Z1381,(R Z5082 u86 86),Z1381,Z1381⟩,⟨Z2382,Z5558,Z2382,Z2382⟩,⟨Z3375,Z6610,Z3375,Z3375⟩⟩,⟨⟨(R u78 Z689 78),(R Z4475 u106 106),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R u1 Z1663 1),(R Z5194 u87 87),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u124 Z2701 124),(R (R Z5769 u106 106) u112 112),(R u124 Z2701 124),(R u124 Z2701 124)⟩,⟨Z3594,(R (R Z6978 u24 24) u46 46),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3827,(R Z7440 u46 46),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u4 Z984 4),(R (R Z4907 u15 15) u86 86),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R Z1948 u46 46),Z5338,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u121 Z2940 121),Z6078,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u4 Z339 4),(R Z4114 u15 15),(R (R Z7672 u24 24) u64 64),(R u4 Z339 4)⟩,⟨(R u121 Z1280 121),(R (R Z5016 u15 15) u106 106),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2196,Z5475,Z2196,Z2196⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z6414 u31 31),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u4 Z557 4),Z4291,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u32 Z1406 32),(R (R Z5108 u86 86) u112 112),(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨(R (R Z2478 u46 46) u64 64),Z5579,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3424,(R Z6693 u46 46),Z3424,Z3424⟩⟩,⟨⟨Z732,(R Z4557 u106 106),Z732,Z732⟩,⟨Z1736,(R Z5221 u87 87),Z1736,Z1736⟩,⟨(R u117 Z2738 117),Z5795,(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3642,(R Z7056 u24 24),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3873,(R (R Z7502 u24 24) u30 30),(R u4 Z158 4)⟩,⟨(R u53 Z1030 53),(R (R Z4928 u15 15) u87 87),(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨Z1974,(R Z5383 u112 112),Z1974,Z1974⟩,⟨(R u121 Z2979 121),(R Z6166 u64 64),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z387,(R (R Z4162 u86 86) u112 112),(R Z7708 u46 46),Z387⟩,⟨Z1325,(R (R Z5036 u15 15) u112 112),Z1325,Z1325⟩,⟨(R Z2237 u111 111),Z5494,(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨(R Z3232 u64 64),(R (R Z6477 u24 24) u46 46),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z599,(R Z4354 u120 120),Z599,Z599⟩,⟨Z1475,(R (R Z5149 u86 86) u106 106),Z1475,Z1475⟩,⟨Z2599,(R Z5676 u120 120),Z2599,Z2599⟩,⟨Z3491,(R Z6789 u46 46),Z3491,Z3491⟩⟩,⟨⟨(R u32 Z777 32),Z4602,(R u32 Z777 32),(R u32 Z777 32)⟩,⟨(R u103 Z1797 103),(R Z5256 u87 87),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u53 Z2756 53),(R Z5818 u112 112),(R u53 Z2756 53),(R u53 Z2756 53)⟩,⟨Z3710,(R (R Z7134 u30 30) u111 111),Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3756,(R Z7252 u30 30),(R u1 Z12 1)⟩,⟨Z882,(R (R Z4658 u112 112) u120 120),Z882,Z882⟩,⟨(R u68 Z1853 68),(R (R Z5297 u87 87) u112 112),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 (R u103 Z2844 103) 117),Z5855,(R u117 (R u103 Z2844 103) 117),(R u117 (R u103 Z2844 103) 117)⟩⟩,⟨⟨(R u1 Z182 1),(R (R Z4052 u15 15) u86 86),(R Z7637 u24 24),(R u1 Z182 1)⟩,⟨(R Z1152 u24 24),(R Z4958 u15 15),(R Z1152 u24 24),(R Z1152 u24 24)⟩,⟨(R Z2055 u39 39),Z5417,(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨(R u124 Z3084 124),(R Z6290 u64 64),(R u124 Z3084 124),(R u124 Z3084 124)⟩⟩,⟨⟨(R u78 Z467 78),(R (R Z4214 u87 87) u106 106),(R (R Z7788 u31 31) u111 111),(R u78 Z467 78)⟩,⟨(R Z1363 u31 31),(R (R (R Z5066 u86 86) u87 87) u112 112),(R Z1363 u31 31),(R Z1363 u31 31)⟩,⟨(R Z2316 u46 46),(R (R Z5544 u106 106) u112 112),(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3335,(R Z6546 u30 30),Z3335,Z3335⟩⟩,⟨⟨Z645,(R Z4406 u120 120),Z645,Z645⟩,⟨Z1598,(R (R (R Z5174 u86 86) u112 112) u120 120),Z1598,Z1598⟩,⟨Z2663,(R Z5704 u120 120),Z2663,Z2663⟩,⟨Z3568,Z6910,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3789,(R Z7356 u30 30),(R u65 Z34 65)⟩,⟨Z947,Z4705,Z947,Z947⟩,⟨(R u117 (R u103 Z1909 103) 117),Z5322,(R u117 (R u103 Z1909 103) 117),(R u117 (R u103 Z1909 103) 117)⟩,⟨(R u57 Z2927 57),(R Z6014 u46 46),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R Z250 u14 14),(R Z4090 u15 15),(R (R (R Z7656 u24 24) u31 31) u46 46),(R Z250 u14 14)⟩,⟨(R u57 Z1250 57),(R Z4978 u15 15),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2140,Z5449,Z2140,Z2140⟩,⟨(R u124 Z3100 124),(R Z6354 u24 24),(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩,⟨⟨Z535,Z4260,(R (R (R Z7850 u46 46) u64 64) u111 111),Z535⟩,⟨Z1388,(R Z5090 u86 86),Z1388,Z1388⟩,⟨(R (R Z2395 u106 106) u112 112),(R Z5562 u120 120),(R (R Z2395 u106 106) u112 112),(R (R Z2395 u106 106) u112 112)⟩,⟨Z3382,(R Z6638 u46 46),Z3382,Z3382⟩⟩,⟨⟨(R u78 Z693 78),Z4480,(R u78 Z693 78),(R u78 Z693 78)⟩,⟨(R u65 Z1692 65),(R (R Z5204 u87 87) u120 120),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u53 Z2721 53),(R (R Z5775 u106 106) u120 120),(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3614,(R (R Z6992 u30 30) u31 31),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3831,(R (R Z7449 u30 30) u46 46),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u68 Z1002 68),(R (R Z4913 u15 15) u86 86),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1954,Z5355,Z1954,Z1954⟩,⟨(R u121 Z2945 121),Z6094,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u4 Z352 4),(R Z4125 u86 86),(R Z7676 u24 24),(R u4 Z352 4)⟩,⟨Z1302,(R Z5021 u15 15),Z1302,Z1302⟩,⟨Z2212,Z5480,Z2212,Z2212⟩,⟨(R (R (R Z3181 u30 30) u46 46) u64 64),Z6442,(R (R (R Z3181 u30 30) u46 46) u64 64),(R (R (R Z3181 u30 30) u46 46) u64 64)⟩⟩,⟨⟨(R u4 Z564 4),(R Z4297 u120 120),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u124 Z1429 124),(R Z5113 u86 86),(R u124 Z1429 124),(R u124 Z1429 124)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z5663 u106 106),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3430,(R Z6702 u111 111),Z3430,Z3430⟩⟩,⟨⟨Z737,(R Z4566 u106 106),Z737,Z737⟩,⟨(R Z1760 u106 106),(R Z5227 u87 87),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u117 Z2742 117),(R Z5801 u112 112),(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3649,(R Z7083 u24 24),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3877,(R (R Z7511 u24 24) u64 64),(R u68 Z163 68)⟩,⟨(R u53 Z1038 53),(R (R Z4932 u15 15) u87 87),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u103 Z2007 103),Z5389,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R u57 Z3011 57),(R Z6193 u30 30),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4166 u86 86),(R (R Z7734 u30 30) u31 31),(R u65 Z415 65)⟩,⟨Z1330,(R (R Z5041 u15 15) u112 112),Z1330,Z1330⟩,⟨(R Z2241 u111 111),(R Z5499 u120 120),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R Z3237 u31 31),(R (R Z6490 u24 24) u64 64),(R Z3237 u31 31),(R Z3237 u31 31)⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),Z4366,(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨Z1484,(R (R Z5155 u86 86) u106 106),Z1484,Z1484⟩,⟨Z2607,Z5681,Z2607,Z2607⟩,⟨Z3500,(R Z6806 u24 24),Z3500,Z3500⟩⟩,⟨⟨(R u78 Z786 78),Z4617,(R u78 Z786 78),(R u78 Z786 78)⟩,⟨Z1805,(R (R Z5271 u87 87) u106 106),Z1805,Z1805⟩,⟨(R u53 Z2760 53),Z5826,(R u53 Z2760 53),(R u53 Z2760 53)⟩,⟨Z3718,(R Z7176 u24 24),Z3718,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3761,(R (R Z7287 u46 46) u111 111),(R u1 Z18 1)⟩,⟨Z905,(R Z4670 u112 112),Z905,Z905⟩,⟨(R u68 Z1860 68),(R (R Z5303 u87 87) u120 120),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R (R Z2881 u24 24) u64 64),(R Z5864 u120 120),(R (R Z2881 u24 24) u64 64),(R (R Z2881 u24 24) u64 64)⟩⟩,⟨⟨(R u65 Z206 65),(R Z4062 u15 15),(R (R Z7642 u24 24) u64 64),(R u65 Z206 65)⟩,⟨(R (R (R Z1229 u86 86) u87 87) u96 96),(R (R Z4962 u15 15) u120 120),(R (R (R Z1229 u86 86) u87 87) u96 96),(R (R (R Z1229 u86 86) u87 87) u96 96)⟩,⟨Z2083,Z5423,Z2083,Z2083⟩,⟨(R u124 Z3088 124),Z6306,(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨Z493,(R (R Z4225 u87 87) u112 112),Z7801,Z493⟩,⟨Z1372,(R (R Z5072 u86 86) u87 87),Z1372,Z1372⟩,⟨Z2321,(R Z5549 u106 106),Z2321,Z2321⟩,⟨Z3351,(R (R Z6554 u30 30) u46 46),Z3351,Z3351⟩⟩,⟨⟨(R u78 Z681 78),Z4415,(R u78 Z681 78),(R u78 Z681 78)⟩,⟨(R (R Z1603 u87 87) u96 96),(R Z5181 u86 86),(R (R Z1603 u87 87) u96 96),(R (R Z1603 u87 87) u96 96)⟩,⟨Z2672,(R Z5755 u106 106),Z2672,Z2672⟩,⟨Z3574,(R Z6942 u46 46),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3799,(R Z7423 u24 24),(R u4 (R u1 Z38 1) 4)⟩,⟨(R Z966 u87 87),(R Z4714 u120 120),(R Z966 u87 87),(R Z966 u87 87)⟩,⟨(R u117 Z1917 117),Z5328,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u121 Z2931 121),Z6030,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R (R Z303 u15 15) u39 39),(R (R Z4096 u15 15) u112 112),(R Z7661 u24 24),(R (R Z303 u15 15) u39 39)⟩,⟨(R u121 Z1265 121),(R (R Z4995 u15 15) u112 112),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R Z2158 u46 46),(R Z5465 u106 106),(R Z2158 u46 46),(R Z2158 u46 46)⟩,⟨(R u124 Z3104 124),Z6378,(R u124 Z3104 124),(R u124 Z3104 124)⟩⟩,⟨⟨Z543,(R Z4274 u106 106),Z543,Z543⟩,⟨Z1392,(R Z5096 u86 86),Z1392,Z1392⟩,⟨Z2413,(R Z5567 u112 112),Z2413,Z2413⟩,⟨Z3390,(R Z6658 u46 46),Z3390,Z3390⟩⟩,⟨⟨(R u78 Z697 78),Z4491,(R u78 Z697 78),(R u78 Z697 78)⟩,⟨Z1706,(R Z5210 u87 87),Z1706,Z1706⟩,⟨(R u53 Z2726 53),(R Z5781 u106 106),(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3620,(R Z7026 u64 64),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3837,(R Z7464 u46 46),(R u4 Z147 4)⟩,⟨(R u68 Z1010 68),(R (R (R Z4917 u15 15) u86 86) u120 120),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1964,(R Z5359 u120 120),Z1964,Z1964⟩,⟨(R u57 Z2953 57),(R Z6122 u24 24),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u68 Z367 68),(R Z4132 u86 86),(R (R Z7681 u24 24) u64 64),(R u68 Z367 68)⟩,⟨(R Z1311 u30 30),(R Z5027 u15 15),(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨Z2217,(R Z5484 u120 120),Z2217,Z2217⟩,⟨Z3197,(R (R Z6454 u24 24) u30 30),Z3197,Z3197⟩⟩,⟨⟨(R u68 Z580 68),Z4314,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R Z1441 u96 96),(R Z5130 u86 86),(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z5667 u106 106),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3446,Z6733,Z3446,Z3446⟩⟩,⟨⟨Z745,(R Z4584 u106 106),Z745,Z745⟩,⟨(R Z1764 u106 106),(R (R Z5231 u87 87) u120 120),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u117 Z2747 117),Z5806,(R u117 Z2747 117),(R u117 Z2747 117)⟩,⟨Z3674,(R Z7112 u24 24),Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3881,(R Z7562 u46 46),(R u68 Z167 68)⟩,⟨(R (R Z1070 u86 86) u87 87),(R Z4938 u15 15),(R (R Z1070 u86 86) u87 87),(R (R Z1070 u86 86) u87 87)⟩,⟨(R (R u103 Z2024 103) u111 111),Z5396,(R (R u103 Z2024 103) u111 111),(R (R u103 Z2024 103) u111 111)⟩,⟨(R u57 Z3015 57),Z6214,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4174 u86 86) u120 120),(R (R Z7744 u30 30) u46 46),(R u65 Z424 65)⟩,⟨Z1336,(R (R Z5047 u15 15) u120 120),Z1336,Z1336⟩,⟨Z2249,(R Z5505 u120 120),Z2249,Z2249⟩,⟨Z3259,(R Z6498 u31 31),Z3259,Z3259⟩⟩,⟨⟨(R u78 Z627 78),(R Z4382 u106 106),(R u78 Z627 78),(R u78 Z627 78)⟩,⟨Z1496,(R Z5159 u86 86),Z1496,Z1496⟩,⟨Z2611,Z5686,Z2611,Z2611⟩,⟨Z3527,(R Z6823 u24 24),Z3527,Z3527⟩⟩,⟨⟨(R u65 Z840 65),Z4626,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u4 Z1822 4),(R Z5277 u87 87),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2784 117),Z5831,(R u117 Z2784 117),(R u117 Z2784 117)⟩,⟨Z3725,(R Z7198 u46 46),Z3725,Z3725⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3776,(R (R Z7333 u24 24) u30 30),(R u65 Z25 65)⟩,⟨(R Z915 u86 86),(R Z4678 u120 120),(R Z915 u86 86),(R Z915 u86 86)⟩,⟨Z1871,(R (R Z5309 u87 87) u120 120),Z1871,Z1871⟩,⟨(R u57 Z2914 57),(R Z5914 u30 30),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u65 Z213 65),(R (R Z4081 u15 15) u106 106),(R (R Z7646 u24 24) u30 30),(R u65 Z213 65)⟩,⟨(R (R (R Z1233 u87 87) u96 96) u120 120),(R (R Z4969 u15 15) u106 106),(R (R (R Z1233 u87 87) u96 96) u120 120),(R (R (R Z1233 u87 87) u96 96) u120 120)⟩,⟨(R u57 Z2100 57),(R Z5427 u120 120),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u124 Z3092 124),Z6322,(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨(R Z519 u15 15),(R Z4234 u87 87),(R Z7817 u64 64),(R Z519 u15 15)⟩,⟨Z1376,(R (R Z5078 u86 86) u106 106),Z1376,Z1376⟩,⟨(R Z2344 u111 111),Z5553,(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨Z3357,(R (R Z6565 u30 30) u64 64),Z3357,Z3357⟩⟩,⟨⟨(R u78 Z685 78),Z4419,(R u78 Z685 78),(R u78 Z685 78)⟩,⟨(R (R u32 (R (R (R Z1630 u24 24) u30 30) u31 31) 32) u64 64),(R Z5186 u86 86),(R (R u32 (R (R (R Z1630 u24 24) u30 30) u31 31) 32) u64 64),(R (R u32 (R (R (R Z1630 u24 24) u30 30) u31 31) 32) u64 64)⟩,⟨(R Z2690 u60 60),(R (R Z5764 u106 106) u120 120),(R Z2690 u60 60),(R Z2690 u60 60)⟩,⟨Z3586,(R Z6970 u64 64),Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3805,(R (R Z7430 u24 24) u46 46),(R u68 (R u65 Z64 65) 68)⟩,⟨Z970,Z4732,Z970,Z970⟩,⟨Z1936,(R Z5333 u112 112),Z1936,Z1936⟩,⟨(R u121 Z2936 121),Z6050,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u103 Z322 103),(R Z4103 u15 15),(R Z7665 u24 24),(R u103 Z322 103)⟩,⟨(R u121 Z1274 121),(R Z5000 u15 15),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2189,(R Z5471 u106 106),Z2189,Z2189⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z6402 u24 24),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u4 Z548 4),Z4282,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1396,(R Z5103 u86 86),Z1396,Z1396⟩,⟨Z2463,(R Z5573 u120 120),Z2463,Z2463⟩,⟨Z3417,(R Z6678 u111 111),Z3417,Z3417⟩⟩,⟨⟨(R u78 Z701 78),Z4506,(R u78 Z701 78),(R u78 Z701 78)⟩,⟨Z1724,(R Z5216 u87 87),Z1724,Z1724⟩,⟨(R u53 Z2732 53),(R Z5788 u106 106),(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3635,(R Z7036 u64 64),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3854,(R Z7475 u46 46),(R u4 Z154 4)⟩,⟨(R u68 Z1016 68),(R (R Z4922 u15 15) u87 87),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1970,(R (R Z5375 u106 106) u112 112),Z1970,Z1970⟩,⟨(R u124 (R u121 Z2973 121) 124),Z6150,(R u124 (R u121 Z2973 121) 124),(R u124 (R u121 Z2973 121) 124)⟩⟩,⟨⟨(R u68 Z377 68),(R Z4154 u86 86),(R (R Z7685 u24 24) u111 111),(R u68 Z377 68)⟩,⟨Z1317,(R Z5031 u15 15),Z1317,Z1317⟩,⟨Z2225,(R Z5489 u112 112),Z2225,Z2225⟩,⟨Z3206,(R Z6462 u24 24),Z3206,Z3206⟩⟩,⟨⟨(R u68 Z587 68),(R Z4343 u112 112),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R (R Z1470 u30 30) u31 31),(R (R Z5134 u86 86) u120 120),(R (R Z1470 u30 30) u31 31),(R (R Z1470 u30 30) u31 31)⟩,⟨Z2579,Z5672,Z2579,Z2579⟩,⟨Z3472,(R Z6752 u24 24),Z3472,Z3472⟩⟩,⟨⟨(R Z755 u111 111),(R Z4596 u112 112),(R Z755 u111 111),(R Z755 u111 111)⟩,⟨Z1789,(R Z5249 u87 87),Z1789,Z1789⟩,⟨(R u117 Z2752 117),(R Z5812 u120 120),(R u117 Z2752 117),(R u117 Z2752 117)⟩,⟨Z3691,(R Z7124 u46 46),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3885,(R (R Z7574 u24 24) u46 46),(R u68 Z171 68)⟩,⟨(R Z1099 u24 24),(R Z4946 u15 15),(R Z1099 u24 24),(R Z1099 u24 24)⟩,⟨(R (R u103 Z2028 103) u111 111),(R Z5402 u112 112),(R (R u103 Z2028 103) u111 111),(R (R u103 Z2028 103) u111 111)⟩,⟨(R u124 (R u121 Z3029 121) 124),(R Z6246 u24 24),(R u124 (R u121 Z3029 121) 124),(R u124 (R u121 Z3029 121) 124)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4187 u86 86),(R Z7754 u30 30),(R u65 Z431 65)⟩,⟨Z1340,(R (R Z5053 u15 15) u120 120),Z1340,Z1340⟩,⟨(R Z2266 u60 60),Z5524,(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨(R (R (R Z3314 u96 96) u112 112) u120 120),Z6526,(R (R (R Z3314 u96 96) u112 112) u120 120),(R (R (R Z3314 u96 96) u112 112) u120 120)⟩⟩,⟨⟨(R u78 Z632 78),Z4392,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R u78 Z1532 78),(R Z5164 u86 86),(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨Z2639,(R Z5692 u112 112),Z2639,Z2639⟩,⟨Z3534,(R Z6840 u30 30),Z3534,Z3534⟩⟩,⟨⟨(R u65 Z851 65),(R Z4636 u120 120),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u4 Z1831 4),(R Z5283 u87 87),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2806,(R Z5841 u112 112),Z2806,Z2806⟩,⟨Z3732,(R (R Z7229 u24 24) u31 31),Z3732,Z3732⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3739,(R Z7244 u46 46),(R u1 Z8 1)⟩,⟨Z875,(R Z4652 u112 112),Z875,Z875⟩,⟨(R u4 Z1838 4),(R Z5291 u87 87),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2819 53),(R (R Z5848 u112 112) u120 120),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u1 Z176 1),(R (R Z4049 u15 15) u86 86),(R Z7624 u111 111),(R u1 Z176 1)⟩,⟨Z1148,(R Z4952 u15 15),Z1148,Z1148⟩,⟨Z2050,Z5411,Z2050,Z2050⟩,⟨(R u121 Z3040 121),(R Z6278 u46 46),(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨(R Z461 u14 14),(R Z4198 u87 87),(R (R (R Z7765 u30 30) u46 46) u64 64),(R Z461 u14 14)⟩,⟨Z1350,(R (R (R Z5063 u86 86) u87 87) u106 106),Z1350,Z1350⟩,⟨(R (R Z2290 u106 106) u112 112),Z5530,(R (R Z2290 u106 106) u112 112),(R (R Z2290 u106 106) u112 112)⟩,⟨Z3323,(R Z6538 u30 30),Z3323,Z3323⟩⟩,⟨⟨Z639,Z4398,Z639,Z639⟩,⟨Z1591,(R Z5171 u86 86),Z1591,Z1591⟩,⟨Z2659,Z5700,Z2659,Z2659⟩,⟨Z3543,(R Z6889 u24 24),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3784,(R (R Z7340 u24 24) u111 111),(R u65 Z31 65)⟩,⟨Z935,(R Z4694 u120 120),Z935,Z935⟩,⟨(R u117 (R u103 Z1900 103) 117),Z5318,(R u117 (R u103 Z1900 103) 117),(R u117 (R u103 Z1900 103) 117)⟩,⟨(R u57 Z2921 57),(R Z5990 u30 30),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z228,(R Z4086 u15 15),(R (R (R Z7651 u24 24) u30 30) u64 64),Z228⟩,⟨(R u57 Z1244 57),(R Z4974 u15 15),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u121 Z2126 121),Z5446,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u124 Z3097 124),Z6342,(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩,⟨⟨Z529,(R Z4252 u87 87),(R (R Z7837 u46 46) u111 111),Z529⟩,⟨Z1384,(R (R Z5084 u86 86) u120 120),Z1384,Z1384⟩,⟨(R u78 Z2383 78),(R Z5559 u112 112),(R u78 Z2383 78),(R u78 Z2383 78)⟩,⟨Z3376,(R Z6614 u46 46),Z3376,Z3376⟩⟩,⟨⟨(R u78 Z690 78),Z4477,(R u78 Z690 78),(R u78 Z690 78)⟩,⟨(R u1 Z1666 1),(R Z5196 u87 87),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u124 Z2706 124),(R (R (R Z5770 u106 106) u112 112) u120 120),(R u124 Z2706 124),(R u124 Z2706 124)⟩,⟨Z3595,(R Z6980 u24 24),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3828,(R Z7445 u30 30),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u4 Z986 4),(R (R Z4909 u15 15) u86 86),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R Z1949 u46 46),Z5339,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u121 Z2942 121),Z6082,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u4 Z341 4),(R Z4118 u15 15),(R Z7673 u24 24),(R u4 Z341 4)⟩,⟨Z1282,(R (R (R Z5017 u15 15) u106 106) u120 120),Z1282,Z1282⟩,⟨Z2198,Z5476,Z2198,Z2198⟩,⟨Z3158,Z6422,Z3158,Z3158⟩⟩,⟨⟨(R u4 Z560 4),Z4293,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R Z1418 u60 60),(R Z5109 u86 86),(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨(R (R Z2480 u46 46) u64 64),Z5580,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3425,(R Z6694 u46 46),Z3425,Z3425⟩⟩,⟨⟨Z733,(R Z4559 u106 106),Z733,Z733⟩,⟨Z1738,(R Z5223 u87 87),Z1738,Z1738⟩,⟨(R u117 Z2739 117),(R Z5796 u112 112),(R u117 Z2739 117),(R u117 Z2739 117)⟩,⟨Z3644,(R Z7070 u24 24),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3874,(R (R Z7503 u24 24) u31 31),(R u68 Z160 68)⟩,⟨(R u53 Z1032 53),(R (R Z4929 u15 15) u87 87),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1975,Z5384,Z1975,Z1975⟩,⟨(R u121 Z2981 121),Z6174,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4163 u86 86) u112 112),(R Z7723 u46 46),(R u1 Z389 1)⟩,⟨Z1326,(R (R Z5037 u15 15) u112 112),Z1326,Z1326⟩,⟨(R Z2238 u111 111),(R Z5495 u120 120),(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨(R (R Z3233 u31 31) u64 64),(R (R Z6478 u24 24) u46 46),(R (R Z3233 u31 31) u64 64),(R (R Z3233 u31 31) u64 64)⟩⟩,⟨⟨Z618,(R Z4356 u120 120),Z618,Z618⟩,⟨Z1476,(R (R (R Z5150 u86 86) u106 106) u112 112),Z1476,Z1476⟩,⟨Z2600,Z5678,Z2600,Z2600⟩,⟨Z3493,(R Z6794 u24 24),Z3493,Z3493⟩⟩,⟨⟨(R u32 Z778 32),Z4604,(R u32 Z778 32),(R u32 Z778 32)⟩,⟨Z1799,(R Z5257 u87 87),Z1799,Z1799⟩,⟨(R u53 Z2757 53),(R (R Z5819 u112 112) u120 120),(R u53 Z2757 53),(R u53 Z2757 53)⟩,⟨Z3712,(R (R Z7142 u31 31) u111 111),Z3712,Z3712⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3757,(R (R Z7254 u30 30) u111 111),(R u1 Z14 1)⟩,⟨Z888,(R (R Z4660 u112 112) u120 120),Z888,Z888⟩,⟨(R u68 Z1854 68),(R (R Z5299 u87 87) u120 120),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 (R u103 Z2846 103) 117),Z5856,(R u117 (R u103 Z2846 103) 117),(R u117 (R u103 Z2846 103) 117)⟩⟩,⟨⟨(R u1 Z186 1),(R (R Z4054 u15 15) u87 87),(R (R Z7639 u24 24) u46 46),(R u1 Z186 1)⟩,⟨(R (R Z1153 u24 24) u31 31),(R (R Z4959 u15 15) u112 112),(R (R Z1153 u24 24) u31 31),(R (R Z1153 u24 24) u31 31)⟩,⟨(R u103 Z2057 103),Z5419,(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨(R u124 Z3085 124),Z6294,(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨(R u78 Z472 78),(R (R Z4216 u87 87) u106 106),(R (R (R Z7791 u31 31) u46 46) u111 111),(R u78 Z472 78)⟩,⟨(R Z1366 u31 31),(R (R Z5067 u86 86) u87 87),(R Z1366 u31 31),(R Z1366 u31 31)⟩,⟨(R Z2318 u46 46),(R Z5545 u106 106),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3337,(R Z6549 u30 30),Z3337,Z3337⟩⟩,⟨⟨Z651,(R Z4408 u120 120),Z651,Z651⟩,⟨(R (R Z1600 u87 87) u96 96),(R (R Z5176 u86 86) u112 112),(R (R Z1600 u87 87) u96 96),(R (R Z1600 u87 87) u96 96)⟩,⟨Z2665,Z5707,Z2665,Z2665⟩,⟨Z3569,(R Z6914 u111 111),Z3569,Z3569⟩⟩⟩,⟨⟨⟨Z35,Z3792,(R (R Z7396 u64 64) u111 111),Z35⟩,⟨Z952,Z4706,Z952,Z952⟩,⟨(R u117 (R u103 Z1911 103) 117),(R Z5323 u120 120),(R u117 (R u103 Z1911 103) 117),(R u117 (R u103 Z1911 103) 117)⟩,⟨(R u57 Z2928 57),(R Z6018 u111 111),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u78 Z263 78),(R Z4092 u15 15),(R (R (R Z7657 u24 24) u31 31) u111 111),(R u78 Z263 78)⟩,⟨(R u57 Z1251 57),(R (R Z4992 u15 15) u106 106),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2151,(R Z5450 u120 120),Z2151,Z2151⟩,⟨(R u124 Z3101 124),Z6358,(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩,⟨⟨Z538,Z4265,Z538,Z538⟩,⟨Z1389,(R (R Z5092 u86 86) u106 106),Z1389,Z1389⟩,⟨Z2402,Z5564,Z2402,Z2402⟩,⟨Z3384,(R Z6642 u111 111),Z3384,Z3384⟩⟩,⟨⟨(R u78 Z694 78),(R Z4487 u112 112),(R u78 Z694 78),(R u78 Z694 78)⟩,⟨(R u65 Z1694 65),(R Z5206 u87 87),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u53 Z2722 53),(R Z5777 u106 106),(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3615,(R Z6993 u30 30),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3832,(R (R Z7450 u30 30) u111 111),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u68 Z1004 68),(R (R (R Z4914 u15 15) u86 86) u112 112),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1959,(R Z5356 u112 112),Z1959,Z1959⟩,⟨Z2946,(R Z6098 u64 64),Z2946,Z2946⟩⟩,⟨⟨(R u68 Z361 68),(R Z4126 u86 86),(R (R Z7677 u24 24) u64 64),(R u68 Z361 68)⟩,⟨Z1308,(R (R Z5022 u15 15) u112 112),Z1308,Z1308⟩,⟨Z2213,(R Z5481 u112 112),Z2213,Z2213⟩,⟨(R (R (R Z3182 u30 30) u46 46) u64 64),(R Z6446 u64 64),(R (R (R Z3182 u30 30) u46 46) u64 64),(R (R (R Z3182 u30 30) u46 46) u64 64)⟩⟩,⟨⟨(R u4 Z566 4),(R Z4298 u120 120),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u124 Z1430 124),(R Z5114 u86 86),(R u124 Z1430 124),(R u124 Z1430 124)⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z5664 u106 106),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3441,(R (R Z6706 u64 64) u111 111),Z3441,Z3441⟩⟩,⟨⟨Z739,(R Z4567 u106 106),Z739,Z739⟩,⟨Z1761,(R (R Z5228 u87 87) u112 112),Z1761,Z1761⟩,⟨(R u117 Z2743 117),Z5802,(R u117 Z2743 117),(R u117 Z2743 117)⟩,⟨Z3651,(R Z7107 u24 24),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3878,(R Z7518 u46 46),(R u68 Z164 68)⟩,⟨(R u53 Z1039 53),(R (R (R Z4933 u15 15) u87 87) u120 120),(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨(R u103 Z2009 103),(R Z5390 u112 112),(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R u57 Z3012 57),(R Z6194 u30 30),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4167 u86 86),(R (R Z7735 u30 30) u31 31),(R u65 Z418 65)⟩,⟨Z1331,(R Z5042 u15 15),Z1331,Z1331⟩,⟨Z2242,Z5501,Z2242,Z2242⟩,⟨Z3244,(R (R Z6492 u24 24) u64 64),Z3244,Z3244⟩⟩,⟨⟨(R (R Z622 u14 14) u15 15),Z4368,(R (R Z622 u14 14) u15 15),(R (R Z622 u14 14) u15 15)⟩,⟨Z1485,(R (R Z5156 u86 86) u106 106),Z1485,Z1485⟩,⟨Z2608,Z5682,Z2608,Z2608⟩,⟨Z3501,(R Z6818 u24 24),Z3501,Z3501⟩⟩,⟨⟨(R (R Z809 u96 96) u112 112),Z4619,(R (R Z809 u96 96) u112 112),(R (R Z809 u96 96) u112 112)⟩,⟨(R u103 Z1808 103),(R (R (R Z5273 u87 87) u106 106) u120 120),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u53 Z2761 53),Z5827,(R u53 Z2761 53),(R u53 Z2761 53)⟩,⟨Z3719,(R Z7190 u24 24),Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3762,(R (R Z7289 u46 46) u64 64),(R u65 Z21 65)⟩,⟨(R Z911 u86 86),(R Z4671 u112 112),(R Z911 u86 86),(R Z911 u86 86)⟩,⟨(R u68 Z1862 68),(R Z5305 u87 87),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R (R Z2883 u24 24) u64 64),(R Z5865 u120 120),(R (R Z2883 u24 24) u64 64),(R (R Z2883 u24 24) u64 64)⟩⟩,⟨⟨(R u65 Z207 65),(R Z4066 u15 15),(R (R (R Z7643 u24 24) u30 30) u31 31),(R u65 Z207 65)⟩,⟨(R (R (R (R Z1230 u86 86) u87 87) u96 96) u120 120),(R Z4964 u15 15),(R (R (R (R Z1230 u86 86) u87 87) u96 96) u120 120),(R (R (R (R Z1230 u86 86) u87 87) u96 96) u120 120)⟩,⟨(R u57 Z2086 57),(R Z5424 u112 112),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u124 Z3089 124),(R Z6309 u30 30),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨(R Z514 u15 15),(R (R Z4227 u87 87) u112 112),(R Z7804 u46 46),(R Z514 u15 15)⟩,⟨Z1373,(R Z5073 u86 86),Z1373,Z1373⟩,⟨Z2326,(R Z5550 u106 106),Z2326,Z2326⟩,⟨Z3352,(R (R Z6557 u30 30) u111 111),Z3352,Z3352⟩⟩,⟨⟨(R u78 Z682 78),Z4416,(R u78 Z682 78),(R u78 Z682 78)⟩,⟨(R (R Z1604 u87 87) u96 96),(R Z5182 u86 86),(R (R Z1604 u87 87) u96 96),(R (R Z1604 u87 87) u96 96)⟩,⟨Z2673,(R Z5760 u106 106),Z2673,Z2673⟩,⟨Z3575,(R Z6945 u64 64),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3800,(R (R Z7424 u24 24) u30 30),(R u4 (R u1 Z39 1) 4)⟩,⟨Z967,(R Z4718 u120 120),Z967,Z967⟩,⟨Z1924,(R Z5330 u106 106),Z1924,Z1924⟩,⟨(R u121 Z2932 121),Z6034,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R (R Z307 u15 15) u39 39),(R Z4098 u15 15),(R Z7662 u24 24),(R (R Z307 u15 15) u39 39)⟩,⟨(R u121 Z1268 121),(R Z4996 u15 15),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2159 u46 46),(R (R Z5466 u106 106) u112 112),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z6386 u46 46),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z544,(R Z4275 u106 106),Z544,Z544⟩,⟨Z1393,(R (R Z5098 u86 86) u120 120),Z1393,Z1393⟩,⟨(R (R Z2426 u15 15) u39 39),(R (R Z5568 u112 112) u120 120),(R (R Z2426 u15 15) u39 39),(R (R Z2426 u15 15) u39 39)⟩,⟨Z3412,(R Z6662 u111 111),Z3412,Z3412⟩⟩,⟨⟨(R u78 Z698 78),Z4493,(R u78 Z698 78),(R u78 Z698 78)⟩,⟨Z1712,(R (R Z5212 u87 87) u106 106),Z1712,Z1712⟩,⟨(R u53 Z2728 53),(R Z5782 u106 106),(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3629,(R Z7030 u64 64),Z3629,Z3629⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3839,Z7466,(R u4 Z149 4)⟩,⟨(R u68 Z1012 68),(R (R Z4919 u15 15) u86 86),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1965,Z5361,Z1965,Z1965⟩,⟨(R u57 Z2954 57),(R Z6129 u30 30),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u68 Z371 68),(R Z4133 u86 86),(R (R (R Z7682 u24 24) u46 46) u111 111),(R u68 Z371 68)⟩,⟨(R Z1313 u30 30),(R Z5028 u15 15),(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨Z2219,Z5486,Z2219,Z2219⟩,⟨Z3199,(R (R Z6455 u24 24) u30 30),Z3199,Z3199⟩⟩,⟨⟨(R u68 Z581 68),Z4316,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1447,(R (R Z5131 u86 86) u112 112),Z1447,Z1447⟩,⟨(R u121 (R u117 Z2551 117) 121),(R (R Z5668 u106 106) u120 120),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3469,Z6734,Z3469,Z3469⟩⟩,⟨⟨Z748,(R Z4588 u106 106),Z748,Z748⟩,⟨Z1765,(R Z5233 u87 87),Z1765,Z1765⟩,⟨(R u117 Z2748 117),(R Z5807 u120 120),(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨Z3675,(R (R Z7114 u24 24) u46 46),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3882,(R Z7567 u24 24),(R u68 Z168 68)⟩,⟨Z1082,(R (R Z4942 u15 15) u106 106),Z1082,Z1082⟩,⟨(R (R u103 Z2025 103) u111 111),(R Z5397 u112 112),(R (R u103 Z2025 103) u111 111),(R (R u103 Z2025 103) u111 111)⟩,⟨(R u124 (R u121 Z3026 121) 124),(R Z6218 u46 46),(R u124 (R u121 Z3026 121) 124),(R u124 (R u121 Z3026 121) 124)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4182 u86 86),(R (R Z7745 u30 30) u111 111),(R u65 Z427 65)⟩,⟨Z1337,(R Z5049 u15 15),Z1337,Z1337⟩,⟨Z2253,Z5508,Z2253,Z2253⟩,⟨(R Z3260 u111 111),Z6510,(R Z3260 u111 111),(R Z3260 u111 111)⟩⟩,⟨⟨(R u78 Z628 78),(R Z4384 u106 106),(R u78 Z628 78),(R u78 Z628 78)⟩,⟨Z1497,(R Z5160 u86 86),Z1497,Z1497⟩,⟨Z2613,(R Z5687 u112 112),Z2613,Z2613⟩,⟨Z3528,(R (R Z6825 u24 24) u46 46),Z3528,Z3528⟩⟩,⟨⟨(R u65 Z843 65),Z4628,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u4 Z1825 4),(R (R Z5278 u87 87) u112 112),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2785 117),(R Z5833 u120 120),(R u117 Z2785 117),(R u117 Z2785 117)⟩,⟨Z3726,Z7220,Z3726,Z3726⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3778,(R (R Z7334 u24 24) u31 31),(R u65 Z27 65)⟩,⟨(R Z916 u86 86),Z4686,(R Z916 u86 86),(R Z916 u86 86)⟩,⟨(R u53 Z1879 53),(R Z5312 u87 87),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u57 Z2916 57),Z5970,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u65 Z214 65),(R (R Z4082 u15 15) u106 106),(R (R Z7647 u24 24) u30 30),(R u65 Z214 65)⟩,⟨(R (R (R Z1234 u86 86) u96 96) u120 120),(R Z4970 u15 15),(R (R (R Z1234 u86 86) u96 96) u120 120),(R (R (R Z1234 u86 86) u96 96) u120 120)⟩,⟨(R u57 Z2102 57),Z5429,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u124 Z3093 124),Z6326,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨Z520,(R Z4236 u87 87),Z7821,Z520⟩,⟨Z1377,(R Z5079 u86 86),Z1377,Z1377⟩,⟨(R Z2345 u111 111),Z5554,(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨Z3359,(R Z6578 u31 31),Z3359,Z3359⟩⟩,⟨⟨(R u78 Z686 78),Z4420,(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R (R u32 (R (R Z1631 u24 24) u31 31) 32) u64 64),(R (R Z5188 u86 86) u120 120),(R (R u32 (R (R Z1631 u24 24) u31 31) 32) u64 64),(R (R u32 (R (R Z1631 u24 24) u31 31) 32) u64 64)⟩,⟨(R Z2692 u60 60),(R Z5766 u106 106),(R Z2692 u60 60),(R Z2692 u60 60)⟩,⟨Z3589,(R Z6971 u24 24),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3806,(R (R Z7431 u24 24) u111 111),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u4 Z973 4),(R (R (R Z4904 u15 15) u86 86) u87 87),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1937,Z5334,Z1937,Z1937⟩,⟨(R u121 Z2937 121),(R Z6054 u24 24),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R Z328 u87 87),(R Z4104 u15 15),(R (R Z7666 u24 24) u64 64),(R Z328 u87 87)⟩,⟨(R u121 Z1276 121),(R Z5001 u15 15),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2190,(R Z5472 u106 106),Z2190,Z2190⟩,⟨(R u121 (R u117 Z3136 117) 121),Z6406,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u4 Z551 4),(R Z4285 u112 112),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u32 Z1399 32),(R (R Z5105 u86 86) u106 106),(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨Z2472,Z5575,Z2472,Z2472⟩,⟨Z3418,Z6682,Z3418,Z3418⟩⟩,⟨⟨(R u78 Z702 78),Z4510,(R u78 Z702 78),(R u78 Z702 78)⟩,⟨Z1729,(R Z5217 u87 87),Z1729,Z1729⟩,⟨(R u53 Z2735 53),(R Z5789 u112 112),(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3637,Z7038,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3861,Z7477,(R u4 Z155 4)⟩,⟨Z1018,(R (R Z4923 u15 15) u87 87),Z1018,Z1018⟩,⟨Z1971,(R (R Z5378 u106 106) u120 120),Z1971,Z1971⟩,⟨(R u124 (R u121 Z2974 121) 124),(R Z6154 u46 46),(R u124 (R u121 Z2974 121) 124),(R u124 (R u121 Z2974 121) 124)⟩⟩,⟨⟨(R u68 Z378 68),(R Z4156 u86 86),(R (R (R Z7686 u24 24) u64 64) u111 111),(R u68 Z378 68)⟩,⟨Z1319,(R (R Z5032 u15 15) u120 120),Z1319,Z1319⟩,⟨Z2230,(R (R Z5490 u112 112) u120 120),Z2230,Z2230⟩,⟨Z3207,(R Z6466 u24 24),Z3207,Z3207⟩⟩,⟨⟨(R u68 Z589 68),Z4346,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R (R Z1471 u30 30) u31 31),(R Z5136 u86 86),(R (R Z1471 u30 30) u31 31),(R (R Z1471 u30 30) u31 31)⟩,⟨Z2581,(R Z5673 u112 112),Z2581,Z2581⟩,⟨Z3475,(R Z6767 u24 24),Z3475,Z3475⟩⟩,⟨⟨(R Z756 u111 111),Z4598,(R Z756 u111 111),(R Z756 u111 111)⟩,⟨(R Z1790 u39 39),(R Z5250 u87 87),(R Z1790 u39 39),(R Z1790 u39 39)⟩,⟨Z2753,(R Z5813 u120 120),Z2753,Z2753⟩,⟨Z3692,(R (R Z7128 u30 30) u31 31),Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3886,(R (R Z7575 u24 24) u111 111),(R u68 Z172 68)⟩,⟨(R (R Z1100 u24 24) u30 30),(R Z4947 u15 15),(R (R Z1100 u24 24) u30 30),(R (R Z1100 u24 24) u30 30)⟩,⟨(R (R u103 Z2029 103) u111 111),(R Z5404 u120 120),(R (R u103 Z2029 103) u111 111),(R (R u103 Z2029 103) u111 111)⟩,⟨(R u121 Z3036 121),Z6249,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨Z436,(R Z4190 u87 87),(R (R Z7756 u30 30) u111 111),Z436⟩,⟨Z1341,(R Z5056 u15 15),Z1341,Z1341⟩,⟨(R Z2267 u60 60),(R Z5525 u112 112),(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨Z3317,(R Z6530 u64 64),Z3317,Z3317⟩⟩,⟨⟨(R u78 Z633 78),(R Z4393 u112 112),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨Z1533,(R (R Z5165 u86 86) u112 112),Z1533,Z1533⟩,⟨Z2647,(R Z5694 u120 120),Z2647,Z2647⟩,⟨Z3536,(R Z6842 u30 30),Z3536,Z3536⟩⟩,⟨⟨(R u65 Z854 65),Z4644,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u4 Z1833 4),(R Z5284 u87 87),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2807 53),(R Z5842 u112 112),(R u53 Z2807 53),(R u53 Z2807 53)⟩,⟨Z3733,(R Z7232 u24 24),Z3733,Z3733⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3741,(R (R Z7248 u30 30) u31 31),(R u1 Z9 1)⟩,⟨Z877,(R Z4653 u112 112),Z877,Z877⟩,⟨(R u68 Z1848 68),(R (R (R Z5294 u87 87) u112 112) u120 120),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2821 53),(R (R Z5849 u112 112) u120 120),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u1 Z180 1),(R (R Z4050 u15 15) u86 86),(R (R Z7633 u24 24) u30 30),(R u1 Z180 1)⟩,⟨(R (R Z1150 u24 24) u31 31),(R Z4954 u15 15),(R (R Z1150 u24 24) u31 31),(R (R Z1150 u24 24) u31 31)⟩,⟨(R Z2052 u39 39),(R Z5413 u120 120),(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨(R u121 Z3041 121),(R Z6282 u111 111),(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨(R Z462 u14 14),(R Z4200 u87 87),(R (R Z7773 u31 31) u111 111),(R Z462 u14 14)⟩,⟨Z1351,(R (R Z5064 u86 86) u87 87),Z1351,Z1351⟩,⟨Z2295,Z5531,Z2295,Z2295⟩,⟨Z3327,(R Z6541 u30 30),Z3327,Z3327⟩⟩,⟨⟨Z641,Z4399,Z641,Z641⟩,⟨Z1592,(R (R Z5172 u86 86) u112 112),Z1592,Z1592⟩,⟨Z2660,Z5701,Z2660,Z2660⟩,⟨Z3563,(R Z6900 u64 64),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3786,(R (R Z7342 u24 24) u64 64),(R u65 Z32 65)⟩,⟨Z941,Z4701,Z941,Z941⟩,⟨(R u117 Z1905 117),(R Z5320 u112 112),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u57 Z2922 57),Z6002,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z244,(R Z4087 u15 15),(R (R Z7652 u24 24) u31 31),Z244⟩,⟨(R u57 Z1245 57),(R (R Z4975 u15 15) u120 120),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u121 Z2128 121),(R Z5447 u112 112),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u124 Z3098 124),(R Z6346 u64 64),(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨Z531,Z4254,(R Z7842 u64 64),Z531⟩,⟨Z1386,(R Z5087 u86 86),Z1386,Z1386⟩,⟨(R u78 Z2384 78),Z5560,(R u78 Z2384 78),(R u78 Z2384 78)⟩,⟨Z3378,(R Z6626 u64 64),Z3378,Z3378⟩⟩,⟨⟨(R u78 Z691 78),Z4478,(R u78 Z691 78),(R u78 Z691 78)⟩,⟨Z1680,(R (R Z5201 u87 87) u112 112),Z1680,Z1680⟩,⟨(R u124 Z2707 124),(R (R Z5772 u106 106) u112 112),(R u124 Z2707 124),(R u124 Z2707 124)⟩,⟨Z3596,(R (R Z6981 u24 24) u64 64),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3829,(R Z7447 u30 30),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u4 Z990 4),(R (R (R Z4911 u15 15) u86 86) u106 106),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R Z1950 u46 46),(R Z5353 u106 106),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u121 Z2943 121),(R Z6086 u46 46),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u4 Z345 4),(R Z4120 u15 15),(R (R Z7674 u24 24) u46 46),(R u4 Z345 4)⟩,⟨Z1288,(R (R Z5019 u15 15) u106 106),Z1288,Z1288⟩,⟨Z2207,(R Z5477 u120 120),Z2207,Z2207⟩,⟨(R (R Z3179 u46 46) u64 64),Z6426,(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R u4 Z561 4),Z4294,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1423,(R Z5110 u86 86),Z1423,Z1423⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z5582 u120 120),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3427,(R (R Z6698 u46 46) u64 64),Z3427,Z3427⟩⟩,⟨⟨Z734,(R (R Z4561 u106 106) u112 112),Z734,Z734⟩,⟨Z1744,(R (R Z5225 u87 87) u106 106),Z1744,Z1744⟩,⟨(R u117 Z2740 117),(R (R Z5798 u112 112) u120 120),(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3645,Z7071,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3875,(R Z7504 u24 24),(R u68 Z161 68)⟩,⟨(R u53 Z1033 53),(R (R (R Z4930 u15 15) u87 87) u112 112),(R u53 Z1033 53),(R u53 Z1033 53)⟩,⟨Z1976,Z5385,Z1976,Z1976⟩,⟨Z2999,Z6182,Z2999,Z2999⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4164 u86 86) u112 112),(R Z7728 u46 46),(R u1 Z392 1)⟩,⟨Z1328,(R (R (R Z5038 u15 15) u112 112) u120 120),Z1328,Z1328⟩,⟨Z2239,Z5497,Z2239,Z2239⟩,⟨(R (R Z3234 u31 31) u64 64),(R Z6486 u24 24),(R (R Z3234 u31 31) u64 64),(R (R Z3234 u31 31) u64 64)⟩⟩,⟨⟨Z619,Z4362,Z619,Z619⟩,⟨Z1479,(R (R Z5151 u86 86) u106 106),Z1479,Z1479⟩,⟨Z2601,Z5679,Z2601,Z2601⟩,⟨Z3495,(R Z6796 u30 30),Z3495,Z3495⟩⟩,⟨⟨(R (R Z780 u14 14) u15 15),(R Z4606 u120 120),(R (R Z780 u14 14) u15 15),(R (R Z780 u14 14) u15 15)⟩,⟨(R u103 Z1802 103),(R (R Z5269 u87 87) u106 106),(R u103 Z1802 103),(R u103 Z1802 103)⟩,⟨(R u53 Z2758 53),(R Z5822 u112 112),(R u53 Z2758 53),(R u53 Z2758 53)⟩,⟨Z3713,(R Z7148 u46 46),Z3713,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3758,(R (R Z7261 u31 31) u46 46),(R u1 Z16 1)⟩,⟨Z892,(R Z4668 u112 112),Z892,Z892⟩,⟨(R u68 Z1857 68),(R Z5301 u87 87),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2865,(R Z5858 u120 120),Z2865,Z2865⟩⟩,⟨⟨(R u1 Z188 1),(R Z4057 u15 15),(R (R Z7640 u24 24) u111 111),(R u1 Z188 1)⟩,⟨(R (R Z1154 u24 24) u31 31),(R Z4960 u15 15),(R (R Z1154 u24 24) u31 31),(R (R Z1154 u24 24) u31 31)⟩,⟨(R u103 Z2060 103),(R Z5421 u106 106),(R u103 Z2060 103),(R u103 Z2060 103)⟩,⟨(R u124 Z3086 124),Z6298,(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨(R u78 Z478 78),(R Z4218 u87 87),(R (R (R Z7793 u31 31) u46 46) u64 64),(R u78 Z478 78)⟩,⟨Z1368,(R (R (R Z5069 u86 86) u87 87) u120 120),Z1368,Z1368⟩,⟨(R Z2319 u46 46),(R Z5546 u106 106),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3339,(R Z6550 u30 30),Z3339,Z3339⟩⟩,⟨⟨(R u78 Z679 78),Z4413,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R (R Z1601 u87 87) u96 96),(R (R Z5177 u86 86) u112 112),(R (R Z1601 u87 87) u96 96),(R (R Z1601 u87 87) u96 96)⟩,⟨Z2666,(R Z5753 u106 106),Z2666,Z2666⟩,⟨Z3570,(R Z6916 u64 64),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3793,(R Z7407 u46 46),(R u4 (R u1 Z36 1) 4)⟩,⟨Z958,Z4707,Z958,Z958⟩,⟨(R u117 (R u103 Z1913 103) 117),Z5325,(R u117 (R u103 Z1913 103) 117),(R u117 (R u103 Z1913 103) 117)⟩,⟨(R u57 Z2929 57),Z6022,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R Z277 u86 86),(R (R Z4093 u15 15) u112 112),(R (R (R Z7659 u24 24) u31 31) u64 64),(R Z277 u86 86)⟩,⟨(R u57 Z1253 57),(R Z4993 u15 15),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2152,Z5452,Z2152,Z2152⟩,⟨(R u124 Z3102 124),(R Z6361 u30 30),(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩,⟨⟨Z540,Z4266,Z540,Z540⟩,⟨Z1390,(R Z5094 u86 86),Z1390,Z1390⟩,⟨Z2404,Z5565,Z2404,Z2404⟩,⟨Z3385,Z6646,Z3385,Z3385⟩⟩,⟨⟨(R u78 Z695 78),(R Z4488 u112 112),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R u65 Z1700 65),(R Z5207 u87 87),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u53 Z2724 53),(R Z5778 u106 106),(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3617,(R Z7015 u64 64),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3833,Z7461,(R u4 Z144 4)⟩,⟨(R u68 Z1006 68),(R (R Z4915 u15 15) u86 86),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1961,Z5357,Z1961,Z1961⟩,⟨(R u57 Z2951 57),(R Z6100 u64 64),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u68 Z365 68),(R Z4128 u86 86),(R (R Z7678 u24 24) u46 46),(R u68 Z365 68)⟩,⟨(R Z1309 u30 30),(R Z5024 u15 15),(R Z1309 u30 30),(R Z1309 u30 30)⟩,⟨Z2214,Z5482,Z2214,Z2214⟩,⟨(R (R Z3183 u30 30) u46 46),(R Z6450 u24 24),(R (R Z3183 u30 30) u46 46),(R (R Z3183 u30 30) u46 46)⟩⟩,⟨⟨(R u68 Z574 68),Z4306,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u124 Z1435 124),(R (R Z5128 u86 86) u106 106),(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R (R Z5665 u106 106) u112 112),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3443,(R Z6710 u64 64),Z3443,Z3443⟩⟩,⟨⟨Z742,(R Z4569 u106 106),Z742,Z742⟩,⟨(R Z1762 u106 106),(R Z5229 u87 87),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u117 Z2744 117),(R Z5803 u120 120),(R u117 Z2744 117),(R u117 Z2744 117)⟩,⟨Z3663,(R (R Z7108 u24 24) u30 30),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3879,(R Z7523 u30 30),(R u68 Z165 68)⟩,⟨(R u117 Z1067 117),(R (R Z4935 u15 15) u87 87),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u103 Z2010 103),Z5392,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u57 Z3013 57),Z6206,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4168 u86 86),(R (R Z7736 u30 30) u31 31),(R u65 Z421 65)⟩,⟨Z1334,(R Z5045 u15 15),Z1334,Z1334⟩,⟨Z2243,Z5502,Z2243,Z2243⟩,⟨Z3246,(R Z6493 u30 30),Z3246,Z3246⟩⟩,⟨⟨(R (R Z623 u14 14) u15 15),Z4374,(R (R Z623 u14 14) u15 15),(R (R Z623 u14 14) u15 15)⟩,⟨Z1487,(R Z5157 u86 86),Z1487,Z1487⟩,⟨Z2609,(R Z5683 u120 120),Z2609,Z2609⟩,⟨Z3505,(R (R Z6819 u24 24) u30 30),Z3505,Z3505⟩⟩,⟨⟨Z811,Z4620,Z811,Z811⟩,⟨Z1815,(R (R Z5275 u87 87) u106 106),Z1815,Z1815⟩,⟨(R u53 Z2762 53),(R Z5828 u120 120),(R u53 Z2762 53),(R u53 Z2762 53)⟩,⟨Z3721,Z7191,Z3721,Z3721⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3763,(R Z7295 u24 24),(R u65 Z22 65)⟩,⟨(R Z913 u86 86),(R Z4672 u112 112),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨(R u68 Z1863 68),(R Z5306 u87 87),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R (R Z2884 u24 24) u64 64),Z5868,(R (R Z2884 u24 24) u64 64),(R (R Z2884 u24 24) u64 64)⟩⟩,⟨⟨(R u65 Z208 65),(R Z4068 u15 15),(R (R Z7644 u24 24) u30 30),(R u65 Z208 65)⟩,⟨(R (R (R Z1231 u86 86) u87 87) u120 120),(R Z4965 u15 15),(R (R (R Z1231 u86 86) u87 87) u120 120),(R (R (R Z1231 u86 86) u87 87) u120 120)⟩,⟨(R u57 Z2089 57),Z5425,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u124 Z3090 124),(R Z6310 u30 30),(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩,⟨⟨(R Z515 u15 15),(R Z4230 u87 87),Z7806,(R Z515 u15 15)⟩,⟨Z1374,(R Z5074 u86 86),Z1374,Z1374⟩,⟨Z2328,Z5551,Z2328,Z2328⟩,⟨Z3353,(R Z6561 u30 30),Z3353,Z3353⟩⟩,⟨⟨(R u78 Z683 78),Z4417,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R (R u32 (R (R (R Z1628 u24 24) u30 30) u31 31) 32) u64 64),(R (R Z5183 u86 86) u120 120),(R (R u32 (R (R (R Z1628 u24 24) u30 30) u31 31) 32) u64 64),(R (R u32 (R (R (R Z1628 u24 24) u30 30) u31 31) 32) u64 64)⟩,⟨Z2678,(R (R Z5761 u106 106) u112 112),Z2678,Z2678⟩,⟨Z3577,(R Z6947 u24 24),Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3801,(R Z7428 u24 24),(R u68 (R u65 Z62 65) 68)⟩,⟨(R Z968 u87 87),(R Z4720 u120 120),(R Z968 u87 87),(R Z968 u87 87)⟩,⟨Z1928,Z5331,Z1928,Z1928⟩,⟨(R u121 Z2933 121),Z6042,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u103 Z311 103),(R Z4101 u15 15),(R (R Z7663 u24 24) u46 46),(R u103 Z311 103)⟩,⟨(R u121 Z1270 121),(R Z4997 u15 15),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2161 u46 46),(R Z5467 u106 106),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u57 (R u53 Z3116 53) 57),Z6394,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z545,(R Z4276 u106 106),Z545,Z545⟩,⟨Z1394,(R Z5100 u86 86),Z1394,Z1394⟩,⟨Z2459,(R Z5570 u112 112),Z2459,Z2459⟩,⟨Z3413,(R Z6670 u64 64),Z3413,Z3413⟩⟩,⟨⟨(R u78 Z699 78),(R Z4498 u120 120),(R u78 Z699 78),(R u78 Z699 78)⟩,⟨Z1720,(R Z5214 u87 87),Z1720,Z1720⟩,⟨(R u53 Z2729 53),(R (R Z5784 u106 106) u120 120),(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3632,(R (R Z7033 u46 46) u64 64),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3840,(R Z7470 u46 46),(R u4 Z152 4)⟩,⟨(R u68 Z1013 68),(R (R Z4920 u15 15) u86 86),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1966,Z5362,Z1966,Z1966⟩,⟨(R u57 Z2955 57),(R Z6130 u30 30),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4134 u86 86),(R (R Z7683 u24 24) u46 46),(R u68 Z372 68)⟩,⟨Z1315,(R (R Z5029 u15 15) u112 112),Z1315,Z1315⟩,⟨Z2223,Z5487,Z2223,Z2223⟩,⟨Z3200,(R (R Z6456 u24 24) u30 30),Z3200,Z3200⟩⟩,⟨⟨(R u68 Z583 68),Z4322,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1464,(R Z5132 u86 86),Z1464,Z1464⟩,⟨Z2560,(R Z5670 u106 106),Z2560,Z2560⟩,⟨Z3470,(R Z6736 u24 24),Z3470,Z3470⟩⟩,⟨⟨(R Z753 u111 111),Z4590,(R Z753 u111 111),(R Z753 u111 111)⟩,⟨(R Z1787 u39 39),(R Z5234 u87 87),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u117 Z2749 117),Z5809,(R u117 Z2749 117),(R u117 Z2749 117)⟩,⟨Z3677,(R (R Z7115 u24 24) u111 111),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3883,(R (R Z7568 u24 24) u30 30),(R u68 Z169 68)⟩,⟨(R (R Z1097 u24 24) u30 30),(R Z4943 u15 15),(R (R Z1097 u24 24) u30 30),(R (R Z1097 u24 24) u30 30)⟩,⟨(R u103 Z2026 103),(R Z5398 u112 112),(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R u124 (R u121 Z3027 121) 124),(R Z6222 u111 111),(R u124 (R u121 Z3027 121) 124),(R u124 (R u121 Z3027 121) 124)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4185 u86 86),(R Z7749 u30 30),(R u65 Z428 65)⟩,⟨Z1338,(R Z5050 u15 15),Z1338,Z1338⟩,⟨Z2264,(R Z5522 u106 106),Z2264,Z2264⟩,⟨(R Z3263 u111 111),Z6514,(R Z3263 u111 111),(R Z3263 u111 111)⟩⟩,⟨⟨(R u78 Z629 78),Z4386,(R u78 Z629 78),(R u78 Z629 78)⟩,⟨Z1498,(R (R Z5161 u86 86) u120 120),Z1498,Z1498⟩,⟨Z2623,(R Z5688 u112 112),Z2623,Z2623⟩,⟨Z3530,(R (R Z6828 u24 24) u64 64),Z3530,Z3530⟩⟩,⟨⟨(R u65 Z845 65),Z4629,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u4 Z1827 4),(R Z5280 u87 87),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2787 117),(R Z5834 u120 120),(R u117 Z2787 117),(R u117 Z2787 117)⟩,⟨Z3727,(R Z7224 u111 111),Z3727,Z3727⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3780,(R Z7335 u24 24),(R u65 Z28 65)⟩,⟨Z917,Z4687,Z917,Z917⟩,⟨(R u53 Z1888 53),Z5313,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u57 Z2917 57),Z5974,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u65 Z218 65),(R (R Z4083 u15 15) u106 106),(R (R (R Z7648 u24 24) u30 30) u46 46),(R u65 Z218 65)⟩,⟨Z1235,(R Z4971 u15 15),Z1235,Z1235⟩,⟨(R u121 Z2121 121),Z5430,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u124 Z3094 124),Z6330,(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨Z522,(R (R Z4238 u87 87) u120 120),(R Z7822 u64 64),Z522⟩,⟨Z1378,(R Z5080 u86 86),Z1378,Z1378⟩,⟨Z2346,(R Z5555 u120 120),Z2346,Z2346⟩,⟨Z3372,(R (R Z6586 u31 31) u46 46),Z3372,Z3372⟩⟩,⟨⟨(R u78 Z687 78),(R Z4473 u106 106),(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R (R u32 (R (R Z1632 u24 24) u30 30) 32) u64 64),(R (R Z5189 u86 86) u120 120),(R (R u32 (R (R Z1632 u24 24) u30 30) 32) u64 64),(R (R u32 (R (R Z1632 u24 24) u30 30) 32) u64 64)⟩,⟨(R u124 Z2694 124),(R Z5767 u106 106),(R u124 Z2694 124),(R u124 Z2694 124)⟩,⟨Z3591,(R (R Z6972 u24 24) u30 30),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3823,(R Z7432 u24 24),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u4 Z978 4),(R (R Z4905 u15 15) u86 86),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R Z1945 u46 46),Z5335,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u121 Z2938 121),Z6058,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z334,(R (R Z4106 u15 15) u120 120),(R (R Z7669 u24 24) u46 46),Z334⟩,⟨(R u121 Z1277 121),(R (R Z5013 u15 15) u106 106),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2194,Z5473,Z2194,Z2194⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z6409 u30 30),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4288 u112 112),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u32 Z1400 32),(R Z5106 u86 86),(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨(R (R Z2475 u46 46) u64 64),Z5576,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3420,(R Z6686 u64 64),Z3420,Z3420⟩⟩,⟨⟨(R u78 Z703 78),(R Z4554 u106 106),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨Z1734,(R (R Z5218 u87 87) u120 120),Z1734,Z1734⟩,⟨(R u53 Z2736 53),Z5790,(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3639,Z7042,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3866,(R Z7479 u46 46),(R u4 Z156 4)⟩,⟨Z1023,(R (R Z4925 u15 15) u87 87),Z1023,Z1023⟩,⟨Z1972,(R Z5381 u106 106),Z1972,Z1972⟩,⟨(R u124 (R u121 Z2976 121) 124),(R Z6158 u111 111),(R u124 (R u121 Z2976 121) 124),(R u124 (R u121 Z2976 121) 124)⟩⟩,⟨⟨(R u68 Z379 68),(R Z4160 u86 86),(R (R Z7687 u24 24) u64 64),(R u68 Z379 68)⟩,⟨Z1320,(R Z5034 u15 15),Z1320,Z1320⟩,⟨Z2235,(R Z5492 u112 112),Z2235,Z2235⟩,⟨Z3209,(R Z6470 u24 24),Z3209,Z3209⟩⟩,⟨⟨(R u68 Z590 68),Z4349,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R Z1472 u30 30),(R Z5137 u86 86),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2582,Z5674,Z2582,Z2582⟩,⟨Z3488,(R Z6781 u24 24),Z3488,Z3488⟩⟩,⟨⟨(R Z757 u111 111),Z4600,(R Z757 u111 111),(R Z757 u111 111)⟩,⟨(R Z1791 u39 39),(R (R Z5251 u87 87) u112 112),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u53 Z2754 53),Z5816,(R u53 Z2754 53),(R u53 Z2754 53)⟩,⟨Z3696,(R Z7132 u30 30),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z3907 u87 87),(R Z7576 u24 24),(R u68 Z173 68)⟩,⟨(R Z1101 u30 30),(R (R Z4948 u15 15) u120 120),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2030,Z5406,Z2030,Z2030⟩,⟨(R u121 Z3037 121),(R Z6253 u30 30),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨Z440,(R Z4193 u87 87),(R (R Z7759 u30 30) u46 46),Z440⟩,⟨Z1343,(R (R Z5057 u86 86) u87 87),Z1343,Z1343⟩,⟨(R Z2268 u60 60),Z5526,(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨Z3318,(R (R Z6533 u30 30) u31 31),Z3318,Z3318⟩⟩,⟨⟨(R u78 Z634 78),(R Z4395 u112 112),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R u78 Z1536 78),(R Z5166 u86 86),(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨Z2648,Z5696,Z2648,Z2648⟩,⟨Z3538,(R Z6859 u46 46),Z3538,Z3538⟩⟩,⟨⟨Z864,Z4648,Z864,Z864⟩,⟨(R u4 Z1834 4),(R (R Z5285 u87 87) u112 112),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2808 53),(R (R Z5843 u112 112) u120 120),(R u53 Z2808 53),(R u53 Z2808 53)⟩,⟨Z3735,(R (R Z7234 u24 24) u46 46),Z3735,Z3735⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35146 ok35146)
