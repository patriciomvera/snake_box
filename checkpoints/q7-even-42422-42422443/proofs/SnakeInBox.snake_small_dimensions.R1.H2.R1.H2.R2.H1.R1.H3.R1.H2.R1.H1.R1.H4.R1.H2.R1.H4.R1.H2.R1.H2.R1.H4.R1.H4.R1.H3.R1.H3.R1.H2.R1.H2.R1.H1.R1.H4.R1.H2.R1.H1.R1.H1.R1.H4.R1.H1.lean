import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H4_R1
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
private def s34919 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 3244369) (lf 8560081975002093977638) (lf 90119)) (node (lf 1351717) (lf 102259682132012) (lf 1351717) (lf 1351717)) (node (lf 7047028807) (lf 1022424876948422668) (lf 7047028807) (lf 7047028807)) (node (lf 1859755) (lf 846767998940528654) (lf 1859755) (lf 1859755))) (node (node (lf 1138699) (lf 3219847) (lf 140752388030520) (lf 1138699)) (node (lf 11068262641749675245580) (lf 1026919677798481972) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 14698602707) (lf 140752723329050) (lf 14698602707) (lf 14698602707)) (node (lf 2023635) (lf 7010591491709087449108) (lf 2023635) (lf 2023635))) (node (node (lf 10182981044251920580612) (lf 100064618446902) (lf 140752254009424) (lf 10182981044251920580612)) (node (lf 103915996881045) (lf 8486529194683838267446) (lf 103915996881045) (lf 103915996881045)) (node (lf 122610379350171) (lf 104466221916222) (lf 122610379350171) (lf 122610379350171)) (node (lf 25502392428) (lf 999913476552523798) (lf 25502392428) (lf 25502392428))) (node (node (lf 14832328853) (lf 126452763508820) (lf 14832328853) (lf 14832328853)) (node (lf 9224218816401005428890) (lf 1080990361923141708) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 57731139018789) (lf 5903633720499123699724) (lf 57731139018789) (lf 57731139018789)) (node (lf 3277083) (lf 1153022670414479392) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1204363) (lf 3359067) (lf 1153022671488221232) (lf 1204363)) (node (lf 1368103) (lf 117653516222508) (lf 1368103) (lf 1368103)) (node (lf 15638143177) (lf 124807187382286) (lf 15638143177) (lf 15638143177)) (node (lf 16980517101) (lf 1153025967741452302) (lf 16980517101) (lf 16980517101))) (node (node (lf 9887652990688889487364) (lf 100064618266629) (lf 120960776110168) (lf 9887652990688889487364)) (node (lf 1071961176731369638) (lf 8855419039062914973748) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 65426780905495) (lf 1022408385884373028) (lf 65426780905495) (lf 65426780905495)) (node (lf 2072821) (lf 999913476418306068) (lf 2072821) (lf 2072821))) (node (node (lf 118209782145171) (lf 102263507550266) (lf 118209782145171) (lf 118209782145171)) (node (lf 93696104730989123407855654) (lf 1008908577555513402) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 138553499295962) (lf 17181728956) (lf 138553499295962) (lf 138553499295962)) (node (lf 25636552766) (lf 6493992588950267789338) (lf 25636552766) (lf 25636552766))) (node (node (lf 990895282853200020) (lf 1026940570734198874) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 4228325425) (lf 1035953265466703956) (lf 4228325425) (lf 4228325425)) (node (lf 13208400238713586335782) (lf 7674593209172499939340) (lf 13208400238713586335782) (lf 13208400238713586335782)) (node (lf 3391789) (lf 990910676015448096) (lf 3391789) (lf 3391789)))) (node (node (node (lf 188423) (lf 3457381) (lf 1153029268558086192) (lf 188423)) (node (lf 7046766631) (lf 1135026961187029036) (lf 7046766631) (lf 7046766631)) (node (lf 12248998395249496195084) (lf 1022424877485293588) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 132507057856689) (lf 140752387686414) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 3288604689) (lf 125353251864620) (lf 1044956072580546622) (lf 3288604689)) (node (lf 3959857203) (lf 8412553067204515938358) (lf 3959857203) (lf 3959857203)) (node (lf 135804653068439) (lf 124807187578918) (lf 135804653068439) (lf 135804653068439)) (node (lf 16577781975) (lf 8560009908611962896406) (lf 16577781975) (lf 16577781975))) (node (node (lf 12416393367) (lf 1135009369605242938) (lf 12416393367) (lf 12416393367)) (node (lf 7010591510958326464662) (lf 8412724206189379584058) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 123710025212065) (lf 124809469542470) (lf 123710025212065) (lf 123710025212065)) (node (lf 3178761) (lf 140750106083354) (lf 3178761) (lf 3178761))) (node (node (lf 12819062927) (lf 1135030260460388448) (lf 12819062927) (lf 12819062927)) (node (lf 14161633475) (lf 9298239994716249522262) (lf 14161633475) (lf 14161633475)) (node (lf 13282160193960348811304) (lf 1153030365653811212) (lf 13282160193960348811304) (lf 13282160193960348811304)) (node (lf 3309881) (lf 8560081973902582349860) (lf 3309881) (lf 3309881)))) (node (node (node (lf 79791760605869320014184452) (lf 3375473) (lf 972880885953790008) (lf 79791760605869320014184452)) (node (lf 15637881001) (lf 8412535051706494795828) (lf 15637881001) (lf 15637881001)) (node (lf 62128917192781) (lf 1022435872735952918) (lf 62128917192781) (lf 62128917192781)) (node (lf 958547) (lf 7674566191972782178324) (lf 958547) (lf 958547))) (node (node (lf 5570207763) (lf 98964972666932) (lf 122060556238916) (lf 5570207763)) (node (lf 11363446580124630417428) (lf 1080963973643927606) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 12691792317210438467608) (lf 1022435874480783408) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 17248886969) (lf 1153022669743390742) (lf 17248886969) (lf 17248886969))) (node (node (lf 1532059) (lf 126452763508812) (lf 1532059) (lf 1532059)) (node (lf 12416639145) (lf 138546787287116) (lf 12416639145) (lf 12416639145)) (node (lf 141302345375905) (lf 127558584336488) (lf 141302345375905) (lf 141302345375905)) (node (lf 3293455) (lf 6125057710773940551712) (lf 3293455) (lf 3293455))) (node (node (lf 1297089471455625232) (lf 98961147199532) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 125357748953220) (lf 8855473108646722584676) (lf 125357748953220) (lf 125357748953220)) (node (lf 893003) (lf 7231799294908138962958) (lf 893003) (lf 893003)) (node (lf 3227973) (lf 990899681167441956) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 286731) (lf 3473749) (lf 936852087726800934) (lf 286731)) (node (lf 55528894341157) (lf 1008908577555300396) (lf 55528894341157) (lf 55528894341157)) (node (lf 5973352521) (lf 124809334849548) (lf 5973352521) (lf 5973352521)) (node (lf 1941613) (lf 7674638246268285353998) (lf 1941613) (lf 1941613))) (node (node (lf 5033271307) (lf 3441021) (lf 972881985733853246) (lf 5033271307)) (node (lf 11068532859376786243596) (lf 963869282075836468) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 14698569875) (lf 1022418281220735008) (lf 14698569875) (lf 14698569875)) (node (lf 2056371) (lf 972880883537870868) (lf 2056371) (lf 2056371))) (node (node (lf 12147957909) (lf 981884783385329718) (lf 1044956074325377112) (lf 12147957909)) (node (lf 9002839869819446395028) (lf 9298194941127789690934) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 122610245066955) (lf 108864268427334) (lf 122610245066955) (lf 122610245066955)) (node (lf 141304224653533) (lf 122060555862038) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 10805747853) (lf 138546787287045) (lf 10805747853) (lf 10805747853)) (node (lf 16980091067) (lf 1026938369496236116) (lf 16980091067) (lf 16980091067)) (node (lf 130307766132933) (lf 990874390789013516) (lf 130307766132933) (lf 130307766132933)) (node (lf 3277089) (lf 1044938478381236256) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1597587) (lf 3490139) (lf 972880885416919088) (lf 1597587)) (node (lf 88859811120682653817520134) (lf 126450682986540) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 6107537483) (lf 124809334865934) (lf 6107537483) (lf 6107537483)) (node (lf 1974511) (lf 1153030365788028942) (lf 1974511) (lf 1974511))) (node (node (lf 1171471) (lf 102263507337260) (lf 17181671612) (lf 1171471)) (node (lf 1071961176328683662) (lf 8855446060660679245876) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 12618104419007622332438) (lf 124807187562532) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 16980549813) (lf 140752253517844) (lf 16980549813) (lf 16980549813))) (node (node (lf 1677910037) (lf 981886979388424197) (lf 1677910037) (lf 1677910037)) (node (lf 101717107957927) (lf 1135009369000935482) (lf 101717107957927) (lf 101717107957927)) (node (lf 14967070935) (lf 140754334236734) (lf 14967070935) (lf 14967070935)) (node (lf 17248952545) (lf 846767999745835034) (lf 17248952545) (lf 17248952545))) (node (node (lf 10805797015) (lf 1135026961187028997) (lf 10805797015) (lf 10805797015)) (node (lf 175926021652528) (lf 1135039055815114836) (lf 175926021652528) (lf 175926021652528)) (node (lf 128108608413863) (lf 7674674273965792755724) (lf 128108608413863) (lf 128108608413863)) (node (lf 3211569) (lf 140752253616160) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1237127) (lf 3457383) (lf 990906279042613296) (lf 1237127)) (node (lf 3825606697) (lf 1135030259721961516) (lf 3825606697) (lf 3825606697)) (node (lf 12249124497688531337228) (lf 1044959918052671508) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 141303419314385) (lf 846759203250028564) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 10805715087) (lf 126452897726508) (lf 7674737355146901635140) (lf 10805715087)) (node (lf 12282405043) (lf 100061195894838) (lf 12282405043) (lf 12282405043)) (node (lf 9076798002144061571222) (lf 1022435873809694758) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 17249001689) (lf 7674584207470803320854) (lf 17249001689) (lf 17249001689))) (node (node (lf 12416458905) (lf 5637767175) (lf 12416458905) (lf 12416458905)) (node (lf 9076653869361651826838) (lf 8486529196882861523002) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 141302345490641) (lf 1022435876628267088) (lf 141302345490641) (lf 141302345490641)) (node (lf 3293449) (lf 7674728324857902694426) (lf 3293449) (lf 3293449))) (node (node (lf 14966513807) (lf 1080989263820882020) (lf 14966513807) (lf 14966513807)) (node (lf 55531042021443) (lf 9298167939321234718810) (lf 55531042021443) (lf 55531042021443)) (node (lf 128108608659625) (lf 1044956069225103372) (lf 128108608659625) (lf 128108608659625)) (node (lf 3440955) (lf 990893084097576996) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1646727) (lf 3482023) (lf 1153025970560024632) (lf 1646727)) (node (lf 3959791659) (lf 837768491838160948) (lf 3959791659) (lf 3959791659)) (node (lf 132506252353737) (lf 140754333909014) (lf 132506252353737) (lf 132506252353737)) (node (lf 974899) (lf 1153009475469443092) (lf 974899) (lf 974899))) (node (node (lf 12013707411) (lf 1008905281503756340) (lf 999913479773749318) (lf 12013707411)) (node (lf 11363716797751741415444) (lf 8412679167994082541622) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 14564384921) (lf 140752723509296) (lf 14564384921) (lf 14564384921)) (node (lf 1153056760913526968) (lf 120958896750614) (lf 1153056760913526968) (lf 1153056760913526968))) (node (node (lf 14698111115) (lf 138547391594572) (lf 14698111115) (lf 14698111115)) (node (lf 833265998702641304) (lf 1080981565829988428) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 9445746397716005126304) (lf 17181925598) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3277077) (lf 990882088712699936) (lf 3277077) (lf 3277077))) (node (node (lf 15100813465) (lf 1080962874132037676) (lf 15100813465) (lf 15100813465)) (node (lf 127007083520195) (lf 16845865059) (lf 127007083520195) (lf 127007083520195)) (node (lf 614443) (lf 999881590177972238) (lf 614443) (lf 614443)) (node (lf 3162439) (lf 990906278237306916) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473751) (lf 1153025969352065062) (lf 77978150488493595035746308)) (node (lf 125905424130211) (lf 5637767212) (lf 125905424130211) (lf 125905424130211)) (node (lf 14027399367) (lf 140754333827084) (lf 14027399367) (lf 14027399367)) (node (lf 7584194605) (lf 7674674275065304383502) (lf 7584194605) (lf 7584194605))) (node (node (lf 11476770955) (lf 3359103) (lf 120959433932868) (lf 11476770955)) (node (lf 12819243175) (lf 1080962874132299828) (lf 12819243175) (lf 12819243175)) (node (lf 64327403610181) (lf 1022425977802244128) (lf 64327403610181) (lf 64327403610181)) (node (lf 9224480056518695862450) (lf 140750106034196) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 10256777027746147745798) (lf 1035927978913873974) (lf 127558248792168) (lf 10256777027746147745798)) (node (lf 31339772796967) (lf 981886979388571706) (lf 31339772796967) (lf 31339772796967)) (node (lf 9224371956933029675210) (lf 124809066807384) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 9445872513900345131228) (lf 1153049058022850582) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 14832377997) (lf 981902375571374166) (lf 14832377997) (lf 14832377997)) (node (lf 4228341815) (lf 1026940568519524436) (lf 4228341815) (lf 4228341815)) (node (lf 134705543946405) (lf 6493974566855176880140) (lf 134705543946405) (lf 134705543946405)) (node (lf 3227941) (lf 990896382364074016) (lf 3227941) (lf 3227941)))) (node (node (node (lf 172037) (lf 3408225) (lf 140750106263600) (lf 172037)) (node (lf 15503515811) (lf 1008923970718318636) (lf 15503515811) (lf 15503515811)) (node (lf 614411) (lf 140754333843470) (lf 614411) (lf 614411)) (node (lf 1657386792527921232) (lf 990910674807488526) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 1187857) (lf 8926167084) (lf 7674728344649111994430) (lf 1187857)) (node (lf 7583703081) (lf 9298185932829023305780) (lf 7583703081) (lf 7583703081)) (node (lf 122610110881991) (lf 1022435873675477028) (lf 122610110881991) (lf 122610110881991)) (node (lf 974935) (lf 846761402407534614) (lf 974935) (lf 974935))) (node (node (lf 2214797333) (lf 1008908580172857402) (lf 2214797333) (lf 2214797333)) (node (lf 135802505339063) (lf 8486466146488078221370) (lf 135802505339063) (lf 135802505339063)) (node (lf 193520556769360) (lf 124809335308356) (lf 193520556769360) (lf 193520556769360)) (node (lf 3227907) (lf 1153018271965249562) (lf 3227907) (lf 3227907))) (node (node (lf 12819112087) (lf 1026943869269082208) (lf 12819112087) (lf 12819112087)) (node (lf 175925618933792) (lf 8486511197877514797142) (lf 175925618933792) (lf 175925618933792)) (node (lf 9076870068535266394278) (lf 972880883000999948) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3424565) (lf 846768000416923684) (lf 3424565) (lf 3424565)))) (node (node (node (lf 335879) (lf 3309929) (lf 990910677089189936) (lf 335879)) (node (lf 11879653543) (lf 1080990361923141676) (lf 11879653543) (lf 11879653543)) (node (lf 183623408467982) (lf 1022407285433204758) (lf 183623408467982) (lf 183623408467982)) (node (lf 9445818464107210014928) (lf 1153003977911222292) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 14026940557) (lf 138547391594540) (lf 7969930296323065118788) (lf 14026940557)) (node (lf 12550856883) (lf 1026920777310109750) (lf 12550856883) (lf 12550856883)) (node (lf 1777753) (lf 140754334040102) (lf 1777753) (lf 1777753)) (node (lf 16577667257) (lf 7305658333195195957270) (lf 16577667257) (lf 16577667257))) (node (node (lf 1269787) (lf 119855693643852) (lf 1269787) (lf 1269787)) (node (lf 31339772813353) (lf 9298194943326812946490) (lf 31339772813353) (lf 31339772813353)) (node (lf 141302345474265) (lf 1044959922079203408) (lf 141302345474265) (lf 141302345474265)) (node (lf 3244301) (lf 1153029267081691162) (lf 3244301) (lf 3244301))) (node (node (lf 999887088542466190) (lf 1135032459483644004) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 97926681079912863791333380) (lf 8855473103149164445786) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15638257833) (lf 5534689832924518449166) (lf 15638257833) (lf 15638257833)) (node (lf 3350935) (lf 972880884611612708) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1646725) (lf 3391859) (lf 990906279579484216) (lf 1646725)) (node (lf 1400995) (lf 8264979113515059462196) (lf 1400995) (lf 1400995)) (node (lf 131955422724240) (lf 1022418280818081818) (lf 131955422724240) (lf 131955422724240)) (node (lf 13651122103079349665842) (lf 7231862348601457147924) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 14161207443) (lf 1026919680147488820) (lf 140752253927494) (lf 14161207443)) (node (lf 103915996995749) (lf 8265123229802647207990) (lf 103915996995749) (lf 103915996995749)) (node (lf 1794139) (lf 1022424879901212728) (lf 1794139) (lf 1794139)) (node (lf 1153055660596461752) (lf 7674701301061115166742) (lf 1153055660596461752) (lf 1153055660596461752))) (node (node (lf 12550627467) (lf 117656804573268) (lf 12550627467) (lf 12550627467)) (node (lf 1414164371814563866) (lf 1080983764853276748) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 843875) (lf 846754804666581004) (lf 843875) (lf 843875)) (node (lf 3211543) (lf 7231916398394055458848) (lf 3211543) (lf 3211543))) (node (node (lf 2617548835) (lf 100061195714604) (lf 2617548835) (lf 2617548835)) (node (lf 1035937878814244998) (lf 1022401787203895308) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 2056429) (lf 6493974567954688507918) (lf 2056429) (lf 2056429)) (node (lf 3342663) (lf 8560262117887677497380) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 1138823) (lf 3227993) (lf 122060555993126) (lf 1138823)) (node (lf 1026913085091496068) (lf 125351037075500) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 14564270277) (lf 1022408384407977998) (lf 14564270277) (lf 14564270277)) (node (lf 8389501005) (lf 122058408312846) (lf 8389501005) (lf 8389501005))) (node (node (lf 13624270987) (lf 3473791) (lf 140750777450566) (lf 13624270987)) (node (lf 16040468623) (lf 9298122882434240004148) (lf 16040468623) (lf 16040468623)) (node (lf 12544308436063486623764) (lf 124809469231136) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 8389566517) (lf 990899680093700116) (lf 8389566517) (lf 8389566517))) (node (node (lf 12282175639) (lf 1135007170716205110) (lf 12282175639) (lf 12282175639)) (node (lf 31339772698647) (lf 1080966172667117626) (lf 31339772698647) (lf 31339772698647)) (node (lf 9224371956382669815962) (lf 15235530940) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3129462) (lf 7305631313796454940698) (lf 3129462) (lf 3129462))) (node (node (lf 14832607381) (lf 1080981567373705302) (lf 14832607381) (lf 14832607381)) (node (lf 12819325111) (lf 1026943867054456916) (lf 12819325111) (lf 12819325111)) (node (lf 9003074083391570215076) (lf 8560009903114404757516) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3227943) (lf 1153029267484344352) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1220741) (lf 3514795) (lf 1153025970023153712) (lf 1220741)) (node (lf 1384489) (lf 1008926169741606956) (lf 1384489) (lf 1384489)) (node (lf 44535388921869) (lf 1022413882368851988) (lf 44535388921869) (lf 44535388921869)) (node (lf 141303419363537) (lf 122060555796494) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 5435957263) (lf 119855827861548) (lf 999913479236878398) (lf 5435957263)) (node (lf 16174686353) (lf 837769591886659638) (lf 16174686353) (lf 16174686353)) (node (lf 135804250415255) (lf 140754334023716) (lf 135804250415255) (lf 135804250415255)) (node (lf 7986667575) (lf 6493974572352735019030) (lf 7986667575) (lf 7986667575))) (node (node (lf 5972959257) (lf 1035930177937129530) (lf 5972959257) (lf 5972959257)) (node (lf 105015642841255) (lf 8412697184591615311930) (lf 105015642841255) (lf 105015642841255)) (node (lf 1585320401054597152) (lf 140754334285892) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3416479) (lf 936852086921494554) (lf 3416479) (lf 3416479))) (node (node (lf 14966841505) (lf 1080987064931844192) (lf 14966841505) (lf 14966841505)) (node (lf 13624713411) (lf 8855464093750886432854) (lf 13624713411) (lf 13624713411)) (node (lf 62129454243941) (lf 7231979437793722482700) (lf 62129454243941) (lf 62129454243941)) (node (lf 3424567) (lf 7231916400593078714404) (lf 3424567) (lf 3424567)))) (node (node (node (lf 598033) (lf 3457387) (lf 140752253747248) (lf 598033)) (node (lf 12416524453) (lf 819754093328646196) (lf 12416524453) (lf 12416524453)) (node (lf 6510223433) (lf 103364160151574) (lf 6510223433) (lf 6510223433)) (node (lf 9445818464106941382832) (lf 7305604288900155785236) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 7674638256168252850316) (lf 837768495663366196) (lf 990910678431367236) (lf 7674638256168252850316)) (node (lf 12550824083) (lf 981884780365381686) (lf 12550824083) (lf 12550824083)) (node (lf 53332287348809) (lf 1022421580829409328) (lf 53332287348809) (lf 53332287348809)) (node (lf 16443580633) (lf 7674638250666331865110) (lf 16443580633) (lf 16443580633))) (node (node (lf 1270064576834265098) (lf 123154362794060) (lf 1270064576834265098) (lf 1270064576834265098)) (node (lf 3825639449) (lf 123151745450060) (lf 3825639449) (lf 3825639449)) (node (lf 141302345474209) (lf 124809469689944) (lf 141302345474209) (lf 141302345474209)) (node (lf 3162383) (lf 1153040262198132762) (lf 3162383) (lf 3162383))) (node (node (lf 999903581216882830) (lf 1135033558256893959) (lf 999903581216882830) (lf 999903581216882830)) (node (lf 109964384813188) (lf 8855464099248444571744) (lf 109964384813188) (lf 109964384813188)) (node (lf 16175145161) (lf 5903633721598635327502) (lf 16175145161) (lf 16175145161)) (node (lf 3522881) (lf 7231979450987862016036) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1384601) (lf 3539315) (lf 122060556140600) (lf 1384601)) (node (lf 12550758539) (lf 98961684267060) (lf 12550758539) (lf 12550758539)) (node (lf 1728595) (lf 1022431474957811738) (lf 1728595) (lf 1728595)) (node (lf 2007251) (lf 7010555462912068419604) (lf 2007251) (lf 2007251))) (node (node (lf 1220629) (lf 1135006071070359604) (lf 999917878491414608) (lf 1220629)) (node (lf 103916265447573) (lf 9298140897932261146678) (lf 103916265447573) (lf 103916265447573)) (node (lf 1558295504352788506) (lf 124809335210040) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 2072701) (lf 8560172038198548529174) (lf 2072701) (lf 2072701))) (node (node (lf 12684894363) (lf 123154362794068) (lf 12684894363) (lf 12684894363)) (node (lf 103916399648939) (lf 1080987063388209228) (lf 103916399648939) (lf 103916399648939)) (node (lf 1892579) (lf 6051198665889813790732) (lf 1892579) (lf 1892579)) (node (lf 3326231) (lf 8560081971703559094304) (lf 3326231) (lf 3326231))) (node (node (lf 12013838499) (lf 1026920777309929516) (lf 12013838499) (lf 12013838499)) (node (lf 1646665) (lf 1022413881831981068) (lf 1646665) (lf 1646665)) (node (lf 2056431) (lf 1153009475066789902) (lf 2056431) (lf 2056431)) (node (lf 3490125) (lf 140752253648932) (lf 3490125) (lf 3490125)))))) (node (node (node (node (node (lf 155655) (lf 3260753) (lf 1153018272770555942) (lf 155655)) (node (lf 24741763391523) (lf 102260219002924) (lf 24741763391523) (lf 24741763391523)) (node (lf 5436416069) (lf 1022425976460066828) (lf 5436416069) (lf 5436416069)) (node (lf 2056363) (lf 999890386271125518) (lf 2056363) (lf 2056363))) (node (node (lf 1006739467) (lf 3375485) (lf 882809993186279486) (lf 1006739467)) (node (lf 11068532859376786292772) (lf 1035926877187440692) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 14430134467) (lf 1022407286104293408) (lf 14430134467) (lf 14430134467)) (node (lf 2023603) (lf 990893083023835156) (lf 2023603) (lf 2023603))) (node (node (lf 83418980840614172431630340) (lf 100064484294710) (lf 1044957173300133968) (lf 83418980840614172431630340)) (node (lf 6936804533563976614036) (lf 8855464076158700388406) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 121510733439179) (lf 124807321976894) (lf 121510733439179) (lf 121510733439179)) (node (lf 208915598835820) (lf 8560226081394077073430) (lf 208915598835820) (lf 208915598835820))) (node (node (lf 12684845197) (lf 126452897726548) (lf 12684845197) (lf 12684845197)) (node (lf 9224227823600260169882) (lf 1135033558256894028) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 107598678076773038304280644) (lf 6493929530858903093260) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3178785) (lf 936852087324147744) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1335435) (lf 3391835) (lf 882808892869345328) (lf 1335435)) (node (lf 30239321546787) (lf 119852807913516) (lf 30239321546787) (lf 30239321546787)) (node (lf 8560262142083443769540) (lf 1022424877082640398) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16980484325) (lf 7674728318260832927758) (lf 16980484325) (lf 16980484325))) (node (node (lf 9887797105876965343236) (lf 98964972404780) (lf 122060287737944) (lf 9887797105876965343236)) (node (lf 1071953479747289230) (lf 9298140896832749518900) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 12618104419557713788998) (lf 1022413883442593828) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 2007269) (lf 1153035863748902932) (lf 2007269) (lf 2007269))) (node (node (lf 14429905047) (lf 102260219002887) (lf 14429905047) (lf 14429905047)) (node (lf 93696104730989123407855638) (lf 1026922976333430842) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 123710025195735) (lf 17181925564) (lf 123710025195735) (lf 123710025195735)) (node (lf 17249050865) (lf 7231862351899992031258) (lf 17249050865) (lf 17249050865))) (node (node (lf 990895282853200012) (lf 1026940570868416602) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 4228325409) (lf 1135032458745249876) (lf 4228325409) (lf 4228325409)) (node (lf 13208400238163494748198) (lf 7674638245168773726220) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3440941) (lf 1153040262600785952) (lf 3440941) (lf 3440941)))) (node (node (node (lf 319495) (lf 3506533) (lf 990900781484392496) (lf 319495)) (node (lf 3288670245) (lf 1026943867054456876) (lf 3288670245) (lf 3288670245)) (node (lf 100344827885064449117683724) (lf 1022431474555158548) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 141303419347153) (lf 1153049057485979662) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 5436088337) (lf 125351036813319) (lf 140752253861950) (lf 5436088337)) (node (lf 3959873587) (lf 8486340043499488362550) (lf 3959873587) (lf 3959873587)) (node (lf 135804116066455) (lf 1022424878693253158) (lf 135804116066455) (lf 135804116066455)) (node (lf 16577781943) (lf 1153009475603660822) (lf 16577781943) (lf 16577781943))) (node (node (lf 14563877015) (lf 1135009369000722439) (lf 14563877015) (lf 14563877015)) (node (lf 9076653869361651925158) (lf 8486511182484352008250) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 123710025179345) (lf 1044959921408114758) (lf 123710025179345) (lf 123710025179345)) (node (lf 3211529) (lf 7231979445490303877146) (lf 3211529) (lf 3211529))) (node (node (lf 14966546575) (lf 1035953267547095140) (lf 14966546575) (lf 14966546575)) (node (lf 8338874188302428700867) (lf 8412724223781565628506) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 13282160193960214593576) (lf 990906276626694156) (lf 13282160193960214593576) (lf 13282160193960214593576)) (node (lf 3326265) (lf 1153018272636338212) (lf 3326265) (lf 3326265)))) (node (node (node (lf 1187975) (lf 3408241) (lf 140750106329144) (lf 1187975)) (node (lf 8560118009301034123428) (lf 8486322028001467220020) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 53331750395921) (lf 124809334931478) (lf 53331750395921) (lf 53331750395921)) (node (lf 958515) (lf 7969714097152671875092) (lf 958515) (lf 958515))) (node (node (lf 1812127763) (lf 98961684070407) (lf 1044956072983199812) (lf 1812127763)) (node (lf 11363716797751741530148) (lf 1135007169977679926) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 12691792317210304249880) (lf 124809335144496) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 17248755897) (lf 882808891124514838) (lf 17248755897) (lf 17248755897))) (node (node (lf 1794203) (lf 126452897726540) (lf 1794203) (lf 1794203)) (node (lf 12416639129) (lf 1008923970718318668) (lf 12416639129) (lf 12416639129)) (node (lf 9445746397716005191888) (lf 17181728988) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3178773) (lf 6493992592248802672672) (lf 3178773) (lf 3178773))) (node (node (lf 1319065) (lf 981883680853491756) (lf 1319065) (lf 1319065)) (node (lf 1630279) (lf 9298194966416557129828) (lf 1630279) (lf 1630279)) (node (lf 892971) (lf 7305586271203111387150) (lf 892971) (lf 892971)) (node (lf 3260741) (lf 8560172045895129923620) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 548875) (lf 3490133) (lf 972880884745830438) (lf 548875)) (node (lf 88253503491431971867082756) (lf 1026922976333217836) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 7047094345) (lf 124809469067276) (lf 7047094345) (lf 7047094345)) (node (lf 7584194661) (lf 990888684574605326) (lf 7584194661) (lf 7584194661))) (node (node (lf 1812062219) (lf 3473789) (lf 120959031279678) (lf 1812062219)) (node (lf 11879669927) (lf 981883680853753908) (lf 11879669927) (lf 11879669927)) (node (lf 981902380672499858) (lf 103364831240224) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 1859795) (lf 120958896734228) (lf 1859795) (lf 1859795))) (node (node (lf 810731505810817156) (lf 1008906381149601846) (lf 140752254074968) (lf 810731505810817156)) (node (lf 9002857884217955877012) (lf 9298239977124063477814) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 122610245066907) (lf 114361826566224) (lf 122610245066907) (lf 122610245066907)) (node (lf 141304224653501) (lf 1044956069896192022) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 12684894357) (lf 138547391594580) (lf 12684894357) (lf 12684894357)) (node (lf 16980091061) (lf 1080981565829988436) (lf 16980091061) (lf 16980091061)) (node (lf 130307766132901) (lf 6051225687487578062860) (lf 130307766132901) (lf 130307766132901)) (node (lf 3506467) (lf 140750106132512) (lf 3506467) (lf 3506467)))) (node (node (node (lf 1597603) (lf 3539291) (lf 120958896963632) (lf 1597603)) (node (lf 10847144912192639614982) (lf 131948912214060) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 5167996939) (lf 124809469083662) (lf 5167996939) (lf 5167996939)) (node (lf 1958119) (lf 990906276760911886) (lf 1958119) (lf 1958119))) (node (node (lf 1215980696489771014) (lf 102263641554988) (lf 127558248530024) (lf 1215980696489771014)) (node (lf 1450033) (lf 9298167918430513791028) (lf 1450033) (lf 1450033)) (node (lf 122610110882003) (lf 1022424878559035428) (lf 122610110882003) (lf 122610110882003)) (node (lf 16443547829) (lf 140752387735572) (lf 16443547829) (lf 16443547829))) (node (node (lf 2214797335) (lf 981886982408585274) (lf 2214797335) (lf 2214797335)) (node (lf 101717107957911) (lf 8043744288718243676218) (lf 101717107957911) (lf 101717107957911)) (node (lf 123160269373654) (lf 1022425980218163268) (lf 123160269373654) (lf 123160269373654)) (node (lf 141304157569248) (lf 7231916395095520575514) (lf 141304157569248) (lf 141304157569248))) (node (node (lf 12819112091) (lf 1135026961791287386) (lf 12819112091) (lf 12819112091)) (node (lf 175926021652512) (lf 8486484176279750525014) (lf 175926021652512) (lf 175926021652512)) (node (lf 131407143297191) (lf 990893082486964236) (lf 131407143297191) (lf 131407143297191)) (node (lf 3260721) (lf 140752387833888) (lf 3260721) (lf 3260721)))) (node (node (node (lf 1368199) (lf 3178857) (lf 999913478297354288) (lf 1368199)) (node (lf 7046832169) (lf 1035953265466703916) (lf 7046832169) (lf 7046832169)) (node (lf 5436399631) (lf 140752723279892) (lf 5436399631) (lf 5436399631)) (node (lf 141303419314353) (lf 7010438369321756573716) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 11879456911) (lf 131950321729580) (lf 990900782826569796) (lf 11879456911)) (node (lf 12550840499) (lf 963870381587398710) (lf 12550840499) (lf 12550840499)) (node (lf 9076770979996205891734) (lf 124809335062566) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 17249001657) (lf 7969732112650693017622) (lf 17249001657) (lf 17249001657))) (node (node (lf 14563942553) (lf 9060384844) (lf 14563942553) (lf 14563942553)) (node (lf 9076653868811560468630) (lf 8855464078357723643962) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 123710025113761) (lf 120960238510160) (lf 123710025113761) (lf 123710025113761)) (node (lf 3326217) (lf 7969876230037792391194) (lf 3326217) (lf 3326217))) (node (node (lf 14966841495) (lf 1080989263955099748) (lf 14966841495) (lf 14966841495)) (node (lf 55531042054213) (lf 8486529214475047567450) (lf 55531042054213) (lf 55531042054213)) (node (lf 16175145191) (lf 140752253452300) (lf 16175145191) (lf 16175145191)) (node (lf 3473723) (lf 1153022670682914852) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1187973) (lf 3506545) (lf 7674728341350577111096) (lf 1187973)) (node (lf 3020251147) (lf 837768492375031860) (lf 3020251147) (lf 3020251147)) (node (lf 132506252353681) (lf 1022405086678351898) (lf 132506252353681) (lf 132506252353681)) (node (lf 811091) (lf 6493992585651732906004) (lf 811091) (lf 811091))) (node (node (lf 14161191059) (lf 1026919677798285317) (lf 8560226107782356140102) (lf 14161191059)) (node (lf 103916265447603) (lf 8486466144289054965814) (lf 103916265447603) (lf 103916265447603)) (node (lf 15101272265) (lf 140754334122032) (lf 15101272265) (lf 15101272265)) (node (lf 1153056760913395896) (lf 122058408378390) (lf 1153056760913395896) (lf 1153056760913395896))) (node (node (lf 14698373275) (lf 138546787221511) (lf 14698373275) (lf 14698373275)) (node (lf 1531963) (lf 1135024762163740748) (lf 1531963) (lf 1531963)) (node (lf 9445746397715736690848) (lf 140753059471464) (lf 9445746397715736690848) (lf 9445746397715736690848)) (node (lf 3293461) (lf 8560027928508030550048) (lf 3293461) (lf 3293461))) (node (node (lf 15100813457) (lf 1135006070465789996) (lf 15100813457) (lf 15100813457)) (node (lf 127008023060679) (lf 1022395190134030348) (lf 127008023060679) (lf 127008023060679)) (node (lf 1630362445313294378) (lf 1153003977508569102) (lf 1630362445313294378) (lf 1630362445313294378)) (node (lf 3227975) (lf 8560226089090658467876) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 1138821) (lf 3490135) (lf 999907980068044838) (lf 1138821)) (node (lf 125906229436579) (lf 117653516156972) (lf 125906229436579) (lf 125906229436579)) (node (lf 14564270279) (lf 1022399588314824718) (lf 14564270279) (lf 14564270279)) (node (lf 8389501029) (lf 1153022669206519822) (lf 8389501029) (lf 8389501029))) (node (node (lf 13624254603) (lf 3383707) (lf 122058945560644) (lf 13624254603)) (node (lf 11879637135) (lf 1135006070466052148) (lf 11879637135) (lf 11879637135)) (node (lf 48933972254741) (lf 1022431475360464928) (lf 48933972254741) (lf 48933972254741)) (node (lf 2007157) (lf 7969849205141493235732) (lf 2007157) (lf 2007157))) (node (node (lf 84023517546404981246148614) (lf 1080963975053443126) (lf 17181688028) (lf 84023517546404981246148614)) (node (lf 31339772796951) (lf 1008908577555447866) (lf 31339772796951) (lf 31339772796951)) (node (lf 9224371956933029675162) (lf 14765490275) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 9445872513900345131196) (lf 6051252716781923729434) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 14832607393) (lf 1008923973335646294) (lf 14832607393) (lf 14832607393)) (node (lf 516155) (lf 1035947767908483156) (lf 516155) (lf 516155)) (node (lf 9003074085041039229124) (lf 7231844329804901122060) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3309861) (lf 1153025968949411872) (lf 3309861) (lf 3309861)))) (node (node (node (lf 303109) (lf 3440993) (lf 7231979457584931782704) (lf 303109)) (node (lf 127005875298467) (lf 1026938369496236076) (lf 127005875298467) (lf 127005875298467)) (node (lf 14698504387) (lf 1022405086275698708) (lf 14698504387) (lf 14698504387)) (node (lf 1657386792527921200) (lf 999917874062229518) (lf 1657386792527921200) (lf 1657386792527921200))) (node (node (lf 1140973581) (lf 9060384812) (lf 1153029269497610302) (lf 1140973581)) (node (lf 7583703057) (lf 8855473082258443518004) (lf 7583703057) (lf 7583703057)) (node (lf 135804653084887) (lf 124809335046180) (lf 135804653084887) (lf 135804653084887)) (node (lf 974903) (lf 7231817313704694988822) (lf 974903) (lf 974903))) (node (node (lf 3825410069) (lf 1026922978548154426) (lf 3825410069) (lf 3825410069)) (node (lf 101717107859607) (lf 8855401027962940342330) (lf 101717107859607) (lf 101717107859607)) (node (lf 193520556769312) (lf 124809469526084) (lf 193520556769312) (lf 193520556769312)) (node (lf 3260675) (lf 999900282681229338) (lf 3260675) (lf 3260675))) (node (node (lf 14966595735) (lf 1026943867054456839) (lf 14966595735) (lf 14966595735)) (node (lf 1597507) (lf 8855446079352376918102) (lf 1597507) (lf 1597507)) (node (lf 9076843046387410583718) (lf 120958896668684) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3473717) (lf 7674593222366639472676) (lf 3473717) (lf 3473717)))) (node (node (node (lf 204805) (lf 3342697) (lf 8560262124484747264048) (lf 204805)) (node (lf 12416524455) (lf 1135033558256893996) (lf 12416524455) (lf 12416524455)) (node (lf 1712209) (lf 1022408384944848918) (lf 1712209) (lf 1712209)) (node (lf 9445818464107210014896) (lf 5903651739295679725588) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 11879587985) (lf 138546786959367) (lf 990906280384790596) (lf 11879587985)) (node (lf 12282388643) (lf 1080963973643862070) (lf 12282388643) (lf 12282388643)) (node (lf 53332287348821) (lf 1022418282294476848) (lf 53332287348821) (lf 53332287348821)) (node (lf 17248985321) (lf 1153012774138593302) (lf 17248985321) (lf 17248985321))) (node (node (lf 1270046982567772170) (lf 119852807847943) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 3825655849) (lf 9298239979323086733370) (lf 3825655849) (lf 3825655849)) (node (lf 123709890961569) (lf 140752723771472) (lf 123709890961569) (lf 123709890961569)) (node (lf 3260685) (lf 8560226083593100328986) (lf 3260685) (lf 3260685))) (node (node (lf 999903581619568790) (lf 1080990363332509798) (lf 999903581619568790) (lf 999903581619568790)) (node (lf 97926681115941660810297348) (lf 9298194960918998990938) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16175145189) (lf 999880490666328078) (lf 16175145189) (lf 16175145189)) (node (lf 3375425) (lf 122058408493092) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1253521) (lf 3424627) (lf 999913478834225208) (lf 1253521)) (node (lf 1532075) (lf 8412553066105004310580) (lf 1532075) (lf 1532075)) (node (lf 131956429430928) (lf 103364428587034) (lf 131956429430928) (lf 131956429430928)) (node (lf 2023669) (lf 1153011674492731412) (lf 2023669) (lf 2023669))) (node (node (lf 12013756563) (lf 1035926879268028468) (lf 1044957172629045318) (lf 12013756563)) (node (lf 103915996995733) (lf 8412697182392592056374) (lf 103915996995733) (lf 103915996995733)) (node (lf 190221619183690) (lf 1022425979412856888) (lf 190221619183690) (lf 190221619183690)) (node (lf 2072827) (lf 7969849206241004863510) (lf 2072827) (lf 2072827))) (node (node (lf 14698111115) (lf 119855693643860) (lf 14698111115) (lf 14698111115)) (node (lf 1414162721943142426) (lf 1135026961187029068) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 811075) (lf 7674485122781442850828) (lf 811075) (lf 811075)) (node (lf 3227927) (lf 7674638256163890004000) (lf 3227927) (lf 3227927))) (node (node (lf 87650737709102135901454371) (lf 963870381587218476) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 8486466154191170060422) (lf 1022405085738827788) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1941707) (lf 7674566188674247294990) (lf 1941707) (lf 1941707)) (node (lf 3375437) (lf 1153040262869221412) (lf 3375437) (lf 3375437))))) (node (node (node (node (lf 1204359) (lf 3277145) (lf 7969822198936891752496) (lf 1204359)) (node (lf 8412526037914533249156) (lf 126450682921004) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 15638012101) (lf 1022413881966198798) (lf 15638012101) (lf 15638012101)) (node (lf 8389500973) (lf 1044938477173276686) (lf 8389500973) (lf 8389500973))) (node (node (lf 7453250302387237781643) (lf 3506559) (lf 120960239239248) (lf 7453250302387237781643)) (node (lf 12819193999) (lf 8265123228703135580212) (lf 12819193999) (lf 12819193999)) (node (lf 1761367) (lf 1044959918857977888) (lf 1761367) (lf 1761367)) (node (lf 7852564565) (lf 1153029266679037972) (lf 7852564565) (lf 7852564565))) (node (node (lf 14429659287) (lf 102263507484730) (lf 14429659287) (lf 14429659287)) (node (lf 30239992635415) (lf 1135009369000869946) (lf 30239992635415) (lf 30239992635415)) (node (lf 15101305051) (lf 127555966140515) (lf 15101305051) (lf 15101305051)) (node (lf 25636552766) (lf 7969714100451206758426) (lf 25636552766) (lf 25636552766))) (node (node (lf 14832607373) (lf 1135024762768031830) (lf 14832607373) (lf 14832607373)) (node (lf 12819325111) (lf 1035951066443415636) (lf 12819325111) (lf 12819325111)) (node (lf 1892455) (lf 1153009474932572172) (lf 1892455) (lf 1892455)) (node (lf 3309863) (lf 990906277968871456) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1351813) (lf 3375461) (lf 7674728336952530599984) (lf 1351813)) (node (lf 2751782949) (lf 1026940568519524396) (lf 2751782949) (lf 2751782949)) (node (lf 42336231399437) (lf 1022418280415428628) (lf 42336231399437) (lf 42336231399437)) (node (lf 141303419363505) (lf 1044956069359321102) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 2214731789) (lf 123154228576300) (lf 1153035866567475262) (lf 2214731789)) (node (lf 131953274978448) (lf 7896044233139708969014) (lf 131953274978448) (lf 131953274978448)) (node (lf 122609976631447) (lf 1022413883576811558) (lf 122609976631447) (lf 122609976631447)) (node (lf 2023655) (lf 6789122477532624715798) (lf 2023655) (lf 2023655))) (node (node (lf 5973155865) (lf 1080966174076698682) (lf 5973155865) (lf 5973155865)) (node (lf 100617327796375) (lf 8486484160886587736122) (lf 100617327796375) (lf 100617327796375)) (node (lf 123710025212121) (lf 1022431477910601798) (lf 123710025212121) (lf 123710025212121)) (node (lf 3514795) (lf 972880883940524058) (lf 3514795) (lf 3514795))) (node (node (lf 10403111055) (lf 1135030259721961477) (lf 10403111055) (lf 10403111055)) (node (lf 14161584323) (lf 9298185951520720978006) (lf 14161584323) (lf 14161584323)) (node (lf 62129454243913) (lf 7674701295563557027852) (lf 62129454243913) (lf 62129454243913)) (node (lf 3178809) (lf 7674638258362913259556) (lf 3178809) (lf 3178809)))) (node (node (node (lf 335897) (lf 3506539) (lf 140752387964976) (lf 335897)) (node (lf 15637749925) (lf 7896026217641687826484) (lf 15637749925) (lf 15637749925)) (node (lf 7584096337) (lf 124807187447830) (lf 7584096337) (lf 7584096337)) (node (lf 9445818463007429755056) (lf 7969687075554907602964) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 1204243) (lf 98964972601396) (lf 999917877686108228) (lf 1204243)) (node (lf 6863008549520194945170) (lf 1008906378532257846) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 53332287332377) (lf 1022424879364341808) (lf 53332287332377) (lf 53332287332377)) (node (lf 16443580601) (lf 990888685111476246) (lf 16443580601) (lf 16443580601))) (node (node (lf 10404369013426299748362) (lf 125353251864652) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 11511025036863824265240) (lf 125351037141068) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 141302345441489) (lf 140752723837016) (lf 141302345441489) (lf 141302345441489)) (node (lf 3211535) (lf 140752253567002) (lf 3211535) (lf 3211535))) (node (node (lf 1318945) (lf 1135033558995271782) (lf 1318945) (lf 1318945)) (node (lf 1026930679425286276) (lf 8855473106447699329120) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16175145129) (lf 6124994650483552600078) (lf 16175145129) (lf 16175145129)) (node (lf 3547567) (lf 990896382632509476) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1646745) (lf 3252619) (lf 1044956072177893432) (lf 1646745)) (node (lf 26941055131661) (lf 963869282075770932) (lf 26941055131661) (lf 26941055131661)) (node (lf 5839167571) (lf 1022435873004388378) (lf 5839167571) (lf 5839167571)) (node (lf 2007219) (lf 7674638249566820237332) (lf 2007219) (lf 2007219))) (node (node (lf 46732801122323) (lf 837769595174993974) (lf 8560262142076933308496) (lf 46732801122323)) (node (lf 101716973625493) (lf 8412724203990356328502) (lf 101716973625493) (lf 101716973625493)) (node (lf 1558295504352788506) (lf 1044959920468590648) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 208915598835820) (lf 990900779739562006) (lf 208915598835820) (lf 208915598835820))) (node (node (lf 14832378011) (lf 125353251864660) (lf 14832378011) (lf 14832378011)) (node (lf 9224227824150620029098) (lf 1135030259721961548) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1859779) (lf 846758103201513484) (lf 1859779) (lf 1859779)) (node (lf 3162395) (lf 1153018272367902752) (lf 3162395) (lf 3162395))) (node (node (lf 12013854883) (lf 1035927976698888236) (lf 12013854883) (lf 12013854883)) (node (lf 4899528773) (lf 1022418279878557708) (lf 4899528773) (lf 4899528773)) (node (lf 1958091) (lf 6493992582353198022670) (lf 1958091) (lf 1958091)) (node (lf 3440975) (lf 140752387866660) (lf 3440975) (lf 3440975)))))) (node (node (node (node (node (lf 548871) (lf 3375445) (lf 1153022670817132582) (lf 548871)) (node (lf 29140078370853) (lf 963872580610506796) (lf 29140078370853) (lf 29140078370853)) (node (lf 5973286981) (lf 1022431474018287628) (lf 5973286981) (lf 5973286981)) (node (lf 1663147) (lf 1153012773601722382) (lf 1663147) (lf 1663147))) (node (node (lf 1812045835) (lf 3391869) (lf 891817192441036862) (lf 1812045835)) (node (lf 11068532859376786292748) (lf 1080962874132234292) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 14430134419) (lf 1022408385615937568) (lf 14430134419) (lf 14430134419)) (node (lf 2056419) (lf 855787293226024980) (lf 2056419) (lf 2056419))) (node (node (lf 10182981059645284720644) (lf 100064618512438) (lf 140752388227152) (lf 10182981059645284720644)) (node (lf 9002857885867424759972) (lf 9298185933928534933558) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 121510733439131) (lf 107764756799556) (lf 121510733439131) (lf 121510733439131)) (node (lf 208915598835820) (lf 1153035863883120662) (lf 208915598835820) (lf 208915598835820))) (node (node (lf 14832328845) (lf 131950321729620) (lf 14832328845) (lf 14832328845)) (node (lf 12685107381) (lf 1135039055815114828) (lf 12685107381) (lf 12685107381)) (node (lf 107598678076773038304280612) (lf 846759202713157644) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3211553) (lf 972880884343177248) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1597579) (lf 3440987) (lf 891816092124102704) (lf 1597579)) (node (lf 10846928731713944436742) (lf 123151745450028) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 1663051) (lf 1022425976594284558) (lf 1663051) (lf 1663051)) (node (lf 138554573168868) (lf 999906878945787918) (lf 138554573168868) (lf 138554573168868))) (node (node (lf 9887797121270329483268) (lf 100064484048940) (lf 140751985410136) (lf 9887797121270329483268)) (node (lf 1071961176731369614) (lf 8412724202890844700724) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 12618104419557713788950) (lf 1022418281489170468) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 2007221) (lf 122060555845652) (lf 2007221) (lf 2007221))) (node (node (lf 7896026202252887867526) (lf 102263641767994) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 93696104730988573316399126) (lf 1035930175722389562) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 15101321435) (lf 1022424880303865918) (lf 15101321435) (lf 15101321435)) (node (lf 17249050849) (lf 7674584209669826576410) (lf 17249050849) (lf 17249050849))) (node (node (lf 990895282450497676) (lf 1035947770123173978) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 4228259873) (lf 1080990361923141716) (lf 4228259873) (lf 4228259873)) (node (lf 131407277777095) (lf 990888684440387596) (lf 131407277777095) (lf 131407277777095)) (node (lf 3457325) (lf 122060555943968) (lf 3457325) (lf 3457325)))) (node (node (node (lf 581639) (lf 3359079) (lf 999907980739133488) (lf 581639)) (node (lf 3825541157) (lf 1035951066443415596) (lf 3825541157) (lf 3825541157)) (node (lf 12249124497688531386380) (lf 1022435872601735188) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 141303419347121) (lf 5903633724897170210836) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 5436219409) (lf 125353386082348) (lf 140752388079678) (lf 5436219409)) (node (lf 3959840803) (lf 8855274924974350483510) (lf 3959840803) (lf 3959840803)) (node (lf 9076798002144061571270) (lf 1022425978204897318) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16577650871) (lf 7010501420816051503126) (lf 16577650871) (lf 16577650871))) (node (node (lf 12416393365) (lf 1135009369739460666) (lf 12416393365) (lf 12416393365)) (node (lf 9076653869361651925142) (lf 8855446063959214129210) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 141302345490649) (lf 140752723689542) (lf 141302345490649) (lf 141302345490649)) (node (lf 3227913) (lf 7969849208440028119066) (lf 3227913) (lf 3227913))) (node (node (lf 14966841499) (lf 1035953265466703879) (lf 14966841499) (lf 14966841499)) (node (lf 1613893) (lf 8486511200076538052698) (lf 1613893) (lf 1613893)) (node (lf 132506789404901) (lf 1153035863212032012) (lf 132506789404901) (lf 132506789404901)) (node (lf 3359035) (lf 846777896021721124) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1253511) (lf 3441009) (lf 7969849224932702535736) (lf 1253511)) (node (lf 1400875) (lf 8855256909476329340980) (lf 1400875) (lf 1400875)) (node (lf 62127843418129) (lf 124809469149206) (lf 62127843418129) (lf 62127843418129)) (node (lf 974947) (lf 990879888884105236) (lf 974947) (lf 974947))) (node (node (lf 10134659219) (lf 981883683739484212) (lf 140752253911108) (lf 10134659219)) (node (lf 11363716797751741530132) (lf 8043744286519220420662) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 15101272279) (lf 1044959919931719728) (lf 15101272279) (lf 15101272279)) (node (lf 15638143161) (lf 936852086653059094) (lf 15638143161) (lf 15638143161))) (node (node (lf 12550627475) (lf 131950321729612) (lf 12550627475) (lf 12550627475)) (node (lf 12416622761) (lf 1026938369496236108) (lf 12416622761) (lf 12416622761)) (node (lf 8302034753247350751392) (lf 17181925596) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3195157) (lf 846766900636844064) (lf 3195157) (lf 3195157))) (node (node (lf 1319057) (lf 1008905279020367916) (lf 1319057) (lf 1319057)) (node (lf 6912925767) (lf 9298240002412830916708) (lf 6912925767) (lf 6912925767)) (node (lf 811083) (lf 7674521152677973508110) (lf 811083) (lf 811083)) (node (lf 3293509) (lf 1153029267752779812) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 286739) (lf 3359063) (lf 1044938478783889446) (lf 286739)) (node (lf 88255274378863047984037892) (lf 1080966172666970156) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 7047159881) (lf 1044959917515800588) (lf 7047159881) (lf 7047159881)) (node (lf 8389533805) (lf 999895883829346318) (lf 8389533805) (lf 8389533805))) (node (node (lf 9597722763) (lf 3506557) (lf 1044939579771912254) (lf 9597722763)) (node (lf 12819243179) (lf 1008905279020630068) (lf 12819243179) (lf 12819243179)) (node (lf 48933972369477) (lf 124807187529760) (lf 48933972369477) (lf 48933972369477)) (node (lf 1859763) (lf 122058408362004) (lf 1859763) (lf 1859763))) (node (node (lf 1237015) (lf 1026920779524898870) (lf 1044957173837004888) (lf 1237015)) (node (lf 9002857885867424645268) (lf 102260219150394) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 122610245001371) (lf 124808529936464) (lf 122610245001371) (lf 122610245001371)) (node (lf 141304224522429) (lf 140752253534230) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 14832378005) (lf 138546787287047) (lf 14832378005) (lf 14832378005)) (node (lf 138551150198964) (lf 1135024762163740756) (lf 138551150198964) (lf 138551150198964)) (node (lf 134705812644005) (lf 846761401736445964) (lf 134705812644005) (lf 134705812644005)) (node (lf 3178789) (lf 7231979448788838760480) (lf 3178789) (lf 3178789)))) (node (node (node (lf 7158066364012550996100) (lf 3318163) (lf 122058408591408) (lf 7158066364012550996100)) (node (lf 15503532199) (lf 138546787287084) (lf 15503532199) (lf 15503532199)) (node (lf 614467) (lf 1044959917650018318) (lf 614467) (lf 614467)) (node (lf 1974385) (lf 8560226076996030562318) (lf 1974385) (lf 1974385))) (node (node (lf 1187983) (lf 8926101548) (lf 17181687996) (lf 1187983)) (node (lf 3288703017) (lf 8486529193584326639668) (lf 3288703017) (lf 3288703017)) (node (lf 119311441748167) (lf 1022425978070679588) (lf 119311441748167) (lf 119311441748167)) (node (lf 2023543) (lf 5903651740395191353366) (lf 2023543) (lf 2023543))) (node (node (lf 3825410071) (lf 1008908577555300357) (lf 3825410071) (lf 3825410071)) (node (lf 105015777091751) (lf 8265105217603160948794) (lf 105015777091751) (lf 105015777091751)) (node (lf 1843297) (lf 1022431477776384068) (lf 1843297) (lf 1843297)) (node (lf 3162371) (lf 7674638252865355120666) (lf 3162371) (lf 3162371))) (node (node (lf 14966595739) (lf 1135026961187028999) (lf 14966595739) (lf 14966595739)) (node (lf 175926021586976) (lf 9298140915524447191126) (lf 175926021586976) (lf 175926021586976)) (node (lf 135805189808295) (lf 1153022669072302092) (lf 135805189808295) (lf 135805189808295)) (node (lf 3309873) (lf 1153049058693939232) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1630343) (lf 3228009) (lf 8560226095687728234544) (lf 1630343)) (node (lf 7046897705) (lf 1080989262411497516) (lf 7046897705) (lf 7046897705)) (node (lf 183623811153990) (lf 140754333892628) (lf 183623811153990) (lf 183623811153990)) (node (lf 132506789224625) (lf 7969669061156398088212) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 14026940559) (lf 131950455947308) (lf 999907982081310788) (lf 14026940559)) (node (lf 12148170915) (lf 981884780365316150) (lf 12148170915) (lf 12148170915)) (node (lf 9076798002144061472918) (lf 1044959919260631078) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16577798361) (lf 1153011674626949142) (lf 16577798361) (lf 16577798361))) (node (node (lf 14564139161) (lf 117656804573260) (lf 14564139161) (lf 14564139161)) (node (lf 1515577) (lf 9298185936127558189114) (lf 1515577) (lf 1515577)) (node (lf 141302345490593) (lf 124809335406672) (lf 141302345490593) (lf 141302345490593)) (node (lf 3178765) (lf 990899680496353306) (lf 3178765) (lf 3178765))) (node (node (lf 14966841487) (lf 1135032459349426276) (lf 14966841487) (lf 14966841487)) (node (lf 55531042086981) (lf 8855464095949909688410) (lf 55531042086981) (lf 55531042086981)) (node (lf 132506789404873) (lf 140752387670028) (lf 132506789404873) (lf 132506789404873)) (node (lf 3506491) (lf 855787294299766820) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1253509) (lf 3539313) (lf 990899682509619256) (lf 1253509)) (node (lf 3959775267) (lf 7896044232040197341236) (lf 3959775267) (lf 3959775267)) (node (lf 131956429430984) (lf 1022407285701640218) (lf 131956429430984) (lf 131956429430984)) (node (lf 811059) (lf 6789140490831622602772) (lf 811059) (lf 811059))) (node (node (lf 10403111059) (lf 1026919680013271092) (lf 999917877820325958) (lf 10403111059)) (node (lf 101716973740197) (lf 8855401025763917086774) (lf 101716973740197) (lf 101716973740197)) (node (lf 15101272217) (lf 103366441852984) (lf 15101272217) (lf 15101272217)) (node (lf 1108019664322756792) (lf 140750106050582) (lf 1108019664322756792) (lf 1108019664322756792))) (node (node (lf 12550627475) (lf 138547525812300) (lf 12550627475) (lf 12550627475)) (node (lf 1414164371814629418) (lf 1008926169741606988) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 9445746396616225063072) (lf 140754334580840) (lf 9445746396616225063072) (lf 9445746396616225063072)) (node (lf 3326229) (lf 7305658338692754096160) (lf 3326229) (lf 3326229))) (node (node (lf 15100813465) (lf 837769590141796396) (lf 15100813465) (lf 15100813465)) (node (lf 127008023044291) (lf 1022398488668962828) (lf 127008023044291) (lf 127008023044291)) (node (lf 1958125) (lf 8559982882616152113166) (lf 1958125) (lf 1958125)) (node (lf 3260743) (lf 1153035864822644772) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 1335429) (lf 3178841) (lf 999913477626265638) (lf 1335429)) (node (lf 125906229469349) (lf 119852807847980) (lf 125906229469349) (lf 125906229469349)) (node (lf 15638012103) (lf 1022405085873045518) (lf 15638012103) (lf 15638012103)) (node (lf 7315693645) (lf 855787292823371790) (lf 7315693645) (lf 7315693645))) (node (node (lf 10403045515) (lf 3408255) (lf 140750643232836) (lf 10403045515)) (node (lf 12819243151) (lf 8043744285419708792884) (lf 12819243151) (lf 12819243151)) (node (lf 64327135043605) (lf 1022435873407041568) (lf 64327135043605) (lf 64327135043605)) (node (lf 8389566565) (lf 8560145015501272629268) (lf 8389566565) (lf 8389566565))) (node (node (lf 10256777044238889312262) (lf 1080963975187660854) (lf 140753059414120) (lf 10256777044238889312262)) (node (lf 34638441930791) (lf 1026922976333365306) (lf 34638441930791) (lf 34638441930791)) (node (lf 9224371956933029609626) (lf 15235514556) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 9445872513900345000124) (lf 846764701210902554) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 12684796045) (lf 1026938371845161046) (lf 12684796045) (lf 12684796045)) (node (lf 516151) (lf 1080983764853276756) (lf 516151) (lf 516151)) (node (lf 9003074085041039229092) (lf 7674566187574735667212) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3162407) (lf 7674728328156437577760) (lf 3162407) (lf 3162407)))) (node (node (node (lf 565253) (lf 3473761) (lf 7969849220534656024624) (lf 565253)) (node (lf 15503646887) (lf 1080981565829988396) (lf 15503646887) (lf 15503646887)) (node (lf 14698504331) (lf 1022407285298987028) (lf 14698504331) (lf 14698504331)) (node (lf 1657386792527724592) (lf 8560262105793049591822) (lf 1657386792527724592) (lf 1657386792527724592))) (node (node (lf 2214731791) (lf 117656804573228) (lf 1153030369009254462) (lf 2214731791)) (node (lf 11216124826914660876304) (lf 9298239976024551850036) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 122610110881943) (lf 1044959919126413348) (lf 122610110881943) (lf 122610110881943)) (node (lf 7986798679) (lf 8559982887014198624278) (lf 7986798679) (lf 7986798679))) (node (node (lf 5972893717) (lf 1026922978682372154) (lf 5972893717) (lf 5972893717)) (node (lf 135802102669479) (lf 9298122885732774887482) (lf 135802102669479) (lf 135802102669479)) (node (lf 193520556703776) (lf 1044959921273897028) (lf 193520556703776) (lf 193520556703776)) (node (lf 3293443) (lf 1153022670011826202) (lf 3293443) (lf 3293443))) (node (node (lf 12819112079) (lf 1026943869403299936) (lf 12819112079) (lf 12819112079)) (node (lf 4765294659) (lf 9298167937122211463254) (lf 4765294659) (lf 4765294659)) (node (lf 9076870067985174806694) (lf 122058408296460) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3522869) (lf 8560036937906308562980) (lf 3522869) (lf 3522869)))) (node (node (node (lf 204817) (lf 3359083) (lf 1153040263674527792) (lf 204817)) (node (lf 15637749927) (lf 1135039055815114796) (lf 15637749927) (lf 15637749927)) (node (lf 6510223437) (lf 1022413882503069718) (lf 6510223437) (lf 6510223437)) (node (lf 8892402629997261095088) (lf 6051225691885624573972) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 14027071633) (lf 819754097153851444) (lf 999913479639531588) (lf 14027071633)) (node (lf 12282388627) (lf 1135007169977614390) (lf 12282388627) (lf 12282388627)) (node (lf 48934106603593) (lf 103365904982064) (lf 48934106603593) (lf 48934106603593)) (node (lf 17248985305) (lf 7231916392896497319958) (lf 17248985305) (lf 17248985305))) (node (node (lf 1270064574753816586) (lf 119855827861580) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 3825655833) (lf 117653516222540) (lf 3825655833) (lf 3825655833)) (node (lf 141302345474257) (lf 140754334384208) (lf 141302345474257) (lf 141302345474257)) (node (lf 3293453) (lf 1153035864151556122) (lf 3293453) (lf 3293453))) (node (node (lf 999903581619568782) (lf 1080990363466727526) (lf 999903581619568782) (lf 999903581619568782)) (node (lf 97926681115943860034904068) (lf 9298239996915272777818) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 15638241481) (lf 1153002877996924942) (lf 15638241481) (lf 15638241481)) (node (lf 3408193) (lf 1044938478649671716) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1384593) (lf 3473779) (lf 1153035866164822072) (lf 1384593)) (node (lf 1400971) (lf 8855274923874838855732) (lf 1400971) (lf 1400971)) (node (lf 1080987069898621072) (lf 124807187480602) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 2056437) (lf 846767999343181844) (lf 2056437) (lf 2056437))) (node (node (lf 14161240211) (lf 1080962875541815348) (lf 140752388145222) (lf 14161240211)) (node (lf 99517816152213) (lf 8486484158687564480566) (lf 99517816152213) (lf 99517816152213)) (node (lf 190221619183642) (lf 1022431476971077688) (lf 190221619183642) (lf 190221619183642)) (node (lf 2056411) (lf 1153025968278323222) (lf 2056411) (lf 2056411))) (node (node (lf 14698373275) (lf 119852807913479) (lf 14698373275) (lf 14698373275)) (node (lf 105016045559987) (lf 1026943867054456908) (lf 105016045559987) (lf 105016045559987)) (node (lf 811043) (lf 1152999579327774732) (lf 811043) (lf 811043)) (node (lf 3277079) (lf 7969786161343779700768) (lf 3277079) (lf 3277079))) (node (node (lf 11208532131) (lf 981884780365135916) (lf 11208532131) (lf 11208532131)) (node (lf 1035945575462789254) (lf 1022407284762116108) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 1941675) (lf 990879888481452046) (lf 1941675) (lf 1941675)) (node (lf 3391821) (lf 122060555976740) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 1335431) (lf 3293529) (lf 990893084902883376) (lf 1335431)) (node (lf 1026919682161262724) (lf 131948912148524) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 14564335817) (lf 1022418280012775438) (lf 14564335817) (lf 14564335817)) (node (lf 7315497005) (lf 140750105985038) (lf 7315497005) (lf 7315497005))) (node (node (lf 1155085) (lf 3539327) (lf 122059750867024) (lf 1155085)) (node (lf 12819161231) (lf 8412697181293080428596) (lf 12819161231) (lf 12819161231)) (node (lf 48934106587159) (lf 140752723378208) (lf 48934106587159) (lf 48934106587159)) (node (lf 7852564533) (lf 999907978860085268) (lf 7852564533) (lf 7852564533))) (node (node (lf 118209782161559) (lf 102263641702458) (lf 118209782161559) (lf 118209782161559)) (node (lf 34638307581975) (lf 963872580610719802) (lf 34638307581975) (lf 34638307581975)) (node (lf 16980353243) (lf 127558584074344) (lf 16980353243) (lf 16980353243)) (node (lf 25636552766) (lf 8560009910810986151962) (lf 25636552766) (lf 25636552766))) (node (node (lf 846764701211852940) (lf 1135024762902249558) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 1564859) (lf 1080987063388209236) (lf 1564859) (lf 1564859)) (node (lf 57731273252903) (lf 7231862344203410636812) (lf 57731273252903) (lf 57731273252903)) (node (lf 3326247) (lf 8560226086891635212320) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1613957) (lf 3391845) (lf 7969876242132420296752) (lf 1613957)) (node (lf 3288670247) (lf 1035947767908483116) (lf 3288670247) (lf 3288670247)) (node (lf 44535388872717) (lf 103364025933844) (lf 44535388872717) (lf 44535388872717)) (node (lf 132507191877809) (lf 140752253468686) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 3288473613) (lf 123154362794028) (lf 1153040264614051902) (lf 3288473613)) (node (lf 1466419) (lf 8043618185729653817398) (lf 1466419) (lf 1466419)) (node (lf 118211661586583) (lf 1022418281623388198) (lf 118211661586583) (lf 118211661586583)) (node (lf 2023639) (lf 7231844335302459260950) (lf 2023639) (lf 2023639))) (node (node (lf 10268893333) (lf 1080966174210916410) (lf 10268893333) (lf 10268893333)) (node (lf 105015642742935) (lf 8855419042361449857082) (lf 105015642742935) (lf 105015642742935)) (node (lf 123710025212113) (lf 1022435875957178438) (lf 123710025212113) (lf 123710025212113)) (node (lf 3547567) (lf 120958896783386) (lf 3547567) (lf 3547567))) (node (node (lf 12819062935) (lf 1135030260326170720) (lf 12819062935) (lf 12819062935)) (node (lf 13624729795) (lf 8855473100950141190230) (lf 13624729795) (lf 13624729795)) (node (lf 62129454227497) (lf 7969849200743446724620) (lf 62129454227497) (lf 62129454227497)) (node (lf 3211577) (lf 7969786163542802956324) (lf 3211577) (lf 3211577)))) (node (node (node (lf 598041) (lf 3539307) (lf 1153049059767681072) (lf 598041)) (node (lf 12416589993) (lf 8043600170231632674868) (lf 12416589993) (lf 12416589993)) (node (lf 6510223377) (lf 1022424877619511318) (lf 6510223377) (lf 6510223377)) (node (lf 974965) (lf 8559982885914686996500) (lf 974965) (lf 974965))) (node (node (lf 1543675923) (lf 98961147199495) (lf 8560262135479863541828) (lf 1543675923)) (node (lf 1482805) (lf 1026920777310175286) (lf 1482805) (lf 1482805)) (node (lf 103971162662587912732344344) (lf 1022425978875985968) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 16443449529) (lf 1153018271696814102) (lf 16443449529) (lf 16443449529))) (node (node (lf 1269907) (lf 125351037075463) (lf 1269907) (lf 1269907)) (node (lf 101717107974297) (lf 126450682986572) (lf 101717107974297) (lf 101717107974297)) (node (lf 123709622460577) (lf 140754334449752) (lf 123709622460577) (lf 123709622460577)) (node (lf 3244303) (lf 140752387784730) (lf 3244303) (lf 3244303))) (node (node (lf 6509830169) (lf 1135039056419192944) (lf 6509830169) (lf 6509830169)) (node (lf 1026930679425286276) (lf 9298194964217533874272) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 8855486620552901755048) (lf 6493929531958414721038) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3178821) (lf 8560145024297365651492) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1646761) (lf 3449251) (lf 140752253812792) (lf 1646761)) (node (lf 24741897609229) (lf 981883680853688372) (lf 24741897609229) (lf 24741897609229)) (node (lf 6107603027) (lf 124809334964250) (lf 6107603027) (lf 6107603027)) (node (lf 2056439) (lf 990888684977258516) (lf 2056439) (lf 2056439))) (node (node (lf 46732801155093) (lf 837769595309211702) (lf 122060556337232) (lf 46732801155093)) (node (lf 134702591025317) (lf 8855446061760190873654) (lf 134702591025317) (lf 134702591025317)) (node (lf 122610379350227) (lf 140752723574840) (lf 122610379350227) (lf 122610379350227)) (node (lf 208915598835820) (lf 999907978994302998) (lf 208915598835820) (lf 208915598835820))) (node (node (lf 10403094669) (lf 125351037140999) (lf 10403094669) (lf 10403094669)) (node (lf 9224227824150620029082) (lf 1035953265466703948) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1859747) (lf 7231790286609372577804) (lf 1859747) (lf 1859747)) (node (lf 3195163) (lf 7969822190140798730272) (lf 3195163) (lf 3195163))) (node (node (lf 12013887651) (lf 1080963973643681836) (lf 12013887651) (lf 12013887651)) (node (lf 5436416071) (lf 103363489062924) (lf 5436416071) (lf 5436416071)) (node (lf 1958059) (lf 846766899428884494) (lf 1958059) (lf 1958059)) (node (lf 3457359) (lf 7674638259462424887334) (lf 3457359) (lf 3457359)))))) (node (node (node (node (node (lf 155659) (lf 3424597) (lf 855787294433984550) (lf 155659)) (node (lf 55528357437477) (lf 981886979388424236) (lf 55528357437477) (lf 55528357437477)) (node (lf 7047028805) (lf 1022435872064864268) (lf 7047028805) (lf 7047028805)) (node (lf 9224444023323630321834) (lf 846773496498749454) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 2885787659) (lf 3416479) (lf 936853188714823742) (lf 2885787659)) (node (lf 11068532857727317475340) (lf 1135006070465986612) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 14698569923) (lf 1022413883174158368) (lf 14698569923) (lf 14698569923)) (node (lf 2056403) (lf 936852086518841364) (lf 2056403) (lf 2056403))) (node (node (lf 12147925139) (lf 981884783251111990) (lf 122060556402776) (lf 12147925139)) (node (lf 9002857885867424759956) (lf 8855473083357955145782) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 121510733373595) (lf 124807724630084) (lf 121510733373595) (lf 121510733373595)) (node (lf 141304224719037) (lf 8560262110191096102934) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 14832607387) (lf 131950455947348) (lf 14832607387) (lf 14832607387)) (node (lf 139100906021045) (lf 1008923970718318676) (lf 139100906021045) (lf 139100906021045)) (node (lf 107598678076771388835266596) (lf 7010438364923710062604) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3244321) (lf 120958896832544) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1335443) (lf 3473755) (lf 936852088397889584) (lf 1335443)) (node (lf 10847144904496058220550) (lf 125351037141036) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 630859) (lf 1022431474152505358) (lf 630859) (lf 630859)) (node (lf 16175194343) (lf 1153029266276384782) (lf 16175194343) (lf 16175194343))) (node (node (lf 79174300680324) (lf 100064618266668) (lf 14899970236) (lf 79174300680324)) (node (lf 1071961176731336846) (lf 8486511179185817124916) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 103367511405016791359471638) (lf 103365099675684) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 16980549861) (lf 1044956069761974292) (lf 16980549861) (lf 16980549861))) (node (node (lf 1253401) (lf 963872583899070522) (lf 1253401) (lf 1253401)) (node (lf 105015777091763) (lf 1080966172667183162) (lf 105015777091763) (lf 105015777091763)) (node (lf 15101321431) (lf 140750239850558) (lf 15101321431) (lf 15101321431)) (node (lf 141304224686305) (lf 7969732114849716273178) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 990895282853150860) (lf 1080983766396960858) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 3825606689) (lf 1135033558256894036) (lf 3825606689) (lf 3825606689)) (node (lf 135805324288167) (lf 1153018271025725452) (lf 135805324288167) (lf 135805324288167)) (node (lf 3522861) (lf 1044956070567280672) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1171591) (lf 3424615) (lf 1153030368069730352) (lf 1171591)) (node (lf 7046766629) (lf 1080987063388209196) (lf 7046766629) (lf 7046766629)) (node (lf 12249124496039062568972) (lf 124809334915092) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 132507057660081) (lf 6051207677487115059220) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 9731956877) (lf 126452763508780) (lf 1153049060707205182) (lf 9731956877)) (node (lf 3959840787) (lf 9297996782744185028662) (lf 3959840787) (lf 3959840787)) (node (lf 8191327264458147414166) (lf 1022431475763118118) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 17249001705) (lf 7231862349700968775702) (lf 17249001705) (lf 17249001705))) (node (node (lf 14563877013) (lf 8926167116) (lf 14563877013) (lf 14563877013)) (node (lf 9076626847213796245654) (lf 9298167921729048674362) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 123710025179297) (lf 140754334302278) (lf 123710025179297) (lf 123710025179297)) (node (lf 3260681) (lf 1153025968546758682) (lf 3260681) (lf 3260681))) (node (node (lf 12819030159) (lf 1035953267681312868) (lf 12819030159) (lf 12819030159)) (node (lf 46734412128323) (lf 8855446081551400173658) (lf 46734412128323) (lf 46734412128323)) (node (lf 15638257893) (lf 990910674673270796) (lf 15638257893) (lf 15638257893)) (node (lf 3391803) (lf 7231952429390097743908) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1384583) (lf 3457393) (lf 8560145035292481929272) (lf 1384583)) (node (lf 3020251171) (lf 9297978767246163886132) (lf 3020251171) (lf 3020251171)) (node (lf 101553901350691461164236816) (lf 1044959918186889238) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 974931) (lf 8560009907512451268628) (lf 974931) (lf 974931))) (node (node (lf 10403094675) (lf 981883683873701940) (lf 140752388128836) (lf 10403094675)) (node (lf 11363716796102272647188) (lf 8265105215404137693238) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 14564384969) (lf 140749300326448) (lf 14564384969) (lf 14564384969)) (node (lf 1153056760913527000) (lf 972880883672088598) (lf 1153056760913527000) (lf 1153056760913527000))) (node (node (lf 12550627467) (lf 131950455947340) (lf 12550627467) (lf 12550627467)) (node (lf 12416622745) (lf 1035945568885194828) (lf 12416622745) (lf 12416622745)) (node (lf 9445746397716005191840) (lf 17181728990) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3227925) (lf 7231862355198526914592) (lf 3227925) (lf 3227925))) (node (node (lf 1843361) (lf 1026919677798285356) (lf 1843361) (lf 1843361)) (node (lf 98531217821732469624815622) (lf 9298240003512342544486) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 811051) (lf 7969669057857863204878) (lf 811051) (lf 811051)) (node (lf 3342661) (lf 1153030367264423972) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 548883) (lf 3424599) (lf 140750106181670) (lf 548883)) (node (lf 88255274414891845003001860) (lf 1135009369000722476) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 13490512069) (lf 140752723214348) (lf 13490512069) (lf 13490512069)) (node (lf 7584194637) (lf 1153018271159943182) (lf 7584194637) (lf 7584194637))) (node (node (lf 10403029131) (lf 3539325) (lf 140750240579646) (lf 10403029131)) (node (lf 11879669903) (lf 1026919677798547508) (lf 11879669903) (lf 11879669903)) (node (lf 46734814781461) (lf 1022424878290599968) (lf 46734814781461) (lf 46734814781461)) (node (lf 1728691) (lf 1044938477575929876) (lf 1728691) (lf 1728691))) (node (node (lf 10256632912558071889926) (lf 1035927978779656246) (lf 140752388292696) (lf 10256632912558071889926)) (node (lf 1499191) (lf 963872580610654266) (lf 1499191) (lf 1499191)) (node (lf 120410684874907) (lf 118759873077336) (lf 120410684874907) (lf 120410684874907)) (node (lf 139104127525053) (lf 140752387751958) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 12684894349) (lf 138547525812308) (lf 12684894349) (lf 12684894349)) (node (lf 1564735) (lf 1008926169741606996) (lf 1564735) (lf 1564735)) (node (lf 128108474179749) (lf 7674539165976971395084) (lf 128108474179749) (lf 128108474179749)) (node (lf 3195173) (lf 7969849211738563002400) (lf 3195173) (lf 3195173)))) (node (node (node (lf 106501) (lf 3375457) (lf 1044938479454978096) (lf 106501)) (node (lf 12282290339) (lf 981902372551442476) (lf 12282290339) (lf 12282290339)) (node (lf 745547) (lf 140752723230734) (lf 745547) (lf 745547)) (node (lf 62129454063665) (lf 1153035863346249742) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1171595) (lf 9060319276) (lf 140753059151976) (lf 1171595)) (node (lf 7583703085) (lf 8855464075059188760628) (lf 7583703085) (lf 7583703085)) (node (lf 119311441748119) (lf 1022431475628900388) (lf 119311441748119) (lf 119311441748119)) (node (lf 974951) (lf 6051225692985136201750) (lf 974951) (lf 974951))) (node (node (lf 5972893719) (lf 1008908577555300359) (lf 5972893719) (lf 5972893719)) (node (lf 105015777091735) (lf 8412679170193105797178) (lf 105015777091735) (lf 105015777091735)) (node (lf 53332287299617) (lf 1022435875822960708) (lf 53332287299617) (lf 53332287299617)) (node (lf 3195139) (lf 7969786158045244817434) (lf 3195139) (lf 3195139))) (node (node (lf 10805764239) (lf 1135026961925505114) (lf 10805764239) (lf 10805764239)) (node (lf 1441185969377509408) (lf 8412724221582542372950) (lf 1441185969377509408) (lf 1441185969377509408)) (node (lf 9076870068535266394310) (lf 855787292689154060) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3375413) (lf 6494001601647080685604) (lf 3375413) (lf 3375413)))) (node (node (node (lf 204807) (lf 3260777) (lf 1153035865627951152) (lf 204807)) (node (lf 11342766245) (lf 1135032458745249836) (lf 11342766245) (lf 11342766245)) (node (lf 183623811153934) (lf 1022405086409916438) (lf 183623811153934) (lf 183623811153934)) (node (lf 141303419117745) (lf 8559964871516177481748) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 11879456909) (lf 138546786959365) (lf 8560181070686570725444) (lf 11879456909)) (node (lf 12148170899) (lf 1008906378532192310) (lf 12148170899) (lf 12148170899)) (node (lf 9076798001593970114710) (lf 140752723427366) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16577798329) (lf 846767999477399574) (lf 16577798329) (lf 16577798329))) (node (node (lf 7969822190145161576596) (lf 119852807847941) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 3825655861) (lf 8855473085556978401338) (lf 3825655861) (lf 3825655861)) (node (lf 123709890961617) (lf 124809469624400) (lf 123709890961617) (lf 123709890961617)) (node (lf 3195149) (lf 8560172040397571784730) (lf 3195149) (lf 3195149))) (node (node (lf 855771900466610318) (lf 1135032458745249799) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 97926090784102505085681668) (lf 9298185953719744233562) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15638257865) (lf 1153049057351761932) (lf 15638257865) (lf 15638257865)) (node (lf 3522875) (lf 936852087592583204) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1384581) (lf 3359091) (lf 999907981276004408) (lf 1384581)) (node (lf 3959775243) (lf 8043618184630142189620) (lf 3959775243) (lf 3959775243)) (node (lf 123159329702032) (lf 1022413882771505178) (lf 123159329702032) (lf 123159329702032)) (node (lf 679987) (lf 846766899831537684) (lf 679987) (lf 679987))) (node (node (lf 12013723795) (lf 1026919677798285319) (lf 122060556255302) (lf 12013723795)) (node (lf 101716973740181) (lf 9298122883533751631926) (lf 101716973740181) (lf 101716973740181)) (node (lf 1008925627905540248) (lf 124807187726392) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 1153056760108089528) (lf 7231979443291280621590) (lf 1153056760108089528) (lf 1153056760108089528))) (node (node (lf 14698111123) (lf 117653516222471) (lf 14698111123) (lf 14698111123)) (node (lf 1414164371814629402) (lf 1026940568519524428) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 827491) (lf 5903597691702104670220) (lf 827491) (lf 827491)) (node (lf 3162391) (lf 8560036935707285307424) (lf 3162391) (lf 3162391))) (node (node (lf 15100813457) (lf 100060658843692) (lf 15100813457) (lf 15100813457)) (node (lf 963880284776317062) (lf 1022399588180606988) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1941731) (lf 1153006176531857422) (lf 1941731) (lf 1941731)) (node (lf 3293511) (lf 999917875538624548) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 1597573) (lf 3211609) (lf 8560262118987189125158) (lf 1597573)) (node (lf 810740302977712260) (lf 123151745384492) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 14027399365) (lf 1022407284896333838) (lf 14027399365) (lf 14027399365)) (node (lf 7315693613) (lf 936852086116188174) (lf 7315693613) (lf 7315693613))) (node (node (lf 11476787339) (lf 3441023) (lf 122059079778374) (lf 11476787339)) (node (lf 16040583345) (lf 8265105214304626065460) (lf 16040583345) (lf 16040583345)) (node (lf 12544308436063486623812) (lf 124809335013408) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 8389566549) (lf 1153025968144105492) (lf 8389566549) (lf 8389566549))) (node (node (lf 10268893331) (lf 1135007170581987382) (lf 140753059430504) (lf 10268893331)) (node (lf 34638441930775) (lf 1035930175722324026) (lf 34638441930775) (lf 34638441930775)) (node (lf 9224362949183415074970) (lf 14899708003) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 9335178535360133824700) (lf 7231844337501482516506) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 14832279693) (lf 1035945571099918422) (lf 14832279693) (lf 14832279693)) (node (lf 4228341815) (lf 1135026961187029076) (lf 4228341815) (lf 4228341815)) (node (lf 9003056068993060733092) (lf 990879888347234316) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3211559) (lf 990899680899006496) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1155205) (lf 3490145) (lf 990896383437815856) (lf 1155205)) (node (lf 8486322021408760414342) (lf 1135024762163740716) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 119860392116362) (lf 1022408384810631188) (lf 119860392116362) (lf 119860392116362)) (node (lf 141303419363561) (lf 1153040261392826382) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 3288473615) (lf 119855693643820) (lf 990906279982137406) (lf 3288473615)) (node (lf 16174686377) (lf 837769591349788726) (lf 16174686377) (lf 16174686377)) (node (lf 119311441649815) (lf 140752723410980) (lf 119311441649815) (lf 119311441649815)) (node (lf 7986798647) (lf 6051252714582900473878) (lf 7986798647) (lf 7986798647))) (node (node (lf 3825475609) (lf 1035930177802911802) (lf 3825475609) (lf 3825475609)) (node (lf 135802102669463) (lf 8265123232001670463546) (lf 135802102669463) (lf 135802102669463)) (node (lf 1585320401054597152) (lf 140752723673156) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3326211) (lf 882808891392950298) (lf 3326211) (lf 3326211))) (node (node (lf 14966595727) (lf 1035951068658057312) (lf 14966595727) (lf 14966595727)) (node (lf 13356277955) (lf 8486529212276024311894) (lf 13356277955) (lf 13356277955)) (node (lf 1908841) (lf 140750105968652) (lf 1908841) (lf 1908841)) (node (lf 3408183) (lf 846773497975144484) (lf 3408183) (lf 3408183)))) (node (node (node (lf 335889) (lf 3391851) (lf 122060556075056) (lf 335889)) (node (lf 11879653541) (lf 6863008549512073887796) (lf 11879653541) (lf 11879653541)) (node (lf 7583965261) (lf 1022418280549646358) (lf 7583965261) (lf 7583965261)) (node (lf 9445818464107209818288) (lf 6493947549655459119124) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 14027202705) (lf 819754097288069172) (lf 8560226106682844512324) (lf 14027202705)) (node (lf 12550824099) (lf 963870381587464246) (lf 12550824099) (lf 12550824099)) (node (lf 48934106603545) (lf 124807187660848) (lf 48934106603545) (lf 48934106603545)) (node (lf 17248985273) (lf 7305703369191469744150) (lf 17248985273) (lf 17248985273))) (node (node (lf 1270064576834265106) (lf 123151745384455) (lf 1270064576834265106) (lf 1270064576834265106)) (node (lf 3825639465) (lf 119852807913548) (lf 3825639465) (lf 3825639465)) (node (lf 123709890896033) (lf 124809335472216) (lf 123709890896033) (lf 123709890896033)) (node (lf 3326221) (lf 8560262112390119358490) (lf 3326221) (lf 3326221))) (node (node (lf 999903581619536014) (lf 1135033558861054054) (lf 999903581619536014) (lf 999903581619536014)) (node (lf 125907571876035) (lf 8486529217773582450784) (lf 125907571876035) (lf 125907571876035)) (node (lf 15638241449) (lf 5682272792713718054926) (lf 15638241449) (lf 15638241449)) (node (lf 3473729) (lf 140750106165284) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1646737) (lf 3506547) (lf 990910677626060856) (lf 1646737)) (node (lf 12550758563) (lf 9297996781644673400884) (lf 12550758563) (lf 12550758563)) (node (lf 1080987069898621072) (lf 1022424877887946778) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 2007267) (lf 6789194534027151147028) (lf 2007267) (lf 2007267))) (node (node (lf 7748434236364146507923) (lf 1080962875676033076) (lf 990910679236673616) (lf 7748434236364146507923)) (node (lf 103916265447589) (lf 8855419040162426601526) (lf 103916265447589) (lf 103916265447589)) (node (lf 190221619118106) (lf 1022435875017654328) (lf 190221619118106) (lf 190221619118106)) (node (lf 2056379) (lf 990899680227917846) (lf 2056379) (lf 2056379))) (node (node (lf 10805797013) (lf 119855827861588) (lf 10805797013) (lf 10805797013)) (node (lf 105016045559963) (lf 1035951066443415628) (lf 105016045559963) (lf 105016045559963)) (node (lf 1876195) (lf 5903624713299868942348) (lf 1876195) (lf 1876195)) (node (lf 3293463) (lf 990888685782564896) (lf 3293463) (lf 3293463))) (node (node (lf 11476967587) (lf 1008906378532012076) (lf 11476967587) (lf 11476967587)) (node (lf 1035945575395639430) (lf 1022408384273760268) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1958115) (lf 8560009904213916385294) (lf 1958115) (lf 1958115)) (node (lf 3457357) (lf 1044956070835716132) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 1597575) (lf 3342681) (lf 999900284157624368) (lf 1597575)) (node (lf 1026919682362613892) (lf 138546787221548) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 15638077641) (lf 103363623280654) (lf 15638077641) (lf 15638077641)) (node (lf 16175177957) (lf 7674701296663068655630) (lf 16175177957) (lf 16175177957))) (node (node (lf 42334217707533) (lf 98965106622469) (lf 140751448539216) (lf 42334217707533)) (node (lf 855780697633505422) (lf 8486484157588052852788) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 48934106488855) (lf 140754333990944) (lf 48934106488855) (lf 48934106488855)) (node (lf 7852433461) (lf 990906277163565076) (lf 7852433461) (lf 7852433461))) (node (node (lf 14429642899) (lf 102260219002885) (lf 14429642899) (lf 14429642899)) (node (lf 65424633159703) (lf 981886979388637242) (lf 65424633159703) (lf 65424633159703)) (node (lf 16980386013) (lf 17181409379) (lf 16980386013) (lf 16980386013)) (node (lf 3129406) (lf 1153009475872096282) (lf 3129406) (lf 3129406))) (node (node (lf 990879889287708812) (lf 1008926172358901850) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 1564855) (lf 1135030259721961556) (lf 1564855) (lf 1564855)) (node (lf 13208400238713586335814) (lf 846767998806310924) (lf 13208400238713586335814) (lf 13208400238713586335814)) (node (lf 3375405) (lf 1153035864554209312) (lf 3375405) (lf 3375405)))) (node (node (node (lf 122887) (lf 3424613) (lf 990899681972748336) (lf 122887)) (node (lf 3825541159) (lf 1080983764853276716) (lf 3825541159) (lf 3825541159)) (node (lf 12249124497688531386436) (lf 124807187431444) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 141303419347177) (lf 1044957168870948878) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 5435957261) (lf 125351036813317) (lf 122060556189758) (lf 5435957261)) (node (lf 3691421747) (lf 8264979114614571089974) (lf 3691421747) (lf 3691421747)) (node (lf 122609976533143) (lf 103365233893414) (lf 122609976533143) (lf 122609976533143)) (node (lf 2023607) (lf 7969714098252183502870) (lf 2023607) (lf 2023607))) (node (node (lf 10805780631) (lf 1135009369000722437) (lf 10805780631) (lf 10805780631)) (node (lf 135801968320663) (lf 9298140900131284402234) (lf 135801968320663) (lf 135801968320663)) (node (lf 141302345490653) (lf 124809335324742) (lf 141302345490653) (lf 141302345490653)) (node (lf 3383707) (lf 1044938477978583066) (lf 3383707) (lf 3383707))) (node (node (lf 14966546583) (lf 1135030259721961479) (lf 14966546583) (lf 14966546583)) (node (lf 14161600707) (lf 9298194958719975735382) (lf 14161600707) (lf 14161600707)) (node (lf 13282128667113555558440) (lf 1153025967607234572) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3277113) (lf 990888686051000356) (lf 3277113) (lf 3277113)))) (node (node (node (lf 598057) (lf 3285391) (lf 936852088934760504) (lf 598057)) (node (lf 15637815465) (lf 8264961099116549947444) (lf 15637815465) (lf 15637815465)) (node (lf 7583965201) (lf 1022425977131155478) (lf 7583965201) (lf 7583965201)) (node (lf 958563) (lf 846764700808249364) (lf 958563) (lf 958563))) (node (node (lf 1812111379) (lf 98965106819124) (lf 1153040265016705092) (lf 1812111379)) (node (lf 31339638464533) (lf 1035927976699134006) (lf 31339638464533) (lf 31339638464533)) (node (lf 12691760790363645214744) (lf 1022431476434206768) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 17248887001) (lf 7969822184643240591382) (lf 17248887001) (lf 17248887001))) (node (node (lf 1269899) (lf 125353386082380) (lf 1269899) (lf 1269899)) (node (lf 12416639157) (lf 131948912214092) (lf 12416639157) (lf 12416639157)) (node (lf 141302345441441) (lf 15235530972) (lf 141302345441441) (lf 141302345441441)) (node (lf 3260687) (lf 1153049058291286042) (lf 3260687) (lf 3260687))) (node (node (lf 6509830161) (lf 1135039056553410672) (lf 6509830161) (lf 6509830161)) (node (lf 125357547602052) (lf 9298240000213807661152) (lf 125357547602052) (lf 125357547602052)) (node (lf 893027) (lf 846759202847375374) (lf 893027) (lf 893027)) (node (lf 3195205) (lf 1153025969217847332) (lf 3195205) (lf 3195205)))) (node (node (node (lf 7379454317793767374980) (lf 3187075) (lf 1044957171689521208) (lf 7379454317793767374980)) (node (lf 26941055082509) (lf 1008905279020564532) (lf 26941055082509) (lf 26941055082509)) (node (lf 6107619411) (lf 1044959918455324698) (lf 6107619411) (lf 6107619411)) (node (lf 2023651) (lf 1153018271562596372) (lf 2023651) (lf 2023651))) (node (node (lf 10182836929063844724740) (lf 100064484229174) (lf 1044956073788506192) (lf 10182836929063844724740)) (node (lf 134702591025301) (lf 9298167919530025418806) (lf 134702591025301) (lf 134702591025301)) (node (lf 122610379350219) (lf 140754334187576) (lf 122610379350219) (lf 122610379350219)) (node (lf 25502392436) (lf 990906277297782806) (lf 25502392436) (lf 25502392436))) (node (node (lf 12684845205) (lf 125353386082388) (lf 12684845205) (lf 12684845205)) (node (lf 9224227824150619963546) (lf 1080989262411497548) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1876069) (lf 7674512144379207122956) (lf 1876069) (lf 1876069)) (node (lf 3244315) (lf 990893083829141536) (lf 3244315) (lf 3244315))) (node (node (lf 8338730055520019054755) (lf 1135007169977434156) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 5973286983) (lf 124807187365900) (lf 5973286983) (lf 5973286983)) (node (lf 1859787) (lf 1153011674090078222) (lf 1859787) (lf 1859787)) (node (lf 3490127) (lf 7969786164642314584102) (lf 3490127) (lf 3490127)))))))
set_option maxRecDepth 524288 in
private def p34919 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x47443e5524187261c7a91fc8910f8a452a91ec63305560a828e7c391239d48ee06b847700fa0aea91cc887106147562b891d4a46f1abc38c52358bfe1a2c28b523387ca167a918c41b00fd48be37b91230702449416b82d923e91dee43f877aa45b1e24915d1bd00c1448e37b860504ee09e489147c1905a1f02252c47f094948a608c807e8e7f1cfc3cf522790b217aa912c629054147ce37b868f05ae0b648f98518a4431bdc9108512a4471bdc28d816b0a2a144c30292218d1e0e0a39cc7391109487e22b8634a3c710a430c91e2a32309cc3035163906e46448b1521d82c248528c8c8210e321cfc32e9190a437224c4105163a2c613d28bfc6f722fd486644288870fa9463e359871c906f224444a873f0e72220c411918e8e771cec41b521789a6129290ac6f705a20e6c1be52098c36482438c52138dee0e741c152118dee05d48f5520f8d8a048c1a544cd8c321bea263c4cd0d02131a37dc6fb23b24836357871a8b4715c42d1520b8c321c1634b8704a4134764380520784aa093c2ca485590422154279866b0bd54816293856a8e071c0c2f5888311262152414c73b1051479637b91e4a4071864900d1fb0df647fe44191fd8e7e20844489172a3f710bc32e86610e3247e623984f2a3ef221c41151f5886a47ce219802c88e711cc41151f18c22224439f886123df0abc3194847908e225a8f6c57b0afa00b28f5c4810a5214623fbc8690fed47a6442888710c5479e8988860a3cb0e2438b51e3912a1ce441188910e7e220c37d91e18cc213ca8efc2af0c69477637b839d04e6471a8edc5770d4e188c2ca51d9a38622428ebc68f099d211e43e884690af215c2f551d587ca168a408c84910d220428e9c5eb104e47464348858a39f0b0c1b651cd88f6128a8e5c4810d8a14a409184cea393208444987f2a38f05841c151c59042470e4498882a38318ac11b51bf81ca042a8dec85f0e8d46ee1db83f0a37300ec12781f504350c36197836886070c0c33d830ca36f1d948dac8810f090566240851282af0564003815681d703ac0748690a3670b2c1bd51b185920d1288fc6c3223d46be341868f098946b625584b30d2146ae01c814500fd467e2d48415233d46a60fa8219042e1aac18351a783ea08628d2c6a5060d0f6e2bb857b07b53dbe1de83ee9ec33d847b7823b1ed53d8612082471ec1468e01b80a6a33f012c8cf51a18096094c03f519f846e00ac1f9519d809a105403f4fad9f5a18bc7cf519b86d24666352830aa32f06240c7830a8f1f22043c74015809600528cac24f009607d411b4f9d9f3a1b847cf4015846e005403f47e990fe1fa28c9c73f2323220c381518f89ea13dc330918d8bc21c0a8c5c6f30c461a9c3895189883e01fa8c3c6970d6211ec8c3870311061cfc3e2886f06da179c33851878bbe178c338836d230b21cc43e87c8a30701cc277485b8ff217ac39d885a82e711ec26984a282df05bc0b9802ca303120437a851908660fc28bac8930f8945c68b2853088e71ce444a446d88da01dc239515d824607628a3c455084e1112890d1210a3144ee8418daf087a421a896c4550a691f1e44888950e7e1ce444187c70dfe198c8ae512b8ade1a7430b914697c3048c2644bd185960c2a559c1d3052a0742528ca5122762f9c5f0873f105e2acc5e8851d02c61bcc8968529225544b6289848122572e045d28bbd160f115426985309567294489d8be7156645c489688230e722254895838f0e3a1acc1cf8b06a25744b44118739112a1bcc8958b4f04d220a439d87cd10461ce444a9174a2f315dc2c9517194a244ec5f38ab30de645c45a7816122f20e3c8bfc37d06fe19ec2fa8716a2f344ec5f38ab3073a422a8b8ca5122762f9c8b888950e72208c3e3826922f20e3c1b6866f22fb10bc279517b8ee621ec3ae517994a20e4c89d8be71566422a8bbc6c50d2145c68bb8a50a25744ac8b8517795661bcc8b988290e761f348bb8b4f225605841ce837ca2ef09a48bac39322952ace1c4838b169e2acc8afc26907260b048aa836ca277186c5f0873f1106457c37e4be1904222445f0913aa2e305841be513ba2e214b438f8719071e199c8ba872b072635a45a7912b227545d60a8816309ea2f428b8d17117a245ce2179168a2e314a45de916f8d621c628a5d14b06d92f863e28be107120e2c5a78ab322db09a48b5c39322912f86410912d0de621548b58bd102c645b45c0861d0de617cc2fa8623224a2f845a7856f04d2109c2f5516ba2d62e028b6c6a10e2d45ae4488821085245a627991638cce1c62896c51d17a244b48b147d9913a0eb439ec73d0fb1459e20c86e6a2cb44c441751638a3a2f445c09161885213ca8afc69717494576380915b8bc60db28acc69922af186c37e514da29a1cfc441914322ab1f1c39c9153912a1c7a8a1c36f0cc6450a8a8c895229f221c3e3514d8f8a22441b7914b8cd21c728a4c2c106d9451e1048586a28b1154298514386e245062f186fca27f208c39c913d912a1c6289dc273070544e62f5889510af221c42b513788fa13ca89ac3b7081e1a8c1ee51338fa644c64498890a25f186c380512d88fa2e92895c2d1160e44a63598718a24f1cec44d51258a2e1a3c1c051238a2e448624384890059447e2bc862b046a16d288ec3bd07ed446e21383e50899446603980790575) (ReplayFast.packedGroup 6 0x20fc43e87a3050609941348941193f0b44608c399238d266e35f86170b6e15bc33d86930db6161441d883f112621f442287a3050609a44a0839906861abc11085a0802b234431487450b96275c01e8703139a01b40358039007601bc0388603041223e43528859122e00544cd8c1106120b2c1ca8c69928249b43e7c7cf0fb622749064c1191a2082447c86a510b2245c35b85b70dca1b3c1ca8c69054209cc6084c698d6e234410488f90c2e00e41ce8941058649b43e287c9112621f441d8873131615bc34d85830ce211e4247848d0d220bac744499b8e8a172c01e8703139a23443148603041223e43528859122e275c1ca899a989b1a6c4c5499b922e082447c86b70c2e15bc4cd89ab1823250493689bd8f9e1f6c44e8720935709cc1c291b293370a341ce86071282109413491d124d925ce41f887d0f45254615f834f0641251e2fe8656923746143384859807200ec164835f06111d163a2803b196e1d1401e8703139a34dc2c08d6a90ab08ec6664823a51201823a2c03d0e0627343a286a5131600ec4118969079a3f92411c8f904122342410c6270b6120664108893105e14c2407d1c9087d1fee35e84e50dcd1d163148745137a19442298969084e206422687fb0ffe21f441c880f1136208c37386ad0d7e1c841ca891690471344272899b13161ac48e6481987c6208c37385af09ca2062411c6bb0d7a20664eb83e513351d1629686290ca201ac038846e8e0715dc35185d30b25180e411860319a215bc37a86f70e8a185438189ab1282234421482690bd621644348827226e262a381c6150b6e15bc37a86f70d2a19f4381480190d221023a2c91b12d222b44a882690c261a54217919310a91c0e49088b1128e25cc13484290e0519f634a86130ade0f3433e85828d0f21ec3a280608cfb1bf433ac83f10fa2222301c6750cfa49a466885db0bf2180c32b8cff251a172c3168d55193e030c6b486eb1aba102409c852f0d0e0fd465c8d470196011403f91ab028231349418c688d0f35546ae84090d0e19f424d84e1103221ec4008467182232e426580cb1a73050403f4c11a37634e421e8c111aca066c6914d69a52213a403f80cb197212c46b452918dea0fd465c80cb00fe35a4276852aa51f12c425b81d6a4e749cc270528da43235b4375528381ba127c2708111102a1dbe43f876ea4af13b403f4d6d829235b267fc047009a32e2438c88710e219c265ccd551a8e112c61846039046334493492570cfa19d467f86eb0c9a172c2ed857f19d63574941807f2356049c1b3814902820d8c6268c9f18d200c406e80c10082180c11b91b9005632e41ee82431a72101424987478e8e0182301c6030bf20a8c15081cd1ad149c60f092710ee54a2e9458101102e1d964408764a4af11ac92b528b880a138a944d25b0e8533fe32686e52516035467f928919d54a2e372864d0bb633fc675928300fe052c944c3a7193d4a0e2fc80470c064a0a8dac0dd02211d3e8da874ea50f11ac03f5285808e4a0e02582a2a5030334152527f85820b0c533527d8646225c3dcc87d0f7149ee34e927990fa21cc338527790f6206293ac7830eb321fc3ac5273903249c643d8786a4df0e4c1ca8ac68b3f1abc26583e30e42211c2cf526d84d2473a408c6b5094620442cf525b91021d3a90cc14b1adb034c03f4cd1904649a4342867d0bf219d432986510dd2496c12e80d7243235b403f91a1009a16c466889daa43348646b6c03b007a35b465c85811a71486606b86750cfa1ba412e82ab24b601fc8d085f90d0a19f42d8804d0d2a184c33a86e9069a1bdc668893907260ea490c86fc99a335b4668859d1a8d49ae2ed8652a4d319f42fc86750bb21944933c41d0dcd498606a807e9047208c691525b8cfa19d4373814d0dd1208e33a867d10461ba42ec86eb24b649842729256a4c313bc6b2853b1ad1497e3a788810ee1496e33a867d1046496c37552579aca1bd42904ba19346268403f4823a4be1b942e585d924ae208c9308ba1193e064c6b24ba19aba2e846b28199189a124c69c83e1807a0f825d0cceb0dee2c8c5d083a50f8e48323a3c7470202217c3b4526589c646f603091bd10354986930925724be193493282ab0b9617641a683e11822355437b8d39087a2df458a839324ba4832932cd55007a00dc69c8c11087a256a92fd2570cfa17e433a86530ca21b9c06b841d029a35b412e86f7071a0b7417b8cb9048e497c6949265072624ca932c6030bf2468403f9263808e0aa292fc295052230c466881f124be3044930c19b1ac9497e01f802f010602cc055820f0eba1e4643d8790a4af1bdc92b838c9093033403f48238dea2f3c37b8b4d072619f433a88490dd2172c4118be2a4b71bd427685211ac9208e357842f0e4222544438823226e2e8a424d25b0dee2d341c985f924be195c32984530b6e172c3728be31092072c6b448498d5e15c437a8bcf0d0e19f42178721113221a43fe8849089a48cc1f184cb1775497e155834d0dee2d341c9924124bb44cc1d4525b8dee2d341c98d28a4b3053403f52578d0a19f435285d30dd20bdc2ca525584d20dc2929c6290549494689b86972319493e24083bf07dd49363e787db105509b61cb918e841709a4136820aa49721f44075249829a0974923c0d700fd49163ed87cea48721a442451d18bd6)) (q (ReplayFast.packedGroup 6 0x19c23a4c86f0ce117ae42e85ea83e71e2c0f940618e9601823a1c74900c11d063a180608e6f1d0403040118e6e0042399c73300211cd639a80108e631cc4008472f8e5e00422c2c56f0b09161e2b78586a51301349444fdf8af63f7a410c5791041180e3798602a49f013492751c180964702903c577240d46fe01c91bea37701348dd51eb8dea47aa0acc6f502b146ce37b91b29edf01347b751a7849e469a8cfc255233d4a8606891a2846f012c11b43f3809a0fca1fbc04d07ed0fc602683f087df01341f743f5809a0fd288ec04d2239086601d82188a2b1bd428a45138dea144a1c1c6f70705146637a85188a231bd428845178dea145a38ac6f30e2907fe2be81fe878715ec1e145b58af216d2092c0490249042e01c810a8b2b15dc2ca45978aee165a2d9c5790b6516c62bc85b08b5f15e42d742178076085a10fc03b043d086e01d821a843b00ec10e43d9807a0f621efc03d07bd0f7601e83dc86f71bdc1bd437d8dee0df21bfc6f706fd0e0637b83808b3315dc2cc47178de61c5a389c6f30e251c4637987109aab00ec6aa47038c3e1c0a91ac6f524690f6e01e83daa26b00f489a472d8e5a004294fc54709dd4a7603080ff0eca1d0a94dc3f30af60efc34852998d2203dc94852978c0209e413b8691252b120c242802ca5273e2c84f852f21494a4630092908e8b04d401a8744a52317fc04d91eca51b0d0c0e58346a5173e2c83183a72061029e0d381a1011e029a893c44f0e421ffe89387fea5130ef41f852838cee19fc3734cb98af208d465c52698d4615dc2ca86e904b23a8292bc6a30ba61b9a91fc61704120a0a378c6f12473013426351d18ade15c45f151c7884e11542275081a1020e9c7d551c38d5e1ac45df4be18a4e2f8274ec3631d39164e35191670b25464e35e84c90cf21baa8c2c11b09d246127b4cf970b023da2378c6bd098e1bc426451858d7a131c26484110de30efc1f846ef8dde19cc3784fdf882610641e14fcb89d6495a7b2c14302821baa750c6e70dd205341b44e9d86c201fa6e9c6bf0bb60d843744d5580ce007410d4cd19d42374c2258e9c993f0124025834a82331afc1b1811906892216898883a8f8b48e4442473f8e7e1f12634c679095e1baa4dec56f10761ebc2c282e30b6e0d3437448918d2a184c37e48418af232e200ac841007a1c0c64f8015126623b446082690726313448686b3108b26f48e74015802a327c01e87030c261a5437e8883112622446268cd1108a0e541c988fa908b184c34a86fd1106224c3e2803b007a1bec7ef8c690b962112668c6fd1106224c3e2803d0e060e3c37d8c690af21aec7e54c699eca231c9368936912322443e28c9f10822364451838d04d2473c1c9908f11aa1afc6344c9f9f8a0054420803d0e0623b43098695193e1aec35f88f31aaa235264fc0150c062104139803d0e0623b434a86130dfa220c449889118d2471c036806f0cf60b4446a8369072a1ba490685cb11e531a61c7920d11e615e47e5484185ba31a4420838d1a4131a600a82dd00da01bc420838d18d20da48c24c69807a1c0c35f8c69193e24cc1c9908e993f00ec7eb908f04120e4c45447b38f661e9643487a498d31a6401e8703071e3f2c63486990076184c37d8fd70412231a420c60304e6327c1ce88410d06471a420c06d05ba01bc1b4803d0e062104486834f072a41a2420c06d05ba01bc1b48273002a00f4381860310821ba433d91c69083184c34c86fd111621a4420856f0b6e172c2c28cd104120e544524c6998d223027e5c6290b9616c41488c1099a31a6430986fb0076231c7e58cd0a30b00e401d916b9fae3a4416f90629f970d3c1048fca993f09cc3018c9ea26710bc89b50c7987e32a416f8cee9fb70f946a04fc5870a2f4601c803b0d4a2f427b2c90d0d2a33426b4d133075535763bd81529aab0e5437d4cd1921a243c30986fa9973172c35d882098d3186c37d89c29823172c3138652935711fc27a48738dfa21668e1923e908b431c2c090b28ffb21a43fe47a3a3261f123a2c4932515005e11082a0802b005434686770e8a172c4eb85b7007a1c0c4e680390076180c4688017122e1adc3d188f906160c24372898b108a0e144a048458d36185c2b7926d05861f143e4889310fa20ec43985830ce2123c2468c448f47082465c401791a2180434686770076216447c8209195230441c64015807a1c0c4e68629002e1d142e589d70076180c00a87a311f21a946348859122e26ac4a083911f9a064c7ed47a391a2185c2db856f0d3a32e42c2891710761e8c44982ab0f8a211444886af0b42088466882a104ca09cc8b5894099a30e3c90649ab84e60b2c4d591b298d31d142e589d70d4a216448b88d1071e33446344d4785b61a42626c6a510b126ae0bc8382802f00f438189cd11a21d142db803b0c06005400b8917197223e462689ab12820e447ef4cff8f3e0a0a626c03d0e0627343a285b711a2005400b89170c2e15bc1ce894124da1f14449883b189a1612668c03900760b2c1c2830a9973185c2b7869d057e0d3c2c2899b85c61b6e42088690f65005e00a86290e8a172c4eb803d0e06273400980170c061e8c36d82d104e60e641c1860702ea10da36dc03b0db621641c68fd68db71a9436d838d1eca0e9c7e247a391a2185c2db856f1336216447c869d0b0a) (q (ReplayFast.packedGroup 6 0x4ee61fd83b502024ee41e753d38f0e07829e8c76f021d4f3e01780bf0e6d16262c483dca79b0bec08553cb8d5616629e4c7f10ef14f1e24983b5079d1eb63a187ad05694f16297910ea7874e8c3c64757879e1f443ab52cb883e107403e807b25954f0606b8476a77f01f403c84ee801b043c0068224a77b1d4405153bb882a0fd29dcc7d10ed94ede06f9384a76b1f4c1d551178c5e445a9d9c07d00ea11d29d8c4010d0d4ebe30693ad8d321bf29d5c2c926dd475e362812323ae483a9d4c6c30c5608d42d847d7907e1f5a9d3c6a90e2d0d261228033008204b4915434186921a0c1a053a5896213ba9d1c795044d4dae063936aa74304043b3875c81e703cc348539f81ba04029cec1f904354e6e2a784eea7331a8c2ca4337866e0cac34853978b1e0f729cac0df02014e4e3b893918eca04029c7c0dd02021d8c3b7885ca71b08a43ca878c8ed71e4c3b5538b863207c41144881876e22042e383dca713496c3ad535381fe4d4c088538781c6055408887730efd4e1604280a102aa1dec3a6514ba26245d48a553838faa1f4c8a7913122954e06346867f068d4dfe9be88530f9622648a5537d8cca19b49bdc71b26f345441b6537784ae086a9bac25904314dce15f9371869e0b8a9b7c6bf068548c601e9230a6db163c1f0536b811a468a9b4c48b0d214d9e23f847b172d4d96071810ea6c702dc05a8f729be3030c05c8df09ce300c401a80331ce14d863a1882d0b854d7e7bb90510a5e4122440c40f11014d762978744a6b71a5437d53598a5e03743a253578e3e459429a534785a24d1a9aac0ff26a71d943b853518f620b929a7c2bf0d6d4d3622a8b68a63f09cc98f534b848e48aa9a4c69722ad4c8630a9320a68f0e641398382a68748ac9a1534595522f641048a46a687206c26f53418d421b9a1bdd29706f54c9e35f9326a67f0b441cc930ea67b08d41a5533b8c321c0299cc34f057e0c8a987c273261d4cde1af932ca66b226c38f533388aa2c62998c2d10d214b8e26892e2a64f1a94993532f84121a742c2532d85924692995c6970dfd4ca635086eaa64f0d7c375532585920d7c182532384120b8a985c619261513d623e84f4a6430f342c352f5870a0b2c97a531f870a46ca98ec45515090df61c2837ca6370b2c94b91b2a6331bf48ec871ca62f4a5c1c053158d821a42989c6ab22f14c462f284f2a61f0e0c0c3837aa61b0234016530b8c36287235bc5710d6e49e21bec2cb06f94c2634c86fea60f1a1c3ae521788f6485a982c47f08fa2e2a3dac2c306dd19c63da8670a607127c877530185960c1a97fc7650e814bf60b5922ea5f71ac4269871d25f3459429952f785961a4297ac27307014bce414889b0e3945fe1c4917ea5e3052403f52df8d764b7a972c6b109a64b9429952ef8d224bb61dd83d8a5d744fc27985e125d31bf48ec8718a5cf1a7c93c513da4a244f2972c82f22621c62971c5b70dcd4b862db83e30b5d4b7e2e392d8a5bb20a427a52dba3b21bf296cc62b0b5d4b5e0fc8216a5ab0edc1f752d3a30a1154890d1211119202630a84d30d3611ec1e68497087e1fdc40452d189d6173c37352cf8a3e1c42966c14506d13aae2498eaaa5971b9c3528368a5930f3c3e88060a58f188c35387108b2717542c952c590e22252961c8290f154a9e31192a6a5830f3444952bf84c2177295ec38507014aee12e8368a5731d0c95bc79b04494ad615282a704e208da959c4a324962092958c2410d0d3c6e160836e9e333c6424f8f1aa103420482d48878c2a221a449c89310fd4abe44a91f710fd49468fb873924a14ab61e684d308f61a6c24b52ab82264aa63b78736a54f1a9c8bc52a58a3e1c52951c5f30e2148ce22a90e8a44f160c8dac4971016210a8d4c51d0e21461630c86fca237115488d51818c3235b4892d1c50df9448639d85309adb11fc8b04c6984ae087a5f0c6a10dd126f612f85dc9127125c4038824910f0f342c14881876e0fca43fc429226d21f634e89bc90f701948c248118ae2204243cc6f5224121de01d91a88b2715dc2c948758d6a48ca437c04d230121a637b91248b4315c42d048678d8a2f8242fc68118d1217602091b4909f09746b6420b8066082a186c1410619213606782ba8b0715bc2c140ff806203fa106c0330419083e019820e87a300d41e843cf806a0f3a1e9c03507a5028601780a0814700bc05140a5805e0292089c041022504460208110822b010408a410f8082043a081c031020502ae01f80aa844f010c1134229808608a2112c043044908ae021822a820b00c408243d5806a0f52080c03102010f9e02283e68f43221c3d047f5910e1fd241ec88710791d264498748901b224c406473390be1cca3f1c85f0fc51d4e42f87529073217c42747ab90be1eaa3afc85f0ebd200e42f88028fdb217c3f6473190f61cc23f5c87b10991f8643d87e08f3321ec3cc477390f61dca3b3c87b0ecd1f6e43d87ea8f6b1f6c3da47a78fb61e9a409c8391025202e41c880a8ff320e43fc485390d2489a41fc86910cd1ec643e87b0900f21f440347e790fa20fa3e8c7d10fcd21463e88852903f1f4440f47f18fa21fc2416c82d10a11eb641687ac8f3720b43cd4793905a1e4a397c8810e5d1f7e44087de8efb22043be472d90fe1cb23cac87f0f2919c643c86708f1721dc338474b90ea) (ReplayFast.packedGroup 6 0x4e560989394812702440498606a9af10740a184b509dd4e5e20d9396a87b093ca1e54d580ea01f48d1802507b11d1e0188746a9a7156c23b514b872609a48a554d18d660e541a7925d0e35533e1dd83dea99b14840c3918a85330a3c14c8606a997127c08854c981a2024c8d1428981be0b7c07f42818502178c144458d8b1a46e2a63c043080216743a1879b04515316019812f008210349a554c38256038c938810ea30701dc8c154c1847607c410754bf84c209642ca538f82524e3a8dbc1e1236e040296ac40f25a9462606b9188a97b107c23854bb806a101491554b9882e0f62a5bc08b015552d628e81a29a070e8c68154b3874a335aa58ccd7074e33baa57cc050a5e301aa56c09523d952ae63d852f18f152a61af94509ab301246ac54a78092012c9c0541b88fa506aa51c0af01353f6e0ae94a29ab319fc3458069009a018c23b84cb0a5635647ed54a5809203b4a51c15f23d9528605a8c26a93f06d4692549d986604d464a40a5887a02fc052549b8252526606e810ea92f19fc34681b5035e0d2aa46c29518455226a448d350806354242ad48d10aa32d2622c13902623112a4ac0bb2927021405053778aee15f49bb5491836e0aa2a47cd0d0a5e3442a46c24704823282a45c035006632aaa44c40b080e34b2a43c0bb01863012082c7650209521601880351881520e17d945099cb010c01f8c18997732ec672823d199932ee12582411975518e2099462993332646accd4f0a5e3562a40cc450a5e310aa3fc64d257d51f606f8744a8f735343178ce2a8f302cc915547781760214050874f8e9e0782a28c5770afa5142a3accf519e210f45fd54738b02323aa38c12b022151be022804118bd51b633f868b0af215ec1f884caa8d7325c6a6852f1aad51a62bb857d04b6086a913c615079a489aa33cc8f09263252a32c82d0e85518e2bc857b09620fcaa30cd5b1aa614bc64e545f996a312416f8cfaa8bb22548a7836ea8b715dc2bc806900ce1772a2ccca50b0233c2a2bcc9719f20e9c671545581a211daa29c0d108dd499e33f8677083e499a7edc67f0d1615e4024804d136e133c7ed8992a8a3096410d544f8d3a16041714d41993a33f41d38ce898cb35046ac849f18c951361308368a89715dc2bc807b00f21772a23c41f0c9a4f028dec6a70e2d03be02080ef1bd5238e8de84dc8b5b17b42fa82a48b57050c25b812481df03bc35280431c0a16ac1998e1301de011471491bf1baa238c71b91350d461b6471391b90b5a390a471d1bf1baa010c70285ab0666384c07788e30926511c71348e38086381447182df1bfe1a8c8dc544781de011489a8e28a8870354237543f8d4a46faa1cc3b707b916ae0228e290b5612fc72045ab81de010c70280451c52467c721943f1c6e50e403d807d024a009c07285ab046d50e6a1f8e37008a38a40218e05233e390ca1c9447024950e607780451c5200a401380e507e616ae6ea80451c52010c70285ab0ce61a9489a86a32872389c6ff84930b0225f2a1fc0451c52010c702919f1c8603bc0a1812501ca1a9489a86dd0d4637547138e13237216b66ff82df0b0223ba077c0431c0a01147148c31185e03bc0a184b7082650fc092802927c216b41f9543f80920cfc19d83330dd216a494d40efa88637e40218e05008a38a4a25943f008638140228e29186230bca268029004e03bc11b84c300fa0fcaa26c13f008638140228e29186230bc09284c3036207ec710823704a2094c70783a11c25512e0218e05008a38a46188c2f067e0cec34884c3077e0fdc02182351c09510e0228e29186230bca2584c3288601147148043287e3812261c4bd09861a42a25c0431c0a512c0228e29067607eca1f8236a897094412994499c1e0e9c70954458f0a1d9407f5443808638140228e29288a467ca21944782821bbaa22c33f06661baaa21c125233e009c377944184a608daa1fc5a90b5a1b9a8dfc13d237d50f60fa8216a877367c18e8d84a873086c8dc825b0b6150de2cc825b22f150d66da8fd304fe40b2a19c6cb0dae1a4231ec6470c7a181aa18c049008e0762a17c175285b47cc0ba8279070547ce34791f284f3181413b827910f150ae23f84faa853096410f5427804e086aa12c6270b961942a11c75f0f01508635f8344a83f1ac423f92ea8cb7082433846598cb617b432c48758ae221d2285c68f09fa142c8918382a83b47148be541b903245f2a0cd15723d247baa0bc2bf0d721d228f9c519086a47caa0ac4810989504e285922ea6631afc9985411884e1132a07d21102ea18141c14eaba1ce3aac88753318dee4cc2a06d131246d502e2dc91ee8f53092c05e80a1056a496c3d45409855e0a0aa03c6c10b5d47be30891ee8e97214c3a54671a6e60afc33854059002209a2c1c583087e210e3fc8842a2cf0f8420d9166a807096c10f540188360f829ffc39326fd4ff61f2916f11321ff422653fba2fa20a44468700a7f30b2434853f78c1e118431853f584d20db29f9c683060920f641e8862860f0b3c0838306a7e31a0437653ef8d7e0d7c8d853eda3ce1c629f5c14709dd4c6e37b931aa7d329445ed53e78bb6005403f40f181de03c49f2c6d90d9a1a429f1c12527c303c40778690a7bf09c411893dd8c560a829edd3d10e6d4f6624980dd02054f5e16682d306d14f5616b82770701)))) (q (q (ReplayFast.packedGroup 6 0x57ee2058686abf3058c28a55f788ae57d61e695308f8305d4ac247558f821d52a83c4052a0d57ce33d86830dd957c61d483ad0816093406181372a0157be1a782e4abdb16dc9d445b5809601342da55d38852111281bd5d3206d57ae0fa834688cb119431a5275a4ea0782af4c08501761d3a7c8c3a1074e3e42af3d355021d579606f80fea88b037c0989444abc71aac2cb55bf8ae256fa39ac79b0e6947d616991f49a8f00a40158d46abc309d4138802cabbf16e481755dd858649b435c891aa64b1a9499255db8d960bfaaecc22f2afd575e1cf901aabab03e424c55d387463ddaae8c1a30602067a7d0c4931f41573e05680d8a45307540e980ad2451571e1cf95c68f17125c405878aab9b058c2928512ab9715c442955c989021a42ae3c5270246074aae2c2d500590dc627c85e906e1570e0f3852502c6074c0ea91bf2b834dac0cf55bf8d6a49e2a79c0e702154f2e3ea83a8887310e431a4595a79653cc2ca55bd873a4c7a6d5d071087a36aaaddc0cf234556e630e885287730ee421b55b784f247cc1c055b388fa56caadac39d06fd56ce21484f8ab631d2441d55af8c5616d241ec83d23dd56b61dc83deab57171cad4c6bb0b61569e0d380cf014d5696109802c883750dc20d83d8ab470ee41ec51b3873a46caad0c6a30b8e4b7ca74859681eb102c07a559f828e042aacec04d07da00b2acdd1a705420aa4accc2572b11565e30585b9281620f499753dd846a4f7299ec25f0575406e361933c9eeb406c1d083a31ee941de83b8e83092641b280dd01b074a3df2acac47d09f1564e024804703ad564606b82baa44348843028514a40f481c11b558f8096498a20dd43700fa106c10b8594ab1b05841bf42858c220a12ac5c47d10e1562606582baab0f0584ac2542d82ea1494a1654378b3250dc10b505182c24d1a81fd0511cfa124c81f558585a20e6c1c1521384e6484a8fcd16f08fe47e29f9c67327e5560e1c98395157146ce13991b2ab031acc898871aa3eb09c411781fe9edf4ea488f8415249e3dbc28b45858c261a542c242cf8d1e0b3c8fa8518aaff1494abec51b2af755e40b785130a2a122421a802caaf3121c2198510aaeb182caba873f27e955de15794d0aaeb08241349408a47b18ac9d482350b6e48f296dc39325b555ce20a83eeaae3058c28c556f8dde157432c528788d24a1a9fac2c127e94f9e2ec93e6a62f1bdc98b437b8dee0dea2cfc5710b3d55b630692daa72304d49c853d1825a4f42a63c241298d0bfe0a282fea36f04c48db52978dee4a5a94dc04d253521163598844aa7b1034a9e552f8c1a54ba938c0e324e15436071950ca82704ac0f052c189fa504a449c47d112521de34d92c0849f093c43b526180924982144c1330511532e09794caaad704aca3b5569826204029e3c3ff278d4f6609793d89103106c44052d18d764b420f9c57503e5559e0679554aaa3050caa8421b84b6086a2c4c41f0b11535e2a194d6a79b05149e653ab86be4eaaab2c25704314d8e05c93629be303146f8530b8c1a4c2a2d0c6af0b412176094885caac7097442640ef807e03baa1cc40f2871558620c83da8c0717c430151bb881e46ea8d3c03b234d21161cb8844a27315c489c920caa6b0b3ca9a52dba5b6463aaafc1e503c601faaaecadb19722e6aaadd4e90b5d5566512861d16b14dee2f1937aaaaf1b0c2da525984ba49621eec3dd004a468aaaac2570575554e12b8216aaa312e409247b790e21edc190554f8812031439b554d88220fd2aa5c07d00ee086401191a2aa931b042d95313842e4c4c10c554780fa01dc31482baaa8b07c410655438822550635d85aeaa7f1394263536d88364db210dc58f043554f6126813b0d0d54ee01a87e10d0e00141e755398d7a133a8c4c25f231154de06a8476aa6b0b340165533876e52e297bc0cd08dd498609f926082cf1bdc97b416582ce05948f65531884e10faa97c2af22ae47a68f48634aa5b19e434086ea90bf131c35e885f09890a9e20883f0853f0a9c2fe829eaa570e6c1be55298b8e4ea2a93c6a10e2946f631191bca1f322548a787b4a1db222c40085869c6738cc87c844b21d9549628b81ad0a21548e0aa877b0ec54e4e06e9392a73f04a49cf5521a4b6538aa8fc61f0b295476343875d0155546e3ae94b6a7a30d6c9e887ba81eb51942df40f381ea03caa8cc0830166028aa6cc55d29b14ade95b8776aa2f07c411255158042468aa89c035080648aaa88c41300fd543e29781e0aa1b021401780c30256010439b87410ede1dec92d810f022205540a99495014611fc936950ba49a4582a84c6d10dba03aa3a7c74f0145541e915950590361382a81c7f100c1540691594ff8f120782a7ec62d08d94f8636a86c927c1381e2258e06a53f104c0a584b1253d53ee20c83d8a9f3021405f882329c953de08994f5a7920f9a9c8c4df2722205a2d3c5a7046d5116a2281e0a9e7106c1ec54f188360f72a77c41507e51636352858ca9db091c7db54eb810602aaa74c3b7081e0f62a73c41909dd539605f843d0145538e04280a2a4e304ac9388110a933098403f539382524e4ca4c54e18666537e1298368a9bb174c30f8652a9b7104c1f7433186620c9c34853b1808a4ec217ec1f905b5004e009801900fd0bb617e82ed0d21536620e944285ff042c17782ff0d21) (ReplayFast.packedGroup 6 0x12145a18b510c264804b7f45638d4220d42428b43259e18243108562906b12143928b428fff16dc9974485890a13443ff8b3b162e109c22a9145106a20bc3fe9131089a1c641f186b323962b0a3ffc48509a22c9440c8b16890b2c9435e893712721ffc34784830902121459d91331052486c44d882f0e3e1c641c786b31586048c1a5822f005a02bc0af81cf03b644b458b47ff8d7a1ffcb838b3a8fff14a4b3584c5162e2b0c1f1842708aa1acc22687ff0e315c1e59286bd085e44cc41388290ffa226c38c86b31586048c26583e3089a115458b5705857e1a7c43852afa55e1c7ab7ec71f24a222525a7cb4f16a21834b7e57038b6e221a2b1d6fd0a4e147c35e87250d42139496385630dce1bac20f92beadfb2d4427296fd0d2e2c92b7ecb4f2dfa2b0cb80c3952ad95bfeb538b3aadfb59ac9008b3a801b1dcc3cc800cadf7542408556f98d421c42b7bd0551cfe124c8204fa39f323e8c2498e68adeb0e9483452ff826a037c97f41038ed2040aa51c27329454b0e6b6847f258558b6b6a851d2c595bce085819cab6b09cc0b095b4ade311fc8be56ef906a14c2b76c0dd0e8d5bae2148852a283453c39c9141239d4f0e11d93c2a3231bdc8c856e9880e5822ae6c51b2b995b9e3588720a62b1bd498a53218d364c822d1c6af0b45221e34d8886a65f185c99756d58a3a0e240b583810cf65b54434499b8c2e4cbc104899aadcb04c43a356e38c2a5b6a1dcc0990771144e28f81630a4a144ab70c41d08dd5b4e03d96d288cb030423256dd87165b72b6fc51f258d5b7628f86a8894f011402084a6ab4b188cad256db879a54c2b6cc88b0fee54c239fc73f06d95b5e039846e90b7109c42d553188aa54c2b6ac5f30e2d5b4e0398470ada3116c31856cf81164e1ab66c3c50b6e4a9a9a9c12926a55b2e0b181d0a6a703749a9521f8c1e487ab64c51d2ccd5b1e0e682a2a92306e4a4856c588a61952b61c45b0c695b06230860f0c695afe3078a1ead7b116c5c256bb88aa504238ac73b08a614c2192c04300820c92354c6a90e295ae6134861110a55ade161847d26215aaeb55889aac83590439056b580925ace02381d0ad6345eca5b56af881a1a1ab56c62905454bfe97f8102a78707c49e1820e955f4b1c3888621155d5aae39d9144ad53116c29852a3887a57a2289c5130a2a19e4951562b85860e5cb1545cd8be617ec32945af8d8218ac2d843eb8b9a1b0431383eb0b5d1e2e2b783cd0f155a9e28d9666ad4b057c05781d482bb057408f81d2ad471b0426446ab827a04922cac6ab0b295a869bd9318ad3711f42ef53158af24c52a03c62b280d59ee36092d88037006cb4d47a38f460db2b1ec6272cf5177eb1e85df26315a7e2fd82a2ad3b183437e569b80ca042ab4cc25d23555a5e0248047039d4d469a88888a5b345e4a7492d8a62b120498a569584d22112970c4270c624b842265693a30a47648b75691a29e1ce48a0836cad1f0a7c12a92b4acf7187cb3d568d883e11bab45c2732b1b0e24ac6568984d256e621395b8ab6356c444356879a4e58eaa07c1750a5247cca07447388e645ba98dc6a9070e4c6a988c719112e4c4444a5685a34e0d1ab41c973247d106e014802708354e9e1c593a68e9715c43a5568181520aa2b3fd175107559f6354838b0e2559ee2e28652acf3187c8bc56778d1e57142198518aceb05a421a8518a31b47dc39c918d2b2959ce132923cace346fc0ce566f87be108ab36cb7b08ae2f7ab30d66114fd59ae3628481024614a42645669816e52daae2c2d32b89599e0b18158accb56b4a678518acc702d40f0514d87264532b30c4571551597e8a5879e82b314a40ac56558c3a5952832cf7520c941de01e803920ed1656ad28594acbb0bc4348565ba29e19b442b45118a22061c28c56599ad24832b2bc03b00720c2ab2ac42726fd594e8ba93f4aca30434264564fa55e1c72b26c3872439556e313955aac9744fc43f515d873e4572aadc5c52ab645e2b24d40107c2105c32856479d52442c24990e4ac8b05d49095311a4f247dc988562ba6f64b6a8efc61123bd4bce8a7962a93574bcc4d555e1a46a578428b564382d64d1a8d8c39f23615906239917cac7f4df4b1ed279112e1c6a9bec5e726f958eeac58894a32318a48c85639a14a42542498e90ac6f186c98c552b82c254aab1ac415098d58ce26484c709060fc2b18cfa920fa0e9c82c562f82d60df2b16c16b224558ae3368870abc3121c24495e10c0d58a620b83e0ac4f0f345a056258c322dd2af3c0dd0252579a954d2a90221588e1c4921cac4310641f0485b90b654c2b03c83f1069575623c95d49033115440c887eab4b00f401d85988b2b56942ca487788fa21daaecc51b0a4a144c340868f03ce581c1cf94312bb20d0ab0fc807092d58760a2810aac3705ac97a56198ae210bc4295617873e4f72916c1e1008648b2b0ac0c104965402b09c5ff0d210e6e1cd942c859f1af435282cb252e4af2166c2cd059d570e28d95c2ac2303e40cf560faa6a1a42a3bc13928ed583634b95bf88f656fa336c5e70cda0db23aac35b0eaa028a3a6c72d0e99582e35f86a506be1bb280ed037203958262c083d0a44714949115607806e00e40cf560588165402b01c4ed09ca0492b00c6a3286d4fc633c93f0abff1bf444195fda43644ca95ec2cb2579)) (q (ReplayFast.packedGroup 6 0x192c99e57b58af215f41288236a4c75ed402585f70c020e7493197b4af9b4c1ca5b57b58d1a5ed204ac0390afa15ec04a80e700591e8e13487a2a67b5e5499e57cb8af215f4be4c255046d5f1e2bb857d0cee55941824c5f98a6319c2ce8c5eaf8b01ec03e836886171a342f7867707160c2c9d357c3af8634ea642cc8519215f0e6a8859d198d3216642859d193543b6309869521da2242be0c2f728a15efe203840d1a5d5dbe0a2976eaf7b15e42be9440af7715e42bd83f0af730fc46954cad9a56160465657b78b0232c42498c34af6b059490957b38cfe19dc75057b184ba5642a33d46718655ebe6b58d370b0232daa39d47319355e5ebcb8ce0af5b312ca3e8c8098df51f4637547f8aee15e420f947eacff4cbcb3f93f4af5717bc33b871303361c42bd4ccaf17ea10f465557a78bee17bc32a86e10cad5e8e0c197a2af4b2ffc683843d1a194f9e1b186e127cd320e5f98c8704fe320a638cc6f18e20e9c63557a3a68e0e32bd0cc6d18de09fc5f84ca3848a09246514cf38cfe19dc37686490dd532f665e859d19e55e7e2bc857b096e0fcabcecca10b02330a9c0c52928294c3e987838c868b19fc346834505224e02a39d47319055e6e0c481772521523ea478c8ca46b15f42bd9234a59f17bc33b92ceaf330b0417157979872124c66d57958aee15e4bc9c07700ea1772b9bc5790af65cda91ac16f246933a63178ce8af231ba437684e50e5552c6a588c8caf1f15dc2be9564a8f751ec6b0473f84d20b041d383a30e7e48fabc6c5770afa5d1a3d9c2c10d3a09a4104923f0f660b8abc5ccb30b0234c2bc4c5770af60f7aa56c0ed29595e1e21085dcaf0b107423a534189ca4d02bc1c5f50bfa194abc0c52700f60534b194849883a2122bbfc60d2401168e91b88470b455df63579640aef71abc89f57799f52442c2979100aee35dc482c57779fda09fc6e25771a1860e947d4576f85f20da28bbd5c522ed24e62ec85db00fd24d6bb8976f126224d4031804d008e01a435087252ee611c42a78938aeeb43f471c844b21dd5dc64a29771127a247449a806300d2115c2389105240624acbb78931126a011c024855f2d955dc648e9771126a5dbc4988047009a1ca4bb9d10521ea112c7205771808e24d4bb789310092157490196cb12555dbe296806500d213bc48e84d12ede24ac4189144aedf24d4a9cc04d00921204a9c4831906220bc8fb913122e55db691b8484aed701a403284ee926b24d44a2976d0d2e24929fec42727f924d637989350d4615dcbb5893100ca01a426884ef124a12cc8d6976f0a6220c48fb91330a5224aabb7c6a3003a114c22d893d0ba61c8c8ed86e90cb2462c1759552aedb5dac49884d125a6247249ac9352ed6019403484d109de2494294892b10ee2472bb5c5270a4a249cb86892aaed3172caa049518d660e544a849658092013426744cd930a1a5c4b284cd13a55d9e0b191ea9e1f127c7875765874a423abb1c3190451544602695108f171a6c3c5568184425a0280dc62b046a406c0dd82a89d174244745849321415d8644a914f22d91ede15f869f069e1edabafc2690c3a44e2b45c39d2d155d7634c9636ac230274b085315ae624c548f584352ced5d6e90688470b415ca6b948898aeb310441f951d58d6a4752b07c6a50dea17fc21a960e8617063418556138dea584c28c575788f61ac4b1f4595890e12242f985948d530e2c3545755a7ea5d4e8a896e6a5cf11f497344498246575a220c4490bc21102ba8d20b0cea4c82ba7c801265d4b6e34a92daa6f309a41c9887390e65d3c3319378ae9f1c6c32e8872ae9b226c8c7574b8c4259f2ba4c82911364902ba3c25b043109de16b827707055d1631087129d8b09fc7625743885e13daba0c08f00594d6e309935aab931bd4ae446678cde199c330973f87265a82b9ec6a5007600e4184573b82c24af22cac4350b291f5e3eb83ac90b715bc42d4b318c26115459857398cde13eab9bc41507e15c8e30a9723110d5cd630995feae67194432980d708dd5cc6b3591cb082621bab97c39326315cb61ca9636850f0a1c05e8282a27f44fc899572b88ae2d82b94c801110d5c9e9d48aeeae4b476438f572390865b6a13ec5e904f95c8689b971f90524cd2742c4931d09216e1e6861510b51d5605d81dd0ea94d5606e812926a9216e22a885aae3b10a430a856f23a621fa48dc2c31236473ab8dc3cd21c1203e30583cd085221fc230880ead6f1accb5b57198d6244f2b8bc0d708e158ae359962aae2b18343825713808a010c2d157119aba1d8ab87c3930e364764995570d885e47e2b85c2c310e1111e2e9865884fb09f4223570988aa109c4045465a8ca1702b7fc6a1259d31a6104905918d23fe2a4cc87f280a4c82924c41307e5478e35e86ec9687478c99a871d1052199c8b04b3b8c3e174ca6e92570b26194492486e896631a5437e87c50a692c9606982ba962f1a548ab4563883e5262242cb17164a2d0c2b1848516621c94b7f8b3b2e0f10a48fc56df8e4a5b7ab7fcb251686144c2b151a98c421c8c35091a896a30abc90f4b25962e11542428b31164a2d3e2698531105e2d26898916e906b460cb70456396a22c9434b85631106461458b4563a26212148b78b30890b20d45a4848516861af42728563169e2b0e39492569273188438848358ac6) (q (ReplayFast.packedGroup 6 0x31760e484ca81f303e46984095808e0252620c5790af65d6207cc0f9188206646834c23a4b6524a3ddc57d0af600dcba040f998ba33c409980f90d1a19dc6968c7701be1eec16e830901fe5e3c3b18cdb0eb2323cb348c22991f317407c868d0cee1eec184978f19b633c41d383a1293e323a3ddcc5d19e21eec64797d90f76323c62e8cf11a4a330c6114d2587460a546924cc38f76323c6968c7701be317467881331a5e03fc655c7630eb2300605a94b68f7731746788c010f76330cbda8345036634ca600cd37195634b463b80df18ba33c40998d2f01fe1da43a98cdb2fbe300413f8d349a6f15dc2be821c9a6b021405e80a09a5f317467885770afa0b7c10e8caa9a5b34b4a8e8c8e9a5b317467883a3074e349466d82910f76330a695c24b27613176683979f18ba465c92d8c771a56300495c8cdb1a5e51fc6968d349a5f34dc647919718ee037c62e87651a5e03fa696d19724b631dc6958c012572336c69b8c8f18ba34b4697c13529b234ba95cc0bd26ea524a696cd37191e0b74a288cab1a5a31740a48c771a56300495c919724b600c412e8369260e02cc6118293292d4c1e123949304125ec431693609a5b317469b8c8f01aa31dc6958c01232e496c02c949326ea336c12e8d2c9a6f31dc6958c0118ba465c92d949526ea336c12e80d71a5b0aec3278d369a5731dc06f92b918ba465c3b297df191e04c407f82dd28a232ac6958d2d0486091c66d947f1a6934ae62e85790af60fe469586e51a6a1004bdc4d2b81a200dc69797bf291a0ffc69a81411a5609848ce52b98086522cbde8cc29a5b317463b80df232e1d94647813101fe0b746838d2d19b60974a3f95630c9e5eccbd597a29a5b323c0988c7700620304343875d2fba00dc07c868b0d1a15f42bd8047011a00b407b81c91a6531760188c5d1986010c98392b919b608f4b9b8c8f026234b4bed94850d0e1d743d693751a0e30040c1936b18ee5f76a5b8c22afb75fac69b5737a572336c8cb930724b65f849ba949318ee54760bd8d30a6eb15dc2be827f26ea32aa95cd2b92e6e323a95cd2b918465474600919718ba330c9838043290a34b492d803102625e3c655951904761a1c3c3845503c1547695c8c2318ba330c9838043290a00c42bb857d2aca32ac11d8d07030631dc045818f191e04c4a8e579b81be5f6a95ccc5d19864c1cbcd94852e6e323c09892b8af3f061c69852b9995608ec14a8d25072a4ae2bcdc25d0aee15f410c57379a0e064c69853079a5a02fc06197e298bb52146968c5d018a02e466d82931845317698397bd06663174094948b061e00c4915877529354c1e2bb857d260e336c1498c23089655946958cab2e6e091c69a53078aee090c65591b905ee341a8cdc30f2935465e3b891972f365ef28cbc77101f200c466180432fba465c62e8129260e5e7c3a097ed1a5a02fc8cd8c00afdb465c62e80dd2fda1dc420e84112fde34ba8cdc68d0aee15f406280c319b6323c12e9565031e05248cd57eda32e31743b880dd0cfe1a3434285790cee5fb4697946d25365fbea658d2aafdb465c62e8771029a217424d8d332faf150c277579f98ba15e42bd83f9291a1b9469a84011a560fcc24d885ca91b0fe433f868d0d0a15e433b8d2f07fe51b4beb5485afda34b28cbd79f1a4a5fbc66d919718025fd4a4651978eb65e7c69297ef19b652141fc80712fe209740a097dd06d2012466180430f2e00c42bb857d2aca32ac0f8823b2ac6089c49c8d350b3a34ac20984111a5e34b409a91970e815fd63ad97f3816653aaa42d7f104ba0504024807f0362071c01b8c8f18463004a4294eaafe315e42bd80770196035c6118d2d08965ee2bf7d79f1a4a17dc30082ab038e0a8abf6c40929121b94697579f871e17dc300979f05415fae31786e11a695e7e69b825d02825f74661804300621b84bcf8d3506d21b8c1208d2f026a1d048cb8d2d2fd3193cbd857e78af215ec15351978d1a15dc2be8677018602fc6478c012aca465abeed7dd19855f9605f8740afbb5f74983c241260e34d2beec30f0f2e52a4a8b8caaaf370ccc187949b18b9534e02182410e81522e021804119860ccc62e53078dc234da3ddc7bb260e04dc0968c8f18ba012407281af2f354c1ebf2930729a608fcbc792b9808632aca4581f125714c1ea69823f008615dc2be8319062a317469297ed038e06f46478c2318ee559409b9485296e522c98354d38aee15e41fc8d372fba0fe469a94892f7e035c32794d2a90b02d4a4647bb869a5e3c3dd831918ba310465581f10cee04cca42823f008619fcbf28d372f3e1cdc3ca82272f9e34d42ce8d2b2fce104c37657e78af215ec1f984bf1a655e7e2bb857907f25e7cbee8d34af3f0fe4bdf84012f3e34aa3ddcc41026608fc65581f105be08943ca87bb06b54a7606e929cafcb08fcbf38cab03e25f9466d97e92fd6323c3ca97ed04495faebf48c8f2fd6308c05997e0afdb0c6418a8c5d03623492bf5d7e9191e1eecbf38cab00aa08fc14a8d25062a0d6c68382df03163102bf4c3a3016a523469257e7af1e336cbf2c0c1017a5f8e64797e198025f7e0c78d06afbb097c32585dcafb704c407f57d9874e336abebd29b1a555f5611f831904495f4e2fb860105525ed415257d18fb24832681c0b50182306a677cd0319dd5e6e01c979aaf9f) (ReplayFast.packedGroup 6 0xf48ac888b248620fc26685a10d46005c2cc45a1899a45644419131111620fc4e4957723de24342db8cdc899b45644419131007a1c0c4e1890d1972333200bc5f50bda1be4035803b007a01bc15d86250d46165c2e385b723de13344e9838f002e168233ad1590cea44aa3ffc83d12063134470898b116245644458883100244c491b89812a524ea43ff897a907b22c49558903189a2384490898119724ea44c285b7107a4cba490c903189a238491b97612c462482955c6a712f5270e1ca861b22b21a6444486fb0f72270c4a88221108149ee01e89cd0e062772913c03d11821c0c4654b1780824c1a481cb17007600f4481897b0e061a8c4c285970b6e22c4870d1ef23ce44a25e8c6bb0b961b9a58bc9032252240c8708897112a1ec48a788b117a22c5c4c54bd1a4da2f4410482bf0d3a4dc2870c883226244a448150cd919621044634bd191c224848668bd0a1ab244c9d4923713a5246e359891a91b30e2446c50cd91c20e1c4904fa187160c0a6a7c49321c134c602092aa99f7513c8954cdda752333691b89c2998715bc93d4cbd8c1a1c02656c43d2a3132167cb8fa11cc9317e175871298ab09ccb6a4c51870e2f42616c9330d4e2502615c90d0d4e245a3d1c61b0f4530a604180b31a6253aa613c69b244d30761f884ce98371c8cb7c4c19a75208d43728340982f1b1409184c92c661a3caeb4c13ad064cba605c7252df1300e36286a5059257225fcc3cd22551a9e35395a497e31f3c9fa4bef80960124347868106952fb602580470c0a17ec154416d82da0b649094beb805e00fca3c476b8ed60a222a6c0b92a25027e2db974e80b3435422590cc802b00545318059013e066c646409f94c6325a02cc0150322063c68a4055806e15f42bd8cc2802b298c02a80f9078a2fac05e801500b20c2c620854d19ba321c62a8ce1093e338c0c68c392f2e03749dc809f1441157e24993928a9b153402c80151a065fa4941454d80b2340c00a930c861719fc3458bed0995005600a805997d602fc05e8cdf0166309c5318c93052617dc30094911a9d005602c8beb017a02cc20e854d002a306cbf3814b0cfe1a2c0db8bf0802b2fac05980b100b2153400a841d2f750056185855f002a0a4c610819318510056681841d08ea193c00a8bee8abf0c2c68183452f6a317c2af8bf917df30b4612859d1831157ebda868d0aee00ecb9e855f195a32f4476834f1219157e346973d007200ec666945f19f60c6446a430b9a06107434685770af20c2c2af834517de2fe401d803913865cf448788f328be2fee07c83c50b025e74a2c831918a12fe60238d03083a19fc33b92190dd2193c9d94bf1899e13ba5f7c34501f215dc2bc8c13185a306460e831912222c0448785812432095c60b430b81f215dc2bc8293257230b401d830a8abf107423a864f002a30ba185c9c30b02305a00ac14b04ba17bc023949724b25e3c1b4830b0029153620e805917d602f453180b1190e11d43278c9c80b32fac53180590a9a15742a78c968a9b02fc5318c930abe354a02ccbeb017e298c33f868b00b2132c26497e70a9a324a02ccbeb14c62fc45f78bf900b2313c2ab8c6297f332542ab8d5680b314b405e80b314c6015402c80f90aee15e45fc8c15190e32446818293076a127c64283e716ce2edc3f483cd102a13725fcc5610aae358a5f7cbeb017e298c5f74bf197d602fc5318c4117df079c6494bed882251b25f5cc0914c62fcc0c98bfe94c7016407c80bb016a2fe4615948717d6340c1498c0d17ee5f9c60183b50b3a4adc5f794f517e2038c5318bed07ce4f24a384bedafce300c24d849f1816301c2a1841d27d5298e61580bb256e2fbc02c9487016a2fac5fc829317ee340c60697e718061674a4280f9076a011c058868d0af219dc5f694d7093e301c20e92592f1e2fec184834517ea0b7c18c8a62a9eb070c60554d7a9ea2172a42c0f90aee15e401d89c30b022fd295bcc2b017602d45f581c9181530ae615936b290930ae6158bf91a0619fc33b930d2fd21b9a615c0b5256e5f9c61280f917f2340c616857d0aee559460b8581006e02c42bc841d1856304c95c8c190b3a271c92c8345183a0c645804c2b816a4adca6b8c2aa967016402b882d0b7d4ae602597b524b20d12656c0f9078a32b42ce979ca56f023405891a29a07107c95c4cd9a56e043a5fcc0c10d161a346818bf9008e023401b91ed19b204346718185032e03da66ccc5519c6066ca5981c719b15e8e16e85770afa0b7c10e8caeaf3f037c8db578987fa48aabacc40124555d062bb857d1976559442a517ba2f6526aa90d5210e815cde662919728dd5bb606f8746acd318b415d549f8aee15e4a4f551d80120892a50c2612461527e67985dca50317dc30085790afa094c11b91a1065a035c9404c77809231daa49c3a719ed2fe606080bb17f1318609c812b18c1331602280431989523609b8cf6a91749d4a5b548581865282a3fc2dd237d46ae13091aaa8d30c04a3453758c020a92986c67f0cee1bb2983c1292dd94ae62bb85790c9a26f28cbc3332f7903e6bc480f899d335ac6748d529a6f45ec42e454d8a9a354a699c04901da1eea698d389014134be08887791a5b207c2704d25817649c2683c67f0d1633c6024804d0995336e07181109987011c9864c8f8c9e4f0263bc0e523d9))))) (q (q (q (ReplayFast.packedGroup 6 0x23a64728f9307423e02472c3a72de9238620283ce91b700cc9a545a7867e169a46cc12f022113e63e692451052223c27c85e10e01235600b807f24b2097c37448d1802e035c8c492590dd1232e0c5817f039d231e31595ab287a5682460c61f0ba64e622d5c017009234e21f9c4b70b5600a41f948bb862e526a456c697224a5652454c035087a100c96448a5830e416243ed3f5041245d443e47ff8d3a4c8a353c2091fe519d6b7191c92265016602c8e248bbb10bc8e991328b431a8439292a4879349cc0f04303871201c631086a10e461c4a037c6272ed101b634b95fe80d70afc661403ba3b25a7201cc3cd0ce900de44c883f0c61005e01b8017189a1ffc01c869b0d2e30ac01d8c2d18a20b2c93d973d007b0d34451403b802e3134b4a8c2a807300dc454801705962294036803900765a5445b893a8077005c62686a50792244c3919744807300e401b88a9002e0b2c45286a700da3134035806f00e218b415788c10576177461583c92bbe243a01cc0371152005c16588a500da31340358039007600f403788ad057622ec15785a1118230ac1e490310606408c3708581205d23064528017007200ec451834d1f4122ee00b88ad0b36313445d9695122522ee165893b115a24da45bc7232e9522b634186a50e4618842e58c5f17c122960368017189a229448b48a9806e01b400b86a52cae0f247e2838b114b5a544a048a3872a0abc92e91288793005c626838b122d01b600b8c4d22ae220c03680fd2296586c47d406d80da005c626890701fb1accb96406da2ae220c90d91330ffd00de00b8c4d0ffe22941ca803711a21a5cab6922700da5cd445b406d802e3134452803711a21ffc34b962b2c3622a201bc017189a22943ff86f90d4e230401b80fd1196182c89488990fee57dc4564037802e31444548c4d114a23543ff86a711821a6cb5b40178ffe005c2b7869b006e01b41e488a311a222ec45286b3057e147445b958b112a44a245dc037114601ac03788bb0576236c454839305821c7c44a914f06da099446c9617118d236601b88db11520e4c38f8895002e0f24468806d0ffe1a6c2b786af11b1236e01b83c92c46234245dc0370792234403687ff002e1a6c2b788bb1972225446386af11b24cfc45448d991460b04ac588d58a3a22da1e5d05109090f2600b8037112222243dc888322620f24035806f057644a445292370e3e231c1c988d911510f2631688a3117622941ca895126b60884866406d806e1ffc00b806d007200f403783c9079622b445183cd2ea2482c74c888305be44c48368369117732e491b88c68797005c01b83c9079622ec45188cb0b724ebc4638883275244c489488a487970f2c3ff48bb8ffe16dc1e5c67d11590f2601b88a30796005c3ff88bb11aa245c9d485b70792226438f839320a225021e4c8010791235635d862b0ffe1acc1ca871b1132225c40087b912a208842d8970312d122ee45d85b7079600dc07e87ff002e01ac03782bb11aa236445483930e3e5ca445648d5806e1ffc036806f06d222941a790770dbe41f245dc6a107961aec01b80fd002e1ffc036806b007a01bc03893a906d23a8439284751196229445688bb069e0f34230906a879700dc463803701fa00dc00b87ff246e226440088cb0b72221c45643c9910e25a207ec8d101f7188460d4037802e1ffc30b80370412235446d830f0d7e32e407d80fd13ae48dc44c8801264225a207eccb904121ffc8ac9751110644c491b896081f71ffc0368039007600f403886f30d421c8c3108c1b1fca39cc65b8ffb07960f2424980fd01f63fcc29d84ef093612c425a91ad1fce3b3415e94f7281a21f246dc017006e235410487ff0d3615bc036806f06d2236c47f87ff007600f41e697511fca1c8c48b48db8ffe00e401d803d11b5235601b801704121684035806f0576235246dc6b3069e19c4736848f1f8d235610487ff0d362354489839526e6463c89887ae91ab1ffc46a934913ba236c4e992372ec2588c49d48dba75216dc997883b22ea45b449d88d984e60e649ee48d584121ffc34d888b1112220c40087b122624cbc9b985b721a916863ff806b007200ec01e806f0c5a0abc15d8fc31f723edc73584931f7e3ef4266c70d0aa21caa01bc01700d601bc01b88f9099a0aec47a82af11b623d43ff806b007a01c41e690410e4a23a423b84612075133601b88f90ffe1c8c31096f90b42133444a91f711b621fc28e88e48b4300dc47c86a10e46188438988d52d2a236201bc0170c2e1ffc34d9157110644c401b88f5099a23542cbc6b3072a4c62266ccb9246e23ca01bc7ff0d36455c4419131111620fca059419225223cc2db93a911a9005e3ff803b007a005c47686a70e061a8c2cb88f911ea16dc45186972831005e00b88c10ffe1a7c01d803d0d4e1a8c2cb85990b8e182446388d10d5e4ba200bc03b007a005c01b88612262133435386a30b2e171c91b89d6899b005c4e6803710c6453c8b68933099a31544d044cd806e218c8fb87ff08fa45844ad4037802e13344ad8017099a27342d086a10ffe01b4035806f00e2187401b872318361c4c1c4851d12662e84458c47d107b5d248b045a18c1218844ad803780d600dc01e806f05762724157863508c226c43929041087a369a266c03b007a1a9c351859724f616dc8f740178076) (ReplayFast.packedGroup 6 0x20fcb3948c5918a4a5c28e8a0b072611b485b4d2793f2349c52783951186463a693cd27149a39b4a168a0a9cdb349c1818a4c9a4f27e46938a4f0d660e5438d88950e724ebc4f39141141658bc1be8a3b02a239b45135141a84e4502693d44f13f21acc1ca871b112e226450c860f14320e543928d27118a5164505922914765bac132958ca8b30e543928d272dba289c16186b313ce4b9cae18a3aa89f27e435983950e36227439e8895229e225c3dc8a43289e282ca2c89e7117e4fac1a79339239e0eac137812b270e4c8c5135459944e282ca2c8a4f0d660e541c58a192c9628ec28e908aa8b31accb878a26a89f27e435983950e36225439c944f149e5c54513544f918a289c94b8a3b2c9628623dbc47d0f6d50be23f84a89e371a941af86e89187225439c932b144d22fe358871d113a1cf444a914f11320b0478d89d326f60db452785e9285a2934a2783ad07560d6415988bf118650baa27c83f117e230c0ee81df08b618d4a17c83f0ffa116cb6882b1089e113420097cca85b46a451d9749144e21fc50c52b988664ae23e2c5350f8a1c02a13c697144d43e687c826c80e701cc1b4542585920d7c18448f3858223ca8dac3cd236a4c8221cc269055e0e4c8a5930726fe218421c5411872a1acc1618c4d26f6220c380540f8d3e0b04bab540d84b60984184540983aa07640f18124a80b0b0466153eb87261c6c8a88f1aa7bb0bdc10b53b984fe52529d9c12f07fe127c27053998c1e20fc21c88529a5f04bc6975371817e538a6b4c3951ad244a23abd4e5087a1d5a9b7c0e302a94d2e39292c6a5c715dc3518690a5bb4b7499a497b92f64b8c43b4cd985920c12006c23d001a1d740558007001233629a0c14729cd49d605992752fe54c8e3599335105211f427985e50e425c1444a531b8d76171c35186e8a62f104497b48d18d42172c60894250b6a2f84373841d029a23421b7c66f06dd4c5626884a29d431aec2e58c1119724c04750530784d20abcb2f82848213042418440938126468a980c25f04a220823d9c41f08ed1cd602187351c491cfe34e82090e7e1eccbcc83a52ca61eba97ec61f0ba61952978c5d30ca12b0e35e84e515851f1e1c987c70e354b861ca9640a5b7147c07d52c9855e00bc019828083d70e54b7341e983d207ac03f481187ca2042940c0eb2b3d0c6e925847b2c1a0c6c2544843908644aa69ac0e302a5208e05e823d104634d200bc01725013f6e00b8fda98ef005c63b4849802e2122960c0172959498e00b926282cb005c0b25235802e48d249cc01712714ae600b960ea56f005caaf52ab802e54428bbc01722ed4a9600b9314a533005c97e5297802e58b294ac017285d4a4600b95b6a50f005cae2527b802e503a939c0172ced498600b931aa4b3005caf042cf802e0b3a923c0172af90e6e00b839aa45f005cace5229802e50b2913c0172b4d486600b9228a3e7005cabd42cd802e0b328f6c0172afd479600b9286a3b3005c93051d3802e54d28e4c01724b109e600b827882df005c0b75189802e46228d0c0172949142e00b850aa33b005c8f9518d802e4b028adc017262d0dee00b837aa24b005c94a5123802e4a5a053c017014d435600b9298a19f005c9484e9d802e3a727e5c0171f95433600b9218909f005c4275077802e448a835c017245d40de00b91ec90f3005c43c502f802e4682812c017233900b600b802c80ff005c03f4d89887a3622703d0271c0e4092811cdb704fe3f5a423d1d5108e5b9a438c56f0d3a0afc4384ffb8bc65c9437e4ff3890e12041fb4fc7ae4a5a727e2c6b10e3245945834fbf83ea5594989861f2acd3ede00b841d248d119630784648c7b011431e4fa1af6e03e27cbc6152be909f62f1827c92b701144ad490faac2243a7c8c4572821153601f854c9dfb107ca4f4ecd8c264b6a74cc3972e9939ce294973082e305c4a514e6d8d2e463207fc12901fd169e12a85a687e7104c1f94e258476545a69cc6a52601059e3528166860f1a9418343058d4a0c1266ec6972d351d2e357874a999b187caad4c8f82c6576262fc611281131467c89036989b0e54ac04c2d8e5255ba615c41f2a85306e00b842104be486207fc0dd01fd22a621e953b0ea2028c000800b1151305e1dd94f0982716a494d4b3b811e56ea31ec0c32f11024606895bb29920aec048863c93bb10f447c49d79f160e8c83149d38e72453c160915b27592736358973e93931a848f247178d421c5a360c6c10b69270e0318019234526c61e690d2934319cc33c84ca9337365c7cd843d1f2d262e00e8067042e23024c2c623274d260677e844b1e0125ee43f9405110d25a600b8629232a1aeca1e91a70d4a2cea184c6a50611258623f96408ac7005c2b1495b8802236a4a0c0430e6a089a49dc02f2a4124de05a979e926702d4a454921805e02fc3a1491784b20beca1393cc9227100c01a80c3026e1d02487c147083213bc368950905fe120c1ec490d86c24dba483c6bf0dd9240e3628123099523fe00b86810dce54b413092f091f7107464748f98176538a47ac4030816433a1b9c031005e35da173c83f0ffa115c970428784d20b04104869d0c2e222c444888310021e943d8917522560a0c143979905ce0dcc203824902665bb2479c69d04d2304c4cd83a12cfd23b635f84e52682048c2939635182d)) (q (ReplayFast.packedGroup 6 0x1ba407582fe86731484b0341fd86720b6c0fe82a2ac2f019c46a4dcf9b4e373c3178dc4ac0f581c880560f8d4258361c59280ac0f41643179114ac031a849c2c0cf138623527f4c2af270935f60218d7d1b4e41048108f31047e53e2740cfe91d023a7aaffc0cb11a957ee0678092abef174403f4fad9f5a3dea178c2f125ad3b5e76b9056811f023c8d155f58a021482462c8c5071957868ca948b06113bee0208efa8d57039435555df94d2118453850c982c614826f1c0411bc542de47a90c92a01417e20c92ec81db050c076501da16e0e8c8384ed7874e3b5a628cf9b18a240748384f9ba0be3e6a813c25f1afd3e0e8138f82abb3116c22b8b74abaf104c1fa4fdd84be5622505ca0b1fb9571622d8afea193101c20090c89b7730a46dd5067ac0e18d280ed01d0c5e419a13dc27b18513a0616f90709cf33a0473c55c38c1a1844b5f55b782625bb2ad2d37704ae4b5c3484d7d806200d40178d7ca73b085c9ce95a4a6eb0ca49ba86909b2b094c194948a9ae735cc6ca50eba1d60fec86b4de3808a378aad5c45713dd569e316845b2cc1419e1d283a720cd35ce0608d729b2b35cc06280bd1b2935e60188033005e35e219cc1fb06720b6a641d473190622fa7fbc243162d3f267e48245049a3fda6a3c57b1a8d53fe06180410256544ca7f505f9eee18bc7d34ddb8082376a813d02720bd23d606181e10f0e1e24343863d11e93b460208ed09be303046f8557daafa37c2740c3a7074a3a02abec0c52af944b61578c28843b44b410e95a58afa1a42813c3a7204d3b4602280431da1376e021803f1bb53f267e4824720f556763c7820e9bb301046ec55958096094403f4ed59daa10f476c53638bea09c49894dd9807e37627d9c24704823eca83ad075074642ea7ccc0c326c535fe0238d7e9f033cc46d389dd2081004e00991a29ee7116c93a4f6d9f023e647b68f1f1f3e04cca7c4df386320d6a6c8c6a506ca1bb26b9cd730176030c6d14d739b2202fc7b94d6f9ae637cc05f80b91add37ce6ca80b31be535ce05d80c3016a35ca73cce791ced3c6e35f8f1a9cf30e8c73c5363816a38ba6f8d3631be23822ac7c25704ba0c22aafc4172abd562e18b95e6ab0340847bd83a3207124de7078f7b1cfe24dc798555f81a2557aabfc45708b6285a2dac62b0b6955860989560aafb02dc6f946258c4a024aabdc04d081e01fa730c52f1cc143fe87f852f2211378e01f8de2aadf09fc74a411381ba044aab0c13502523afa726c12b02723932aafc0132541556e022975881db03b409249138eca244a8bcc6a322f10f3e09893952dda1da400287e3079d550e80f8750aa7718b439545f98b3a0c6448845f18bf217c4379872b0dbe1952a7cc40329f154d620984eea0ff02fc343875108aa028a17ac6a505ea1a427b6c04500863db280fc24d2bf53b5e80f90730c5e41fa708c47d25b9377601594368eaf37742258ed6801f1d142498007001e1d5a6d4cda918523842a96d1011b9610f487255219c1e112c8234dc19aea112c6e05517848a09247e148a9880622a2811d023206154466149146a9ef1114614844ea9eb105c23b54eb8c3209a490487010cca56e444552b388fe4accb78520589ca4812a73d1290d6621c444a46318c1e20fc3fb843f2d9a18c2361c6a50af21b0c9fc48d18d7623422b1c14901aa158aa5ec26910e552b6352965c9093011c4244f6781c610246974d939b2609fc7b354a581a2528e20b846ea8ef14bca3b549f81ae1934a5e53698b1e469a990c14b09dd27361608699139916661c992fa83f315dc2cc9601004e07e49b44973841248fc4b99320a92f14040e7542d804650b2a45c1fb046d521e1e686daa90b17bc38854798c3a44aaa36c6b30d5e1ac457554598a56074aa27c52f1ea9509e16094269cc310242714d7f819601fa6bbce611afe030c6bb4e61817e02ec73041d9a86207640e980c900fd50b601082daa84f0afc55f53c58d5e4b9a988c2bf0d664c42999c3e325bd4a5e025825500fd48a684a9629213d4786268961ea28345c438f512d83f20872895c2c110f9210eb7183cd10853d7e9e2910494cb29d41cb8a648db71ffc36d912a9d2b160445f4e6d8526403a6d8cd2726662d12693c45708b62c4a67dcf311eaa18bc7af4a4f84fe36c2521c6bd1485293671797f31b89290eb1a86e6947717d42f6958e94670884190c6b30641289e160967f27ea16dc3e587c90dde20043d8834d19f5221e2a796e08b071a741608615110e0f3441d858322ea17a41b64a19805200ac16d4a0b9d2a0b7c83349f98b02101c9b049e7956e0afc53448ed94de0afc55e45e18bc24782461c89b0e7644b245fc8c314160e7445f48c391da290c4618a27117e0e3c50c92af14765b247e28a3291db230c51388bf071e1c9450c85132dba28ec4f3847d08520b0434f91f92c7e28cc35988ed13f1230e4618a4e94971a64b1548c5a756469ca1248bf917e293c46288c3141523168288d2691870e4c461871e917f23141c4838b1416279c45f82c10726349c513869f2eae1c944768a32917f23141c589e70712282c1608393117e28ec38f9749112a453c513836d08fa17a427948bf918a0e2450583930716279c52188bf2d9228ca462ca19144e349c03885a1149a290c3078461118a28ecb25887f0cca1abc41396eb1496) (q (ReplayFast.packedGroup 6 0x5640fd84b30dbe1a8435e84e707160e2437982f3096e12b49478291052e0e7c6a384b885e705640fd86f30d7a583c259870d0e1635940af96c905e6075c267828d090610da179c15903f612cc36f940711ca0e241c586f30d7a583c386870b0dc635940c186a109ce12bc09181bd2b4a0bcc8ed8dbf1417349cad383932d9a282a6dfcdbf203a266a6dfcdc31c5654649c497f29acb1bcc0ea8c1d833e0a5cafd44b38c5a05640fd86bd0d42139c88c84b3164b011caff44b38c5a05640fd84e70d7a1a8438791192c021bccb07838911ca126c59284ab096a46b425986251a4e061c0e283931f5236fc7108e511ee52c96316815903f6139c35e86a10e1e4464b0086f32c1e30740c391128e1f4464069961716491896b64838b07121bcc6e4819f073e1c3c3124c1dad920e2c1c486f303aa2acc0cf915d095e1c3c34886259a8e0a34a168436897316c460e41fb91ca056431681fb008e032c14a872b0972440486183931b62058490991192b1219ec341807d11a912e6316872b02b2064c0c385210a5212e20fdc8e502b218b439581fb220238f43128d651b96060c0c78dc89acb5fcc3ad925b08ae5462312c62d0e56359414b839d1a4e373c6e580cf2ace21341c6862504be5354af14dcf98525fcc3ad925b087254620fdc193030e14846e481fb090214a469b839d1b5b259495c838c8973074c25c814309ce23546bec67b0d4a4c3a69bc4810a212936306916291cb18b40ac841d27810a3614682970c0d0bf6024811f038e433a0acc15903260bf2259cea3149a34dc782437387fa535a17ec159033605640c384b305fa1b9436f88e506e6071cb7a437382b212cc0cc88e506e612dc02482fd0dca1b7c27484210c5a595c06c929700fe08e42eb94011eda39a2472c4b305fa1b9436f8d7d038e23946be82fd0dca1b7c25981c72c6535f62598159033212d402482fd0dca1b7c27484210c5a595c06c929700fe175ca008dad1b9e35f48254e53876a0fec1f344b382b2061c2594d9b8eb25fca6c1ced51b0523a642e811101c6394a259c1590336066417e86e50dbe18b424d846d0966420425884571ae612cc6cd88e9039a51246d6c2af1b5923a64748e791dba369c8608f30896737147828f9f209e12cc7aa4d9b9cd2366c78f907b1d850bf60ac819305f9373e09881371ced0bf6316846d1f360bf425a911699f716f41e842fd82b2061c7cd94fd02b20bf40cd8dce8967038ca38877124b60abca4a42fd9f5a126c67d82fd1e2204ac07181110ee2496c259949485fb3c440958d2501c60bf408850c19a4a217417ec46105f941ee42e925f29c541c60719470a08759d49394f9b82b21c34a9d4f0b810a4e1a454c0bf11513bee29492a49cc304e473048d18c42234221cc60f087125a602589689db71834b684ed784764e2a089c129022539360988e4c9d8b08ecaa24e8184b24f7247dc55b11f538ee02392c09c3f0504bc04e0b80f65bea6ddc03125fd31461cf9218927702ec49d475f8dea4962383cec51b0d12ce157904e86731abcb25415982b21b8c37296070c5a3b6c316841d28aa0564371875e83f712cc25c81d082b305640c781fb2c610bce6a383d883f707ec0ac818f0dbe3b5c36f84b103f605640c7936b1f36410c1d3907b0c5e41c20fdc62d21d605666dd8d6318a205643838dbb29fa0ce40fd91130d7a12ac6b282f29b771c1ca9d49c9808a3bea383c6bd0e0e07ec6d489c88e0f1c1c0fd86df29fa1af4a3d86f32c1936a633b948493931bccb0742f38db24f94179928083f727240fd8c51033e06d4b7649c983f61d7e71e9059225a372a2f8c6a30bae1ba217ed25f11f1098e7408e3a83f743040fd81b70c5a54dc36f8f0a83f7430431695370be21b7c36a8c510ebe012409184b9095e047c86786910e565bc438589c909ce0bf416d92b703f6098a3afd0c12e1e18b4a9b86df093636a422b8e0b0c5e1d7a6d4d049055e36ec1d08da89b7736ec70f570fa1821b7c316953703723c2aa9bc41d2a6d4306628819e9e1743f482b862f222138ee74f93531dfd37260e784b503a931460bc8c508ebf37247858e3b1d4e41ec860875f117531466289630ae0717b42fa82a2a89354848274dada8920e9c6148dacab0323a4ac05633ac6640e276dc0cd2f0931460bc94fd0dbe31440e28ed79dae3e6a628d4fd0dbe314273ecd8104fe3ada705cda51db6382c73e951924be21723afc7750ebe5fcab7ac8e91ef54dbe045936eade30e2c39556eda0fa4164b75c3a12185445e882911720b5410e8218e0b089641228f3c71b23ce18ca1a1d43d25ae0d0ab6ac393072a2ada741c1311d0556ae3168db12bb2569c39f94d12b555b363168db12bb2569c2dc957508ae286ab5fcb13142e2dd44798a7ea7db4fb431a56b78c16184445f565f883a597ab4dc42109dd5a0e3508712acef06140e8565f819a11c2b2ec42f17a547a630691e92d39595e2a7846c9ca304c40958e509abb1e0c6ae838cac6b053427750eb883a515285bc0b5017635d2245c8f52a0242dc87543bb8776122a6aec36b1ab955f6abe905cac670e8c8104d7d9afa400a7b6cf6d1b3558be33b868d0d164352788cf111dba18bc782557da00616748234df19be255f239ac1f10e69003605b800ca0d30c7418c90689dc33bd476983151dc158b611f900cac3f) (ReplayFast.packedGroup 6 0x1af427386a10e460e2c3108ea109a2349c6df48d585722352435c7c505ca13a42738c4310d6250463fc2b714170ae403f4941926a25dc472898e90d7139c27482e50f8a310c1c682b7057201fc024893507262504a0888e510d624224a0c9af255e25b23e2c7c5013225041c58c1892831f14b6489410f8a0e2c4fdc3930132282c5508c05147d25063e28099167a0e2c4fd47c58d7a02643e28ba9164e261c4728b950a52165a3e2cc430f89165e240859707191f1604c87c512822f523e2c099128217c45a94597a57234da259c61908aa1f12172c5970d7a12cc37b82e5090214a40ba92112a72467463f42e58966373c1c482e48bc31c042f086fe85cb41441728b9f2ab22b6c35992e9070a117634c8a8c85cb41441728b9708b32b64359920914450b9682884d119362b8c1c28395266a1cec89488970f721ec43598e69193647ec298866f1526117422c834f29a24dcc99c8ff705c9373e25983891b9d39a635992e09b9f12cc8288dcf1cd21a5c64d8b6d15e21acc1ca8619263139a657f8bc916f61acc1ca964e9b9f12cc82884d11b961a5c64d92d3142a2b3435992089b97372c5b98af9228a45948944dcb903244fc3598ad49a774cac4419131246e44a457a4c11993644fc35986af161114e62e99268896714e4b6484b28e7f1abc96292368967165c29c86210e463044259873f16422e3c5cd83930d5e556439088992c322f161348a248e7f1af427384d10c421c8c60883f18e460e2c1f88bc507264cd439d91450a6629e4508873f16b52f162428d3b161912ce2cb853909ce13445e286210e46304435e87230d420e2c1f88dcb072612cc54d8bc3147251e45b644b388fa44ccb208827104a199435784b32d1229126e5cb3714e22c4c417869f11252f162cb85390c421c8c60886bd09ce13445e28dbf8e460e2c1f88dbf07261c7c44d873b228a14cc53e8a150e7e2dba6dfc485162234eeb5592368a7314e46218d3b173e2e3c6d6d559240134ee69d8c9b1acb2c7c1c98d518f8e1c7c32e86692d22225269dc4d116520e4c99a873b228a2d8229ccc430a712f1669385cb1a7520beb138b128a73165c29c882f17922cdc34b962b15e21f1c3578cb9178920be8998c9b2e922d1a29cc4d1105e14e422a8b731622216634b932b07262162417d1331032326cba48b1a8a7314e42988b3f105e351e1c991310e3d34ee693941b0c4e5b12693d133227e5d24357848499eb0d9403f4c9ba3f647fc37f4c7fab924f9436a85cc98f314a4a9c927a8e97048c435459781321d2c1c483850e56165c0b586bd2cce14a40c99539233a420436e95c88e9702643a596c9181b0e2c04c8c1907163032633c8c727d11d2e3a58c4389021af40b185291b5a47aa3a5c9410e95307604c8c0d18332c9c515915f1521303604c8c0d168a291c8af8aa8981b02645058b3d147e457c5504c05a2aa45b25bbc89d0e3d282e2f889fb88fa29d434f9133227e4c4441486af158a4cd45288123071e30622cbd05113f6282c5158a9115c2186c34c8596941741449958883243644c4899912915ed27ee5d48bd5156a2c2c4dec395264525063eb8b27172a239621786672e9213ca3ebc8e50fae0e4c59e48e58d2e1f5c59e932b10b33fec42c486b873e4fba3ebc47d283a4caa3a5cba916a62f542f8c47d2e9245f22d7c2c30582297201ccb11140e2ce401c8a6e8a73448499543f18c061a8c30f83f1297e17c225cc617225512ce53f8b7516da2ddc160856f27890a1e44582872e9d12b6134874a87e32304351870305e24bba179cb211412098e30d806c83f72d4c1cb8b0a82b32d145548a472cfe2f6204cc09903f61b8c27381590c5a098c99e911907160e2447280f92f1e17dc30085790af60fc417980cf26d60654aca82a9071e12b46a88cc719ea32bcbe18c432f4616049e144ad8aee15e4ad396cd28bd0bce04c857b0af2139c1f8826303f61b8c0ac862d267a0e2c1c488e501f20f14bc7857705560bcc0c5817f237e567c1a280db2f6a12b4aec95ab28e512b642a80f9006a31e469d8cc7180a32bcbe18085076a07c44a0443781f20f14a448c9b1aa2303463f950d18cd0bce04c84e704c607ec38686e302b20e2c1c4978f09a20bcc21b84b503860d140e297d2886f19fc34589651fb50bce316933d223219fc2fb868b0c0215dc2bd819f01a65654a4884b9035e12b20fdc15901322394bc781fa84c7056404c978f11ca18b439581fb9aa603e41e285770af218b427389bd2f5e576204cc62d02b207ec25986e30dbe1c2c37986bd2c1e139c1c583890556134413182952b320a4c14c91db0b5e4a2404c81db036e475c179409983f6098c25986f30e1a1af4b0780990386570204cc1fb02b2098c259870b0de60a64b6484e70dbe0a4c2d7928901320a5435e86a107160e248eb84370906351a131c62d02b207ec25986e322321b7c37986bd2c1e139c1c583890556134413181db01a605e4aaa959523b616bc25684b503720d0417944ad8b5e5adc0ed82ab22ba0bcc1c784ad1a4e569caec97d129a255d44fd44ad8fae18d2179ca0b2d6e18d4430886b10da44c439d873d075a14e41c98297a2522afa131c15903f612cc37186df0e161c3437986bd2c1e1a841c5838911ca126c14b84ab096a12c4ad2940723b60bcc0e28a0b04c50bce60e8dc8852f)))) (q (q (ReplayFast.packedGroup 6 0x22c6ba4de7808200fc6f350358be617ec32a502b811a08bc01650298d7e3dca7c7c12f026a392a385c70b0c8a1caa7bad0651eea3e3c1d390348e2f1c5c395501d8bea17f432a4ffb81be548caf24ff7ab76008caa94fef9526134c54c4fd18dea13fc14786069f6b5d9481840e9abb603a4a194fad8c9e1caa476c0df2a465e6a2d7c5af11d93e9e50b8457148d3e6e37786eb0d4650027cac6132c493b7e86d910d0b023fba75dc12f02763aea718c13702563b7a527cfd1149e40a26facdf51c613e1e8858f0d093e43c27c1c0e3299537d6715852f1be93dde36986c70d2100de01b871e9b2f1cec5834d3b9a76365a043c089010e214a7b9c6a527f13d2687f8fa69e23418480583191dcd3afe57784d315c5023e068808e9c4704b475f4dbfa8da1c72547c6970d2a1a645474c0d8c521d7a26bc61b14210e0611882a282b334546068dbf02b2135c03887170c1217d4b9d8e23237a1bcc78882af02c245fc1c081a1071e1a0c34782d105b20bfcaf985b723ce1ac43598ae69e232f1c5bc8bd9173a4d14a4c44d7a37a01c47118f1104d2135c0a88f49034602749834f49978e2de45ec971d17393c4659b8b2d162620bc5904e23947228c45128a17105f1ac4b2544d78726455492a447388e613ea0acd2991b7e30340ac81630e2e17cc28a91bd0a2e533c340868f00e252d40d0809d26d611b47b68f11165a2c846d8882f21a2388c7ca8f4909ae24ca7b6c35f264a469c9464f118d56073c1c78f11260e5a5457e4f119462289445f89f71b9f1c7c23d86b10ade1a6c16192c482b330348de8dbf00e21c5c2f981630a2e52d40d084891b9e4dac8df810b039e44640a2838f27e23e0c2db96bf08ae056276ac6a12661373e95094550042373a6dfcdbf18192e2e510843917153b0e16092f29b7f01c46df4ea182c6145a5a7c461169d36fe2368dbe8f675e4c3d94e7785920d7c99286bf2d09373e03b807b0216029a606cc0d0e5642a2665c60d26f130366069299199639dc6658f87214e3a846e78bb49d430e4c84581cb229a3ba4a0890a92986030c060909b0c9e40aa73cc61b26f139de59686b1168e282430d8b210d2e4ba26e7ca4907265b9c44c8895229e19b4b448b7a99eb0d9c67a4ccb999636fe8508f870a5e426a665cc0d1b7e332a6e5c6790d021b9a6dfcdbf181934de69b8fa49997058c0d181a12992034428b86790d02332c37385d92355372603d96d69b7f1bd40b18c67034536a6a5b8da5a8464dba633c63918cd35160198d43807e27e612389f89a7714bc6e14d37a1fa14bc8834cdd849648aa665d28b0c9a1bba633c64301a2024a621d1fb283d30be35f8346983b134c7194c19ae3e35b2608c6bf24ad303629590a6964b0e4cb204adf88aa2c6a4bcc63912f1282e1258243047a3ed24fdc393168926d6a6489798c86181a435c401080e432a3ebc6292d1e194a2cbc5971eee02f46cb4597818202ec6d243db883a4bda179c0f9080e0fec6a142e58d8a46c204cc6bd05ca1a2c04c89650a520bcc1c4838b07b603ec60e43db85ca026417980470e1a018c02688871a8a30bc2258d5281330bcc17280990a3a48d204cc09905e60b942cb838b071203ec60c80f90aee1f5c17284e707b6165c1798da901320e2c36f838901f6306434586bd0aee1a1433b821d1ac25e2c4fd8b4a8faf2f641e68b788b2f066c0c382f30e1a064c0cc82e50bee17bc33b84e90d7a139c3eb886b164a49ac2cb486b8d161a3434286771b920bf486a47d785e60e2460645f992f226d41e6895887e303e401a801518c601043eb42f385ca17fc17983f08b2f2c94424865687e30b942bc849b07e212d425885970dbe1b8c290886b0096529c6658c631a7e35842fc8cf890d751bc00a80f9006a3f6c6318d3f1ac233e463e83fb049a1f5e096870f81c64aa2312d237248212122cbc2e50a42358a1f8c2e50a42357a179c5291a6d0b9617996c905c90bce17285292a721af43e2859685cb0bcc1c482f305ca0fc41c290510556189454d94d115e1189664d86248d831acc1ca82bf19b9189617282f307e20e1482882ab15fe534455544ab88fa39a2179c70f05e61c8c35e86c109561a8437982e501f6066cb0784e909ce2c943488193030e1892179c3f10fae1b04258870f00de0fc417946c18e1e1b0407d818705ca064c27486bd09ce1a843918b2518860742360c3f10d821f5eaac8b21173e0e4ca5e8a248d830b9438783f10fae18ec17984e90d7a139c98086c114150bce179839310d62356b92932a8faf0b9438787d7222521ae5e4847d2efa2f723ebc193030e5ad427486bd09ce0e3435288d485e72cdc1798b468e1f02641f88b9d168a0b94155870f07162aa4523839304d245b43e592450f4a227491f920d18ce2f62387c7d717bd0fc6387838907e11c3e1f8886b0e1e05ac24086f70d7a139c29492112a7246742f985fb2b924f9436a973292830e8c861486b8e1e0fc417284e709d221ac0699595108241440ed84d112824be491b912915bd25066088d3b1b9521ae1f8816109ce13a4172870f073a372415b8d7e8e1f0fc41c4870e8f8b0e7463c470f85ca1cac1f8839d09d21af42738161242619ec3878b251b910fc643596c90f8a21ac4a086bd09ce1a84391862109a20e2c75083f09a4f10a4baf4c43809223524a0c7c510d6) (ReplayFast.packedGroup 6 0xbe40cc91bf24ba4e2c149829111954e2e630801510aa4ca6629938898c33184994538981f200d4a808c96a4bb0be48df801502fe520c6a480f9006a0f142bb85790afa320c1c68c61268e5dbca208239276931ee0ca8008827704eca468c9480134de43948009261a516c7ed852d18f62fd4004930d2f1a35246639379188a1c9492e97cb17ee010c9c48d4901f200d4a804bf59a9203e464a8c9317ea30ca612c045007e30929c4c23f0476329292ec68d261a5e34184838d267e067a603d507180e325263dd3790e52002498687250cfe19dc426819b0aca31ecbe5925c9a9303e420184051a9149762fb86011c4b4c8c1504c9fa6d60a8a63dc68d0aee31ec61b91a706120e3261bc67f0d1a4a32004cc4501f20f149bc852d0af215f41a686e1291230dc712819f198e327ca20938905565e3c0049129072a49729c4c5f70c024a147ed5265870a0594033806506d1327e18794a90012012c7ed43778cfe1a340b28377193d389661b856526f21ca433f85f70c0215e42be8677109a3894a2096c7054138969bc872506be35de1c68c7b8c02561a61bc0f9078a4de43709489188a1c942968035030e066c63d978f198e332442a8bf7008635dc61b8c95267a49926bbccc901f20f143709489198e5e3c622830f0011332633f868500960a4c8cb962e801303e41e2948910aa00245fb4c45988a5272663c0f914c635dc64a8c9317eb003c5f94009808603e401a87410e86496c3cd82251c4a002465794e517e931ee0cd80f9078a522401a85790afa35cc9e0944119762fdc0218c37192a30cc99e938a986f15e42be944117ee010c07c803527112fde07c8bf71992331c0078c36980f03e401a87412a0e496c6a48c7b13ba301a9e0c35f267e0e329dacc532a014e7e07c8d571a9a311c0078c08a71704d49325389988a54029bcc56d033215b4296934583364d129a6c403001d4d1607c8d5b080a03e46ad8d531896003c607533d81f20f14a334c15816e3052644c70d0a410fc600a80f90af215ec6ab8c7d196633e46318405048a0d24071877507e2532c24d94ef1a7d04ee09d81391911334e6518cd2a65332540978c4e98a7010c0208c52996b32ec12582432f7a52a465a4ca1848608f465043eb80d2018c23b4097812e036211bc07f07d608da329c5f70bde194cb468656a64717dc30096c698af315c644812d189d315e095813718ad4c4631492b4a2130e4cbb647d78b5a1f5a802c0e327a13b8685d852f21790c5e7708317200941a630f91a6a0231a9434182c927c53eae30f94369efb1bdc13986450c0d3d667d58f589deb1044a294ebba02241a477a4d3d87f6101469e4e31a3b64a9c10b802b07b1388e75d8e311c463df287dc6c5068d23fe35e84c70ce613240268a4311fd43de1308ddca1bb0904aad50d3ab2201f4b8b503d8d7a1394994503b8d7a1a84b4180990dd5401618e90049fc30e7413992529fa7072cac04f7f90be409437749478bea251a753c24d2c593a0e01a80331fc1399673281371d0539967bf81331cc93a568558fd3212650d474a4e4da07a14bc81d4e459c9a3912339c6730cf213226a7cea51a9e441a74fd0f71d3e124c8694c5d9d4e442424990e2898b317426250d781f2311c63e947d1aad398e1c98db09bbb048c08d8368909b558c6ee884c9c8b5584731812f1c89434686e90d721f6101c868420d84fe083286ec40921b939be01880331cdd3aee09c8ebaa1bb100c20590dca02f4c44ad44fff9ffe414c11e90169fff09041258ffea1af101420690d689d313a4273807ea63b171c8bc4ddf808200fc6ef527d872a1acc93e9128a623173cafb4f85a622397c09a8f84a62304e40988e889e2b3c542978f3a9ecf14bc7b3530fa61e5982851d0a3093e3baa987c52d2b4e4c72039c07500e54c0609a8e48a5ff11545b8526382ea498a461c8c322dd419e157861120cd20c691b8a508a6b116c4188534a0cf419c29a52f988b64d32468c7230c4e23420f9c82903e51f0683b87c0a5e31154b5e52ef8c3e4bc2239c47f08e54b861ce922283f31a8c0fc52c587ca1ff492184512d024752960d12f26762842393c62b2a811c4631087270e214a9635d85c725b11cfe2b8873ea52b0e4ca0752738bf618141cf92732b360e7c8fa9258a4e70e7c9399258a51f115c31844f9885e13e293dc6b12c9d0e061388380a38b0b2418445d1845a1744ad4514382824f8a7e5cfcb0dcd199e1ca8abc89f35d24b9c91b086df199c1c984f9228647141b75273842647d21b8c6970d2a2c8a1b7c36f06e149ae34186eaa4d3174c46090db0ddd498e931816d073a464413b9258a4bf1ec43ff4af1947255dc5785259886a10cc5f6802ca47f05d4a189294a46b230445f42e78c1e0b9a761c47b1d85486644886fd0c3622fa22ec69708b93b0e34f8ec2a423449c6148444a3ff1ae41619278a3630e4ca2e871ea35b075418681d0a2ff1a5cb97517d93ae423a8b2cc4d069e4ed28b1c5f30bf619428afc6830dd144b633c86810dd1398e72695611cc544ae85b80b31bf1448688c838d268e4aea886d39f1b361d8a87fc50b0a2d43f6018802f1af543ae1db9396a1b7096410b50d58c9e53d2865d5912f62377612f86ec83f337740fc4faba89e3c7a7afcf5f1f5543060fb9564a14f3cbc1d28f44a0f7105cad15065810a)) (q (ReplayFast.packedGroup 6 0x3c3a28653192d1d1633f86770c9e21340cf465380aa358c370857d1d02298c07c83c50aee355c6238c7d19c63584202849301be32d4bc5897d2dc9015602a8653001e01c4004846c8ca701543868d67001201542bc8577001e19fc33b870d0dce1ecc681838b0a3a1a2cbf386530a56240c0394055801e002402a819d0a421d146818fad25051d1634686770d1619fcb0980091a421b84395862d0e8a005453181c9182a321a3a2c6010bee15e42be8bf329521d125f9cc4501f200d49b58ca91842350c68e4055801e002402a8d0325061eee327846c80ab003c004819b0cfe1a2c34686770a42584c2fb86010af215f402a838d06be1d16a208e2480ab015421bc06900c611ba0b2cc3901f1025661980f880ab17dc300868d070601548cb816500fa4bdc15140558cfe1a14009c1cd2c5d003e0048d49001e51ac009939f01f215dc2fc87bb01b61d146ab4013a1ae003e0098009001e518464c85011912523a007c01300aa06140074055830e004e02a948f00aa518464c801304ba0024386852109e2066c04a8165071a0d7c0e581c92fa50596300868d070a0c341c14095af1e1b8466488551a92311400480f9006a005462984370e821df404a838d05ba1cac31689f926c232c461a8c6d1f4236ea07bd4af17e5025600a978f01f200d41b58385224218b44fc815718d9015663d80550dc2004c6a48c4501f200d4bc7819b198e2fd46648bf710aa48b202ad34518f5004e0098095033a31dc0b2868b0d1a03dc0098095033a015464c85790afa073c1cf9441264531de30091970bee327a627c0f9078a17bc2be82592625059663d8013012b5e9c004870d0e55023e5318c93018a321a009d46118f651849a240098d1a0024009808f261a3bf403c825b012a53cc0bf8304812b023c98680091dfa019c33b867f0dd6155439280130d1a50340b280951a660e340d34095811e4c340048efd0cee19fc375855504aa08e429680150616314c62082fd18ed023e004867f0cee023c68192830e52432a047c08f0026180404a85f70af215f40a294f306be5104151408f802617dc300808f037a465c71d82a8811f023c00480130a92313a63bcc452711313e1858c4118ca25347ed408f8c02002433f86770dce340c0478c4f034e499c2bb8579257e11ac96780130bee0ddc63b838c86ef0ddc932408f8012023c0094c77a50a33d2627c01300121554603c1871a41253607c8577129a25c41e68994802700246278009002615546038c7703460be48df830b18821b84179973718c20054392852d071a324411c938899231804346838300261b840048555180e31dc0d182f9237e0c2c62082f32e6e520c296976f065a215481b4c77802600242aa8c0718df065468a40138012301c0a2867f0aee15e433b86e724ce098495f846b23ca16ac00996b30a7a068c635c2f90035004e33f86770dce09840a28012980f00246038c4fa61a107c6798efd00ea11c2603c0090cfe17dc30085770af219dc603836706ca313c0cf85550dce499c68192bf250a4792627c5790afa301c1af944106ca0d9c004867f0bee180433b80130e52213464f401381a2499c0094c07988a03e4004852d006a19fc2bb85ef0af215f433b9451180e067c29e851f0aaa1b9c9338d0304c24afc23597e70b565cdc00a8c65235a011c9f3944118de541c6ad4c07980e1c9439480090aaa068400480d108e235dcbe24c0780120344a28868b0a5a19fc34686770dce499c68182610b5603dcbf380552e6e0bf4603853d03a1301e0e7903718de0cb4be542fd9a7a03e2004c0090cee19fc17e86eb0e524c34a2d8fda80130bf498680090d1a15dc2be8c072e8e0c12603cc6b001214b49ba82fd261a31ac33b867f0dd61ca4bca944b2a2a042a17ecd490a5a15e42be8ca1028a520c66782fd01ce02540c08d6f0aca15b408586e106be510492e885519ca3a2a17ec0091942520c667852d0af215f40d18c4f0dc214fc9ba835f28820bf46308c0685fb31dc35582fd2d49301e42a867f0d1615e42bd80150992314c60383f718c9313e0048ccf1942520c29685790afa15ac9ba835f2882497440dcc6118a6329400a867f0cee1b9c6a480f9006a15e42bd922b180e206c24d94ef2a02325462793b319214dd68df932998c203e41e28c8d2f4a2ffcaf48c74999f32846a4852d0af215f40cb817d0aca15b43708ccf06be041ca2080552e82339481b925d8a4e1aaa81bc0151d1731849c44ccf828a46fc0858021199e338603991a2999f333c1968cd3a6d6073a667cc61002a5d049944ca5996e08ec6674ca3991a04e46884ca1801214b4650800f9a9203e46888d0d17fe003c61f4ca1988a352429685790afa32846358d33002a328ca5494412e82314c0c29388994731ac6998ca1001235240c28c5a8e8b1d146234c5b802a03e41e28d1d187e32a462d8e8b048e2c5a635c0090a5a31ea619cc95186651f46354ca18dc215b40c2852d0dc203e4bd68d5a98f703e46888c3f28fa31d2637c0f9194230e66708c6f18710fc61969374801300240bf800924ba4c349bc872928b631ec39283f12f964d1c1c68107206e02bc8674c3799a6328c1218ca4980f352407c8035180d0fc69bc800924ba4c340cc856528d21ca4a258c3707e203942938124a4bb31ec00493790e4a352429686e12906) (q (ReplayFast.packedGroup 6 0x3e611f8df281ef19cc52140e78d3646d204ac0330e69023e35a896080ab2d6c9ad8b5c802f035c20e91c8802b02147fd400f84d25c72004c00900aa3452004c0170026003c0348015001101563008009002e003c2a9804b00d219fc2fb868b264252444b24017801e013402480091a0e25346328601009617dca48400f80aa002400b817b031a06440078d1880ab345400bc009031e064c0bc818b1abe003e33f8685001d00560f39320801f06dc0d9962e8013023c04a868d001e5f1c007808f012a002400b86df002a006ca53804b00921a342bb978f0612431c46b88f117f6347200ac00f1a2a015404a800f0302065c00a8307219e023c0078095052a041a00ac055001246fc0478017032e060447d808f012a0d14bda8c5326ee002400b86df10aa315c00a800f191a03e401a83c529121a1c3a880f91a1a2ffc4ee8c7480ab002400b808f11f6023c0079227012a023cbc7800f218e1a3418480e700aa01c49878d0c80ab039c290808f00121a3433b868b0cfe15f42bd816f2c26518c02a800f002e1b7c07c83c52912025407b81cb020f33bc64640f7af1e431c07c8035002a315c1a297b510aa48ac6468c3f18ea1da4bcd40e78012005c04a808f001e1544913978f0d1a0c14acf802101ce56ec0d140958012003c3718d20811f002400b800f0dc652c200bcd21001f02542bc857b0012004c924808f00aa5e3c0078195002e1b8c36f88fb05e605fc07c8c971a9a33e47e48c0918fa04dc21e893a81334efc15d4095801e15e42bd80090026492404780552f1e03e401a80170dc61b7c04a9183277e026464b8cb31cca3584531953b13f1026607d82ba812b023c00b800911f61b7c371800f0af215ec009924900aa5e3c29680f9006a0f1464b8d4d1cca3f2447a408f801e002400b86e328ad005e6b1800f8332003a009c4e50131003e004800f0a9e02640cd8187083a153c07b854f07b5003e00b808f0cfe19dc00786e90012154404c870d0bfe1a2c0c38107012a066c0c38012820f1a34bc783090c020e0c1c64013aed619fc34281cb0025025628c8520811f17bc2fb800f0caa002433f8677002e1334374400f80121b7c0478187001d023e2fb85770bde15e4bc7825b0cae5e1a007c01700121b7c04785790af6003c04c924900aa025207bc67f0d0a13bcbb581432c5d025607c8c9d1aa632dc6258c8119fa09144898288801f002436f800e811f005c00486df1a81005e0c38009002e153c20e80992c69005e00486e52f821b8c2bc857b002e026492497370336023c664885501f200d464e8d5318963204607813129f1023eb9b80090dca1b8c2fb85ef0ca203e401a83c50aee023c6748c83012a32dc6b581dd13f1025607c83c5291215dc5238b7917b25e84bd483cd0b02081cadb8c48802f0024371800f8a76359a004c00f012a041c00b800f261a00240c380f728d5041e00b800901f215dc2fc8fda802f0024007930d002e03de2bc857701ed005e00b8d15020e005ca35800f0276194a083c01728d6065486b40f799e61eca02acc250526331200bc055002e003ca5840178332005c0078095a9620156007930d0cee19fcbe786ea802f003c33b867f0dd61c3400b8cf3001e19dc33f86eb00121caa00bc6770cfe003c375930d03365e34be7800f027603e40478c3700aa03dc00b8c93267a22a200bc0f9078a005ca4094ab06ee51d421e828919be1da43a993b880ab003c04a8165011e352407c83c518e20e9c61d8cf728ea124c1e74017986e352407c83c5290252ac1e7849329265e5a007c00f002e05fc68a800f0302005e00b81070346005c02a800f2906051417c91bf02160c2c06d8c412e6e1c4c37082fd18c200546ab8cb31ac2318c69f88db0eea532a389c0171ac5041e00b8c6f001d005e00780550332065ca4180170dc21c4a00bc00f00aa065ca418199028a19fc33b86e724ce340c00b81068e275fa4426410781f200d46888c7519462ffc6548cd71982101413f804310450156007805502fe3454007818100ab003c02a810728d6068c17c91bf18c2194e07c8c971a9a31f49518c08820f003c0838199291d041e32986e100aa003ca4180090332323438987230a3a35649ba8365020e433cac4884c8e27002402a800f03321a3407c867f0d1615dc33b9375020e14842fc9613219e0724994465380120154a3086530d1a17bc33b8713001e520c33f80f90d1615dc2bc857d0a4217e49ba961306be041ca2090cf0392206a329c199001d015602a8653192d01566a4800f2906002407c80350aee298c02a86e10ca651ac6ab8cb31ac204e4123858113665402329c197001d0dde658852f195d015600781971ac5003e3298c970e8a194c02a800f188a00241bb81a70ca6311400780550e8a298c37080f9006a19fc34586850aee15e42be86771a660c2c620973705fa25f412c939d2952559416e94411976240a4bec009001e01543298745188a0ddc699830b18820bf43708c5a86ef0ddc07d83eb1fb50ddebe08a6306ee1b841c680f9006a15e42be82dd06be51048d088550616314c62082fd12071d043b280f91aae311c9ec8c628e8b358c329c055001e061432986e10e8a1c343918c4f2f62213666b80f90aee2ffc654956f1a391d16004800f00aa15f42bd8521086e05ba329cc0700ab01540d080551ac6) (ReplayFast.packedGroup 6 0x5a6a439c45b28351f2e23f921709a6579c24c47a388b64bfa36cc12b02c9190634c935122b115e635892b28aef57b4242447382a211ca06cc0d903f6154429d85770a364cfc272839f0af25dfc4394579a18a0e4c64d8b3c8aef03640fd853b0aee1b640b696028aef146c06c81fb09ca15dc2bc8bfb18062fccb839411163915e627285790d2e5a7444191310c825dfc57246418d625c642d7871a8af32b2456c970715ad15de272857917ea15da2bccae115da2b4c57b86972301036606c8cb901b2172c39480390a9e13ac2768c7f0cb103662bc84eb01b213b463f40d98af219042a78729128e561c39485790a9e13b4320865912721b9422386f901b21e8c94540d98d7e1be49458199071a066c164830901b2469c0e383468f4706644624701a5da4b8a36cc161073a074a333c3e5256519062bc84ed09d631fc2bc853b09da13942a787290c06196436c86cd12721cd4ae780ad2ced15e601c87290d7e4c9c92b933f151e15e437f44598d5e186497440398072147c22c8ae30a3607ec32086a5172e1ca45e88e6926ce2e3429392050ff611ac43d89388c8300e428f845915c6146c54983950d662e5c734872108f24d9c44b8b8d0f72149c35e96512671116601c81fb0a36147c22c8af90e5244cc413882b10522004922889b0c821a945e88b09241a0e3c98f926e8c832b54533864113fe2bd45fc8b048c832b1c8b689fe88b3116401c851f0cce058497a851f03f600e422c87290cce0584301847d0d6618a41ce95b51afa09cc909827715ea2f4415e8683054a51048e886e705520a843208299084a13cc412927925ce1a6c558466788fa1acc937964088b300e40fd851b0a3e2dcc22c81610cce4bd4551466796e611641a782bf14822bd4a438bce88b31ca41ca8b3f08b22a8c3528bd117a615c433387cb24da2902333d689148111663949295175a2b0c5e78a27148100e664d81fb0c522ffc0fd87290a36300c01c86a517a211642d7c3930ccd116634b84588073146c60186970e0207ec39485af0dfa222c3fb8c090ad6114c235846913f200e41c987a3129a2852604c7290a7a149c9778039072630243528bd128da1f1a604c6970b5e1e8c8c38a2e97ff326c0fd81610e52146c28f870115ea0e74ada92f5242635f45478683054a2f44373944d1c3e51b49744af58e521c0c57a841708d627e25fbd67103a52bd697785d3088e17f4aa386ef2e7601cc4fcc7031182174c1ec86ef005633d486d445988b21c0630d86191429116698c86fb0d662bd20fdc51b0a3e116438081fb17aa146c28f8b73167e10e452041fb8e02116428f89f917522d4c0fd839317ee219c5e04bf788fa1ac4b2041fb8a3e11644fc8ba908fa1c0458581fb0d6659024fcc70108b2147c5ff886713f22fdc433882f11622cd25ffc51f08b2302423e8bff1812147c22c870124de4aba604c51f08b21c049378b6115c62ca4214860f0d6644a421c88990fee5cac9084bf7ae1a2daa380c4590a36147c3808bf7267e2be25fbcbd502c24bd4520957715451c0622c851f0e022ea499f847d1cd22c2a380d33f0e0127e65b0970717191c060b084590a3e1c0423e839d02da484c13b8bf713f22ffe7348ad497ef0af429391af2d4a48bc7348b0923f61cfa4fcc87f1052226c8b7912915dd1c060b08ae325ea28b4abb8a9288b3146c5fb845916e218644fc8b3d07265c9438049f98a362e545b8920b110644c4894933f15ed11665fb851b08b2302443988678a4e219c34786c502460e7cb528bfe90e727e4b4e88832262222c41f860d181e0e7c60a8393241a21ccb398baa982b1ac43e34c0f93f25a74441913122de2caa604d33f08b32fdc22c4c07a2522af2601cad928222c7a22cc51b08b21a5c60197011599300e905888b110620fc898912916a227d25ffd125045e0d2a5fdc6972e012fdebbf8bf7261601b25fbd20316bd2fd6901941116312fce56494111619298e35591a494870e1469c49f98cba1a5c3e38b1e936b171cb3d49b38412039a0fcc6f30c4607e2108c5d3118249a492b86ef04221afc4bed7c51c6125e68519096929b3e5c45f400980124042489c0091ef9240e004914291eb0024afd48f180123f4217ac00905e9235e004902890fb00247bb4855801225e2426c0091ee520e6004943281d30024074482380123b5240dc00918cd0a36004828c8f6700244da47458012587a39ac00927c51c4e00494ac81270024049470d80124a02048c00901210cde00483368d230024601468d801245da345c0092b911a160048e0a8cff00248c841678012059a14cc009053103ce00480f28cef00249f042ed80120bb2198c00906610bfe00482fe8caf0024a8444c38012130a329c009266103c600480f081d7002407546078012181a312c0090d21180689489ee8bff5c7c89943af869a0eba2fbc3b507cd17be2fa85fd0ca1174641c95048afb0094015843310f115ee82196128af3220c89886248aef504459e42a58cf649aa0fec2a5073e07f2273c415249d1336023902a879f43fc91043c98d1e410a1bbc3772075027604e912a8703035c86a42e582460b9207cc12d01f103de27380f686ef1c9481e43458c560e0218dc62b0ba10c2e01f907e860f185c43e42fd8d720c6a179c1390791081e01894f882cb00cc4fc413b84a23efa083c61b2979)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x255e071831d021d0c2e041803f017600bc185950092770c748bd80aa91bb3c0483983192029208670283191bd517ae01c85668b73012491c445d8bd616e45908273073a5634ac38a25173e2b6c22e80fc8bd716e4ade8b208b7316e456d9129112a453c9368a248b7324ec2db88dd173a17ac5cc85b9104117ae46e893b0b6e17ac5468f1b0e562e74aac91db0402289413482af229633fa49dc8dd173a24ec1578a24927723745ce95590c6621848a58a24901710e440548dd91ba39e451248dd8bd62a3445b8b9e90434ea45cd45eb944a17ac5ce843916b117ae46e955912761884512916d04d24914b7c88d1173615c428e88210bd524ee5cf9559275a220c8ba916d1449237616e9559127623741c98b9f08ba292c37d955c92771cac46ec3932ab22f148a493ff248a227438d86b1170e5b24410c42f171d1f0635e868a8e2f0664184460b82ea1f02221c5270a521c5c221882107261c7c44a91f70c162e6443f8b748c17182c2b783930e3e225444c87fd0fee10bcb5c87cb16b2115ca7b47cba3ee44ca221c5270a522f1c1c9871f11321c5c5e1883f0ffa1fdc305856f171e2db42138457079a487c22188528e2f1c5c1c9871f1132225439c8bc7171e5c545e48b6d084e4a3a38bc39311ba1f2c38f8899112a47dc21791330e2d23761c9871f112a47dc21788dd22662e7a46ec3932e4236b2410c36b13f61f2e217972117391c5e9478b588887110c13d844e8b8b1714410943d2a3d180605a80c3089d14d615787cb14020e4c46e89e126fa0b0438b83070a6a27bc30086b31496225c50f96c9142a4b9c5084535855e1f2c50083930e2e0c1c457862d073e219c50b846d08b614d485c486789ca079c43348dd8e2e0c1c3a582af0c0222548fb87cb140227bc38b83070d7a28441c988af21f221140a885e9118e44dc50a48c789024ae48f547cbad160abc50f95bd13c24ebc441913120a2180238bc2af09361ac43e58717142a129c50f913d14211f2e15786b1093628042538a1f2b8645fc5084717855e45bc44a87390936129cb0d8a1f275e278229ac2af060e14a450a8a11226620a429a83a526691adeb118ac88aef0afc2bb44a7ad16129a2bbccc32aee22fa253c577094e1adc38b8307118e23741c5807105ba1ac45b88a1d04d21c7444b8895100e492c8a7926d06da198c3e5887116f1237646386b707161c5c28e93a7130a17cc3108a1d060e11ec3588b7f0d3658fc15e856f2bba2b4c38e8895229e49540a8851713f21452463c6b70b430e2c0388b5e894f15dc38b83070d621c6c44c8895113a1e9441f914f0e7a168425389490f9f202c50844a78d6e1c5c18384a70d621c6c44e873d112a453c44c883f0f4a1f3c438c7252db91f3e50b89571015129e183847b0d621c5c38d889d0e7a22548a788972496226441f87a50d6e134c0b984a707c6202c3e785b70a3a4e9c4c285ed117e55042dc8a1a8b430c1c35887170e36225444b924b113220fc2bb86b7071647bc508847b0b42285c90b810d10e214744c28e77117e27bc2b7869b2e1521c68f787cf860e1ac489f8a148d6f1c5c18386b10d6e1f3c542871b113220fc43891ef13c121c635b83070e2e1f3c54286b10e36227439e8895229e226441f87a511ba2784405c61104d24c1c157925518be0ea431a83ad048a102c09b893a8f9f1adc38b83070d6203ec468851f0a3a2a0c53c8a7f14fa48344f093352d2a2254134880b1026453c3e5866306d91ade38b8307281e1ac416087cf2c7e11fc5ab851d01f6284435b8b5f2aea2d6a3e7d40f0d3a2d6c35bca11118e45b43e78b5c8aef1c5c18386b10d6e147c392934b01f61aa458a8b1914025adc5349577055e565c55b857723cd1ade38b83070d622c4c38e8897112a492c53d86b707162c3426991cd07c601c458c8a270e3a226441f862b25be550458a85b70c165b4235bcab724961ac453489e7161a11ec269869f239a21c435b83e3162a4b7c2424a7b8e2e0c1c5898b0d0d621c7444b924b09a647341f1911f144f0f94242494d82a2384238bc307072a0e4cb458ab70e2e0e2c5348a01129a29ec513916f090a4b1c44c93a9013e2c5253dca010d621c6444c883f144e4b1c07d8b1528162c624a6c393129a0e4c50087250c5a45bc30882af113220fc73186348e2f0e4cb4583070e2e289ca9347178b420e4cb4583070e2e289e358851d161a44fc588471787260e54b458ab7071e0c1c38b894d8e462c6238bd1bd162a18b48b7860b0e2e22642fa883f247a2804a058484860f25345b58ac30e4a0c1c4a6968b16d5284e1c485a0860f25345b58ac314f62c3c18386bf144d0c1e160894d16d60e4c3508ac30a3e4b1c1838a1294f75b7453d4acb8d7e1ca438192e320be495a4a6cacb129a2c3a565c16115961acc1ca95bd14f61a64b1b8a12860f0c1c5b24ac395ea2d8c5b5838b2b7a2b0c5878a27073e01c499b93ab16d2088411a8b672eb616dc2dc960b16ca4d049534b63929a56f45874af594f62bd45b5869916c62fcc58782c1144e0e4cb5089d30d5e218c5b393a9197216dc76d8b6897e72bd45b58a7b14264564441913102c244a4565d34715952bd653d968b161e0e4c6028a1295870e541c98acb2c9a2c3a513cacb2d2a284a4fcc6811ed9253673c8a12918b146c9b581a282330b249938f1b0232) (ReplayFast.packedGroup 6 0xa22113c4671ef60fcc76e812b0416383c18f905920b6070c0e68f312072038c1138771021e217c6d380851f6a0e440cc82899a6a0a243bf4227a0b21ddc0cb877724b6082c70784671ef61dcc827905b039a40e40e1800b19d63e041d182268eef1df43b2925b07e63b741058e0f08ce3dec3b9904f20b6070c79880e309a239fc9ca979b0d3e217c6d3808526e2277444981548ee7119c1058e0f02f221240a68767ab02082c70781cd20b50c7e1f98edd0416383c0bc8767209e21240a3814d1cfe408418f88bb293640e418c8a8c863f119c7bd876f0f0640c43b980bb063e369a3b9c3f31dba119ca098f7a8ecf416c1f98edd08ce3dec061812b0082082c70781790016070c0e68a851e6240e4a0983a3298649c43c49021061e0c7424d86e523060534801905d2556236c56943f384160fca18fc19b20b1082e1058f3106272294818428988ce3dec73f813100161d9c3b993952bca41c418584d305ba0d3c24d830f20aa40840a697c509dd082e0a884671ef602a46738c010eba1d6c3b387730efa0c7c11082891dba073c095907106160e3c35c820b1cfe4e54af287b726dd082e3bb902108ce3dec600875b063e40c426c95171f860a2476e875d0ee60c2c18990710d72054405481cf071e038c095877d011602d401f893326de054c1a7847f04151366180943c8417126c3c8800b0066082c343836d09b21f2482a924b2682128c1fd90408eef119c7bd8c010eba1dcc1448edd06160c3c40142898f320c7c2338f7b18021d743b38e7f0262579416e82892b020504a70428988ce3dec6008e7f02621d743b395e505ba0c7c0bc833d061a40841448fc323724c6c8ca431f88ce3dec600808b0152400c14f8799063e3b740e5905a863f119c7bd8e7f02621d743b395e50eb61df406f93950d3e055423e877319ce526c18f87770ce1200e40182f920611e663cc9030921f0c641854803828a05e41b447778eb61df43ae876708ce3dec6738e7f0262037c9ca95e50512054c0aa847d2e0a0e449e5430b82564d92113c90f204105e6113830b1e6205e4818422786163cc4113834d114a4a2a2e4c013277d0c2e82d830b0b924162185c7771b4e119c7bd830b0472002c98b81c9209e3b74542950c8b93119c7bd87771b4e089c09b830b069a17244018fd31db91726077928b033239fc11c807500fa002c237904f040e102c820905d287217248dd4777844e119c7bd8b0f20b10c2e57a8acb1e62411c113834d047201d403e81db1642369c1858e0f0eee413c1fe950d126e3b723bbc07d00ea08e411390471642369c1858e0f00164bda185c13700161ddc1fe830a961f076c5874b21a0b2076c1138b0f869a066c9454acb95962bd62338f7a9597416c0e281db044e0d34ac04937838e5602113c22710bf41640cd9030869305f47984227a042119c7bd826120ba369c113905b0396071476e8f311006103420384010691200e11c807500fa002ca86877788de413a113d03908ce3dec6d380bb04b23f0c019807500fa01e4817900303e2010c130905d0472002c67582271dba04ac18e82250f2a1e6c39b8777081a101ca4d90552082243c73f4227844e369a3ccc19920b1089e11c807500fa01e4817826104b23f0c80181f10066119c7bd9039044e0fce70781c920b5089e05d90030086417404180ab0eba1e641128227061e0c742cd957d1dba0fcc82a874982725aba257c6bd0dd644d442f4467a062064c82c41bb895e0bfa005d0590016079c7bd40a5849a556a005c51f00163b7429680a503763cc42338e7f0262037c3a4819b1b4e02ec042944503c20b746ae474980163b7405281c71f69119e0058edd014a071c0cc8fb4814b076c0058edd0092119c79880a503321d24827853d0a9e075401c832f25151d260cb8199161e114c6d381db00163b74024852d20aa07ec09c94770cb257a45659022814b119c0ed852d126e0294827952120b653a429d96f688cf002c76e8187037a3ed2005d0590016413c052c53d20b5002e0059059032e369c00581e71ef6030c095852d03c21e0c3c2876f24b60294a72904129d2411c82d9059030214ec7988f8320a9029682c808503023cc2005c1e71ef6030c82c812b0a5a339c73f80dd15ea369c0f091b70f061e143c487590ede496c3b287df100651c4a4d80ff08f60c3c35c82bf2e0a1a7c3a48863100a5fcc70780470072134424b8403087a53fca7280a508ce002c3088cfb0c652bd682c8af520aa2c3e29d905a95eb079c7bd90590a5a2bd40c28f3095eb134473f80dd018649c48db849b093e5bdc56dd2d5208d2b4e4f38fc2959710f49b69040951b0a748014a8588120ff42018349a0aa411c82084b125a9040e06e834905be040a4c0c261204925364c08de88ff71a94930915b071e253229cc61f11821a8c39486030a722b2c6e992d683d3139435e872903d21fec33c8cf10dde079c542865908d211ac74e85270bd52a16272872903d21fec35286ef04ba377439481e90ff619e427286bd0a4e13222cfc4790b3d2a0e148928a90f72a3c37e41e98a4e29fc2ec85db0b96139439481e90ad621ec8f24a7f89ca149c2dc4a7b934626944bb97292419292e02c8cd1092638ca513c0c32c09289600991e294375f24a2086ec93f31d643ca951d0155279e8ca81f523825502454c4931151)) (q (ReplayFast.packedGroup 6 0x12c1c985230e3e00dc44c87fd2d76471c61485b51b42167446445b98a6a22bc308914b10c25b0a2a2c5b900c6006403382bb234615122dcc4a7123a14a4b11894b12aa12ac48045458a465a2c4554523809a012c023804916a20abc4308ed91c123ff46d191310166020c38f893b071e381c4658e7a89f70c44047872a8623023c39182fd931e2704026806f13b648dc44c87f7003e01a44b683d90e065b8c4e8408f80b20c442a287250e52023c4ef82fd0a4a269a17ed237112a49444c3408f811e14944d786af12da592c4c7408f8c1a48dc44a8739113220fc921808f23de21d445988b50a4613ea047c5b7246e225439c93af009a012404782fd1342148c8f1834d0b72237c90188e68b73582c30684fb120a228c45944fb8d2e01b48ab88b885fb25c49a488b4811f16dc91b88950e724ebc44c87fd07ca3e4446f960b246e226492191d507ca225439c889705fa023c48288b30632228a17ec69705fa455c453431180b216d4392872913b627543068311130511ce8a5886123dd0c4603685251349023e031804d008e012403388b305760abc3ab8ed880b30164188808f18860164188808f08e60134bbf899912e201bc89e86af132d11ce1888059011e013402580490b7247ec36f86bd0dc655244b284790d1e4bac1a386b30d5e2442047c42f008e012404787b7133a079c23981d0811f263c0479133227e267435e88290d66259499a87911231023e217804d22de11fc44a91f709f60544a18838f0e56023c03789da8623016418889af009a011c4c787c91382202cbba4311862217e4a9c89768bf30c442fc845d0f9225da2fcc52d00ca0134023804900d225c42778e33129a252c24f923286230194026804700d21a5c401852d2eea202c188899109de3072188c04d009601242dc86bd0dbe1b8c4b295490bf211e434789a521f61cfc3b9890920260c44837480b803e01a41ec953900d2019429684ef009a011c0248a4b031a06040e848039006267ca9c899322de225439c920b12b1200e02380490f92079c0e8815102c2453449547c9808e01240f396ca8f6f0134024953e8f230e3c5f747738096011c2ce8e03089640522fcc04d008e43cc71f844b220516d635d85b480b31c94391804d0096007c023804900d21dcc3c895390d7a16e44b284d10dbe1b8c23c868f068e0f6402c92a70bf21edc4828e6912ed1ede3db8955079a268a3dbc8191cd224023c8c047009a01244a6806500d213bc71988bd0f32116c874849f11691dce031804d0092019c15d87730f22134426387b7055e26e23dbc2af0f33266426989868f23018c03382bb0ee6013402580471c661b7cbb582af2a9254e44dc898714a25dec4d34773809a011c3b990448eef0d7c6174627809a012c31395568e0b1864b6c87048ee73834225904a8ecf19143034717a6d606d40e0819c8d1b1a948e98624860b1c5c18245a58d3e56fa26cc619230a222c3fb87fd08cf451c61491c688c7163431243fb88b6419a1f9c8990e3d0e46413889922d10d260fd8564868309241268632863f1b14678868c86273b847c942f5904e22648b941bba2a204b61c9880b23dd044e209853b274903e62c78c1705e9027607281252aa206ea00dce1d0036064c71e401b9c3a006c7098c311bf203e404e8c6b1ba903e603390b701823e64048800a813b01246f580dd006204ac07c830f2726579c08782dd013a1dd207cc0310036384c0268e29009638140248deb00ca019c1b482dd01fe4d4c3b4849f21ba38dc3728e42813b01246f581290036384c0268e290096381400e90dd1c860274372823b1c6e37fc2498340813b012c702804d1c5201246f5812921ba390c00d8e1301de48ac1ff83128037012c0248deb104203e400d809d0226375204ec3911aea00bc07c804d1c52007c1f9809d025a10041fd8e431c4e4e5ca788dff0afe0d22096c0f9009601247028deb025a0c7c0718def02fe38721f9c18d1c790e460ca8e1c8683086c71340f981f2006e16e801d00ce006c6ea82df042e37fa07cc391068201246f5804b1c0a0e441f987bf01f10fce0268e291c5e0ff40258049104222846f58e41093e38dc702823f025a03bc31e922b1bf2151c485846312010d06717804d1c520124025834d068237ac7208e05047e04b435f80f9068e1efc164889f0c7a06e46fc4391809a38a40248deb093e38dc034806509365f5c7204349809638140f880491bd620841a48dd500360b74a60878d0f2a5f521a4c2df02274d54089431f847e0c6469843138dca38da144c3b5006a011412380610fa25ba42308164844f010c958420ba87e06720bcc5a52775002e1058e0f00160a24798400b8416383c189904f019a119c7bd885f1b4e02ec01781790efa089c82a83f31dba04ac020800b01c602140a99317208e0ffca6587752456416c0e692f71f6a40e4b46841707224174820855f11b6090473f8fc309b2400a189c85f02f2496c113905507e63b742338f7b06263cc47c08f670936127c56d42898386416a0bcc3f31dba119c7bd877102f20a2442e9071069239fa144c3f31dba1e14113905508ce3dec095820b1c1e002c24f9047262e413c061950e82f305e4233876682f3119c7bd8da701761dc43c283f31dba04ac1058e0f02f2078482d81c3039a3cc481c8fb50616021418783912ede) (q (ReplayFast.packedGroup 6 0x2e4446095a1172a2e4c1579419269e47a41d885bb01c2117cb7246d390fa105436985a9097a4a6a2aac1430b39154629f85550ab215441a447578a820362346c0eb2c390036006868c869300341a44709801a1fea2f5c00d0bd51aa600688668c17003430546a7801a231a0fdc00d03f500e6006803881b3003406c457b801a15ea2bec00d0af9005e00680168ac700342b14237801a08da33ac00d202d13a600684e88c9b00347e543cf801a0f3a313c00d1819186e00696988bf3003467a4159801a05622dcc00d18fd0f2600683c88b6b0034a50459d801a3eda2cac00d1835157600691aa8ab7003449c454b801a4ae22a2c00d256d14f600685948a47003477d450b801a4a6227dc00d2521132e0069286898f00349304477801a1d7a167c00d059d11c60069246873700341cd4459801a314221bc00d23e50b3600682cc87d700348f6437b801a47921b7c00d239109e6006827882df00340b7431f801a4622188c00d0a150bf6006919c85eb00348c64263801a48c210bc00d22b506ae006837a80ff00348924069801a448a026c00d1d39012600690cc808f0034427402d801a41da00fc00d20d50076006887880370034016401980fe003600d800d00d20064006801b003a013400f899d12e2011c024854b0a4a073c4c8838f2df9013653f801a803f006c0068019003e011c02485610a92074200fc04d0c42007a026d6ff0035007600c801b009a150c2a4853d0039013600680470092074400d80190aba15840268049221e3c3c87a406983ce5ad2033d1710e31018e07d819300e1007e031806908e1003600680670a4a00340338151003e0584293892b13220e4cba98262803f006400680670a7a15240e281610a4e007c0c3c3932185019e0b0816302a2019c0c3892b229a26ba0c3c4f9128a293441b84fb127a44a4242862711f9019e00c83eb009703ec0c38070801b00340bd804b035642fa025c16302c20e3c026804b072a0e4c47e892b23ae007eb868926801b0134024959302c605841c7800d126a24ac26389270d622582006d59302c6054400c800d030e007c28f807107d5007e17a89af28220e7c484400d801a007c922888f0f9a20a4ba189af2676255200fc01f00310036ac9838f0032018c0258047009201a4131821705ea1ed403390191e1238e47d2812b001a415c327847680cf1ed400c86a9258e3554026804b008e012403390191e1238e48778fa51fea04ac05a803303e20034a63905722221934ac842f5871e0dbc708898e84c7495445c4217a226006402680490ab6131c10b92551169085e35889aa80b3403c18c9062803f018c03480fb08e1007602680491f0d006e21b801980b2007c00e80470036018c00c80670576468c00582af185201340238dc11b89007613189df009a0074023806700360bd428f96dd258e23dc4668217139608247f3844b1fd90bd64dc826313be1bcc02680472ee60bd44d3852b0d42259c4c3964b10324abc35984d1071e0c4448a42f59372007403396c90a3a1aa4963976b0f32233447b82170d4e272a131c04d008e098c4dc97731936269c294899922de226c39d8967160e261a131c04d008e5dcc29389990d62013402397730a4a269c89e8986803f098c00f8059009a011c00d806517da28ec33f82f500e25be40c981872d2d0bd61c9894484c7007c02c82f5008e006c02680652ee60bf40f385252d2e058413142fd8a5601240238163039e076c51d92630726249c49892e512490bd6023801b009a0194bb9852917da28ec33f826384c60e4c4954263a402186c47288aa80cb42ec22590b4803f016402680472ee60134037838f00b2012438f889523ee019400f82fd0c4201c418186a101f659f44c5851d063e14ac35e801309961b9c23c85b704c644cc4aa4263a2c229ea00fc1e900ca013403792db238625b41c78059003e01a4131851b13860f64a964263935e593c4c74065871e1c7c44a873923ee01640328063003e019c034826305ea22441ec8703174244cc4bf42f583d20134037838f0e3e225439c801f00d2146c1ec8703112243c44ca83e5138d098e02c86f908b2011c00d804d0a4243c4047c44b220101660328063003e019c0348059011e0bd437c872b04c60e3c22c871f112a0f6439c870311222e845a1895e88b30e3c026806f003e01a41ec870308b214a429189971306258cb8489c68a4748dc9ad889b12fe257c6cb899488b326dc22e8f950d2e1bea131c059011e0bd429186f90e56076c026806f003e01a4131852907b21c0c22c845d12e2230c4a544598d2e15144db845912b115169728ac316622652131c04d00de098c35792370f8e225439c8891225e1514495913d1249151600e8067263e085c91a4263934a260c13188c88a47013437c872b00de5a5c0a8816302c2148c8a684848a47054427dd14d246e20dc495431f9296260c49288b31a4e25da188c019003e2fbc18f42f5862213ec291808f137200642a28063008e019c4b384270b3a0aec46691a30c3a0bd44d38c55127a0e4c134937e85eb0bd46a58e2b2092370c13d95b88b3b259c4dc801f00d2147438489a7130e0f6433a913f13961abc98e93e88a8b11544b34523811e1514291845712b1148e4ac80630032019c45e82bb2346148a2a2c45b00b2018c00c80670a8a0aec8d185b90c1e) (ReplayFast.packedGroup 6 0x343c187804f0ae215bc08e8d1b049a10342df88510f860d6c16e91bf187a0b7c1278ca6824315cc2b7849307a5047619e8d01066633b4429841f0242047418f8d0b026612f42418d090da602e405f8c1f099a2ff2099c2511a1e107c08e831f1a16102424d813304aa0cf4680833319da0cfc19d8be90aea15cc2b8856f0c2618948df858d187a329c16f820f0f1a1fa41f38d09074640940698c8a883f04cc1998ced067e0cec187804f17d215d42b7841f0c4a21342c691bf194e30f416f820f0f1e1ef41ad441f867e0cec5f48679083e1b4c68484151825107e20f8d0b10cf030c05c88371915107e12a841f23b2322c05a8293183d1b4e1288d0f07fe0114099833319da013c2ba856f0da634149b48cd9194e46fc0198c3d0e820b7cace46d384a2343c1ff8045061e013c2b9856f006a52ec03087bf0fa20f4c249835b28fe30f2099c33319da0914653813317d2092466a8679067e0cec12886eb0da634240fa8255049e086409e85d5063e409c433425180b6094443e8cbf066633b49968245287a329a43ec251047e090443ccced07431b9468d425180b630f40188143061e013c2ba857104a232fc02182290f2a1e0c1d08c8b024621d460f80b50e6e0fe4277852d009e598a43ac1c91a2d20ee20e939a88c74bdc60f43a1861e15d42b88251197e08a43cb804300b630f40188573035231cc06f883b0e5d0946199833d19da34042318c8b02860e8466a80d304a24aac2ce81af1a12219e685885f8896307a429c3a119a9213e1288048909312dc6848045009e049c200950288c70cf46808333074633b210dc0c30182342c66a82510b3904ce5f4823f049a091465f8d1b194e0cec19f8462824f15cc2b8849b096e342420083e68057086c015939680b7016c3fd8c8a813b112c684405d8746340202dc05319da0e8c68081cb1a2d014e1978333275646fa027c5750ae2016c0278c8b026204dc0958c3d19da3164029830f066646fc65f938d0ffd014e0278c8b025631640988c3d026e33b409c8d0f024e2fa404e404f809e06a462c812902ee30f2027c13318e61fec61e812918b204d468780df00a6013c2ba857300ba212c396883b811620de0d78c1e80bb1b9468d805d00b620862b8856f0b7d1ffe2ba856f05ba0bec3ff4819810a202e0c48bfc900705dc63947ff841e329a099cced026630f43fdc18d1a250aeeac782ba8ff33a14841406780ce197496947cfa58e22fa13dc4270c1e1fdc3fe883f10a611148e3827b2d850d661ac81dd07550bf60ba82fc8f9b18ac11a911f08920aa41f680af09951296a808139025612923e4c2cb0e111f1e35e9790869313941a446c38d864ea488f8449077e55ca186c25d06191ede244801a8f6b0e4c13496548f33004c3734225844a1e6c49040638e4603ec038806303323e8a36dc26905820f345fc89730db620ec1d0965283bf10a40ef45bb885216ec1c84791871e4b723b9c5410a7600e23afd5cb04ca4b1235bc047033913de07580f30339077e30791f908c24abc99a914126ae00dc41487f90272103426f81df09ee574c61188168d331bcc42695d52659184e362884c8b63115403345a181d6042a285c5a10a162d8402a88610b6244c458691290d6d16862858b6100aa1a6456485a1142255dc3208a788b43168444e873d112a453c44c87a500aa252430946998b42227439e8895229e22643d2805512924144309cb0d025a28422d0d129159216848288b0c8b4316c402a450b80aa1d7c586850b14f24ebc441913122524144564450b8ebe1e4226bc1630d4d0ec60b18e7282cf0e14285405580aa059c1d88a790d32184c5ae805516aa1ad426b92e887630ec458685a10ee50ec6b0d95bd00aa2c341d88167894e2d8202acb5f00aa22dc5b0879901c2059c1d88b0c82cf2d7c45b8b610d7a059c23c861316ba1abc8fd92ea8f3322dc5b086a50f820b2c3af8b0c8c830e1c8d9405594f2184c5ae8b5f0d5e190482880548c832b241ca879900ab2c34320805516b623cc508479984e60e74ac68a112eba2d82309c61316bd01a635282cb00d25cea3c8d5bd16191a4e03786bb0b961a945e886e909624efc8c183672555184e65c88d116c201bc56483950d6653a43818b5b0c261a5498c45b180aa11cc5084055872625242d88b5d0d5e01545af871b1132225444e87a5107e453c39e87ce80ab28442d8864100aa2d843918b5b0d2616dc1c982690f22211456447918d7e3c6c25c8a7880ab0e4c02a45b18f322d6c2d88b5f11a22d8476687908b631e645ad85b70b622d8476693a9159116c635d85b707261a8431593a90b622b2411082c304da225c44d87b90e760c841a68be10dda1c9426896a908b91e6635d85b70d461e645b0862325b11e663208b5f19962842349c6a10d2619041c98b6100aa58ac3c8ccb915911906351864116ba1aec666464187264834320877396c21d7e73c8a108c8322548a788b714f245b450845bb88521184318445fa82227c21d8c8e501c3038422f8b9681c3038458f83930b760e2c5458a2327ea491444e920d172623441d845bb9446038458f85bb07630ec45ca45bb88be01c45cb445f81c235921d8c43916ad08164a385632f050386ada82732b0e0e241c28a8b14462b6415f834f172e1a644ba91570c82222444787b10e7a4dcc3ff8201040a)))) (q (q (ReplayFast.packedGroup 6 0x4462c80f11a1e015c61e814700c20304061821b024e33546858cbf18e6005c4878cec80c300d43e880f11a1e004462c8041009e018404e813d19a902760088c590082013c3e8803500c208e40788d0f00ae30f40a387df0b3a342c04e8c1f1afe108468d94d3027d02760788d0f00ae30f40a387e10ea200d42258d090162033c6568bfc80af00d43e880f11a1e1f743b7801118b2010402785750ae60374396805700c205f409e8c1f19aa020c5fe80cf035233b400b809d06dd06a60088c59047e22ec65f82911a01015e02d8c8b0fa21db43f287930022316402b80c10176030c66a8bfd1a16005c07f8ced05ba0cec7fb8ca682fb004462c8041009e018409e8cd502fa0a54680417d80223164a4d831d027f0a4c65f413d8492092c43c40f180b6322c3e8876d002231640788c3d01ba124cab44133893e394a093c0bb02fa2ff2078c0350fba1f4402d8c8b01e231cc087c1811a2503c63b7801118b2010402785750ae641c4071849b093e043c3968d171a120c3c0458c1f039a34044ab8cbf0526467c66a8d1b0182092c030405b8fba00d402d8d1681631f443f2801118b2010402785710ade104c955823900c202e40628c1f19aa409ca598d1a80bb32fc6768ed7194d016e0088c59008215d42b981ad036e31cc60f80e3016100460088c3d0ff6016a008c05b035231cc09f805d1a0a00d42ba857301be06bc60f803f01161cb43ee833f1a1e344c2a98011264220ec04ec413013a342a008c05d1a0a15cc01a805b035231cc06f81af183e00fc2ba808b0e5a1f7419f8d0f00221fc42b8849b096e394c684405b80ba341401a85750ae6322c02d8c3d1a2e07240df8c1f18e600fc05a808b01be1cbc3ad94b680b7322c02e8d0500b615c4355849b1a2e12d40e481bf097e343c60f8c731a12101405a85f70fb6546a02ec05d19aa345c0d981cb01e2322a090d4e91a1104761d38cec81e30e9468040b181161cb202ec5750ae2017420b80d7019633b40588c8b027e476418f95950472346c65f80f11a1e04cc425879504520c540d88d0081e304fc02d8be901e2049433b8d1e816301740658ced00b602c43558c3d023a343c2aa80ed0472095c6398121194d047602e80cb00b6076c68984d10072511c1c086ee816301740658ced01e2343c058852d0702347a078c1430aaa0c7c11c82571a36047465340cb84ba0cf2058c05d082e032c24d80b1024e10340788d1a824f013c27040f1987a01740278be900be0ffc68483b70b1243ac653833b0f1e1e14b31907b0532307a058c4d100ba105c0658c3d0936207440a8793105a1fa40998d1b0162017c1ff80f0816330f40ed85730ae202c41f3805701e3342419d83b7272e329a065c49b01ae013c09e861b063e00646768d1b0472095c653811d1a1e10342e8813280bb032c078805d0936322c6858d0f0a5e102406180b19a1e0bcc645405d80ba307c01f805b0d5630f401880cb1916342c0788d0f0a5e102406180b119da013c9e9804f2a7a1a1c68d8245047e329c9b48cbe80bb032c64580b119da0a5402e40f18196322c0588ced1a16016c5f481430832049c68d825101e20492128c4b51a2d049e0a180c300b6013c2ba8573049a102c0938ca704ae00646bf80cf183e2ff401f802f279e020c424872d01b60492093c24d00b600cc42480ed0d5631cc61e81218ed60cea065c0b119da016c2b8856f0196343c20c85950092213c68d8ea704ae32fc653811d0d5630f416f93c2823b00cc2b8856f024e2124a5987ee8197034c09f80b119da342c2ba85710196565400c8cbf0472097c68d81332746212a065c40f023a3422058c14104ba02c4abd80cb1a11047622588368197342c43a885e8163342c0658c1f023a02c4687411d9a2e12d422580f9a5aa3422058c0cb183e034c64580b10282342c02d852f01f230f468b92bb05ba06fca228c7281f3016c5f486ab237e1a9417784c30139016e02782511a1e047465f80f902820484682805b0472090411e8d1b19aa098c18f80d30196033c6858c8b183e2ff4297927480b7016c61e80310242341407c811d197e010c1288d0f061e013c2ba857104521e6c12a8259065e335419e8d0b0812219c3a1433d882e035c2d5432f81f2095412c830f0aea15c408e8cbf04521e5402d8c3d00620484682832f1a02010c1288d0f009e553c685841723b20e946454255861e15d42b8811d197e08a43cb878f0242341407c814104a2343c2b78ca71d8a0954204840d1a16346c18f826119aa557c13f8bfc84ab0c3c2ba8571023a32fc114856f01f2016c3ce88510f3630f401881211a0a0504021804f0e8602c42da822b8b7e346a090c0f9023a32fc0908c3d01ca095411d93cd194d04861288d0f080a047465f830f0aea15c409087e50f3608aa07cc11d197e0944687830f0aea15c4676823f04521e5c3ef80f9187a0cf4682833f880a048219ecced023a32fc11f830f0aea15c411487970f1e03e461e833b194e4cb41288d0f0f3a2144099802b1a350cee2ba856f05be083a07cc2511a1e33b418785750ae2047465f823f04521e7442881331a362fa412a8d05237e336435f80f884ab0c3c2ba8571023a32fc114879500860944687804f006a101439b8d13031a065c645824f81762ff2099c5710ade093420685be823b0ccc676833b04a2) (ReplayFast.packedGroup 6 0x4a2c8318e9100624294a2380d7215e09343a19343105a58e4b1494f50afe18b42e1411d9f3658e2087c0e51d2212d485284bf21320ffc7c5849b01f206fc0e58f41211e0bcc06f83a5252640c406596392721039626084bb1a46039417f80f481f302d40e48e1c81eb072c8be405b880a10341ff805b212a42bc84c9439054e511cb1e846c81e3038c02080c327b503260fd856681634dac70e409d813a150c84f840b0dca42ba04ec14d09de12c43729099080242ba002d09f1b6e052406987e3000a42bc4c085b50b2a426484a90a5087a4f1c7488061831a42a2002c7e3213e36dc05f8047000a3f5c030809d214a3a44a628eed02ee3d0404280b1212a103c84c844b035e3872058c75329c900166db909f008e02c400282fb21b6009c9e640b18ea6427c6db80bf008e032420c9095087a02c2064d0990b6e348c023825d0846032474882fb259a372c35f87450b22245a064d0a5213e36dc05f802f026a4374807844b05263872058d4e31e8205ec85440058fc602fc74883f90826103c85290952c7204d421e83d511c215fc00294bb234e0904807409d8fc602fc02383f9048e0184852813517d6236c70e80431cd901861fc84130832426484a83b5087a582202ec58b2e8d016e1ff840521320edc84a4057826a00c420497e48093095c024404f8496030458b401180ba016c6878133002231640278c3d01ba015c682852d11b21de4a74813b07fe342202ec01118b2013c61e80dd00b6343c09988d90ee215cc2ba801118b2013c61e80dd013a010439780571a0a032420b94a517fa020c231405b80b603242a18d1680b7032402d83db183d016e2b98575002231640278c3d01ba0274020805b17fa020c093405b80ae341406494b9004a4a84064404f80ae341406484170162051c0278bfd01a203d2027c0571a0a02c40a380c9009e016c66a831f1a361004a998d0880b7013c02b8d0500b6346c200812080b703c4058814700ae341406484170aea15bc02e876100b60064030825b0f2e329c3c7820c80bb03c402b8d050162027406484170022316402085750ae61e6c3c9806101aa03346458c1f0106016c3ae873101b6567c3ff811c80b7032406697f3183d013e07880b1013a004462c8041009e03e43ca805d19aa02f43a1882d021e016c68d410f81e2208202ec0b1028e015c68280c9082e004462c8571002e035c2ce959504ae017207cc0f1016202740088c590082013c2b8856f10961cdc05d80bd191633542ca822a81e3015c68280b1028e032411c859d19aa0924125824319da346c653858f122d02c606480571a0a004462c8d0f0266344ca998d0907fe02c40c687f119161de483880f081eb535400c40c981920276018802f013a30f2064cd1701ea070c06440f58192342c0088c59183e043c61e80dd027e020c5fe81851a25032663980f9010a2ff40be87650efa03246458d0b00ae341407a8d0f0832179432f866b1a26065ca748c3d1a124e541fe8497027a201468b921b22ea14ec279963502ae33b41d1866c82fb0324645801118b2038c68580c301ea343c02b8d050082013c3b894710616126c96a8d1f1a121b8c1fe8ced06a61d0207cc0c91916004462c80e3008215d42b9872f0e661dc43c0830b0022316407185e50cd6179c0a98155239e493427940c980ae341407a8d0f0832342c0088c590082013c2ba8573029603e463980e302fa2ff401780bf010a1cbc0d48c1f0192006411c874107fa04820d4c01118b2038c09f417d8322344a07cc0571a0a03d4687841901f2126c99085471a2d03e60088c5900ae34140bb8c3d1a1604842b9857106e503d607a8c8b01f230f40088c5902fa038c401417d81ea322c07c8c3d026605f40bb881918e505f60088c59008215d42b988d90ee21cbc017880a827f015c682801118b2010402785750ae61cbc3b8844b0222342424d92d481f3015c682801118b203e468b801118b2037401880410aea15cc42e87710e5e344c0c88bfd0106021460f81c318e504ee0278d2c8267015c682801118b203e624d849f01f103d6685852f0186102402b8d050022316402781e10f061fa409080b18ae615c424f83e680af15cc2b7805701ea343c202833f07a230f405880f51a1e015c689833f187a004462c8571030231cc071818d191604cc684813b0a5a00e41878197049e530a099d4cb279204ca09dc05701ea343c19f8c3d0ae6344c0088c59030231cc0718035008215d498b8ef5183e2ff404581278e5e5fd207ac0f51a16049c64580d5110e344a093c12719da1b8c68f412781ea342c1d3812719a903d602b803500223164020804f0ae615c42b7840307a210f46898bfd027633b40c88c8b0186347c36f8d1b049a03d209ec01118b215cc2b8849b29ae34242588d16827715cc2b7805708060f4421e8bfd1a2604ec0c88c8a82770e8406185730ade015c20183d1087a2ff401a83c500223164020804f0ae216dc07a82410496091c65f8cd50276329a093c8fb1a3d03c60c08c728163342c21e809d97fa065c689405b8dbe347a02bc7e50fba1f443cd87590eda015c1fc805f080a100c2038d0f1a16346c02d8c3d00c203340688c1f2fe62ff202dc76f00b501860088c590aea15c40a3855d252e33b4bb18cbe80b7004462c949b01fe0d3c3728cec80af016c64587dd0ede)) (q (ReplayFast.packedGroup 6 0x3f5c8079031215e07d42d4817900ba44741458606800b0114776804100523a44018812900224294029909f08121da491587630ede016424f9099093601248549293000a002c125823d215e403c8cd919e80a742b402f909900a63874024852d008a3bb40148e9101ba016c0308f8b2ad21d8c77a80f480c30124296805f21321044a21405f809214b400890a5008a3bb424f90ad00b2016e2298011214a00a474896390926105ca5290a908de48a406a918b2bea0672029d0ad00920044029909900b606dc949405b802242940228eed093e0334296801100523a440228eed01f24e3a029c0490a5a00440db93172525012600890a500a642641ff80291d2201240228eed01ba34ba029c011005201240298059808a3bb4014938f1d21012600890a5008a3bb40148e9101ba04a4020849b093e426402481010ed20164a5d805a80b3011477680291d220374094804902021db440f8011214a017c2714049802242940228eed093e426424d802925aa58e2008c0451dda00a474880dd02520044015852d00923e2c0588059236e07843c187850ede1d9442e949b01fe11ec34f82bf06a2505c83187af0dca0b8c12390ae80b300ac0248f8b016214b40228eed00523a4409480310082540402c80b5213d016601580491f1602c429680451dda00a4748812907fa102c84c90af03c21e0c3b7885d2936126c02c404983ce00ae856802b00523a440228eed0092017c0308f8b014a4e4c1a990630dca42bc027824101c902960308f8b005600a47488e1d014a3d040e280c681eb366c6db40c79f1600ac0148e91008a3bb47da8b3b221a36da052ccab27290186030802b008a3bb40148e9101ba04a40db8e1d035a3d049d094b680c3018484f80c3014a3e2a024c049014a00ac030909f008a3bb40148e9101ba04a4020874707fa4a7c84c40a580c2427c05c809d836e3872024c061213e3e2c061802b008a3bb40148e9101ba0104b7283fd0816100c84c90af212a12c4440402b80c2427c0228eed00523a440948041005601f41fc84190826108484a9099215e123c24a90a9013a2174a4d84a1061e0124052817b1e8206446db8207048e09047eb89e7201d02960308f8b061e42bc84c9095213e011477680291d2204a401880410022029480789e71fae091c144848a814b04a401880410482534c2458765051219c407f409da15e427c0228eed00523a4409480310ee21dd43b2804921ba256c052900f1fae418c0fa80ff05ba436a002c1910009012606180bf01ea3e2a015c061213e011477680291d220374094809d2642126c0888775009200ac9a94049808a3bb40148e91025200c402080470dca002c85780c508163372015c2dd008a3bb40148e91025200c4020906322d6012400580c5049248aca89840b212a00ac857409da152031c7a08061213e3e2c06190ad013a275c0e2908e813b018484f80451dda00a474880dd025200c4020814d2c6a1b9404e8113093642bc84c81110eea48ac2258239049638746bf9030818f00a40a8819d1f1600a47488061213e011477680dd025200c408e849b02221dd485684b12132112c31e8e1d0472031c274411d80523a440228eed2c6a0474af3928b05ba3fdc8b5411d808a3bb47c5906307460482030c029083a018408e81db28a6067208ed4d91f15018603090c921510186a9380712cad00a6030802880b74b5484a4029a15a01147768f8b023a3d04014852d0162530c1878773215100a67c58127023a3d0485481971b6e04c4852929300b601147768d230266126c24f90992a9a104435d83ef00520efc17f90630dde0e9ca2390308267021405d802f008a3bb4095804120e24e1c3b8877509e2496c9159495055a14848188071247504c604280bb005e011477680e3214a04ac020845d2bd255ac69294c303c2127426a81310f06540484a877b08760f1c0aa81530e5a13cc13482c30446080c0f94131a14a0114776849b093e4b5484c4127a15a049c29d90a8824f051c0228eed1f1604ac09390a90302065c7a08db7017634940f0849b0f0a4d0441d925b212a277484f4127a1523e2c0588147215a0114776812b1a4606040898f41213204c4277934110760fe42109095213e42bc01a82891fae049c831824d074e0e8c0789031211e0c64148900e82633e2c0228eed03023d0407190ad028e044c84c84d10256126c83887710eea065c92d877d0fda36dc04288f9292a4e1c0a9861d09e209a4290918b2c42425472989dd2c325bba093c6572799016618780451dda1b948cf805882430c648478a83201d04760c090a8821f02c47c54045808a42b205ac54f215102c605d80b5016236da082c0c308120bca07cd4a32c7103d60c88db681970644854404583660112029d4e92c7101167c580f900a614b402290a52526016c07a81bf03963d0484781c9028204e40778e1d074a40c412e80cb01ae0c7c2d59095215e104401a94b70eba089c3a4900f048e0ccc4f38fd6808b07247c58e1d008a426407a81cb211e0e9481880170896427a022c14300a614b4022953480a701147c580f5037e3d040e48e1d126604c474880530d5503968078293206101167c580f9093612d425f84c1214a426409c804507fe03947488031021e418c090811d11c6137440b83570209048685283ff008a3e2c09c852d2526) (q (ReplayFast.packedGroup 6 0x4e0c2db831b07510cd611f8393070a2d32199c23f065e1c6c358838b17750cbe44e873d112a453c44c883f0f4a08fc1c58385139e04b45a64087855e184487088a322521acc1ca83551132225c98c87a5107e1ee432f866325920a148ef8325017e4e64043901f277908fe37c823f071a0584197934703f50cbe8948319912a1ce465e423f8df218b43528319047e080c87088a30b6e0c6e1a687c686330e146658611165e1ac41b892e8847f0b243528ccb0c22414411f8b3900da2c8a18bc31704d218b418c8b4d071a1a9459183712692506444185b7226244a40fd835f0f8e45bc5974319870a0c5c132862d073a561c0b0820307064384abb88a322520e5433d86830b6e23ac477834d04c21ba4296872a862f09a418ac2af0c220e2418b93ed0d660c540fd431781922d042308b14862b1abc358848501662cba185c89b2ed90a06140821c85df188c17794e926390bce39180710c421a8435e801306ee43dc37342ef8b8e16cca1e91da855b032403887230ba61c0c108801305334efc20c8e30813f027c44c42638a6a002a064c2630e4a4b6c06484a680d711f4350887f12f6526441286ad0d7e0824035940513d90a4e5c58b1c84c7147c14c82ad0e4a21c413196df052620bc50982ef08720abc5368c69165d0bbe41788b114090a4e392887104c65b7c50980fb0d420a4c53a89e9001e2aba149c29308fa1ac443f8827104a20ac400924505de2fe4a028a0c85df1f3c8b68b4a85331c9414c82d583d20322156c1e90e4a032214cc87104c65a2c2148299021e03ec15682d5072610e413493051522542c8a442d5a3f22c72156d1f914410a9e1c984b885331c9428f911285272ee459986db14690a266d5906c850350a4a01912c84c7284c39296dd04c64b6cb6f87250a261c9406484a701c20e4c1448439179a0a0455042898726278ca078a2e85031b6caba8b7084c75b7c43892db04c61c9428942638e4a29bc59c8b3d0a3e1a846058a070bda17d4acb9577055e121455e800b25a24ea411a839f2232409c15440ffac920f84aa380fe84c30abc44c889d107e1cf48ef95f123dd096e31a81370682289a12bc42f27fd095621c84a6841f083c140425187262fc2095c7290255093e013802101e60072126c27500350926214847d0d2e22b437e8151111622243fb8807088a584424c42458d7a1a9a11fc6c50d1508f629e8514847318a432a90692e05023604692a084631a9417586248457173c03d80770c561c9c33a83e90462006a0bdc17f02f508a6037817c84475b0c69596d084370824a4c40098012298a106c435003507ee0fd8b0503ea2ba4b648af304062c0c4688b0115a20ce456e41fb83ea2ba41018b0303d207ec57d41f595ba0834582869703ea134c9698ad0841b080c58188d116021ad42b880fb0e461884b3e851d06062b745308af315a22b0434f82c1258507d657d81f515e6080c581820d25b62c12106d71915b907d657d82031606146cae68ad10cf21c4458281f52d25080e56e8203160a083444197148407080c568420da2621c7c1c78393158247f45798c790e321ac45744203917e10e4b458ac083f707ec579920315a107ee0fd8ac103ea2b448c2969311062ba4898871f071e31e20fdcad103e607d634b8adc83e753ac26c40c989ca03220e1c6370c7e181a0dfc129006106be01c856c83531a949938649120d00c60208031253902ce0598449223e09c413a82d5245d069e39480a70ddd068e38083e0830b395c79784931e5505f62a8872a82f706040ac4179821606920a2c14529e5054e0fd856c827f09040f88224827b0fdcb37413ba57a0e6495d40a78e52079c095846b08d2013401c81e9014e17aa09acc291c31029e31480fb0c0617e4053813504c209741299783054607349124135a59a04d40d0819f01220e349b58fe0826b05840e181c50fae0e3491340a78bf203ec18d806f259a0fbc053802523460e340b0819e80cb01947104131a5b607a439484d109da13ac2a7855301b2146c09881350b72111a098c4d126ce1ac409880e10a164584412924b09460f8c0378667174d04c69b384d10b72111c32c85b70b9620440984135975a0c1c5c68877177504ce896851882632f4c5f18877170504ae2b6810f0ad502f606280bd1b89049e7268f708243230497e81f72aa503260f38527019104762a7855703f5044e16085a4821f1d5c28d810f01c21dcc2a0853b0a7e146c28f8b7303f64cfc59f8a41264e304455186db179d043e3ab85410a7607ec28f87730a4e0c3cb868b8d227e470c2e5972682070e3400240ffa80258a432c40f98c8a0a3207ac487078503c633d915e81cb04d445440cb872e43e2063c36b24dd02d631c87b281670e7c3e640b183d20d22052c2c90d850276016886880131a240044061a6564b0202fc33507e101762748f7e80b71fe48444059833a57d40d34053862e3aea024c2a50cf61a0c2ca86e8808b04ac07840298d7a004c3754011833e0be40d14005800a043c856809d000a02cc0658db6800b004485280451dda00a474880dd0092014c84f929321520014269817b03223d046db88d90ee2496c22a9370800b011477680291d2203740948101002242940228eed00b2127c84c849b00a6427c20480291d2204a401880411a461da4915800520c6040c11f8249049a) (ReplayFast.packedGroup 6 0x1c74b4a8897112a2bdc403914f06be1afc1b686630d3107e63ec871c80d75a2c035800f04ce45bc24d8037112e225440391f705260e2c03884a7020235b40fc4293912a47dc24d803704f629ba133c06b001e1ac424d83930e3a22548fb826704f711fc8b084a68447116c227844d0446546a133c6b107261c7444b8807093600dc13386210e4659f425381f91539099e0a786b107261c7444b8807093600dc5e684a703f34ab4070414f893600dc0708b4f094d01ae007806b006e044eb8680e0820322fc0178b4a8133037cb88810080d7126c253929508f6134c3588b4f2c9600dc0358303147e26cc5e6406b806e281c4d98b38801f126c01b80c908ba099c04c814f0606129c007806b14722f0c36d8b3680d7126c064845d04ce02640a783030e46129c00788d110fe01ac4128b4102262f5a007c0370192279454d8aa5001e29c20a7c49b03f2126c01b80c9094e20bc51c8bc7087209ecb118b368133099c064845d093602640a78293093607e60fc84a68527032422e82ad0c461a8424d8037094e106c1dd9295052600dc064882f04f6208c59b429381925a2c5a2427b806e03244178af083f300dc064882f153507660648a0914e22d14abb8abe829f00dc0fc86c7254d0266064849b04ce1a8404c827b0c46106c35f92c72316064c01b94cd055a07640a781cb024a4464840414f819202648c5849b04ce00dc96386a1299a064c13d82930d9a175c2ea8199029e0064056852b03a10a4e06492a705321bba13dc6bf0c461b3ca5f897c83b31afc01b80c928b2049488c81412b010266963918b03260e2401b80c90d42533413382ad0c46126c37981f90b26068c1ec8a1904d609ec0ec82a5013256020ecc03701920d8c195852b03b109ee24d862304ce00dc8c5859303f20f641c486f303460e7c50c42678192126c253845d04ce20bc01b8a390872190459b42678192126c253838b00e2117435880c9006e2f1cb27838f263e27ea12ac69d0cb502660648098810f1bcc35086bd0c4900deb6482c704ce46a412a80c908da2b0c97c8c550a3a00dc9d38985052617cc75094cf1362021c45f4037ad9200dc28e91a904ce095497c80c908da426a01bc255058e099c06496c91586315430791a925f209ec5028a6d055e55dc9f68abb0d5a1abc1e582ef006d09ee13380c92d922b0c12a82c723524be41c9937d04f60fca163cc55058e099c8d496c916650b1e163826723525b2451a42c78f6a099cb64830684cf126c25382550d620b1c38c8899107e1ff422d8267169e3e449fb93fd07c616dc39387b514510b1e12a849b094e099c8d48fc50f6a28aa133c49b094e09548d4826718aa3f14593426798aa1ac412a849b0e3222643fe883f094e5aec88d93f707c612142db872684ab5b2428e80c901f60b1c12a93a7094e17b42f983931d421c7c34088990596291c518826727fa0b9c52242cb8a3a5b2425380fb0f6a0b1a12ac51d2d92032407d82c708ba032412a89e5252a28c212ac0c907260954554975517650b1e06496c918aa28245968b450d6218441578db127d902668c18098858b1aec177428585d60a92135c6bf00fa01e42eb83610dda289427742679f4e115422d8a1c847f140c2a5420f84d2116c15791df0c22218c436914f0f42596c39e925506da0a14213842d08620eb416382c50e9a23e20ddc1430e6902ee23d869b23fd028e17e964480cf115403340378712083c043823f0de60abc0518087047e0abc308826705ba55dc35081bb01760d3455d8a250b6e116c01b4267847e03241339129113220fc8ef838b2bbd099e1c58a56847f0abc3088269260e11cc21c938327fe2114aba80890b7a0ea43aa83ac841f0e2404382af07260e541fd83a3071606ee37986110146295c22d96c327da2194334925e8177184435893ed08c22ada051c6112752029405985b70c66219443087e722624cbc8b78a6c810f08fc01780870872028c05d80a3010e10e411f845723be218c39c82ca814707ec89488950e7232f41674087837607ec18a8611055e1acc1ca91e72252226441f91df0816227439e88970f721e94abb956d010e4b2445183ad0cc609ac133835506a6030c192874124b61e3c051820e862b06ec167c1fb225222548a7926d2aee00bc11f8b4d23662ac20ddc02f047e0abc30881bb08e618cc431873901760b2e90e82ca837716dc11f921d275206ec58a42cb86e2455a0ddc02f1cf20e4c134914b2706273c5f1920d0f3e21840dd40bba43a2d32017c2af0c220b2c1c98269260e11cc8a5843927064ffc1d683a910c2022405d813723be00bc051895d2a850b2e1659623059e03241578b412d82218441f913122de2cbcb648b3908520e42167c2cb20a22c52165c23f03f644a41ca8899112a20fc8fb91df062a0b2c06484611682117462a8bc324f656cc5d78151059d0b2e2538b150a16586c35e82cb0e122dba18ad129113220fcabb80c9055e2a94b608a80847f08fc18d831503f655dcb4a8ab1071229ca18ac32f062e0abc3088315260e11cc8a5843927064ffc01785b710c20ea41d680892752477c1a080c3026e028c2058751203e4ec411385a313890c5618a831b06650cbe18d839503f60cbc199d05107190cbe1c9831486370e2c18d8203065e44a218dc3350d4a08fc18b82af0c5a41441998b4d08e6))))) (q (q (q (ReplayFast.packedGroup 6 0x13f4085881b034903ee007872b082e1c0ca1486f5103601ec07f807d06d20404afc8411082e1b2c371938100f601f41b480ff020203d437a86430c72181c370810301f61462081c6f502d21414265883882031bd403d8433086a132c41c84890a1e140c0bc40ff801e01ec03e83690dea1b5c1c6923f02d60b443298279065a21540ff809e81f7003c20b870300fa193c394827304ea09c440d9363071a006c244852b1d29032697e813c813f0f04244820c810f14ac889407185a657aa031c00f13fe021c4fe860d00c627dc03889f32d4e48044fa4071801e27fc04389fd22de225439c80712d39021e4f7800f010e27cc04f969313fd027e007807113fd021e03181e913ed018e00789ff00c601c634b89f080c7003c4ff84d913dd0156007810280971c7444a8739267644bc50b40379e2a3ce2017c6ab039d003e02a802f001e00dc5178a2100960e242f88a04809700dc01780c900aa003c5188a2f00e228d402584a680ab00bc01b80c90d421af402a8a3900c628fc18180710e462344503838b0026084401486e7147a2854070839313c622fc8b3834d0b6e59641e690df0a5e160a031c02f006e0154b458a0701c200bc1c9806280d35b0c159822280c700dc0648a39142a183c38f88990fee018cb6d88be80c700dc0648a3908c2109c31840558d7a00bc064805508ba018c0348a1711622822031c0c908ba11f435e86a113ca1a7c0318a47060601c439188d1055a282400986e7148a22fc50b82c10b6e15c435795b080c7032422e89e508fa18b40318087013e4144504844300fd027e064845d0d3e1a844fb86b32252225c9a7857704362912031c0c913ca1a7c23e968b057a032450483932c7e1abc3598a45016627da02ac05500c6142c35e86a1005e027c18180710e46234417980130dce28a4501883d0b6e0e4c2cf409f805e5a2c515802f03be0e4c501406380aa1af401780690a1622dc5018a2b0726077a02ac05500c641442ff839301665dec2424063805e018c1c9809e80c700bc031809fa55e27bc4de89e080c700bc1ca968b13d9015635e802f00aa018c2ff8395072627b2031c6bd00aa080c2f88a0080ab0e1c3e4404b8b76203c45f402f801e00bc0258063013e0e4c8aa839304d200dc070836d0cde20f402a409fad162c9c58e8a6b11a21af435080710e460ab42428013164648dc04f86e680c700bc025838b00aa01c401b80e12d161bcc59383931a4e5a545d280a515c1012e017804b006e0384285842908c2053c1c8404b805e032422e402f805e003cb4581010e4600dc310967d01f60ab407f80710332012c468815f14fa29bc54f8a95153a18741e6826900260e4c89c80631ea23a6c21588ec82bf1a84064815f041e1b6c4798ac30b6e1af43cc420f806e09445e5415f8d4200dc3798b1116562ce41e686bd04120a047f24101ad1600bc01b8101167a00dc3da8b7082030abc017968b020200dc0af894f12a62c440d5c393041d057e01b87a30c22057c13496c310c621849f687f522621abcb6d8c07090a54a459c415f884e1844b61886310c244c438c866510ad040601b80c916da2cdc21c8bc6805f00bcb1181aa805f00bc23e815f255e4584414889b072648dc24282c511a2085c0804255816612120afc02f040606aa03fc39f241e08bc03f815f015e4572101c47d0de64abc8b083931052029418541d984c248320d5c02f0356076430e82028437188c4da4203801e086c101847d22c220a444d88270fee4abc12a88b71061095646886bb04a9080e23e91611052226c4079129040509562148255072a2bb212ac38f0192131c731843f07260f34080421b88fa4584414889b0d4a188c2dd967d246e1c8c9528a5083b306ac017847d22c220a444d81d9043626f40fd92370b760a4a0ecc1ab005e4abc10b81d9055a16ecb458a64842f11f48b088270fee0f34a4c827d2e3907661ca81fa835700bc1338255001e09ec10b83890356032435e8283284e1a7c30e842908fa076425581fa83b3032415682ef03b212b45ed4217805e56d410b428381922a941568aa908725a2c0ec4255ad1615bc23e80c9050629c455f86b304a90a0e34d856f0db609a448d8a5e84f703245738a972aee2ecc18182ad165a1b6c5d74267871600bcade8217819201c40d587b5168906ae0648439125a24bc55f9129072a0982017c1ab005e085c2f88a68842f003c0648ac30e9606acb6a85fe83570e2400780c9158600bc35e86a108fa1f240d582d11cd229620d5c217035605443c8402fad161a7c16e800f01922b0c23e826705820a6401786a10d7a01c4391801304221cfc1538b7c805f0b0434f847d005e1cfc5c0402f84d214d4308827b005e080414195fd0f3d00be01791db0b6e11ca14cc26705ba0a6446882c5005e2dfa14cc61704d215bc2ee427b872655d2133c2dd001e0324561847d2ef612141628b1529ce02cc55b414f907e477a035c08511d9003e007806b04ce053c13d803701c2126c2538b4f08f60ab41498aa1167a45bc34f9623112e4d3c57b4293855a0b14528427b89365c1c253414f8d62126c1c9871d112a47dc13d803701c2003c133806b006e4a540a782ad1541099e007849b094e00dc133970701c1099e24d84a70d62134c5a7970d071601c401b82672b6a2cf2133c38b00e200dc51f839304d2) (ReplayFast.packedGroup 6 0x360473e87a8801f003c114417d801e05f21aac00f0f8d0166007805886a7003c97840c7801e031a1a8c00f1fdd0d260078ade8683003cb36433f801e3afa19ec00f2cb90cee00795c48673003cae14337801e470a19ac00f24fd0cce007926e8663003c395432f801e2762196c00f13590cae00789a88653003c4b54327801e2632192c00f16110c6e0078ac6862f003c57c4315801e2bba186c00f17bd0c2e0078bc88607003c4df42f3801e26ea177c00f16690b9e0078a7685b7003c4a142d3801e24fa167c00f167d0b2e0078bac858f003c5e942c5801e2ad2159c00f15fd0ab60078aaa854f003c5ee42a5801e2d1a150c00f17690a7e0078b7a8533003c5df4293801e2f02148c00f16150a3e0078be4851b003c4694283801e233a140c00f16a509fe0078bd484fb003c5f3427b801e0e3213cc00f14cd099e0078a98849f003c551424d801e27aa120c00f0a4108960078b848447003c5b9421b801e2b5210bc00f150d08460078b1a841f003c5c1420d801e287a101c00f148107f60078a3683e3003c52441df801e283a0e0c00f14a506960078a548343003c5584179801e2eea0b4c00f1699057e0078ae282b7003c5d1414f801e2ea209fc00f174d04a60078b8c824f003c5494121801e28b2081c00f165103ee007898881bb35cc068804101e60e942c08d8312b903468688e4502ca03cc08081570efe1a1c121904d0a5e414a05cc0b901a2010403d8fbd1f7614bc7b140d19d963b242978eb681733dac7f5852f1fe102166b990d11af239140508127016a3b1c7918d9d1fc6021404c40b584860e946c98ebd00821eb2050cdb91dde3f647c690331e8642c4121950c813b003c1c68002812b030462e824b091500b60168277079e0e0c219843505b2006a02fc05f1ffe282c2978fb32099017e91587410f02496c0ab90a70a5e363c7928f2d04fe0282026c00f16362ca45a78b528043397c744852f1d0d000e00786d70d961bd4346800302fa1cac0b181e70341007e842908708963852001c6f50dae1b8c3708729009a000c1878363003e18ec322966b0042121c219833710720cc430383290242430437a84330c0e121c1d9805702b20a3ca4b81d680af16e41fc84f12a4a058c0c89571031a23c487e8ddb00be025402b8d8d1b0a35c46bd8d9f011602e449d40959e723b947438fcf2012385c04580dd0129015e0648ddb013a3ca4767900d1f62402c7008e7526de091c3be8056813b02d404e40c981923b9c0948e88819304bc98040b5848208ec7ea409d817e1cdc11289f903e237f202fd087211a42246d78fcd200e3e3c09f402180061b8cb35801f0c8a18ec1b187290dea1b2c36b8021099620e42d0805f0c0e143c281815901a6468c0d2405f8006007c01086f5099620e4244827100350086322863b0dea10d413a8606803f007c00186e302c60134370901d004206e40db925280430d842a2966b0afa18a465c80c8803f000c371966b02c61b5c394804d0dc240741b083630d96056400f857b235a4dac05a401f8e521b8cb3581590dea1b5c27e883906620ca49124003809a1ca437186e10042007c02f816b206a40741b597c500e6027427d93d506fe072c0dc86290005013e78c88e8800718b427892fd2346065c9b583dd21b602047228df121a2034402780ff1dc603ec6ec80031bcd03ee72281651d963b2475b80fb1c8d03fe6eb8eaf1a8a3aca027ce45008202640278f1302ca3c5a027c0411e6e05947938e550082124c0b2804f1e4102660208e7101c6056c3bf87810d0e236c1258e6b1f723ef4249809881a339c48688df11c8a03440798101008203fa080ce5d1e3a3d4c7a793591ead03fe071815b0efe1df493b86870f0a3e240f08fd50486414c82684d31cc103ce07f8ec081a3391406880f301ff3ad47818e4f1df23c1c07dc0df26b903ce0798e2d1bda3d9c71a40f3ad9e3cfa001c041007e000c6e88de526ba3782068cdf71e3a5b3c760407b8496519200fd7c5257618ec48980470282040427d84ff003d017e010816b0dc2013480e802109f60dfc0dc84fb05ea1bd402f4021af8a013437a86cb0dae1b8403d80d1004203cc81a824f09ee15140dc8253244903ce37a97c5008e13da010c02119c1034603980d10046468c07d80d10c5201ecbe287290dea1b8c07992bb0c8a011c07f81410c0e0406283850d0a1e0564b5186f081e718a402692fd27be0a84a148253291603ca07fd7c500e6186c35b40fbaf8a1ca437a86cb0dc603ec3228047051a0a44186884125124e040ac850709fe2aca07dc0d1004601ec3148073009a1b8481a92fd234650a4079868f03fa07040e6851881e71ca437a86cb0dae1b8c41c868b03fe094ca6f92cd02920564282819c81a301ec31497c50dea0b6c41c8487013e006c3038645015e493c151806f288101ee068827100f5034602686e1203a4aec0a097c5008e1bd436586d701e618142fa828d051e073a03dc6f505b620e4243824c809b1ca403d804d00e611ba02fc0e90339013603d864f0dae0134066805f0f820ca4193829e80bf01ec02680d5019a03441b186390c9e1ca437a86d70dc6056405a833100be0a7a05ac4890a0a5bca03dc6f52f8a01ec30280b5020101ee03d84170e52104407d86f52f8a058c32186390c0e03d407f883904ea132a07fc6f50912)) (q (ReplayFast.packedGroup 6 0x1200ad34102f5004629686bd0022043424d812f002a076cbbc9113003e1bbc37386a5134244d4208846f21ca033406b8073003a0c3c0a2855f1d51007e008849b288e002c060968d019a38f41d290c3038a008200ac0151f5214b4008810d003e034c12f88ff036e511c2a2841521e2023c71e401f802204bc24d800b003e158c88080c5222606dc0d68e3d00433d6cb588cda803f0044086919320fa06e4b7540158022043435e849b0dde1b9c33d86a5134219cc35191351f5206dc0d681b9002a00760978041222a439471e8f5b0016103401a80b701c6092c9544015829204bc086804725760fe4208830f069604548dc87750ef2207c26f8015222a439471e8ff9048e153200ace9f0316426a008c01500223c3408d811f1f52007483e810b12823c3424d81cb037a12bc003401d80220054786812302364aec88981cb2ee1005600886bd1e1a046c35286e71f52005418f800b074a430c0e59112802b3ea4885849b2ef2041488040119e1a06cc8894007a2163d6c75480df21ca591c20293908007134c43940018006000437a86cb000e004428084fd046203a40ce8015103605f200ac0030dea001c00884fd01d21b8c36580010a0208c40ce936b10721b840be8015003a18b431486550dea08c47c282ed1cde37c416e84f10b5a0a8c0e58d951bbe14a42cd872725aa434400f803100423a3a018d46500f653b2010cf3f288a3e2200fcddf1f0a39bc6f88021006e02e4af28ffb0ed2022c46d8e1a803b18ec32288f4802b17d42fe88f52039003e0e9800f03a1004636b86cb00020d7c37a8163059a1a2c481800300224dac0e8401180021b5c365835f0dea058c166868b120615f400181d303a200440ce82fb001d004600186d70d9600041af86f502c60b34345890303a2074c2be82f7001f0a6c14e80af03fe0032003c00f0006000436586d70dc61b8400a8011000e058c21b80230a2a067ca6495bb2069001e37186d70d960004001800f000e004637a82f901d60bfc2408158800f1b8c36580010006003c00a862d05ba1bd4370801d03960734722852902c600440ac881b04620bdc24484870a12230407c83df1be24344003845d190a31740f087830f0e1d643f5801f249e3fcc2cd822b0b8202041258247015637ea00fce711bc6025481f4007a1a239c46f88e4526be3d246fa824b007e1a1c915807b0eba1dd42cd94b701560fdc07f80070062044472d849f1cb1007636b86cb0002000c1af86f50a52058c008890319a50056198800f800600041af86e300721494007856500464a84008c1630021003637a87b70019003e29284368007005400186050002058c0c9818d001e0b348cc81f704ea0072007c6d70d9600041af86f502c609144818015032206341b285450326000c30285fd0bea0d9c16e84f10dc61b8427e81b9036e05f417688c100a2407414595a9027a0ecc00f8057019250ec007831d1c023ca473a80831ff5007e02d94e9003d016e02d913b0a150146000817d036e06e41af83650a8a000c2fe864f18564ad200ac0030c0a17f42fa816308ed000e00180152bf200043658003002a55e437a843700460034287853d06ce0d949eb96650bf6109436b835f0d16240c0ed84f10dc61b841a6805100be158406a846f08225cec615808505f20bec0c4809d0a161174ac18098813b02740508979060e2cb4518975f1761027604e80a18142134c5278edf117d02868508ee91e7a36cc26d8f0a813b25e41c98b2c810b17ec06a846f18565cec1a680851a9e560a042c1db010a142c22e80998966596409f408583b60eac3ea87d30e7244c404283370e35021634b921880bf0144370903503ce0cc2028c0010d96000c00a95790dea10dc011800d0a7a1b5c1b3836527ae1a2c01386e30dc2011c028822b027901462b087ba802b00043658015009f14242a540158a4a0cc40db81b90dea013c929400380021b2c11f8051000606e40db925302f9000e00086cb047e156400a86cb000208fc02880032ae1014637a817d009f18ec3b340158dea215423640038dc21b5c365800103261bd40c6835f0902240c1b282dd0a8a06441fc8002801f392475880151b09000e7758db521563a34816909d017e092c0df4001813a00040b1868f2425000636b86cb013a194c37a800310720dd463c890302c600b40be82fd0326073c000863b0c8a23c2000c6f5013a000c0b1883906ea00b40be837905fa13fc42a86e30dc21b5c32997c505ae3a0446083e121a2066c0cc8d790d9631e448181931c8a18b491182d906d613c46b98001004a02041f7800f1b2a3b44028804f00be122c505824704764002027ced11c8a3d8439b876f0ef6055c0278eac80bf35cc8688d791c8a017a028ced11ae643446bc8e45010a017c02840859c8a3dac75b80991e25014624581e114161e1c7d782271f8100066b983e11c8a13c400d80f507ea166c028845d010a00040f087830ef6055c7928f271e4639549a68d8a800335cc8688d791c8a3dac7b1800100f502166b990d11af2391404280f3014202d47b840859af207843c187890ef61eac0ab818504860ad4a8083a500821c1a028cd7321a235e47228085017203cc06880dd008201447798ef11c9603946c340f39ae63914000816501e63de40808f9d1b32399c12182068003010400080f31d72) (q (ReplayFast.packedGroup 6 0x3dbc5de40af805a02bc51f8e7920a22cf2057c06d005902a6985802c80e701cc28d9667014300b49958883226245bc8948aec80e701cc049cc9b005901ce016869715ee28fc07e802c80a7033c0cf403980722d1401689fb28224cac57e8883226248345ed952927522f642db867d16f100e60168b792416220c8988039178e014c894933f15f9014e305912915f900e6198905115fa00b400283850d822aa2016c039050200b413f974900a500e68288291005a09fc359913f029d008629381e7073e0082016c02d0a5200e4186822508aa11b40504039ad4e00b6016829120a200e40a88293050201cc13f842f285620a444d86b107261c82039c1630071014e899814e807300e414986b1005a0a4439080af1132225c44a87fd2496453c060828100e60e7c04984510152031418681e7039e014c086942f04fd031614986b100721c8444b924b00e605cc0a740c1805a4d1c1484039805a0e4c01c40af84420a4c0168291108e08d413e4093805a0a4414985e922920b14164814f08f612a4086877680e700b4148829307c60f9488f827c80a71494049402d815e0e74029802d06620e5429590c480a70a4c016827f015e1ae40f38161073a4bd490982c5057a1a0c0f5842f069e0e5444c88970ffa1ee44a88323044204340e780a908a20f8c1f295af04f900b605792e1015e05d414986b9061e0c34b0d82c506620e541a7871d112e22743dc873d12a24ce4110810d073a56d4029802d04ee06940cd97c500e63a041d4835308ea5dda057c293044a030418680c511321ff41a98427223611340a78809015d03161368280818308941498281072e1ae406082c5018a09fcb27814e818b0e5c28d8163013a053c6e7828e81830e5c8c786b9072e2254761814e815f0a3c999827c805f0604017409382c6075203fc6b1062901460a392aa80730a449a38280806b0e4c152402185920b9409186c5241e01fc129835d03ae133c26480ad2555001e069816124261a0c37b95bd0d1e19ecada839d04ee034410e80070e5200d401c852b00421b8c0dd81d303163fd485f8ea520f23c2416f958a804305841ce827702da00e4003872901a614aca0480af00364dac06080c50dee09cc90980350d0619ec0109225143608b42e5822b0dda151402840218c521bdc32589130dda0ef448180208073001c394839d02c2484c34786830cf609dcada862904e605b437b80130072024c057801b245e0ef450d86070e164892049d5b50026058490986f704e60e7413b80d3000e00d433d86830c52494c15482b9056e1914325823701261bb40f18050807318a4262806f14360aa2003c0d3019209041ce80c102c2484c34186f72b7a19ecada827701a200e406280130052459c3468006819303040f480c88183034cada95bd02c2484c1ce827701a20af433d82731936030434a80d514ba03f44f140d58d2a0354448806311162224441820910021ec4898858505c645bc2db834d144a2b92060c1fb153a44a41a780c081ab0e541a794d111220aac44492250f7228ca069d5bd02c2484c1ce827701a2498c3e2860901a621ec4458883100244c45a48307151e0354894806314b62fe40fd40d5944203f456b40d38f8a03260628039ab7a0584909839d04ee034424d803900c609e410d80c9056607ec421815e81a31a0c33d839d0c5209cc7d585c50c3e481c931867f07720aa2064c06304361874ade82790d6205849098683057a19ec1ce862925c20c5c23f842922de226444b875f19860c942e281f480730e540b09213057a56f41ce8273019200e4060918e80730d3c156872903ce00e486140c9872a058490982bd073a56f4139918f1136030439d834f042e0d448a240c5862a0584139921325ea0e7415e8267069e0c5489480c1872a225c44e87b90e7a0c841d4822105564892025c651082e5cca015c11b03a500660f3801901aa5e143718019083a03540a5902f002e081406040198dc60064009802a8033012c371801902964efc062802b0326430c7319100818b4c7c82883688097052c00c86e50dc6196406281db01920c1c01d850b00aa0d7c35880d10a160e5c97d804b053d03462cc8ace81931b94371865901a60dbc20c802b031e064ca9640c5a0a24c7c95d40198dc600ac00991830dc600ac00981b5029606e49df801925561074bb940c1a44a06d4b564039826200e205fc51b2b8102ee302969e81731ca483e800b074e3ea40f681ef0ab630b205ac16b005902ae1388275001902861989104813b149411e95cc81331a8c02386eb0ba60cc204ac5d507ae45e2047d7252e29022e3488118810b15bc05d405fa63a4b5496f405b8d46180c38188c10ba6495c20c86e90a724bb41764057a3ee1ce42f0405186fa1a340cf403b80a2016c01d8b1900ae2adc02f86b10d5e0c1c242966b2396210400983ed046600140b7807b8daa148a028c0510421017e1088719112a1ce437f405b9622326c108403b8a16084402d83070d2e00ec8b7405b84221a5cb4e888d0e76220c90d8057156e44cc588966b09a25aa4b538b1280af084489488950e7228049a4850a80a31a5c28540478dda0004373403fa402281a004c6ab234a00240a195f2806f1a8c2e98906806b1ca41204031857e57ba010cf092606441a008c0130022442a00fceff1b123bda00ec62d0662) (ReplayFast.packedGroup 6 0x6b408240c78002323a05ec5690ace10740dd839f08b208bc48640578e72015c99580e0817700ec0b483cd020502de22a88dc816356ec0cf409d83da05640d340858036015203cc1630481010e02180411da5012602a905100530abc00580df257601541ce816d2b6a0584909867b01be00a40788049024a05dc0e7403d80aa006c0f3803d009a01e406390bb00aa006c02680c7023a430a01ec055003600f434b80852d3a220c898916f22522aea042c0d9030d01e605b80550036079c229815309a214b402680c71f26030c063807905060a340fe806304061ac42bc82c31d3231341fe88130fa6218425282b1019501e6b4a8225062d013629681df05a60b6c18d833301a100fe29380b0807b00f4296804d00f2280a01ec021007a0384026803f163901e6491891f2b06034455c404d9996117c010803d0226288201fd7070a1500f6292851b2b9a058c28a84890351006e026801b071e0e741cf803f022201e435280051f8e1a5c55c8a03007a00a203cc39d073e013400d838f0176197434b9209140500fe1cf839d009a006c1c78079010a05f401f8163013a0dc405dc60d263255b43588aba807f006c1ce852d009a18341c7803f017a3f1c34b8922810b006c0268079073e02dc042839d017502f65bb871f0f4e4b2413040bb88ae00ea05bc1e70a4a146c1f581630bd615a401381ad02f60872042c01b073a013403c860d007e021415781e9001502161ce803b073a14b40f3839f035e13441c780d90ad202140e680ee810b18340428a07125209846034085ae0e092458e407980725a9c1ce860d007e1834a9782af0cba4fb201cc4530a4e00e2026c01b071e1a941ce839f03be0c6c30882af0d66463c8f38899113a16dc41f873d23be114c02680790222149c05881d703b60eba03cc39d03be0e3c1cf831b231e226441f91df05aa0a94230803a809b006c1ce81df071e0e7c18d918f05b60b4c177804d0a5a0982026c04d0549006e1c78107010a0e7c00d8079016e5a5419d40b783e21184106407980f2018c8c78899107e0ce431a40798c2218d48a58860803702140888107071e0844278816329fa01e47aa801b26d6071c05e8dc51e0a038c7f4401b810a0444083838f0422058ca7e80791eaa13c400d81b11c5e3c1405b8da880f318bc239957e803702140838111071e08440b194fd09e2006c0e580790c5e55fc8f8871e80f33e7c7178f051eaa3694600401b820e0e3c1088163048a0214088838f020e08440b181d10afa0e7ca7e86f505561a9435582270d0255c4b3a80bb0036049401385a7222d006e03c8117028257841a2801a844f3d9439a421d824a0742108c2af0242080c957820c810b0214083838f04220874112c2690c22095a10ec269108a0e7c18b421184d21844292851b02c61454212937e810b041c042420983fa20bc10640cba6f60eb41d4825b23cd0216090838f073e018c8c788970196054410482032d4e07f428d809d010a22fa104c39f0956018a103c1e702c6149446281d0820f0e3c08382070632463a103c39f00c50816b4a82b283eb09a430b913883d7093c1a78316805b5ab40164007800e00b2025c04b005902e605c802c806f00dc016405b80b600b2026c62d009907a631690d283c708e4016417d8c5a05f20e1c1c30059029e053802c82a718b40a9412b825600b20d3c1a700590786988802c815f02bc0164131826200b20ebc62d06a907162f7802c81f303e401641bf8c5a0aea08ec62d023906e6349802c836b07a401641ad8c5a5b4a0d4c62d24e506968b1802c83232f44016418fa03a00b20c6c627005906263168340830b206c01641818b7200b20bdc62d2cbd05de3168fdc82eb25a401641718b9a00b20b5c8c100590596a8f802c82b3156c016406f80de00b20abd6790059053e33f802c82970dec0164149a9ba00b209eccb9005904be381802c823f180c01641158ba600b2088c62d066104362e5802c820b1ca401641018c9600b207fc649005903f6323802c81eb191401640f38c5200b2075c61f005903a62ed802c81cb176401640df8c5a446206ec64f0059035e235802c81ab0adc01640d38cb200b2068c261231d032669d8dc6802b05dc00a40c58d4609aa060c397018102be1af81a8800f414400340a9886603d2049c39522c900e60f380b0805b024c05780c5015244a444a873902ea00e401692f526122a42062c0a900722c9c01c9695145503063dc8897231d02a605480af80720382054c03915c202a4198808b873e022cb218054815300e4515802d073639e459340a382c60912050c39f023100e601c8859005901ce6a38882807300b434b86ff1106486c03980a12262486c01c9133015102868998b3c80e700b401c86970a5a1bfc44191310662001403981510dea02848949237158a4fa4052827a81434d1c3e280a080e701cc01680390a5a1a5c19886ff000a220c89880a3225248dc56293e9016645bc59940a3807214b4198964502da0e7416b925902ea3d1c05a80a306221f1401c852d0326066c78f846d02e20e8c7ac801b1e6a3f7cb1a4073805a00e434b8073167a1bfc4419131015309cc1ce852d225248dc57b93e9268e0b4480d4073805a1a5c37f8883243613d201cc03900e600b434b80a90dfa220c89880af0a36058cb33839b22de00b459983930df6)))) (q (q (ReplayFast.packedGroup 6 0x5c0218019029a000c01e86e50016071406980170262460c026825d255600fc3688241001e0122026d5bd02760e0c16892ba801f02a412e811f001e0d7c02a400f86d208c417584fd001d012600181312c6a047c36e86d100321b940ce86850e8a0d7c27e89031565010e0cd8004802f000c372800b01a6097401f812f023e1b74368803d029a0064014952d019e4e14aa5864d2556005c342835f1206440488a90e51f523fe478689c901861b6200bc25d0162020404384f101160da448182dd1f523d6c7548e511ff5002e01f8003023e1b74368814d00321b9420e883b002e13bc005852d02960d841b2825304b244548728fa912061c34021403d8006053400c86e5007e00f420e883b002e13bc005852d02960d841b2825304b244548728fa901da0514021c0431ce2101c7289614807b00fc001803d026201e201fc6d10006053420c84ef00b6588201ec0292a5a060c002403983de0272015d0e71b9a10f488240278006001a010c0e509d6069a00ec2e10cc60ba200dc20503e1000e00e801b0042044401381e7005600fc01c8003007a01348288048809b1844157839322964c1c13484390fa621849bf83a9075a477c044813701861d3a024c01d0042006c088802703ce00ac01f8052807b008408881e7005600fc00d803d113220fc06391de807b44a4026402b804204440be801b08a6152401e91df10c244c4894802b009201368b783148093006c22991df10c244c48a5905122de0bba015c45323be21848989129229600ac1ce839f063500ae0f3815d0d520c6c0b0808f0056075408595c0807b0084088801d003600f40fe8027040644fc35986a900c500f60138049040500e610482028043000c00d803906d60e4c02a80851a5200840269129007a0aca026c3930006006c02682f3060609840f8404d86d600f616a803c80430e4c00e801b014a0184010804d066e1c6c01383930006006c195832d04c2080a030c00300360bcc18181f103b20a9a026c39300420cdc38d8899112a22743d29243107e453c39e804d2e2604b4104404d913a1cf444a914f113220fc3d2832f025a070201cc01b0006007401c8055054a0134013802100a70b3c1778049905e00a201cc08f20a20e748ee8039057a012434f81f100c6009c89486b3072a5a1c101403ba266080a001c00307260dac29681110036021406c40038a5a044400e801b00a6000c01d802929fa118488084ff2209000e00d8053003a0b3c23e913f000639a435782ef04aa0c6a029c52d0222006c0b0808f268e0e740248063072a036201dc16323d600a45a782ee80730124126401d803600740938039025245bc44a914f0076040c8b68120807300e4081803ba0a20484abb815e80730b0407d83930072117438f83f32362225444e87fd107e453c39e914906b2178c2f4806880730e4c24d852d004e079c070842f09f21c7c0a888970f7200e4ae3815e80730e4c1f987fd0d66024c99c860124e1007600d808f02060c9c07d8121003a038401381ab08b9007604782250205006e306801b003a4804070401d8c1a01b400e969d110644c48948039011e006c01d8c071996018a01cc01d2d3a220c898916f2252006c0298c9b15ca018c024952f00720442029c60d240200ee828969d110644c48b7803b165602ccbb6403b80e65a7200ec60d0cc24fec34b80e1003701840138111003a037c01d801b01e2002a00dc1630226006c013805305f2062c08b96690b92097c3774117acce009c0b180ad039e04643554053837e079402941138d061a3c2a5851681e30abcabf403b81be009c088803a81bf009c0888061003a0b740b184f10326066c0cc80c729fa3d547cf8dc500d63a8a063c457005100ee013803a80c3009c030811100a90186013816309e2044400e8049073a02d40c9819b033200a403094fd2afe222c6e28f9f1d463d5441f8465276d023e00d931e807753f488040298076001c01d90510052023c285860d018e009c1ca806d1599031e063803b011e04440b0838f242600a498f850b0d2e5a74445883f0c1a0aac06f92bb0c6616dc078408f811e142a063c11104c5023e0478028807700ec1c9803b1aa200a6063821b005200ecb4a820c8053001c089801d018e086c8948895229e044c08881170052083208bc385041a49b401d40c78226031c0889051073e00ec1c980d9a9fa036485d40c7a0a200ec0638217027a083c128820c818f044c352829f06521afc10681170dea1a44b21884d060e00ec28584790d620e4c1f9871d0f4a20fc44b8895113a492c8a7873d02e604b406383e5041d045e08b838500765d2411191330a15045e08982412a5600ec1c9839f2115044e08b8307004e088c23f811300761ac459241138226414410d411782261aa410d4113804e088c1ca86b30e4222543e5850a820f043c12040ef8d4a084c0b240e38dd6070c37640d988b60622068c1a50265003e35286f506be240c17b800e81971a941428624818f01bc08686bb07c64c5402340bfab5a533c28b40278a4a079c01340bda9b6139c9f84027ad4e11c413880270a3602f437a81632b9a074c0e886790d1e1a0414e81ff017e031c085870d0aca032c2b340c78602081a05fc163017d02f637a83eb0a36058cae686790d1e1a0405e80d10aca031c0dd40d187d6009c06381250197) (q (ReplayFast.packedGroup 6 0x21ac26980410e1d00ae87685870666221438d4023800600140008023005603fc41a93f08047008c00494cf0d0200a4302804f047e143c95e971b008500ae0118009005200ac27e81670092010e00c804309a605e4597869703e5012601584fd0012533c00c802908aa26c2021c1fb0d6600f62d880188057000c01184870d021a3c23c8019001200a4352800500021bd40b180ab0a2a038c18284d1037608048d380e7016e07ea011c003000a1a0401e868f08f2006400480290d4a000437a800d060a08fc100821903ee038c26880e700ce3f140bc400d801a008c0028681000200ac8d38071275606c40de95d0805747d4006c003004600141878681007a533c243868f00520b740008437001a05bc04f802b1d06509499281090316010c36f918309de01447e483f9083a266c144813706b61efc02480f503190126001818f1ae6026c91581c91391010e00186a500021bd4b0580af01c6040404b8158807b000c07493bf1b2100aeba38219277e4fc2011c003000a1a0434780010dea0614024803d234e4eac1a381b10046072c21b40238d021a3c00c80232346460c9468d36802b000c08a812f090e53ec9f8400980060044002811501de000400a816f0052010c004802a8087000c00c8029025e0f141c28fc5005e0bbc3da81fc802b000c0b5821501d602542a28003025e00a4008816b0086005435583010057000c008800502d600ac35d91950d92045416e800100a6586c02540539e7641847888ee71d4e4012021c00300561a04002812f0d7600a421986c90d5a1a0c00883c502d6045416e800114864694288804b0086066c750404b8032134c0258895246e44a4575404b89a6453c39c920b067e0bbc93681fc8087000c00c86f5000a010c1c780f9039a36fc0f187151135010e0b18005000213c47ba82ab005e0ccc0fc8e931b7a01ac7a2402f8e0a0062015c003000a05ac09780010dea02648c1841926824c8497687130a9653ec01291a300b255c2008c003000a04bc00086f511ae00dc24394fa801759ac0b1807a800b000c0038003002200ac002802f037214a400580292676220c89891091b7d00f60cb819b23490046017802b000a14a405040058032001401e8241002100fe163833d007d00c62ff812702be056c38f834f057e49f434e8897271e1ec4018402f800600ba01ac2cf0bfe040a005c003001600be00380548027000c00383328017000c35282dd0016047c017849b0d7a00ac00986eb000a0be406584bb020e00d2009c02f00260012017c03d0017000c0038055000600ac294801903720cdc005838f0e3622643fb80f3005200bc075812f022a012a017c42700b6010a005c003005614a40dc833700320464199871b11361cec01784d10016460caeb805300525b8422a907480a714dc7c98453036e0192017c02b0a52046419981631e8e0b74278802f00a5016e7e296e302f100be00c807703ca3e4c18980cd28a6430c832802f11da3a5a029c003005614a400c8119066642f419f81b9066e1c6c44a86a50052115421390bb08de5a3420b81572166010c05d848d09220b0c979404d800e040a024ccd9032a4712021c103027e04840fa815a807f5c8409f403d8a5600aa016c6b300fd00ae00180192226010c0158f5f005a1af401e8123023601240c0846f007e01d4056810d03c206f4120886f2829012635e807700fa4b2c02e402d8006001c00c804300563d7c8898003023e00b406a804d01223734029839f0091014e00c8043005639047af911301065fcc3ad8dc90efa090403c84f12d96049406d81551eb90136015801900863d7c001802d288e03f40799113052a0234862804b009201e455986ab1d56560a024c0191ebe000c057827b00f22fda016d1130032010c0158f5f000600fc072945301d203cc0a48dc92d1a02b4024804d02ea5d1c138802c809b000c08f80550d4a090403c96cb059a1cd436783048093373400180f302923d7c057827b043e50d409a403f800600ac88981711b960122015c03f0056004c856402b800620d40b1801701a2010c8c1815902865b2c0e99113028e1c5c0cd857d29f600ac0144049aae20902021d1130326001201fc241222500f607b867303221bc201acf0d26a63aa200dc4790cfa482c2db888923c24fc200cc003000e006401a874b003500d601a8003007e04f4026803d1cf2291201ec035007e0064026804307260e7c01e93aa808739e4518403f88ba00d434b8003000e00fc596962b15cd00fe22e80350d2e012201ac003000e00d4150803f05665b9c0018007054a22548a7926d03e100fe1508003000e00d400c839f027a4eac153803d8442211a00cc45d0006001c0218019054a0ab494a82a08033010c001800708ba1a5c00c803d14e22afc5969427072a1acc23d85de807b00f400cc0430006117409e804d0d2e0e4c00c803f0df5013622e86970006001c5968049ad2600a2021c003000e1174021813d07620124029804d19362cda029cc9b1535013622e8003000e010c09e83b100920e4c4e9915280930a9401a82ad054e0c2c160869f0ae21abcb1d87208087000c003801b8086006c15240438052000c003845d2416220c8988297007b000c0038e79007900fe30c8028807b2824a08806280332ec44e68aa6802f1b8c005400f834205a494a81788017) (ReplayFast.packedGroup 5 0xa2006c0270012326c070932b110644c400696e7241a2cac5d59411027a2b92006c003001216bc1c9813d2ed900260148027002a0024006933b110644c4ac1871e801b005400280010dea006c46b801105920034182933b234e220c9d59131071e1c7a00dc39f000600140048015004e4cec35f8001003605ac01b93bf0685006e547969312de2e245448a21050e2c7200ac0090252000c013801900120054081839307e604f43fe911b027d0056013800906665b9c44a914f0206003e0af926d0241002601480091f8a0062004c023000a00040048015001e1a5c8c2801b0049003e0028001001200540b18023003e05e2004c0030012008c35f86f5001e05ac97180c505e1003e011800f02f21a5c8c28025910644c4b218040801f058c011800f003f0064015885b07260994ac282ee801f0f340174009800a008c0b180250052003c1e6802d00320c3c37a80090d62134c23d92ad0f16309c0738805100e0af41238033101a20cc00f84a3242e14cc2988f4b08020112004c029001e0f3400c8705004600240018267027a590c14c82ef04a207f2007c0030032058c012812f004600a40049215001e4cac44191311f8a01069208b2e805b000c0b18025025e00a402084fb005a0f34849401b879a006a020c003004a04bc01484fd05ea42441e6802d8006121c0048005000202f4007806f2656220c8989237090a2edc4e68aac804b00140008025002a533a012c003000a000401186bf02c60024012802d02d602649df92d6805b5884a0095f2804b0014000802d0dea068c31292e300ee0f7c012839f2842468c0d9820a805b1bd41e4857d07be00549714023800600b4011812f078a03ac00c805f005236fc44c87f70ffa1154a9891c708821874614402d8006008c0758019071e00b491f80b509fe053a016c00301d60ccc34b805f00521364a3692088047009c0148023005700647e2871f113222543fb87392dc6482c0bc402380320ccc34b920b0c32222c44687f70e762c1cb6d81f3165d007e36486d50c490026b0d80030dea008c46b80290d4a002435d810d008e134400f802d0079007e03380188013010437a802311ae002401486a528da010c34d8615079a00ac100801f0092011c268803c8093006401485b72e45007e01483cd0dea235c00c800500021a0c36486c727e60c241828fc9031606540bf86ab0a2e3d2406480bf003e44744358f69136254347a640418006001437a802311ae006400480290d4a000407f80dd2c5220d402395f30d5a1aec021869b0c2a0f340b1802b040200cc18493f3060a3f24355818b032a165c28b90e321b23d3477b8e23223a))) (q (ReplayFast.packedGroup 4 0x4001812b014e069ca4f80b88003000c003800b001200040518005001a2354070400d99360012005c0090002028c0058005193616ba002c00100121af426b8005001700243a58000800b0ccc01a871f112a453c0078333006a1c7c44a914f23ee44cc18b926d007500060028393001a004400085ff024d00060088001001a002c00280030bfe04f401f825102410046000800d000a093cba4871f112a453c07093f50075002e0028001001a002424d80190016093c18b81eb1ad21acc060933903ba4fac9c3826f1089002e001800d000a002424d80310bfe05ac093815f04021acc626834f01824ce43d7938f003900160068001006a003400082cf0012004c05984852ef6040a000c00d0012126c002801909e2000400581630a525d9c1998029084a0044173831b06921acc1a782bf007a3ccc6b4927d224e04e4b67401180320cd400882790f6a11543598c4d224e4dec3f995108023006438f8899112a1fdc3fe914f27ea0db42f18466801b002435e8019001a00441c9871f00ae2252008c0030022326c02b8895246e44a4242813d1579004600486bd0032003629480292676222c3fe80672d7613441f194148013000c00680030052002400882cb02524abc1c9800705dd00460018029001200440708c1907260132008c0191f8a) (q (ReplayFast.packedGroup 1 0x1c00b8131030202e2003c0030002069c00380d702b1001e0008003007204aa002c00109da000c00081ed020a04ac05381a7000a527c0879080800b) (ReplayFast.packedGroup 0 0x18001036a000400180050042)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34919 : (runProg 6 (evenMask 217) (s34919,get4 s34919 0) p34919).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H4_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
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
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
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
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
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
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z627 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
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
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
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
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2483 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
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
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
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
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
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
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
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
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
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
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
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
  have Z3485 := (m.bitC 16 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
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
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3910 := (m.poolC true [25] [1, 2] 0 1 (by decide))
  have Z3914 := (m.poolC true [26] [1, 2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4132 := (m.poolC true [21, 26] [2] 0 1 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4144 := (m.poolC true [21, 37] [2] 0 1 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4152 := (m.poolC true [21, 41] [2] 0 1 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4183 := (m.poolC true [21, 61] [2] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [1] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [2] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4381 := (m.poolC true [28, 41] [1] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [2] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4389 := (m.poolC true [28, 44] [1] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 61] [2] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4475 := (m.poolC true [37, 41] [2] 0 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4481 := (m.poolC true [37, 44] [1] 0 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4483 := (m.poolC true [37, 44] [2] 0 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4487 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4507 := (m.poolC true [37, 61] [2] 0 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4555 := (m.poolC true [41, 42] [2] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [2] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 61] [2] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 61] [2] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [2] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [2] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 61] [2] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 61] [2] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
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
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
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
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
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
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6657 := (m.poolC false [39, 45] [48] 0 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 29, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h30 h32 h39 h46 h47 h63 h64 h78 h79 h86 h87 h96 h102 h103 h106 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u23 := (R u87 Z1129 87)
  have u53 := Z2719
  have u117 := Z2720
  have u55 := (R u63 (R u53 (R u39 Z2820 39) 53) 63)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have u61 := (R u63 (R u57 (R u53 Z3116 53) 57) 63)
  have u127 := (R u63 Z3211 63)
  have good : Claims4 f s34919 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3691,Z7576,(R u1 Z8 1)⟩,⟨Z864,(R (R Z5103 u86 86) u102 102),Z864,Z864⟩,⟨(R u4 Z1828 4),Z5998,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2748 117),(R Z6961 u30 30),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z175,Z3868,(R (R Z7731 u47 47) u64 64),Z175⟩,⟨(R Z1097 u30 30),(R Z5357 u102 102),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u121 Z2121 121),(R Z6290 u64 64),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z2937 121),Z7119,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R Z462 u14 14),(R Z4324 u102 102),(R (R Z7839 u46 46) u64 64),(R Z462 u14 14)⟩,⟨Z1331,Z5494,Z1331,Z1331⟩,⟨Z2325,(R Z6533 u30 30),Z2325,Z2325⟩,⟨(R (R (R (R Z3182 u30 30) u46 46) u61 61) u64 64),(R Z7280 u47 47),(R (R (R (R Z3182 u30 30) u46 46) u61 61) u64 64),(R (R (R (R Z3182 u30 30) u46 46) u61 61) u64 64)⟩⟩,⟨⟨(R u78 Z685 78),(R Z4570 u106 106),(R u78 Z685 78),(R u78 Z685 78)⟩,⟨Z1498,(R Z5698 u102 102),Z1498,Z1498⟩,⟨Z2576,Z6749,Z2576,Z2576⟩,⟨Z3446,(R Z7443 u64 64),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3733,(R Z7642 u64 64),(R u65 Z28 65)⟩,⟨Z917,(R (R Z5148 u86 86) u106 106),Z917,Z917⟩,⟨(R u68 Z1864 68),(R Z6062 u30 30),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2781 117),(R Z7008 u64 64),(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R Z249 u14 14),Z3914,(R (R Z7759 u30 30) u46 46),(R Z249 u14 14)⟩,⟨(R u87 Z1177 87),Z5393,(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z2209,Z6350,Z2209,Z2209⟩,⟨(R u124 (R u121 Z2973 121) 124),(R Z7160 u47 47),(R u124 (R u121 Z2973 121) 124),(R u124 (R u121 Z2973 121) 124)⟩⟩,⟨⟨Z535,(R Z4382 u106 106),Z535,Z535⟩,⟨Z1363,(R Z5544 u106 106),Z1363,Z1363⟩,⟨(R (R Z2395 u102 102) u106 106),(R (R Z6566 u30 30) u64 64),(R (R Z2395 u102 102) u106 106),(R (R Z2395 u102 102) u106 106)⟩,⟨(R u63 (R (R (R Z3237 u47 47) u55 55) u61 61) 63),Z7308,(R u63 (R (R (R Z3237 u47 47) u55 55) u61 61) 63),(R u63 (R (R (R Z3237 u47 47) u55 55) u61 61) 63)⟩⟩,⟨⟨(R u78 Z701 78),Z4626,(R u78 Z701 78),(R u78 Z701 78)⟩,⟨(R u32 Z1611 32),(R Z5774 u106 106),(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨(R Z2635 u55 55),Z6812,(R Z2635 u55 55),(R Z2635 u55 55)⟩,⟨Z3528,(R Z7479 u46 46),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3780,(R Z7666 u64 64),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u4 Z980 4),(R Z5170 u86 86),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R Z1946 u46 46),Z6138,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨Z2898,(R (R Z7035 u47 47) u64 64),Z2898,Z2898⟩⟩,⟨⟨(R u4 Z351 4),(R Z4166 u86 86),(R Z7792 u46 46),(R u4 Z351 4)⟩,⟨(R u57 Z1242 57),Z5425,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2234,(R Z6410 u30 30),Z2234,Z2234⟩,⟨(R u121 Z3039 121),Z7200,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u68 Z580 68),Z4414,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1388,Z5566,Z1388,Z1388⟩,⟨Z2484,(R Z6642 u47 47),Z2484,Z2484⟩,⟨Z3351,(R (R Z7361 u30 30) u64 64),Z3351,Z3351⟩⟩,⟨⟨(R u79 Z745 79),Z4668,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u65 Z1703 65),Z5812,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2691 u60 60),(R Z6868 u64 64),(R Z2691 u60 60),(R Z2691 u60 60)⟩,⟨Z3586,Z7510,Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3826,(R Z7692 u30 30),(R u4 Z158 4)⟩,⟨(R u68 Z1016 68),Z5321,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z2044,Z6214,Z2044,Z2044⟩,⟨(R u57 Z2917 57),Z7076,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4274 u106 106),(R (R Z7812 u46 46) u47 47),(R u1 Z396 1)⟩,⟨(R Z1309 u30 30),(R Z5469 u106 106),(R Z1309 u30 30),(R Z1309 u30 30)⟩,⟨(R Z2267 u60 60),Z6474,(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨(R u124 Z3096 124),(R Z7247 u64 64),(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨(R u79 (R u78 Z628 78) 79),(R Z4494 u102 102),(R u79 (R u78 Z628 78) 79),(R u79 (R u78 Z628 78) 79)⟩,⟨(R u124 Z1429 124),(R (R Z5670 u102 102) u106 106),(R u124 Z1429 124),(R u124 Z1429 124)⟩,⟨Z2500,(R Z6694 u46 46),Z2500,Z2500⟩,⟨Z3388,Z7398,Z3388,Z3388⟩⟩,⟨⟨(R (R Z780 u14 14) u15 15),(R (R Z5076 u86 86) u102 102),(R (R Z780 u14 14) u15 15),(R (R Z780 u14 14) u15 15)⟩,⟨(R (R Z1764 u102 102) u106 106),Z5853,(R (R Z1764 u102 102) u106 106),(R (R Z1764 u102 102) u106 106)⟩,⟨(R u53 Z2724 53),Z6909,(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3635,(R Z7542 u46 46),Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3712,(R Z7591 u30 30),(R u1 Z13 1)⟩,⟨Z882,(R Z5108 u86 86),Z882,Z882⟩,⟨(R u4 Z1836 4),(R Z6014 u46 46),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2753,Z6976,Z2753,Z2753⟩⟩,⟨⟨(R u1 Z182 1),Z3876,(R Z7736 u30 30),(R u1 Z182 1)⟩,⟨(R Z1102 u30 30),(R Z5373 u106 106),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u121 Z2128 121),Z6306,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2941 121),(R Z7132 u30 30),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u78 Z478 78),Z4340,(R Z7844 u46 46),(R u78 Z478 78)⟩,⟨Z1338,Z5501,Z1338,Z1338⟩,⟨Z2332,(R Z6541 u30 30),Z2332,Z2332⟩,⟨Z3198,(R (R Z7287 u46 46) u47 47),Z3198,Z3198⟩⟩,⟨⟨(R u78 Z689 78),(R Z4581 u106 106),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R u78 Z1536 78),(R Z5755 u106 106),(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨Z2598,(R Z6760 u46 46),Z2598,Z2598⟩,⟨Z3472,(R Z7451 u30 30),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3739,(R Z7647 u30 30),(R u65 Z32 65)⟩,⟨Z941,(R (R Z5152 u86 86) u106 106),Z941,Z941⟩,⟨(R u53 Z1879 53),(R Z6086 u46 46),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 (R u87 Z2836 87) 117),(R Z7021 u64 64),(R u117 (R u87 Z2836 87) 117),(R u117 (R u87 Z2836 87) 117)⟩⟩,⟨⟨Z281,(R Z4134 u86 86),(R (R (R Z7765 u30 30) u46 46) u64 64),Z281⟩,⟨(R u87 Z1181 87),Z5399,(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨(R Z2215 u47 47),(R Z6362 u30 30),(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R u121 Z2979 121),(R (R Z7169 u46 46) u64 64),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u4 Z548 4),Z4389,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1369,(R Z5549 u106 106),Z1369,Z1369⟩,⟨(R u79 Z2440 79),(R Z6600 u64 64),(R u79 Z2440 79),(R u79 Z2440 79)⟩,⟨(R u124 Z3307 124),(R Z7322 u30 30),(R u124 Z3307 124),(R u124 Z3307 124)⟩⟩,⟨⟨(R u79 Z732 79),Z4641,(R u79 Z732 79),(R u79 Z732 79)⟩,⟨(R (R u32 (R Z1628 u30 30) 32) u64 64),(R Z5784 u106 106),(R (R u32 (R Z1628 u30 30) 32) u64 64),(R (R u32 (R Z1628 u30 30) 32) u64 64)⟩,⟨Z2649,Z6833,Z2649,Z2649⟩,⟨Z3546,(R (R Z7485 u46 46) u64 64),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3789,(R Z7674 u46 46),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u4 Z987 4),(R Z5176 u86 86),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R Z1950 u46 46),Z6162,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨Z2902,(R Z7043 u30 30),Z2902,Z2902⟩⟩,⟨⟨(R u68 Z365 68),(R Z4172 u86 86),Z7797,(R u68 Z365 68)⟩,⟨(R u121 Z1265 121),(R (R Z5444 u102 102) u106 106),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2238,Z6430,Z2238,Z2238⟩,⟨(R u124 Z3084 124),Z7209,(R u124 Z3084 124),(R u124 Z3084 124)⟩⟩,⟨⟨(R u68 Z589 68),(R (R Z4475 u102 102) u106 106),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1392,Z5572,Z1392,Z1392⟩,⟨Z2488,Z6654,Z2488,Z2488⟩,⟨Z3357,Z7371,Z3357,Z3357⟩⟩,⟨⟨(R u79 Z749 79),Z4678,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1720,Z5821,Z1720,Z1720⟩,⟨Z2696,(R Z6879 u46 46),Z2696,Z2696⟩,⟨Z3593,(R Z7518 u46 46),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3830,(R Z7704 u64 64),(R u68 Z163 68)⟩,⟨(R u53 Z1032 53),(R Z5328 u102 102),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z2073,(R Z6232 u64 64),Z2073,Z2073⟩,⟨(R u57 Z2922 57),(R Z7081 u64 64),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u65 Z421 65),Z4286,(R Z7820 u47 47),(R u65 Z421 65)⟩,⟨(R Z1314 u30 30),Z5475,(R Z1314 u30 30),(R Z1314 u30 30)⟩,⟨(R u124 Z2278 124),(R Z6490 u64 64),(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨(R u124 Z3100 124),(R (R Z7253 u30 30) u46 46),(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩,⟨⟨(R u78 Z634 78),(R Z4506 u102 102),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R Z1441 u96 96),(R Z5676 u102 102),(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨Z2504,(R (R Z6708 u47 47) u64 64),Z2504,Z2504⟩,⟨Z3417,(R Z7407 u46 46),Z3417,Z3417⟩⟩,⟨⟨(R u79 Z791 79),(R Z5084 u86 86),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z1794,(R Z5914 u30 30),Z1794,Z1794⟩,⟨(R u53 Z2735 53),(R Z6914 u47 47),(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3642,(R Z7553 u46 46),Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3721,(R Z7604 u64 64),(R u1 Z18 1)⟩,⟨Z894,(R (R (R Z5128 u86 86) u102 102) u106 106),Z894,Z894⟩,⟨(R u68 Z1851 68),(R Z6028 u64 64),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2757 53),Z6986,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u65 Z207 65),Z3880,(R (R Z7744 u30 30) u46 46),(R u65 Z207 65)⟩,⟨(R u87 Z1160 87),(R Z5378 u106 106),(R u87 Z1160 87),(R u87 Z1160 87)⟩,⟨Z2150,Z6322,Z2150,Z2150⟩,⟨(R u121 Z2945 121),(R (R Z7136 u30 30) u64 64),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R Z515 u15 15),Z4352,(R (R Z7849 u46 46) u47 47),(R Z515 u15 15)⟩,⟨Z1343,(R Z5524 u102 102),Z1343,Z1343⟩,⟨Z2342,(R Z6550 u30 30),Z2342,Z2342⟩,⟨Z3205,(R Z7292 u64 64),Z3205,Z3205⟩⟩,⟨⟨(R u78 Z693 78),Z4592,(R u78 Z693 78),(R u78 Z693 78)⟩,⟨(R u32 Z1554 32),(R Z5762 u106 106),(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨Z2606,Z6781,Z2606,Z2606⟩,⟨Z3491,(R Z7457 u46 46),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3759,(R (R Z7651 u30 30) u64 64),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u87 Z956 87),(R Z5158 u86 86),(R u87 Z956 87),(R u87 Z956 87)⟩,⟨(R u53 (R u39 Z1887 39) 53),(R Z6100 u64 64),(R u53 (R u39 Z1887 39) 53),(R u53 (R u39 Z1887 39) 53)⟩,⟨(R (R Z2880 u55 55) u64 64),(R Z7027 u46 46),(R (R Z2880 u55 55) u64 64),(R (R Z2880 u55 55) u64 64)⟩⟩,⟨⟨Z334,(R (R Z4150 u86 86) u106 106),Z7770,Z334⟩,⟨(R u32 Z1200 32),Z5406,(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2220,Z6382,Z2220,Z2220⟩,⟨(R u63 (R u57 Z3011 57) 63),(R Z7178 u30 30),(R u63 (R u57 Z3011 57) 63),(R u63 (R u57 Z3011 57) 63)⟩⟩,⟨⟨(R u4 Z557 4),Z4396,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1374,Z5554,Z1374,Z1374⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),(R Z6614 u46 46),(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,⟨Z3321,(R Z7342 u64 64),Z3321,Z3321⟩⟩,⟨⟨(R u79 Z737 79),Z4650,(R u79 Z737 79),(R u79 Z737 79)⟩,⟨(R (R u32 (R Z1632 u30 30) 32) u64 64),Z5797,(R (R u32 (R Z1632 u30 30) 32) u64 64),(R (R u32 (R Z1632 u30 30) 32) u64 64)⟩,⟨Z2661,(R Z6843 u30 30),Z2661,Z2661⟩,⟨Z3566,(R Z7491 u30 30),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3799,(R Z7678 u46 46),(R u4 Z146 4)⟩,⟨(R u68 Z1002 68),(R Z5183 u86 86),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R (R (R u39 Z2003 39) u47 47) u55 55),Z6178,(R (R (R u39 Z2003 39) u47 47) u55 55),(R (R (R u39 Z2003 39) u47 47) u55 55)⟩,⟨Z2906,(R Z7052 u64 64),Z2906,Z2906⟩⟩,⟨⟨(R u68 Z373 68),(R Z4182 u86 86),Z7803,(R u68 Z373 68)⟩,⟨(R u121 Z1274 121),(R Z5448 u102 102),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2242,(R Z6448 u64 64),Z2242,Z2242⟩,⟨(R u124 Z3088 124),Z7220,(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨Z599,(R Z4482 u102 102),Z599,Z599⟩,⟨Z1396,Z5579,Z1396,Z1396⟩,⟨Z2492,Z6666,Z2492,Z2492⟩,⟨Z3375,(R Z7376 u64 64),Z3375,Z3375⟩⟩,⟨⟨(R u79 Z753 79),Z4688,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1735,Z5828,Z1735,Z1735⟩,⟨(R u124 Z2701 124),Z6884,(R u124 Z2701 124),(R u124 Z2701 124)⟩,⟨Z3613,(R Z7526 u30 30),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3835,(R Z7719 u46 46),(R u68 Z167 68)⟩,⟨(R u117 (R u87 Z1062 87) 117),Z5333,(R u117 (R u87 Z1062 87) 117),(R u117 (R u87 Z1062 87) 117)⟩,⟨(R (R Z2079 u102 102) u103 103),Z6250,(R (R Z2079 u102 102) u103 103),(R (R Z2079 u102 102) u103 103)⟩,⟨(R (R u57 Z2929 57) u61 61),Z7087,(R (R u57 Z2929 57) u61 61),(R (R u57 Z2929 57) u61 61)⟩⟩,⟨⟨(R u65 Z428 65),Z4292,(R (R Z7829 u46 46) u64 64),(R u65 Z428 65)⟩,⟨Z1319,Z5481,Z1319,Z1319⟩,⟨Z2295,Z6502,Z2295,Z2295⟩,⟨(R u124 Z3104 124),Z7259,(R u124 Z3104 124),(R u124 Z3104 124)⟩⟩,⟨⟨(R u79 Z639 79),(R Z4556 u106 106),(R u79 Z639 79),(R u79 Z639 79)⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5683 u102 102),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6721 u30 30),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3424,Z7426,Z3424,Z3424⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z5092 u86 86) u106 106),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1814 u103 103),Z5966,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u117 Z2739 117),Z6934,(R u117 Z2739 117),(R u117 Z2739 117)⟩,⟨Z3651,Z7559,Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3727,(R (R Z7627 u46 46) u47 47),(R u65 Z24 65)⟩,⟨(R Z913 u86 86),(R (R Z5132 u86 86) u102 102),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨(R u68 Z1859 68),Z6050,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2761 53),(R (R Z6998 u30 30) u47 47),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u65 Z214 65),Z3884,(R (R Z7753 u30 30) u64 64),(R u65 Z214 65)⟩,⟨(R u87 Z1165 87),Z5388,(R u87 Z1165 87),(R u87 Z1165 87)⟩,⟨(R Z2159 u46 46),(R Z6338 u47 47),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u57 Z2953 57),(R Z7148 u46 46),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u79 Z525 79),Z4364,(R u79 Z525 79),(R u79 Z525 79)⟩,⟨Z1349,(R Z5528 u102 102),Z1349,Z1349⟩,⟨Z2347,(R (R Z6558 u30 30) u47 47),Z2347,Z2347⟩,⟨(R (R u63 (R (R (R Z3232 u47 47) u55 55) u61 61) 63) u64 64),Z7300,(R (R u63 (R (R (R Z3232 u47 47) u55 55) u61 61) 63) u64 64),(R (R u63 (R (R (R Z3232 u47 47) u55 55) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u78 Z697 78),Z4608,(R u78 Z697 78),(R u78 Z697 78)⟩,⟨(R u87 Z1590 87),(R Z5768 u106 106),(R u87 Z1590 87),(R u87 Z1590 87)⟩,⟨Z2611,Z6791,Z2611,Z2611⟩,⟨Z3501,(R Z7467 u64 64),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3763,(R Z7659 u64 64),(R u68 (R u65 Z63 65) 68)⟩,⟨Z970,(R Z5165 u86 86),Z970,Z970⟩,⟨Z1928,Z6122,Z1928,Z1928⟩,⟨Z2893,(R (R Z7031 u46 46) u47 47),Z2893,Z2893⟩⟩,⟨⟨(R u4 Z341 4),(R Z4160 u86 86),(R Z7784 u47 47),(R u4 Z341 4)⟩,⟨(R u87 Z1218 87),(R Z5421 u106 106),(R u87 Z1218 87),(R u87 Z1218 87)⟩,⟨Z2225,(R Z6400 u64 64),Z2225,Z2225⟩,⟨(R u57 Z3015 57),Z7190,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u4 Z564 4),Z4404,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1378,Z5560,Z1378,Z1378⟩,⟨(R (R Z2480 u46 46) u64 64),(R Z6628 u64 64),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3331,(R Z7356 u30 30),Z3331,Z3331⟩⟩,⟨⟨(R u79 Z741 79),Z4660,(R u79 Z741 79),(R u79 Z741 79)⟩,⟨(R u65 Z1692 65),Z5803,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2667,Z6848,Z2667,Z2667⟩,⟨Z3575,Z7504,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3806,(R (R Z7684 u46 46) u64 64),(R u4 Z154 4)⟩,⟨(R u68 Z1010 68),(R Z5315 u102 102),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u39 Z2035 39),(R Z6193 u30 30),(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨Z2910,Z7061,Z2910,Z2910⟩⟩,⟨⟨Z384,Z4258,(R Z7808 u46 46),Z384⟩,⟨(R u121 Z1280 121),(R Z5465 u106 106),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2247,Z6458,Z2247,Z2247⟩,⟨(R u124 Z3092 124),Z7232,(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨(R (R Z623 u14 14) u15 15),(R Z4488 u102 102),(R (R Z623 u14 14) u15 15),(R (R Z623 u14 14) u15 15)⟩,⟨(R u32 Z1406 32),(R (R Z5665 u102 102) u106 106),(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨Z2496,(R Z6678 u47 47),Z2496,Z2496⟩,⟨Z3382,(R Z7391 u64 64),Z3382,Z3382⟩⟩,⟨⟨(R u79 Z757 79),Z4703,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R (R Z1760 u102 102) u106 106),Z5839,(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨(R u124 Z2709 124),Z6902,(R u124 Z2709 124),(R u124 Z2709 124)⟩,⟨Z3619,Z7531,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3841,(R (R Z7727 u46 46) u47 47),(R u68 Z171 68)⟩,⟨(R u117 Z1069 117),(R (R Z5353 u102 102) u106 106),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2083,Z6270,Z2083,Z2083⟩,⟨(R u121 Z2933 121),Z7109,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z440,Z4306,(R Z7834 u47 47),Z440⟩,⟨Z1326,Z5486,Z1326,Z1326⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z6518 u46 46),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3158,Z7270,Z3158,Z3158⟩⟩,⟨⟨(R u78 Z681 78),(R Z4564 u106 106),(R u78 Z681 78),(R u78 Z681 78)⟩,⟨Z1478,(R Z5689 u102 102),Z1478,Z1478⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6734,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3430,Z7432,Z3430,Z3430⟩⟩,⟨⟨(R u65 Z845 65),(R Z5096 u86 86),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1818,Z5982,Z1818,Z1818⟩,⟨(R u117 Z2743 117),(R Z6945 u64 64),(R u117 Z2743 117),(R u117 Z2743 117)⟩,⟨Z3677,(R (R Z7563 u46 46) u64 64),Z3677,Z3677⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3692,(R Z7577 u64 64),(R u1 Z9 1)⟩,⟨Z865,(R (R Z5105 u86 86) u106 106),Z865,Z865⟩,⟨(R u4 Z1831 4),Z6002,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2750 117),(R Z6968 u47 47),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u1 Z176 1),Z3873,(R Z7733 u30 30),(R u1 Z176 1)⟩,⟨(R Z1098 u30 30),(R Z5358 u102 102),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u121 Z2123 121),Z6294,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2938 121),(R Z7124 u46 46),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z464,(R Z4330 u106 106),(R Z7840 u47 47),Z464⟩,⟨Z1335,Z5495,Z1335,Z1335⟩,⟨Z2326,(R Z6534 u30 30),Z2326,Z2326⟩,⟨(R (R (R Z3183 u30 30) u46 46) u61 61),Z7281,(R (R (R Z3183 u30 30) u46 46) u61 61),(R (R (R Z3183 u30 30) u46 46) u61 61)⟩⟩,⟨⟨(R u78 Z686 78),(R Z4572 u106 106),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1499,(R Z5700 u102 102),Z1499,Z1499⟩,⟨Z2581,Z6752,Z2581,Z2581⟩,⟨Z3469,(R Z7447 u30 30),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3735,(R Z7644 u30 30),(R u65 Z29 65)⟩,⟨Z919,(R (R Z5149 u86 86) u106 106),Z919,Z919⟩,⟨Z1865,Z6070,Z1865,Z1865⟩,⟨(R u117 Z2784 117),Z7010,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R Z250 u14 14),(R Z4126 u86 86),(R (R Z7760 u30 30) u47 47),(R Z250 u14 14)⟩,⟨(R u87 Z1178 87),Z5395,(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨(R Z2210 u47 47),Z6354,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u124 (R u121 Z2974 121) 124),(R Z7162 u64 64),(R u124 (R u121 Z2974 121) 124),(R u124 (R u121 Z2974 121) 124)⟩⟩,⟨⟨(R u79 Z538 79),(R Z4383 u106 106),(R u79 Z538 79),(R u79 Z538 79)⟩,⟨Z1364,(R Z5545 u106 106),Z1364,Z1364⟩,⟨Z2428,(R (R Z6568 u30 30) u64 64),Z2428,Z2428⟩,⟨(R u124 Z3301 124),Z7312,(R u124 Z3301 124),(R u124 Z3301 124)⟩⟩,⟨⟨(R u78 Z702 78),Z4628,(R u78 Z702 78),(R u78 Z702 78)⟩,⟨(R u32 Z1612 32),(R Z5777 u106 106),(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨(R Z2639 u55 55),Z6823,(R Z2639 u55 55),(R Z2639 u55 55)⟩,⟨Z3530,(R Z7482 u64 64),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3782,(R Z7669 u46 46),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u4 Z982 4),(R Z5172 u86 86),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1947,Z6146,Z1947,Z1947⟩,⟨Z2899,(R Z7036 u64 64),Z2899,Z2899⟩⟩,⟨⟨(R u4 Z352 4),(R Z4167 u86 86),(R (R Z7793 u46 46) u64 64),(R u4 Z352 4)⟩,⟨(R u57 Z1248 57),Z5426,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2235,Z6418,Z2235,Z2235⟩,⟨(R u121 Z3040 121),(R Z7201 u64 64),(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨(R u68 Z581 68),Z4415,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1389,Z5567,Z1389,Z1389⟩,⟨Z2485,Z6646,Z2485,Z2485⟩,⟨Z3352,Z7362,Z3352,Z3352⟩⟩,⟨⟨(R u79 Z746 79),Z4674,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1706,Z5817,Z1706,Z1706⟩,⟨(R Z2692 u60 60),(R Z6870 u46 46),(R Z2692 u60 60),(R Z2692 u60 60)⟩,⟨Z3587,(R Z7511 u64 64),Z3587,Z3587⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3827,(R (R Z7696 u30 30) u64 64),(R u68 Z160 68)⟩,⟨Z1018,Z5322,Z1018,Z1018⟩,⟨Z2045,(R Z6218 u46 46),Z2045,Z2045⟩,⟨(R u57 Z2918 57),Z7077,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4275 u106 106),(R Z7813 u46 46),(R u1 Z398 1)⟩,⟨(R Z1310 u30 30),(R Z5471 u106 106),(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨(R Z2268 u60 60),(R Z6478 u46 46),(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨(R u124 Z3097 124),(R Z7249 u30 30),(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩,⟨⟨(R u79 (R u78 Z629 78) 79),(R Z4496 u102 102),(R u79 (R u78 Z629 78) 79),(R u79 (R u78 Z629 78) 79)⟩,⟨(R u124 Z1430 124),(R Z5673 u102 102),(R u124 Z1430 124),(R u124 Z1430 124)⟩,⟨Z2501,(R (R Z6698 u46 46) u64 64),Z2501,Z2501⟩,⟨Z3412,Z7399,Z3412,Z3412⟩⟩,⟨⟨(R u79 (R u78 Z785 78) 79),(R Z5080 u86 86),(R u79 (R u78 Z785 78) 79),(R u79 (R u78 Z785 78) 79)⟩,⟨Z1765,Z5855,Z1765,Z1765⟩,⟨(R u53 Z2725 53),Z6910,(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3637,Z7544,Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3713,(R Z7592 u30 30),(R u1 Z14 1)⟩,⟨Z885,(R Z5109 u86 86),Z885,Z885⟩,⟨(R u4 Z1837 4),(R Z6018 u47 47),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2754 53),(R Z6978 u46 46),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u1 Z186 1),Z3877,(R (R Z7737 u30 30) u46 46),(R u1 Z186 1)⟩,⟨(R u87 Z1156 87),(R Z5374 u106 106),(R u87 Z1156 87),(R u87 Z1156 87)⟩,⟨(R Z2131 u106 106),(R Z6309 u30 30),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u121 Z2942 121),(R (R Z7133 u30 30) u46 46),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R Z490 u106 106),Z4344,(R (R Z7845 u46 46) u64 64),(R Z490 u106 106)⟩,⟨Z1339,Z5504,Z1339,Z1339⟩,⟨Z2334,(R Z6545 u30 30),Z2334,Z2334⟩,⟨Z3199,(R Z7288 u46 46),Z3199,Z3199⟩⟩,⟨⟨(R u78 Z690 78),(R Z4582 u106 106),(R u78 Z690 78),(R u78 Z690 78)⟩,⟨(R u78 Z1545 78),(R Z5757 u106 106),(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨Z2599,Z6765,Z2599,Z2599⟩,⟨Z3485,(R (R Z7452 u30 30) u64 64),Z3485,Z3485⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3741,(R (R Z7648 u30 30) u46 46),(R u65 Z33 65)⟩,⟨(R Z943 u23 23),(R (R Z5153 u86 86) u106 106),(R Z943 u23 23),(R Z943 u23 23)⟩,⟨(R u53 Z1881 53),(R Z6090 u47 47),(R u53 Z1881 53),(R u53 Z1881 53)⟩,⟨(R u117 (R u87 Z2845 87) 117),(R Z7023 u46 46),(R u117 (R u87 Z2845 87) 117),(R u117 (R u87 Z2845 87) 117)⟩⟩,⟨⟨(R (R Z302 u15 15) u23 23),(R Z4136 u86 86),(R (R Z7766 u30 30) u47 47),(R (R Z302 u15 15) u23 23)⟩,⟨Z1182,Z5401,Z1182,Z1182⟩,⟨Z2216,Z6370,Z2216,Z2216⟩,⟨(R u121 Z2981 121),(R (R Z7171 u47 47) u64 64),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u4 Z551 4),Z4392,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1370,Z5551,Z1370,Z1370⟩,⟨(R (R Z2448 u103 103) u127 127),Z6602,(R (R Z2448 u103 103) u127 127),(R (R Z2448 u103 103) u127 127)⟩,⟨(R (R Z3314 u96 96) u127 127),Z7335,(R (R Z3314 u96 96) u127 127),(R (R Z3314 u96 96) u127 127)⟩⟩,⟨⟨(R u79 Z734 79),Z4642,(R u79 Z734 79),(R u79 Z734 79)⟩,⟨(R (R u32 (R Z1629 u30 30) 32) u64 64),Z5791,(R (R u32 (R Z1629 u30 30) 32) u64 64),(R (R u32 (R Z1629 u30 30) 32) u64 64)⟩,⟨Z2658,(R Z6835 u46 46),Z2658,Z2658⟩,⟨Z3548,(R (R Z7487 u47 47) u64 64),Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3793,(R Z7675 u47 47),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u4 Z989 4),(R Z5178 u86 86),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u39 Z1984 39),(R Z6166 u64 64),(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨Z2903,Z7044,Z2903,Z2903⟩⟩,⟨⟨(R u68 Z366 68),(R Z4174 u86 86),(R Z7799 u46 46),(R u68 Z366 68)⟩,⟨(R u121 Z1268 121),(R Z5445 u102 102),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2239,(R Z6434 u46 46),Z2239,Z2239⟩,⟨(R u124 Z3085 124),Z7210,(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨(R u68 Z590 68),(R (R Z4476 u102 102) u106 106),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1393,Z5573,Z1393,Z1393⟩,⟨Z2489,(R Z6657 u46 46),Z2489,Z2489⟩,⟨Z3359,Z7372,Z3359,Z3359⟩⟩,⟨⟨(R u79 Z750 79),Z4680,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1726,Z5823,Z1726,Z1726⟩,⟨(R u124 Z2697 124),(R (R Z6880 u46 46) u64 64),(R u124 Z2697 124),(R u124 Z2697 124)⟩,⟨Z3594,(R Z7521 u64 64),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3831,Z7706,(R u68 Z164 68)⟩,⟨(R u53 Z1033 53),(R Z5330 u106 106),(R u53 Z1033 53),(R u53 Z1033 53)⟩,⟨Z2076,Z6234,Z2076,Z2076⟩,⟨(R u57 Z2926 57),Z7083,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u65 Z422 65),Z4289,Z7821,(R u65 Z422 65)⟩,⟨Z1315,Z5476,Z1315,Z1315⟩,⟨(R u124 Z2285 124),(R Z6492 u64 64),(R u124 Z2285 124),(R u124 Z2285 124)⟩,⟨(R u124 Z3101 124),(R (R Z7254 u30 30) u47 47),(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩,⟨⟨(R u78 Z635 78),(R Z4507 u102 102),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1447,(R Z5678 u102 102),Z1447,Z1447⟩,⟨Z2505,(R Z6710 u64 64),Z2505,Z2505⟩,⟨Z3418,Z7409,Z3418,Z3418⟩⟩,⟨⟨(R u79 Z793 79),(R Z5086 u86 86),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1799,Z5954,Z1799,Z1799⟩,⟨(R (R (R u53 Z2736 53) u55 55) u61 61),(R Z6916 u64 64),(R (R (R u53 Z2736 53) u55 55) u61 61),(R (R (R u53 Z2736 53) u55 55) u61 61)⟩,⟨Z3645,Z7555,Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3722,(R Z7615 u47 47),(R u65 Z20 65)⟩,⟨Z899,(R (R Z5129 u86 86) u102 102),Z899,Z899⟩,⟨(R u68 Z1853 68),Z6034,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2758 53),(R Z6991 u64 64),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u65 Z208 65),Z3881,(R (R Z7745 u30 30) u47 47),(R u65 Z208 65)⟩,⟨(R u87 Z1161 87),(R Z5380 u106 106),(R u87 Z1161 87),(R u87 Z1161 87)⟩,⟨Z2151,Z6326,Z2151,Z2151⟩,⟨Z2946,Z7140,Z2946,Z2946⟩⟩,⟨⟨Z517,Z4354,(R (R (R Z7850 u46 46) u47 47) u64 64),Z517⟩,⟨Z1344,(R Z5525 u102 102),Z1344,Z1344⟩,⟨Z2344,(R (R Z6553 u30 30) u46 46),Z2344,Z2344⟩,⟨Z3206,Z7293,Z3206,Z3206⟩⟩,⟨⟨(R u78 Z694 78),Z4596,(R u78 Z694 78),(R u78 Z694 78)⟩,⟨(R u63 (R u32 Z1557 32) 63),(R Z5763 u106 106),(R u63 (R u32 Z1557 32) 63),(R u63 (R u32 Z1557 32) 63)⟩,⟨Z2607,Z6785,Z2607,Z2607⟩,⟨Z3495,(R Z7460 u64 64),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3760,Z7652,(R u4 (R u1 Z38 1) 4)⟩,⟨Z958,(R Z5159 u86 86),Z958,Z958⟩,⟨(R u117 Z1914 117),Z6110,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R (R Z2881 u55 55) u64 64),(R Z7028 u47 47),(R (R Z2881 u55 55) u64 64),(R (R Z2881 u55 55) u64 64)⟩⟩,⟨⟨(R u4 Z335 4),(R (R Z4152 u86 86) u106 106),(R Z7775 u64 64),(R u4 Z335 4)⟩,⟨(R u32 Z1202 32),Z5408,(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2221,(R Z6386 u46 46),Z2221,Z2221⟩,⟨(R u63 (R u57 Z3012 57) 63),Z7180,(R u63 (R u57 Z3012 57) 63),(R u63 (R u57 Z3012 57) 63)⟩⟩,⟨⟨(R u4 Z560 4),Z4398,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1375,Z5555,Z1375,Z1375⟩,⟨(R (R (R Z2477 u46 46) u47 47) u64 64),(R Z6618 u47 47),(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64)⟩,⟨Z3323,(R Z7350 u47 47),Z3323,Z3323⟩⟩,⟨⟨(R u79 Z738 79),Z4651,(R u79 Z738 79),(R u79 Z738 79)⟩,⟨Z1659,Z5798,Z1659,Z1659⟩,⟨Z2663,(R (R Z6844 u30 30) u46 46),Z2663,Z2663⟩,⟨Z3568,Z7495,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3800,Z7680,(R u4 Z149 4)⟩,⟨(R u68 Z1004 68),(R Z5185 u86 86),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z2030,Z6182,Z2030,Z2030⟩,⟨Z2907,Z7053,Z2907,Z2907⟩⟩,⟨⟨(R u68 Z377 68),(R Z4183 u86 86),(R Z7804 u46 46),(R u68 Z377 68)⟩,⟨(R u121 Z1276 121),(R Z5450 u102 102),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2243,Z6450,Z2243,Z2243⟩,⟨(R u124 Z3089 124),(R Z7226 u64 64),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨(R (R Z620 u14 14) u15 15),(R Z4483 u102 102),(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,⟨(R u32 Z1399 32),Z5582,(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨Z2493,(R Z6670 u64 64),Z2493,Z2493⟩,⟨Z3376,Z7386,Z3376,Z3376⟩⟩,⟨⟨(R u79 Z754 79),Z4694,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1736,Z5830,Z1736,Z1736⟩,⟨(R u124 Z2703 124),(R Z6898 u47 47),(R u124 Z2703 124),(R u124 Z2703 124)⟩,⟨Z3614,(R (R Z7528 u30 30) u47 47),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3837,(R Z7720 u47 47),(R u68 Z168 68)⟩,⟨(R u117 (R u87 Z1064 87) 117),Z5334,(R u117 (R u87 Z1064 87) 117),(R u117 (R u87 Z1064 87) 117)⟩,⟨(R (R Z2080 u102 102) u103 103),(R Z6253 u30 30),(R (R Z2080 u102 102) u103 103),(R (R Z2080 u102 102) u103 103)⟩,⟨(R u121 Z2930 121),(R Z7094 u64 64),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u65 Z430 65),Z4294,(R Z7830 u47 47),(R u65 Z430 65)⟩,⟨Z1320,Z5482,Z1320,Z1320⟩,⟨(R (R (R Z2316 u46 46) u47 47) u61 61),Z6506,(R (R (R Z2316 u46 46) u47 47) u61 61),(R (R (R Z2316 u46 46) u47 47) u61 61)⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7260,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u79 Z640 79),(R Z4558 u106 106),(R u79 Z640 79),(R u79 Z640 79)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5685 u102 102),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6725,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3425,Z7428,Z3425,Z3425⟩⟩,⟨⟨Z833,(R Z5093 u86 86),Z833,Z833⟩,⟨Z1815,Z5970,Z1815,Z1815⟩,⟨(R u117 Z2740 117),Z6940,(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3671,(R Z7560 u64 64),Z3671,Z3671⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3729,Z7638,(R u65 Z25 65)⟩,⟨Z914,(R (R Z5133 u86 86) u102 102),Z914,Z914⟩,⟨(R u68 Z1860 68),Z6054,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2762 53),(R Z6999 u30 30),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨Z225,Z3885,(R (R Z7755 u30 30) u46 46),Z225⟩,⟨(R u87 Z1169 87),Z5390,(R u87 Z1169 87),(R u87 Z1169 87)⟩,⟨Z2189,Z6342,Z2189,Z2189⟩,⟨(R u57 Z2954 57),(R Z7151 u64 64),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u79 Z526 79),(R Z4374 u102 102),(R u79 Z526 79),(R u79 Z526 79)⟩,⟨Z1355,(R Z5530 u102 102),Z1355,Z1355⟩,⟨(R u78 Z2378 78),(R Z6561 u30 30),(R u78 Z2378 78),(R u78 Z2378 78)⟩,⟨(R (R u63 (R (R Z3233 u55 55) u61 61) 63) u64 64),Z7302,(R (R u63 (R (R Z3233 u55 55) u61 61) 63) u64 64),(R (R u63 (R (R Z3233 u55 55) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u78 Z698 78),Z4614,(R u78 Z698 78),(R u78 Z698 78)⟩,⟨(R u79 Z1591 79),(R Z5769 u106 106),(R u79 Z1591 79),(R u79 Z1591 79)⟩,⟨Z2613,(R Z6792 u64 64),Z2613,Z2613⟩,⟨Z3505,(R Z7475 u46 46),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3775,Z7661,(R u68 (R u65 Z64 65) 68)⟩,⟨(R u4 Z973 4),(R Z5166 u86 86),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1931,Z6126,Z1931,Z1931⟩,⟨Z2894,(R Z7032 u46 46),Z2894,Z2894⟩⟩,⟨⟨(R u4 Z345 4),(R Z4162 u86 86),(R Z7786 u64 64),(R u4 Z345 4)⟩,⟨(R (R Z1234 u86 86) u96 96),Z5422,(R (R Z1234 u86 86) u96 96),(R (R Z1234 u86 86) u96 96)⟩,⟨Z2228,Z6402,Z2228,Z2228⟩,⟨(R u124 (R u121 Z3027 121) 124),Z7191,(R u124 (R u121 Z3027 121) 124),(R u124 (R u121 Z3027 121) 124)⟩⟩,⟨⟨(R u4 Z566 4),Z4406,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1381,Z5561,Z1381,Z1381⟩,⟨Z2481,Z6630,Z2481,Z2481⟩,⟨Z3337,(R Z7357 u30 30),Z3337,Z3337⟩⟩,⟨⟨(R u79 Z742 79),Z4665,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u65 Z1694 65),Z5805,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2672,Z6850,Z2672,Z2672⟩,⟨Z3581,Z7506,Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3808,(R (R Z7686 u47 47) u64 64),(R u4 Z155 4)⟩,⟨(R u68 Z1012 68),Z5318,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u39 Z2038 39),(R Z6194 u30 30),(R u39 Z2038 39),(R u39 Z2038 39)⟩,⟨Z2911,Z7063,Z2911,Z2911⟩⟩,⟨⟨Z387,(R Z4266 u102 102),(R Z7809 u47 47),Z387⟩,⟨Z1282,(R Z5466 u106 106),Z1282,Z1282⟩,⟨Z2255,Z6462,Z2255,Z2255⟩,⟨(R u124 Z3093 124),(R Z7234 u46 46),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨(R Z624 u14 14),(R Z4490 u102 102),(R Z624 u14 14),(R Z624 u14 14)⟩,⟨(R Z1418 u60 60),(R (R Z5666 u102 102) u106 106),(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨Z2497,(R Z6686 u64 64),Z2497,Z2497⟩,⟨Z3384,(R (R Z7394 u46 46) u64 64),Z3384,Z3384⟩⟩,⟨⟨Z758,Z4704,Z758,Z758⟩,⟨(R Z1761 u102 102),Z5843,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u124 Z2710 124),Z6904,(R u124 Z2710 124),(R u124 Z2710 124)⟩,⟨Z3620,(R Z7535 u46 46),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3854,(R Z7728 u46 46),(R u68 Z172 68)⟩,⟨Z1079,(R Z5354 u102 102),Z1079,Z1079⟩,⟨(R u57 Z2086 57),Z6274,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2934 121),Z7112,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z450,Z4314,Z7835,Z450⟩,⟨Z1328,Z5488,Z1328,Z1328⟩,⟨(R (R Z2321 u47 47) u61 61),Z6526,(R (R Z2321 u47 47) u61 61),(R (R Z2321 u47 47) u61 61)⟩,⟨(R (R (R Z3179 u46 46) u61 61) u64 64),(R Z7274 u46 46),(R (R (R Z3179 u46 46) u61 61) u64 64),(R (R (R Z3179 u46 46) u61 61) u64 64)⟩⟩,⟨⟨(R u78 Z682 78),(R Z4566 u106 106),(R u78 Z682 78),(R u78 Z682 78)⟩,⟨Z1495,(R Z5691 u102 102),Z1495,Z1495⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6738 u30 30),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3441,(R Z7433 u64 64),Z3441,Z3441⟩⟩,⟨⟨(R u65 Z851 65),(R Z5097 u86 86),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u4 Z1822 4),Z5986,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2744 117),Z6947,(R u117 Z2744 117),(R u117 Z2744 117)⟩,⟨Z3683,(R (R Z7565 u47 47) u64 64),Z3683,Z3683⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3707,(R Z7587 u64 64),(R u1 Z11 1)⟩,⟨Z875,(R Z5106 u86 86),Z875,Z875⟩,⟨(R u4 Z1833 4),Z6006,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2751 117),(R Z6970 u64 64),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u1 Z180 1),Z3874,(R Z7734 u30 30),(R u1 Z180 1)⟩,⟨(R Z1100 u30 30),(R Z5359 u102 102),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u121 Z2125 121),Z6298,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2939 121),(R Z7128 u30 30),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R Z466 u14 14),(R Z4332 u106 106),(R (R Z7841 u47 47) u64 64),(R Z466 u14 14)⟩,⟨Z1336,Z5497,Z1336,Z1336⟩,⟨Z2328,(R Z6537 u30 30),Z2328,Z2328⟩,⟨(R (R (R Z3184 u30 30) u46 46) u64 64),(R Z7282 u64 64),(R (R (R Z3184 u30 30) u46 46) u64 64),(R (R (R Z3184 u30 30) u46 46) u64 64)⟩⟩,⟨⟨(R u78 Z687 78),(R Z4574 u106 106),(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R u78 Z1532 78),(R Z5703 u102 102),(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨Z2582,(R Z6754 u30 30),Z2582,Z2582⟩,⟨Z3470,(R Z7448 u30 30),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3737,(R Z7645 u30 30),(R u65 Z30 65)⟩,⟨(R Z938 u23 23),(R (R Z5150 u86 86) u106 106),(R Z938 u23 23),(R Z938 u23 23)⟩,⟨Z1871,Z6074,Z1871,Z1871⟩,⟨(R (R Z2805 u86 86) u102 102),(R Z7013 u47 47),(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩⟩,⟨⟨(R Z254 u14 14),(R Z4130 u86 86),(R (R Z7762 u30 30) u64 64),(R Z254 u14 14)⟩,⟨(R u87 Z1179 87),Z5397,(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨(R Z2212 u47 47),Z6358,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u124 (R u121 Z2976 121) 124),(R (R Z7167 u46 46) u47 47),(R u124 (R u121 Z2976 121) 124),(R u124 (R u121 Z2976 121) 124)⟩⟩,⟨⟨Z543,(R Z4384 u106 106),Z543,Z543⟩,⟨Z1367,(R Z5546 u106 106),Z1367,Z1367⟩,⟨(R u79 Z2431 79),Z6570,(R u79 Z2431 79),(R u79 Z2431 79)⟩,⟨(R u124 Z3302 124),Z7314,(R u124 Z3302 124),(R u124 Z3302 124)⟩⟩,⟨⟨(R u78 Z703 78),Z4632,(R u78 Z703 78),(R u78 Z703 78)⟩,⟨(R u32 Z1614 32),(R Z5779 u106 106),(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2645,(R Z6825 u46 46),Z2645,Z2645⟩,⟨Z3531,(R (R Z7483 u46 46) u47 47),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3784,(R Z7670 u47 47),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u4 Z984 4),(R Z5173 u86 86),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R Z1948 u46 46),Z6150,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨Z2900,Z7038,Z2900,Z2900⟩⟩,⟨⟨(R u4 Z353 4),(R Z4168 u86 86),(R (R Z7795 u47 47) u64 64),(R u4 Z353 4)⟩,⟨(R u57 Z1253 57),Z5427,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2236,Z6422,Z2236,Z2236⟩,⟨(R u121 Z3041 121),Z7206,(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨(R u68 Z586 68),Z4416,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1390,Z5568,Z1390,Z1390⟩,⟨Z2486,(R Z6650 u64 64),Z2486,Z2486⟩,⟨Z3353,Z7365,Z3353,Z3353⟩⟩,⟨⟨(R u79 Z747 79),Z4675,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1712,Z5818,Z1712,Z1712⟩,⟨Z2693,(R Z6873 u64 64),Z2693,Z2693⟩,⟨Z3589,(R Z7512 u30 30),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3828,Z7700,(R u68 Z161 68)⟩,⟨Z1023,Z5323,Z1023,Z1023⟩,⟨Z2046,(R Z6222 u47 47),Z2046,Z2046⟩,⟨(R u57 Z2920 57),(R Z7078 u46 46),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u65 Z415 65),Z4282,(R (R Z7814 u46 46) u64 64),(R u65 Z415 65)⟩,⟨(R Z1311 u30 30),Z5473,(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨(R u124 Z2274 124),Z6486,(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨(R u124 Z3098 124),(R Z7251 u30 30),(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨(R u78 Z631 78),(R Z4498 u102 102),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R u124 Z1435 124),(R Z5674 u102 102),(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨Z2502,(R (R Z6700 u46 46) u64 64),Z2502,Z2502⟩,⟨Z3413,(R Z7401 u30 30),Z3413,Z3413⟩⟩,⟨⟨(R u79 (R u78 Z786 78) 79),(R Z5081 u86 86),(R u79 (R u78 Z786 78) 79),(R u79 (R u78 Z786 78) 79)⟩,⟨(R u39 Z1782 39),Z5858,(R u39 Z1782 39),(R u39 Z1782 39)⟩,⟨(R u53 Z2731 53),Z6911,(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3639,(R Z7545 u64 64),Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3716,(R Z7595 u30 30),(R u1 Z15 1)⟩,⟨Z887,(R Z5111 u86 86),Z887,Z887⟩,⟨(R u4 Z1838 4),Z6022,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2755 53),(R Z6979 u47 47),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u65 Z202 65),Z3878,(R Z7739 u30 30),(R u65 Z202 65)⟩,⟨(R u87 Z1157 87),(R Z5375 u106 106),(R u87 Z1157 87),(R u87 Z1157 87)⟩,⟨Z2138,(R Z6310 u30 30),Z2138,Z2138⟩,⟨(R u121 Z2943 121),(R (R Z7134 u30 30) u47 47),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z493,Z4346,(R Z7846 u47 47),Z493⟩,⟨Z1340,(R (R Z5522 u102 102) u106 106),Z1340,Z1340⟩,⟨Z2336,(R Z6546 u30 30),Z2336,Z2336⟩,⟨Z3200,(R (R Z7289 u46 46) u64 64),Z3200,Z3200⟩⟩,⟨⟨(R u78 Z691 78),(R Z4583 u106 106),(R u78 Z691 78),(R u78 Z691 78)⟩,⟨(R (R Z1548 u86 86) u96 96),(R Z5759 u106 106),(R (R Z1548 u86 86) u96 96),(R (R Z1548 u86 86) u96 96)⟩,⟨Z2601,(R Z6769 u30 30),Z2601,Z2601⟩,⟨Z3488,Z7453,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3756,(R (R Z7649 u30 30) u47 47),(R u65 Z34 65)⟩,⟨(R u87 Z950 87),(R (R Z5155 u86 86) u106 106),(R u87 Z950 87),(R u87 Z950 87)⟩,⟨(R u53 (R u39 Z1883 39) 53),Z6094,(R u53 (R u39 Z1883 39) 53),(R u53 (R u39 Z1883 39) 53)⟩,⟨Z2859,Z7025,Z2859,Z2859⟩⟩,⟨⟨(R u87 (R u79 Z315 79) 87),(R (R Z4142 u86 86) u102 102),(R (R (R Z7767 u30 30) u47 47) u64 64),(R u87 (R u79 Z315 79) 87)⟩,⟨(R u32 Z1193 32),Z5403,(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨Z2217,Z6374,Z2217,Z2217⟩,⟨Z2999,Z7173,Z2999,Z2999⟩⟩,⟨⟨(R u4 Z554 4),Z4393,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1372,Z5552,Z1372,Z1372⟩,⟨Z2454,Z6606,Z2454,Z2454⟩,⟨Z3317,Z7337,Z3317,Z3317⟩⟩,⟨⟨(R u79 Z735 79),Z4643,(R u79 Z735 79),(R u79 Z735 79)⟩,⟨(R (R u32 (R Z1630 u30 30) 32) u64 64),Z5794,(R (R u32 (R Z1630 u30 30) 32) u64 64),(R (R u32 (R Z1630 u30 30) 32) u64 64)⟩,⟨Z2659,(R Z6838 u64 64),Z2659,Z2659⟩,⟨Z3550,(R Z7488 u64 64),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3795,Z7676,(R u68 (R u65 Z118 65) 68)⟩,⟨(R u4 Z990 4),(R Z5179 u86 86),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R (R (R u39 Z1998 39) u47 47) u55 55),(R Z6168 u64 64),(R (R (R u39 Z1998 39) u47 47) u55 55),(R (R (R u39 Z1998 39) u47 47) u55 55)⟩,⟨Z2904,Z7048,Z2904,Z2904⟩⟩,⟨⟨(R u68 Z367 68),(R Z4176 u86 86),(R Z7800 u47 47),(R u68 Z367 68)⟩,⟨(R u121 Z1270 121),(R Z5446 u102 102),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2240,Z6442,Z2240,Z2240⟩,⟨(R u124 Z3086 124),(R Z7214 u64 64),(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨(R u68 Z592 68),(R Z4480 u102 102),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1394,Z5575,Z1394,Z1394⟩,⟨Z2490,(R Z6658 u46 46),Z2490,Z2490⟩,⟨Z3372,(R Z7373 u46 46),Z3372,Z3372⟩⟩,⟨⟨(R u79 Z751 79),Z4686,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1729,Z5824,Z1729,Z1729⟩,⟨Z2698,(R (R Z6882 u47 47) u64 64),Z2698,Z2698⟩,⟨Z3595,(R Z7522 u30 30),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3832,(R Z7708 u46 46),(R u68 Z165 68)⟩,⟨(R u53 Z1041 53),Z5331,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R (R Z2077 u102 102) u103 103),Z6238,(R (R Z2077 u102 102) u103 103),(R (R Z2077 u102 102) u103 103)⟩,⟨(R u57 Z2927 57),Z7084,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u65 Z424 65),Z4290,(R Z7824 u47 47),(R u65 Z424 65)⟩,⟨Z1316,Z5477,Z1316,Z1316⟩,⟨(R u124 Z2287 124),(R Z6493 u30 30),(R u124 Z2287 124),(R u124 Z2287 124)⟩,⟨(R u124 Z3102 124),(R (R Z7256 u30 30) u64 64),(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩,⟨⟨(R u79 Z637 79),(R Z4508 u102 102),(R u79 Z637 79),(R u79 Z637 79)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5680 u102 102),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2506,(R Z6712 u64 64),Z2506,Z2506⟩,⟨Z3420,Z7416,Z3420,Z3420⟩⟩,⟨⟨(R u78 Z797 78),(R Z5088 u86 86),(R u78 Z797 78),(R u78 Z797 78)⟩,⟨Z1805,Z5958,Z1805,Z1805⟩,⟨(R u117 Z2737 117),Z6930,(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3647,(R Z7556 u64 64),Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3725,(R Z7620 u47 47),(R u65 Z22 65)⟩,⟨Z905,(R (R Z5130 u86 86) u102 102),Z905,Z905⟩,⟨(R u68 Z1854 68),Z6042,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2759 53),(R Z6992 u30 30),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u65 Z212 65),Z3882,(R (R Z7747 u30 30) u64 64),(R u65 Z212 65)⟩,⟨(R u87 Z1163 87),Z5382,(R u87 Z1163 87),(R u87 Z1163 87)⟩,⟨Z2156,Z6330,Z2156,Z2156⟩,⟨(R u57 Z2951 57),Z7143,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R Z518 u15 15),Z4356,(R (R Z7851 u46 46) u64 64),(R Z518 u15 15)⟩,⟨Z1346,(R Z5526 u102 102),Z1346,Z1346⟩,⟨Z2345,(R (R Z6554 u30 30) u46 46),Z2345,Z2345⟩,⟨Z3207,(R Z7297 u30 30),Z3207,Z3207⟩⟩,⟨⟨(R u78 Z695 78),Z4600,(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R u63 (R u32 Z1560 32) 63),(R Z5764 u106 106),(R u63 (R u32 Z1560 32) 63),(R u63 (R u32 Z1560 32) 63)⟩,⟨Z2608,Z6787,Z2608,Z2608⟩,⟨Z3498,Z7462,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3761,Z7655,(R u4 (R u1 Z39 1) 4)⟩,⟨(R u87 Z961 87),(R Z5161 u86 86),(R u87 Z961 87),(R u87 Z961 87)⟩,⟨(R u117 Z1917 117),Z6114,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R (R Z2883 u55 55) u64 64),Z7029,(R (R Z2883 u55 55) u64 64),(R (R Z2883 u55 55) u64 64)⟩⟩,⟨⟨(R u4 Z339 4),(R Z4156 u86 86),(R Z7781 u64 64),(R u4 Z339 4)⟩,⟨(R Z1205 u23 23),Z5413,(R Z1205 u23 23),(R Z1205 u23 23)⟩,⟨Z2222,Z6394,Z2222,Z2222⟩,⟨(R u57 Z3013 57),Z7186,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u4 Z561 4),Z4400,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1376,Z5557,Z1376,Z1376⟩,⟨(R (R (R Z2478 u46 46) u47 47) u64 64),Z6622,(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R (R Z2478 u46 46) u47 47) u64 64)⟩,⟨Z3325,(R Z7352 u64 64),Z3325,Z3325⟩⟩,⟨⟨(R u79 Z739 79),Z4652,(R u79 Z739 79),(R u79 Z739 79)⟩,⟨(R u1 Z1663 1),Z5800,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2665,(R (R Z6845 u30 30) u47 47),Z2665,Z2665⟩,⟨Z3570,Z7499,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3801,(R Z7681 u64 64),(R u4 Z152 4)⟩,⟨(R u68 Z1006 68),(R Z5188 u86 86),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u39 Z2032 39),Z6186,(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨Z2908,Z7054,Z2908,Z2908⟩⟩,⟨⟨(R u68 Z378 68),Z4254,(R Z7805 u47 47),(R u68 Z378 68)⟩,⟨(R u121 Z1277 121),(R Z5452 u102 102),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2244,(R Z6453 u30 30),Z2244,Z2244⟩,⟨(R u124 Z3090 124),Z7230,(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),(R Z4484 u102 102),(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨(R u32 Z1400 32),(R (R Z5663 u102 102) u106 106),(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨Z2494,(R Z6672 u64 64),Z2494,Z2494⟩,⟨Z3378,(R Z7387 u64 64),Z3378,Z3378⟩⟩,⟨⟨(R u79 Z755 79),Z4696,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1738,Z5833,Z1738,Z1738⟩,⟨(R u124 Z2706 124),(R Z6900 u64 64),(R u124 Z2706 124),(R u124 Z2706 124)⟩,⟨Z3615,(R Z7529 u30 30),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3839,(R Z7722 u64 64),(R u68 Z169 68)⟩,⟨(R u117 (R u87 Z1065 87) 117),Z5336,(R u117 (R u87 Z1065 87) 117),(R u117 (R u87 Z1065 87) 117)⟩,⟨(R Z2081 u103 103),(R Z6254 u30 30),(R Z2081 u103 103),(R Z2081 u103 103)⟩,⟨(R u121 Z2931 121),(R Z7097 u30 30),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u65 Z431 65),Z4298,(R (R Z7831 u47 47) u64 64),(R u65 Z431 65)⟩,⟨Z1322,Z5483,Z1322,Z1322⟩,⟨(R (R (R Z2318 u46 46) u47 47) u61 61),Z6510,(R (R (R Z2318 u46 46) u47 47) u61 61),(R (R (R Z2318 u46 46) u47 47) u61 61)⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z7264 u64 64),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u79 Z641 79),(R Z4559 u106 106),(R u79 Z641 79),(R u79 Z641 79)⟩,⟨Z1474,(R Z5687 u102 102),Z1474,Z1474⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z6730 u64 64),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3427,Z7429,Z3427,Z3427⟩⟩,⟨⟨(R u65 Z840 65),(R Z5094 u86 86),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1816 u103 103),Z5974,(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨(R u117 Z2741 117),(R Z6942 u46 46),(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3672,(R (R Z7561 u46 46) u47 47),Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3730,(R Z7639 u46 46),(R u65 Z26 65)⟩,⟨(R Z915 u86 86),(R (R Z5134 u86 86) u102 102),(R Z915 u86 86),(R Z915 u86 86)⟩,⟨(R u68 Z1862 68),Z6058,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2763 53),(R (R Z7000 u30 30) u64 64),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨Z228,Z3886,(R (R Z7756 u30 30) u47 47),Z228⟩,⟨(R u87 Z1172 87),Z5391,(R u87 Z1172 87),(R u87 Z1172 87)⟩,⟨Z2193,(R Z6346 u64 64),Z2193,Z2193⟩,⟨(R u57 Z2955 57),(R Z7155 u47 47),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z529,(R Z4376 u102 102),Z529,Z529⟩,⟨Z1358,(R Z5542 u106 106),Z1358,Z1358⟩,⟨(R u78 Z2384 78),(R Z6562 u30 30),(R u78 Z2384 78),(R u78 Z2384 78)⟩,⟨(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64),Z7305,(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64),(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u78 Z699 78),Z4616,(R u78 Z699 78),(R u78 Z699 78)⟩,⟨(R u87 (R u79 Z1593 79) 87),(R Z5770 u106 106),(R u87 (R u79 Z1593 79) 87),(R u87 (R u79 Z1593 79) 87)⟩,⟨Z2623,Z6798,Z2623,Z2623⟩,⟨Z3506,Z7477,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3776,Z7662,(R u68 (R u65 Z65 65) 68)⟩,⟨(R u4 Z976 4),(R Z5167 u86 86),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1937,(R Z6129 u30 30),Z1937,Z1937⟩,⟨Z2895,(R (R Z7033 u46 46) u64 64),Z2895,Z2895⟩⟩,⟨⟨(R u4 Z346 4),(R Z4164 u86 86),(R Z7790 u64 64),(R u4 Z346 4)⟩,⟨Z1235,Z5423,Z1235,Z1235⟩,⟨Z2230,Z6406,Z2230,Z2230⟩,⟨(R u124 (R u121 Z3028 121) 124),Z7194,(R u124 (R u121 Z3028 121) 124),(R u124 (R u121 Z3028 121) 124)⟩⟩,⟨⟨(R u68 Z574 68),Z4408,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1384,Z5562,Z1384,Z1384⟩,⟨Z2482,Z6634,Z2482,Z2482⟩,⟨Z3339,(R (R Z7358 u30 30) u46 46),Z3339,Z3339⟩⟩,⟨⟨(R u79 Z743 79),Z4666,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u65 Z1698 65),Z5807,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2679,Z6851,Z2679,Z2679⟩,⟨Z3582,Z7507,Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3809,(R Z7687 u64 64),(R u4 Z156 4)⟩,⟨(R u68 Z1013 68),Z5319,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u39 Z2039 39),Z6202,(R u39 Z2039 39),(R u39 Z2039 39)⟩,⟨(R u57 Z2914 57),Z7066,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4267 u102 102),Z7810,(R u1 Z389 1)⟩,⟨Z1288,(R Z5467 u106 106),Z1288,Z1288⟩,⟨Z2264,Z6466,Z2264,Z2264⟩,⟨(R u124 Z3094 124),(R Z7237 u64 64),(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨(R u79 (R u78 Z626 78) 79),(R Z4491 u102 102),(R u79 (R u78 Z626 78) 79),(R u79 (R u78 Z626 78) 79)⟩,⟨Z1423,(R (R Z5667 u102 102) u106 106),Z1423,Z1423⟩,⟨Z2498,(R Z6688 u64 64),Z2498,Z2498⟩,⟨Z3385,(R (R Z7396 u47 47) u64 64),Z3385,Z3385⟩⟩,⟨⟨(R u32 Z777 32),Z4714,(R u32 Z777 32),(R u32 Z777 32)⟩,⟨(R Z1762 u106 106),Z5845,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2715,Z6905,Z2715,Z2715⟩,⟨Z3632,Z7537,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3861,(R (R Z7729 u46 46) u64 64),(R u68 Z173 68)⟩,⟨Z1082,(R Z5355 u102 102),Z1082,Z1082⟩,⟨(R u57 Z2089 57),(R Z6278 u46 46),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2935 121),(R Z7114 u46 46),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z456,Z4316,(R (R Z7837 u46 46) u47 47),Z456⟩,⟨Z1329,Z5490,Z1329,Z1329⟩,⟨Z2322,(R Z6530 u64 64),Z2322,Z2322⟩,⟨(R (R (R Z3180 u30 30) u61 61) u64 64),(R Z7275 u47 47),(R (R (R Z3180 u30 30) u61 61) u64 64),(R (R (R Z3180 u30 30) u61 61) u64 64)⟩⟩,⟨⟨(R u78 Z683 78),(R Z4567 u106 106),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1496,(R Z5693 u102 102),Z1496,Z1496⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6740,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3443,Z7439,Z3443,Z3443⟩⟩,⟨⟨(R u65 Z854 65),(R Z5098 u86 86),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u4 Z1825 4),(R Z5989 u30 30),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2745 117),(R Z6949 u30 30),(R u117 Z2745 117),(R u117 Z2745 117)⟩,⟨Z3684,Z7572,Z3684,Z3684⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3710,(R Z7588 u30 30),(R u1 Z12 1)⟩,⟨Z877,(R Z5107 u86 86),Z877,Z877⟩,⟨(R u4 Z1834 4),Z6010,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2752 117),(R Z6972 u30 30),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u1 Z181 1),Z3875,(R Z7735 u30 30),(R u1 Z181 1)⟩,⟨(R Z1101 u30 30),(R Z5361 u102 102),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u121 Z2126 121),Z6302,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2940 121),(R Z7131 u30 30),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u78 Z472 78),Z4338,(R (R Z7843 u46 46) u47 47),(R u78 Z472 78)⟩,⟨Z1337,Z5499,Z1337,Z1337⟩,⟨Z2330,(R Z6538 u30 30),Z2330,Z2330⟩,⟨Z3197,Z7285,Z3197,Z3197⟩⟩,⟨⟨(R u78 Z688 78),(R Z4576 u106 106),(R u78 Z688 78),(R u78 Z688 78)⟩,⟨Z1533,(R Z5754 u106 106),Z1533,Z1533⟩,⟨Z2585,Z6755,Z2585,Z2585⟩,⟨Z3471,(R (R Z7449 u30 30) u46 46),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3738,(R Z7646 u30 30),(R u65 Z31 65)⟩,⟨(R Z940 u23 23),(R (R Z5151 u86 86) u106 106),(R Z940 u23 23),(R Z940 u23 23)⟩,⟨(R u53 (R u39 Z1874 39) 53),Z6078,(R u53 (R u39 Z1874 39) 53),(R u53 (R u39 Z1874 39) 53)⟩,⟨(R u117 Z2833 117),(R Z7015 u64 64),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R (R Z277 u86 86) u102 102),(R Z4132 u86 86),(R (R (R Z7763 u30 30) u46 46) u47 47),(R (R Z277 u86 86) u102 102)⟩,⟨(R u87 Z1180 87),Z5398,(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z2213,(R Z6361 u30 30),Z2213,Z2213⟩,⟨(R u121 Z2977 121),(R Z7168 u46 46),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z546,Z4388,Z546,Z546⟩,⟨Z1368,(R Z5547 u106 106),Z1368,Z1368⟩,⟨(R u79 Z2434 79),(R Z6597 u64 64),(R u79 Z2434 79),(R u79 Z2434 79)⟩,⟨Z3304,Z7315,Z3304,Z3304⟩⟩,⟨⟨(R u78 Z704 78),Z4636,(R u78 Z704 78),(R u78 Z704 78)⟩,⟨(R u32 Z1623 32),(R Z5781 u106 106),(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨Z2648,(R Z6828 u64 64),Z2648,Z2648⟩,⟨Z3534,(R Z7484 u46 46),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3787,(R Z7672 u64 64),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u4 Z986 4),(R Z5174 u86 86),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R Z1949 u46 46),(R Z6154 u46 46),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨Z2901,Z7039,Z2901,Z2901⟩⟩,⟨⟨(R u68 Z361 68),(R Z4170 u86 86),(R Z7796 u64 64),(R u68 Z361 68)⟩,⟨(R u57 Z1254 57),Z5429,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2237,Z6426,Z2237,Z2237⟩,⟨(R u124 Z3083 124),Z7207,(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨(R u68 Z587 68),(R (R Z4474 u102 102) u106 106),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1391,Z5570,Z1391,Z1391⟩,⟨Z2487,(R Z6652 u64 64),Z2487,Z2487⟩,⟨Z3355,(R Z7369 u64 64),Z3355,Z3355⟩⟩,⟨⟨(R u79 Z748 79),Z4676,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1717,Z5819,Z1717,Z1717⟩,⟨(R u124 Z2694 124),(R Z6874 u46 46),(R u124 Z2694 124),(R u124 Z2694 124)⟩,⟨Z3591,Z7514,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3829,Z7703,(R u68 Z162 68)⟩,⟨(R u53 Z1030 53),Z5325,(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨Z2056,Z6226,Z2056,Z2056⟩,⟨(R u57 Z2921 57),Z7080,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u65 Z418 65),Z4284,(R (R Z7816 u47 47) u64 64),(R u65 Z418 65)⟩,⟨(R Z1313 u30 30),Z5474,(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨(R u124 Z2276 124),(R Z6489 u64 64),(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨(R u124 Z3099 124),(R Z7252 u30 30),(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩,⟨⟨(R u78 Z633 78),(R Z4500 u102 102),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R u124 Z1436 124),(R Z5675 u102 102),(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨Z2503,(R (R Z6706 u47 47) u64 64),Z2503,Z2503⟩,⟨Z3415,Z7403,Z3415,Z3415⟩⟩,⟨⟨(R u79 (R u78 Z788 78) 79),(R Z5082 u86 86),(R u79 (R u78 Z788 78) 79),(R u79 (R u78 Z788 78) 79)⟩,⟨Z1789,Z5864,Z1789,Z1789⟩,⟨(R u53 Z2732 53),Z6912,(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3641,(R Z7551 u64 64),Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3719,(R (R Z7596 u30 30) u64 64),(R u1 Z16 1)⟩,⟨Z888,(R Z5113 u86 86),Z888,Z888⟩,⟨(R u68 Z1848 68),(R Z6026 u64 64),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2756 53),(R Z6981 u64 64),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u65 Z206 65),Z3879,(R (R Z7740 u30 30) u64 64),(R u65 Z206 65)⟩,⟨(R u87 Z1158 87),(R Z5376 u106 106),(R u87 Z1158 87),(R u87 Z1158 87)⟩,⟨Z2145,Z6318,Z2145,Z2145⟩,⟨(R u121 Z2944 121),(R Z7135 u30 30),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R Z514 u15 15),Z4350,(R (R Z7847 u47 47) u64 64),(R Z514 u15 15)⟩,⟨Z1341,(R Z5523 u102 102),Z1341,Z1341⟩,⟨Z2339,(R Z6549 u30 30),Z2339,Z2339⟩,⟨Z3204,(R (R Z7291 u47 47) u64 64),Z3204,Z3204⟩⟩,⟨⟨(R u78 Z692 78),(R Z4584 u106 106),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨Z1553,(R Z5761 u106 106),Z1553,Z1553⟩,⟨Z2602,Z6773,Z2602,Z2602⟩,⟨Z3489,Z7456,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3758,(R Z7650 u30 30),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u87 Z954 87),(R Z5157 u86 86),(R u87 Z954 87),(R u87 Z954 87)⟩,⟨(R u53 (R u39 Z1885 39) 53),(R Z6098 u64 64),(R u53 (R u39 Z1885 39) 53),(R u53 (R u39 Z1885 39) 53)⟩,⟨Z2878,(R Z7026 u64 64),Z2878,Z2878⟩⟩,⟨⟨(R u87 (R u79 Z321 79) 87),(R (R Z4144 u86 86) u102 102),(R (R Z7768 u30 30) u64 64),(R u87 (R u79 Z321 79) 87)⟩,⟨(R u32 Z1197 32),Z5404,(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2219,Z6378,Z2219,Z2219⟩,⟨(R u63 (R u57 Z3010 57) 63),Z7174,(R u63 (R u57 Z3010 57) 63),(R u63 (R u57 Z3010 57) 63)⟩⟩,⟨⟨(R u4 Z555 4),Z4395,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1373,Z5553,Z1373,Z1373⟩,⟨Z2472,Z6610,Z2472,Z2472⟩,⟨Z3319,Z7338,Z3319,Z3319⟩⟩,⟨⟨(R u79 Z736 79),Z4644,(R u79 Z736 79),(R u79 Z736 79)⟩,⟨(R (R u32 Z1631 32) u64 64),Z5796,(R (R u32 Z1631 32) u64 64),(R (R u32 Z1631 32) u64 64)⟩,⟨Z2660,(R Z6839 u30 30),Z2660,Z2660⟩,⟨Z3563,Z7489,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3797,(R Z7677 u64 64),(R u4 Z145 4)⟩,⟨(R u68 Z999 68),(R Z5181 u86 86),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R (R (R u39 Z2001 39) u47 47) u55 55),Z6174,(R (R (R u39 Z2001 39) u47 47) u55 55),(R (R (R u39 Z2001 39) u47 47) u55 55)⟩,⟨Z2905,Z7051,Z2905,Z2905⟩⟩,⟨⟨(R u68 Z372 68),(R Z4181 u86 86),Z7801,(R u68 Z372 68)⟩,⟨(R u121 Z1271 121),(R Z5447 u102 102),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2241,(R Z6446 u64 64),Z2241,Z2241⟩,⟨(R u124 Z3087 124),(R Z7217 u30 30),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨Z595,(R Z4481 u102 102),Z595,Z595⟩,⟨(R u32 Z1395 32),Z5577,(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨Z2491,(R Z6662 u47 47),Z2491,Z2491⟩,⟨Z3373,Z7375,Z3373,Z3373⟩⟩,⟨⟨(R u79 Z752 79),Z4687,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1734,Z5826,Z1734,Z1734⟩,⟨(R u124 Z2700 124),(R Z6883 u64 64),(R u124 Z2700 124),(R u124 Z2700 124)⟩,⟨Z3596,(R Z7525 u30 30),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3833,(R Z7715 u47 47),(R u68 Z166 68)⟩,⟨(R u53 Z1043 53),Z5332,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R (R Z2078 u102 102) u103 103),Z6246,(R (R Z2078 u102 102) u103 103),(R (R Z2078 u102 102) u103 103)⟩,⟨(R u57 Z2928 57),(R Z7085 u30 30),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u65 Z427 65),Z4291,(R (R Z7827 u46 46) u47 47),(R u65 Z427 65)⟩,⟨Z1317,Z5479,Z1317,Z1317⟩,⟨(R Z2290 u106 106),(R Z6494 u30 30),(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u124 Z3103 124),Z7257,(R u124 Z3103 124),(R u124 Z3103 124)⟩⟩,⟨⟨(R u79 Z638 79),(R Z4555 u106 106),(R u79 Z638 79),(R u79 Z638 79)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5681 u102 102),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6716,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3422,Z7421,Z3422,Z3422⟩⟩,⟨⟨(R u78 Z799 78),(R (R Z5090 u86 86) u102 102),(R u78 Z799 78),(R u78 Z799 78)⟩,⟨(R Z1813 u103 103),Z5962,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u117 Z2738 117),(R Z6931 u64 64),(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3649,(R Z7558 u47 47),Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3726,Z7625,(R u65 Z23 65)⟩,⟨(R Z911 u86 86),(R (R Z5131 u86 86) u102 102),(R Z911 u86 86),(R Z911 u86 86)⟩,⟨(R u68 Z1857 68),Z6046,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2760 53),(R Z6995 u30 30),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u65 Z213 65),Z3883,(R (R Z7751 u30 30) u47 47),(R u65 Z213 65)⟩,⟨(R u87 Z1164 87),Z5383,(R u87 Z1164 87),(R u87 Z1164 87)⟩,⟨(R Z2157 u46 46),(R Z6334 u46 46),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u57 Z2952 57),(R Z7144 u64 64),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u79 Z520 79),Z4362,(R (R Z7852 u47 47) u64 64),(R u79 Z520 79)⟩,⟨Z1347,(R Z5527 u102 102),Z1347,Z1347⟩,⟨Z2346,(R (R Z6557 u30 30) u47 47),Z2346,Z2346⟩,⟨Z3209,Z7299,Z3209,Z3209⟩⟩,⟨⟨(R u78 Z696 78),Z4604,(R u78 Z696 78),(R u78 Z696 78)⟩,⟨(R u63 Z1566 63),(R Z5766 u106 106),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨Z2610,(R Z6789 u46 46),Z2610,Z2610⟩,⟨Z3500,(R Z7464 u46 46),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3762,(R Z7656 u46 46),(R u68 (R u65 Z62 65) 68)⟩,⟨Z967,(R Z5163 u86 86),Z967,Z967⟩,⟨(R (R Z1919 u102 102) u103 103),Z6118,(R (R Z1919 u102 102) u103 103),(R (R Z1919 u102 102) u103 103)⟩,⟨Z2890,(R Z7030 u64 64),Z2890,Z2890⟩⟩,⟨⟨(R u4 Z340 4),(R Z4158 u86 86),(R Z7783 u46 46),(R u4 Z340 4)⟩,⟨(R u87 Z1215 87),(R Z5419 u102 102),(R u87 Z1215 87),(R u87 Z1215 87)⟩,⟨Z2224,(R Z6398 u64 64),Z2224,Z2224⟩,⟨(R u57 Z3014 57),Z7188,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u4 Z563 4),Z4402,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1377,Z5559,Z1377,Z1377⟩,⟨(R (R Z2479 u47 47) u64 64),(R Z6626 u64 64),(R (R Z2479 u47 47) u64 64),(R (R Z2479 u47 47) u64 64)⟩,⟨Z3327,(R Z7354 u30 30),Z3327,Z3327⟩⟩,⟨⟨(R u79 Z740 79),Z4656,(R u79 Z740 79),(R u79 Z740 79)⟩,⟨(R u65 Z1689 65),Z5802,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2666,(R (R Z6847 u30 30) u64 64),Z2666,Z2666⟩,⟨Z3574,(R Z7502 u30 30),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3803,(R (R Z7682 u46 46) u47 47),(R u4 Z153 4)⟩,⟨(R u68 Z1008 68),Z5313,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u39 Z2033 39),Z6190,(R u39 Z2033 39),(R u39 Z2033 39)⟩,⟨Z2909,Z7056,Z2909,Z2909⟩⟩,⟨⟨(R u68 Z379 68),Z4256,Z7806,(R u68 Z379 68)⟩,⟨(R u121 Z1279 121),(R Z5464 u106 106),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2246,(R Z6454 u30 30),Z2246,Z2246⟩,⟨(R u124 Z3091 124),Z7231,(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨(R (R Z622 u14 14) u15 15),(R Z4487 u102 102),(R (R Z622 u14 14) u15 15),(R (R Z622 u14 14) u15 15)⟩,⟨(R u32 Z1405 32),(R (R Z5664 u102 102) u106 106),(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨Z2495,(R Z6674 u46 46),Z2495,Z2495⟩,⟨Z3380,Z7390,Z3380,Z3380⟩⟩,⟨⟨(R u79 Z756 79),Z4702,(R u79 Z756 79),(R u79 Z756 79)⟩,⟨Z1741,Z5838,Z1741,Z1741⟩,⟨(R u124 Z2707 124),Z6901,(R u124 Z2707 124),(R u124 Z2707 124)⟩,⟨Z3617,(R (R Z7530 u30 30) u64 64),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3840,(R Z7723 u46 46),(R u68 Z170 68)⟩,⟨(R u117 Z1067 117),Z5338,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R Z2082 u102 102),Z6262,(R Z2082 u102 102),(R Z2082 u102 102)⟩,⟨(R u121 Z2932 121),Z7107,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z436,Z4300,(R Z7833 u46 46),Z436⟩,⟨Z1325,Z5484,Z1325,Z1325⟩,⟨(R (R (R Z2319 u46 46) u47 47) u61 61),Z6514,(R (R (R Z2319 u46 46) u47 47) u61 61),(R (R (R Z2319 u46 46) u47 47) u61 61)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7268 u46 46),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u78 Z679 78),(R Z4560 u106 106),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1476,(R Z5688 u102 102),Z1476,Z1476⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6733,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3428,(R Z7430 u46 46),Z3428,Z3428⟩⟩,⟨⟨(R u65 Z843 65),(R Z5095 u86 86),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1817 u103 103),Z5978,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u117 Z2742 117),Z6944,(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3675,(R Z7562 u46 46),Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3732,(R Z7640 u47 47),(R u65 Z27 65)⟩,⟨(R Z916 u86 86),(R (R Z5136 u86 86) u102 102),(R Z916 u86 86),(R Z916 u86 86)⟩,⟨(R u68 Z1863 68),(R Z6061 u30 30),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2780 117),Z7003,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨Z244,Z3910,(R (R Z7758 u30 30) u64 64),Z244⟩,⟨(R u87 Z1176 87),Z5392,(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z2198,(R Z6348 u64 64),Z2198,Z2198⟩,⟨(R u57 Z2956 57),(R Z7159 u46 46),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u79 Z532 79),(R Z4381 u106 106),(R u79 Z532 79),(R u79 Z532 79)⟩,⟨Z1361,(R Z5543 u106 106),Z1361,Z1361⟩,⟨(R u78 Z2390 78),(R (R Z6565 u30 30) u64 64),(R u78 Z2390 78),(R u78 Z2390 78)⟩,⟨(R (R u63 (R (R (R Z3235 u47 47) u55 55) u61 61) 63) u64 64),(R Z7306 u64 64),(R (R u63 (R (R (R Z3235 u47 47) u55 55) u61 61) 63) u64 64),(R (R u63 (R (R (R Z3235 u47 47) u55 55) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u78 Z700 78),Z4624,(R u78 Z700 78),(R u78 Z700 78)⟩,⟨(R u87 (R u79 Z1596 79) 87),(R Z5772 u106 106),(R u87 (R u79 Z1596 79) 87),(R u87 (R u79 Z1596 79) 87)⟩,⟨(R Z2634 u55 55),(R Z6808 u30 30),(R Z2634 u55 55),(R Z2634 u55 55)⟩,⟨Z3527,(R Z7478 u64 64),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3778,(R Z7663 u46 46),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u4 Z978 4),(R Z5168 u86 86),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R Z1945 u46 46),(R Z6130 u30 30),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨Z2896,(R Z7034 u47 47),Z2896,Z2896⟩⟩,⟨⟨(R u4 Z347 4),(R Z4165 u86 86),(R (R Z7791 u46 46) u47 47),(R u4 Z347 4)⟩,⟨(R u57 Z1239 57),Z5424,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2233,(R Z6409 u30 30),Z2233,Z2233⟩,⟨(R u124 (R u121 Z3029 121) 124),Z7197,(R u124 (R u121 Z3029 121) 124),(R u124 (R u121 Z3029 121) 124)⟩⟩,⟨⟨(R u68 Z577 68),Z4413,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1387,Z5564,Z1387,Z1387⟩,⟨Z2483,(R Z6638 u46 46),Z2483,Z2483⟩,⟨Z3341,(R Z7360 u30 30),Z3341,Z3341⟩⟩,⟨⟨(R u79 Z744 79),Z4667,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u65 Z1700 65),Z5809,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2690 u60 60),(R Z6855 u64 64),(R Z2690 u60 60),(R Z2690 u60 60)⟩,⟨Z3585,(R Z7508 u46 46),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3823,(R Z7691 u30 30),(R u4 Z157 4)⟩,⟨(R u68 Z1015 68),Z5320,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u39 Z2040 39),Z6206,(R u39 Z2040 39),(R u39 Z2040 39)⟩,⟨(R u57 Z2916 57),(R Z7072 u30 30),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4268 u102 102),(R Z7811 u64 64),(R u1 Z392 1)⟩,⟨Z1302,(R Z5468 u106 106),Z1302,Z1302⟩,⟨(R Z2266 u60 60),Z6470,(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨(R u124 Z3095 124),Z7243,(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩,⟨⟨(R u79 (R u78 Z627 78) 79),(R Z4492 u102 102),(R u79 (R u78 Z627 78) 79),(R u79 (R u78 Z627 78) 79)⟩,⟨(R u124 Z1424 124),(R (R Z5668 u102 102) u106 106),(R u124 Z1424 124),(R u124 Z1424 124)⟩,⟨Z2499,(R (R Z6690 u46 46) u47 47),Z2499,Z2499⟩,⟨Z3386,(R Z7397 u64 64),Z3386,Z3386⟩⟩,⟨⟨(R u32 Z778 32),Z4716,(R u32 Z778 32),(R u32 Z778 32)⟩,⟨(R (R Z1763 u102 102) u106 106),Z5848,(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨(R u53 Z2722 53),(R Z6907 u30 30),(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3633,(R Z7538 u64 64),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3866,(R Z7730 u47 47),(R u68 Z174 68)⟩,⟨Z1088,(R Z5356 u102 102),Z1088,Z1088⟩,⟨(R u57 Z2095 57),Z6286,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2936 121),(R Z7117 u64 64),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R Z461 u14 14),(R Z4322 u102 102),(R Z7838 u46 46),(R Z461 u14 14)⟩,⟨Z1330,Z5492,Z1330,Z1330⟩,⟨Z2323,(R Z6532 u64 64),Z2323,Z2323⟩,⟨(R (R (R (R Z3181 u30 30) u46 46) u61 61) u64 64),(R Z7279 u46 46),(R (R (R (R Z3181 u30 30) u46 46) u61 61) u64 64),(R (R (R (R Z3181 u30 30) u46 46) u61 61) u64 64)⟩⟩,⟨⟨(R u78 Z684 78),(R Z4568 u106 106),(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z1497,(R Z5694 u102 102),Z1497,Z1497⟩,⟨Z2560,Z6742,Z2560,Z2560⟩,⟨Z3445,(R Z7440 u46 46),Z3445,Z3445⟩⟩,⟨⟨Z859,(R Z5100 u86 86),Z859,Z859⟩,⟨(R u4 Z1827 4),(R Z5990 u30 30),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2747 117),(R Z6958 u64 64),(R u117 Z2747 117),(R u117 Z2747 117)⟩,⟨Z3686,Z7573,Z3686,Z3686⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34919 ok34919)
