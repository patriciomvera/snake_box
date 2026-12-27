import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1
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
private def s27771 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 3424633) (lf 90119) (lf 90119)) (node (lf 3825606697) (lf 12214452278) (lf 3825606697) (lf 3825606697)) (node (lf 51132458639373) (lf 124807321976892) (lf 51132458639373) (lf 51132458639373)) (node (lf 13577312605488510992432) (lf 1044939577892864032) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 7379454317793767374980) (lf 1144013270459334708) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 12550824099) (lf 16912449614) (lf 12550824099) (lf 12550824099)) (node (lf 135804250415255) (lf 999895883695128588) (lf 135804250415255) (lf 135804250415255)) (node (lf 7047159865) (lf 891813887463702584) (lf 7047159865) (lf 7047159865))) (node (node (lf 14161207443) (lf 17046757502) (lf 14161207443) (lf 14161207443)) (node (lf 833265998702641304) (lf 1022424876948422668) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 1585320401323032608) (lf 999900281875922958) (lf 1585320401323032608) (lf 1585320401323032608)) (lf 3260685)) (node (node (lf 103364831690900) (lf 1035953265466703918) (lf 103364831690900) (lf 103364831690900)) (node (lf 112713432342723) (lf 1022435873004388378) (lf 112713432342723) (lf 112713432342723)) (node (lf 1080992019110461608) (lf 846759199492243478) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3359055))) (node (node (node (lf 1335435) (lf 3441023) (lf 1335435) (lf 1335435)) (node (lf 3154468899) (lf 9372080996614564446262) (lf 3154468899) (lf 3154468899)) (node (lf 12322920481182758518798) (lf 124809066823768) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 974947) (lf 855787294299750436) (lf 974947) (lf 974947))) (node (node (lf 9887797105876965343236) (lf 12483338298) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 134702859493557) (lf 125358956118106) (lf 134702859493557) (lf 134702859493557)) (node (lf 6510288969) (lf 122055186677772) (lf 6510288969) (lf 6510288969)) (node (lf 14020088513050675347548) (lf 8560226102284798001212) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 819738705199775878) (lf 1080989263955099748) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 9224227824150620029082) (lf 1022420479036063758) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1876195) (lf 999917874062229518) (lf 1876195) (lf 1876195)) (lf 3178789)) (node (node (lf 15100813465) (lf 837768491972378676) (lf 15100813465) (lf 15100813465)) (node (lf 963880284776317062) (lf 124809469231136) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 109412288176133264657432618) (lf 1044957169407819798) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3293529))) (node (node (node (lf 188423) (lf 119855827861550) (lf 188423) (lf 188423)) (node (lf 11142328842871013457958) (lf 125356808634426) (lf 11142328842871013457958) (lf 11142328842871013457958)) (node (lf 132506252353737) (lf 124809469624400) (lf 132506252353737) (lf 132506252353737)) (node (lf 1859795) (lf 999900284157624368) (lf 1859795) (lf 1859795))) (node (node (lf 2214731791) (lf 1080976069815566412) (lf 2214731791) (lf 2214731791)) (node (lf 105015777091763) (lf 139653412798566) (lf 105015777091763) (lf 105015777091763)) (node (lf 12765696388194831515674) (lf 855768601125404686) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 17114718431) (lf 122058944774212) (lf 17114718431) (lf 17114718431))) (node (node (lf 10268893333) (lf 1135006070465789998) (lf 10268893333) (lf 10268893333)) (node (lf 139100906021045) (lf 1022418280415428628) (lf 139100906021045) (lf 139100906021045)) (node (lf 9003074083391570215076) (lf 936853186030469140) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3457327)) (node (node (lf 125905424130211) (lf 963869282075787316) (lf 125905424130211) (lf 125905424130211)) (node (lf 13490512069) (lf 846767996055027750) (lf 13490512069) (lf 13490512069)) (node (lf 8389533805) (lf 972881983452151834) (lf 8389533805) (lf 8389533805)) (lf 3490145))) (node (node (node (lf 79791760605869320014184452) (lf 98965106835508) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 131953274978448) (lf 125358016593996) (lf 131953274978448) (lf 131953274978448)) (node (lf 14698569875) (lf 675616916093714444) (lf 14698569875) (lf 14698569875)) (node (lf 1040503) (lf 972874282710007856) (lf 1040503) (lf 1040503))) (node (node (lf 11879587985) (lf 15033171973) (lf 11879587985) (lf 11879587985)) (node (lf 9076653869361651826838) (lf 9371981942711529554020) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1567320846489067596) (lf 6789149494732342476814) (lf 1567320846489067596) (lf 1567320846489067596)) (lf 3293443)) (node (node (lf 12550627467) (lf 125351037091886) (lf 12550627467) (lf 12550627467)) (node (lf 175925887369248) (lf 1022424877619511318) (lf 175925887369248) (lf 175925887369248)) (node (lf 57731273498665) (lf 7969714098252183502870) (lf 57731273498665) (lf 57731273498665)) (lf 3440961)) (node (node (lf 127004935774371) (lf 8486484157588052852788) (lf 127004935774371) (lf 127004935774371)) (node (lf 13758980291) (lf 1022431476434206768) (lf 13758980291) (lf 13758980291)) (node (lf 7584211047) (lf 999895885037305888) (lf 7584211047) (lf 7584211047)) (lf 3539307)))) (node (node (node (node (lf 286739) (lf 3187075) (lf 286739) (lf 286739)) (node (lf 11879653543) (lf 123157516910646) (lf 11879653543) (lf 11879653543)) (node (lf 130306155323589) (lf 1022425979681292348) (lf 130306155323589) (lf 130306155323589)) (node (lf 16175194345) (lf 891800693324169248) (lf 16175194345) (lf 16175194345))) (node (node (lf 1812062219) (lf 981884783385329718) (lf 1812062219) (lf 1812062219)) (node (lf 33538930286613) (lf 1135026961187029070) (lf 33538930286613) (lf 33538930286613)) (node (lf 135804653068439) (lf 7674674273965792755724) (lf 135804653068439) (lf 135804653068439)) (node (lf 1693418338057388088) (lf 999917876880801848) (lf 1693418338057388088) (lf 1693418338057388088))) (node (node (lf 1220629) (lf 1035945571099918422) (lf 1220629) (lf 1220629)) (node (lf 11585104750433446281258) (lf 124803965747212) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 15101321425) (lf 999902480899211278) (lf 15101321425) (lf 15101321425)) (lf 3195157)) (node (node (lf 2214813719) (lf 1135039055815114798) (lf 2214813719) (lf 2214813719)) (node (lf 1026930679425286276) (lf 1022407286104293408) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1080992018976014504) (lf 104463671722006) (lf 1080992018976014504) (lf 1080992018976014504)) (lf 3490127))) (node (node (node (lf 1597603) (lf 1105925) (lf 1597603) (lf 1597603)) (node (lf 102266058326154) (lf 8412634134196832010298) (lf 102266058326154) (lf 102266058326154)) (node (lf 62127843434573) (lf 1022431477776384068) (lf 62127843434573) (lf 62127843434573)) (node (lf 811059) (lf 8560081975002093977638) (lf 811059) (lf 811059))) (node (node (lf 918813498284261508) (lf 1026922978548154426) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 103915996881045) (lf 139652607492186) (lf 103915996881045) (lf 103915996881045)) (node (lf 123709622509721) (lf 8559955861018387841038) (lf 123709622509721) (lf 123709622509721)) (node (lf 114852565098911132447113276) (lf 122058945577028) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 963870385950048390) (lf 1144039658738401380) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1548349) (lf 936826794463068174) (lf 1548349) (lf 1548349)) (node (lf 1876069) (lf 999881590580625428) (lf 1876069) (lf 1876069)) (lf 3162407)) (node (node (lf 2886000675) (lf 8264979113515059462196) (lf 2886000675) (lf 2886000675)) (node (lf 1035945575395639430) (lf 1022418281489170468) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1941675) (lf 855771900465643546) (lf 1941675) (lf 1941675)) (lf 3440987))) (node (node (node (lf 1237127) (lf 125353251864622) (lf 1237127) (lf 1237127)) (node (lf 1450033) (lf 139650460008506) (lf 1450033) (lf 1450033)) (node (lf 1080978823225868432) (lf 1044959922616074328) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 2007157) (lf 8560136023695180660784) (lf 2007157) (lf 2007157))) (node (node (lf 3288473613) (lf 1105998) (lf 3288473613) (lf 3288473613)) (node (lf 135802505339063) (lf 8486529212276024311894) (lf 135802505339063) (lf 135802505339063)) (node (lf 1126021967331868874) (lf 999883789201260558) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 17114833137) (lf 122059078991942) (lf 17114833137) (lf 17114833137))) (node (node (lf 10805780629) (lf 12214255662) (lf 10805780629) (lf 10805780629)) (node (lf 140200551866551) (lf 1022425976996937748) (lf 140200551866551) (lf 140200551866551)) (node (lf 108203214782563847118798886) (lf 6789095455934860443670) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3473717)) (node (node (lf 8412526037914533249156) (lf 1144013269854961716) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 14027399365) (lf 1022425978204897318) (lf 14027399365) (lf 14027399365)) (node (lf 7315693645) (lf 999913476820959258) (lf 7315693645) (lf 7315693645)) (lf 3457381))) (node (node (node (lf 1384583) (lf 963869282075574279) (lf 1384583) (lf 1384583)) (node (lf 3959857203) (lf 139651667968076) (lf 3959857203) (lf 3959857203)) (node (lf 48934106488855) (lf 855771899526119436) (lf 48934106488855) (lf 48934106488855)) (node (lf 8523800679) (lf 855787295641927736) (lf 8523800679) (lf 8523800679))) (node (node (lf 1543675923) (lf 15301910628) (lf 1543675923) (lf 1543675923)) (node (lf 3825655861) (lf 1022395190134030348) (lf 3825655861) (lf 3825655861)) (node (lf 140202699612375) (lf 7674593210272011567118) (lf 140202699612375) (lf 140202699612375)) (lf 3514795)) (node (node (lf 10805797013) (lf 14630469678) (lf 10805797013) (lf 10805797013)) (node (lf 13356277955) (lf 124804636835862) (lf 13356277955) (lf 13356277955)) (node (lf 7584161893) (lf 7674593214670058078230) (lf 7584161893) (lf 7584161893)) (lf 3178821)) (node (node (lf 1035920284480454790) (lf 9371954894725486215220) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 14698504331) (lf 122057602654256) (lf 14698504331) (lf 14698504331)) (node (lf 8523735143) (lf 7969822190140798730272) (lf 8523735143) (lf 8523735143)) (lf 3441009)))) (node (node (node (node (lf 1204357) (lf 3416479) (lf 1204357) (lf 1204357)) (node (lf 12416524453) (lf 138550679928886) (lf 12416524453) (lf 12416524453)) (node (lf 936861435992506508) (lf 103360737542204) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 16175145137) (lf 999917875270189088) (lf 16175145137) (lf 16175145137))) (node (node (lf 13624254603) (lf 1080963975053443126) (lf 13624254603) (lf 13624254603)) (node (lf 93091568025198314593337380) (lf 119861129461846) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 9076798002144061571222) (lf 7969840193544191967244) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1007707) (lf 104466221858876) (lf 1007707) (lf 1007707))) (node (node (lf 12147925139) (lf 1035947770123173978) (lf 12147925139) (lf 12147925139)) (node (lf 11585104749883086422042) (lf 1022399588314824718) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 123709622460577) (lf 122058542530574) (lf 123709622460577) (lf 123709622460577)) (lf 3326229)) (node (node (lf 157232310468630) (lf 100067638165556) (lf 157232310468630) (lf 157232310468630)) (node (lf 56630151028807) (lf 846764697520144416) (lf 56630151028807) (lf 56630151028807)) (node (lf 893003) (lf 882787996511272982) (lf 893003) (lf 893003)) (lf 3359063))) (node (node (node (lf 303109) (lf 98965106622510) (lf 303109) (lf 303109)) (node (lf 3288637453) (lf 981886979388588090) (lf 3288637453) (lf 3288637453)) (node (lf 62128917192781) (lf 1044959921273897028) (lf 62128917192781) (lf 62128917192781)) (node (lf 2007267) (lf 7969822193439333613606) (lf 2007267) (lf 2007267))) (node (node (lf 5301723147) (lf 112159246368844) (lf 5301723147) (lf 5301723147)) (node (lf 9002839869819446395028) (lf 138553498501216) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 119311374549144) (lf 855766402102116366) (lf 119311374549144) (lf 119311374549144)) (node (lf 2089087) (lf 114361960726608) (lf 2089087) (lf 2089087))) (node (node (lf 3825410071) (lf 1135039056419192944) (lf 3825410071) (lf 3825410071)) (node (lf 4094124085) (lf 124809469083662) (lf 4094124085) (lf 4094124085)) (node (lf 130307766132933) (lf 7674566191972782178324) (lf 130307766132933) (lf 130307766132933)) (lf 3375405)) (node (node (lf 11476983971) (lf 9371783757939645825076) (lf 11476983971) (lf 11476983971)) (node (lf 5973286983) (lf 1022425978070679588) (lf 5973286983) (lf 5973286983)) (node (lf 1859787) (lf 999887088541499418) (lf 1859787) (lf 1859787)) (lf 3195229))) (node (node (node (lf 598023) (lf 131948911902727) (lf 598023) (lf 598023)) (node (lf 401449) (lf 8855464078357723643962) (lf 401449) (lf 401449)) (node (lf 1728595) (lf 5903597691702104670220) (lf 1728595) (lf 1728595)) (node (lf 8389566565) (lf 122058542809136) (lf 8389566565) (lf 8389566565))) (node (node (lf 5436219409) (lf 126452897726542) (lf 5436219409) (lf 5436219409)) (node (lf 100617327796375) (lf 8855464095949909688410) (lf 100617327796375) (lf 100617327796375)) (node (lf 9224371956382669815962) (lf 855771899660337166) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 17047716080) (lf 1044957173300133968) (lf 17047716080) (lf 17047716080))) (node (node (lf 14563942553) (lf 12482723886) (lf 14563942553) (lf 14563942553)) (node (lf 17047216314) (lf 1044959918052671508) (lf 17047216314) (lf 17047216314)) (node (lf 9076870068535266394310) (lf 693636812161368086) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3391803)) (node (node (lf 56627600613411) (lf 125356405981236) (lf 56627600613411) (lf 56627600613411)) (node (lf 15638077641) (lf 1044959919260631078) (lf 15638077641) (lf 15638077641)) (node (lf 893005) (lf 6789149504627947126816) (lf 893005) (lf 893005)) (lf 3424615))) (node (node (node (lf 1384581) (lf 1026919680013271092) (lf 1384581) (lf 1384581)) (node (lf 3959840787) (lf 8855473095452583051340) (lf 3959840787) (lf 3959840787)) (node (lf 12618104419007622332438) (lf 999887087601975308) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 7986798647) (lf 936853188446388280) (lf 7986798647) (lf 7986798647))) (node (node (lf 1812127763) (lf 16107217008) (lf 1812127763) (lf 1812127763)) (node (lf 466997) (lf 1022405085738827788) (lf 466997) (lf 466997)) (node (lf 139652943790294) (lf 6789194530728616263694) (lf 139652943790294) (lf 139652943790294)) (lf 3211529)) (node (node (lf 12684845205) (lf 16107044910) (lf 12684845205) (lf 12684845205)) (node (lf 14161600707) (lf 1022407285701640218) (lf 14161600707) (lf 14161600707)) (node (lf 108807456308923179341512744) (lf 7674638250666331865110) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3293509)) (node (node (lf 1384489) (lf 8855473082258443518004) (lf 1384489) (lf 1384489)) (node (lf 51132458688581) (lf 1022420481854636088) (lf 51132458688581) (lf 51132458688581)) (node (lf 8523735087) (lf 7969840204539308245024) (lf 8523735087) (lf 8523735087)) (lf 3539313)))) (node (node (node (node (lf 1204359) (lf 3539325) (lf 1204359) (lf 1204359)) (node (lf 15637881001) (lf 8486529194683838267446) (lf 15637881001) (lf 15637881001)) (node (lf 1062963875027648652) (lf 1044938474623098940) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 974965) (lf 6936768495413189017636) (lf 974965) (lf 974965))) (node (node (lf 11476885643) (lf 1144014369836744758) (lf 11476885643) (lf 11476885643)) (node (lf 101716973740181) (lf 131955757547606) (lf 101716973740181) (lf 101716973740181)) (node (lf 1777753) (lf 999906878811570188) (lf 1777753) (lf 1777753)) (node (lf 2056411) (lf 999907981544439868) (lf 2056411) (lf 2056411))) (node (node (lf 5838921751) (lf 1035951068658057312) (lf 5838921751) (lf 5838921751)) (node (lf 105015911276699) (lf 1130494775464869902) (lf 105015911276699) (lf 105015911276699)) (node (lf 827491) (lf 7674737325460087685134) (lf 827491) (lf 827491)) (lf 3326231)) (node (node (lf 1318945) (lf 8855256909476329340980) (lf 1318945) (lf 1318945)) (node (lf 98530627489893313900199942) (lf 1022425977802244128) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 909355) (lf 936831192039817238) (lf 909355) (lf 909355)) (lf 3178841))) (node (node (node (lf 1351813) (lf 5234868231) (lf 1351813) (lf 1351813)) (node (lf 11068532865974057385996) (lf 1135009369000886330) (lf 11068532865974057385996) (lf 11068532865974057385996)) (node (lf 132505178579145) (lf 124809469542470) (lf 132505178579145) (lf 132505178579145)) (node (lf 2023635) (lf 999913477626265638) (lf 2023635) (lf 2023635))) (node (node (lf 9664848006) (lf 13691314252) (lf 9664848006) (lf 9664848006)) (node (lf 31339772698647) (lf 138553766936676) (lf 31339772698647) (lf 31339772698647)) (node (lf 12765696388745191374922) (lf 675618015605342222) (lf 12765696388745191374922) (lf 12765696388745191374922)) (node (lf 210015244730478) (lf 14899724380) (lf 210015244730478) (lf 210015244730478))) (node (node (lf 5972893717) (lf 98961281417262) (lf 5972893717) (lf 5972893717)) (node (lf 8389107765) (lf 1022405086275698708) (lf 8389107765) (lf 8389107765)) (node (lf 9003074085041039229124) (lf 7674638249566820237332) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3522861)) (node (node (lf 6778331173) (lf 8412634130898297126964) (lf 6778331173) (lf 6778331173)) (node (lf 7047028805) (lf 1044959919126413348) (lf 7047028805) (lf 7047028805)) (node (lf 1663147) (lf 855785094605373466) (lf 1663147) (lf 1663147)) (lf 3318163))) (node (node (node (lf 598033) (lf 139647037456430) (lf 598033) (lf 598033)) (node (lf 11879645328) (lf 1144026463994495052) (lf 11879645328) (lf 11879645328)) (node (lf 14698602707) (lf 999880490532110348) (lf 14698602707) (lf 14698602707)) (node (lf 16980549813) (lf 999907980739133488) (lf 16980549813) (lf 16980549813))) (node (node (lf 14026940559) (lf 138547525812302) (lf 14026940559) (lf 14026940559)) (node (lf 7010591510958326464662) (lf 8855464099248444571744) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 68725987057741) (lf 999887087736193038) (lf 68725987057741) (lf 68725987057741)) (lf 16913400032)) (node (node (lf 3959644179) (lf 1144026463994478638) (lf 3959644179) (lf 3959644179)) (node (lf 4094042145) (lf 1022413882503069718) (lf 4094042145) (lf 4094042145)) (node (lf 9076870067985174806694) (lf 855771900197208086) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3522875)) (node (node (lf 88859811084653856798556166) (lf 139650057355316) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 6107537483) (lf 124807321878576) (lf 6107537483) (lf 6107537483)) (node (lf 16980484325) (lf 855780696961450016) (lf 16980484325) (lf 16980484325)) (lf 3260777))) (node (node (node (lf 1646737) (lf 1080962875676033076) (lf 1646737) (lf 1646737)) (node (lf 12148170899) (lf 15033172046) (lf 12148170899) (lf 12148170899)) (node (lf 122610110881991) (lf 855780695619272716) (lf 122610110881991) (lf 122610110881991)) (node (lf 17114783927) (lf 1044939579503476792) (lf 17114783927) (lf 17114783927))) (node (node (lf 12013707411) (lf 16912449543) (lf 12013707411) (lf 12013707411)) (node (lf 101717107974297) (lf 1022418279878557708) (lf 101717107974297) (lf 101717107974297)) (node (lf 53332555735073) (lf 999895883829346318) (lf 53332555735073) (lf 53332555735073)) (lf 3326217)) (node (node (lf 12684894349) (lf 1135024762163740718) (lf 12684894349) (lf 12684894349)) (node (lf 11953832472922519257092) (lf 1022420479841370138) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 132506789404841) (lf 7305739397988488773654) (lf 132506789404841) (lf 132506789404841)) (lf 3260743)) (node (node (lf 7046766631) (lf 9371783759039157452854) (lf 7046766631) (lf 7046766631)) (node (lf 44535388872717) (lf 1022435875017654328) (lf 44535388872717) (lf 44535388872717)) (node (lf 17114718439) (lf 936853186835775520) (lf 17114718439) (lf 17114718439)) (lf 3539315))))) (node (node (node (node (node (lf 155655) (lf 3449251) (lf 155655) (lf 155655)) (node (lf 7046832169) (lf 963870381587415094) (lf 7046832169) (lf 7046832169)) (node (lf 100344827939109294114947084) (lf 882808887701962812) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 13577312605488510795824) (lf 7674728328156437577760) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 1138699) (lf 837769595174993974) (lf 1138699) (lf 1138699)) (node (lf 12550824083) (lf 17046683726) (lf 12550824083) (lf 12550824083)) (node (lf 122609976631447) (lf 8560081960708442816524) (lf 122609976631447) (lf 122609976631447)) (node (lf 1693418338862825560) (lf 999907981276004408) (lf 1693418338862825560) (lf 1693418338862825560))) (node (node (lf 12013756563) (lf 981902375571374166) (lf 12013756563) (lf 12013756563)) (node (lf 101717040758936) (lf 1022425976460066828) (lf 101717040758936) (lf 101717040758936)) (node (lf 123710025179345) (lf 8560117990604973473806) (lf 123710025179345) (lf 123710025179345)) (lf 3326221)) (node (node (lf 103364831690892) (lf 1080989262411497518) (lf 103364831690892) (lf 103364831690892)) (node (lf 125907840311491) (lf 124804905271322) (lf 125907840311491) (lf 125907840311491)) (node (lf 8855486620552901755048) (lf 999902481436082198) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3408207))) (node (node (node (lf 1597579) (lf 3473791) (lf 1597579) (lf 1597579)) (node (lf 3959808043) (lf 918836583800078394) (lf 3959808043) (lf 3959808043)) (node (lf 12322920480632667160590) (lf 15235268700) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 974931) (lf 999902482375606308) (lf 974931) (lf 974931))) (node (node (lf 9731940491) (lf 12483354682) (lf 9731940491) (lf 9731940491)) (node (lf 101716973625493) (lf 126458467762266) (lf 101716973625493) (lf 101716973625493)) (node (lf 6510288921) (lf 5903624714399380570126) (lf 6510288921) (lf 6510288921)) (node (lf 14020088513050675347516) (lf 972880879779774524) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 963853893275631750) (lf 1135032459349426276) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 9224227824150619963546) (lf 124807321600014) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1892579) (lf 122055320895502) (lf 1892579) (lf 1892579)) (lf 3195173)) (node (node (lf 15100813457) (lf 102266661453876) (lf 15100813457) (lf 15100813457)) (node (lf 1035937878814244998) (lf 1044959918857977888) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1958125) (lf 6051252716781923729434) (lf 1958125) (lf 1958125)) (lf 3342681))) (node (node (node (lf 319495) (lf 123154228576302) (lf 319495) (lf 319495)) (node (lf 11142328842871013457934) (lf 126456320278586) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 132506252353681) (lf 1044959922079203408) (lf 132506252353681) (lf 132506252353681)) (node (lf 1859763) (lf 8560118009296671146032) (lf 1859763) (lf 1859763))) (node (node (lf 3288473615) (lf 1135019265209892940) (lf 3288473615) (lf 3288473615)) (node (lf 101717107957911) (lf 138554572243056) (lf 101717107957911) (lf 101717107957911)) (node (lf 122610245066907) (lf 7231817309306648477710) (lf 122610245066907) (lf 122610245066907)) (node (lf 17114718399) (lf 999913479773749318) (lf 17114718399) (lf 17114718399))) (node (node (lf 10805780631) (lf 1144013269854748718) (lf 10805780631) (lf 10805780631)) (node (lf 16980091067) (lf 846758100450377748) (lf 16980091067) (lf 16980091067)) (node (lf 1892455) (lf 999907978860085268) (lf 1892455) (lf 1892455)) (lf 3522863)) (node (node (lf 125906229436579) (lf 1008905279020580916) (lf 125906229436579) (lf 125906229436579)) (node (lf 14027399367) (lf 1022420480646676518) (lf 14027399367) (lf 14027399367)) (node (lf 7584194637) (lf 104463940157466) (lf 7584194637) (lf 7584194637)) (lf 3514795))) (node (node (node (lf 1106053) (lf 12080685108) (lf 1106053) (lf 1106053)) (node (lf 131953274978448) (lf 126457528238156) (lf 131953274978448) (lf 131953274978448)) (node (lf 981902380672499858) (lf 6493947545257412608012) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 974951) (lf 999917876343930928) (lf 974951) (lf 974951))) (node (node (lf 14027071633) (lf 15033475168) (lf 14027071633) (lf 14027071633)) (node (lf 9076653868811560468630) (lf 9372081021903331885156) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 123710025195735) (lf 855775198195269646) (lf 123710025195735) (lf 123710025195735)) (lf 3326211)) (node (node (lf 14698111115) (lf 131948912164910) (lf 14698111115) (lf 14698111115)) (node (lf 175925618933792) (lf 1022425977131155478) (lf 175925618933792) (lf 175925618933792)) (node (lf 7584161895) (lf 720658409925640214) (lf 7584161895) (lf 7584161895)) (lf 3473729)) (node (node (lf 127005875314855) (lf 8855419039062914973748) (lf 127005875314855) (lf 127005875314855)) (node (lf 14698520779) (lf 936845487771353136) (lf 14698520779) (lf 14698520779)) (node (lf 8523751535) (lf 855785095008026656) (lf 8523751535) (lf 8523751535)) (lf 3285391)))) (node (node (node (node (lf 548883) (lf 3219847) (lf 548883) (lf 548883)) (node (lf 12416524455) (lf 125356540198966) (lf 12416524455) (lf 12416524455)) (node (lf 114912724033677) (lf 936852083230507068) (lf 114912724033677) (lf 114912724033677)) (node (lf 16175194321) (lf 999907979665391648) (lf 16175194321) (lf 16175194321))) (node (node (lf 9597722763) (lf 1008906381149601846) (lf 9597722763) (lf 9597722763)) (node (lf 31339638464533) (lf 1080989262411497550) (lf 31339638464533) (lf 31339638464533)) (node (lf 135804116066455) (lf 828739303424589836) (lf 135804116066455) (lf 135804116066455)) (node (lf 1693417238545760312) (lf 122058139467832) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 1243006692703223812) (lf 1080981567373705302) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 11585104750433446281242) (lf 124809469067276) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 123710025113761) (lf 936853185627815950) (lf 123710025113761) (lf 123710025113761)) (lf 3227925)) (node (node (lf 2214813711) (lf 1144052852273938478) (lf 2214813711) (lf 2214813711)) (node (lf 1026932878448541828) (lf 1022408385615937568) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 909421) (lf 122058542596118) (lf 909421) (lf 909421)) (lf 3211601))) (node (node (node (lf 7158066364012550996100) (lf 131950455947269) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3288686629) (lf 8855355991966666555450) (lf 3288686629) (lf 3288686629)) (node (lf 44535523155985) (lf 1022435875822960708) (lf 44535523155985) (lf 44535523155985)) (node (lf 679987) (lf 6936804525309719674918) (lf 679987) (lf 679987))) (node (node (lf 1171471) (lf 1080966174076698682) (lf 1171471) (lf 1171471)) (node (lf 6936804533563976614036) (lf 125359358771296) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 123159866687688) (lf 5903633721598635327502) (lf 123159866687688) (lf 123159866687688)) (node (lf 16980549821) (lf 122059079794758) (lf 16980549821) (lf 16980549821))) (node (node (lf 1253401) (lf 1135033558995271782) (lf 1253401) (lf 1253401)) (node (lf 4094124085) (lf 1022431474152505358) (lf 4094124085) (lf 4094124085)) (node (lf 57731139018789) (lf 6789122476433113088020) (lf 57731139018789) (lf 57731139018789)) (lf 3211559)) (node (node (lf 11208532131) (lf 8412553066105004310580) (lf 11208532131) (lf 11208532131)) (node (lf 1646665) (lf 846766896543399972) (lf 1646665) (lf 1646665)) (node (lf 1958115) (lf 7231844337501482516506) (lf 1958115) (lf 1958115)) (lf 3473755))) (node (node (node (lf 1368199) (lf 125351036829703) (lf 1368199) (lf 1368199)) (node (lf 401455) (lf 8043744288718243676218) (lf 401455) (lf 401455)) (node (lf 1080987069898653840) (lf 15235530844) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 1024117) (lf 936853187909517360) (lf 1024117) (lf 1024117))) (node (node (lf 5435957261) (lf 117656804573262) (lf 5435957261) (lf 5435957261)) (node (lf 101717107859607) (lf 9298185951520720978006) (lf 101717107859607) (lf 101717107859607)) (node (lf 1126021967331868826) (lf 8559982882616152113166) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 17114833121) (lf 1044957172629045318) (lf 17114833121) (lf 17114833121))) (node (node (lf 12416393365) (lf 963870381587218478) (lf 12416393365) (lf 12416393365)) (node (lf 12819316918) (lf 1022431474555158548) (lf 12819316918) (lf 12819316918)) (node (lf 108203214782563297027211302) (lf 855768601662275606) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3408183)) (node (node (lf 1026919682161262724) (lf 117659824472116) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 14564270277) (lf 1022431475763118118) (lf 14564270277) (lf 14564270277)) (node (lf 893029) (lf 999917874867535898) (lf 893029) (lf 893029)) (lf 3539301))) (node (node (node (lf 1646727) (lf 963869285364187188) (lf 1646727) (lf 1646727)) (node (lf 3557187603) (lf 8486466156383682871372) (lf 3557187603) (lf 3557187603)) (node (lf 47834326425623) (lf 7231844329804901122060) (lf 47834326425623) (lf 47834326425623)) (node (lf 8523800663) (lf 999902483717783608) (lf 8523800663) (lf 8523800663))) (node (node (lf 1812111379) (lf 15301927012) (lf 1812111379) (lf 1812111379)) (node (lf 466999) (lf 1022398488668962828) (lf 466999) (lf 466999)) (node (lf 123160269373654) (lf 7969741115451901263886) (lf 123160269373654) (lf 123160269373654)) (lf 3547567)) (node (node (lf 10805797005) (lf 15033172014) (lf 10805797005) (lf 10805797005)) (node (lf 13624713411) (lf 124809469149206) (lf 13624713411) (lf 13624713411)) (node (lf 7047258185) (lf 999890386807996438) (lf 7047258185) (lf 7047258185)) (lf 3195205)) (node (node (lf 8486322021408760414342) (lf 8486529193584326639668) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1679437) (lf 124809469362224) (lf 1679437) (lf 1679437)) (node (lf 7449927759) (lf 999900283083882528) (lf 7449927759) (lf 7449927759)) (lf 3457393)))) (node (node (node (node (lf 1335429) (lf 3441021) (lf 1335429) (lf 1335429)) (node (lf 15637749925) (lf 139650191573046) (lf 15637749925) (lf 15637749925)) (node (lf 8707800064226900869260) (lf 124807186972732) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 132506789224625) (lf 8560262115688654241824) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 10403045515) (lf 1080963975187660854) (lf 10403045515) (lf 10403045515)) (node (lf 93091568025198314593337364) (lf 123159664394326) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 9076770979996205891734) (lf 8560136003903971360780) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1007675) (lf 122058542907452) (lf 1007675) (lf 1007675))) (node (node (lf 12147957909) (lf 1080983766396960858) (lf 12147957909) (lf 12147957909)) (node (lf 105016045559979) (lf 1022405085873045518) (lf 105016045559979) (lf 105016045559979)) (node (lf 15101272225) (lf 1044939576684904462) (lf 15101272225) (lf 15101272225)) (lf 3162391)) (node (node (lf 157232310468622) (lf 7896026217641687826484) (lf 157232310468622) (lf 157232310468622)) (node (lf 56630687899719) (lf 1022420480244023328) (lf 56630687899719) (lf 56630687899719)) (node (lf 892971) (lf 7674737329858134196246) (lf 892971) (lf 892971)) (lf 3424599))) (node (node (node (lf 565253) (lf 100064484048942) (lf 565253) (lf 565253)) (node (lf 4094042125) (lf 1008908577555464250) (lf 4094042125) (lf 4094042125)) (node (lf 101553310987325458780586000) (lf 1022431477910601798) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2007251) (lf 8560118003799113007142) (lf 2007251) (lf 2007251))) (node (node (lf 5301985295) (lf 13690830853) (lf 5301985295) (lf 5301985295)) (node (lf 9002857884217955877012) (lf 139653010145376) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1008925627905540248) (lf 7231799294908138962958) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 1720444884832141422) (lf 122059750883408) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 5972893719) (lf 1135039056553410672) (lf 5972893719) (lf 5972893719)) (node (lf 68723570860085) (lf 1044959917650018318) (lf 68723570860085) (lf 68723570860085)) (node (lf 134705812644037) (lf 7969714097152671875092) (lf 134705812644037) (lf 134705812644037)) (lf 3391789)) (node (node (lf 12013887651) (lf 918833285265195060) (lf 12013887651) (lf 12013887651)) (node (lf 7047028807) (lf 1022431475628900388) (lf 7047028807) (lf 7047028807)) (node (lf 1859755) (lf 855780696558796826) (lf 1859755) (lf 1859755)) (lf 3244381))) (node (node (node (lf 204805) (lf 138547391594542) (lf 204805) (lf 204805)) (node (lf 401425) (lf 13690847308) (lf 401425) (lf 401425)) (node (lf 6107619411) (lf 6493893502061884063756) (lf 6107619411) (lf 6107619411)) (node (lf 8389566517) (lf 1044939578966605872) (lf 8389566517) (lf 8389566517))) (node (node (lf 9731956877) (lf 131950321729614) (lf 9731956877) (lf 9731956877)) (node (lf 105015642742935) (lf 8855473103149164445786) (lf 105015642742935) (lf 105015642742935)) (node (lf 53332555817037) (lf 7231844330904412749838) (lf 53332555817037) (lf 53332555817037)) (node (lf 17047716064) (lf 122060286951512) (lf 17047716064) (lf 17047716064))) (node (node (lf 14564139161) (lf 1144016568389681198) (lf 14564139161) (lf 14564139161)) (node (lf 17047216310) (lf 1022401787874983958) (lf 17047216310) (lf 17047216310)) (node (lf 9076870068535266394278) (lf 999883789738131478) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3440955)) (node (node (lf 56628003282983) (lf 126455917625396) (lf 56628003282983) (lf 56628003282983)) (node (lf 15638143177) (lf 1022418282294476848) (lf 15638143177) (lf 15638143177)) (node (lf 16175177957) (lf 855775199403229216) (lf 16175177957) (lf 16175177957)) (lf 3457383))) (node (node (node (lf 1646725) (lf 1035926879402246196) (lf 1646725) (lf 1646725)) (node (lf 12282405043) (lf 9372081008709192351820) (lf 12282405043) (lf 12282405043)) (node (lf 122610110882003) (lf 855774098549407756) (lf 122610110882003) (lf 122610110882003)) (node (lf 7986667575) (lf 972881985465417784) (lf 7986667575) (lf 7986667575))) (node (node (lf 82814444134824463330082835) (lf 16107233392) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 466985) (lf 1022407284762116108) (lf 466985) (lf 466985)) (node (lf 1843297) (lf 855780695753490446) (lf 1843297) (lf 1843297)) (lf 3227913)) (node (node (lf 12684845197) (lf 16912449582) (lf 12684845197) (lf 12684845197)) (node (lf 14161633475) (lf 1022413882771505178) (lf 14161633475) (lf 14161633475)) (node (lf 132506789404901) (lf 792716003963699222) (lf 132506789404901) (lf 132506789404901)) (lf 3342661)) (node (node (lf 2751782949) (lf 9371981916323250487348) (lf 2751782949) (lf 2751782949)) (node (lf 42336231399437) (lf 124807321944120) (lf 42336231399437) (lf 42336231399437)) (node (lf 7449731119) (lf 846764697050382368) (lf 7449731119) (lf 7449731119)) (lf 3359091)))) (node (node (node (node (lf 1335431) (lf 3359103) (lf 1335431) (lf 1335431)) (node (lf 1400875) (lf 9371972910223507357750) (lf 1400875) (lf 1400875)) (node (lf 44535523139599) (lf 1044959920737026108) (lf 44535523139599) (lf 44535523139599)) (node (lf 958563) (lf 855780697229885476) (lf 958563) (lf 958563))) (node (node (lf 13624369291) (lf 1144014369970962486) (lf 13624369291) (lf 13624369291)) (node (lf 99517816152213) (lf 138552827412566) (lf 99517816152213) (lf 99517816152213)) (node (lf 6510288983) (lf 8560172032700990390284) (lf 6510288983) (lf 6510288983)) (node (lf 2056379) (lf 7969930291925018607676) (lf 2056379) (lf 2056379))) (node (node (lf 84023517546404981246148614) (lf 1135030260460388448) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 105015911211163) (lf 1022413881966198798) (lf 105015911211163) (lf 105015911211163)) (node (lf 843875) (lf 999907978457432078) (lf 843875) (lf 843875)) (lf 3359007)) (node (node (lf 270361) (lf 9297978767246163886132) (lf 270361) (lf 270361)) (node (lf 98531217785703672605851654) (lf 1022431475360464928) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 811083) (lf 999913476552523798) (lf 811083) (lf 811083)) (lf 3211609))) (node (node (node (lf 1613957) (lf 9060335662) (lf 1613957) (lf 1613957)) (node (lf 11068532865973654683660) (lf 117660227125306) (lf 11068532865973654683660) (lf 11068532865973654683660)) (node (lf 132506252353741) (lf 1044959921408114758) (lf 132506252353741) (lf 132506252353741)) (node (lf 2023603) (lf 6936804530807277813808) (lf 2023603) (lf 2023603))) (node (node (lf 9597698182) (lf 981896878013235276) (lf 9597698182) (lf 9597698182)) (node (lf 11437512781245968695334) (lf 139653278580836) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 12765696388745191374874) (lf 999881590177972238) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 1720444884832141422) (lf 127558248546408) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 3825475609) (lf 12080021550) (lf 3825475609) (lf 3825475609)) (node (lf 1024061) (lf 1022407285298987028) (lf 1024061) (lf 1024061)) (node (lf 9003074085041039229092) (lf 7969822183543728963604) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3359023)) (node (node (lf 6778429477) (lf 8855355988668131672116) (lf 6778429477) (lf 6778429477)) (node (lf 5973352521) (lf 1022413883576811558) (lf 5973352521) (lf 5973352521)) (node (lf 9224444023323630321834) (lf 999900282681229338) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 3375457))) (node (node (node (lf 335897) (lf 819754097288069172) (lf 335897) (lf 335897)) (node (lf 16107577512) (lf 117661435084876) (lf 16107577512) (lf 16107577512)) (node (lf 14430134467) (lf 6493929530858903093260) (lf 14430134467) (lf 14430134467)) (node (lf 16443547829) (lf 7969930285327948841008) (lf 16443547829) (lf 16443547829))) (node (node (lf 10805715085) (lf 139647037456462) (lf 10805715085) (lf 10805715085)) (node (lf 9076653869361651925158) (lf 8855473106447699329120) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1567305453124927564) (lf 6493992582353198022670) (lf 1567305453124927564) (lf 1567305453124927564)) (lf 3162371)) (node (node (lf 6107389979) (lf 639022) (lf 6107389979) (lf 6107389979)) (node (lf 3825606689) (lf 1022418280549646358) (lf 3825606689) (lf 3825606689)) (node (lf 1908841) (lf 7231844335302459260950) (lf 1908841) (lf 1908841)) (lf 3350935)) (node (node (lf 88859811120682653817520134) (lf 8855401024664405458996) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 5302214723) (lf 1022424879364341808) (lf 5302214723) (lf 5302214723)) (node (lf 15906676941) (lf 7674638256163890004000) (lf 15906676941) (lf 15906676941)) (lf 3359083))) (node (node (node (lf 1384601) (lf 1135006071070359604) (lf 1384601) (lf 1384601)) (node (lf 12550856883) (lf 15301640270) (lf 12550856883) (lf 12550856883)) (node (lf 122610110881943) (lf 7231916387398939181068) (lf 122610110881943) (lf 122610110881943)) (node (lf 16577781975) (lf 7674728341350577111096) (lf 16577781975) (lf 16577781975))) (node (node (lf 14161191059) (lf 16912539772) (lf 14161191059) (lf 14161191059)) (node (lf 833265998702641304) (lf 846753702403866636) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 53332287299617) (lf 6936804512115580141582) (lf 53332287299617) (lf 53332287299617)) (lf 3178765)) (node (node (lf 12684796045) (lf 1080983764853276718) (lf 12684796045) (lf 12684796045)) (node (lf 97926681079912863791333380) (lf 124807321698330) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 132506789388489) (lf 7674674279463350894614) (lf 132506789388489) (lf 132506789388489)) (lf 3293511)) (node (node (lf 3288670245) (lf 112162400469046) (lf 3288670245) (lf 3288670245)) (node (lf 59929625501773) (lf 124806918537272) (lf 59929625501773) (lf 59929625501773)) (node (lf 1974385) (lf 972881983854805024) (lf 1974385) (lf 1974385)) (lf 3252619))))) (node (node (node (node (node (lf 548871) (lf 3473785) (lf 548871) (lf 548871)) (node (lf 7046897705) (lf 1135007169977630774) (lf 7046897705) (lf 7046897705)) (node (lf 114912724082885) (lf 1022424880169648188) (lf 114912724082885) (lf 114912724082885)) (node (lf 13577312605488242360368) (lf 882793494069411872) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 1006739467) (lf 100064618463286) (lf 1006739467) (lf 1006739467)) (node (lf 1482805) (lf 1035945568885194830) (lf 1482805) (lf 1482805)) (node (lf 118211661586583) (lf 855785093665849356) (lf 118211661586583) (lf 118211661586583)) (node (lf 1693418338862825528) (lf 936849883737489464) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 14161240211) (lf 1008923973335646294) (lf 14161240211) (lf 14161240211)) (node (lf 101716906541208) (lf 1022431474018287628) (lf 101716906541208) (lf 101716906541208)) (node (lf 15101321433) (lf 855787292823355406) (lf 15101321433) (lf 15101321433)) (lf 3490067)) (node (node (lf 103364428988556) (lf 1144039658134208558) (lf 103364428988556) (lf 103364428988556)) (node (lf 918844288368394372) (lf 124809469181978) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1049465172316979368) (lf 936853186164686870) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3440975))) (node (node (node (lf 1335443) (lf 3506559) (lf 1335443) (lf 1335443)) (node (lf 12550758563) (lf 112162668904506) (lf 12550758563) (lf 12550758563)) (node (lf 1712209) (lf 127558584090728) (lf 1712209) (lf 1712209)) (node (lf 974899) (lf 122056797290532) (lf 974899) (lf 974899))) (node (node (lf 13758472331) (lf 963872583899070522) (lf 13758472331) (lf 13758472331)) (node (lf 134702591025317) (lf 131956025983066) (lf 134702591025317) (lf 134702591025317)) (node (lf 12691792317210438467608) (lf 855765302590472206) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 14020088513050675216444) (lf 999917877149237308) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 7896026202252887867526) (lf 1135032459483644004) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 9224218816401005428890) (lf 1022424877082640398) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1859779) (lf 1044957168870948878) (lf 1859779) (lf 1859779)) (lf 3260709)) (node (node (lf 123156108083344) (lf 7896044232040197341236) (lf 123156108083344) (lf 123156108083344)) (node (lf 8486466154191170060422) (lf 1022408385884373028) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1941731) (lf 6493974574551758274586) (lf 1941731) (lf 1941731)) (lf 3359067))) (node (node (node (lf 581639) (lf 123154362794030) (lf 581639) (lf 581639)) (node (lf 11142328842871013425166) (lf 131953878499386) (lf 11142328842871013425166) (lf 11142328842871013425166)) (node (lf 1080987069898653896) (lf 124809066020952) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 1728691) (lf 855787295105056816) (lf 1728691) (lf 1728691))) (node (node (lf 5435957263) (lf 1135019265344110668) (lf 5435957263) (lf 5435957263)) (node (lf 105015777091751) (lf 139654083887216) (lf 105015777091751) (lf 105015777091751)) (node (lf 122610245001371) (lf 7674539167076483022862) (lf 122610245001371) (lf 122610245001371)) (node (lf 17114587327) (lf 8560226107782356140102) (lf 17114587327) (lf 17114587327))) (node (node (lf 12416393367) (lf 918834384642424878) (lf 12416393367) (lf 12416393367)) (node (lf 16980091061) (lf 1022420479438716948) (lf 16980091061) (lf 16980091061)) (node (lf 57731273252903) (lf 999913476418306068) (lf 57731273252903) (lf 57731273252903)) (lf 3375413)) (node (node (lf 810740302977712260) (lf 1080962874132250676) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 14564270279) (lf 124807321796646) (lf 14564270279) (lf 14564270279)) (node (lf 925805) (lf 122058542628890) (lf 925805) (lf 925805)) (lf 3391845))) (node (node (node (lf 1187975) (lf 12080701492) (lf 1187975) (lf 1187975)) (node (lf 1466419) (lf 131955086458956) (lf 1466419) (lf 1466419)) (node (lf 1761367) (lf 6051252709085342334988) (lf 1761367) (lf 1761367)) (node (lf 974935) (lf 122057602596912) (lf 974935) (lf 974935))) (node (node (lf 14027202705) (lf 15033171975) (lf 14027202705) (lf 14027202705)) (node (lf 1515577) (lf 9372081023002843512934) (lf 1515577) (lf 1515577)) (node (lf 140202833862875) (lf 7231871352502177021966) (lf 140202833862875) (lf 140202833862875)) (lf 3416479)) (node (node (lf 14698373275) (lf 138546787237934) (lf 14698373275) (lf 14698373275)) (node (lf 1441184869865881632) (lf 1022431474689376278) (lf 1441184869865881632) (lf 1441184869865881632)) (node (lf 7047274569) (lf 999887088273063958) (lf 7047274569) (lf 7047274569)) (lf 3522881)) (node (node (lf 127005875298467) (lf 8855446060660679245876) (lf 127005875298467) (lf 127005875298467)) (node (lf 13758980235) (lf 1022435874480783408) (lf 13758980235) (lf 13758980235)) (node (lf 7584211023) (lf 7305739403486046912544) (lf 7584211023) (lf 7584211023)) (lf 3375473)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375485) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15637749927) (lf 126456051843126) (lf 15637749927) (lf 15637749927)) (node (lf 130306155323533) (lf 972880880249536572) (lf 130306155323533) (lf 130306155323533)) (node (lf 16175177937) (lf 936836689597956128) (lf 16175177937) (lf 16175177937))) (node (node (lf 10403029131) (lf 1026920779524898870) (lf 10403029131) (lf 10403029131)) (node (lf 33538661720085) (lf 1135032458745249870) (lf 33538661720085) (lf 33538661720085)) (node (lf 9076798002144061571270) (lf 999900281741705228) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1024123) (lf 936853188714823740) (lf 1024123) (lf 1024123))) (node (node (lf 10182836929063844724740) (lf 1135024762902249558) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 11585104750433446215706) (lf 1044959917515800588) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 15101321377) (lf 972881982646845454) (lf 15101321377) (lf 15101321377)) (lf 3277077)) (node (node (lf 2214780943) (lf 6863008549512073887796) (lf 2214780943) (lf 2214780943)) (node (lf 1026932878649892996) (lf 1022413883174158368) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 893027) (lf 1044939577221775382) (lf 893027) (lf 893027)) (lf 3244369))) (node (node (node (lf 106501) (lf 138547525812229) (lf 106501) (lf 106501)) (node (lf 4093992997) (lf 9371864826031473524794) (lf 4093992997) (lf 4093992997)) (node (lf 62128917192783) (lf 124807723843652) (lf 62128917192783) (lf 62128917192783)) (node (lf 111830139851395718072385586) (lf 855785095410679846) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 3154255887) (lf 1135009369605242938) (lf 3154255887) (lf 3154255887)) (node (lf 9002857885867424759972) (lf 126458870415456) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1008925627905540248) (lf 6124994650483552600078) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 16980484285) (lf 1044943977952641094) (lf 16980484285) (lf 16980484285))) (node (node (lf 1677910037) (lf 1144040758115811430) (lf 1677910037) (lf 1677910037)) (node (lf 499771) (lf 1022435872199081998) (lf 499771) (lf 499771)) (node (lf 107598678076773038304280644) (lf 855771900062990356) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3309863)) (node (node (lf 11476967587) (lf 8855274923874838855732) (lf 11476967587) (lf 11476967587)) (node (lf 4899528773) (lf 1022420480512458788) (lf 4899528773) (lf 4899528773)) (node (lf 1958091) (lf 7674566195271317061658) (lf 1958091) (lf 1958091)) (lf 3490139))) (node (node (node (lf 1630343) (lf 126452763508782) (lf 1630343) (lf 1630343)) (node (lf 7583703087) (lf 8412679170193105797178) (lf 7583703087) (lf 7583703087)) (node (lf 1080987069898621072) (lf 127558583386204) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 958565) (lf 972881984928546864) (lf 958565) (lf 958565))) (node (node (lf 3288604689) (lf 119855827861582) (lf 3288604689) (lf 3288604689)) (node (lf 135802102669463) (lf 9298194958719975735382) (lf 135802102669463) (lf 135802102669463)) (node (lf 1126021967331803290) (lf 6493974567954688507918) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 17114734817) (lf 999917878491414608) (lf 17114734817) (lf 17114734817))) (node (node (lf 14563877013) (lf 1035927976698888238) (lf 14563877013) (lf 14563877013)) (node (lf 139650796044470) (lf 1022435872601735188) (lf 139650796044470) (lf 139650796044470)) (node (lf 135805324288167) (lf 7231817313704694988822) (lf 135805324288167) (lf 135805324288167)) (lf 3424567)) (node (node (lf 1026919682362613892) (lf 119858847760436) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 15638012101) (lf 1022435873809694758) (lf 15638012101) (lf 15638012101)) (node (lf 8389501005) (lf 122056126201882) (lf 8389501005) (lf 8389501005)) (lf 3359079))) (node (node (node (lf 1187973) (lf 981883683873701940) (lf 1187973) (lf 1187973)) (node (lf 3959873587) (lf 8486529206778466173004) (lf 3959873587) (lf 3959873587)) (node (lf 12618104419557713788998) (lf 7674566187574735667212) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 8523800631) (lf 882809992917844024) (lf 8523800631) (lf 8523800631))) (node (node (lf 3422724115) (lf 15436144742) (lf 3422724115) (lf 3422724115)) (node (lf 3825655833) (lf 1022399588180606988) (lf 3825655833) (lf 3825655833)) (node (lf 139653010940122) (lf 747675609643401230) (lf 139653010940122) (lf 139653010940122)) (lf 3383707)) (node (node (lf 12684894363) (lf 15301640238) (lf 12684894363) (lf 12684894363)) (node (lf 14161584323) (lf 1044959918186889238) (lf 14161584323) (lf 14161584323)) (node (lf 7047258153) (lf 6789194535126662774806) (lf 7047258153) (lf 7047258153)) (lf 3227973)) (node (node (lf 1035927981128999046) (lf 8855464075059188760628) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 44535388921925) (lf 1044959919931719728) (lf 44535388921925) (lf 44535388921925)) (node (lf 7449927727) (lf 855787294031314976) (lf 7449927727) (lf 7449927727)) (lf 3482023)))) (node (node (node (node (lf 1597573) (lf 3473789) (lf 1597573) (lf 1597573)) (node (lf 12416589993) (lf 9298122883533751631926) (lf 12416589993) (lf 12416589993)) (node (lf 1062963875027697804) (lf 122058407960636) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 16174948529) (lf 122056528855072) (lf 16174948529) (lf 16174948529))) (node (node (lf 11476787339) (lf 1135007170581987382) (lf 11476787339) (lf 11476787339)) (node (lf 93091568025198314593222676) (lf 125358687682646) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 9076798002144061472918) (lf 936853185493598220) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2072827) (lf 1044939579771912252) (lf 2072827) (lf 2072827))) (node (node (lf 810731505810817156) (lf 1135026961925505114) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 105016045559963) (lf 1022407284896333838) (lf 105016045559963) (lf 105016045559963)) (node (lf 15101206689) (lf 7674728318260832927758) (lf 15101206689) (lf 15101206689)) (lf 3211543)) (node (node (lf 157232310435854) (lf 8043600170231632674868) (lf 157232310435854) (lf 157232310435854)) (node (lf 56630151012419) (lf 124807321747488) (lf 56630151012419) (lf 56630151012419)) (node (lf 909411) (lf 891795195766030358) (lf 909411) (lf 909411)) (lf 3473751))) (node (node (node (lf 1155205) (lf 102263507337262) (lf 1155205) (lf 1155205)) (node (lf 4093943821) (lf 1026922976333381690) (lf 4093943821) (lf 4093943821)) (node (lf 101553901283135817486237712) (lf 1022435875957178438) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 2007219) (lf 8560136018197622521894) (lf 2007219) (lf 2007219))) (node (node (lf 79174434898054) (lf 13691297868) (lf 79174434898054) (lf 79174434898054)) (node (lf 9002857885867424645268) (lf 126459138850916) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 123159866572952) (lf 7305586271203111387150) (lf 123159866572952) (lf 123159866572952)) (node (lf 1720444884832141422) (lf 118760007237720) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 2214797333) (lf 1144052852877934716) (lf 2214797333) (lf 2214797333)) (node (lf 8389107771) (lf 1022399588717477908) (lf 8389107771) (lf 8389107771)) (node (lf 134705812644005) (lf 999887088138846228) (lf 134705812644005) (lf 134705812644005)) (lf 3440941)) (node (node (lf 8338730055520019054755) (lf 112162266251316) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 5436416069) (lf 1022435873675477028) (lf 5436416069) (lf 5436416069)) (node (lf 2056395) (lf 7674638252865355120666) (lf 2056395) (lf 2056395)) (lf 3277149))) (node (node (node (lf 204817) (lf 138547525812270) (lf 204817) (lf 204817)) (node (lf 925745) (lf 1026932871938031692) (lf 925745) (lf 925745)) (node (lf 5839151123) (lf 7674485122781442850828) (lf 5839151123) (lf 5839151123)) (node (lf 7852564533) (lf 7674728336952530599984) (lf 7852564533) (lf 7852564533))) (node (node (lf 10805715087) (lf 131950455947342) (lf 10805715087) (lf 10805715087)) (node (lf 135802505322647) (lf 9372081016405773746266) (lf 135802505322647) (lf 135802505322647)) (node (lf 68725987057755) (lf 7674566188674247294990) (lf 68725987057755) (lf 68725987057755)) (node (lf 139654890127584) (lf 127558247841884) (lf 139654890127584) (lf 139654890127584))) (node (node (lf 7969822190145161576596) (lf 13690830894) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 4094107697) (lf 1022405086409916438) (lf 4094107697) (lf 4094107697)) (node (lf 8781695141208057757862) (lf 6051252714582900473878) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3473723)) (node (node (lf 56628540203047) (lf 131953475846196) (lf 56628540203047) (lf 56628540203047)) (node (lf 1663051) (lf 846773493613166640) (lf 1663051) (lf 1663051)) (node (lf 16980517101) (lf 7969741125347505913888) (lf 16980517101) (lf 16980517101)) (lf 3506535))) (node (node (node (lf 1253521) (lf 1080962875541815348) (lf 1253521) (lf 1253521)) (node (lf 12550840499) (lf 14362001486) (lf 12550840499) (lf 12550840499)) (node (lf 119311441748167) (lf 7674584201973245181964) (lf 119311441748167) (lf 119311441748167)) (node (lf 17114783975) (lf 104465953423416) (lf 17114783975) (lf 17114783975))) (node (node (lf 10134659219) (lf 16912449541) (lf 10134659219) (lf 10134659219)) (node (lf 466969) (lf 1022408384273760268) (lf 466969) (lf 466969)) (node (lf 53332555800657) (lf 7674638246268285353998) (lf 53332555800657) (lf 53332555800657)) (lf 3260681)) (node (node (lf 10805747853) (lf 17046683694) (lf 10805747853) (lf 10805747853)) (node (lf 8338874188302428700867) (lf 1022418280818081818) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 128108608659625) (lf 999895884366217238) (lf 128108608659625) (lf 128108608659625)) (lf 3162439)) (node (node (lf 3288670247) (lf 9372080995515052818484) (lf 3288670247) (lf 3288670247)) (node (lf 51132458688525) (lf 1022424879901212728) (lf 51132458688525) (lf 51132458688525)) (node (lf 16175194343) (lf 999902482107170848) (lf 16175194343) (lf 16175194343)) (lf 3391859)))) (node (node (node (node (lf 1597575) (lf 3383707) (lf 1597575) (lf 1597575)) (node (lf 385067) (lf 9371981917422762115126) (lf 385067) (lf 385067)) (node (lf 44535523106831) (lf 124807724646468) (lf 44535523106831) (lf 44535523106831)) (node (lf 958547) (lf 7674638258362913259556) (lf 958547) (lf 958547))) (node (node (lf 7453250302387237781643) (lf 918836587491065914) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 103916265447589) (lf 139652339056726) (lf 103916265447589) (lf 103916265447589)) (node (lf 5973401673) (lf 999907978323214348) (lf 5973401673) (lf 5973401673)) (node (lf 2072701) (lf 936852082760745020) (lf 2072701) (lf 2072701))) (node (node (lf 100615582834835) (lf 1035953267681312868) (lf 100615582834835) (lf 100615582834835)) (node (lf 102816351084699) (lf 1022418280012775438) (lf 102816351084699) (lf 102816351084699)) (node (lf 811075) (lf 936826793993306126) (lf 811075) (lf 811075)) (lf 3408159)) (node (node (lf 270353) (lf 9371765743541136310324) (lf 270353) (lf 270353)) (node (lf 98531217821732469624815622) (lf 1022435873407041568) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 811051) (lf 999917874599100438) (lf 811051) (lf 811051)) (lf 3227993))) (node (node (node (lf 1105927) (lf 1089582) (lf 1105927) (lf 1105927)) (node (lf 26941189316623) (lf 119859250413626) (lf 26941189316623) (lf 26941189316623)) (node (lf 123709085556881) (lf 1022435876628267088) (lf 123709085556881) (lf 123709085556881)) (node (lf 2056419) (lf 855785096081768496) (lf 2056419) (lf 2056419))) (node (node (lf 1187857) (lf 1026932871938015239) (lf 1187857) (lf 1187857)) (node (lf 11437512781245968695318) (lf 131956831289446) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 12765696388745191309338) (lf 6493947546356924235790) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 17114783967) (lf 999907982081310788) (lf 17114783967) (lf 17114783967))) (node (node (lf 5972959257) (lf 963869282075574318) (lf 5972959257) (lf 5972959257)) (node (lf 8389107765) (lf 1022408384810631188) (lf 8389107765) (lf 8389107765)) (node (lf 8707908163813707907236) (lf 999902481301864468) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3408175)) (node (node (lf 88255274414891845003001860) (lf 9371864822732938641460) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 7047094345) (lf 1022418281623388198) (lf 7047094345) (lf 7047094345)) (node (lf 1941613) (lf 855787293628661786) (lf 1941613) (lf 1941613)) (lf 3408225))) (node (node (node (lf 598041) (lf 918833288956182580) (lf 598041) (lf 598041)) (node (lf 131953274978448) (lf 119860458373196) (lf 131953274978448) (lf 131953274978448)) (node (lf 14430134419) (lf 7231799293808627335180) (lf 14430134419) (lf 14430134419)) (node (lf 138554908639412) (lf 936845485690978352) (lf 138554908639412) (lf 138554908639412))) (node (node (lf 11879456909) (lf 14362402902) (lf 11879456909) (lf 11879456909)) (node (lf 9076653869361651925142) (lf 8855473108646722584676) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1567320846489067610) (lf 7674584203072756809742) (lf 1567320846489067610) (lf 1567320846489067610)) (lf 3195139)) (node (node (lf 12550627475) (lf 117653516173358) (lf 12550627475) (lf 12550627475)) (node (lf 175925887434800) (lf 846759199962005526) (lf 175925887434800) (lf 175925887434800)) (node (lf 62129454243941) (lf 7305631311597431685142) (lf 62129454243941) (lf 62129454243941)) (lf 3375425)) (node (node (lf 88859811120685952419553286) (lf 9298122882434240004148) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 6107553867) (lf 1022425978875985968) (lf 6107553867) (lf 6107553867)) (node (lf 16980484301) (lf 7969786161343779700768) (lf 16980484301) (lf 16980484301)) (lf 3391851))) (node (node (node (lf 1646745) (lf 1135006071204577332) (lf 1646745) (lf 1646745)) (node (lf 12282388643) (lf 15435874382) (lf 12282388643) (lf 12282388643)) (node (lf 135804250415303) (lf 7674638245168773726220) (lf 135804250415303) (lf 135804250415303)) (node (lf 16577781943) (lf 882806688208945208) (lf 16577781943) (lf 16577781943))) (node (node (lf 10403111059) (lf 17046741118) (lf 10403111059) (lf 10403111059)) (node (lf 101717040857256) (lf 1022420478901846028) (lf 101717040857256) (lf 101717040857256)) (node (lf 1585320401323098192) (lf 855785093800067086) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 3195149)) (node (node (lf 846764701211852940) (lf 1135026961187029038) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 11953940559313576148996) (lf 1022424877887946778) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 132506789388457) (lf 999900282412793878) (lf 132506789388457) (lf 132506789388457)) (lf 3342663)) (node (node (lf 3825541157) (lf 9298077847537477845046) (lf 3825541157) (lf 3825541157)) (node (lf 51132727140365) (lf 1044959920468590648) (lf 51132727140365) (lf 51132727140365)) (node (lf 62129454063665) (lf 104464342810656) (lf 62129454063665) (lf 62129454063665)) (lf 3375481))))) (node (node (node (node (node (lf 548875) (lf 3539321) (lf 548875) (lf 548875)) (node (lf 11342766245) (lf 119858981978166) (lf 11342766245) (lf 11342766245)) (node (lf 114912724082829) (lf 891816086956720188) (lf 114912724082829) (lf 114912724082829)) (node (lf 13577312604388730732592) (lf 7969885240535582031904) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 1812045835) (lf 12214919222) (lf 1812045835) (lf 1812045835)) (node (lf 33538930286629) (lf 1135024762163740750) (lf 33538930286629) (lf 33538930286629)) (node (lf 122609976533143) (lf 7231952416195958210572) (lf 122609976533143) (lf 122609976533143)) (node (lf 1693418338862694456) (lf 999913478834225208) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 7748434236364146507923) (lf 1026938371845161046) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1531963) (lf 1022435872064864268) (lf 1531963) (lf 1531963)) (node (lf 123710025179297) (lf 846754801445732366) (lf 123710025179297) (lf 123710025179297)) (lf 3178773)) (node (node (lf 103364831641740) (lf 1080990361923141678) (lf 103364831641740) (lf 103364831641740)) (node (lf 8412634141899923931268) (lf 1044959918455324698) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1080992019110232232) (lf 972881983183716374) (lf 1080992019110232232) (lf 1080992019110232232)) (lf 3457359))) (node (node (node (lf 1597587) (lf 3539327) (lf 1597587) (lf 1597587)) (node (lf 12550758539) (lf 8265060181606887161914) (lf 12550758539) (lf 12550758539)) (node (lf 53331750412365) (lf 1022425980218163268) (lf 53331750412365) (lf 53331750412365)) (node (lf 811091) (lf 6789194543922755797030) (lf 811091) (lf 811091))) (node (node (lf 13758505101) (lf 1008908580172857402) (lf 13758505101) (lf 13758505101)) (node (lf 134702591025301) (lf 138553095848026) (lf 134702591025301) (lf 134702591025301)) (node (lf 123709622509769) (lf 999880490666328078) (lf 123709622509769) (lf 123709622509769)) (node (lf 14020088513050138345532) (lf 122058407903292) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 963870386017198214) (lf 1144039658604183652) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 9224227823600260169882) (lf 1022425976594284558) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1859747) (lf 855766402504769556) (lf 1859747) (lf 1859747)) (lf 3309861)) (node (node (lf 2617548835) (lf 8043618184630142189620) (lf 2617548835) (lf 2617548835)) (node (lf 1035945575462789254) (lf 1022413883442593828) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 1941707) (lf 6789122479731647971354) (lf 1941707) (lf 1941707)) (lf 3391835))) (node (node (node (lf 1171591) (lf 125351036829701) (lf 1171591) (lf 1171591)) (node (lf 11142328842320922066958) (lf 138550948364346) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 1008921229187940496) (lf 124809469689944) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 9224480056518695862450) (lf 999902483180912688) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 2214731789) (lf 1089614) (lf 2214731789) (lf 2214731789)) (node (lf 105015777091735) (lf 139654889193596) (lf 105015777091735) (lf 105015777091735)) (node (lf 120410684874907) (lf 693632414114856974) (lf 120410684874907) (lf 120410684874907)) (node (lf 9408965512754617893054) (lf 999917877820325958) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 14563877015) (lf 100060793061422) (lf 14563877015) (lf 14563877015)) (node (lf 138551150198964) (lf 1022424877485293588) (lf 138551150198964) (lf 138551150198964)) (node (lf 108203214782563847118798918) (lf 6493947550754970746902) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3424565)) (node (node (lf 1026913085091496068) (lf 1135006070466002996) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 15638012103) (lf 1022424878693253158) (lf 15638012103) (lf 15638012103)) (node (lf 8389501029) (lf 999907979262738458) (lf 8389501029) (lf 8389501029)) (lf 3424613))) (node (node (node (lf 1253511) (lf 963869282075574277) (lf 1253511) (lf 1253511)) (node (lf 3691421747) (lf 138552156323916) (lf 3691421747) (lf 3691421747)) (node (lf 48934106587159) (lf 6493974566855176880140) (lf 48934106587159) (lf 48934106587159)) (node (lf 974903) (lf 1044957171152650288) (lf 974903) (lf 974903))) (node (node (lf 1204243) (lf 15033491552) (lf 1204243) (lf 1204243)) (node (lf 3825655861) (lf 138001326563388) (lf 3825655861) (lf 3825655861)) (node (lf 140202833862871) (lf 7305658328797149446158) (lf 140202833862871) (lf 140202833862871)) (lf 3482023)) (node (node (lf 981886983751221386) (lf 14362001454) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 4765294659) (lf 1022435872735952918) (lf 4765294659) (lf 4765294659)) (node (lf 7047274537) (lf 6789149499130388987926) (lf 7047274537) (lf 7047274537)) (lf 3547567)) (node (node (lf 819747502366670982) (lf 9298167918430513791028) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 14698504387) (lf 124806381666352) (lf 14698504387) (lf 14698504387)) (node (lf 7584210991) (lf 7674674284960909033504) (lf 7584210991) (lf 7584210991)) (lf 3408241)))) (node (node (node (node (lf 1138821) (lf 3391869) (lf 1138821) (lf 1138821)) (node (lf 11879653541) (lf 131953610063926) (lf 11879653541) (lf 11879653541)) (node (lf 1062963875027697860) (lf 1022435875286089788) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 16175145169) (lf 999913477223612448) (lf 16175145169) (lf 16175145169))) (node (node (lf 11476770955) (lf 1026920779659116598) (lf 11476770955) (lf 11476770955)) (node (lf 64324987297813) (lf 1135033558256894030) (lf 64324987297813) (lf 64324987297813)) (node (lf 8191327264458147414166) (lf 855787292689137676) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1040507) (lf 972881985733853244) (lf 1040507) (lf 1040507))) (node (node (lf 1243022086067363844) (lf 1144031962157006934) (lf 1243022086067363844) (lf 1243022086067363844)) (node (lf 94905178115550791936065562) (lf 1022398488803180558) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 15101272273) (lf 104463134851086) (lf 15101272273) (lf 15101272273)) (lf 3293461)) (node (node (lf 1812127759) (lf 819754093462863924) (lf 1812127759) (lf 1812127759)) (node (lf 1630279) (lf 1022418281220735008) (lf 1630279) (lf 1630279)) (node (lf 1007725) (lf 7674728322658879438870) (lf 1007725) (lf 1007725)) (lf 3342673))) (node (node (node (lf 172037) (lf 98964972404782) (lf 172037) (lf 172037)) (node (lf 4094042149) (lf 12482887738) (lf 4094042149) (lf 4094042149)) (node (lf 62127843434513) (lf 124809469526084) (lf 62127843434513) (lf 62127843434513)) (node (lf 2023669) (lf 7305739406784581795878) (lf 2023669) (lf 2023669))) (node (node (lf 5301739535) (lf 1144016568860000314) (lf 5301739535) (lf 5301739535)) (node (lf 9002857885867424759956) (lf 131956428636256) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 123159866687640) (lf 6789077437138304417806) (lf 123159866687640) (lf 123159866687640)) (node (lf 1139548161054703804) (lf 972891881472720976) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 2214797335) (lf 1144040758250029158) (lf 2214797335) (lf 2214797335)) (node (lf 8389107771) (lf 124804099964942) (lf 8389107771) (lf 8389107771)) (node (lf 107598678076773038304280612) (lf 7305631310497920057364) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3326247)) (node (node (lf 12013838499) (lf 9297996781644673400884) (lf 12013838499) (lf 12013838499)) (node (lf 5436416071) (lf 1022424878559035428) (lf 5436416071) (lf 5436416071)) (node (lf 1958059) (lf 720660608948895770) (lf 1958059) (lf 1958059)) (lf 3539291))) (node (node (node (lf 204807) (lf 131950321729582) (lf 204807) (lf 204807)) (node (lf 7583703087) (lf 8855446063959214129210) (lf 7583703087) (lf 7583703087)) (node (lf 8855446076609772716176) (lf 127558584352872) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 958517) (lf 104465416552496) (lf 958517) (lf 958517))) (node (node (lf 5436088337) (lf 125353386082382) (lf 5436088337) (lf 5436088337)) (node (lf 105015642841239) (lf 9298239994716249522262) (lf 105015642841239) (lf 105015642841239)) (node (lf 1126020317460381850) (lf 6789122473134578204686) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 16980517089) (lf 122059750080592) (lf 16980517089) (lf 16980517089))) (node (node (lf 12416458905) (lf 1135007169977434158) (lf 12416458905) (lf 12416458905)) (node (lf 139650796044470) (lf 124804502618132) (lf 139650796044470) (lf 139650796044470)) (node (lf 128108608413863) (lf 7674539171474529533974) (lf 128108608413863) (lf 128108608413863)) (lf 3359035)) (node (node (lf 1368103) (lf 123157382692916) (lf 1368103) (lf 1368103)) (node (lf 14564335817) (lf 124805710577702) (lf 14564335817) (lf 14564335817)) (node (lf 1024109) (lf 7305649331493499338784) (lf 1024109) (lf 1024109)) (lf 3408231))) (node (node (node (lf 1253509) (lf 1008905281637974068) (lf 1253509) (lf 1253509)) (node (lf 3959840803) (lf 8855464088253328293964) (lf 3959840803) (lf 3959840803)) (node (lf 12618104419557713788950) (lf 720652912367501324) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 7986798679) (lf 891817192172601400) (lf 7986798679) (lf 7986798679))) (node (node (lf 5570207763) (lf 16107044869) (lf 5570207763) (lf 5570207763)) (node (lf 3825639465) (lf 1022401787203895308) (lf 3825639465) (lf 3825639465)) (node (lf 139653010940118) (lf 999890386271125518) (lf 139653010940118) (lf 139653010940118)) (lf 3178761)) (node (node (lf 10403094669) (lf 15435874350) (lf 10403094669) (lf 10403094669)) (node (lf 13624729795) (lf 1022405086678351898) (lf 13624729795) (lf 13624729795)) (node (lf 7584161833) (lf 855780696290361366) (lf 7584161833) (lf 7584161833)) (lf 3260741)) (node (node (lf 1035927981061849222) (lf 9371972909123995729972) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 44535388921869) (lf 846777891659677752) (lf 44535388921869) (lf 44535388921869)) (node (lf 8523735119) (lf 7674692299359418548256) (lf 8523735119) (lf 8523735119)) (lf 3506545)))) (node (node (node (node (lf 1138823) (lf 3506557) (lf 1138823) (lf 1138823)) (node (lf 15637815465) (lf 9298140897932261146678) (lf 15637815465) (lf 15637815465)) (node (lf 1062962225558880396) (lf 124809469460540) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 8892402629997261095088) (lf 1044957170078908448) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 13624270987) (lf 1135007170716205110) (lf 13624270987) (lf 13624270987)) (node (lf 101716973740197) (lf 126458199326806) (lf 101716973740197) (lf 101716973740197)) (node (lf 9076798001593970114710) (lf 7969876222341210996748) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2089211) (lf 8560172059089269456956) (lf 2089211) (lf 2089211))) (node (node (lf 1237015) (lf 1026943869403299936) (lf 1237015) (lf 1237015)) (node (lf 103916399583387) (lf 1022408384407977998) (lf 103916399583387) (lf 103916399583387)) (node (lf 1013431976446263456) (lf 999906878945787918) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3277079)) (node (node (lf 157231907782670) (lf 8264961099116549947444) (lf 157231907782670) (lf 157231907782670)) (node (lf 56630687948871) (lf 1022424878290599968) (lf 56630687948871) (lf 56630687948871)) (node (lf 909387) (lf 999907978994302998) (lf 909387) (lf 909387)) (lf 3490135))) (node (node (node (lf 1220741) (lf 8926117934) (lf 1220741) (lf 1220741)) (node (lf 11068532865974057386020) (lf 1080966172667134010) (lf 11068532865974057386020) (lf 11068532865974057386020)) (node (lf 101553901350691461164236816) (lf 124807858061382) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 2023651) (lf 999907980068044838) (lf 2023651) (lf 2023651))) (node (node (lf 79174434898054) (lf 13690830855) (lf 79174434898054) (lf 79174434898054)) (node (lf 1499191) (lf 131956697071716) (lf 1499191) (lf 1499191)) (node (lf 1794139) (lf 7674521152677973508110) (lf 1794139) (lf 1794139)) (node (lf 210015244730486) (lf 122060287754328) (lf 210015244730486) (lf 210015244730486))) (node (node (lf 3825410069) (lf 918833285130780718) (lf 3825410069) (lf 3825410069)) (node (lf 499765) (lf 1022401787740766228) (lf 499765) (lf 499765)) (node (lf 128108474179749) (lf 855780696156143636) (lf 128108474179749) (lf 128108474179749)) (lf 3457325)) (node (node (lf 1351717) (lf 8265060178308352278580) (lf 1351717) (lf 1351717)) (node (lf 5973286981) (lf 124805576359972) (lf 5973286981) (lf 5973286981)) (node (lf 2056363) (lf 792718202986954778) (lf 2056363) (lf 2056363)) (lf 3342685))) (node (node (node (lf 335889) (lf 139646903238702) (lf 335889) (lf 335889)) (node (lf 7583703081) (lf 1080976068271784012) (lf 7583703081) (lf 7583703081)) (node (lf 6107586579) (lf 7674512144379207122956) (lf 6107586579) (lf 6107586579)) (node (lf 16980549861) (lf 882802290162434096) (lf 16980549861) (lf 16980549861))) (node (node (lf 11879456911) (lf 138547391594574) (lf 11879456911) (lf 11879456911)) (node (lf 135801968320663) (lf 8486529217773582450784) (lf 135801968320663) (lf 135801968320663)) (node (lf 68725718605901) (lf 720654011879129102) (lf 68725718605901) (lf 68725718605901)) (lf 17047617760)) (node (node (lf 1269787) (lf 1080976068271767598) (lf 1269787) (lf 1269787)) (node (lf 4094107681) (lf 1022407285433204758) (lf 4094107681) (lf 4094107681)) (node (lf 9076843046387410583718) (lf 6789122477532624715798) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3506491)) (node (node (lf 88858040197222780681601030) (lf 138550545711156) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 5302231115) (lf 1022420481317765168) (lf 5302231115) (lf 5302231115)) (node (lf 16175177933) (lf 6936768493214165762080) (lf 16175177933) (lf 16175177933)) (lf 3178857))) (node (node (node (lf 1384593) (lf 1080962874132037639) (lf 1384593) (lf 1384593)) (node (lf 12148170915) (lf 14630469710) (lf 12148170915) (lf 12148170915)) (node (lf 119311441748119) (lf 7674593209172499939340) (lf 119311441748119) (lf 119311441748119)) (node (lf 17114783959) (lf 122058542874680) (lf 17114783959) (lf 17114783959))) (node (node (lf 10403094675) (lf 16912523388) (lf 10403094675) (lf 10403094675)) (node (lf 101717107974313) (lf 1022413881831981068) (lf 101717107974313) (lf 101717107974313)) (node (lf 53332555800609) (lf 792711605917188110) (lf 53332555800609) (lf 53332555800609)) (lf 3293449)) (node (node (lf 12684894357) (lf 1080981565829988398) (lf 12684894357) (lf 12684894357)) (node (lf 1613893) (lf 846761398985261082) (lf 1613893) (lf 1613893)) (node (lf 132506789404873) (lf 855785094336938006) (lf 132506789404873) (lf 132506789404873)) (lf 3211591)) (node (node (lf 3825541159) (lf 102266795671606) (lf 3825541159) (lf 3825541159)) (node (lf 51132727140421) (lf 1022431476971077688) (lf 51132727140421) (lf 51132727140421)) (node (lf 17114734831) (lf 891817190561988640) (lf 17114734831) (lf 17114734831)) (lf 3424627)))) (node (node (node (node (lf 1204363) (lf 3408255) (lf 1204363) (lf 1204363)) (node (lf 483371) (lf 9372026953419035902006) (lf 483371) (lf 483371)) (node (lf 12322920481182758551566) (lf 124808529952848) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 958515) (lf 8560081973902582349860) (lf 958515) (lf 958515))) (node (node (lf 1155085) (lf 102263641718842) (lf 1155085) (lf 1155085)) (node (lf 103916265447573) (lf 123159932829786) (lf 103916265447573) (lf 103916265447573)) (node (lf 5973401625) (lf 999913475881435148) (lf 5973401625) (lf 5973401625)) (node (lf 68727329366109) (lf 999913479102660668) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 118209782161559) (lf 1080989263820882020) (lf 118209782161559) (lf 118209782161559)) (node (lf 9224227824150620029098) (lf 846754801915494414) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 811043) (lf 999913476015652878) (lf 811043) (lf 811043)) (lf 3490079)) (node (node (lf 794657) (lf 7527109350565335220276) (lf 794657) (lf 794657)) (node (lf 127008023060679) (lf 124805307924512) (lf 127008023060679) (lf 127008023060679)) (node (lf 614443) (lf 122055857766422) (lf 614443) (lf 614443)) (lf 3277145))) (node (node (node (lf 122887) (lf 1105966) (lf 122887) (lf 122887)) (node (lf 11142049619144025096206) (lf 123157785346106) (lf 11142049619144025096206) (lf 11142049619144025096206)) (node (lf 132505178579089) (lf 124808529150032) (lf 132505178579089) (lf 132505178579089)) (node (lf 2056403) (lf 7969822198936891752496) (lf 2056403) (lf 2056403))) (node (node (lf 1140973581) (lf 1035940073541779532) (lf 1140973581) (lf 1140973581)) (node (lf 11437512780695877238806) (lf 138553901154406) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 104576584816600607743361050) (lf 6789095451536813932558) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 17114783935) (lf 999913479639531588) (lf 17114783935) (lf 17114783935))) (node (node (lf 5973155865) (lf 1080962874132037678) (lf 5973155865) (lf 5973155865)) (node (lf 12685107381) (lf 1022413882368851988) (lf 12685107381) (lf 12685107381)) (node (lf 9003056068993060733092) (lf 891817189756682260) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3440943)) (node (node (lf 99517145063587) (lf 12080234548) (lf 99517145063587) (lf 99517145063587)) (node (lf 7047159881) (lf 828753599156125734) (lf 7047159881) (lf 7047159881)) (node (lf 7584194661) (lf 936853186433122330) (lf 7584194661) (lf 7584194661)) (lf 3473761))) (node (node (node (lf 598057) (lf 98964972617780) (lf 598057) (lf 598057)) (node (lf 16107577488) (lf 123158993305676) (lf 16107577488) (lf 16107577488)) (node (lf 14698569923) (lf 7674521151578461880332) (lf 14698569923) (lf 14698569923)) (node (lf 2023543) (lf 999913478297354288) (lf 2023543) (lf 2023543))) (node (node (lf 14026940557) (lf 14630838362) (lf 14026940557) (lf 14026940557)) (node (lf 9076626847213796245654) (lf 9298194966416557129828) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 12839492374438441861196) (lf 8560027918612425900046) (lf 12839492374438441861196) (lf 12839492374438441861196)) (lf 3260675)) (node (node (lf 14698111123) (lf 119852807864366) (lf 14698111123) (lf 14698111123)) (node (lf 175925887434784) (lf 1022420479572934678) (lf 175925887434784) (lf 175925887434784)) (node (lf 7047274597) (lf 7674566193072293806102) (lf 7047274597) (lf 7047274597)) (lf 3408193)) (node (node (lf 88859811120685952352403462) (lf 8412697181293080428596) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 5302214667) (lf 936845486160740400) (lf 5302214667) (lf 5302214667)) (node (lf 1957999) (lf 792721501521838112) (lf 1957999) (lf 1957999)) (lf 3457387))) (node (node (node (lf 1646761) (lf 1144013270325116980) (lf 1646761) (lf 1646761)) (node (lf 12282388627) (lf 16107044942) (lf 12282388627) (lf 12282388627)) (node (lf 119311441649815) (lf 792710506405560332) (lf 119311441649815) (lf 119311441649815)) (node (lf 16577650871) (lf 7674737348549831868472) (lf 16577650871) (lf 16577650871))) (node (node (lf 12013723795) (lf 17046683655) (lf 12013723795) (lf 12013723795)) (node (lf 101717040857240) (lf 124807321583628) (lf 101717040857240) (lf 101717040857240)) (node (lf 1585320401323098144) (lf 7305739393590442262542) (lf 1585320401323098144) (lf 1585320401323098144)) (lf 3244301)) (node (node (lf 87971266199692) (lf 1080987063388209198) (lf 87971266199692) (lf 87971266199692)) (node (lf 11953940561512800755716) (lf 1022431474957811738) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 1080992019110461640) (lf 855787293360226326) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3457357)) (node (node (lf 7046766629) (lf 9371864823832450269238) (lf 7046766629) (lf 7046766629)) (node (lf 59929625468997) (lf 104466221916220) (lf 59929625468997) (lf 59929625468997)) (node (lf 13577312605488510992464) (lf 122058542678048) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 3408249))))))
set_option maxRecDepth 524288 in
private def p27771 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x172c0dd823695ab1a443478ad49b5701342474d3187ae109c20f4d2f9daa38942958ec0994734c4651841d1a5d3506034801b039134fe6528d41083a34fa6b1cdf719a210746fc4d5b8092012c1714cd399a6356c0c78daa99af36bc6b1818f19ad206e28d85ed0ce24042407c22310351ef63de880ea02307542a4481b8be21d3e346881a8ddb1bb43a7500f8ca2171c351c68d0d451cde3f68736a01b1d34409500b8a0e0692804c03700722d145d6828b17e1401e773835e9ea7075471646a58d1a1a9277ec2231df9206e3518f5310351e1e3f68786a00b067c1af500390321d941ae4f878d1a3e1c351447588ea191a39ac1bb0e691f2613482908e930a443e487ed0e91400610f832d1ec51cd632a85190b96092c10e83370a5e08dc3e388030e693ffe7a887549fcf0eec7f3473b903a1cea7fec1f317a13f9e7f380609ff701b403882589ff317d42a94ff79e2a1d727fac27b05b53fce3f687c89fe317a42a346f38ff61bcc0304fd79fae01827f7c6510b8e146415882af036e0ca429786a31fdb1f1c40188129fd70514040471390121c4a3fac8110fea18b237ac6f500c13fa63cd870990161c227f3c6fd0de13f9626a84d714bd3f8e5538ab109a6299a221c44301011d36401874c8fef200c3fb862c8f3b1fec3ce4fe18f161bf640586fc9fbf0d4416d4fdd82a203840404fdb81c602027ecc4d515411bd637a810b0fc61c327a4c0611e921e7a7ebc6f30ff61e327eacee706b93f4e0a980809fa3087c19a830c88df04c409f846e8eb30c343ac84c09f9f11641b883a09f9b0b8c16d80fd028a048a7e5c0e3034a01f42264fc985060a047bb47598eb21d9c3d74f138d2612ba3d2c5011e261e927e3c0e103491e4e40187929f8b1f0c3c44fc381ca02027e0c7670eb11f4e3f687d29f7f17cc0598fbd8496090a7d7cfaf1019206e40d874f0d6b1a3c35a862506113eee4068fb9903a206c3594fb79e2a20327b1c6931ec53ed622984b89f6701fc1314fb1843e3ebe40e874f1dd51ef640887bc9f5b20343c0c81d0f013eae2d88641099d3ea61cb85469f4f035c05b4fa58b023e8e10a83049f430cec7cfc24b06c13e761e680809dbf1a6c76e83251dbe0a041418f7a9f373d240304edd8d3616e411282271db91f763ee88110f053e662a785848ddb1bb439847df8fbe16827cbc68d0cd61ada7bcc69b0c8a0a041418f7909a13e4e34d8f9309953e5634d8165099a132c2dc8f938c8a0c9a372c6e5101d3e4621486029f1f1a743684f8d903a1e9235cc68f0d713e2e2f786b886471a6c19147c18d1a173c19d824b0d4e0d84374c80f10221d7a257c66d0d6d12ae37487c0892b03f4094425f895601f4257425b84be01dc12d448f892a18e42474f898be23c627c3c7431f0b1a3c33485e90d69152e28d854a9f070834103853a9f03148c29381e88fb71bb43ed85a09eff1684406881d0fb51eb637487ac88970f742f7868f0c321874359844b09713df640887a69ef70fa47bcc3e700553dde1f283e10055112e22587a69eeb09543004f738fa220827b8c5250a4e00aa7b7c66b0d651dfe40a87ed0efd3db640788110fcd3dae77287e49ed317143a086010e7620743f24f678bc61aca7b2c2550c053d5e29086570bb214ea3a1cf5310351bae37587428dcf1a3c37347d190061f423a0c21d1ead0bfe17f85a08dcf087435d88230dce1d0412582409ec709b41844f618b3e107a7afc14702411ace34786b29ebb054c1824f5b9bb235bc0c48db29eb3088c7abc24f04813d563d28f53903a20327a8c7ed0e813d3e3a087ed10453d3605d80b9003e01d40914f4b81ea04520f3c04b03cd3d263f186f49e8f09fc323810105b93d161b483a29e8700e410381ab03910ad616382fa85570aac31a82b49e83116426540f981f603e43234f3f84ea0c7a79ec1210cfe048a79dc27305b93ce601b814b01013cde0d581c69e6b0cd43a84f339db20e9c798c3c10786103a797c04b04160202796c3e30b753cae3628de09e53148c34b86750c8d3c9e0b4816d05653c960ba817905653c8e1e8860f0b0d1c8e40587229e3f081c78f4f21829e069278fc04b035607aa3bac8090ee93c76346874f0eae1bb4374880d0f5a12ec25e861d0b221aa278dc0b303253c66347866d0d753c5e1e880808fe72034376874f0fe60c242ce862c8b1b16342c9862d06121fdc40187529e2b20743a74f13903a1eea225c6e5103d1116222807908953b6e76d84d09e23109c2804f0f84ea0aca29cc5210a710c8e19083230c6a16a43574f0d8cfe191a785c24904713c2634c83e3099d3c1e34a85dd07c61abc31984ce8ecb1bac3b24f059dca1eea77fc6530b9e0cf435147518d1e3bfc376880d1df21d44372881f0d6e1ae430c858b0d453be6185861f1df13c0e40f8f0190221d4277fc68f0e9e206c18586250d6d3bf613483089df70bc41af4ef9861a164c3514ef78d1e1e943d386ed0dca203440f86a10b161aca77ac68f0be2087435a8ef38b42207c17fc8110fb90bf617f807b05f93bc632585cd0d453bbe24d86651ddb193c17886869dd71a440ad830c9dd3092c2f8835d0d6a3b9e3ae8ee5903a206a771c5cf06761a9a770c6e910493b7e267864506493b762678edb88be11840154ed986de0ea276bc6790d8d160603a807b04c515fe2bf807f0b01) (q (ReplayFast.packedGroup 6 0x9d48088f3e832b065482390b387ba17cc21146eb85d61a1a2d0c6eb0b4142c635087430d6d42be8088324a15b19ec32350ab8cb614e284ec5cf213942a6045802aa14f173c35050a58be2261a851c5ef1e3142860a08120a13f0754120509d867a1aa284dc275064120762f9881ca133156c2a950978f461a1a84ac0b30be6090a849c07f00f612d2848c0b30be634c2847c64b204142362298a98a1170f7405985f3083d4226136830aa10f3c741855085828e049a0f6c20b03d9420e2ad853aa103054425a907f80f2069283ec59f098141ee125835ca0f3053c181507780ea113a83ac275055d41ce6ce818d1a4141c60a18120a0df1c24377506d86821aba835c1651dbd41a60b28f08a0cf0cb410f830ca0cb1e8c3a94efb843e09a41848f150eba3bea782c6b71e0a13fa7ebc2750c8d10d67eb8434a0c70bc414950618b8e1944350505f812a02ea82ec3e3099141561b683849f77173c82a4ef79dee12e42c885971f761a8282dc2f11bc541660cf849b09fd415e7f9852ca09f0e3c2a84f838aa2155c2d18f83209e079a82ac33b0d45414e3a186a2a0a306bc0e2504f835614ea826c36907413fbe26c9021084e3fbc40b504b8d463edc18550498bf219d42ac8551041a1622823c38f022e124a822c121003e02ea821c20d03cd410607e8f3ca07f3df425c503d86f240ee3b98060a0730d0c1a750378f721ff281ac2e50559409e2ec9026a0671b943ff503181fa40be0a28120a05b054c25a502b8c9a157c34247d58432161a3cbc33f064911c61ee84530f9e1f547be8fc50f2e1304211818f08e1384e04980ba9bab37542a28e12a053046c38986e2a04f195c29c502581263e9a811c093016d1f3626983d90f993f362698fcca043136480fc5cd0d4140763258fd18b9a135c7e88f550d413fc606c80b89fdf12ac27e4fd188a6135c7e6c3d909713ed67c687bb1f53067c27f4f69842e160a7a6c3dd09713cce07e81209dfb123c246845d02413be62718ee988b21322771c49b0d050c4611183109db7035c05c481d843a1eda408c55f0d05202e36d86e290131a347f747598d261d62401c211060102d602380b49003356c7e647fb849a3da22c7c6991db516362c7858c8ff31a3477c47ed8d1e3ba23f5c66f1f511b9e2f886e68fc7013479947898a361e223f0c6931df91f7e28d8ff08fb31a4c7e847cd8d223ed23e3c68d1dc50ad60a282b48e83179c3a047c580923d32257c68f095d0c36349830c8a5b146429645478a36151a0dec03103790dee019837a86f300cc1bc437d80660df2050c02d0141046e020811a821b00bc08641d9808607620edc04303b5075e02181d683bf010c0ef410f805e043a1bfc03306fd077602181dc821700bc085439b808a0e6a1cec04507390e6602283988d6f1a3c35b45498a361522399c8110e651f0e40887c48f7320743e64791903a1e4238dc81d0e351b7e3f186de8edf1f8c3b747258fc61c92380c7e30e011de63f187d88edb1f8c3bc47678ff61db2385c7fb0e151ce63b3873881e71f0c07947978f861e5a38fc7c30e3d1ede3f687de8f631fb43f547a3900620023a3c8030e8d1e3e40187c68eb71d6c3db47738eb61dca3bec75b0f451dae3ad878e8e5b1d6c3be47298f721cb2393c7b90e4d1b7640586dc8e0b202c3d846f990161daa36dc8090db51bde40487288c5b1fe431645a18fc21682079c70501e5018637c80608de31bdc03046ef8de20182371c6ef00c10036371800c8dbf1b7c00646e18dc2003236ec6dd0019406e0ad830b0c561a3c186859f0c4a166435987a7903e20443d384c09f171a3c7c543098d260c22188c69306210c2e349830a861f1a4c18746a18d1a1a82354c68d0d511a9e34686a69de31a3477844bd8d2212f2260c691098112e634884b889771a4425d44bf8d2212fa297c5190a5d0dbe026836e9ebf01247af4fa7808e3e9a7fcc5231ff13f3e0268fce9e7b012479e5019840e079a7c1c5211f053d2e01b8f4a9e8b01347a244958092125280bc5ef1edd3d0634c8f409e7f1a6c79f4f37840e3cda791c2191e4507a602581e883d7012c0f541ef809607ba1d2c04d07490ea602683a8874701341d143a1809a0e821d3c04d074d3b660268ed88d8f1a5c3634ed78d2e3b5a0f6c04b03d9071e01c81c6899b1a6426644cb8d32132a193c69b064d134634c84d089931a6426444cf8d32133a0dac52703690dd629283748177011c05d45598a461562091c0490245049602481248253012409441278092049a05cc047017102de02380b6815300d40544115806e0452090c049024114ee290853a8a7f148429f45578a46155a2aac5230aa9154e29185528aa3148c2a841c5807207120e6c0390399072601c81c8839700e40e5438780760e1a1c2c03b07090e2e01d838a871300ec1c4438d80760e3218fc69b063d0c8634d8320864b1a6c1924eff8d1a3bfa29ec5210a79150629085408d5f1a543574df7808e37da56ac68d15a9350601c8d409f571a647d54f8180963e023eec7dd0b411b6e36d800c816b02d404a80970b75405612a824b1311404e1d2852506e2191a808c5b3044e08943238ee188b611740154ed58b6616c404e8f709c4b061c0c0808d01511e262f485488d771a3c2f7841f0d763b843c44df781b237da1b7c36f074537de04b80b69b5f) (ReplayFast.packedGroup 6 0x2f5c1ad8bf0a4730d5c1ac8bd2a46f024c7b852358092012c8954287850e2ea45f8828d168148ce0608b2aa4633b9435b522f8bfa2e6a916cb3902722e7255ac563156948ae0358067096948a6290852311d6157c4764929923a3e144945227879e12d2912c5230ad2488e2af8abca42b041c7b85211a42230c41da8c429ffb48547fe8bb8a44318442bf521f827a04d45a6521d8e1a042a90dc14d0969486606880c31655485e14689d085130ae44c8428785122d141438b3a85130a241458baca1fb0bf487e8302a42b07fc0fc8ba4a42700cc0188baea4230ef41dc8c28a41b4834377520f818e033c582520d8e12043a905c0d704c148261518ada97772eec5f681f517a12eee10181f9177511e61e28478a40f2d242348b34a40b01f403f8304a2cf16fc8b3520394c6157c530499785d6265a623c5210a4608642c2807d06092b6e2908527188d2b6656c8ad70ad22b6a56cc55f0ac62b623a2cf150e8948065ba8b7105162cda8ffc52b172d2a5e2908523152e157c54a51fd8c6e190429185250746124a8fdc6c50dad47c68fc8b9f23e22e728fcd1f909f613e462251f9987e13dc61e51f78a4214941c444798a46149423c83a4a3eb0b941ae51f385722d528f8c4f5173547be5dc8b5105162ff21bfc0610ee60dfa185c81f1e020c2a8f6cbfd06b62fb28f5cba90a562fd28f4cb9f17f60d6c5f34c47842207225b5cc39188e11a45b551e7841207a28f2c6570d5d478e0b1815f005547867fb8360a3bf178c35c4f99878e3e627a4cf490949477607184469f3308347cc476f86d20e22028c005009e0144252837d09171dbc3cf4485890a122c32351db8e1204328ecc20b03d53d2e0a08f4aa3af06ac0e2510b88a6442a8eac281044a0c7a8e9c559208615428e8c541042614e28bac64d22e9473e2eb843f01b610528e6c0d52045472e1f184cc9ef319147bc51c98b720894113858ea38f114c2605097895e0bac84b8820a38b0d2476b51c38422073277bc66b08a63bda829d0530d653bde26a8ef68fd7146c3f551c18286048a8dfc64509863b7419351bd9eaa12fa8ddc6a11eaa3d328dccfbb236f3db47ba50c38cf2430a8dac4e90d8d46ce0a28126a3631ee440651af902a1ec42ff4f7989a20fa47bc51ad88b212328d5c6e50d4546a62b48682a1871a6c86151a789c63d028bbc5cb05e206ec8bb51a58aba17847ba51a3841e09628d0c4e320b945ce8b98682a33f1a0c81b8546a33b1acc2cc8308a3371a148ccc7a30fd1465e12a82368f930bc43e4519584f60c7a7bac5c51ee9464e1fa8238a32343ac359518f842607328c6c3cd0719462e2f19128a31313547a687ad102e1a9a8c3cf5509754616175900123073fdc1ae51818d2e19e48bfc2730c8d45f612a835ca2f7087c18451678bc619842b491670d6540d641188211fe61e8c2978685036e40d28b5d16b10451f0e3e187e6a21f443c41051798ad245de29791730d0945d62b4852ca2e71f0c3ff5057a0ae20128b8c15122df038c0d2516d84f20444157516b8f6218028b4c65306661a8a823c69b208d459e7b585fea277040407f86468833051c89d44118832169c208516585020894192514d875a0d9c085914d06f1458e00080a08e5f1cb439751618b5216e420a515f854604528aec65b0a811c663968718a2b7042414582b113a11c862fc86c683b30764390515986f21dcc381515780fe43b28aad14d0215454e0a881a4a0ff054483f914aa2a3168c2d68414a29f01f40d2514d8ee61c428a5c1510965452678a91158eba0d7a206c5c10ca60ce435144078cb21aba170c407081a16ea16cc2e10c760b6237bc13901d211a408d41d98dee0762069c0d32229451e0818646a28b036405b514381d2042a8a0c1af039144fe29a81c8a27b14dc2c4513b88fe048a89cc2cd0586191a380c701021544de29b8388a26b03ac085513383b61bdc390470f8e4e1c3a898c2b9034e076a897c08b01a602da35acee51e2a1ad2896c75f0eba3c0477286b4a257190c31b82dea2531a4c89387b70eaa208c35a51278c4218a4892c6b322473c0c1845121855e0acc88fc211038d447613382e705213e7601d8f9ca23714dc1c6511986761a6c34a9117866e0cb44d75115811602a2889caad09aa2a8a888c4590921443e3d18684a21b114c553510b8cca126c23650dba1b60d72884c6250611441e06180c11bb544160a5829f0609440e06780c5199907760fa81dca2030eec62150ff96ca063459550fd82960aca5e6cc35179a151462450fb858e049a87cc07700ea0c126efcddf1cc213ec72e50f78c9e276287acee1092143ce3348f851ee61f7a878c63b0c8a1242121c223048543be04580b6a1db01f418150eb8f462082874cb51051a2ee2873c389081d439606b8258a13b1b9484e50e38d3609ec78650e18286049a86fc0d5017143760c78cd0a1b71ccc3af50d984f60b7286bc27b06920c82380c7010e194356134832b0615434e33086b6a19f046433990cea10f056c84350d181fa048a867c2e704ce0af2866c21d2129432e35884eca10f0cbc84350c9946e109c51550c78b5e0c9a3fcc32f0ff143161118eeaa18709ec32350c18376195429750bf86661f8285ec5f10d711aa62c986a8a17706ec14850b986a6426a85bc33f1e7d42d64dd84271389426e19f909aa08f))) (q (q (ReplayFast.packedGroup 6 0xe12190c35306414d3e030876b08654d3629d853f07820da42ed8384a697156c0db853aa693053408a51a5841607a23e1c5bf0aba46943e190c08f731ee43f25347828e048a9a2c21704c54d0e17882eb13390dce1b984629f273e4c2dc84cca6830d0c8f2533f8b0e14ea8e8d1d10b0e14e299ed03f00fe0f340e2853aa32b46542d78ed6a677171411c53398822105401d8f76a66f3dd48cc92f2a66b17ac1cb84710a954cce0118462a6630bc44cd532fa3321a0a81fc54123a207127b7cf6f08a640fc40f532d9eea4cae3ed87e4a65315a42df8ff30e6e1ec48ba823907f2181a993c219078e1622992c14502454c8e2ad8600a643093c8b5531f8ca24c6c8cc9316a63b17cc125821d0b414c6e2b492b6a633171c328852ea62f15a49794f7b8c8a09e47bd84d0a56f179c95b531588be478c26584cd08c24c4e1f4802aa62307940da445f88be0f9c26452f38cce4bca987c03900e200dc03783030555474e87e82ac86e300a41b891d2a61b066428b530ba2d619841aa93088b430f742d09094a61315a4887d10f23bd45ae2f185bf23be15a48b54745865606ec19887450f9119b62f1833704aa19b26d7c337049608746d75307865e088c8078fb71ec5206e2af881aa5db20342cc92eca60b056c35c86b70b32165c31187588e873bfc3a190bc832717c405981930d65468622c91a0a337466c300517b939a0f644da44438882110a85fd1691f6e42fa198c269066245ea55ac56915694bee17486670d0942be34d90ae9de71a3c77945b58b6a4bea245c3b7091549561d69254a48f07e4923429982960a6284bc661212d45de32a9176a0231a6c8085013809a404a95cc5c125714ade2e092b68d6b0cb435a52a58cc24a92152c0c70549449e2ca91268ff7179c3fd51d38bf2474a78cc5e31e314b6609992d8a59704dc9654fdb80923f6a924c13724914c0e09a810aa057198c815530181ba4b8296fc14725bd49f6109927ca59f084c9674407868a101a79fc3411e7d44fe109913e8593050416452538a06494a89ec2132279153e106854ea3bb14448ee51758b7e45d28afc14b22bd1fae2f587eaa5ff083c0e35107818a441a881c0d1220543ee0a290fa8f1319a43c447df8cd21f7a3b7c3c10edd4bf61e591f68e4319d43905019835640627a2c3c11e893cde01c8f36a3a719d48e94ef38a363bcc7c252fba28e026c0b352ef8656093c97752f9831a340297bc339049e400c20652f586924652962c27925893f267bb8fc902ba0c92974d2e90b8a2aba979c2eb0d091f2632787c8a5e33d4484a52efa3061f82976cf1506114bae9358550a5d3173c2e58ab115561b24559866123ca0ca41a28343139e28fc13492e78b16164c89252e58cfa15622cfc0b30be61acc4118f510f0e091c2cf8422a5c70f4c25a4fd3842a3f4a970c20f04c54b7e24081248feb1fd43a582baa57f13d495f52dd870a4a4c1c452db8bba1aba960c32b258149f61e6927ca5b311a4078811aa5af19ec2ab52d5808204cc37950ab838a42ac0e352d3809600ac0f28120a5a30364811511b879a446a967c53703914b36075813902151d9e01987670de600141bc52cb8516043a78bc2171e2d4b2604d80990b754b1e07282170c260972962c27700554b0e06c8446a58309a43f0874505253f6e0a18fdaa57f0ed41fb848b89160de27ebc69b1fad4af619c82f1201e40cc8155185865a461295dc16102ba3dc295cc2551f763db430152b7849e180295ac5250a46190431b848d25670f0c1d151e58bb2479279fcf3f0cb216a435752b1899a133c22c84eea55f34842348d1aa55b02cc65252a782864ab409184610991064e9538192a55b050c955d24121a2133a954c45909d21322953c71f10494a9632590529d8f3484766841d1d8d450e0969142a547121c09152a1828a0b1c090529f8dfa499294ec5d30a754a6e2958a94a28f04148a3529987fa4a560429294a52f01ec03b81a4a52b02fc05052938bb614ea948c033076a3e6a947c3c501014a3628581a4a5171cb403052898792102c1c2528787d60282942c0fd02f94a0e282825ea503007c05b471982361c641ce527f8cfa161293ec5370b09122e24584a48a9f153c0f5527b82a60c0a93cc3cd071149de1e383a4a4eb035405b527382a649c61e984b0a4df0f1c1d0526d803200441e48fdaa4d70da41e08384a4d3032c1fc80a0a4cf14340d25265810e0282931c2190101498610582faa4bf44ec09142d5859e0b54323525d87ee0de2164c0f502450b0616482c10c8d0a9637e86f90549496e10c8304854b10041bc800701410a5e15282970c8d496620080a0a4af01d403c84b4a3bb0f3c8ee5255808a0d9c81e42a78432161214cc11505320a9c3234091826a44d2047c08f012216ea929c3cf028e11ec2565137879a44da8ebc20723ad494603b807f0152008c1c246f5805e1bd2927c14721a11f8619587e0a49b192c35146b5843e1ad2336c66d05ce3f543594fe586da0e2a7f1cfe51fc62a7c26c8a5c9fcb3f947f1524b81d64532924c0eb0516043289ec3cd22793d0e29a8f42a48f010c1d985450de2491639481daa48703ac7f4c13902163fa4252524189060404091523f81fa3d7a91ec1f3034e06f291dc219042214ea826c3c120993c5e0728f16967b2cf42a28b48a47311a45b64bd7a472) (ReplayFast.packedGroup 6 0xe7c2a85485814a0f9420a43838bb63ddc1c1802aa90719ec2485481828204921c1c383081d42ce05990b2a6a7174c32d9352a8ff4b9c82950ad8a4642b2a3ec62f092151ee2fa867b0ae61542a3cc51926d551de08a807b03914de62fc867526f12966094849514b151d610a8f38870310e41c0840ea7bf174c2b993dea15b1164856547387c64b6ca38c63309914f7e9ef8554a8df0f0c223546d8baa195c975423b836e08eaa35d13b02511aa678086e50d520c228bac1571e111f6e11187daa2e715a48b9917486470d0c191536b87ae4daa2a4c1d50a91151e2b18546a24b17c41119124a31b46348da47db8be60f5c3ed53cb87ba4f2a29cc5d30a711346322827f07ce13421bac38306e94c4e22f9313099146767728f15233951a640f86e51dfd519e0b183e909a14e7e28d939e8a9717a42a55465a3aa07a256bc56915ad4cfe0c08187011a059a99ec1c5267a4cfa4f2c9e5136d09fe13e827ea31b16b4954438da31a0e341e4861693cb279421489c2a8c719dc32347318d6a1cc2a1ac2f10cc250d2a30cf1520cd517e2e8944ea8bb02cc6865353a7ee4d4aa2dcf0127b60bfaa26d44d0d8d51662748f40a13f0874125909e8647059419186c526b5515e22c84e909a151560b2832528a716e42675451807200dc159544f8bde0f5c89454118dd250428c2c24b230946d633b91b4a89b17dc36c5361a6c23762a25c5f120a5512635886d2a5d717d497554478cb2510a975c57325d614e2a22c6590d62510e36b94418baa1aba4bfc255049625faa1fc3531cd150f62f786b28c5b1a3c3164f658b8a3d92918d2310ff950ee2f886b2a87319f47fc480f865e173c407543787c64ac2a1ac3370fd9436e19b8daf0496436aa19c5fb0dad50c63a994308c5b449c31687f71f8250c6410919ca24f1674893542f8bc64a924f3c33b066e279aa16c33b20a550ae1e691f6a8530f2c25a54278922123c22d83a2a84b082412c5423868641aaa10c1652135507e1f192a89f6701e47d9541d899218e4363541b85d645f2a0cc15b07ba088c1968758a82f1ba41af54158ae6185aa09c0b320be3432a08c33b20f5503e6878d89031a37f2a06c3dd2705396e27c8e5a99e30634678540ba28e4b240b35409865a0c22312c2f10c49501e1a291e4a80b09cc08982f9055d500e2fc85509b03093c6c0540186560bc48a487e0a7ff3c0480053fd8f621efa997c5e10ac6198c99753fb85e24bba9fcc24b0bce180a9fbc03b007215029bbc19f06c5189619b86249dc314847705353a6a64dda770cfd704ea116c857937702c2070c77053f58cee12329f9c0d50169265e17889968dd7199c375502da40a40b29f8d2f90d8a4fbe6bb8de2a7db48fc97c4fbf80ca00aa52cc4611e1125664ac8a5904463efa9f5c43b27d3175c9f3c3e308291d262e78fbb049608743a48814a7cb059419f8182a7c70bc44a153e18e161e329efd26b0a711fce7db83308ce70cbc346826d0ce616343f986a29ef73dec2d886469ef709dc7bd53dda58a191a9edc59d0c520c22986d30d06c14f6636d86faa7af17f475d479784ea1e5a9eac42525714f4e7db8fbaa7a3361c0c48dc0a79f0f5c3db53cd831e348a9e5c5f30f6d4e7619785c10d4620643b2880d1e2a20547a8939ca79306dc11b53c7809601342ac539d849e179c186939d04854d762f0935ca78b055c3ec508985d6199c136908927474e8c1af50cd849643329e1c15709754f06125893e92f7092c4bd44038b9a0f6420153bf82ae12fa7f0cfe108654ef60d582dea77706ac0f445498bc2158c33185488e8317e43a053b9867e41aa9dbc16523954c369868602a2fb45f47dd53b582ca469a9d9c35b1bf94ec60ce8362a75f158c3318684a75b176c29e530d884a4c32863c27b0692431c8e253ab85e20d728bec8190eca45f28cac349232945f619d917ca7530bc497b53a7945210a451a53a5843e3baa370c7290dc10c36111830ca747062415e53a188b2191a9cfc5eb0fb509fe13f802aa65f4cbc7ba518385e2460a9cec18b06c14e6e33e8556a73317949c947c986561f229cbc38908211ce62b48738a72b177420347cb99120fdc64347398b8a14bc3e5878f0e721fa411b91798b3218023a4c737047118962e281bb0ad245e429786250e914e4e21485fea3070cb48c18330a133034c0bf47418bce3d443d8874121323dd29c8c5e10ac64cda9c7cf510f6209043009099839e42629c6c223049e460c184538b8bf219d42a953899c8a1b14723538781ee04529c2c3cb07094e0e0ad875888e30e5c23887eaa703139498a537f84aa46129bed12f03054dee12a8360a6674ccc0b35379839e154a1f7c3ef0c054dde8ae853b079a0e12742c02702cd322e74283f919153cb62eb8f2ca6eb49ac29e53738cf63fe29b8c0b31a014dbe03d807504b14db606e80a8a6d717443db5369842a09629b3c3591a114d9607e92a09aef33f40c68d769a13360c0c68d08a5f337ac97c8d7ca6c706246bb4f918bca3e429b0ccf3031a35ba9afc07700ea0c0a9aec5630c014cc61759330a6b7132c26686450b720c929acc3371c751fd619b82f11c7519c628d867103aa1fd28bcc5bf22f14d5e7348e3d06b2378a1b5c36b07154d5610a83029b03179c3004d079a0e37cc0c68d80a6a7070c015503fa07e4cf41c2535186d6)) (q (ReplayFast.packedGroup 6 0x29cc911906110321d9440b84ab10261e8c32482eb25e6156c2fb819f26ee140412484250c2e1b142d490b6903729cc2fb922320c220643b291c5103634bc4a482eb06764012697c7c1103729cc2fb91c52446418440987a30cb619243178a0912d6206c9798aad0ab616747fc876f203234ba834cdfd0d8a3852539d4fd0cb22b1c8348a49066a50449e28a7315514f1691194fd0cb22b1c7d7900e94e753f49118659158e41a45248335201e203478a8a7314d218cc9e28f08a0d31924a7e8659158e50445398a69244618cc8348aa912ea171c34685191f76531c40a5411843a25d2539d22329fa196456385c70d1a1464a088a7310295046a7e865928222b1a771c6651dc54e4e2f29392aa330f1c1d155038a32540a3edc6930fb5545e0d68228aa2b175c21d83e3081d29ce54183d714e54c7e2dc840e94e720744ba4a2d81ae50924acd4fd2a2a4c7c51692230cb229cc2e3832f249a20547a88958aa2b545c52f931f144a488ca8a85c70d9a29942b4832f249a20543d892b712a9545e98f8a252a2a488c2e3819f065e4934372875f06c2092c4aa55158cb2299aa2ec0b919b1508686f945ca63f196453394fd0cb25084534859f1fc629041a4922312aa27ec98f95138d9a2992a10d4fd284229a2a84c55b071e1672a10c6492a262974a849420aa27488c32495132a130d244aa950913f5544e830880d1f1a544c0ab909aaa2753fc25e5511865e414a8cfc55f233d4e4e2b49392a9d71ec4a75550f947a135451f550d865e28c2a85c50f0a26383aa84c2eb25e1541e529908f14f15246a488a66aa07172c40e459f8c66514a2a8c5f526e615440e7859ea8a70594a298796a09f17d482754fda9fa434c4118f512a05541698e8a80aa0719644b9821d0496540684a8a80a9fb53f486954ff87ba294aa7ec81f0dca50422cfc38f0b3d53ee1978a42a9f30cbc80753cb843a0bfa884c6b90d6e1664884508784464f2a25dc4bb0c56421a8a7c079229d53de41190bca937146419a949b102a403a238c66f08e153d6348931ca9e7179495cc429257150463248fbaa5e350447dd52238cb625b4911864914f63eec10e824b25e22052a78c32f061a3edc92654ef9ec60cbc3af9004a9db0f1c1098588a9d70d5430054e78b5e1b1a3e0c19f0f81534623d825ea81b37ec7269403a6de3f1a3dfd4030f7d4786833832d049647827b7c3dd1edd488e32d8659157146de196901a9d7719848874a418d9a196c32c8ebb14822af2846d223156d2af656185691571290632d86cd1d764234a7391b7154a2adc2af8abd0e4214342738a4112e146de32d86cd1d764234a7391b715422ad4390850d09ce29044b651b78ad23aea846ca7f0ad229ea75dc6cd0cb2192475d8a8114fe256c95b94d10fcd3d5640a87b1256d3aee366865b1eaa1c842bf8eba9eab1b34a7385a10d1a196c324850d09ce50344b483dd1eaa25c42e085e512a242dc10d896d0a324cb27aac3dd065e46dc55b908d02b6403c7aa84c0a36f0cbc2e085e5236e1a8aa74c45302b61302a06c5f314822a942e0824f1b0202cc3f294e90e76090c51e4a41816653a452083dd0be61a34111832f1dd650343aa8627211a17043db54e9a16e0cfc12d905f19e633441ac8d0494832914a748a408b43196c32c8ac3154e2ae42f286910a3216fc4b9824f0b42086c11190b7148d53a628c85c10d1a4c72a73c6330c5e139426485ad0d8d3c160cf8f049e23067c78854e5849e3e42a71c2f129bd538632886a10f7a1402a6fd00721a553760708262a4c70f4493154db85e2193c3424f6f8bde3dbaa6cc2551f21535e26a9060a9ab093c1b041b183620b7aa69c3cb0076011c06b8fd2a697069c9235057a056157c82b511d8c9e1d1c3d1911d26964bea837c13901d641baa68c6e51f75533e17590049fdb4c647f690609e17027c78554cd836e532e2ad8f56a99303a437a51859e2646144ba54c7a7962a0a7b1c32f1ec54f4e9e99000a98b0f643db54c39eae475c2a946eb8c961bac3ff8f639e021b947b185930d4507660f981d887030f841c0545586865152796c6991e5950562e99414a9831a64856454b8cd2152a988c27d262143062e590c0a2b70b948ad50358c9a40d2a5fc1350de9500e3c390908fef18e426447a9879e111a2cec67528050c3e3d487af0fee3f042ce830ea97b109420a54bb89ca4172a58c07d29614d3680c934ca973158c2af89eca96f0dbc95454b58bb24fdaa59c075088d46662b491a9233217faa58c075089152be2e0904a8bff179421685fea95b0f5c3ee51b19bf60634686481ba0c246c440d54ab9e024ffe11183089f23170c7c846a98d4a1aa4406874b0ebe3c548444f139e264ffc40f547d89c61164a3e86aea9532a7c24d8a9085230cac14854a78ab64dcaa52c49b1535528e3138fcca94310b4301549f8862170c30154158bea505215fc04300820afa9e7c5cd279d52761df84a4a5f7193c97d549b8d26087c2e287b6a35319348d454998f4650c252ac42d08622952a4bc43113654f7e2fa93dea92b19342e4852e89fb126c27e5305877e1bca80dd01b1e064c12a49c2eb057952462148a80a0df41bc086548f8ac61faa0ecc1a703b206f225fc627097d523606886eea91717c42f78964a9130a8c0c3548781ee4d222bbc5f50aa90e7e2bb867b0bea) (ReplayFast.packedGroup 6 0x12b60358067095920463318810a78f17e433a93c6a21f019c03584b09c130634704841d1c19325664a864b0b82178c33091df221e53ac4114c958b8250ba644c5cf279531de63b8c9519120b1410581e69f7b08747de53dd8092013424b48d391aa234c01553cf8cfe09f432350ad809a116434c8647215a14947b8807307454a3e15c81daa14303d485046ed809a4a3a2ccc14521a109163f086ed1b5d08fe1228599047d4e8e19a874f843e17c43a74ef38bd2087c2e88ef2a03f135c80f53a1a62214d42a95393831634427b9cf851ee61e229a6c74728614cb61e183a4a63b187c351531b832a1a642d883e927b93dee0ca869908b213a433b8f7b28ad4c5e2fc92ed83ca4b92973c223212a3ffc77552238b8a4cb28d7c0a5082d3dfe28c85c71efe403a8cfc5230a4216128bac195068a510a891c21f066a1d3e3a791750c3e448a8bac6b30c321d3a841c5c10d451ebe3d688250f5e3f04884506184320c02810c213038d3fbe1408225064d3ee67d086e90eba18647dc4fb79a0a37b40c68d7e9f53065415982af042241e27c1c23115e1358635690830c0112f61ee84bc9a5f02340154abd8d324e82539c21f2811280631586230c3a0cbc973947f25da1a8a4acc80d0d451c6e0ca8039006e0ac232dc19522da044488f8f0e8cb3070c2ffcf370ab253b42a9459f8ae63e0c9a68552897704646b042a18bca46e20cac2a1157a488c32d85c70b3e065451f815b29e225aa0cac65b24460a8426a9061102e12ac4068f8d0b3e12ec6978fa9033e28ec24c8a2f12a2203438d88150f0e18cc31780b3032912ee26a815b09750a86911865b235e53e4150895b1f6e067c32d86490dd10a8640682a1235e196c7db92230b8e14642ff87db12b117fe4aa819f20410a8615092230cb63edc8d7832f201e067c40c876506c2092c4b442a1854229cc319919e85430f8c8d78fef1f6e17fc55e865b14e61964317944d09d2097c5008a0f1532126c1504a0194e618c42fb8f2d157a29cc32c862f289a13a412f83e3235e3fbc7db92230cb6171c319905f22ea126c98b8d0d140202cc4a4517592ce45d4a785317a35e2af453986590c5e5134274825f1f6e196c150c6350c5e0cbc0cf8e8f1bf60a8495382dca35f196c7db85ff157a167c53992230c6618c45228a3d145e17dc0cf9021144a3cb48cf91b504be28ec24d941312a1467e362905ca043171c26c842729c11bae19786ea9fdf196c91185c70c9240849118a730b3e196c7db919f0cb22af431782b7069651342748fef145d467e4b4930714793fbe2cf82b70cb62af453986490c66097c51d849b02323fbc5128a5920ba1b146c3502184da0cbc7b1904b0e961d7c8104fb7957a3edc54f5089a11228227dbcabd14f23edc4b550218cce09b417593a29f6f2af42cf8a3f2446196c31985f30446171c3468519065e53c48078157102a4f3c7848a5e9e371ffc37294f88bff488c2cf865b157a3edc2ff8a2f0cb6488ca7c92230b3e196c55e8fb71e3617fe2b485c7204217fc3f386e520c2403c19a950ea043179454f8a3f07ba526a7dbc65b244615a455e85c71f6e40842f2919f102a1ec42ff8601049a25aa8cfc65b29f2488a810c65b244615a455e85c720420fac53c895b2a0e10c42f391aea043294c9118569157a29cc32483e314f240843f487a31dc64aa453a5021a44615a432d85c71b02256a7dbc65b24462af42cf8a730c9228fc4a8931b0ad21fa43f387a30dca3b8c8108a3b283e289255ec65b0b3e29cc3248633157a3edc8cf8a3d29761b3451294f31489467e7db865b2446171c539832f249a467c98b86cd15494c5e539865b065e488c2e3924d101a467c55e85190c6652ec3668a650fb625c28cfc8150f623edc32d8abd2446171c539863326364e4c4b494bb12a93ede2cf922314e6196c55e8fb712a2171c346851926393ede2e3868d0a320cbc9268815210e3edc36689709f6f0f742f2949a957b29cc55e86cd14fd2af6911865b0b8e2af4197924d1e3720543d8931b12b52af62cf8a2e90370cd43ec8fb7201d196e40d8a730d9a19644b9859f148e088c911865b15862af42df824f1b021f9439d950090371964540881b0cb2167c52392230c663c6c4b95001865a40047fb90049e372ac43498223016617cc78d8a67233e4174553519f833e1c7278dc5190b9252b46984a418c56130240dc6591562167c523881b154e2a040cf89730e3b056c1ee8f1b0e3a3df478084c10c560c4240dc659156229cc274825f1536067c24d86c50cb22a046fd942112e5168633283970bd6467a2cfc59f14e6488c32485a1262e206c1a494c69037206c5208a72a62f4c5c91185a10b8e1a3428c8971154a4c7453f54c7a98e3eea98bc81b0d9a29ca2d0c81b14e61b349118659158616fc32d8abd14e625cc3248d810fd21e8c98b8a110692168454054c78ad2205440987b10f464adc98b89489037206c32c86d890371964324881b154e50464b493c5953e41660cf86e99f761ba47d0481ba4461464348881b20b2171c26a93c4a0b3196434892230a3225cc2e595049037488c40d85cb0cb225cc34892230a325412697d061102e12ac82c481ba446171c3488519103634bc9e2c96b263a29e2697ca73244641844068f8d067e34bc86b8157097a0f743e0895a9a5f34bc3e089489a5f)))) (q (q (q (ReplayFast.packedGroup 6 0x216612088590c8609042d989f3064a2b94197895295cb18c42d286af0482262a4f9c6310b4a27cc357898a95c347cc5c549f38146190c38d832f2576254a496c2ad055e3c7c8508bc284831234291852703de09041a68bc5257a24b41968c00925b148c293848d03de09041a68bc503aa028c5f982e713e624b41a28ae4925b148c246852703de09041a68bc50a420754570930725790906591892d29e609040ea85230a422b8432185b3064a028c19f89f3125f0b9c0dd8ba88483190c2d9892d064a0ca459182490a46149c24681ef014614845de82e706860cfc4f989ef13ea08742f682411f061cf2496c5230a4e12340f790ed091a148c49781d5125a4aea591c0a3091a5484a9d8353298e2f648e6823d164554ee24685b30c860d4c19355218a46149c24681ef21d92f0e5af82b917855476a798beca57b290c0ea8952967b2cf45a85213a42630ca8f6d1ed1731028e051848d22ae47da880d101077e0ef461e5101a2023122909cc430a8a2f2a8f6cb8b0a8a2e8a8ecc3eb071543b61a98bc4a1d30ee41df8c2aa0df148c29391d89e1b148c29283a28f87309c2958bb08147548490987c3091a16ac2d280a302a60c0c9aa807f0c2e28b628784b48147123451690ed014528b690987c300ee08545f68a2d18360d645d1952d1e4128b63e1820b17a2010c10a8bed04222ee40f88c3118920edc0198521145a2d4455d81bb04a608c48378b0d02e62e1a516c21517da08445dc817b2a39028ea9d87c3091a43a40a58f0d05f6306c01b85270a42071c0518081067624d2051c111145a028c8f650e98f86149c29081c72a760b9487492bd158d54ee3e18c492426123436790791746313427b8ab2a937292491ad185142524be44d892f03aa2162909d2130b4a18c435786d0a1d3306c3218631056643a44ec52138da212341a282fca25747fc5d148ff8b66190c89547c38a46123410c852121da1612246c7c3091a54fc367949b2a8223fc623c3d325c601ec8cf48ffa93654fcaa087c30c1e123429085272042149493c92130f8654fc3678ab30b62169431886af080e103c8fc8c472a7605b40bb951b246a2edc5f38c3f185a2fec5c18c45169e07ec06883b5051623fc8375235a46a2c14614840114d148d627a9235160d54ee8f4953b173555065f6824b12e954fea4d848d0f8653cc3088bb92a7e148455d81bb13b154fe2d28406aa7b0f4ca9b553b8c6e190c27a8b9d17420f4c8cf807b041a12cc23d82deaa730864a565537842e467aa4dd5370abe148c24685a50a4218c43578343068a290c3a2949aaa6f148455d553396020ff4614552f971a08bc5c94f838dca403a246cac7091a0b9419d8f82a9d7142462752bd86523e0e29085231f0547b65868bb9046a306a872d4eb23ed3e0e55d8ac11f06403a7dfc109030d3e0e819902a95c72bc45c68231171128b6293852500da3efa39acb7316ea0d6c5b7448d891a28b48f694f92a421f0c32185210c6254ac1588f83013e1cd23a4c66325791cd619490e50e922b8c39a898a8e933bfc32988150e923fcc8608984a1cb27bc4fa89430ca21d227c1d1ed0c8618c43e19521091a28b4a9582b129f20ca42908523068e54bc7c18b8d174e2cfc14594c713de27cc4fa8315201e43944a18815031617b47a88fbcaa5753e40bd91e90b621694a978f8317da2bdc307841517c248d61fe8a689f070d6c7c18b88a1cb2dc45b9823115dd28b624695210f8628b4872861117454396a9983570c222ff276ac3d3233d28b68f692350c6e190c31890e5068e1c6c1588171022205ec5168ed4aa3308247c050e59ff63f7c24691ed246a54842908523067e5464a9b825921ca01e406e8ed501ea1614a955537842e3d2ca95cbb90a4247bc4f789f52a56027c0bf5519a46a18dc321831525760b6c0369424891b148c293848d23ce5462a99c6111835546624680e123da48d4a9086370c860b6c12c81990b66190c2908071042e0d4495d83250f2e05dc8f789ef13ea250c32886e8891b54cc3e186370c861b4ca96951905b60b7ca9b9505091954de2d98643238203f41928350aa331b4c3e195192a5954d603c8077233d54ce0cc91ed0c8618c40bb82b121ee2b1c3748974aa632f9c5db8231161154be5e98ba904622be28f6d5210f86148429394f320421b4c8f68ba32a5b16ac2d285150c2d45c62889170aa5719440dd89432a530cec3a455278a46149423f83a4974b2e942958bc6aa4b08c45805523879247daa90c5211576148ca8fc55f1581400e801900ea2574aec1924fdf8a46149c8f3912a945b28b47ef51ffa3fe2e22a8ec231161946be2d885a5235d540629385252a01546e2d2863102f21abaa8cc20d1f01543e290852300f201dc2c155078bc246e2a82c5230a4a54623e1c5a50da218c435785210a460d143e15501a3c63eaaa7ed1ed174553e65eb8b93171e0d545c6448d8c6e19042868513091953ce290852725fd48be5d1922f171953b65db852b185953ae2d885210b4a14941e494e1882a0e2a91bc0fd246d531e5f98bd906b62e52a5dd257079e1132a56c3d1233d526e4f7855f13e5411e0ca9451208d51fe1e784430969515e2e7924c8f8727645608ac50f862aeaa17c02903ca0e8aa10c24b04aa213a786c29f05f509fe13f8f0ca8273b3c691841d1d914f2e33b845927b9) (ReplayFast.packedGroup 6 0x54924cec1dd17ea53cc5d79249204a2df24c2c0bd018a032c4fc492f8b060e4c2c18c29113607745fa8137005e3e6c0218bc7125e01fc7c0492f805e160c614889b03ba2fd409b8f9b008a3c34613489b87560eec1d78a1d1855160e0ee8bf5026e042401786430c62160c4ce8b7d01d6226c14282b1021a53cc3868bdb125e2c9401f80c31f360d6c5cb80e30a2a06940a88143130924be0ee81090c8618c444d82b129e62f6c5fa85210a4e03641ad8b970a2a069403d81c6913707745fa892f11362e5a497c1dd17ea24bc5728baf17b654945ed81dd17ea05e45704ae58a42149c0e54ae186aa30124f9c28b03962eba4cecae116022b945d789f313392b9629085270396077432181090c620abc4f9c9f315c92b864f9816b172d27ce0ee8bf511370d6c5ed86f78c2a096a2c1c5210a4607c4102820118622f6c30983d10b05077644d89f3172e1bdc29085231e4630c40ee8c2b185a13dc50dcaad0abe2aaa0eec6f703ba2d840a2922683bb07743849142913713cc5708bdb13e62e5c066813514361bdc01785231e46143c6188c2b040643a4a648f490dea2d8423280e7028a226c09249f395c22f6c4f9816d02d630141198b0095cb05b45cb4ae195ca1bda4f9c9f316021bdc5708bdb15cb08540728adb8c2a098a4f9cb7d13e62b9250dc043143641bc5e349f396462f6c5de89f301d60774384810d050a0a3456d8bae977b1bdc01a8139025a30ac5b083cf1fb608445d78179045e3012591c6f7006a03ac0ee8709042a2c8c0868139025a30ac5b083cf1fb52c8e293852125fe2ebc14689f295cb2e5c5be89ffa25e2b9237bc6f717b627fc5cb835915c2301458085b10b4a103c0b980d316fa2b960c58b2493ff1bdc5ed81dd0e1216c42d28ae1160205ac5be951b185a103c7d592cd13fe3f8a570c5210a4e08c488f8bae8def2b845808ae5172e53cc37b8bae95cb2c8c5928c1d15ca062c5b0936516f92b865918b2515c205cc5be817903162e5a570c5270a424bfc5d781dd0e1230141468bbd011a2df4075810d026a2b825dec5b10b4a103c9b6498b81d6262a5d4d53318592c8e06b9368944305149aa4a1f8a42149c0e346f78dee267611a8c048def2c040ee83930dfa05b45be8c2d2a6649921c9c99d185107760ee820b1f0107761c98b01006a2f1c0ee8b61025a1bdc0178043143e1bbc08486410c862b945ed80cd01862e5c5928047011605ac90a4a1f8a4614941d58a1f2a7230c41d983a3184d26161d586370c8618f42918631130a30aa1c9cbc703ba2d8409686f7008600bc31b86430c7a148c3188a21072601f40a9814f18562e5c06386ef130b0ec48fe8984944301e405e86ef143e03640718bbc943f14842918a2087272f1c0ee8b61025a1bdc021802f07262f6c5918c2e872707745728b6083bb077450f8bda83bb077405e80c9018627e20eecbc703ea30740ee8bc7008600bc290852317521bbc1d58392975316cc09c8c2b247e0d2c3cb82fc94430a9c9084a1f828a4d540eec1dd11370b1c60e4715890e0ea237bc1f503f22f6c44d8c308727287c1538c3083bb0adc5e380430e561c5401786370c8618f4291863116c204b4074811b08ca2b945ed81f5185e1bdc5918079017a288480986ef164a309c11e839303b92c8e5d48b23177b2c940c68b968def04b4074811b08ca18dc321863d0a4618c403e8153202630ac37b8c26944318dc321863d0a4618c403c80bd01b2404c51086ee97532c8c5cb818920462df2591c1a50a0e142c6158c2907765232572cae51db62c92572c18d15c32e5c617814f01c2499a50dc04300822f1c1658b60925f226c50d8c310d0224bc6154a2198520ebc6134a1f875643a41d98a1daa4e309a50dc89b18621a044ffc513185527e659290ef160127ce0bc8c04933b032c580899d018a2c924cec5b10b4a103c069498b826a04324c2d013184d226606080cd1635216642c818903162c42246c6011eda420a120cb4106b62cfa051c48d0a42090450d898b144226142ad88990652403c40a8ff3263206dc3288523143a028c32186311136541c8608a1f133a0ac40bb952a93172614120848d1132156c2918a1d0a42286c331917713fd226e3088ae49133123412088991136169431886af144223fc4fc832f069e30024c2c48d0a46090450e85211436157c24682410a42286c61289851442262c4f98bb9037627fe1a2899c93e7148429381cb06820d324c5c0a317fa1234120889b0c8618c460d89f306aa54741564985891a09042908a1b0b8e19444c28329201e20547f993190a5a06dc4c5848d0a42286c05186430c6247bc404899c93170ddc24685b10b4a05ec6268b0d082e10044ff4985891a090444c889b18360cbc47f89f892a7148c293820903d524be0a88fc6925b2b845c7485996aa063c5894093806e149c292809301ee00aa120c24110b224b419f8521130a028c29381cb125e250a496c241125a262c29089850ca24f4c4a9492d90b20d14051892d17e62164246903895cb543c9a2492d891a4d0a440c5230a4e08340f5485990b230040518bf111022b94496900911fd24b624680a3125a2fc4440887f11fd24b63218bf10a4618c44964ae5891a0d3a440c04900962f0a42cc0a30a422164572801900ce35044408115050d2b9642c89f3866e21fc19688ff1361)) (q (ReplayFast.packedGroup 6 0x1144c28b2681af1c2c0a085b10a42169429288cd01ae05bca7049ff806200b457948cd831602aa3b7c1f11f023ff2385c0ab151e44040a085b10a42169429389ff243e1054a4291f70ede01ac03f81c715b200fc0c58b01119a1c2c59b48cd94fa190c31882b10b4a05044ff948500763dc407385b1082a02ac54792bb02e61abc54691db11992c06143817324012b665998b2d0d022c72547c0cf24652a3629185270dde3ff48f38bd6919b2c3c5a48b45169610744664a7d805e00c459d4435886a0502497cc49247230ea382c6cd09e102ae0a084350155184e28a85618c2a1b6206bcb81170e1a045ba40ab81ae02ac0a08ad90a1a2cc206bc0ab028214842928b1324f2548c5d18561171207fc018804700762e6c1de861325fa2e7406b8b8d245e034438292d516aa03d47b8808b15c51c16068878d173e4bf45ce85210a4a13d48ec843681af2e6c06b80cb15e21c0e0458fa681af1584a8c80d70c26024c38190ef15e11c0e5c5804316de2e8c5cd83bd171207fc01885210a4a021c38186ef0dfa4a1c1c54703a5fa2e7409f8133171e2d547a5829f046a2e4a309cba317360ef459c912f15e2032c3098703026e04e45c794d317391c0e2b08b892a322e2c0218ba303fe00c429085250dde1bf48128b6f23b24992309d12f15c615865d18561171e4bf43408b9c8ac31484293911e8abb086479c44df89ea490a21ad12f21c902ae0a0852301563d1421a91f7079224bc2868ad9028110d62918f451732107430940ab8282148405584350ede2e6221ac1412a460504290852524f229f426f85b10c8216cc32185210a46261461d8b490e0627fc1f5816b02f2546c2678c09064a157421a94fb151d15765468335146910d601783bd018a00fc2ae8561086a04b409c8b63186a30e4283870489bf14843b78c328157050426f86132a4602ac53ec1750e0502aea15952318860ecc1c78c1f1696148c29380ab23ce484c2918a7c8157310c01f80ab17c248641018b0125fa30f409c8afd0dea2d9407392a096034bf45fb8c430d0230f257ec12d29912b960a181a48b0b148429185848c27548c5cd45858c263da226fc4df173e137c2c2814095c331142348b688b0b10942c2870295b3453c8fb45858b66190c29085270c6205aca8d817902ea0c946098b4f2242148429381cb15b22eda26fc38f084a0ebc062803f0282169426f85850e0605ac0ba8b3713fe521438591f695b30a34466c9a1066a271a385c03b0a42149c292806b00fe0f341e5802b038e2e1c5c080e716e204e40ff86f48e0716c429085a50a4a53822c2cb6f0b0a031421285b10a421694292841515e20e1c04283fd01420f2c3818b9d0ed613d421945858076169429385250c6207740b986af0b0a23648f18ba1172a18dc32086c509da13c428284928b0b07745aa816f1672031429385250b0a478c38584d709aa450c9f084328b0b1484291806b00d2012c468858523d91c2e0b98b93119a4aeca8644df8b6219040ab84cf09be1c2c26a8a768e17137c27a84f30b6210942d289ff082a2a0432085b102ae133c055951b0e1527fe2908525071527e636284ec8e1721645ce8ba10e0b11ec27544df8a4214948ec8157075e03142d986430b4a18c4219878b0e0a1c2c19483250d5e0cec26f815b14711c2e062808908661e2c37e80a1031e1e343858157084a16cc32192fd13f20c945c98c1715fa2d7c6008c0f06a2036c0a181a5259a139c1648b4493f316c429085a50a4a53840bc8b9d259a05ec59c49f38b8e19447c349858a421dba497cc41083a30e2440c14321a1077602480fd15c105060ee81410a0a30ba0eec1dd0282142461741dd985624bc5cb8c2d028213cc0ee8b470a46149461485170776033c4c28b7d012605bc5928b012a664a54381876b086610744408c270e2a2d824c2c92f172e27fc0a0892f172e30a40678c2b077604f461684f303ba2d1c5809533010e028444086ff16c21e741648465094924be0a0850d185d05060ee8b47125e03d40a0898513f2287401b8c2d2a0227ca50ec6370c820124026849293f32614617847b125f2d844978c2d03ba2d1c2d8864102d2133c1d2c5b10b4a18c41d249f3806e16947b88115235e101c7f1499da2262afa4c2c1dd168e0b245b089851f5605a4497498583ba2d1c61685b10b4a18c44c28b97074b05d40bb83a4930b07745a382c911022d82497c881172d0e9620b83a49137011c854488183ba2d1c0c4818d16fa024c59247078a42148c56c45838c1e15fa1d2c6af1fc5024e02380928727148c292932c83bb0e4c0ee8bf5040207f45ed94f3175d0e4e2c181dd17ea04dc44d8b6101d21c1c086839307491c1e0ee8bf50a42149c14289f2874b03a40208c2903ba2fd409b802f0a461494383870d0e263e6c1d59211075e309c1d2846502360adc15c8881178d226e2c18c2903ba2fd409b802f0092226c497870d130a2674592803f0dde1bf450e8baf051649240868b7d01ce27e4570c5270a4a00d46974a1d8b0630a44c2802f113607745fa8137133a2c9401f86ef0dfa24bc38680490a4e149401c8ae5050a043407380eb00562df404689f996022ea494a499d925e1c3402481dd17ea04dc2908527133a2ebc01c923716fa03ac086828503952676497870d133a2f6c02481dd17ea49245be9237006a) (ReplayFast.packedGroup 6 0xe4e0c78b7e8513149c02b852125fe02ac04f8a19072616141448b3b240e4a6c5a8428981560ddc2908289187630245d887c3242d0a26074846905111a8615a85c990b22dba245c5270a424bfc05583770c620ad4321816b02e62ce45c48b1317260acc209c28d018a27445cd85852255046602b80bd0c82190c2019023020d0166320863100ae027c15a86430b4a01645c68b9d1672030c06880e916262e6c44c840314322e64083815f08d205cc357828880b3015c2d886410c8605aca8d84cf020e100c02c8119165a11a4245411988ca03140618be117ca0e4c2348bdc80b30164209848b018a030c5f08a190231122e58d8b27151e4862209c64100ae027c02c8637071e124c08c80c3161e03a459680d10511100e01a85270a4a226a144c05500b202ac290914d152a3fa454d8a9109a6172432686a10efe100a08ccbe5167e2f9c0748fe9153613545484057851203242458a7d14320e4c02b8bdd16b22f9423480ab06ee16c42d2841715b22f9a02bca7d091628641c98413056a02f405583770a42148c2c2811900ae0adc4a98f2116aa2e745d191ed173211a456494f323fd015ea8c811914fa16142458a190726104c15a805500b2015c05e80ab125a3c845ce8b8b23da2e641b38469073a1c643bd8009248924b608c8413056a02f47908b54823329f42c2848b08260ad408c8a0d125a2e3a506cfdf12a616143188a1907261694a798a0d0c2605dc357492d973a1a045d141199fbe254c49681191f8d286631b86411432124a08ccfdf12a6161403e814923fa53cc1c98a0d0232190c290863116da2cd45ab8b5b14d6456a08cc11917a20ae45fe411982322a5a506c6430c620ac42908523141628344c88a8d23dd29f620982890192032c15a80bd0c8618c45cd8b6517c254645e58f2117ee3f7c15c81a502922d2ca7982b117660a2c4c8448b89160a2406582b5173605442098a7c891702f42099153091529ae05583770a562e948f582b916ad122e1e784130512032415a80bd171a1854226441385120ad4209848b0a22140c5d0448b81960ad42898b9a88270a2406582b50c6e19042098493092222642868b9a88270a2406482b50156122c2098aed14d62ba45aa850b16d62b645b44a6b8156148c5ce8be50a161614a8c8b6b188a2f342008a6a95db02ac1bb8aeb8b62169420b4ae989e6032415a805500b202ac28a8b8d17321614a8c836708d247b41ce877515b71e64252441389160a2406580ab06ee16c42d2841316ca30cc61e8469015630fc56cc40114b5122e291852507510a26576828916160ad457880bd0a162c140628ae92046122c5774a8f872628661e191fc85130a2458185230a4a0ea41448b0315da0ad457880ab06ee18dc2d886430b4a18c42458aef02da105c58486af1fc6057c0b190ac891702f40c780b915d10a2650c80ab06ce2bb415a8af100aa2c2c5478b0501a22bdca8c8af505122b64279850716122c1c1fb846909150a265758aed0c8618c40a794f315f23f7c57982b105160a2256cc2b514fa2bc2547cb0b056a2bc45478ae91432015456c83eb15da2bac074914d01552b662858aed071e18dc32092c323ba0f445838493161a11a454b4a8f96160ad457880bd018a030c5828af70a1606942c28b0d029e054457c8681160d286657682b515e228642348b0b160e141c15a8af1029229f605e81a4943302ac1b38a19160a2c2c15a8af10292015405e80ab16124afc8058b0694330ad457880bd02924a3458542b5856a031c0608ae91fe2483a15ac2b5151e02f487742b5818229f450c82b50b0a02f456c821515b528660608a7d11322c9c05582b50b0a2ccc293852125fe2c542958035017a148c1e78b2316222bfc58b8545123a3f4c7ef8b1d05722862591c0c114fa494c59841a7834e015c394872703b60ba491e4aff8096254c7e98fde951b02ac1bb87c30a8a2e9253ec08b1f4e0ad244cc5230a4a4aca2c2c3d10b090e661b38398856b226489782b4919b07c410181ff1199160e29085230b050726290852703e207ec0e48bb6943f183c22649ff964e11e45984141875e3e6a055c14125fa02aa4c2c5210a4e2eec97f8ffc919b148429381c7174d1c2e62481ff17691bbe94f86ee8e0b03ac37a443584323e72055c1410a42149493c81412a4602aa15ac0cd018e2bda06bc4691e9102ae055814123f244044c28a1f151a2a3c59280d7165a2c54385813d006207fc030876b16562614290852523ee01e41e0838b07d610dc21985fb04c62c8a06bc0ab028200ec29085a50a4e149406b813d243e04bc5b380f5009200aca42838a81af2c940558199086a145c0a08985143e2a3454780d7220200ec31b8641119a0ad47fe81ff0406012c8378ba72a0247dc16580790782098c2498704856b05044c28a1f13fe00fc05581990a2e1bbc37e818d14fa2dec5a986c5056a0b1c85c834e94fb29f40ee936515fe307c94c8c2294fb05044c28a1f0c8618c45b28b6925322bb40b9816f056648148fb49ff806229f44ff816f16e12c960558a8d01ae2ccc4668b87031a2db49b28c24964717f458d841d17b910d606b82e5015647e421a4b01808a010c5e44ae195c230da546c1410b6214842d28525071644bc20a44358a42148c9748aad1556193482b40d7886a035a4c2c07f23ed035e06b8ad88e17))) (q (q (ReplayFast.packedGroup 6 0xe401d800f032a14fc2ad915d0ba62b2410e824b09160cec2e780110d1a22ac44e85e7151a46e43f3861b0dca1ccc64491930d4d005601c803b001e45742e9824b09160cec2e78015006a4f4c3518891103209cc3b291f50e3500d6325848a802b00e401d800f032a14fc2ad824b09160cec2f38a8d23721f9c30f94aa80232864007c06f00da003c01c807107ea018c05b803504c200dc2ad801110a624c446b88c315de093c0398922802300d445a80370ab62bbc1fa8011109e15a4424401180c600442f3865315d9004601b855b15de01b403883f504c2003c05b80630022004c00a803911a6247ca108073837602cc66d403787ea23c401b806300de23dc7aa840c806f0fd4031806f10a6213c41b8653054100d6463803507ea213c2f2806300de214c32992b8806b018c1fa806f006a10a4498833d1dfe20643b282f128420d7201ac06d07ea01c412e807307d6112400780b700c600d401b882f046220f462a40378ba2087403683f500e209742f983d700e60fac224806300de00dc01c8be31a7238745ef828f051a0bfc9b587e7102a180c3518930907b00dc01a80130072315c63a8c7d051608f463b482f87ea01b403983eb0892003c05b8039016633722d9ccfd047a38b2031c3f510ea20bc127806d00e20984031887f001e02dc2d9885f01661b1467c45b3905e003c03680b707ea21d4127807104c233cc059885e87eb01bc2d9887b0c9620bc41e88151ea2087412583f4907b16cc0378fbb10f516ce2d987f580c623f22e4c67906923fd22d9c48b0d9a238c41e865320b1122e03788f68623018c42b855b0abe4e2c426406f8b6601c418880730b921b242c4806d04c2122ca10885900de0c143fa8a0c90b300d401c8e1f190608d472445b3868a0c443648343114220f443193fb11e10fce32a90ba8623018c2e489270b660fcc0dd83108b67018c2e4892710ae0d141a1887f048a22ba1f9c06310ae092c7fd80391c320cdc188c48b10fd016602c8d1680c72bc403183f315e60c421f9c06307e62bc441e943515ea21d2031caf10b9220f403193210b662234a1a8af510e116ce41e932115e217240318f1327f621642d9887095eb0d0424543118cc20fcc41e8037006a22ac43a82690efe50ec194881f1e020c440ab818495e3018c1f98931107a093c330806307e624c441e85f1264250d4a1d892310f6208c0ca87b1151b00e401d93f70a7e16f4991489587fa395242ec1951e1d1dfe134912487e720f4031824b15e21984a1d88270eca0fcc43d848b065227ac3f6877f11290fce57885c907e62bcc43843f3907a1984a1d88231ea22bc4125821d07e60ca424583f5a12a217a1f9c83d0cc250ec41185190b963bd42ea821d0496209c3b2873715e23fec01b803506c208e40cc818707aa00d401d841710ba0fd41f98a8c90bb0d1442e4af3868a122a578d43510792bbe01c803b27592bb601a803b27aa1042031c0630b82178c325866128592ba6330905291d31b94841406391e223a42e6806315d2218c41e833d0cc2512a407c4991dd9018e47483eb101e018c008800f002a4d4a574c65310c523a65748195116a2b24407c8e90ca220f419d824b101e400c45082e504ea1c6a574c8631dfe203477290bd10792b7e4068f151dca442256cc2551faa3c62564c0390076176c2a04a959faa1ae2547c5e30c012a3601d8e5694fb178c7ba4a6b80822bf23bfc2e50efd286619f848a941b21c42b4887493ff010481449eb85d60d723d2c7a50f99254e0c78d648917122c98746a984da0cbc32586a8925b36a486e8d58915b04ec69d489b8cee4442446c8a90b9222b242cc88d0b9222523e1c69d0db11dfe139871a8d4319fc0ca82731579172632b94b48b670d14245c19504e65142209c04b0092191431c82e288074a5420e8fe08727082490543258e1e492202ccebf083a3af202bc2b50156190432185210a4e18c402b805916aa05d40b58179166a041c5af84031622030c1928b5916da4bfc5ab8f250e310c9602c80c501862d942c28b5885132f9c0618b2e82333c4c4d1405980ae0ad405e805902ea04645cd80c521de2c4a08cc2b500ae01640ba811902de2dbc42c85270a424bfc055837702ea1614895864302de16cc0bd83251726169431886af0a465464201889923da044452189eb06662b7a08cc05700b20ad40ba817b0a42149c5c680c31626100c08881cb2a5e2e2202cc057056a01640b5817302322e34061912f1625046615a8b93167202ac1bb86430a42149c31892ff02322e2415984131625016602b82b50c82190c08384030b921904321810700b2015c01a8055017a16c429085270c6205e4a8d84cf0512031406183930a220f3c24592ff0b0a2bfc79286a1031e2e0a350c0ab06ee148c4ce8fe307d646bc7b8804d167a013405580e9229a2194604828d1761122e0c78b728513190c2d98179064a19042d884cf0156546c20180550a42149c5878b2f01d20a2497f8b1b243214447f183eb229a27fa144c40302f22c84a8d86430c623c943bf405980ae16cc32185210a4e18c402c92ff0232122c35081792a363c941928289161e2c843bfcb15051a268c19a89d68513190c02b80590232122c35081790c8216c426786310a4e148497f8f252a3602ac06283930b0a0a246248b4d176a303c38cc52b242d) (ReplayFast.packedGroup 6 0x3c7ee4a19801e3b72506c00f1dbd24c60078f76924f003c7b8458f801e163a491c00f1e5d00ae007802a8103003c04040d78266035a44ac923112a39741fc8e56912b100444a492398fe31f41fb8c7a923f0fe46304915922a243446c8471125523f600788ff114123de34b946291e30cfc156463f8c8218e431f863328d523ae0d592ff2156174c98048e3801e0f3c7e148d7881649422cfc5f50b3d050602281408ddf053c37748c784ea411a462c1491f8d230e3468f7e8cb7009432d45a18c9a1682460c667292522fe348908680df134c03745eb8a4e4f3a238c5eb08e1206e326881a916b06547934011825a00421ccc3ad073122be19d9456913713a444d43818bae0e02455c195280922a60ca9074914306547eb489f832a45b244ec19523010ab60ca82ac8567065415942af832a0aba32ec1950cb9224627493ca911b065489f4883832a40d239cc64d0e7120260ca880890ff0654792429184d20a4243dc64d22e521c62e992ea8c4b193c31248638b8a465a429d3b31c9d2126326930a9037198498445b58b6216d2407c03324a9043600783d3042e3f72008c0e9021900061fc87670dfe0284000800700211e0e1b692788e5f06547a146bb859640ba0a0c0cf028113be17182db02024c92031c19f00c50c060c58cb88577237c26a88fa83bf240415d88530602077a1ffc04d008e0124655841d1ab9077e0ef88b886030f8c958816502ae0c0447d88eb1036228a1c3c0e9025a45320efc8e7119217bc15d868f009a012c00e804700d60fac21383d7070e1aec4078d311a3e34646748b291a2a1e0c3c384ef07fe0d9c1d682ff104611940d490a3217a3e141ce872f03bd203e2138049101e21240cf8d5e901f109c35d83eb00ce01940c6883d101e10040d28e02907b019400b80a8901f019c03281a518d91aee02380490d751fd66378e0d07f23812180c853003a01ac1f185dd21cd0aee15d83010fea2184a34880e8feb0c0447382bb10a6218c3fa8865107a13e443d806700ca13bc438483d8fea239c033806510fe13bc41e81a51c1d21fe15d88530602218c432887b88b222e4784887b02ae0ccc3a8487b9e12059445147f590c6239c18082bb10a6011c02487f509de1aec432842d009a194c43d88c128f622fc7c2909d103d21ee22c80470092176c9f38f0902e605ac19e8d0690c7239c15d80470092136421386bb9b3234740338065009a21ea180c2bb0d76173447384d90602019c032804d008e012443184271b32347443dc1a51c11218e44f833515be1a9a35dc8c911ce0c0415d885300ce019443d845911723c240ab8f3511450c06473885310c61aec458830110eb019c03288748d7709d447382bb0a42214c026804909b2173435d887f09de232c7648d9f0cd611a4782487f832a2af432f864b21611aee15d88e709b2214c3fa830189de1164a2942bb8a42239c429804705760654a0388d9060209d443188c5084e0f5c42a80b31a3e1aec277865f1579218e42983e302ca4ac2180c8e70576501c290885311b2019c032804d008e06940cf88351ac613bc350834e8577239c429804d00920aec46c886124560c0424d88cb08b2124c31d867f110a5154789889e860319841808ee5101f42f441d43018ffa3bb215dc8e71f1620843d1874d0cc2214c033804d009201a4431887d0c9e21fc22c880f092619fc33d8897060224ac17492fb04ce1a1c15d85451cfe13d4740487f80ce0134023806b09de2434259849b1d8d218e473885300ce0194431887b89de21d63fa883d10e3069441a48639f1620843d18067009a01240358459096a124c33f88710ab6218c43248718cae006c00e806900d6409c0e292dc90c74bec443485f838a3d5a42cc34123c910ae09e813b0d0d02be1eb842b015e107a42bcc5d07fa363a429c4ed1087210c473484f809a01240c6884d9b2e10746cd484980ce01940d2483d808e012441e484380ce01940d288c9008e01243fa8835107b13e441bcd1f031a366a41ac04d008e20ce7078cd9083a382a417c4f51c1d1fd6026804728251fbe82e91cb234241347e783c3078a10440b585168f770b3c32342b1832a0ac238dc47b21091bbe87c81a48ca3065416382fc8a7f03547904489828a490489c8121024e122489d45079f8a1fba27ec00f24c5122e01686ee87eb0d9c1d6837c862308443238297227e14d42c482a70bea4bb2150c36724b90a3e0a69428851b141c25a425d818e4992122c5bf0cca126c8cc40738cca126c8d440718f461d3433382e925f60aec2ad937880df10c43e68f8d0f7613f2036cabb048a25d2031c32d1df500ee13382e907e500e60ca8279056500de2188429146500d61ac8cfb047a38aa00acde7199e10746f24013801e01247f5401180660fe41da903c801f005400780351091003e2458651002a003c41980710026079c008883506223d8c3ff92f2801f122c0088015106a0cbc3fa800f04e61c6c17280351092403c40c876506be00dc366819f108500de2458011002a20d4197800f04e61c6c17280351092508480140358916004400a8835065e003c01c803b22ba16f42e99421043e00d200ac0150496122c19d8011001e00dc454900305ca1c6c13982eb110500de10e824b09160cec2e78035a49a003c40688191e2a1d94184835d04ca0b9438d4015802a)) (q (ReplayFast.packedGroup 6 0x7dc71a4cd39b7e342c0c78d848f6b033c94883f70f6a1382238ca5d14a6296c2388a629967056c8254c5199a631440c581891965335e652817e996335cc6db818f19ed2e3e6af8cd5031e36b2180ccb1171e0c0466b4cdb831a3412665c5dd082930be2fd928304be143c289910f00fe32f41318ccb029a02041e982c9185e05c4811876726ce383c2fe8e16985f0b242fd8263017230ba665c25f00fe443c65e8ccb028e02041e586cb0a26143c941924f0246049c863801f0202336c054818116f622741a34cdb9996493c12f851302fd332e65e8ccb2046097c65e85fb00fe098c2899283199b09543b34c0998123492665c25f0a264a0c2fd817f225e32f403f8263199649cc5c9cb931789332e12f8513250617ec8978cbd00fe098c2878c2e811b023405441b1869608a413e81b0813b0f9404e4b7b8b4a16c420742ab855e2dec15541078c8619040834cc995fa0aba663c0f52901330e19789a299730f2c9a8407f80fe32e2660c277056132f603c8075096132e603d84b099632e3c6a84cab88be319a5fac14717e930be6178bc490a7214c73a4ca5a25e24b264dd31106951a2e87c889d26bd1a262b4856314d9186634486190d15025e04b80ba992f39441ad8dfe8c4f13543134c898692436262bcdb518ae33d2643d3fd0c05320e52a82551ca531fe6fc8e4b06b639c2382c1350e0931f60228043007e339a63ac02118e92b5e0cf8ad698f717ec4f2842d292d31de729835b1cf131b62fd85230afe48ba003c401000d319e0118e84985f254c6178c6d0bfa319a3b3c7671bc131d6012816698df16a498f4107820e249a636cc091995319e6e481891b353146661818d1a9930a60668c50972730a45c94c638dfe314262ac1891b8930a61ad92f88ecf31546ba46ff81a230a2003c76718c600cc37986ff08024964003903c98c71bfc8b141af835e072c293864686ff00c429583b906fd318602582090101316e6d9818f1add314e6298c5b031e318a62ec02f241922b65d488ac94ab295456b4c2f985e1b145c94bc7876a0df2496c92d178d315e0c78d70986330c466680bf18cd06fe0df82b098ab063467c4c059a6a30146534b9392a62e4a628d107220633d256bc56315ad29562b48a54987330e472d8e60987313ec27b8e5c980330046524c31818e03046294c2f925a2e4a303c1a103460202302c6070b161812615d3c70bf230ac015448d8b82192c2464c2d89aa1ef2615c08f259205fa614c0c319a9309e2c393c70101308e02683c10101307e1a286d8983b06346a74c178186032462840d78082035a604c18d1b4130160c68d28980306346934bfd831a36325fbc5270b4a190c85582b097eb03f40924bf3890e04a25f8c67904e60b6a5a5c08706ce2d2a5f1c6c50da51eee3dd812097bf0b4c0904bdd9bd637841aa8df497b7065414d864697b32f645ed820303ea38ca5edcbd91c4e07e47214bd983ee08141008e2897af02145a54bcb85c202a2176c4830c7d0af617682bd02661a1a5e4c3d927052f1e6a58da9031a3302496c92d0316062465847bb88ee1eea4a9cbc512a6062465d4bc59b62254c66c4bc3826e1bd2000c3b500012b6617590008f570bac56c46278b9e087434683dd0be6189c3db87ab102a3d3430e90a68c4f189c30d91ba866b0cd410f85cf263a0c225dec15b1f1a3c5483e8eea97770654291867d22fd13f60a780e309f92ebe348843107b2180c3f38f7d29460bfa5d4c139027a04fc6954a1f87a2287a5d3c5371e6d2e7689d91c0972f1e8ca6d4b95832a41b24a9c18b12a52e4e65e8da5031a351a5c7c11719ae06240c68cc69717380c2008c6c949f14dc8c742d98092012c16c4a27809608340404a2388ee0b7a0d7c1af039500de01b90c9149d00de01b8a27085a288a036c9d900da29225c4cd53031a332234fc5910c3a1a7c25c4b818cc2536a5bec16514320c9a5bdc277038d2dd622c88f696e7452486a4b71817602e4010807703cd2dbe134832b06112c761f38b1c8f7b14043de86a6897f055c25f4b678c9a1e3c3d1852f0d0a2d8e0db82e505592d8669e828b1c452d7e2e184310c0d12fe2e28691043a179c12686030fce3df425f82fe87df178c10f8255065a1ad439891290fca0fba5adc07d20ed2d6679b8f1f0ae614e25abc5e90bc642925aac36d071103ee26780fb02292d4e01680c91f352d3680384ae969749a41fc915892af095412589569693012c0d58b0e968f09cc1564b45805e04d406686e2967f20948694731843e178c12a873126752cf61ec901f09ae46f259dd3ff0c3e420a461c5f31185081e10393ba8af3044c15841e383c615e4a1c454d8a9a3c7a59bc6912989029620580a507052cd601680331936321c3408c96965b52c428b48fd867e23f2595c0f926912ca68478fad212103be077810a801f003c91b4b27801e4aea47fc00f11fd2c9600795009647003ca3f4b21801e3dea58ec00f26351bb600786ec84ff003c13f4b1b801e508a1c1c00f07052c5e007931289a3003c2684b15801e3b82589c00f27712c460079380961f003c98a4443801e110a583c00f1fb52c0e0078fc895ff003c9694afd801e4b1257cc00f20d52bde00791c895eb003c8f14af3801e3c5a578c00f237d2bbe0078f7895db003c8574adf801e43d2564c00f20212a360078e249467) (ReplayFast.packedGroup 6 0xc0462883f7171d2ff66898bfd1c0136f66f68d7f031236f20d7c1af185d370e79883a29a6f19848c886869a6734dc71e828b1c3533761028cdc9847370c7524adf891e013456f48e18c5e18cc248457585e237521e0c04d24d60f041b48c231e8a0e241c1857503824a4a23ec8e111ca377a23ac47d08e92ea62fe8436915b22b45d48d329bcb3a3c73486811d2934ce6f48137027634ca4c0c5630ad226026efc3bb1e9131ee12a93c093cb31ec4f24dd585d626426c1cea508d2360a4c9c2eb132531ee2798c7b2169373e33082f104d2467488a4dcd80d2019c18282d88f4b10c43d2450188621402643cf9f1dce50ea280cc870a01371610f8693273d370e74f84fb1be93706a848ee28a93158c2a44dbf85e20bac4ca4db7843a2cda59ec157167936d62f6909e997b32f428b42398b8a093410e82389b6340dc9d74dada316180c04f83d52979369e3678ac486170f741854d2b84e60ac2520c24f0b8634723d7c1f503ad119e325846686171ebc520830a88cf09b423386ea8ce73c549ed87da88cf19cc7b184670e962302038c26700e115262a487b91a550b9e17392f69b4b4694171430f84d2193c349830e9b47173c3514d4d8ac61232185c30b0d712d865b08e6a97bb35345ee4281844a0a040da4c9399263a8262acc551bfd35366a68e6b06b6391a5e1c20101862f0a6d0c1951a7a51aa662caf1099d2d6e5ad916e820b04146624d9f893629d26cdcd9709b252926cbc49b14b5362624d8a3a9a1f343c6c4818f1b85363e51284d9148d363624d89ca9b0b4f446fd4d759152319c6644d0d9b82361c0c78d0c8afb15f42bd80809a9335246fd4d73879241526b8c3c926a135be2d385ad0c2d35b60718f209ad734446e2818f1b1535066a08e649ac30f345134d5d84e60aba6aac3b1077e3ab26a9ce731bf60d6c7264d4d86b20d5c7204d4b8c2a160262acd4d18aa352a6a8c5a90b5e185a6a7cda31b9e4b646aa4c7598ea37b26a6c1891b1535266e0818b1a19351e6888d8b031a37fa6a0ce6309ee378269ccdd51c0d30e661c8ddf1bb613d46ee4cbf9a7232fc27a84f71bf134f60ca917e9a77126c4b3408f8b76023ca8b4d39997e3abc27c8dfa9a6b19346404d318c9e320265fceb51d6213ec6fe4c818cc24644342482f905e320262dcc5b197d307e60f8ea69a5f37fc75b84f71d71348e1ab92310d0d345e2e085e32245342e1968a4699f7173c8914cbf9d4637cc27d8e9c9903320470a4ca580fa52ca62dcc5b09ee13e474d4c8386a23292640cecf09f63b4a63ad35706aa3762417cc75105e384263ac4f709f23b32225c44b1ded1e9e1ee87a7287931b63d684c098b737c427a8dee983f37d427b8ea49763182c60f4b859e262b121bfc0ab06fe203c5d84b31970a2e840c58b30969b0bac5a641bf84ee06fa582c0ab08020fdc5824c2b8cc209a4a4c8eec984b367c9e68dcc983f18342dd4bcb81be2f2a5f5cd49197e06346d34bc587a60f3c30b4b93819a031c6404b8b81560ee41d68c3a931f0bac178898e971317a4a8847bd87b23bca353c5cd09b2109c3de469f8d4e1a7c35243e187c21052595d3931b8906be0d785fb15c716047d984b487c30f849cb4ad79c2a367c0c68d229123316c67947bb86ce0eb41ce46ad8eea0e7231ec95317122f12268d46709a116d60a39226835f495c2da85fb0a4614842bf9153035e52ec6368ad7184906be2da86410a4218dc2fd8c1f0c6218f40d7902d24ae454c36b85230afe1b149ee86ad02e62b8c56b94fc8d5b495c05583770bf61ab41e7844f096a46bc0a3814d020d1ab629185fb0a4215fc5f545b58bf616d434c84590dae22448c684e91e822c3c68b81650bd60d2a2dad0810bf61b5c3dd86770d2e307c6858d170db22cac1a186ad171605cc8a38c7518ce16d4a058c2b082a1b049c2903f19f6320c7594b8b8bf61b643568c1f0dae1a5c68b8b2b02fe34bc897892d028e4b8c5c547bb8bf61b5c33b8697183e1b143618d170db240b459583430d5a502c0bf87bb225e2e4a3ddc6770d2e051c3dd4d2fa4ae1a5ca6886c1016a24b2685c5fb29751eee89d87ba81972c947f1400181960002277c64509dd100e1d784029a1334246fa41ed83da342a456c1351159254e0ab89529a5717146c043ef8b860fba150c3ad054119be33793349a5307cc898465b867e196a644c67919111bfe06686fe86eb0f841ba4d2782863f1a590c8911641003e023800e9a3b179c9c74b15867e2c5268cc6571ac1154633d85508917031c245403586b600d2201c0cb08052c0e2dc8b0299e333c46b642bb8576239a1e2c3c50745345e35586d89943365c6d085451ad5326664c8ecf19420fe47604d15992e39da5f5cc4117d617f46274c9f9ece3dac5474b8b9d664f5c72847f597161fd23e5c7cb07fa100473d4c999a2a32641fb8c9e9a2b0ff42008ebe98d7475c82882da971731ac5c540c1819e030468f4c65845e08cc6324d0ba03207bc683c2770559073615581cc99f70f4c8e8857e9813302470b4c939d2e0fe46494c31849e1d9a60bcc17186133de7ff824298d70ff41fb8c6a85370a6c109914099cf2bf4159475b8eb61c42662c4c326650dc61b88462996f0db42314c63859224b260bc0cd182d30a61a38180983b30a46314b8f971e32dc0c58c1c996f33140c48cb699bb))))) (q (q (q (q (ReplayFast.packedGroup 6 0x32c7a4880f08ca1f8c61d40cb8a42149c0f881b9038e2ee2049c523155a198c2908aab0b4a101c8bb89ce801702ac1bb800b0b062dea005c583000a02ac8f88a5f00160fc404980ca801700148f88a5f0a4614840558525173e311461f82b5027a0fb4049800b24ee0f1c7cc84652a6e0a9c5e78bd308f9024e2918aad14be14842bf85a50c621abc364834301463bcc51f400b815600145cf83f9161218dc320800b1526124c0ee8b83031644bc597400b800a2ac4055852115560fe4584864d15c207747d58fd1153d001631b8641000a002c1068503012508366d2804d0092287446e9229125d035e50e8da5009a012c0248523189a2f3c61b8ae11211002e00284f30c6e1904005850501274f74887400b81560ddc5bd8da5009a2e2c0248057009600cc50e88dd15c2002c1fb8985187a30cc06b8b64801701340248da5143a2374150892e800b148429180050d9e15fc00585091929002e00286cf0016141470a400b81560ddc5bd80050d96028c29185210d9e15fc34e84f31c1a2ad45d18c49188604f41fb88b70f6a2994530864d05e63aea002c00b0a1e0012005c0050a4614941e28005001614145d0400f8a4614843448a6f0abe29c2005c093001e02ac00583f71881002e2d285ab0016024c055837716f6313c55a86170a42148c10694f317665464295921314d908360558377001e002c0498c4f0b4a16ac55a86171be617ec15a921109e600cc10c878d29e61dbc0cd86f281271414002400b800a14145d09505000a0f4c8cf820d03e201ec29185210afe54f436680a30a0a0a9c0078b011c02190431b84b1092e53e4055837716f618dc32085210a46002c0bd8f4b160a23f45338a6114c62894331864b0b962e22005cb8d015600cc5a0824100c21bd4382877300161cd41bc81dd1609003e002850518950016238800f000a14242c1843b11324ad40498c4f152e0b245b540938156313c54b82a116d6100404981dd1615024e0bf912f1661001600784710d9a028c055837716f6145c0028f0d00fa0f1c1ac8751071e02ac1bb8b7b01260a8458283f702de2dfc70b818916c9024e055837716f6148c0498c4286b3145c78683c700f202ac1bb8b7b06fe1c541ac875197462e6c1fb82a08e2b148c292871486ff408c84c435981560ddc5bd805105420fdc87f42a18a42148c901405196da063459940058a2e02ac1bb8b7b001e11c436685fb09e616ac29085a506fe001430b94f300a22e8c5cd91ff07ee2982028c2b509e611c42fd86cd001e145c1bf80050b4a16ac30b8ddf0c6e19045eb8f4b29e623f4a8c8ffd059211941a8819b00a2308210cc3f7086d00166ef80ab0a42148c9108b8d05422e342ad8ddf0146086409e8bd7059211940028be084332f941ac835b181e08645fc437f81560ddc5bd800f0a42148c4f9837f17462e6c1fb920286ff02ac1bb89f30b4a16ac2388617001e2dec59285170d9a028c27982b517ae3864232837f02ae2c9c07e81dd267e2c141948a670ea228921bfcdf31baa377c055837716f600cc2918527213253cc8f38985174a3d241bf83f7187927ce6ef800f08e217ec27980ab0a42148c9108b8d13e60a865cc8b9b05420fdc37c878b086d27ce291852124422e342ad800f1baa02ac1bb8b7b08e2145c6ef86cd014613cc70c8465000a2f8461e8be507ee0d645338a6113e6298a5f0c0ab006612947a487990eea380c1b392bf073a2f840fa8f729c332c942784e0381560ddc5bd85231866024e87983f714c5003e00785091895003e5cf80ab06ee2dec28b800f1e1a01e403e8e0301262da470bc0f52545380e5cf8e1920462cbc0c68b6901fa4a8a007c517173e311409e80ab056a11c436680330b56169461b800f17ae428415b8e03189a185ca799519176e4d2c5e74e038a42148c9108be706b62fec10c92091c06304a5ebcb250c6e190424984f0801f02ac61b8367187e0ddc5bd8c45076e13cc5a78e171c32003c0ee8b2f17ae2c2270ccb9f170642640c58b2e9c2f311405583b716d22b840748fe89c2b148c290857f192b2ad462744718a4614842bf8ab529d6148c290857f1c1a2ad4055837716f6145c62183f714ce29945928c950146139c2384093831206345c18093165d383629185210afe2ad462647bd8146148c51f8a5f153e1ef4556421984324412704c6430a42149c70681ca956b14842918ab51c1138366f782ae9c131484291908c974b02ac0198c49166600fc7a44051815600cc1bb8f4900862e940284bd1842a44125d2cba517a12eb62908bad13a1381e6098bfb06aa2f9a60dc32d134d1c6605586430a42149c97f817510fe2edc38c8b4e975b02ac5d6852b183538166098be71c0708bc5db4e0181560eb41da8c3296732ce48a68b989bfb067c5574b41826a04ec5a04df3aa322c025e9c1f703ea2f4a6f8cc4d09ee3122243c487024d37be05583770b4a149c10890aa971b0ad45cd80d11719379e19d9116800b02ac0228005186e30cc95f8c349bbf02ac1da83b71879375690f922c889f01ac032844e96b306540258b5915fa0ab2484c5451211245e48b855f123136960358069233d330680c8cc103cd355e33c8f3a9a2717dc2eb905f012d333ea8b8cc10451025e04b85ba98a3417c4964beb97d63144667818f1aad31460c58189195d2e3e6d282dc8603) (ReplayFast.packedGroup 6 0x4a4093801f00ea02da1bbcc51064d0d66011802907ce163a15ec0fd208246b409142b5a2ae1f52153cdb10cc60a22150ca0f170a2912144c5e10a8d0a1e97c8c090d0209068398e10843316b41f48aff0aa50836330868483d72cac6ff41dd85e2264a0e5c3bd175107261958dce8373134c3d2417b82ae35aa0a9ccc51f25041e26a844a8197191426840ab8d96369a051c32b1855024e2f38f5881170cb439840578c7213ba028c4051ae1003e0ca8b148017199c15e40078b862eba002c00700d6019c00284b500150016002851300170834003c00501560ddc2d885a50c62002c007800702a2014404580570d5e546c0b6841724ae424c25a81b90dda2c8c1d58c43161a30ec5a58b8680af001400381510016489c02b408b800e003c005800501560ddc2d2863101162dec02b86af2a361b5c58281af14c9022e002800702a2002c9134057964a003c00580ab06ee2dec7f14051800a001c0a8800b25c5001e007800b000a02ac1bb85b10a4216942938631164a015c02880930116028c35784070686546c36486150396105c0dc87bd18922ee45f68b0d076e128c06481fb000d028e02b8051001e2c94005800501560ddc2d885210b4a148c2928fe3133a0fac575816b1b86028c1538a1a814702ac6248b51170e30ec09c924a8117003c00580ab06ee2dec0dc808a8127002c00280ab06ee16c42d28ab50116024ca8d841716b5024e00586d88117015c0288c49001e2c9400580ab06ee2dec6218fe309ea024a02bcb25001e002c00280ab06ee0e92028c5230a4215fc0078005033202ac1bb85b10b4a18c402886af080e0d0ca8d86c90652160c20b8b05014626d46e78a2480a3003c592800b000a02ac1bb86430a42149c7f18b7b15d64084a9c817910fe0a1c4e789d709aa2732007c00b00a2003c00281510b56169425a8fc71789003e6238c4d0e0e00140a880ab06ee148425a83cf16f630fc00792250862109c5454051800a02ac1bb805716f62bac0ba81790116014202bc00b000a015c0bb8175118a54c49048e0680af002c0658c4d015631141db8b4f1c1a0a8402b8b0907f230fc30a8be7119a03245358b69000a050c005916e80af3134002817900ae382470240d7828645ba065c0050a42148c065817702ea304c584922104662f9a065c55b188a02ac29085a50a462d3c09c80cb1612160c9108c3f17ce0fe40008a61039207ec2038fed14cd032e00281790a4614849108e072a6a3c84002408b8b0a52b41098e0480a33134055837715d62dec1f58c45000a16c42d285230a4a2d3c70681391b8630dc30a82410512022c93a400b80a2032c06b800b000a054c15040d78ab600140d086430a42148c293817502f22ad4a9692ff10fe3e8c14389d30abe2742065c05100162c9400280ab01ae05ec586840103ba032c08341dd8016148453085a50d9e101c5328625136905ee02880ab01ae0014a8d8175020e0fdc621850b189d035e028800b164a001429085230afe1b3c06b817b03ba032e0bb816911fe032a0eec0510a4614842bf86cf01ae041c0bdc00502a714545824107801618dc32086430a42148c5318a6114ce198c3268749136a202447e82e5144a3c6c34240d780a2002c0028b250a4614842bf86cf015605ac0bc88ff01960fdc28a80050a1a3102065ca2514ce2974197815b16f1015e00281790e32304a028c0050a1a312a005c00501560ddc28a8b7a800b02ac1bb85210a46149c0058069009601346d2800523da2e8c48e81c723fd00160058da500ce01a4035800501560ddc29085a50a46149c028891700ae13dc85584b51b4a013402580ab0a42148c5da8bcd0a56247202bc00b000a035c02b8465095901460058da50092011c02840579b4a01345c5804900ae012c01e80ab00662da45e78c37189a04bc0fc83670a8a1ab4371400b800a02ac1bb800b01962dec1e7921b019602ac1bb91af00162dec1e78aeb07d600142d285270c6205ec84984b50ab642ac0a9814717ee041c59381730d5e0a1c6f38bac82f702ac84984b51daa051c5a88b6d070e313c23c8c3a8197032c002817b0373148429181dd143505ee065800b000a495c8498ed5174605ec3d48c4282f702ac1fb84f914bd032e5cf82b50016001405585210a46097c92b909308ca3b546268a1b0196020437683cf186e30fc625804506ce53445b4812f02f601140558c4d077200cc1bb842707f20e6458487750dc6080c0ff898517ce23ac5db417b815631345cf82b506ee169429390ab01560ee4019837729da2edc1bd81ff2075032e0558ed5189a0ee401985230a4e04ac0a68153028e2d3c5fd8b6901d208144ff82b7057207ac5e7400b837202ac1bb821915d60fac00285230a42032c50d91f10016169429385250c622ad421c83a306b21abc20391af02f6072c4938dd501ce0dfc15a84f7186a1c2c407437f967202aa1acc1b9000a148c29080cb14362c944ce82a78abe3f6455c424181562ad4407861504062f9a10cc0050a4614840658a1b0372077615084d3164a2a842af8aa28373032c00580ab000a148c2908a1b23e22e7c6228899186e0d9c022813d056a0ee40198377156a18545f3820300c21dcc1be94ed1bde47a2065c00b000a02ac01985210b4a148c6268ba318920ad46f883b7027a2aac4728b25153e024c5588fe309ae)) (q (ReplayFast.packedGroup 6 0x37ac6be81891b7525ae67c841d1cbd24be2b9938a924f092c4bb491d81be02a248bd395134524267a8823e91d30cbc9c6835d0c3e23a43af43a9809a0d641d448ff93ae1b3456182f1148e4bbc4b945078bee11f220fc0b329ca141c20f47bf8f7e3c4220fc5e507ae10a420f43938bde02cc1c948fd98c60602397c72f078d23de85081848a03170c28048eb8bde33ea280c5e7049e1402473c4d502b6239a3abc3dd0ead239e78e8fb1101a1fe2472cf97103e1b9492646b58bc6171412a821f0d6a0cb404587e51b591d5e197815b1f6220343fc90830eae187463648cda0ce3c0c7c548c5833e2d32454c64f066e418a450c19f18e922760c0818501b60692431cdd919e6062c6d947a5833e0cdca714707843a1c1a21cd07121c219dc21c44818f4a120484241ff8bc607fc7ba478381fa41c22a3c5370f06151a092c0f5024a4b7c43142b983ee0ae44ff4899829a0b2485080f51e963cf423b852490ff04f498240bf817e00b47f3929890c711dc14c43d187a2289a380c701253121366808e87083a3a0a320c6411d1120264268cba8fc73a1c6468d0108063a0a3edc19f046d1f2627d8e888f87031c05f8cd8849b08741268d1c81bb03748d147bd9a8631646a28403194d1ed65f186c528851ea6292827314451e9621c8f5e8edf139c1d047559ba233840c68d668ea30e442b290f28e931984198906529b51d0e1e78a2c8e6b0cf41f94731809236aa38cc7f3115d1c562fb91c4864733dc9ff423789de2acc11b8a3f0e1625ac9748323153e4d04555851929ea29e2385cab1067625ac1258237147e22bc40c876513d6282413d870b12d6092c10e8237147e4ba419f86ec8e172ac419d896b049622bc40c87652756273a277c4ef15620cec4b5824b043a17c411b8a3f25d242f43a18a951046273c172873704ea0cfc9e482ac89df434c4118737046e28fc4738b1b153e25ac2f892e9043a13bc5558519166e36bc52f9395139d13be11b9341147d0e4e20f878729ed08de1c98a09046e4dfc55741ff87de07fa1c9c393046e1b5a239c473185d0e4e277823723f608dc5578715139e13bc12a832d082e19e413986d9068a39142c092411f8e0b8c6bf8ded0726336a277c96b046e2abc38a89cf049e13bc558834504b60cb472344ef8f8608de38a89cf032a4ba4398869d0e322acc34b864b046e0cbc35184ef101a19e478a873512d6088ca7893db0e16055c54f88ab0a421d245f191cb14be1f6c53c474982ae35fc6de8d57031e14fc68247358e620cbc38c8ab30c964ba4351880d1e2a1c544e784ef04e619e40ca8493153e43144b5423786521cc427787310c9625ac194873125d21a8c40a880d10321cdc7a88f150eca092c7d0823706b913be974924d10321d944068f1510261d34844423785ca1c544e782730e322acc33c83290d2e1cc40ca92e9043e08dc3ec870b036e2a7c15884ef022614840c582df039e08fc4b547198e624ba4197924d0e322032398cab10e2a180c4e7471584d24ba438a8ab122d2203478a8a728e2b1cc4195826915661c5440f8f0127fe25aa398c6c9155e4fec4b547199dca1c567c58a788e170cbc7d792e90d451c1e2e282550c871cdc3d88642891717846a640a38146122c9a0895526422982245c0a314b629942ea866b172a1b3c52f86b710421e8c77789b48147289424580a28c07175420340a381461b3c53240a3814612761a294448917289452d866b1ece208c40f88270e6e1ec47808765091622dc0ff448b94b619ac22acf6710461ec453e41ff8bc61714196821f01160954833886306ba180c1b081fd077a04ec24540a3936a296c335832b04d246743ae94310f461d1c45b80a30c9e0bc4a6d81c90f92127c24e862d06ba0a4c06681ff08aa1bd22d8c12901fe16c2382c32d0e0913e632586e8875f178c12a85c5043e1ad489687e526f613e430142479e021b9459d4097a0be025a0cbc3dd0be602cc862822302b64b9c38e87550eae1d640668f510f0e1c7c22b82472166422c0cb81f5075e04bc4ff4705833e4dea376c8190eca205439b823716c60d72371c45317791ab612a897f12ae109c12589628d43321463c835b18d11a2e4dc83ef13dd1a261758a0e8c8f193c1788d368c87218c0db8d18881310242af8569130d10264c08982880b102420283ec8c8311a4741463798aa41140f542db8c6a0b6a318c339198516ee0ca91d28b6342848d982ae8b5711449df45a5867e22a22c7d1bb14a5161619f819504ea11e457684511679160e12a897a888328948c289fa87473f548ef41e39b063a6208fc459088219fc8d684910746047c0f14005800a344a04bc005012d15fe00293f288eb001423a42d5800a0b522a3c00517b514ae0028da08a4f00145d84525800a34f2047c005011d148e0028bca8a43001492f450b800a1a2a281c005173913be0028b74891300142444311800a0c42268c00511ed12b600286a084ff001413f4493800a2af2242c005259111f60028f2c88f300144504471800a451a14bc005052d0b0600282c08533001414c444b800a121221cc0052275105e002889c87f3001487142e1800a0b8205ac005016903e600280f887e300147a343ed800a16ea1e3c0050c8d078e0f18442878b35243e28d84874b17f41b1439986ce0e721c3c00521850dfe2e9911c86f7) (ReplayFast.packedGroup 6 0x4633c8349002900361a690d280130024006869d00221b4a00ac27b1ab50046006800900b200440338065034a13a402386bd0d8a1a5c024806b002a12cc16c892d02ca32fc48288a708ce222a008c059001a002436286bd00210056033806906060c1420985248023019c03281a50096006400b8047009201a449681670022096418b831d26c20b8c18188a10096011c422803518e9004600b801900ce01940d28047009224b40b38069216e0c146e680150022265c9f8401580d2019c1828047009236fc9f8401180ce01940d2804700921354a07400d8012016400686d31236019c03286c5034a067c02680471ac62362006c009001a1b240ef400d801223cc915806900ca098c12a823700ce01940d28c3880130e94277800d017e006c034800905ca0bac47d86cf068a501c44981c7168d003646c86cf11a90026083805902ee3e1441087a320560a141d284ef095e209c3b288230fa62094334850d09e600443ef87890fd61a1430c8391072a187430f8009027a12943d0879b0e4e1c2491e810f09e604f4252877d0a8600f40ce8f4903ea07440068015008e0124034806b1a0633c43088586801b06340c580b101e6003200ac04700d201ac00a85870d9e23ea00acca90546337a004c067009a011c034801503520c0c09982b7094a1e843cc87290e26046c96c800903261ebc1b14011820e0164286806700d215540088302835301240d440118ab6041c02c81771f0a209c3b2850d0a0a011c0eb80110dfe4ec20ebc04d009601240cd8d39026606a61ff8d5e802305dc15b84f300b214142868107074a13bc25785670aca15542ad82851f0a209c3b288230f0e17a4026804b007a011c02486f30de23e6c3c687290e1a1c5c0d4801103ae063469c94df06c6328c1518c65045e05bc6a741d783ae108421183d7086d075e0ca804b008e01ac2a28397072a338c6748b1919da33ac95f8437058233941f590548353012c0238049035215146b4841d195906a63e985e90d1e146c02680470092152c6c98cb51b2a10dc20d80b307f6075c0d487b68aab01340258047009200543aa85550a8a35e2257c82d0d9e20aa05fc4ef074a016408381771f0a20843d186690a1a019c026804700d212bc46c887d060a0bc4a6d80bf002a1556026804b008e01243aa818d0a8a33fa257c543003601a4367887905e240ac257892089df041c0bb8f8510461ec42b18a7c895f176432b933c874b041c0bb8f85069b207c15cc6e5115d05de02c810702ee0ae448085430d96139427389330ac6245215cc10702ee23cc32585e10ac646e20bbc6cd1201041e08381770d9a2404367804d009623444c285770ab62364442864b095e43ac9794177820e23449e388db02ee006400b801b003a234c330804d0096477c41087a3057223642ee939510c2536c2ad85692736155c46788850c5e4794194911c8573477c41187b1003601a446c88b10b860ae42ad8569119e501c42f42b99b0220ea0bbd3c71f1d041e47680590a1a1414026804b278e05dc2ad81070d9e26142fa85730ab218ec15c865f1202192c2f78f8b1902208440f82f105d61b94447885b201e171c1948b66857324d444b89250bde0bac69a410780b2143403280690a0a4f1c368817700d616241318067280e0c149a0810706a20b62083c34d18fe041c17882eb10b5041e0268047020d05de9e3806700ca0134025804700d24e6c2ab85550aee0c0c130862f0b461b443578343069a31fc6a98d6318ee1a04083ce6f083a33f205fc067009a011c0248069050a0bc41828d7b1af21074657405980b24f1c4768047009a016442188c900ce019403486cd00d6309c025803d020e0e943808d1b1c6e3b0c0fc81771d8e04cc0c6818f106a371c0b59413017e32720bbc047009a016442188c900ce019403486cd00d6309c1d287011a36144c4278e0a820f01340258049194101660bb88c900b223ec15c86831202041c277468385722324341887512091a0e3de82b982ee016447d88c907ba0134025804700921fe446e87310932144c48088290c9619847c58809106a208440f80c1025e06243d18f7d0d0e1a0c260855b08ae4b5c47687510e020ae471b47f980b2232402680470092202448083dd009a011c024901708a6207c7be84c112a6063c28992ae80b305dc47d8067009a012403580590e62240446f8459096a125c9da867f11463c4c44340599192013400e804700d6240446f88dd202e504c40f8f010dca1fe41c288b900b20f5c1fb8393107d1fe68e5815702ca1fe445147bd80ce01ac25a87308e03012c023854519de107471c43a5809a011c7658d25083a3b420bbc84300ca01a436786cb02ee144c13183a50e0209544794701809a011c214c96b1cb10e96032806904c6011c0248ccd11a905de279851703320134024848f008e05dc485890f1196198486988091042209c3d18765074a459c68f8907031e47940b68dc8874b10a452d939510d60bc41d294da82ef23cc0cc817711b61c04194834529be0bc44304701809a01248f281e31092233a0bbc065009a011c024806900d6504c763880908d23b0c214817723ca162476585fd04c239620bbc04d1d86011c68d813302f205dc3de8c9d01d21c024c2c04d009617d49724981808e01244968be30c7925fe2f294a092f7060ca43818692ef))) (q (q (ReplayFast.packedGroup 6 0xe5e1e18465074a2aa41cb89690d9a192c9e243c38c96281c17592f112d10ebe19c90cf201a3bc21cbc465072e0e94554439792d2192c552939d147a25a41a48aa5049e29dc059839720be096c679439784f60d2433c824f075e0c9c8418801102a073c48442a78b82192ca4783970f9e1f4415386e50fd2420c1aa935c852309a4195934d05210ebe194832f25ea28f21cac3951dfd0e96548839f869a3e5a1cac80d1dca3e2c53b43938e9e25a21c8c2eb29dd0e26325908281932e4c6f080c918e10e0e1dd83bf1d8902d62d785a901b202d2114c14704510dce12f882e86b311447a643138686435a004c0090b09047e004811e860700241ac42fb801213f2174c0090af9054e004815285c30024a3a40cb8012032a16cc00926710aee0048cc8850f0024673427f8012181a133c00916f9029600480a484c7002421a42298012238a086c00902190786004855c83bf002458841d780122c720e8c00904fd07160048b128353002458d417780120e0a0b3c009162d003e004800e8237002458741158012110a083c009160504060048afc81f3002457c40f380122bda05fc00915e902c60048af281030024577406b80122bb2034c0091591019e0048a3280cb002450c405980122832026c0091261012e0048f388057002401540498012020200ec0090d9a007436286bd08f22bc4023c4eb007b002419f88c6803b00243668275032a17dc34b8715003a00f4023935f22ae3c840248ac9046e0164a13804d00950166849927a8097002438a8047003a11e402482750d2e065422e85f70bae2b241f689310d9a08dc9af80b51e4200f4025855926e606d423a8a1f0c220a7461187670482016427d883680b308cc638404b84ea065480c81e1009501262fb801d0d8e1a5c38a80470d9a00f4024404b867e43f2024c5d726be3c8405a804908f2065402584710f2d0136170882e80930c6c31e4047807a00742fb86c70d9a1a5c0238479032a175c04b85a501f2012c18d804906da044c637916f0c79012e2eb847d06e60fb2024c00904ea06541138225062600ac07c82ae808f002401e801d0bee11e438a86cd04ea06542eb86971592116c1f683e5008e167c1cf83890f2e0cfc2d2816f16b210443079372808f08dc2d28047284e123c03c807d078606944174047801209d40ca8ac9029a0a3c3cb816f0e86104201ec01d0bee1b1c23c87152142040495085a4806b1f24743401d8d7e42dc3668677046e097c00e86bf0bae16e420a882f02d6426a00ec0090d7e18e4366843f003a42dc2dc82270992426c0b681691e4235d200ec6cd0d7e19dc12f80179a5e08da00ac6c5125900462fb83ec801300440048509002a011c02480170c79006e48e817e8033177435a4011802a019c004916f008e012431e801100360054033800922de432c00886b100ce0064025811502fe50dc41e401ba892004200ac01d007a005400d803500970134004401b8036005401e80110d620024033806500d201ac2268305114605941a1916f09da18545ee4035806a228a00dc01d007a006c01ac1650575006e4518015807a00d4025815700b2419c7e0882700223e1400d8069038a1ac400480150c1e21cc7ab87451251016601e8009009601369ca84070c1a113a025c01102ae007401e8f3512360cb483383af1f8224cc4138f85125626147898896807b002402c803d0d9e01a4033804b060a1454024804725f20bc4432404b801201940359395089100f602c801d0012013401e80b1121900f6004804b007a10ec46e8011001210943988499119223cc330864b0bde1704a858d232549012e004804b0163143c398404b82ae0044481816500950136026816502ae2324008901710461ec40588009084a16441ee83d7117610ec48993f9108102c60089017103e3df40048425238e0e4c420404d80b2002402380490162351c8b8804c816300443588350809b01340248eab1b1611a475b404b914a3cd4486401d803a00240338065251a004435880470092012c0b28351281d012e00e804b00b31424004404ba196004200ec04700922b5c00bc00900ce019428a81a4802b0134025860f0aed004648080090022005c28a8509002a0194023804900d209844798c31107d005e01a80158d9a1b24004860b00ca005c00d806b002a111c114847c802b019c0328019002e06940b3898080231a5c0048067003601a40088059016209d419f80150d3a00d430686150c16183c18185bb21560cfc0338065034a002400e806b25120e1420293e503060aec18d8852802b0044004806500d611340338065034a4f1c02580690d92246c44b801506060bac0cf8dd0816300449e3800900ce01340258047009201a401a86150d920bec058892b112e21f400a88552662099c7138d671c5e193c5df86710b66114423586c50d7e4f7448640b1806a004405f819901e60044034806705f61b2402380491302059405882e927e103ce0cf888a817f002401a80110d924f1c21280f3016202fc19c888b1112173c61640f380ce01940b281a5130102fe05886530672173c6d188151ea202fc61689111b6a210205fc9191b6a2112058c86f10da2184313883080b3012402380090a2a142403486cd278e01ac2c3801100ce0c0c2878286807b135c45c403580120194035844c802b215449581d5112d) (ReplayFast.packedGroup 6 0xe563b0865722390cd61108335072a177435a8916872b08842ee86b5286a254219ad34104aa17745ca826584ca2744990893a84cb0cdc17883a2847f0ca4383422184f21014534819b14ce25540ce8a25264250d45308859136906762028334833709e40cd841b1369066e2028a6904ca28940e28279080a29a41d28955049e170434e85e30bf622cc1c986b9104620844138f510f0e1ec43c9876527f24adc1ca8a5b0cd6114c0cd8221033a13cc36a4221a12a42cc059842f0442491c11f419d84f210145348955049e0e4c2f186b910421e4c4138765072a296c33584530336208c3d892b70b824fe41de88b3116e104c0ce856f269d104e13c840514d225542f18fb88337066c2378362872b10145348265144a0e944fd833f04f2178c1c986b9103e3df413a81950cfe0fe4035845102ae0e52202c41d136a104c17284050d96299c325917d04f1107620286cb14ce09e420dc2f125ee2552209c4050d96299c32582790836104ca0d89fa882710143658a670c9609e41a4841288370654202834d04f230bc34b85fb083627ec33c8273082e355c1f882c90a061484158807529624b8428b84e508c625543e285a518ce093c431441b880a1b2c1d28a66880b10141a682371b2e09e461785fb083627ec20e82f1136a10848fd8955049e096c731442184e6065433c86971aae0b2428185210562354c03a92e0883b09e42fd834d185e08dc6cb8405033e37a494b94dd04aa38fa20dc2eb1d1247ec7394405869a08dc6cb8a5b04f230bc20289fb26be46cc790819f097510161a682371b2e09e42fd86d9185e067c12a8405032a0bdc20d94dd068a398c3da940c883738448fd8dfa880b3e943778ddc869b0d3411b84050d96299a202c2790c961014209ca25273a2552202c27914a617941a6823709ce255412783a513f647148ca85f90652353453143a584f20e7e325941a869b25541a680b314a50d3613c824f033e294c27985fb085a11141a68ddb21be33d21a6c5811f8e3b6c66a4279869a08dc0cf827912aa299436484f914cd0d36a89827984f22554534839f14c617b43348a67069a1aca1cfc95514d20e7ca1a89b4873f29a41328a2514ca0d0436794468723192c1c8427994ca09e44aa83a514d219841cf89b5287620843d194db0ab619842a88a52873f0e7c53483a5936a0e9453082f121b625521d2c5730ba624bc2ce91d726e90e7e52d80a3073e299a13cca6504f2299c1d286c914d10e9613c8a670baa09945ca8a2484f30e945128279066b09945344279874a28940ca83350cf621c4530869d0d9a1014322827904e609dc4fd86a91fc613a40b34405846e1a74268849308a20e4c7f1815b230e535a1d2c195066a19ec4388a610b8e192c34e827508f2124c2288393074a29a43668fe30b1d0e9633d819504ea124c1c9847908a201a4330879702ae1adc40f8f7d072b53fc260433594b60cd41cf8a68866b1b3411b864b033e1ba44aa4265872a298c132895514ce4e8c2e085c706690e561ca83a50abe158c19aca61066a2992132c32d224e19844aa877f287644944da882304ca0654051834529820e4c52988bf0b7a1aba1d2c3a5066a29842028a670b8e4e8c4aa44058f461984a6d89b5074a0cd453086b1060e110413985cb07ff0d145b343a58cc2115453243958cc2208435985ef14a50cd618386b1066a207c1ca83a514cd0e5618386b1065e28047c28a63072a21c43248195136a09a4330862c866b3c0437283ff066a299a1ffc603066226d21d2c3a51f0a298a1d2d46d072b19f4220439387862a9c3258393046e0f0c1d28aa687270e4c55283c3154e0e5451e896907f7192c9ce43938d9a2aa41e18aa70b9e0e4a191c3d7016617cc11186930496174486683230e7a18a417f43c387860d144e683fb072a28f403183e487f72aa41e18345139a0e5451e866105e21d1432787490522533455043c387862a9c1fd8aa907fe1b2455243ff87862a9c1ff85dd14ba09541ca8a3d043e0cb48f28aa126fe1ce43129329140e06dc4e6876323ea2d1a1ffc3c3154e479455086af032a18944e643fb87862a9c1ca8a3d07f62a941f7801914b90fee1e18aa723ca2a841ca8a3d0baa1abc3a2819513990f0e1ca8a3d07860fec3668aa911d629da1c9c395147a0cbc1c943fb954a0e5451e832f04aa345c554825b27110f0e3259410874b067c3748968848f0cbc1234395872a0e9417389cd12d21b24a1a8aa8874b0e541d28aa907860f96365823687872a944b4824f074a2aa417389cd05e2193c0cf83630ec61d843d18eef275e2a4455186770e810e9635882e7139a0e5417883a485cf0b9c50383c3155225a41ca824b05d63e241d288270d9e1d949bb8236878725a41738a07072a1b2410e8583154a4e5452e82eb0a922a8c36586750bf2290411b876326ed0b9e13a8195072a0b9c4b4824b07861b2433c92f5232a0d2420b8aa504b61b2c0348473295239321e1caa9072a25a417394470d9e2164552932115410e5655385cf12d20874173824b067622bc40c876513d6281c13d86ed06ba0bc44e642e785ce2aa41a1833f154e0e544e642e785ce08dc4b48343154e0e5e325905885cf0ca41a1833f154e27343668969154a0b9c5038349072e2a4436684e714ee2a9439085f3049e353455143a595522a949a0881b1541)) (q (ReplayFast.packedGroup 6 0x4c4601413397de04945e081f7056e147c28d81db0e561c8c0998b43026e2eac6ae8053181a1a045278c18826f147c28c828b037904ce0298c0d17de04945e081f70d023064573813318063d2c09ac3cd168e151c109853724fd04ce15b851f0a3604945e081db0e561be40298c0d0263147428c80a1876e0df202ec51d0a320df2029c14700a601745e082cb17de0284102847724e2306202ec05315ce07dc0f981f900ba2fbc5d58c190cfe11dc23f82c307a60c4202ec1f703f22fbc9398c1880a704bc02e8053249e060202ec05d025f11ec60a412d9fe22c7a02ec2b70a3e146c0928bc103b61cac38480531686220402e8b76824b0b4c5ff40f58412019a022c47f180e0114027805b07664a2a050cae703ee08140fe8bc118322eac16882d70e5d0176027913480b7147428d846508fe301c1d9839c80ab147428c837d178e0fd41d58c0b180e144423f914a80a72b9c44c404f8a3e146c02d804f172204d409d812f16862fbc5ae8053056e0b2c7a58bc1226603d2029c04f172204bc5ae8135168604ec5f7813d181a04ac5738124809f0174027878316ba04b40b48b42809f01740278bef026e04c45a190a116b9013e5bb804f168604b45ae8139181a01745738053032a1202029c05d05f9013e02e805500a6013c28f851d02ea304457d808721422d7409980f1181a1b6c37d92590142300c1fe828f0a22302a07ac51f0a320d8a02ec05500b6147c28d82b700ba303409c8133027e2d0c5ae8bef02d203d416582cd16ee2f040ed872b0dfa0a621b1c28505460d8a14ccae702ea304457d8087014249641f583fd1806302c6b9829880bb0adc029804f00b6147c28e851b00ba2d740968b4307ca2f040ed872b02d20f0a1f2c05d16ba04c45f782c517fd0f0e5bb80f10dba021c1d1c17515f50e560b48b7686c706f45d5405d856e014c027805b0a3e147428d8363163e017407380fd01ea2ddc5a18089026e1b745f7872b0596076c5e0405d856e017402d812b15ce147c28e851b2382106479e846508ee301c292839d0ef61ca40ed839486c7017402d812b15ce147428d80d52502470420c8f3d08ca11dc6038525073a1dec3948363072b2f041658bef1e9604dc5a143638a3e146c0ed82b7016e007c7af433d980234b219cc2d506950cd60368aba8513198c2e1856305121ee49cc433389ce3d0217fcf8b1e9e433216ec5e1233508b610f832d28bd08ae059824f0bca10b44bf87e50e761e047b0909483730ce4a6d90331de106463ae870480db14a425b806d032229244ec83330b8e09a432a8cb28323276425b8007158e0cf454183dd12ea0874461406f8dbe4872036cac700da001e0378341032a5104003411787f219fc22893c300d5001e003806f0786045c56286cb12e2096c1259395080a108473286c51e7d045e003806f0786198442c8ab70a32172c9ca822107b23bd44b8406f800e01bc08b8ac513aa50d44b841178d9e08dc037811712ea1e9449d411780de045c4ec82f121b64d0455d41178d9e06e42ea9435078608dc85e88270eca2cfc38f881f0be209ec1a186910cc21b9c125821d033e073c1b182e50d5e18bc32b82df13a2045c7a585190b96064417f815722f60e8c0c041b986861b3c11b806f0aea06e44ec893b132219842f886e7039e07544e9822b0c9210d496d93de8457425c64094a71b1906e63678237037225d44a48337118906e60dc9435142506e62ba85d5286a0cdc86d907b072a2aea037c0070d9201bc4ea82f1066e0d0c4b8825b049638ec87c8f211bfa375a037c6b10155003e9f68034800f0f0c037822b000e1b2c11b843f07b21084218800f0b5217643cb84bf12d9003e1f5819f0a0206e44b689670cee003a003c343045601bc365823707864d0412a85fb04b627444b6833705e2179c10e8e3b05fa001c16e422b80de08ac9a08abb13a250d44b6422b80de216455d833504aa477c41187b11f2229ea037c5bf045601bc1f2819506824b6c5348569045a52543c787e91b0225d2116c22b00de0f0c1f2834104ea065496d8a690a3211042b483d90d2208b491185e712e911062b482550b7e1ce40db82ad05ca0d743b187b122f24ca21f2c62513b101be1f284f30bf61b5c1e182550bf6096c03785e7043a110416e843f0686193417e85751c760cdc4c88569266d11062df85190d220f64995949e80df095427985690c4a24ec0ca834104ea10fc21083d900de2d7c4b387e70cee13440358f7d0b5510fe9ca840484570f0c32683350ad216fc28c85e323be208c7f987b1166e14bc1158a8e886b193c32689d0885f362430c441d89a61072210c4d3046d10767da87cc8837135434f4415858a2d1a209c19f0a010fc64ea8ab70e8a29121f0c273032a0b2429082cd055d00d601a8dea862719fc29242dd8d96088411b819f062617ec12a825b05ba3cac6ec42dd84b608dc33c93950bba1a5484086ef05ba0ca4355816d02f20f841f884130d8215fc44885030286120c2f5916f05b1104e76b8fcb22a10f860cf86c506c2472c3ae83931c823ec41d2c2f113450b7612d82370cf24e542ee92db23ca18d41d182dd0d8a3f2c7328e6309ea397a1d1cf4b028622740d2816b22de01e41f04313a72a17ec2ee834306920c4c36592f504aa096c11b85b907461bbc0b58c8901ae10521d1c19f1bb1) (ReplayFast.packedGroup 6 0x10c0198c0300062d74020851f0a3a146c0188bef00962e44071814902d235845bb8bc101e2021c3708d2880970114021403180860bec02e402f8086000c5ae818f025900b60198c03008600bc5a18031175600b457d8055181a037c20583c911ae446c0258c190d022fba02ac0df0792053446b80488087010c606803318063054044805516861414147405580aa3efa044d12f00aa2e44001809116b9017e0018b5d0082013c28f80f1005e14740378089163e020c93a40558066300c0218c0d02a20f2c1468c148087000c5ae80551722010c07480f1072a2d0a021c0551722028460583bb00062d74020851f0a3a01840218b7701622c7c06780f50f321b6c042805e819f13d460840b1981601545c88061008647345bb404380862d0c1dd84df1821010e60880a10776013c27a804315b50286017802d07462d0a02fc16b15f5015660583bb09f6017c5a1802f009e01543be80610949017e605800316ba06245bb8c1102de017c57d40618066300c0018b5d08ca11a48268c0680bf000c5ae818916ee063458f902517aa13ec06783bb0c4216542cd861b005a0ff402a835b0ed61cb421981cb00a6108c34287a30f09014e28e851b08d20e72019c053181a146428e8033014101760228b9080a7017460583cf00be2e440a8805280bf01740228c0a80bb147428c8033178d016e0c48b76808b000c5ae8189031a2ddc9688b1e806700cc0018b5d0ee21da439480451722016c1d5805f076e0ed41dc8c0d181630640308b4300ba0364048c18d163d01860018b5d0082147c28e80e90db606340419145163d01760018b5d0a3e146c0a681e1144e2fbc9478bc080b701145c88773006601560018b5d0082013c0c4818d16ee2c7c5ff902517aa0334030820103ea080c0fd8bef178230645d581ab058a410a029c511096901163b9871100062d740229143168501163b480330087000c5ae80410a3e14740ba816915f62ddc04380f10db5000e029805b00a6010c3c18b7701d6000c601804f0a36438423280450eee1eec603847f181a455409840458086000c60186f90262015460640439722014c021804500a642845a180031806013c1db805d0df21dcc3cd8711094a024423280b0808b014c8508b430006300c28d8045181a0edc02e8c150ed21dcc3ba871101224c0c5bb80e7092a2fcc2328399180d01160228c0b09e616d2022c05301a1000e02980e1181601140018b9101a313ec021c1331819000e0218b7700a642845a1800317aa2b9c0a190e120e2009c012801f021a3064068812117de0aec39292cf0e1a043a086c05321c211940a1800317aa0384605851d0a36146410183bd0bfa15c43eb8775182a0e742438c06808b014c85080e11816000c5ea851b0a3204340a190e120e201143bc87250242306410183bd0bfa15c2090c01f004a009c5a18ae701a22fbc15d8201026e4b3c5d5404580a60434838801f004a009c870814300862ddc8508b4315ce1c340228c1901a22fbc15d92cf021f49245d540d188ba418401c82970cf649f2022c70d00a60434870804316ee42845a1802f00062f540708c0b01a2080c02292cd181904360218b7700a642845a1800317aa2e44086870d13160d6c14282fd17dd043602981330eda014c5c880e11816000c5ea851d0a3630341dd810d180e0d6c1ce8bef08ca46ca086c0e1181630341dd804300a642840868465209904360978c0c8087014c8508b43005e000c5ea80e1181603440278783206248fc24a8b9117de303423284fb04020eec07a87a10f3e1c9c0a08f9b026e1a046038043175630645e081ab0a9d038602980e1181a04345c887831ebe42840139289030904360708c0d00a6066491f8f5f2142009c944817c81c30f240018bd5021a2e440708121028a043a090c0532142012479980df02f9043e1ad8bee81c307c403d8077021a2e441e4800317aa014c28f851d1e6604848508b77003e039c5a180e1005e2fbc131892318322f041df8043016e2d1458f80890db504361e4800317aa014c027851f0a3a050c583878301c607c45bb90712142007c0738b43005e03845f78263124630645e083bf008602dc58f80c30112202a070cb43003e146c28c86811832084c1e88bab17820a2c0ec823d00cf02dc58f405ba1422d0a001c003021a2fbc029805b198e2d0c0338c0d04522fd40f8820f16ee03845d54067800604345f7805300b6331c5a1806717561854340913d183102c624a8b7680cf07f409b870f2595016e001810d17de0f2402d80671819016e0728147045202c463081f1041e30645e0805b1755043610a812481eb013c252406780061a049638c18800704e45f7806701ea04342328b911816303427d83bb019e014c8508c0d009e2d0c01784a51fd21e6c3cf80030e123e6c177810e825f2ddc9218b42821b019c5c8810d163e04bc07e818b16ed04be0298128821b04343818afa821b014c66380670252027c94240f5828e0f2c09784b081c30c9409b406782722fbc02980e1181a0f2c086806701ea306466e820f17822eac842805b8062146c28c805b008a069c3bd40e181c2050c09c8bef027a012410b813a827b0f3409dc681183104e60298a2082671c6c60a405380a60b1c5ff4125879203940094053824a2f040298c0d056e147c28d8bef03ee076c39586f90266)))) (q (q (q (ReplayFast.packedGroup 6 0x426c0008013013a029619f8169019d027600980010a1a0272009c0010a1a004c863816d2329004e000850d0012004c027d07121c21e0c07f867729ce0c9a009c00105fa002428685130a2a1b3400990df0191004e8e6872102d605b48ea81ef0026013c7a2841100e1013e247803f109a2a147a98a028027004c247803f109a2572009c38f1e8a10444ad897112de0a24110400180120004366801304b63452000c6c10a121414027801300121b340528de309ce35dc868849500fa01ec03a812b0b02172405a84f319fa39d47388e731c7a0eec64283fd080600047378e6d06d21dba05ac49504f60b240b980c723aa519454680b518dd02960278013001202366f18db9031633f2027c0130012013c27387c51c26007a027c0091c26431c7f88517009e12a431b404fa10a315201fc6411af9007e6dc93631bc5004e00f90f90172007c04682fd04f600240528fef00260ddc0a2802d24b64e2a009c6cd1f4a139c284850505fa19e487c92050d2e1f541d38b8f234a12240a280130592192409181f102fe039c04f803f04aa218a01fcc1d0d9a1b2c4318c7d202a013c6a480d1093e00fc37a8d3e814b007c3668fa5001202342738599014a0106366804126c102d633c8697209a41242ce85310a6612141c3847106da00aa052c01f0012023427385990d9a3e9404cc25526c1023600f80090d9a3e9404682551ca102363668fa51ca201061258970803f007c709808d0082007c13a86cd0d96026447880fd205e027619f919481330cfc062408d8082007c00490b70d7a11e40ca869708e21394273850900121b343658099062e089482f825b005621741b682c918de0232020c01f04ea00240ca86cd0d961a5c12d80410e4217e433a86591e5217fc28484e709ca11c470990b701320c5c0bb837111564344046d361202a255c2c1901d009d01063668009003e081c04685090d7a139c709847900ae125485b81950d2e11c423c825b0b52026418b8225005601041b6816f054631bc05a87cb12ae4d82046d0b70b5216bc18b8225238a1b1c33b849500820a8c97c8033197a408a020c15d04ea16940c3935f056a084404690ab014a02f200fd09b00131b141a480c30012007c04e833f0081027617e809d214205fc8978dbb01b334040c58dea813b0bf44bb40418306060489790a10c79007e17280090d8a1b3412d801f067e2f7200fc3490ae9002686f851501860d2435f86c50d9a1b2c0208009003e09d419f84790f2e3ea48b28227022205d4015836d00e33264110401f84b60bf4720901512ae3a2c26b8583276a013c12a8c7b075e283a004c3490012007c0e28574803f0d241738dbe801301041a486bf0d9a1b2c00f901512ae192c7e8804f001215d200fc6cd00820d2400f80710d11007e366825b03460684289851506921afc362907121c2007c77e80a924d622541a64071869215d406186cd04b6145462b82e500821b2c2d281752922315c6298cb107fa066a020c1a10a26145406183490d7e1b1436686cb013a438485080411dfa065432880d9065205e42088f450aea0654324825b1c82405412a8a0f1b46204c0388c7a81bf1b946d140d9832a192412d8185013e15d4720901504aa03449b8897081a354a44b1409d869202740bc8175019e0bf42ba80c8819f09d47d440c99b7634040c78d7c813b0fac0d181a109e6458404e84110f2e0bf406780c9004a2b7c82687e281930bf406440cfa2c21e5c2ba40c386921b140b28161062a0c640ae80c30a2a05a4289816b0342068c8e687831f5215d4366825b05fa1b2c74580c904420e4c26b89d7202a4d62064c4f307d610443f1904d11c20f02061c6970d9a1b14361834902c20c6c18a80c30d96384c062c25b1a121d9c19d90148187021c91f85230a2d030606180c50181030e0628cd901861bdc6f040c5a25e31c43e18edb019103060608e0f018a3362063c32702e60c7a05ec1c70b7502d618d816910a502c617b82f90091028610f823a81230594032408985e22722043c7832142061a042c14b270d004634b801081071eb459f406f84f6099a033c2c106a501868d88d8680bf0f842d8405d8cfa413c236405b8ab249bc2a9405587ae1a4c11190910be61f72029c32d0645013e12a89268097093c47440458cfe1ea2021c64d1021010634b8438807f0ec41c140338b6e02d2018c03f178500be31782da80030ff40638001054a1e2c12b8436805b0b2c10586bb004a079a013c367075a0de2001c043004e2d0c0228b9100062bec0b5805f16ed000e0138b43008601145c880e300062d74074802d0082013c28f851d00de020c0428066804f009c0a687430085009e606802f15f6009c608402f80062d740ba816f00b62e42013c0430066300c04f802f1756009c1088030804f027c0178bab009600cc601800316ba2b9c28f851b17de009c3408c19226e14dc014836d06d20a6ca3b888d180e0f1c09a83b100a615343bd8bc10e524a3a013c0331806009c89b813a8097010c0198c0303e200c45f7820503ee30645d38bc08063052c8af80f724da060a017c0331806010c1e4802f03f607f45ea8bef01ca0b82017c03109ee2e440b4802f16ed00c6030804f006230641df868117de012c3cf84a4809700b40198c0300860f240018b5d0082013c7cd8b53017a0b845ea4031805a) (ReplayFast.packedGroup 6 0x2b4204ed3410bd2146c330809d0d6643cc7b9882310423fcc7a887a329b627b449f864d0b9640ac29681a91f7a3bd40e982f513c602b41ec880e813b150c2049435297102661788d308117022c8f283430116479412a85e323be208c04b823f043e2542045c5c50cc20264139808b0ad229f41ff87e88117026c04c81950b8a09542f186610d1e02748ef8c9f1046207c41385630e6e1ec478087651eca1094052808b065a087ca2d81ff013e0f5466588bc814b1cdc2e28a2914864b6c4a8867d0652093411c809f22a102761f791df10461ec4a6c8a34813706a4003409984aa099200cc9ab00321a2a04bc5c50652190a049c337183502367ea86b6810f1b4400086d880f712b402240518c8a09f408181668097021c47b4045811a138c00085150a1e469c22f804b20624ed41a780450aea39da022c08d0a2a143c77c8df709c6117c02580450c2a469c00093b5069e183c799812b00f6014481890a101361a642798465032a04041578cc1089605cc63e8bd9166a305c6a98d551e910236271808d0126145c91f8f408127138c3c18f40811b023404980010da206a41a74093811a1b349da834e811b02342718ef9234e117c04d81690126025c0b684e30b72169c15d8e93013243c4a3e831f1bcd0266253827e812f469c27181691df2169c9da811b02da06fc7498de70a2651f2049d07905fa08440b68286811b138c34c8ef90b4e16b404b8d468097138c22c9483091e4acc28b404589c646848d38783247e2cb479940418bde0c2a019c001158900c600086d1006202ac10f832d080e4e542de8279289e29fa018c0010da202ac330830713aa0cac32782f104d2467414883f10ffa06dca6594da804719fc24940099cd61b1473440018012000436686cb004627dc523839f1489008e36580090046284432586cd141e4e744a440238d9a1b2c279802326fe2b0a011c26d0cce0bac325832f08ce1bac7b1874b0ebe1ffc460800b057e0d741af92f3040603341df8f49031252bc47740138676342a004c0010d9600245238001001225443668a45049e19e4325833b2106122c40a87411485002636686cb00462b0c011800908ca0adc366832f002617344b888ef069a507c53f81970725004e366802312e2002400994f080470024365803107f61b2c004803100464fec4eb40238d96008c00480310d2e105c2568451072600cca0c8a8080670cbc2e0824700961cf43af87e705ca024ca6a93f9039e066421280450a2d00c601884ad12e60e4c3ab895a806324ec4b986530b8209a4195904b0027055c0ad83330725002600086cd0d9600c40048013006624ec47f87f3081900ce009803307f6275a019c7e11f82206420688fe802713cc00988ff153200cca0089d4806700cc2e686650c960cbc0cc8041061a1d4c7e087470f46206421586a513aa09a4178858d0526114c077875b09b50106325815713aa0bc49608109185100ce85f89d48027262438c893e801300243668033082e11440188023008225c454c819d00260e4c8e581570b9e53c2020c32f0b9a3bc440689710ce629fa009c15b065e1b8c406924d0b26004a004c0090067105c228803100461b2c0198a9b12e6093c1118a81283242541c9873f083e077c3e8819d291e1fbc98b8abe806730bc19785c10066091c12785e70ebe1f9c98640338cf2259c4ad8757054e0e4c4b781df08be17e40f2805a806300044a886cd0d96010436586cd0002008c4a880311956384c52286790d2e065420b8471148e28bc51d846301660a9c0ef8d1114860794361805a8063000401189510d9a00cc0184041948e29149d489a28067472c1108a45083e28ba018c6cb0d9a00040118951148e29141c98a2f0b822914127825b17d253d2011c0010d9a1b2c28686c509ce008c0188a47148a192c51780330b820ca435188151ea243344a8403189ca139c0ab8041148e29141c98a2f147618c401883888083041420b4031901a0f747c691c68047139427386c50a1a1424282867900021b343658697004601040198347032a00c4164829f1e7500c60bf912f1a9224b429084890b02023463f886307760d6c6d48d2d19a2056401840418cf21a5c0ab81050a4a0e4c54d910d13ae2a04332832b061e0f74a74402389ca008c0ad839280674df447e40238046518440640238c960cbc6d140138b221d62004c6cb0d9a2b0a000c0130012000417285c9039e322436686cb00461c8428285090a1a139c12d87c5059230742d288ad23ae00cc0208d5305e631fc1dd8681009e02644e28877127e3174956409980de12343fd894080df179c2f28938809f0b94194835718e901061728d3280670bc463d4023802600041728c890046139c00485c90592169403781cf05e226fc4e583930cde274a011c013218e46540b686cd0012096c64b800080271b2c36680090002004c019804118aa1b0427386bd125a0ddc05d825b16e209d4011805b0d12263c17580a5049e3d6a020ce130d9a002412d80130066026402040338026000400486cd00663ccc24a807b00ea139c1308c968067000401986bd05da11e42ba403380020024019832704ea15d2019c01300121a5c2d786c70c5e120428b803303d5004e004850d009e00242868001013a004a052ca0f129e2534153894a813b02942ba4013a1be35aa000c0090026)) (q (ReplayFast.packedGroup 6 0x14400c832d272a087c019869507262a741109235062611445e4405180ba001c05289d8803300cc05a4007804e0144019800714760e4c00c82370d92018c54c40518066001c1c98019046e01b40289395069a1b24210895108262912036c6c9065a00cc1c98019046e018c0198393003208dc0378a7f272a0d141a684450842109c74e405d80660e4c02e91b700d901be05289d480db00cc003805080c70cb40314027814a009a029c32d2749009e01382210156126c20e806e804f02ac0379395004e4d0402991e50652268c031cfb10321014e9ca805313b24e5436489d4804f4e544e883eb015601bc0318665093601cc122887b0ffa1e4488583ad06ce01b41cd87770df2009a036c64d265d018e9ca80ab00a601bc03685cb08a6146424d864d0d924e5434889c507ba16844f88063103a24fa031c49b0cca1e544028dc108d9014e01983930156014c03184650106028c9a0865725b60ca480d8050810701bc22980831f9901be019839280c7501c029c05300bb006424e405381920294055809b00a6126c3358063212e00cc4d389e313be265410f80930d6e208440f87930f463c0477180430612156c4f0862b00b9018e30f864d1356087c35b8f032811014e05580a5013619ac029819f2036321c4a84053865a268a027cc7526ae013c1ad8e4480a302944d140378a7615042bd93508067006411b80510d9200cc028941f0032097c0198051006e02940d4941f00c6126c0cf805328e63c1c3628dfb02d602b2031c86713b627044d2886901a1014e0198051006e029424d819f283e014c6fd8eb702f202b2029c25b18f61b14731405180660064a1b8157035200dc052805100c6270c46689e880a30144869881f1e0219840cf80a500660064a1b8157035200dc83389a103262542028c19f014a00cc00c943702ae06a401b89b123c2250a019c0a500661b2401b81a9134601444d989bd05fe24da028c9bf045a2762019c1a9006e00cc05289c5135a26ec029893e806706a401b805100c600cc4d0899f0b8608ac4a84063803202944d4405180c600dc00c8693065a087c12a85c500de02944e189b70bca3e441eb805080df031438282690ec61ec40378f6480c700dc00c80a513c900de3018037080e169c26484590c7213342d1811b04ee00649ca844508be501c1c58237019e4a5c03188b5239a05aca6e85890742196406a88951cbe10a47338a5514ad035664c8956806f00648ba84e90c06065400c86950d8a00dc94b8fcb272a537435e850301c2044c0b481a501aa334c356889081c30064a038345252e0aac0a79079113a130c20b40378d8a180c00c81a9068a4e543ed84451bda37e4196803681a3087c19686930bca10b412a8f650b8a1f9c3f88f010e66516c3b2906706124cec1eb83db07be0d84138826f27b20972067c01906e502b62ee8019015a13aa066c4d904f1032606380190d6250ca063c5fb010d03165398ff70e09030e13d8116817b146c2f48b36816b001c52440ab803208da052c019006608da045c66329b5018e00c914e8067067c17880a500c602ac05e80330bf60064a0f84e911363d04045918d088a4d942188e8680670e4c003803304aa171405a87630f6225fc51740bd815617ec0528285003206bc840902d15c631d43628dea8117507c110406381560bc40cf8063017a3bba031c0c30352067c17880ab014a193c142806304aa171431280b5011629343b08a430f4617e433a94c30ab610ba061c2f101560294327800700c609542e280c3011619d452140c3833e193c142806304aa171431280b51496022c52687630ec21d7c52187b10f463df42fc94c30ab6536c30086050c32188c2cb84f5097102f64038765016b0cdc12a83648157029436480aa815b3f2c9f340ab80c6026c522408b8cc6022a052c09b0f4a018c52440338656056c5b940318f96322c73e40198d9e00640188032812f0004524408b8ac60b72028d45b0fcd00c604d80190002526c5248255065a460c4ec8345272a501c139822108822aea011d1a709c60144011401981160d0c045803100020294367801900620bf4000809705e20cdca1f409784b6266463d82eb0155022e3678019006200041504019811600c436780010bc6025c1758f190f5619b440d882306521ec48f28f65015a00649ca93a6815b0bac12a825b014a0bf4055c3531c7902961a98f3e812f0954045803123be45ac4138a0b0eca17648f2832906ba0bc49a084071319022e0188001230a087c04585e304aa477c8b588231416025c8f2408b8002461401886cf141d00c6018808a813b0cb433086b3103e3c0483388231ea2092c121818b190d022e04e86cf011619844a89435287626b441185f1043a1a3c51b9407272a2944a3c8a2a8063022c3678030813b022c367809d0cc20294055893f10a20bc419b864f2682260c35b91770376537c04688210ada15ac0668747052a0fcc07694be8157029433094352876208c7a890cd1389029613d866110b22e541a08f3f0b4616f42ee80a50a32434c41188830ab602ac5388b57130e087459b81a915a502ae33e85530bfe1052052c98315ba1b9c33e81cf0bfe15642a993270559027613d808b0cc21b3c28d85e9013a21645ca83410b7a17743598823035202ac44180a5130502ae28d85430abe1024052ca6f1b6e) (ReplayFast.packedGroup 6 0x365c0d283e314b2026c09c817f011e34aa008c003002a000c362800309d20b240eb8d49000e367c19d819f0d7a1a9c6cb81f314b20194075813880131b14001c1d7034e08dc00183030012005c01a90c70196004431e82d3008611649fa8b2109a204f405281ef256601446114043834e000c0048017006a004431e82d30cf2472c181823703ae1a5c02d83a9008632942908633099501566cf8d970f7e34ea021c19f1066367c708401183ae002411b8697002220ba01ac003001208dc0eb8043164215d417e8dbb006a3fc406c4043834e000c0048017239608dc0eb80430c7a43ec0938ca5006a01742ba40438006002411b81d70d2e010c0e280110aea0bf401a4043834e0d2c00bd1b51dae31541bd81ea802337dc8a2809503bd002600181d7099613348e58f4108c20fa48e0823724ea309409f8dcb1b3a063c690400383ae069c00186c71dae18ec01d80090022005c0b48fa9027a3a4a008c23702da20bc9688d468013000c0d3941d0b7207ec11b81d701fa220409181ab105d000e0a980c102d205940b1811b02da000c0d681b303620acc3774003818205ac0a9816502c607f40f6816d252e07ec11b81d700121bbc7909079082e01e42638fcf002216f4009800303c608844b38a7500aa28ea004c0c102d6054c0b2816303fa07b40b6811b252e05a422f81fb046e075c0d38697057604f402183ed00de1afc0418575001101be5b0806f2622038476c81e2808704f40ce81cd19362d846c680b513a2010c4e941fd834e45bc6b681ab036316e43fb81b08357070c65240c182a607ec11b81d7105e04ec6a0882f035e3fc41208c0915ae001c10183bf09ee0cec0608d651bea29ac0b88c0482a707ec11b81d7034e1a5c44082c921f6434424a807d00ea471441781ab090a111c0f98ccf027a054a0fdc1d7034e1a5c8da845911364fd407e81fb00f201d47998bdf05aa02940f794b683f7069c8da81d7113611649fa82370d2e2b940fd816528e20ce20fdc3e328de20ba0ebc25f08b213a40d391b50cee495c0fd81c3210207f40ff820107d2075c054897a84034aa412f41ff84be3ba418a825f08b2075c02841fda8b2097a0fdc25f09d211642dc84c881c3296c4e080e1165224f20fcc051151907de9b6817e836b3fc4417415f82ca0d4205fc3e707c616e40c38181151a44bc0af84c5017e01d46848e93247e2f7c16781b483eb05640524177829a341c0bb4037840621fa019c037006507ce28380328023004401941f1a7d600ca00ec01d006507be4978032823f047c01941eda7d200ca002c0050065079e174803283cb35bc01941e19aa200ca0efc5270065077694e803283b714e401941d9aa2a00ca0ead4150065074e9ef803283970e0401941c7871a00ca0e1c47d0065045608a8032837f473c01941bd9ff200ca0dbc573006506be30780328357183401941a98c1200ca0d3c5f7006506962eb8032833b174c019419b887600ca0cbc6170065064e19d88e6806f174c01b419180022aea0c6c0011539062e00089d8830b00044ba417d80022a0a0a8c00101e9052e0b2814a800b1a5c002414d8bb6070c0a8412f800204ba042c14d10ae10041fb8c5e803300640278183010a061a0a4c007046d006600c8149009d05e62e6833b0ce625620b7c21d0dd9059e7a28cb9057900a62dc802500524c4429a821882b316b42dc867f092e1244253836f285e4e820a9c051183d029e21e80a705b1043e26a8392820b04dc02740eb84e61a5c0ca812f17e212241714043a01e40cc02140e99efa1b9420d403b800208dc07480eb093600ea075c6bd0d7e3ada074c67704bd037e82f8e13064d00ee01d80d1800208da01dc6790cea19dc082867701be038419b867701be193c33c810f05d619d4075862f200a1d843a39391007603a41bf80d081bf19dc0a9864b0cf2077419d900501be1d7a0a9c6790cea19dc082c105021e0e5c4a54105867e07b40cf84f302b203ac08282eb03aa054c94b907f20f2001c7184159867e0cec35e86bf1d25054e35f8dd28047008c0224151a90a05da0a6cd99123e36420a5c33f26b5052614e9488828f24b40a1c1731f6d001e00394a48283001c6c7413f800e366a09ec0071bcd04ee00385608273001c6144137800e2f8a09ac0070c2504ce003948a8263001c4f3412f800e5132096c0071fc504ae003910c824b001c56a4121800e1b4a08cc00711f1045e0038a16821f001c50a410d800e25f2084c0071281041600389788207001c51c4101800e2a1a07fc007138d03de00389ae81eb001c56340f1800e25ca077c007140903b6003896481d7001c56640e9800e2b3a073c00715110396003899a81c7001c4fa40e1800e277206ac00713f903460038aca819f001c50840c9800e2ae2063c007157d03160038a9a816b001c4eb40ad800e291a055c00711e90296003865c8147200c93081b4813701947f78153064e0f9c1f482830055024e74d8ea307fa3242043ce911d1a13d4747408384fa4ef2039c32901f101be003806f13b201cc000870a80e7001c4c889a30722275a037c119132101b686f8cfc80c7001c063405d8d2e18f40f5863f0d7e14aa009c0070025014600383468067001c0434027800e2a0200cc019004e31e41178c72804f08d41198e1a803338847228231191d001e013805d000e))) (q (q (ReplayFast.packedGroup 6 0x3a43af94cf0011008e0018392804305440138f6f0189007e5c080f6801f003c00d8574801f003c00086ef28060cec19b8109049638f409b8e40801f04f400790d705fa15d400f90a10301007e0008977026e007a007c01b027a05840ae800f23aa00ac00080030076069c36384eb08b6384c88c82fd0aea4fbc0258f3317e601d405481a5009a0dd41f680a5063a01a2007c13d069215d417e831b02ba05840008131034e446409b8021030e44bc291800e804342849a481b525f1006e15b800880331414002401789c60012008c0110046008411086610d6e208c3c380270bde02bc25b84f309ba1ecc00b80270bde02ac08c86b710421e8c05a801b0c8e2e041788019006e0232011c00d0021008600886610d6e207c37287c7004e00443308221002e02d4178801b0fda03c200dc32901f204f200cc2f10392537c03980ac802f071411680ac8023001434c80010032071400b8011098605440be82212936173c325833b0d460f5c5dd880d00422922008c001003600640e28195000a138c34c81512936173c325833b0d4609cc40a880d0e6e0044164848902fe0ac4524809f0141004678a81c50002320c00840219b8a2b02008c00502fa08841eb81510d1a14240e28195030605fc15481dd0022064404287f52a0606243ec8950803300840b28023002e0064069817f01f601d405c4019804205940118017099e000400280190a12088418089d920aa0bc49028bea803300840b28023099e18e431980010136006c00284e3248218fc03e82d320aa06f40ed80192a3e0642011c02100360fa40b28059000a138c00085090a1a07940fb824917a23b6c1648beb01124f8c000821d212a1cf437288af05e2038a010c001027a43dc0a885cf0d46203478a8a490662276200dc55b0033001427184e502a20634110817d0c9619940dc89d9038a29240bc8974802f1434002401186d63f9426740058d32004408d81a30342117c01080190046006c022807b08b219fc0e88ef91e8204f400b80a50b4e05b40b5802903ce059c29e81c104fe045418284a7000a088404986811925008e00881f102d6472a00dc011023600948e080190002008493a83511ad605b41a880131d250066008811b004249d401281a103464ed40b2814b276e020407991c10152144c28a80190aea028c002904d109a00fc53a40198022046c0d0802102964edc0b284cd099618cc28a85ad0b4e18e40d180a9004a4ed48e0808100322d24a128033038e01c200cc28105be0c1491d91c2802f008c77c811b08b207d4022401180223be4011845f276a046c00091a1008a19fc22c807b014a05647a580170a2e00647ae813d00a202fc1a88c6a803301dc0fc4017808a143c08f40118002046c0108011017618f40af8d46802b00041a740118592004408d8025268e145c0008351023600840b293b700350046164811b004a048c0949347028a145c0108075016e07ac03e845f1a96004402b905d070a3aa4110804f10a605cc20086a080233e545a48d2b027a014474940098002001e0018393001208dc003819f004e1c740784009846e000c00381930725001e0018007067608dc0048011002a1d7c0748392802b0cec0cf835f074a0cec1a48575282e22ba008c009000e08dc0cf833b00c600441a4801d019a1f044a386a7128900460038015046d002611b80070012004400ac10f0f8e20347c6839313ee28bc1ac8416802300ec023812e8013001c11b819f034e192c82c8393127622bc40b84ab09aa13fc25184a10676173c616842510321d9440987a30e8e0bc41b2824904a609440048011033a07540cb896f0ab6022a008c8af10261d1c2e7884b12c2211c7cd91bb0e1a18ac22b810b115100262e781bb0e6a0a54315826b231220e437a4007846e069c0cf80ad0076001c0778349238a13ac076824b0012500c01e86ef01fe0bc471e400981da092c6ec936f007a03fc7d1905a800f00ec0cf80f10012045c00390cd01ca1cf400e84791efa03542288fcc801302cc0cf834904f6037c6689403049633ca003c0b3050a0bc400380090dde43e405c8cd0801301b46f14007816627e4003937121be37aa003c6ef21f25172002c0310441000e0008003000a13a40eb8009000e05b40b580150d8a04d411b81ed0022021c75a832d028100560eb8003000a130c0038015046e05ac0b684e90d8a005c19d81491c9a0d5473940179d1e00440f681af1bc900562858f20800f001400184e90986002400386970d7a005400186c5046e00140eb8007197e08dc0b9817125a204ec0d7833d00c2503c9b08c1717fa13dc1df820314d6356200ac52b00a1001e00180050986005420b84e90b6208dc0eb86c5000e40948978018800f01847db833b000d005611b81d7000613a40028009027a316c36292d10dee3edc2cc810480130594002c00309d2075c3628237002a00140044015a1be000c94b82370d8a1af4274801503ae1a5c00b8d0d0a06438469380d723820294017802503aa07a200bc199000e367c19d86a71b2e0f8c0df92a71a7609641258890802b000c27481d70d8a08dc00a8009029e35b479080db0a1649040f68d0f027e343200ac23700061b1427481d70a7e001600283c5002304fc02a400980060054008800309d2075c0d38697059200b40048d49000e367c19d819f0d4e) (ReplayFast.packedGroup 5 0x440f881d9033605340b98b551e11003600181a10012044c00781c500260032007c00300160022006c003038a005c00881f1002a29640188cd68013000c0008021000f00340c54001866e0024001801103e2027c00d86530b9e3bfc40a87370002070c2ef8ae92a52001a000c0030336000410d91611e160782004c0030046003432982f125e2001a000c55b0002003c5c087fd1dca00da000c55b000200ac5c040018006007c00b8001050a00b42ad81b70056536c3318008803f007c2ad8025001e04042f78098804b000c19d801f0ab60bc4012818c803f007c00182210022008c32985cd1fa2009a00fc0030352156c1428029001e008c33581c30436024435b8821103e1e8c7808b6f003d00a62ad802880570ae43ff40298cca3bfc5cb8812804f000419d88e4804b192c1068c810ffe162c8d540238016008605a801b801e50d4078400b8046003c005810d05fe039a005c00b0046003c00d8027015a004c020401b8016008c01d800f02b60bfc4a8400b80460084012819b032a002c015801b0052055c01a40298c720cfc13a81a5032a1e5c03585af22c231bc1b68cb7007a044401c401b832a008c0108025001600ac0d2819b290a02ec19f88ab0d360fe400d805f006a055c0bd9165005e00cc0144035801e19843d38026805711441fc80348053196c19f88ab034a066ca428195014e00ac08382d90396103c5aa80b100920fe42d2807f003605d428b400b867e09d41f584f3006e00a4410881f02ae1d343d18f7d00160f74013400b801e13048e3861d0c56138406787b3212e4bcc005879d293900960ca8024807b037489b8196804b003c012822107b203c433085f128761744373821d104602f43db81cf018e14640e980c88077003c0768133013a040a010c023001e0084056801320350086011800f21a6207c7be8275067e00840148157097a009a010c00f21a6207c7be833f032a030c0104023801a173c011827300760cec4578185049605ba011c00d0c96008c17592f1030900ee0068329067e00ec3258da3101a025c78a805280770cfc194864b1b46203477280010cc250ec01d8f8b146100ee475895e806f434c0074035896e04ac0624033913e05da018d12f028500060008aa8805f0004033402d80020cd2014c00106410096000812480470004509401d80020d4200dc00109e1003e00080f4801300045604007800225d2001c1210003006c0008007004603440008003033e0bac004812d20d24a5c83c8e8b026e39d2004c00905d6034400e800f004e40143b18f51219a03c2011c0d100122b6405640098002002411b400f8652003a004c0230676)) (q (ReplayFast.packedGroup 1 0x51a003c1c50039000600180010032003a000c00b001a000c0008006801b000405a800b800600340d0811305f2055408e82730af222ac03e800b0006) (ReplayFast.packedGroup 0 0x1800f001207140008017000a00441f192ab03e244bc28680070026))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27771 : (runProg 6 (evenMask 217) (s27771,get4 s27771 0) p27771).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1.H1 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z159 := (m.upC 3 1 [2, 1] (by decide))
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
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z256 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z296 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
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
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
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
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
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
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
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
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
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
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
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
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2749 := (m.upC 52 1 [60, 36] (by decide))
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
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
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
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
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
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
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
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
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
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3934 := (m.poolC true [41] [1, 2] 0 1 (by decide))
  have Z3958 := (m.poolC true [55] [1, 2] 0 1 (by decide))
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4211 := (m.poolC true [22, 38] [2] 0 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4216 := (m.poolC true [22, 41] [2] 0 1 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4229 := (m.poolC true [22, 49] [1] 0 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4231 := (m.poolC true [22, 49] [2] 0 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4239 := (m.poolC true [22, 55] [2] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [2] 0 1 (by decide))
  have Z4277 := (m.poolC true [25, 42] [1] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [2] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [2] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [2] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4473 := (m.poolC true [37, 41] [1] 0 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4475 := (m.poolC true [37, 41] [2] 0 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4561 := (m.poolC true [41, 47] [1] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4573 := (m.poolC true [41, 55] [1] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 61] [2] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [22, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [38, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [38, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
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
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6052 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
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
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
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
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6407 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6481 := (m.poolC false [23, 46] [48] 0 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h15 h22 h31 h32 h42 h47 h60 h64 h78 h86 h87 h96 h103 h106 h110 h124 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s27771 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3860,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u4 Z987 4),(R (R (R Z5454 u42 42) u103 103) u106 106),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1942,(R Z6534 u31 31),Z1942,Z1942⟩,⟨(R Z2881 u64 64),(R Z7459 u31 31),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u68 Z174 68),Z4312,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u121 Z1279 121),(R (R (R Z5715 u42 42) u103 103) u106 106),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2225,(R Z6826 u47 47),Z2225,Z2225⟩,⟨(R u60 Z3072 60),(R Z7714 u110 110),(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4588 u42 42) u106 106),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1444 u124 124),Z5998,(R Z1444 u124 124),(R Z1444 u124 124)⟩,⟨(R (R Z2478 u47 47) u64 64),(R Z6989 u47 47),(R (R Z2478 u47 47) u64 64),(R (R Z2478 u47 47) u64 64)⟩,Z3376⟩,⟨⟨(R (R u78 Z701 78) u110 110),(R Z5298 u87 87),(R (R u78 Z701 78) u110 110),(R (R u78 Z701 78) u110 110)⟩,⟨Z1739,Z6274,Z1739,Z1739⟩,⟨(R Z2714 u124 124),(R Z7253 u110 110),(R Z2714 u124 124),(R Z2714 u124 124)⟩,Z3680⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3883,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u53 Z1036 53),Z5508,(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨(R Z2002 u47 47),(R Z6582 u31 31),(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨(R u57 Z2920 57),(R Z7522 u31 31),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R Z250 u14 14),(R (R Z4382 u42 42) u106 106),(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1327,(R (R Z5762 u42 42) u106 106),Z1327,Z1327⟩,⟨(R u60 Z2259 60),(R (R Z6878 u47 47) u110 110),(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨(R Z3179 u64 64),Z7757,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R Z540 u79 79),Z4680,(R Z540 u79 79),(R Z540 u79 79)⟩,⟨Z1496,Z6062,Z1496,Z1496⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z7028 u47 47),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3488⟩,⟨⟨(R u78 Z797 78),(R Z5329 u103 103),(R u78 Z797 78),(R u78 Z797 78)⟩,⟨(R Z1813 u103 103),(R Z6338 u47 47),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u53 Z2736 53),(R Z7290 u47 47),(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3730⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z4224 u87 87),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R Z1151 u31 31),(R (R Z5545 u42 42) u106 106),(R Z1151 u31 31),(R Z1151 u31 31)⟩,⟨Z2073,(R Z6662 u47 47),Z2073,Z2073⟩,⟨(R u121 Z2942 121),(R Z7640 u47 47),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u4 Z339 4),Z4500,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1368,(R (R Z5782 u42 42) u106 106),Z1368,Z1368⟩,⟨(R Z2321 u47 47),(R Z6923 u31 31),(R Z2321 u47 47),(R Z2321 u47 47)⟩,⟨(R u128 Z3245 128),(R (R Z7812 u47 47) u110 110),(R u128 Z3245 128),(R u128 Z3245 128)⟩⟩,⟨⟨(R u68 Z574 68),(R Z5206 u87 87),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1533,Z6126,Z1533,Z1533⟩,⟨Z2611,(R Z7139 u31 31),Z2611,Z2611⟩,Z3540⟩,⟨⟨Z894,(R Z5364 u103 103),Z894,Z894⟩,⟨(R u68 Z1848 68),Z6409,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2755 53),(R Z7365 u31 31),(R u53 Z2755 53),(R u53 Z2755 53)⟩,Z3762⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z4272 u103 103),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R (R Z1233 u87 87) u96 96),(R (R Z5666 u42 42) u106 106),(R (R Z1233 u87 87) u96 96),(R (R Z1233 u87 87) u96 96)⟩,⟨(R u121 Z2128 121),(R Z6760 u110 110),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u60 (R u57 Z3000 57) 60),(R Z7678 u110 110),(R u60 (R u57 Z3000 57) 60),(R u60 (R u57 Z3000 57) 60)⟩⟩,⟨⟨(R u68 Z377 68),(R (R Z4561 u42 42) u106 106),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1392,Z5856,Z1392,Z1392⟩,⟨(R (R Z2374 u14 14) u42 42),Z6960,(R (R Z2374 u14 14) u42 42),(R (R Z2374 u14 14) u42 42)⟩,Z3325⟩,⟨⟨(R u78 Z633 78),(R (R Z5262 u87 87) u103 103),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R (R u32 (R Z1630 u31 31) 32) u64 64),Z6202,(R (R u32 (R Z1630 u31 31) 32) u64 64),(R (R u32 (R Z1630 u31 31) 32) u64 64)⟩,⟨Z2670,Z7197,Z2670,Z2670⟩,Z3616⟩,⟨⟨Z947,Z5392,Z947,Z947⟩,⟨(R u117 Z1903 117),Z6470,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2807 53),(R Z7431 u47 47),(R u53 Z2807 53),(R u53 Z2807 53)⟩,Z3809⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3866,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u68 Z1002 68),(R (R Z5466 u42 42) u106 106),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1962,Z6542,Z1962,Z1962⟩,⟨(R u128 Z2890 128),(R Z7470 u110 110),(R u128 Z2890 128),(R u128 Z2890 128)⟩⟩,⟨⟨(R u1 Z186 1),Z4340,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1300,(R Z5730 u103 103),Z1300,Z1300⟩,⟨Z2234,Z6833,Z2234,Z2234⟩,⟨(R (R u60 Z3077 60) u64 64),(R Z7724 u47 47),(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨Z440,Z4604,Z440,Z440⟩,⟨(R Z1469 u31 31),(R Z6014 u110 110),(R Z1469 u31 31),(R Z1469 u31 31)⟩,⟨(R u128 Z2488 128),(R Z6998 u47 47),(R u128 Z2488 128),(R u128 Z2488 128)⟩,Z3413⟩,⟨⟨(R u15 Z706 15),(R Z5308 u87 87),(R u15 Z706 15),(R u15 Z706 15)⟩,⟨(R Z1762 u106 106),Z6294,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R Z2718 u124 124),(R (R Z7261 u31 31) u110 110),(R Z2718 u124 124),(R Z2718 u124 124)⟩,Z3686⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z3934 u42 42) u106 106),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R Z1070 u86 86) u87 87),Z5526,(R (R Z1070 u86 86) u87 87),(R (R Z1070 u86 86) u87 87)⟩,⟨Z2033,Z6606,Z2033,Z2033⟩,⟨(R u57 Z2927 57),Z7576,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R Z277 u86 86),Z4398,(R Z277 u86 86),(R Z277 u86 86)⟩,⟨Z1331,(R (R Z5767 u42 42) u106 106),Z1331,Z1331⟩,⟨Z2275,Z6899,Z2275,Z2275⟩,⟨Z3183,(R (R Z7773 u31 31) u47 47),Z3183,Z3183⟩⟩,⟨⟨(R Z545 u79 79),Z4692,(R Z545 u79 79),(R Z545 u79 79)⟩,⟨Z1500,Z6077,Z1500,Z1500⟩,⟨Z2560,(R Z7050 u47 47),Z2560,Z2560⟩,Z3498⟩,⟨⟨(R u1 Z823 1),Z5333,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1817 u103 103),Z6358,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u117 Z2741 117),(R Z7298 u31 31),(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3737⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z4230 u87 87),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1182,(R (R Z5550 u42 42) u106 106),Z1182,Z1182⟩,⟨(R Z2079 u103 103),Z6682,(R Z2079 u103 103),(R Z2079 u103 103)⟩,⟨Z2946,Z7650,Z2946,Z2946⟩⟩,⟨⟨(R u4 Z346 4),(R (R (R Z4516 u42 42) u103 103) u106 106),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1374,Z5802,Z1374,Z1374⟩,⟨(R Z2342 u110 110),(R Z6929 u47 47),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨(R u128 Z3292 128),(R (R Z7827 u47 47) u110 110),(R u128 Z3292 128),(R u128 Z3292 128)⟩⟩,⟨⟨(R u68 Z583 68),(R (R (R Z5212 u42 42) u87 87) u106 106),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1592,Z6142,Z1592,Z1592⟩,⟨Z2635,Z7177,Z2635,Z2635⟩,Z3568⟩,⟨⟨Z914,(R Z5372 u103 103),Z914,Z914⟩,⟨(R u68 Z1857 68),Z6422,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2759 53),(R Z7385 u47 47),(R u53 Z2759 53),(R u53 Z2759 53)⟩,Z3780⟩⟩,⟨⟨⟨(R u68 Z162 68),Z4279,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u57 Z1242 57),(R (R Z5671 u42 42) u106 106),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2198,(R Z6784 u31 31),Z2198,Z2198⟩,⟨(R u57 Z3010 57),(R Z7688 u31 31),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4566 u42 42) u106 106),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u60 Z1398 60),Z5954,(R u60 Z1398 60),(R u60 Z1398 60)⟩,⟨Z2439,Z6965,Z2439,Z2439⟩,Z3337⟩,⟨⟨(R u78 Z679 78),(R (R (R Z5269 u42 42) u87 87) u106 106),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R u65 Z1689 65),(R Z6218 u110 110),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u60 Z2677 60),Z7221,(R u60 Z2677 60),(R u60 Z2677 60)⟩,Z3632⟩,⟨⟨(R Z966 u87 87),Z5402,(R Z966 u87 87),(R Z966 u87 87)⟩,⟨(R u117 Z1917 117),(R Z6481 u47 47),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2817 53),Z7439,(R u53 Z2817 53),(R u53 Z2817 53)⟩,Z3828⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3875,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u68 Z1010 68),(R (R Z5471 u42 42) u106 106),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R Z1972 u110 110),(R Z6553 u110 110),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u128 Z2903 128),(R Z7480 u47 47),(R u128 Z2903 128),(R u128 Z2903 128)⟩⟩,⟨⟨(R u65 Z208 65),Z4354,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1310,(R (R Z5753 u42 42) u106 106),Z1310,Z1310⟩,⟨Z2238,Z6843,Z2238,Z2238⟩,⟨(R u57 (R u53 Z3122 53) 57),(R (R Z7737 u31 31) u110 110),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u78 Z472 78),Z4632,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨(R Z1473 u31 31),Z6034,(R Z1473 u31 31),(R Z1473 u31 31)⟩,⟨Z2498,(R (R Z7006 u31 31) u47 47),Z2498,Z2498⟩,Z3420⟩,⟨⟨(R (R (R u15 Z728 15) u31 31) u47 47),(R (R Z5317 u42 42) u106 106),(R (R (R u15 Z728 15) u31 31) u47 47),(R (R (R u15 Z728 15) u31 31) u47 47)⟩,⟨Z1771,Z6309,Z1771,Z1771⟩,⟨(R u53 Z2724 53),(R Z7268 u110 110),(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3716⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z4192 u87 87),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u22 Z1088 22),(R Z5534 u103 103),(R u22 Z1088 22),(R u22 Z1088 22)⟩,⟨Z2044,Z6622,Z2044,Z2044⟩,⟨(R u121 Z2932 121),Z7583,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u15 Z296 15),(R Z4472 u103 103),(R u15 Z296 15),(R u15 Z296 15)⟩,⟨Z1338,(R (R Z5772 u42 42) u106 106),Z1338,Z1338⟩,⟨(R (R Z2292 u106 106) u124 124),(R Z6908 u31 31),(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,⟨Z3211,(R (R Z7783 u31 31) u110 110),Z3211,Z3211⟩⟩,⟨⟨(R u4 Z554 4),Z4714,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u22 Z1505 22),(R Z6090 u47 47),(R u22 Z1505 22),(R u22 Z1505 22)⟩,⟨Z2598,Z7076,Z2598,Z2598⟩,Z3527⟩,⟨⟨(R u65 Z849 65),Z5339,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u4 Z1827 4),Z6374,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2747 117),(R Z7304 u47 47),(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3743⟩⟩,⟨⟨⟨(R u4 Z147 4),(R Z4239 u87 87),(R u4 Z147 4),(R u4 Z147 4)⟩,⟨(R u32 (R u22 Z1193 22) 32),Z5573,(R u32 (R u22 Z1193 22) 32),(R u32 (R u22 Z1193 22) 32)⟩,⟨Z2083,Z6716,Z2083,Z2083⟩,⟨(R u57 Z2951 57),(R (R Z7657 u31 31) u47 47),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u4 Z353 4),(R Z4536 u103 103),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1381,Z5824,Z1381,Z1381⟩,⟨Z2347,(R Z6937 u31 31),Z2347,Z2347⟩,⟨(R u128 (R (R Z3312 u96 96) u124 124) 128),(R Z7840 u47 47),(R u128 (R (R Z3312 u96 96) u124 124) 128),(R u128 (R (R Z3312 u96 96) u124 124) 128)⟩⟩,⟨⟨(R u68 Z590 68),(R (R (R Z5225 u42 42) u87 87) u106 106),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R (R (R Z1603 u79 79) u87 87) u96 96),Z6162,(R (R (R Z1603 u79 79) u87 87) u96 96),(R (R (R Z1603 u79 79) u87 87) u96 96)⟩,⟨Z2660,(R Z7184 u110 110),Z2660,Z2660⟩,Z3591⟩,⟨⟨Z921,(R (R Z5376 u42 42) u106 106),Z921,Z921⟩,⟨(R u68 Z1863 68),Z6442,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 (R u22 Z2763 22) 53),Z7412,(R u53 (R u22 Z2763 22) 53),(R u53 (R u22 Z2763 22) 53)⟩,Z3787⟩⟩,⟨⟨⟨(R u68 Z166 68),Z4290,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u57 Z1254 57),Z5698,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R Z2215 u47 47),(R Z6790 u47 47),(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R u57 Z3014 57),(R Z7699 u31 31),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4574 u42 42) u106 106),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u60 (R u32 Z1407 32) 60),Z5970,(R u60 (R u32 Z1407 32) 60),(R u60 (R u32 Z1407 32) 60)⟩,⟨(R (R Z2453 u79 79) u103 103),Z6971,(R (R Z2453 u79 79) u103 103),(R (R Z2453 u79 79) u103 103)⟩,Z3352⟩,⟨⟨(R u78 Z684 78),(R (R (R Z5273 u42 42) u87 87) u106 106),(R u78 Z684 78),(R u78 Z684 78)⟩,⟨(R u65 Z1700 65),Z6238,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2689,Z7232,Z2689,Z2689⟩,Z3639⟩,⟨⟨Z970,Z5408,Z970,Z970⟩,⟨Z1929,Z6494,Z1929,Z1929⟩,⟨(R u53 Z2821 53),Z7448,(R u53 Z2821 53),(R u53 Z2821 53)⟩,Z3832⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3879,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u68 Z1016 68),Z5494,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R Z1976 u110 110),Z6561,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u57 Z2914 57),Z7502,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u65 Z218 65),Z4366,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1317,(R (R Z5757 u42 42) u106 106),Z1317,Z1317⟩,⟨Z2242,(R Z6860 u47 47),Z2242,Z2242⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z7751 u47 47),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u15 Z512 15),Z4656,(R u15 Z512 15),(R u15 Z512 15)⟩,⟨Z1485,Z6052,Z1485,Z1485⟩,⟨(R u57 (R u53 Z2512 53) 57),Z7016,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3430⟩,⟨⟨Z758,Z5323,Z758,Z758⟩,⟨Z1787,Z6322,Z1787,Z1787⟩,⟨(R u53 Z2729 53),(R Z7279 u110 110),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3725⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R Z4211 u87 87) u103 103),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u22 Z1100 22),(R Z5540 u103 103),(R u22 Z1100 22),(R u22 Z1100 22)⟩,⟨Z2068,(R Z6642 u47 47),Z2068,Z2068⟩,⟨(R u121 Z2937 121),(R Z7620 u47 47),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R (R (R Z332 u79 79) u87 87) u103 103),(R (R Z4476 u42 42) u106 106),(R (R (R Z332 u79 79) u87 87) u103 103),(R (R (R Z332 u79 79) u87 87) u103 103)⟩,⟨Z1349,(R (R Z5777 u42 42) u106 106),Z1349,Z1349⟩,⟨(R Z2316 u47 47),(R Z6913 u110 110),(R Z2316 u47 47),(R Z2316 u47 47)⟩,⟨(R (R (R Z3235 u31 31) u47 47) u64 64),(R (R (R Z7791 u31 31) u47 47) u110 110),(R (R (R Z3235 u31 31) u47 47) u64 64),(R (R (R Z3235 u31 31) u47 47) u64 64)⟩⟩,⟨⟨(R u4 Z561 4),(R (R Z5197 u87 87) u103 103),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u32 Z1513 32),Z6110,(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨Z2607,Z7112,Z2607,Z2607⟩,Z3534⟩,⟨⟨(R u22 Z877 22),Z5357,(R u22 Z877 22),(R u22 Z877 22)⟩,⟨(R u4 Z1834 4),Z6394,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2751 117),(R Z7344 u31 31),(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3756⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z4252 u87 87),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R (R (R Z1229 u86 86) u87 87) u96 96),(R Z5662 u103 103),(R (R (R Z1229 u86 86) u87 87) u96 96),(R (R (R Z1229 u86 86) u87 87) u96 96)⟩,⟨(R u121 Z2121 121),(R Z6745 u47 47),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z2979 121),(R Z7670 u47 47),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u68 Z367 68),(R Z4548 u103 103),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1388,Z5839,Z1388,Z1388⟩,⟨Z2362,(R Z6943 u47 47),Z2362,Z2362⟩,(R u128 (R (R Z3316 u96 96) u124 124) 128)⟩,⟨⟨(R u15 Z611 15),(R Z5257 u87 87),(R u15 Z611 15),(R u15 Z611 15)⟩,⟨(R u32 Z1620 32),Z6186,(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨Z2665,(R Z7193 u31 31),Z2665,Z2665⟩,Z3596⟩,⟨⟨Z940,(R (R Z5381 u42 42) u106 106),Z940,Z940⟩,⟨(R u53 Z1879 53),(R Z6458 u31 31),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2784 117),(R Z7425 u31 31),(R u117 Z2784 117),(R u117 Z2784 117)⟩,Z3797⟩⟩,⟨⟨⟨(R u68 Z170 68),Z4300,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u121 Z1271 121),(R (R (R Z5710 u42 42) u103 103) u106 106),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2220,(R Z6820 u31 31),Z2220,Z2220⟩,⟨(R u121 Z3038 121),(R Z7703 u31 31),(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4583 u42 42) u106 106),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1423,Z5986,Z1423,Z1423⟩,⟨Z2469,(R Z6979 u47 47),Z2469,Z2469⟩,Z3359⟩,⟨⟨(R u78 Z692 78),(R Z5283 u87 87),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨(R Z1734 u42 42),Z6254,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2699,Z7241,Z2699,Z2699⟩,Z3647⟩,⟨⟨(R u4 Z980 4),Z5430,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1937,Z6514,Z1937,Z1937⟩,⟨(R u117 Z2843 117),(R Z7455 u31 31),(R u117 Z2843 117),(R u117 Z2843 117)⟩,Z3841⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3861,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u4 Z989 4),(R Z5455 u103 103),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1948,Z6537,Z1948,Z1948⟩,⟨(R Z2883 u64 64),Z7462,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨Z175,Z4314,Z175,Z175⟩,⟨(R u121 Z1280 121),(R (R (R Z5716 u42 42) u103 103) u106 106),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2228,Z6827,Z2228,Z2228⟩,⟨(R (R u60 Z3073 60) u64 64),(R Z7715 u47 47),(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩,⟨⟨(R u65 Z430 65),Z4592,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1445 u96 96) u124 124),Z6002,(R (R Z1445 u96 96) u124 124),(R (R Z1445 u96 96) u124 124)⟩,⟨Z2485,Z6990,Z2485,Z2485⟩,Z3380⟩,⟨⟨(R (R u78 Z702 78) u110 110),(R Z5299 u87 87),(R (R u78 Z702 78) u110 110),(R (R u78 Z702 78) u110 110)⟩,⟨Z1744,(R Z6278 u110 110),Z1744,Z1744⟩,⟨Z2715,(R Z7254 u47 47),Z2715,Z2715⟩,Z3682⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3884,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u53 Z1038 53),(R Z5521 u103 103),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R Z2003 u47 47),(R (R Z6586 u31 31) u110 110),(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u57 Z2921 57),(R Z7528 u47 47),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u78 Z256 78),(R (R Z4384 u42 42) u106 106),(R u78 Z256 78),(R u78 Z256 78)⟩,⟨Z1328,(R (R Z5763 u42 42) u106 106),Z1328,Z1328⟩,⟨(R u60 Z2261 60),Z6886,(R u60 Z2261 60),(R u60 Z2261 60)⟩,⟨(R Z3180 u64 64),(R Z7759 u110 110),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R Z541 u79 79),Z4686,(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z1497,(R Z6066 u31 31),Z1497,Z1497⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R Z7031 u47 47) u110 110),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3489⟩,⟨⟨(R u78 Z799 78),(R (R Z5330 u42 42) u106 106),(R u78 Z799 78),(R u78 Z799 78)⟩,⟨(R Z1814 u103 103),Z6342,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u117 Z2737 117),Z7293,(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3732⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z4226 u87 87),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R Z1153 u31 31),(R (R Z5546 u42 42) u106 106),(R Z1153 u31 31),(R Z1153 u31 31)⟩,⟨Z2076,Z6666,Z2076,Z2076⟩,⟨(R u121 Z2943 121),Z7641,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u4 Z340 4),Z4506,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1370,(R (R Z5784 u42 42) u106 106),Z1370,Z1370⟩,⟨Z2334,Z6924,Z2334,Z2334⟩,⟨(R u128 Z3246 128),(R Z7820 u47 47),(R u128 Z3246 128),(R u128 Z3246 128)⟩⟩,⟨⟨(R u68 Z577 68),(R Z5207 u87 87),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u78 Z1536 78),Z6129,(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨Z2613,(R Z7155 u47 47),Z2613,Z2613⟩,Z3543⟩,⟨⟨Z899,(R Z5366 u103 103),Z899,Z899⟩,⟨(R u68 Z1851 68),Z6410,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2756 53),(R (R Z7366 u31 31) u110 110),(R u53 Z2756 53),(R u53 Z2756 53)⟩,Z3763⟩⟩,⟨⟨⟨(R u68 Z159 68),(R (R Z4274 u42 42) u106 106),(R u68 Z159 68),(R u68 Z159 68)⟩,⟨(R (R Z1234 u86 86) u96 96),(R (R Z5667 u42 42) u106 106),(R (R Z1234 u86 86) u96 96),(R (R Z1234 u86 86) u96 96)⟩,⟨(R Z2131 u106 106),Z6767,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u60 (R u57 Z3001 57) 60),(R Z7679 u47 47),(R u60 (R u57 Z3001 57) 60),(R u60 (R u57 Z3001 57) 60)⟩⟩,⟨⟨(R u68 Z378 68),(R (R Z4562 u42 42) u106 106),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1393,Z5862,Z1393,Z1393⟩,⟨Z2428,(R Z6962 u31 31),Z2428,Z2428⟩,Z3327⟩,⟨⟨(R u78 Z634 78),(R (R Z5264 u87 87) u103 103),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R (R u32 (R Z1631 u31 31) 32) u64 64),Z6206,(R (R u32 (R Z1631 u31 31) 32) u64 64),(R (R u32 (R Z1631 u31 31) 32) u64 64)⟩,⟨(R u60 Z2671 60),(R Z7198 u110 110),(R u60 Z2671 60),(R u60 Z2671 60)⟩,Z3617⟩,⟨⟨Z952,Z5393,Z952,Z952⟩,⟨(R u117 Z1905 117),Z6471,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u53 Z2808 53),(R Z7435 u31 31),(R u53 Z2808 53),(R u53 Z2808 53)⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3868,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u68 Z1004 68),(R (R Z5467 u42 42) u106 106),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1963,Z6545,Z1963,Z1963⟩,⟨(R u128 Z2893 128),(R Z7471 u47 47),(R u128 Z2893 128),(R u128 Z2893 128)⟩⟩,⟨⟨(R u65 Z202 65),Z4344,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1302,(R Z5739 u103 103),Z1302,Z1302⟩,⟨Z2235,(R Z6835 u110 110),Z2235,Z2235⟩,⟨(R (R u60 Z3078 60) u64 64),(R (R Z7727 u47 47) u110 110),(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨(R (R Z462 u14 14) u42 42),Z4608,(R (R Z462 u14 14) u42 42),(R (R Z462 u14 14) u42 42)⟩,⟨(R Z1470 u31 31),(R Z6018 u47 47),(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨Z2489,(R Z7003 u31 31),Z2489,Z2489⟩,Z3415⟩,⟨⟨(R u15 Z707 15),(R Z5312 u87 87),(R u15 Z707 15),(R u15 Z707 15)⟩,⟨(R Z1763 u106 106),Z6298,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u53 Z2721 53),(R (R Z7262 u31 31) u47 47),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3690⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3958,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u22 Z1077 22),Z5528,(R u22 Z1077 22),(R u22 Z1077 22)⟩,⟨Z2034,Z6610,Z2034,Z2034⟩,⟨(R u57 Z2928 57),Z7578,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z281,Z4406,Z281,Z281⟩,⟨Z1335,(R (R Z5768 u42 42) u106 106),Z1335,Z1335⟩,⟨(R (R Z2289 u106 106) u124 124),Z6902,(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,⟨(R u128 Z3197 128),(R (R Z7779 u31 31) u47 47),(R u128 Z3197 128),(R u128 Z3197 128)⟩⟩,⟨⟨Z546,Z4704,Z546,Z546⟩,⟨(R u32 Z1501 32),Z6078,(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨Z2576,Z7071,Z2576,Z2576⟩,Z3500⟩,⟨⟨(R u65 Z840 65),Z5334,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1818,Z6361,Z1818,Z1818⟩,⟨(R u117 Z2742 117),Z7299,(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3738⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z4231 u87 87),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u32 (R u22 Z1184 22) 32),Z5551,(R u32 (R u22 Z1184 22) 32),(R u32 (R u22 Z1184 22) 32)⟩,⟨(R Z2080 u103 103),(R (R Z6690 u47 47) u110 110),(R Z2080 u103 103),(R Z2080 u103 103)⟩,⟨(R u60 (R u57 Z2947 57) 60),(R Z7654 u31 31),(R u60 (R u57 Z2947 57) 60),(R u60 (R u57 Z2947 57) 60)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4520 u103 103),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1375,Z5805,Z1375,Z1375⟩,⟨(R Z2344 u110 110),Z6930,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨(R u128 Z3293 128),(R Z7830 u47 47),(R u128 Z3293 128),(R u128 Z3293 128)⟩⟩,⟨⟨(R u68 Z586 68),(R Z5213 u87 87),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R (R (R Z1600 u79 79) u87 87) u96 96),Z6146,(R (R (R Z1600 u79 79) u87 87) u96 96),(R (R (R Z1600 u79 79) u87 87) u96 96)⟩,⟨Z2639,(R Z7179 u31 31),Z2639,Z2639⟩,Z3574⟩,⟨⟨(R Z915 u86 86),(R (R Z5373 u42 42) u106 106),(R Z915 u86 86),(R Z915 u86 86)⟩,⟨(R u68 Z1859 68),Z6426,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 (R u22 Z2760 22) 53),(R Z7389 u47 47),(R u53 (R u22 Z2760 22) 53),(R u53 (R u22 Z2760 22) 53)⟩,Z3783⟩⟩,⟨⟨⟨(R u68 Z163 68),Z4280,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u57 Z1245 57),Z5675,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2204,Z6785,Z2204,Z2204⟩,⟨(R u57 Z3011 57),(R Z7694 u47 47),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4568 u42 42) u106 106),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u60 (R u32 Z1401 32) 60),Z5958,(R u60 (R u32 Z1401 32) 60),(R u60 (R u32 Z1401 32) 60)⟩,⟨(R (R Z2449 u79 79) u103 103),Z6966,(R (R Z2449 u79 79) u103 103),(R (R Z2449 u79 79) u103 103)⟩,Z3339⟩,⟨⟨(R u78 Z680 78),(R (R (R Z5270 u42 42) u87 87) u106 106),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R u65 Z1692 65),(R Z6222 u47 47),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u60 Z2680 60),(R Z7224 u47 47),(R u60 Z2680 60),(R u60 Z2680 60)⟩,Z3633⟩,⟨⟨Z967,Z5403,Z967,Z967⟩,⟨Z1924,(R Z6482 u47 47),Z1924,Z1924⟩,⟨(R u53 Z2818 53),(R Z7441 u47 47),(R u53 Z2818 53),(R u53 Z2818 53)⟩,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3876,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u68 Z1012 68),(R (R Z5472 u42 42) u106 106),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1973,(R Z6554 u110 110),Z1973,Z1973⟩,⟨Z2904,Z7481,Z2904,Z2904⟩⟩,⟨⟨(R u65 Z212 65),Z4356,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1311,(R (R Z5754 u42 42) u106 106),Z1311,Z1311⟩,⟨Z2239,Z6846,Z2239,Z2239⟩,⟨(R u57 (R u53 Z3123 53) 57),(R (R Z7738 u31 31) u47 47),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u78 Z478 78),Z4636,(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1475,Z6042,Z1475,Z1475⟩,⟨(R u128 Z2499 128),(R Z7007 u31 31),(R u128 Z2499 128),(R u128 Z2499 128)⟩,Z3422⟩,⟨⟨(R (R (R u15 Z729 15) u31 31) u47 47),Z5318,(R (R (R u15 Z729 15) u31 31) u47 47),(R (R (R u15 Z729 15) u31 31) u47 47)⟩,⟨Z1773,Z6310,Z1773,Z1773⟩,⟨(R u53 Z2725 53),Z7272,(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3719⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z4194 u87 87),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u22 Z1090 22),(R Z5535 u103 103),(R u22 Z1090 22),(R u22 Z1090 22)⟩,⟨Z2052,Z6630,Z2052,Z2052⟩,⟨(R u121 Z2933 121),Z7586,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u15 Z301 15),(R (R Z4473 u42 42) u106 106),(R u15 Z301 15),(R u15 Z301 15)⟩,⟨Z1339,(R (R Z5773 u42 42) u106 106),Z1339,Z1339⟩,⟨(R Z2293 u124 124),Z6909,(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨(R (R Z3232 u47 47) u64 64),(R (R Z7784 u31 31) u47 47),(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨(R u4 Z555 4),Z4716,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1507,Z6094,Z1507,Z1507⟩,⟨Z2600,Z7077,Z2600,Z2600⟩,Z3528⟩,⟨⟨(R u65 Z854 65),(R Z5352 u103 103),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u4 Z1828 4),Z6378,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2748 117),(R Z7334 u31 31),(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3745⟩⟩,⟨⟨⟨(R u4 Z149 4),(R Z4246 u87 87),(R u4 Z149 4),(R u4 Z149 4)⟩,⟨(R u32 (R u22 Z1196 22) 32),(R (R (R Z5653 u42 42) u103 103) u106 106),(R u32 (R u22 Z1196 22) 32),(R u32 (R u22 Z1196 22) 32)⟩,⟨(R u57 Z2095 57),Z6719,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2953 57),(R Z7658 u31 31),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4538 u103 103),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1384,Z5828,Z1384,Z1384⟩,⟨Z2350,Z6938,Z2350,Z2350⟩,⟨(R u128 (R (R Z3313 u96 96) u124 124) 128),(R (R Z7843 u47 47) u110 110),(R u128 (R (R Z3313 u96 96) u124 124) 128),(R u128 (R (R Z3313 u96 96) u124 124) 128)⟩⟩,⟨⟨(R u68 Z592 68),(R Z5234 u87 87),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R (R (R Z1604 u79 79) u87 87) u96 96),Z6170,(R (R (R Z1604 u79 79) u87 87) u96 96),(R (R (R Z1604 u79 79) u87 87) u96 96)⟩,⟨Z2661,(R Z7185 u47 47),Z2661,Z2661⟩,Z3593⟩,⟨⟨Z924,(R (R Z5377 u42 42) u106 106),Z924,Z924⟩,⟨(R u68 Z1864 68),Z6450,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2780 117),(R Z7414 u31 31),(R u117 Z2780 117),(R u117 Z2780 117)⟩,Z3789⟩⟩,⟨⟨⟨(R u68 Z167 68),Z4296,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u121 Z1265 121),Z5707,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2216,(R Z6797 u31 31),Z2216,Z2216⟩,⟨(R u57 Z3015 57),(R Z7700 u31 31),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨Z410,(R (R Z4576 u42 42) u106 106),Z410,Z410⟩,⟨(R u60 (R u32 Z1412 32) 60),Z5974,(R u60 (R u32 Z1412 32) 60),(R u60 (R u32 Z1412 32) 60)⟩,⟨Z2454,(R Z6973 u31 31),Z2454,Z2454⟩,Z3353⟩,⟨⟨(R u78 Z686 78),(R (R (R Z5275 u42 42) u87 87) u106 106),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R u65 Z1703 65),Z6246,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2693,(R Z7234 u110 110),Z2693,Z2693⟩,Z3641⟩,⟨⟨(R u4 Z973 4),Z5411,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1931,(R Z6498 u31 31),Z1931,Z1931⟩,⟨(R u53 Z2822 53),(R Z7449 u110 110),(R u53 Z2822 53),(R u53 Z2822 53)⟩,Z3833⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3880,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1023,Z5498,Z1023,Z1023⟩,⟨Z1981,Z6562,Z1981,Z1981⟩,⟨(R u57 Z2916 57),(R Z7503 u31 31),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u65 Z219 65),Z4368,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1322,(R (R Z5759 u42 42) u106 106),Z1322,Z1322⟩,⟨(R u60 Z2248 60),Z6861,(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7754,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z517,Z4668,Z517,Z517⟩,⟨Z1487,Z6054,Z1487,Z1487⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z7019 u47 47),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3460⟩,⟨⟨(R u32 (R u15 Z764 15) 32),Z5325,(R u32 (R u15 Z764 15) 32),(R u32 (R u15 Z764 15) 32)⟩,⟨Z1788,Z6326,Z1788,Z1788⟩,⟨(R u53 Z2731 53),(R Z7280 u47 47),(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3726⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R Z4212 u87 87) u103 103),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u22 Z1101 22),(R (R Z5542 u42 42) u106 106),(R u22 Z1101 22),(R u22 Z1101 22)⟩,⟨Z2070,Z6646,Z2070,Z2070⟩,⟨(R u121 Z2938 121),Z7633,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R (R (R Z333 u79 79) u87 87) u103 103),Z4484,(R (R (R Z333 u79 79) u87 87) u103 103),(R (R (R Z333 u79 79) u87 87) u103 103)⟩,⟨(R Z1363 u31 31),(R (R Z5778 u42 42) u106 106),(R Z1363 u31 31),(R Z1363 u31 31)⟩,⟨(R Z2318 u47 47),(R Z6914 u47 47),(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨(R (R Z3237 u31 31) u47 47),(R (R Z7794 u31 31) u47 47),(R (R Z3237 u31 31) u47 47),(R (R Z3237 u31 31) u47 47)⟩⟩,⟨⟨(R u4 Z563 4),(R (R (R Z5198 u42 42) u87 87) u106 106),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u32 (R u22 Z1515 22) 32),Z6114,(R u32 (R u22 Z1515 22) 32),(R u32 (R u22 Z1515 22) 32)⟩,⟨Z2608,Z7123,Z2608,Z2608⟩,Z3536⟩,⟨⟨(R u22 Z882 22),Z5359,(R u22 Z882 22),(R u22 Z882 22)⟩,⟨(R u4 Z1836 4),Z6402,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2752 117),(R Z7350 u47 47),(R u117 Z2752 117),(R u117 Z2752 117)⟩,Z3758⟩⟩,⟨⟨⟨(R u4 Z155 4),Z4256,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R (R (R Z1230 u86 86) u87 87) u96 96),(R (R Z5663 u42 42) u106 106),(R (R (R Z1230 u86 86) u87 87) u96 96),(R (R (R Z1230 u86 86) u87 87) u96 96)⟩,⟨(R u121 Z2123 121),Z6752,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2981 121),Z7673,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u68 Z371 68),(R Z4552 u103 103),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1389,Z5843,Z1389,Z1389⟩,⟨(R (R Z2370 u14 14) u42 42),Z6947,(R (R Z2370 u14 14) u42 42),(R (R Z2370 u14 14) u42 42)⟩,Z3317⟩,⟨⟨(R u15 Z615 15),(R (R (R (R Z5258 u42 42) u87 87) u103 103) u106 106),(R u15 Z615 15),(R u15 Z615 15)⟩,⟨(R u32 Z1623 32),Z6190,(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨Z2666,Z7194,Z2666,Z2666⟩,Z3613⟩,⟨⟨Z941,Z5386,Z941,Z941⟩,⟨(R u53 Z1883 53),Z6462,(R u53 Z1883 53),(R u53 Z1883 53)⟩,⟨(R u117 Z2785 117),Z7428,(R u117 Z2785 117),(R u117 Z2785 117)⟩,Z3801⟩⟩,⟨⟨⟨(R u68 Z171 68),Z4306,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u121 Z1274 121),(R (R (R Z5711 u42 42) u103 103) u106 106),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2222,Z6821,Z2222,Z2222⟩,⟨(R u121 Z3039 121),Z7706,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4584 u42 42) u106 106),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1441 u96 96),Z5989,(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨Z2472,Z6982,Z2472,Z2472⟩,Z3372⟩,⟨⟨(R u78 Z695 78),(R Z5288 u87 87),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨Z1735,(R Z6258 u31 31),Z1735,Z1735⟩,⟨Z2704,Z7242,Z2704,Z2704⟩,Z3649⟩,⟨⟨(R u4 Z982 4),(R (R Z5444 u42 42) u106 106),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1938,(R Z6518 u110 110),Z1938,Z1938⟩,⟨Z2859,(R Z7456 u31 31),Z2859,Z2859⟩,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3862,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u4 Z990 4),(R Z5462 u103 103),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1951,Z6538,Z1951,Z1951⟩,⟨(R Z2884 u64 64),(R Z7464 u110 110),(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨(R u1 Z176 1),(R Z4328 u103 103),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1288,(R Z5720 u103 103),Z1288,Z1288⟩,⟨Z2230,(R Z6830 u31 31),Z2230,Z2230⟩,⟨(R (R u60 Z3074 60) u64 64),(R Z7719 u110 110),(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨(R u65 Z431 65),Z4596,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1446 u96 96) u124 124),Z6006,(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨(R u128 Z2486 128),(R Z6992 u31 31),(R u128 Z2486 128),(R u128 Z2486 128)⟩,Z3408⟩,⟨⟨(R (R u78 Z703 78) u110 110),(R Z5302 u87 87),(R (R u78 Z703 78) u110 110),(R (R u78 Z703 78) u110 110)⟩,⟨(R Z1760 u106 106),(R Z6282 u47 47),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R Z2716 u124 124),(R Z7259 u31 31),(R Z2716 u124 124),(R Z2716 u124 124)⟩,Z3683⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3885,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u117 Z1067 117),(R (R Z5522 u42 42) u106 106),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2030,(R Z6594 u31 31),Z2030,Z2030⟩,⟨(R u57 Z2922 57),(R (R Z7561 u47 47) u110 110),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u78 Z263 78),Z4388,(R u78 Z263 78),(R u78 Z263 78)⟩,⟨Z1329,(R (R Z5764 u42 42) u106 106),Z1329,Z1329⟩,⟨(R Z2264 u42 42),(R Z6892 u31 31),(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨(R Z3181 u64 64),(R Z7760 u47 47),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z543,Z4688,Z543,Z543⟩,⟨Z1498,Z6070,Z1498,Z1498⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z7034 u47 47),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3493⟩,⟨⟨(R (R Z809 u79 79) u96 96),Z5331,(R (R Z809 u79 79) u96 96),(R (R Z809 u79 79) u96 96)⟩,⟨Z1815,Z6350,Z1815,Z1815⟩,⟨(R u117 Z2738 117),Z7295,(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3733⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z4228 u87 87),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R Z1154 u31 31),(R (R Z5547 u42 42) u106 106),(R Z1154 u31 31),(R Z1154 u31 31)⟩,⟨(R Z2077 u103 103),(R Z6674 u110 110),(R Z2077 u103 103),(R Z2077 u103 103)⟩,⟨(R u121 Z2944 121),(R Z7643 u31 31),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u4 Z341 4),Z4508,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1372,(R (R Z5785 u42 42) u106 106),Z1372,Z1372⟩,⟨Z2336,Z6926,Z2336,Z2336⟩,⟨(R u128 Z3247 128),Z7821,(R u128 Z3247 128),(R u128 Z3247 128)⟩⟩,⟨⟨(R u68 Z580 68),(R Z5210 u87 87),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u78 Z1545 78),Z6130,(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨Z2623,(R Z7160 u47 47),Z2623,Z2623⟩,Z3563⟩,⟨⟨(R Z911 u86 86),(R Z5369 u103 103),(R Z911 u86 86),(R Z911 u86 86)⟩,⟨(R u68 Z1853 68),(R Z6414 u31 31),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 (R u22 Z2757 22) 53),(R (R Z7367 u31 31) u47 47),(R u53 (R u22 Z2757 22) 53),(R u53 (R u22 Z2757 22) 53)⟩,Z3776⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R Z4276 u42 42) u106 106),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1235,(R (R Z5668 u42 42) u106 106),Z1235,Z1235⟩,⟨Z2189,Z6779,Z2189,Z2189⟩,⟨(R u60 (R u57 Z3002 57) 60),(R (R Z7682 u47 47) u110 110),(R u60 (R u57 Z3002 57) 60),(R u60 (R u57 Z3002 57) 60)⟩⟩,⟨⟨(R u68 Z379 68),(R (R Z4563 u42 42) u106 106),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1394,Z5868,Z1394,Z1394⟩,⟨Z2430,Z6963,Z2430,Z2430⟩,Z3331⟩,⟨⟨(R u78 Z635 78),(R (R Z5266 u87 87) u103 103),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R (R u32 Z1632 32) u64 64),Z6210,(R (R u32 Z1632 32) u64 64),(R (R u32 Z1632 32) u64 64)⟩,⟨(R u60 Z2674 60),(R Z7199 u47 47),(R u60 Z2674 60),(R u60 Z2674 60)⟩,Z3619⟩,⟨⟨Z958,Z5399,Z958,Z958⟩,⟨(R u117 Z1907 117),Z6474,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2809 53),Z7437,(R u53 Z2809 53),(R u53 Z2809 53)⟩,Z3826⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3873,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u68 Z1006 68),(R (R Z5468 u42 42) u106 106),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1966,Z6549,Z1966,Z1966⟩,⟨(R u128 Z2899 128),(R Z7475 u110 110),(R u128 Z2899 128),(R u128 Z2899 128)⟩⟩,⟨⟨(R u65 Z206 65),Z4346,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1305,(R Z5741 u103 103),Z1305,Z1305⟩,⟨Z2236,(R Z6836 u47 47),Z2236,Z2236⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7735 u31 31),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R Z464 u42 42),Z4616,(R Z464 u42 42),(R Z464 u42 42)⟩,⟨(R Z1471 u31 31),Z6022,(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨(R u128 Z2490 128),(R Z7004 u31 31),(R u128 Z2490 128),(R u128 Z2490 128)⟩,Z3417⟩,⟨⟨(R u15 Z710 15),Z5313,(R u15 Z710 15),(R u15 Z710 15)⟩,⟨(R Z1764 u106 106),Z6302,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u53 Z2722 53),(R Z7263 u31 31),(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3691⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3966,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u22 Z1081 22),Z5531,(R u22 Z1081 22),(R u22 Z1081 22)⟩,⟨Z2038,(R Z6614 u110 110),Z2038,Z2038⟩,⟨(R u57 Z2929 57),(R Z7579 u31 31),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u15 Z289 15),Z4414,(R u15 Z289 15),(R u15 Z289 15)⟩,⟨Z1336,(R (R Z5769 u42 42) u106 106),Z1336,Z1336⟩,⟨(R Z2290 u106 106),Z6904,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u128 Z3199 128),(R Z7780 u31 31),(R u128 Z3199 128),(R u128 Z3199 128)⟩⟩,⟨⟨(R u4 Z548 4),Z4706,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u32 (R u22 Z1502 22) 32),Z6082,(R u32 (R u22 Z1502 22) 32),(R u32 (R u22 Z1502 22) 32)⟩,⟨Z2581,(R Z7073 u31 31),Z2581,Z2581⟩,Z3505⟩,⟨⟨(R u65 Z843 65),Z5336,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u4 Z1822 4),Z6362,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2744 117),Z7301,(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3739⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4234 u87 87),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u22 Z1186 22),Z5553,(R u22 Z1186 22),(R u22 Z1186 22)⟩,⟨(R Z2081 u103 103),(R Z6694 u110 110),(R Z2081 u103 103),(R Z2081 u103 103)⟩,⟨(R u60 (R u57 Z2948 57) 60),(R Z7655 u31 31),(R u60 (R u57 Z2948 57) 60),(R u60 (R u57 Z2948 57) 60)⟩⟩,⟨⟨(R u4 Z351 4),(R Z4524 u103 103),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1377,Z5809,Z1377,Z1377⟩,⟨(R Z2345 u110 110),Z6934,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨(R u128 Z3298 128),(R Z7834 u47 47),(R u128 Z3298 128),(R u128 Z3298 128)⟩⟩,⟨⟨(R u68 Z587 68),(R Z5217 u87 87),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R (R Z1601 u87 87) u96 96),Z6150,(R (R Z1601 u87 87) u96 96),(R (R Z1601 u87 87) u96 96)⟩,⟨Z2648,Z7180,Z2648,Z2648⟩,Z3575⟩,⟨⟨(R Z916 u86 86),(R (R Z5374 u42 42) u106 106),(R Z916 u86 86),(R Z916 u86 86)⟩,⟨(R u68 Z1860 68),Z6430,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2761 53),(R (R Z7392 u47 47) u110 110),(R u53 Z2761 53),(R u53 Z2761 53)⟩,Z3784⟩⟩,⟨⟨⟨(R u68 Z164 68),Z4284,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u57 Z1248 57),Z5693,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2210 u47 47),Z6787,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u57 Z3012 57),(R Z7697 u31 31),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u1 Z395 1),(R (R Z4572 u42 42) u106 106),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u60 Z1404 60),Z5962,(R u60 Z1404 60),(R u60 Z1404 60)⟩,⟨(R (R Z2451 u79 79) u103 103),(R Z6967 u110 110),(R (R Z2451 u79 79) u103 103),(R (R Z2451 u79 79) u103 103)⟩,Z3341⟩,⟨⟨(R u78 Z681 78),(R (R (R Z5271 u42 42) u87 87) u106 106),(R u78 Z681 78),(R u78 Z681 78)⟩,⟨(R u65 Z1694 65),Z6226,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u60 Z2681 60),Z7227,(R u60 Z2681 60),(R u60 Z2681 60)⟩,Z3635⟩,⟨⟨(R Z968 u87 87),Z5404,(R Z968 u87 87),(R Z968 u87 87)⟩,⟨Z1925,Z6486,Z1925,Z1925⟩,⟨(R u53 Z2819 53),(R Z7444 u31 31),(R u53 Z2819 53),(R u53 Z2819 53)⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3877,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u68 Z1013 68),Z5479,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R Z1974 u110 110),(R Z6557 u47 47),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u128 Z2905 128),(R (R Z7483 u47 47) u110 110),(R u128 Z2905 128),(R u128 Z2905 128)⟩⟩,⟨⟨(R u65 Z213 65),Z4362,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1314,(R (R Z5755 u42 42) u106 106),Z1314,Z1314⟩,⟨Z2240,(R Z6850 u31 31),Z2240,Z2240⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7739 u31 31),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R Z490 u106 106),Z4644,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1476,Z6046,Z1476,Z1476⟩,⟨(R u128 Z2500 128),Z7010,(R u128 Z2500 128),(R u128 Z2500 128)⟩,Z3424⟩,⟨⟨(R (R (R u15 Z730 15) u31 31) u47 47),Z5319,(R (R (R u15 Z730 15) u31 31) u47 47),(R (R (R u15 Z730 15) u31 31) u47 47)⟩,⟨Z1777,(R Z6314 u31 31),Z1777,Z1777⟩,⟨(R u53 Z2726 53),(R Z7274 u110 110),(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3721⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z4198 u87 87),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u22 Z1093 22),(R Z5536 u103 103),(R u22 Z1093 22),(R u22 Z1093 22)⟩,⟨Z2053,Z6634,Z2053,Z2053⟩,⟨(R u121 Z2934 121),Z7595,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R (R Z328 u79 79) u87 87),(R (R Z4474 u42 42) u106 106),(R (R Z328 u79 79) u87 87),(R (R Z328 u79 79) u87 87)⟩,⟨Z1340,(R (R Z5774 u42 42) u106 106),Z1340,Z1340⟩,⟨(R (R Z2294 u106 106) u124 124),Z6910,(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩,⟨(R (R Z3233 u31 31) u64 64),(R (R Z7787 u31 31) u110 110),(R (R Z3233 u31 31) u64 64),(R (R Z3233 u31 31) u64 64)⟩⟩,⟨⟨(R u4 Z557 4),Z4732,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u22 Z1509 22),Z6102,(R u22 Z1509 22),(R u22 Z1509 22)⟩,⟨Z2601,(R Z7079 u47 47),Z2601,Z2601⟩,Z3530⟩,⟨⟨Z859,(R (R Z5353 u42 42) u106 106),Z859,Z859⟩,⟨(R u4 Z1831 4),Z6382,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2749 117),Z7337,(R u117 Z2749 117),(R u117 Z2749 117)⟩,Z3746⟩⟩,⟨⟨⟨(R u4 Z152 4),(R Z4248 u87 87),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u32 (R u22 Z1197 22) 32),(R Z5657 u103 103),(R u32 (R u22 Z1197 22) 32),(R u32 (R u22 Z1197 22) 32)⟩,⟨(R u57 Z2099 57),Z6725,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u57 Z2955 57),Z7661,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u68 Z365 68),(R Z4540 u103 103),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1386,Z5837,Z1386,Z1386⟩,⟨Z2351,Z6940,Z2351,Z2351⟩,⟨(R u128 (R Z3314 u96 96) 128),(R (R Z7849 u47 47) u110 110),(R u128 (R Z3314 u96 96) 128),(R u128 (R Z3314 u96 96) 128)⟩⟩,⟨⟨Z595,(R (R (R Z5248 u42 42) u87 87) u106 106),Z595,Z595⟩,⟨(R u32 Z1617 32),Z6174,(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨Z2662,Z7188,Z2662,Z2662⟩,Z3594⟩,⟨⟨Z935,(R (R Z5378 u42 42) u106 106),Z935,Z935⟩,⟨Z1871,Z6453,Z1871,Z1871⟩,⟨(R u117 Z2781 117),Z7418,(R u117 Z2781 117),(R u117 Z2781 117)⟩,Z3791⟩⟩,⟨⟨⟨(R u68 Z168 68),Z4298,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u121 Z1268 121),(R (R (R Z5708 u42 42) u103 103) u106 106),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2217,Z6800,Z2217,Z2217⟩,⟨(R u121 Z3036 121),(R (R Z7701 u31 31) u110 110),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4581 u42 42) u106 106),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u60 (R u32 Z1413 32) 60),Z5978,(R u60 (R u32 Z1413 32) 60),(R u60 (R u32 Z1413 32) 60)⟩,⟨Z2465,Z6976,Z2465,Z2465⟩,Z3355⟩,⟨⟨(R u78 Z689 78),(R (R (R Z5276 u42 42) u87 87) u106 106),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1706,Z6250,Z1706,Z1706⟩,⟨Z2696,(R Z7235 u47 47),Z2696,Z2696⟩,Z3642⟩,⟨⟨(R u4 Z976 4),Z5417,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1933,Z6502,Z1933,Z1933⟩,⟨(R u117 Z2833 117),(R Z7450 u47 47),(R u117 Z2833 117),(R u117 Z2833 117)⟩,Z3835⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3881,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u53 (R u22 Z1027 22) 53),Z5502,(R u53 (R u22 Z1027 22) 53),(R u53 (R u22 Z1027 22) 53)⟩,⟨Z1984,(R Z6570 u31 31),Z1984,Z1984⟩,⟨(R u57 Z2917 57),Z7506,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z225,Z4374,Z225,Z225⟩,⟨Z1325,(R (R Z5760 u42 42) u106 106),Z1325,Z1325⟩,⟨(R u60 Z2250 60),(R Z6866 u47 47),(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨Z3158,(R Z7755 u110 110),Z3158,Z3158⟩⟩,⟨⟨Z522,Z4676,Z522,Z522⟩,⟨Z1490,Z6058,Z1490,Z1490⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z7023 u110 110),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,Z3462⟩,⟨⟨(R u32 (R u15 Z766 15) 32),Z5326,(R u32 (R u15 Z766 15) 32),(R u32 (R u15 Z766 15) 32)⟩,⟨Z1789,Z6330,Z1789,Z1789⟩,⟨(R u53 Z2732 53),(R Z7284 u47 47),(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3727⟩⟩,⟨⟨⟨Z88,(R (R (R Z4214 u42 42) u87 87) u106 106),Z88,Z88⟩,⟨Z1135,(R (R Z5543 u42 42) u106 106),Z1135,Z1135⟩,⟨Z2071,Z6654,Z2071,Z2071⟩,⟨(R u121 Z2939 121),(R Z7634 u31 31),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z334,Z4491,Z334,Z334⟩,⟨(R Z1364 u31 31),(R (R Z5779 u42 42) u106 106),(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨(R Z2319 u47 47),Z6920,(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨(R u128 Z3243 128),(R Z7800 u47 47),(R u128 Z3243 128),(R u128 Z3243 128)⟩⟩,⟨⟨(R u4 Z564 4),(R Z5199 u87 87),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u22 Z1518 22),Z6118,(R u22 Z1518 22),(R u22 Z1518 22)⟩,⟨Z2609,(R Z7134 u47 47),Z2609,Z2609⟩,Z3538⟩,⟨⟨Z888,Z5362,Z888,Z888⟩,⟨(R u4 Z1837 4),Z6406,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2753,(R Z7353 u31 31),Z2753,Z2753⟩,Z3759⟩⟩,⟨⟨⟨(R u4 Z156 4),Z4266,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R (R Z1231 u86 86) u87 87),(R (R Z5664 u42 42) u106 106),(R (R Z1231 u86 86) u87 87),(R (R Z1231 u86 86) u87 87)⟩,⟨(R u121 Z2125 121),Z6756,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R (R Z2998 u106 106) u124 124),(R Z7674 u110 110),(R (R Z2998 u106 106) u124 124),(R (R Z2998 u106 106) u124 124)⟩⟩,⟨⟨(R u68 Z372 68),(R (R Z4556 u42 42) u106 106),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1390,Z5853,Z1390,Z1390⟩,⟨(R (R Z2371 u14 14) u42 42),Z6953,(R (R Z2371 u14 14) u42 42),(R (R Z2371 u14 14) u42 42)⟩,Z3319⟩,⟨⟨(R u78 Z631 78),(R (R Z5259 u87 87) u103 103),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R (R u32 (R Z1628 u31 31) 32) u64 64),Z6193,(R (R u32 (R Z1628 u31 31) 32) u64 64),(R (R u32 (R Z1628 u31 31) 32) u64 64)⟩,⟨Z2667,Z7195,Z2667,Z2667⟩,Z3614⟩,⟨⟨Z942,Z5388,Z942,Z942⟩,⟨(R u53 Z1885 53),Z6466,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2787 117),Z7429,(R u117 Z2787 117),(R u117 Z2787 117)⟩,Z3803⟩⟩,⟨⟨⟨(R u68 Z172 68),Z4308,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u121 Z1276 121),(R (R (R Z5712 u42 42) u103 103) u106 106),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2223,Z6823,Z2223,Z2223⟩,⟨(R u121 Z3040 121),(R Z7708 u110 110),(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4586 u42 42) u106 106),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1442 u96 96) u124 124),Z5990,(R (R Z1442 u96 96) u124 124),(R (R Z1442 u96 96) u124 124)⟩,⟨(R (R Z2475 u47 47) u64 64),(R Z6983 u31 31),(R (R Z2475 u47 47) u64 64),(R (R Z2475 u47 47) u64 64)⟩,Z3373⟩,⟨⟨(R u78 Z699 78),(R Z5290 u87 87),(R u78 Z699 78),(R u78 Z699 78)⟩,⟨(R Z1736 u42 42),Z6262,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2705,(R Z7245 u47 47),Z2705,Z2705⟩,Z3651⟩,⟨⟨(R u4 Z984 4),Z5452,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1939,Z6526,Z1939,Z1939⟩,⟨Z2878,(R (R Z7457 u31 31) u110 110),Z2878,Z2878⟩,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3864,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u68 Z999 68),(R (R Z5465 u42 42) u106 106),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1954,Z6541,Z1954,Z1954⟩,⟨(R Z2885 u64 64),Z7469,(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u1 Z180 1),(R (R Z4332 u42 42) u106 106),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1299,(R Z5723 u103 103),Z1299,Z1299⟩,⟨Z2233,Z6831,Z2233,Z2233⟩,⟨(R (R u60 Z3075 60) u64 64),(R Z7720 u47 47),(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨Z436,Z4600,Z436,Z436⟩,⟨Z1447,Z6010,Z1447,Z1447⟩,⟨Z2487,(R Z6997 u110 110),Z2487,Z2487⟩,Z3412⟩,⟨⟨(R (R u78 Z704 78) u110 110),(R Z5303 u87 87),(R (R u78 Z704 78) u110 110),(R (R u78 Z704 78) u110 110)⟩,⟨Z1761,Z6286,Z1761,Z1761⟩,⟨(R Z2717 u124 124),(R Z7260 u31 31),(R Z2717 u124 124),(R Z2717 u124 124)⟩,Z3684⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3886,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u117 Z1069 117),Z5525,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2032,Z6602,Z2032,Z2032⟩,⟨(R u57 Z2926 57),Z7567,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u78 Z269 78),Z4396,(R u78 Z269 78),(R u78 Z269 78)⟩,⟨Z1330,(R (R Z5766 u42 42) u106 106),Z1330,Z1330⟩,⟨Z2273,(R Z6898 u47 47),Z2273,Z2273⟩,⟨(R Z3182 u64 64),(R (R Z7763 u47 47) u110 110),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R Z544 u79 79),Z4690,(R Z544 u79 79),(R Z544 u79 79)⟩,⟨Z1499,Z6074,Z1499,Z1499⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7044 u31 31),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3495⟩,⟨⟨(R u1 Z814 1),Z5332,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1816 u103 103),Z6354,(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨(R u117 Z2740 117),Z7296,(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3735⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z4229 u87 87),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R Z1155 u31 31),(R (R Z5549 u42 42) u106 106),(R Z1155 u31 31),(R Z1155 u31 31)⟩,⟨(R Z2078 u103 103),(R Z6678 u47 47),(R Z2078 u103 103),(R Z2078 u103 103)⟩,⟨(R u121 Z2945 121),(R Z7649 u47 47),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u4 Z345 4),(R (R (R Z4514 u42 42) u103 103) u106 106),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1373,(R (R Z5788 u42 42) u106 106),Z1373,Z1373⟩,⟨Z2339,(R Z6928 u110 110),Z2339,Z2339⟩,⟨Z3263,(R Z7824 u47 47),Z3263,Z3263⟩⟩,⟨⟨(R u68 Z581 68),(R (R Z5211 u87 87) u103 103),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R (R Z1548 u86 86) u96 96),Z6138,(R (R Z1548 u86 86) u96 96),(R (R Z1548 u86 86) u96 96)⟩,⟨Z2634,Z7176,Z2634,Z2634⟩,Z3566⟩,⟨⟨(R Z913 u86 86),(R Z5371 u103 103),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨(R u68 Z1854 68),Z6418,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2758 53),(R Z7380 u47 47),(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z3778⟩⟩,⟨⟨⟨(R u68 Z161 68),Z4277,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u57 Z1239 57),(R (R Z5670 u42 42) u106 106),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2193,Z6781,Z2193,Z2193⟩,⟨(R u60 (R u57 Z3003 57) 60),(R Z7685 u47 47),(R u60 (R u57 Z3003 57) 60),(R u60 (R u57 Z3003 57) 60)⟩⟩,⟨⟨Z387,(R (R Z4564 u42 42) u106 106),Z387,Z387⟩,⟨(R u32 Z1395 32),Z5914,(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨Z2433,Z6964,Z2433,Z2433⟩,Z3335⟩,⟨⟨(R Z651 u79 79),(R (R (R Z5268 u42 42) u87 87) u106 106),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R u1 Z1663 1),Z6214,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u60 Z2675 60),Z7216,(R u60 Z2675 60),(R u60 Z2675 60)⟩,Z3620⟩,⟨⟨(R Z964 u87 87),Z5401,(R Z964 u87 87),(R Z964 u87 87)⟩,⟨(R u117 Z1914 117),(R Z6478 u110 110),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2810 53),Z7438,(R u53 Z2810 53),(R u53 Z2810 53)⟩,Z3827⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3874,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u68 Z1008 68),(R (R Z5469 u42 42) u106 106),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R Z1971 u110 110),Z6550,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u128 Z2902 128),(R Z7476 u47 47),(R u128 Z2902 128),(R u128 Z2902 128)⟩⟩,⟨⟨(R u65 Z207 65),Z4348,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1308,(R Z5745 u103 103),Z1308,Z1308⟩,⟨Z2237,(R Z6839 u31 31),Z2237,Z2237⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7736 u31 31),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R (R Z466 u14 14) u42 42),Z4620,(R (R Z466 u14 14) u42 42),(R (R Z466 u14 14) u42 42)⟩,⟨Z1472,Z6030,Z1472,Z1472⟩,⟨(R u128 Z2497 128),(R (R Z7005 u31 31) u110 110),(R u128 Z2497 128),(R u128 Z2497 128)⟩,Z3418⟩,⟨⟨(R u15 Z716 15),(R Z5316 u103 103),(R u15 Z716 15),(R u15 Z716 15)⟩,⟨Z1765,Z6306,Z1765,Z1765⟩,⟨(R u53 Z2723 53),Z7266,(R u53 Z2723 53),(R u53 Z2723 53)⟩,Z3696⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z4190 u87 87),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u22 Z1087 22),(R (R (R Z5532 u42 42) u103 103) u106 106),(R u22 Z1087 22),(R u22 Z1087 22)⟩,⟨Z2040,(R Z6618 u47 47),Z2040,Z2040⟩,⟨(R u121 Z2930 121),Z7581,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u15 Z290 15),Z4418,(R u15 Z290 15),(R u15 Z290 15)⟩,⟨Z1337,(R (R Z5770 u42 42) u106 106),Z1337,Z1337⟩,⟨(R (R Z2291 u106 106) u124 124),Z6906,(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩,⟨(R Z3209 u110 110),(R Z7782 u31 31),(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩,⟨⟨(R u4 Z551 4),Z4708,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u32 Z1504 32),(R Z6086 u110 110),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨Z2582,Z7075,Z2582,Z2582⟩,Z3506⟩,⟨⟨(R u65 Z845 65),Z5338,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u4 Z1825 4),Z6370,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2745 117),(R Z7303 u110 110),(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3741⟩⟩,⟨⟨⟨(R u4 Z145 4),(R Z4238 u87 87),(R u4 Z145 4),(R u4 Z145 4)⟩,⟨(R u32 Z1191 32),Z5568,(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z2082,(R Z6702 u47 47),Z2082,Z2082⟩,⟨(R u60 (R u57 Z2950 57) 60),(R (R Z7656 u31 31) u110 110),(R u60 (R u57 Z2950 57) 60),(R u60 (R u57 Z2950 57) 60)⟩⟩,⟨⟨(R u4 Z352 4),(R Z4532 u103 103),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1379,Z5812,Z1379,Z1379⟩,⟨(R Z2346 u110 110),Z6935,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨(R u128 Z3304 128),(R (R Z7837 u47 47) u110 110),(R u128 Z3304 128),(R u128 Z3304 128)⟩⟩,⟨⟨(R u68 Z589 68),(R Z5220 u87 87),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R (R Z1602 u79 79) u96 96),(R Z6154 u110 110),(R (R Z1602 u79 79) u96 96),(R (R Z1602 u79 79) u96 96)⟩,⟨Z2649,Z7182,Z2649,Z2649⟩,Z3589⟩,⟨⟨Z917,(R (R Z5375 u42 42) u106 106),Z917,Z917⟩,⟨(R u68 Z1862 68),(R Z6434 u110 110),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 (R u22 Z2762 22) 53),Z7404,(R u53 (R u22 Z2762 22) 53),(R u53 (R u22 Z2762 22) 53)⟩,Z3786⟩⟩,⟨⟨⟨(R u68 Z165 68),Z4288,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u57 Z1253 57),Z5694,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R Z2212 u47 47),(R Z6789 u110 110),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u57 Z3013 57),(R Z7698 u31 31),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u1 Z396 1),(R (R Z4573 u42 42) u106 106),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u32 Z1405 32),Z5966,(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨(R (R Z2452 u79 79) u103 103),(R Z6968 u47 47),(R (R Z2452 u79 79) u103 103),(R (R Z2452 u79 79) u103 103)⟩,Z3351⟩,⟨⟨(R u78 Z683 78),(R (R (R Z5272 u42 42) u87 87) u106 106),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u65 Z1698 65),Z6234,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u60 Z2684 60),(R Z7229 u31 31),(R u60 Z2684 60),(R u60 Z2684 60)⟩,Z3637⟩,⟨⟨(R Z969 u87 87),Z5407,(R Z969 u87 87),(R Z969 u87 87)⟩,⟨Z1928,Z6493,Z1928,Z1928⟩,⟨(R u53 Z2820 53),Z7447,(R u53 Z2820 53),(R u53 Z2820 53)⟩,Z3831⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3878,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u68 Z1015 68),Z5486,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R Z1975 u110 110),(R Z6558 u47 47),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨Z2908,(R Z7486 u47 47),Z2908,Z2908⟩⟩,⟨⟨(R u65 Z214 65),Z4364,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1316,(R (R Z5756 u42 42) u106 106),Z1316,Z1316⟩,⟨Z2241,Z6858,Z2241,Z2241⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7746,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨Z493,Z4652,Z493,Z493⟩,⟨Z1481,Z6050,Z1481,Z1481⟩,⟨(R Z2502 u110 110),(R Z7013 u47 47),(R Z2502 u110 110),(R Z2502 u110 110)⟩,Z3427⟩,⟨⟨(R (R (R u15 Z731 15) u31 31) u47 47),Z5320,(R (R (R u15 Z731 15) u31 31) u47 47),(R (R (R u15 Z731 15) u31 31) u47 47)⟩,⟨Z1782,Z6318,Z1782,Z1782⟩,⟨(R u53 Z2728 53),(R Z7275 u47 47),(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3722⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R Z4210 u87 87) u103 103),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u22 Z1098 22),(R Z5538 u103 103),(R u22 Z1098 22),(R u22 Z1098 22)⟩,⟨Z2056,(R Z6638 u110 110),Z2056,Z2056⟩,⟨(R u121 Z2936 121),(R Z7615 u47 47),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R (R Z329 u79 79) u103 103),(R (R Z4475 u42 42) u106 106),(R (R Z329 u79 79) u103 103),(R (R Z329 u79 79) u103 103)⟩,⟨Z1341,(R (R Z5775 u42 42) u106 106),Z1341,Z1341⟩,⟨Z2295,Z6911,Z2295,Z2295⟩,⟨(R (R (R Z3234 u31 31) u47 47) u64 64),(R (R Z7788 u31 31) u47 47),(R (R (R Z3234 u31 31) u47 47) u64 64),(R (R (R Z3234 u31 31) u47 47) u64 64)⟩⟩,⟨⟨(R u4 Z560 4),(R Z5196 u87 87),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u32 (R u22 Z1511 22) 32),Z6106,(R u32 (R u22 Z1511 22) 32),(R u32 (R u22 Z1511 22) 32)⟩,⟨Z2602,(R Z7109 u31 31),Z2602,Z2602⟩,Z3531⟩,⟨⟨Z864,Z5356,Z864,Z864⟩,⟨(R u4 Z1833 4),(R Z6386 u110 110),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2750 117),(R Z7339 u110 110),(R u117 Z2750 117),(R u117 Z2750 117)⟩,Z3749⟩⟩,⟨⟨⟨(R u4 Z153 4),(R Z4250 u87 87),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u32 Z1200 32),(R Z5659 u103 103),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R u57 Z2102 57),Z6742,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 Z2977 121),(R Z7663 u110 110),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4546 u103 103),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1387,Z5838,Z1387,Z1387⟩,⟨Z2356,(R Z6942 u110 110),Z2356,Z2356⟩,(R u128 (R (R Z3315 u96 96) u124 124) 128)⟩,⟨⟨Z599,(R Z5254 u87 87),Z599,Z599⟩,⟨(R u32 Z1618 32),Z6178,(R u32 Z1618 32),(R u32 Z1618 32)⟩,⟨Z2663,Z7191,Z2663,Z2663⟩,Z3595⟩,⟨⟨Z938,(R (R Z5380 u42 42) u106 106),Z938,Z938⟩,⟨(R u53 Z1874 53),Z6454,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2782 117),Z7424,(R u117 Z2782 117),(R u117 Z2782 117)⟩,Z3793⟩⟩,⟨⟨⟨(R u68 Z169 68),Z4299,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u121 Z1270 121),(R (R (R Z5709 u42 42) u103 103) u106 106),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2219,Z6812,Z2219,Z2219⟩,⟨(R u121 Z3037 121),(R (R Z7702 u31 31) u47 47),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4582 u42 42) u106 106),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1422,Z5982,Z1422,Z1422⟩,⟨Z2467,(R Z6978 u110 110),Z2467,Z2467⟩,Z3357⟩,⟨⟨(R u78 Z690 78),(R Z5281 u87 87),(R u78 Z690 78),(R u78 Z690 78)⟩,⟨Z1712,Z6253,Z1712,Z1712⟩,⟨Z2698,(R Z7239 u31 31),Z2698,Z2698⟩,Z3644⟩,⟨⟨(R u4 Z978 4),(R (R Z5421 u42 42) u106 106),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1935,Z6510,Z1935,Z1935⟩,⟨(R u117 Z2834 117),(R Z7454 u31 31),(R u117 Z2834 117),(R u117 Z2834 117)⟩,Z3837⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3882,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u53 (R u22 Z1032 22) 53),Z5505,(R u53 (R u22 Z1032 22) 53),(R u53 (R u22 Z1032 22) 53)⟩,⟨(R Z2001 u47 47),(R Z6578 u31 31),(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u57 Z2918 57),Z7510,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z228,(R Z4380 u103 103),Z228,Z228⟩,⟨Z1326,(R (R Z5761 u42 42) u106 106),Z1326,Z1326⟩,⟨(R u60 Z2252 60),(R Z6871 u47 47),(R u60 Z2252 60),(R u60 Z2252 60)⟩,⟨Z3175,(R Z7756 u47 47),Z3175,Z3175⟩⟩,⟨⟨Z529,Z4678,Z529,Z529⟩,⟨Z1495,Z6061,Z1495,Z1495⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z7024 u47 47),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,Z3465⟩,⟨⟨(R u32 (R u15 Z768 15) 32),Z5328,(R u32 (R u15 Z768 15) 32),(R u32 (R u15 Z768 15) 32)⟩,⟨Z1799,(R Z6334 u110 110),Z1799,Z1799⟩,⟨(R u53 Z2735 53),(R (R Z7287 u47 47) u110 110),(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3729⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R (R (R Z4216 u42 42) u87 87) u106 106),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R Z1150 u31 31),(R (R Z5544 u42 42) u106 106),(R Z1150 u31 31),(R Z1150 u31 31)⟩,⟨Z2072,(R Z6658 u110 110),Z2072,Z2072⟩,⟨(R u121 Z2940 121),Z7638,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u4 Z335 4),Z4496,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R Z1367 u31 31),(R (R Z5781 u42 42) u106 106),(R Z1367 u31 31),(R Z1367 u31 31)⟩,⟨Z2320,Z6921,Z2320,Z2320⟩,⟨(R u128 Z3244 128),(R Z7805 u47 47),(R u128 Z3244 128),(R u128 Z3244 128)⟩⟩,⟨⟨(R u4 Z566 4),(R Z5204 u87 87),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u78 Z1532 78),Z6122,(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨Z2610,(R Z7138 u31 31),Z2610,Z2610⟩,Z3539⟩,⟨⟨Z892,(R (R (R Z5363 u42 42) u103 103) u106 106),Z892,Z892⟩,⟨(R u4 Z1838 4),Z6407,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2754 53),(R Z7364 u31 31),(R u53 Z2754 53),(R u53 Z2754 53)⟩,Z3761⟩⟩,⟨⟨⟨(R u4 Z157 4),(R Z4270 u103 103),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R (R (R Z1232 u86 86) u87 87) u96 96),(R (R Z5665 u42 42) u106 106),(R (R (R Z1232 u86 86) u87 87) u96 96),(R (R (R Z1232 u86 86) u87 87) u96 96)⟩,⟨(R u121 Z2126 121),Z6758,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z2999,(R Z7675 u47 47),Z2999,Z2999⟩⟩,⟨⟨(R u68 Z373 68),(R (R Z4560 u42 42) u106 106),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1391,Z5855,Z1391,Z1391⟩,⟨(R Z2372 u14 14),Z6957,(R Z2372 u14 14),(R Z2372 u14 14)⟩,Z3323⟩,⟨⟨(R u78 Z632 78),(R (R Z5260 u87 87) u103 103),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R (R u32 (R Z1629 u31 31) 32) u64 64),Z6194,(R (R u32 (R Z1629 u31 31) 32) u64 64),(R (R u32 (R Z1629 u31 31) 32) u64 64)⟩,⟨(R u60 Z2668 60),Z7196,(R u60 Z2668 60),(R u60 Z2668 60)⟩,Z3615⟩,⟨⟨Z943,Z5391,Z943,Z943⟩,⟨(R u53 Z1887 53),Z6469,(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨Z2806,(R Z7430 u110 110),Z2806,Z2806⟩,Z3806⟩⟩,⟨⟨⟨(R u68 Z173 68),Z4310,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u121 Z1277 121),(R (R (R Z5713 u42 42) u103 103) u106 106),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2224,(R Z6825 u110 110),Z2224,Z2224⟩,⟨(R u121 Z3041 121),Z7712,(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4587 u42 42) u106 106),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1443 u96 96) u124 124),(R Z5994 u31 31),(R (R Z1443 u96 96) u124 124),(R (R Z1443 u96 96) u124 124)⟩,⟨(R (R Z2477 u47 47) u64 64),Z6985,(R (R Z2477 u47 47) u64 64),(R (R Z2477 u47 47) u64 64)⟩,Z3375⟩,⟨⟨(R (R u78 Z700 78) u110 110),(R Z5294 u87 87),(R (R u78 Z700 78) u110 110),(R (R u78 Z700 78) u110 110)⟩,⟨(R Z1738 u42 42),Z6270,(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨(R Z2713 u124 124),(R Z7248 u31 31),(R Z2713 u124 124),(R Z2713 u124 124)⟩,Z3675⟩,⟨⟨(R u4 Z986 4),Z5453,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1941,(R Z6533 u31 31),Z1941,Z1941⟩,⟨(R Z2880 u64 64),(R (R Z7458 u31 31) u47 47),(R Z2880 u64 64),(R Z2880 u64 64)⟩,Z3859⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27771 ok27771)
