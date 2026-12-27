import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s21576 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 8265123228703135580212) (lf 90117) (lf 90117)) (node (lf 3959808043) (lf 1022431475628900388) (lf 3959808043) (lf 3959808043)) (node (lf 981902380672499858) (lf 7674638256163890004000) (lf 981902380672499858) (lf 981902380672499858)) (lf 7919698008)) (node (node (lf 1812045835) (lf 8265123232001670463546) (lf 1812045835) (lf 1812045835)) (node (lf 6936804533563976614036) (lf 78074720927756) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1126021967331868874) (lf 936849883737489464) (lf 1126021967331868874) (lf 1126021967331868874)) (lf 3277145)) (node (node (lf 10182981059645284720644) (lf 1080987063388209230) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 3758489632) (lf 104463134851086) (lf 3758489632) (lf 3758489632)) (lf 4353927054535982596166) (lf 117656804573268)) (node (node (lf 1812127759) (lf 1022435872064864268) (lf 1812127759) (lf 1812127759)) (node (lf 13758980291) (lf 720658409925640214) (lf 13758980291) (lf 13758980291)) (lf 7449927759) (lf 119852807864366))) (node (node (node (lf 1204363) (lf 9371864823832450269238) (lf 1204363) (lf 1204363)) (node (lf 1450033) (lf 1022425978875985968) (lf 1450033) (lf 1450033)) (node (lf 531473140380483606) (lf 107762877497376) (lf 531473140380483606) (lf 531473140380483606)) (lf 1148555360443547838)) (node (node (lf 918813498284261508) (lf 963882476215320652) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 135802102669463) (lf 14899314700) (lf 135802102669463) (lf 135802102669463)) (node (lf 140202833862875) (lf 15570796648) (lf 140202833862875) (lf 140202833862875)) (lf 8926167086)) (node (node (lf 3825410071) (lf 1080983764853276756) (lf 3825410071) (lf 3825410071)) (node (lf 97926681079912863791333380) (lf 9530212366) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 7584161893) (lf 1008926172358901850)) (node (node (lf 6778331173) (lf 15234875406) (lf 6778331173) (lf 6778331173)) (node (lf 130306155323589) (lf 12617695254) (lf 130306155323589) (lf 130306155323589)) (lf 132507057856689) (lf 1035945568885194798))) (node (node (node (lf 122887) (lf 9371927874227233570870) (lf 122887) (lf 122887)) (node (lf 3959857203) (lf 15235252316) (lf 3959857203) (lf 3959857203)) (node (lf 8191327264458147414166) (lf 12617809956) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3227925)) (node (node (lf 5436088337) (lf 8855401037858544992332) (lf 5436088337) (lf 5436088337)) (node (lf 466985) (lf 855768601125404686) (lf 466985) (lf 466985)) (node (lf 436899747296051232) (lf 13288308806) (lf 436899747296051232) (lf 436899747296051232)) (lf 1144013270325116980)) (node (node (lf 14563942553) (lf 9371927891819419615318) (lf 14563942553) (lf 14563942553)) (node (lf 127008023044291) (lf 720657310414012436) (lf 127008023044291) (lf 127008023044291)) (lf 1080992018976014504) (lf 98961684070446)) (node (node (lf 127005875314855) (lf 1022401787874983958) (lf 127005875314855) (lf 127005875314855)) (node (lf 53331750412365) (lf 14899396630) (lf 53331750412365) (lf 53331750412365)) (lf 2056437) (lf 819754093865517108))) (node (node (node (lf 1253511) (lf 1008908577555464250) (lf 1253511) (lf 1253511)) (node (lf 1482805) (lf 124808529150032) (lf 1482805) (lf 1482805)) (node (lf 123709622509721) (lf 114361021104176) (lf 123709622509721) (lf 123709622509721)) (lf 3350935)) (node (node (lf 3422724115) (lf 123151745450062) (lf 3422724115) (lf 3422724115)) (node (lf 9224227824150620029098) (lf 91268994875406) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 1876069) (lf 1144016568860000314)) (node (node (lf 10403094669) (lf 9371981937213971415130) (lf 10403094669) (lf 10403094669)) (node (lf 7047159881) (lf 108861583835156) (lf 7047159881) (lf 7047159881)) (lf 1958059) (lf 981886979388424238)) (node (node (lf 7046832169) (lf 1044959918455324698) (lf 7046832169) (lf 7046832169)) (node (lf 1080987069898653896) (lf 12751945754) (lf 1080987069898653896) (lf 1080987069898653896)) (lf 974935) (lf 7896125296833490157620)))) (node (node (node (node (lf 548875) (lf 8855473082258443518004) (lf 548875) (lf 548875)) (node (lf 12550758539) (lf 15235055652) (lf 12550758539) (lf 12550758539)) (node (lf 51133264076821) (lf 828750298540867616) (lf 51133264076821) (lf 51133264076821)) (lf 2089211)) (node (node (lf 11476770955) (lf 9371927876426256826426) (lf 11476770955) (lf 11476770955)) (node (lf 9002857884217955877012) (lf 999887087601975308) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9224371956382669815962) (lf 122058139467832) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3285391)) (node (node (lf 5838921751) (lf 1144039658134208590) (lf 5838921751) (lf 5838921751)) (node (lf 13356277955) (lf 882783598464761870) (lf 13356277955) (lf 13356277955)) (lf 131407277777063) (lf 123154362794068)) (node (node (lf 15100813465) (lf 15234859020) (lf 15100813465) (lf 15100813465)) (node (lf 14698504331) (lf 747680007689912342) (lf 14698504331) (lf 14698504331)) (lf 7449731119) (lf 131948912164910))) (node (node (node (lf 1597587) (lf 1026920777310126134) (lf 1597587) (lf 1597587)) (node (lf 401449) (lf 1044959919931719728) (lf 401449) (lf 401449)) (node (lf 122610110881991) (lf 972865486616985632) (lf 122610110881991) (lf 122610110881991)) (lf 3178761)) (node (node (lf 79174434898054) (lf 1144026463994495052) (lf 79174434898054) (lf 79174434898054)) (node (lf 105015642742935) (lf 5903624714399380570126) (lf 105015642742935) (lf 105015642742935)) (node (lf 1144037465621479638) (lf 14899724380) (lf 1144037465621479638) (lf 1144037465621479638)) (lf 123154362794030)) (node (node (lf 5972893717) (lf 1080987063388209236) (lf 5972893717) (lf 5972893717)) (node (lf 125907840344261) (lf 5682272796012252938260) (lf 125907840344261) (lf 125907840344261)) (lf 7584161865) (lf 1035951068658057312)) (node (node (lf 125906229436579) (lf 1022405086275698708) (lf 125906229436579) (lf 125906229436579)) (node (lf 1062963875027697860) (lf 882787996511272982) (lf 1062963875027697860) (lf 1062963875027697860)) (lf 1085498367919587504) (lf 1080983764853276718))) (node (node (node (lf 1171591) (lf 9372026953419035902006) (lf 1171591) (lf 1171591)) (node (lf 3959840787) (lf 2056380) (lf 3959840787) (lf 3959840787)) (node (lf 9076798001593970114710) (lf 11006607396) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3162391)) (node (node (lf 11879456911) (lf 8486484170782192386124) (lf 11879456911) (lf 11879456911)) (node (lf 101717040857256) (lf 999883789201260558) (lf 101717040857256) (lf 101717040857256)) (node (lf 123709622460577) (lf 13959397456) (lf 123709622460577) (lf 123709622460577)) (lf 963870384875814966)) (node (node (lf 6107389979) (lf 9371972927815693402198) (lf 6107389979) (lf 6107389979)) (node (lf 1035945575462789254) (lf 96766955749396) (lf 1035945575462789254) (lf 1035945575462789254)) (lf 811083) (lf 918834384642424878)) (node (node (lf 8486322021408760414342) (lf 1022431474689376278) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 62128917192781) (lf 7674566195271317061658) (lf 62128917192781) (lf 62128917192781)) (lf 2023651) (lf 8486322028001467220020))) (node (node (node (lf 1253509) (lf 1144016568389845050) (lf 1253509) (lf 1253509)) (node (lf 30789882642452) (lf 124809066020952) (lf 30789882642452) (lf 30789882642452)) (node (lf 119311374549144) (lf 14899609648) (lf 119311374549144) (lf 119311374549144)) (lf 3342661)) (node (node (lf 10403094675) (lf 139646433132622) (lf 10403094675) (lf 10403094675)) (node (lf 9224227823600260169882) (lf 96766553096206) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 55531914428452) (lf 963882479503720524)) (node (node (lf 12684894357) (lf 1022398488668962828) (lf 12684894357) (lf 12684894357)) (node (lf 15638012103) (lf 9932865556) (lf 15638012103) (lf 15638012103)) (lf 2056363) (lf 1080966172666970158)) (node (node (lf 12416524455) (lf 1022418281220735008) (lf 12416524455) (lf 12416524455)) (node (lf 1080987069898621072) (lf 108861986488346) (lf 1080987069898621072) (lf 1080987069898621072)) (lf 8523800631) (lf 1080962874132250676)))) (node (node (node (node (lf 1138821) (lf 837769591886659638) (lf 1138821) (lf 1138821)) (node (lf 3221569548) (lf 1022431475763118118) (lf 3221569548) (lf 3221569548)) (node (lf 414379549934632980) (lf 12617777184) (lf 414379549934632980) (lf 414379549934632980)) (lf 8523792494)) (node (node (lf 13624270987) (lf 9371954898024021098554) (lf 13624270987) (lf 13624270987)) (node (lf 31339772698647) (lf 7674674273965792755724) (lf 31339772698647) (lf 31339772698647)) (node (lf 51133398294605) (lf 1556668) (lf 51133398294605) (lf 51133398294605)) (lf 98964972404782)) (node (node (lf 118209782145171) (lf 981902372551442516) (lf 118209782145171) (lf 118209782145171)) (node (lf 14161600707) (lf 108861181181966) (lf 14161600707) (lf 14161600707)) (lf 9076870068535266394310) (lf 139646903238740)) (node (node (lf 3422871587) (lf 1022405085873045518) (lf 3422871587) (lf 3422871587)) (node (lf 44535388872717) (lf 846777895082197014) (lf 44535388872717) (lf 44535388872717)) (lf 1974385) (lf 123151745450030))) (node (node (node (lf 172037) (lf 1080963973643927606) (lf 172037) (lf 172037)) (node (lf 11879645328) (lf 1022431476971077688) (lf 11879645328) (lf 11879645328)) (node (lf 122609976631495) (lf 10738171936) (lf 122609976631495) (lf 122609976631495)) (lf 3293449)) (node (node (lf 1140973581) (lf 1026932871938080844) (lf 1140973581) (lf 1140973581)) (node (lf 9076653869361651925142) (lf 81373390077966) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1843297) (lf 8560181070686570725444) (lf 1843297) (lf 1843297)) (lf 125353386082350)) (node (node (lf 10268893333) (lf 1144039658134208596) (lf 10268893333) (lf 10268893333)) (node (lf 1026932878448541828) (lf 675621314140225556) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 132506789404841) (lf 1080989263955099748)) (node (node (lf 8412526037914533249156) (lf 1022418280415428628) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1062962225558880396) (lf 999913476552523798) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 1085497268139327664) (lf 1144037459110920238))) (node (node (node (lf 139271) (lf 8043699252721969889338) (lf 139271) (lf 139271)) (node (lf 12148170915) (lf 15235317828) (lf 12148170915) (lf 12148170915)) (node (lf 6510288983) (lf 14899527718) (lf 6510288983) (lf 6510288983)) (lf 3195173)) (node (node (lf 14026940557) (lf 8486529206778466173004) (lf 14026940557) (lf 14026940557)) (node (lf 101716906541208) (lf 7231844330904412749838) (lf 101716906541208) (lf 101716906541208)) (node (lf 123709555343520) (lf 14899937368) (lf 123709555343520) (lf 123709555343520)) (lf 1144014369836744758)) (node (node (lf 14698111115) (lf 8412724223781565628506) (lf 14698111115) (lf 14698111115)) (node (lf 5436416071) (lf 101165002326036) (lf 5436416071) (lf 5436416071)) (lf 1958125) (lf 981884780365135918)) (node (node (lf 2751782949) (lf 1022405086678351898) (lf 2751782949) (lf 2751782949)) (node (lf 101553901350691461164236816) (lf 87971265249306) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (lf 1859763) (lf 837768492375031860))) (node (node (node (lf 1384593) (lf 1035930175722389562) (lf 1384593) (lf 1384593)) (node (lf 103915996995733) (lf 15235481688) (lf 103915996995733) (lf 103915996995733)) (node (lf 50583642456138) (lf 12617973816) (lf 50583642456138) (lf 50583642456138)) (lf 3342663)) (node (node (lf 12013723795) (lf 1035945568885194830) (lf 12013723795) (lf 12013723795)) (node (lf 12819316918) (lf 104466222268430) (lf 12819316918) (lf 12819316918)) (lf 134705812644005) (lf 9060384846)) (node (node (lf 87971266199692) (lf 1022407284762116108) (lf 87971266199692) (lf 87971266199692)) (node (lf 14564335817) (lf 7674539171474529533974) (lf 14564335817) (lf 14564335817)) (lf 16175177933) (lf 963882476215304238)) (node (node (lf 15637749925) (lf 1022431475360464928) (lf 15637749925) (lf 15637749925)) (node (lf 6107603027) (lf 118757591285786) (lf 6107603027) (lf 6107603027)) (lf 17114783975) (lf 1008905279020630068)))) (node (node (node (node (lf 1138823) (lf 7896125297933001785398) (lf 1138823) (lf 1138823)) (node (lf 4058499894839557275662) (lf 15235072038) (lf 4058499894839557275662) (lf 4058499894839557275662)) (node (lf 1761367) (lf 12751994912) (lf 1761367) (lf 1761367)) (lf 8523792494)) (node (node (lf 1155085) (lf 8855473085556978401338) (lf 1155085) (lf 1155085)) (node (lf 105015777091751) (lf 107761535320076) (lf 105015777091751) (lf 105015777091751)) (node (lf 6510321741) (lf 14497054808) (lf 6510321741) (lf 6510321741)) (lf 112155286683653)) (node (node (lf 963870385950048390) (lf 1144031961552699476) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 55531042021443) (lf 999917874062229518) (lf 55531042021443) (lf 55531042021443)) (lf 62129454243941) (lf 1026938369496236039)) (node (node (lf 11476983971) (lf 1022425976594284558) (lf 11476983971) (lf 11476983971)) (node (lf 414375151351185420) (lf 104466222333974) (lf 414375151351185420) (lf 414375151351185420)) (lf 62129789599792) (lf 139646433132590))) (node (node (node (lf 1220741) (lf 8855401025763917086774) (lf 1220741) (lf 1220741)) (node (lf 131953274978448) (lf 15235219512) (lf 131953274978448) (lf 131953274978448)) (node (lf 122609976533143) (lf 6789194542823244169252) (lf 122609976533143) (lf 122609976533143)) (lf 3260685)) (node (node (lf 2214731789) (lf 8043744298613848326220) (lf 2214731789) (lf 2214731789)) (node (lf 3825655861) (lf 7674521152677973508110) (lf 3825655861) (lf 3825655861)) (node (lf 53332287299617) (lf 13154091076) (lf 53332287299617) (lf 53332287299617)) (lf 139646903238702)) (node (node (lf 10805780629) (lf 8265123247394833252438) (lf 10805780629) (lf 10805780629)) (node (lf 56630687948871) (lf 693635712649740308) (lf 56630687948871) (lf 56630687948871)) (lf 1080992019110461608) (lf 1144040758115811430)) (node (node (lf 56628540203047) (lf 1022435872601735188) (lf 56628540203047) (lf 56628540203047)) (node (lf 44535523106831) (lf 118757322850326) (lf 44535523106831) (lf 44535523106831)) (lf 811059) (lf 1144040757645852718))) (node (node (node (lf 598033) (lf 9371864826031473524794) (lf 598033) (lf 598033)) (node (lf 12282388627) (lf 124809469542470) (lf 12282388627) (lf 12282388627)) (node (lf 6510288969) (lf 104465416552496) (lf 6510288969) (lf 6510288969)) (lf 3227943)) (node (node (lf 7674638256168252850316) (lf 9371981929517390020684) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 3959767066) (lf 87970459942926) (lf 3959767066) (lf 3959767066)) (node (lf 1876195) (lf 15571075176) (lf 1876195) (lf 1876195)) (lf 963872583899070522)) (node (node (lf 981886983751221386) (lf 8486529214475047567450) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 5973286981) (lf 12617678868) (lf 5973286981) (lf 5973286981)) (lf 1941675) (lf 918836583665713198)) (node (node (lf 3288670245) (lf 124807187480602) (lf 3288670245) (lf 3288670245)) (node (lf 123709085556881) (lf 103364428529690) (lf 123709085556881) (lf 123709085556881)) (lf 16443539636) (lf 8486340042399976734772))) (node (node (node (lf 1646761) (lf 8265105217603160948794) (lf 1646761) (lf 1646761)) (node (lf 134702591025317) (lf 127558584352872) (lf 134702591025317) (lf 134702591025317)) (node (lf 50033282596890) (lf 7969876246530466807864) (lf 50033282596890) (lf 50033282596890)) (lf 3342673)) (node (node (lf 7748434236364146507923) (lf 1026940568519524430) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3825606689) (lf 882809990099271694) (lf 3825606689) (lf 3825606689)) (lf 8707908163813707907236) (lf 126452897726542)) (node (node (lf 103364831641740) (lf 124807187365900) (lf 103364831641740) (lf 103364831641740)) (node (lf 5302231115) (lf 6789122477532624715798) (lf 5302231115) (lf 5302231115)) (lf 8523751535) (lf 1080976068271767598)) (node (node (lf 1400875) (lf 1044959918857977888) (lf 1400875) (lf 1400875)) (node (lf 14430134467) (lf 14899429402) (lf 14430134467) (lf 14430134467)) (lf 16577781943) (lf 1144013269855010868))))) (node (node (node (node (node (lf 90119) (lf 8855419039062914973748) (lf 90119) (lf 90119)) (node (lf 3154468875) (lf 1022435873675477028) (lf 3154468875) (lf 3154468875)) (node (lf 48933972369477) (lf 999895885037305888) (lf 48933972369477) (lf 48933972369477)) (lf 7919697976)) (node (node (lf 1812062219) (lf 8412697184591615311930) (lf 1812062219) (lf 1812062219)) (node (lf 9002857885867424759972) (lf 7231790286609372577804) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1126021967331868826) (lf 114361557975096) (lf 1126021967331868826) (lf 1126021967331868826)) (lf 3342681)) (node (node (lf 12147957909) (lf 1144037459110920270) (lf 12147957909) (lf 12147957909)) (node (lf 3758489632) (lf 122058542530574) (lf 3758489632) (lf 3758489632)) (lf 4353927054535982596134) (lf 119855827861588)) (node (node (lf 2147663886) (lf 124803965747212) (lf 2147663886) (lf 2147663886)) (node (lf 14698520779) (lf 999887088273063958) (lf 14698520779) (lf 14698520779)) (lf 7449927727) (lf 123151745400878))) (node (node (node (lf 1335435) (lf 963870381587415094) (lf 1335435) (lf 1335435)) (node (lf 401455) (lf 1022431476434206768) (lf 401455) (lf 401455)) (node (lf 531472590289027094) (lf 7969885240535582031904) (lf 531472590289027094) (lf 531472590289027094)) (lf 1148555359906676926)) (node (node (lf 1171471) (lf 981896874993238092) (lf 1171471) (lf 1171471)) (node (lf 105015642841255) (lf 127552744914956) (lf 105015642841255) (lf 105015642841255)) (node (lf 140202833862871) (lf 122059079794758) (lf 140202833862871) (lf 140202833862871)) (lf 9060384814)) (node (node (lf 5972893719) (lf 1144034160575987796) (lf 5972893719) (lf 5972893719)) (node (lf 97926681115941660810297348) (lf 1044957168870948878) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 62129454227497) (lf 1035947770123173978)) (node (node (lf 6778429477) (lf 16845488142) (lf 6778429477) (lf 6778429477)) (node (lf 114912724033677) (lf 122058542596118) (lf 114912724033677) (lf 114912724033677)) (lf 132507057660081) (lf 1080981565829988398))) (node (node (node (lf 188423) (lf 8855446061760190873654) (lf 188423) (lf 188423)) (node (lf 3557187603) (lf 15235530940) (lf 3557187603) (lf 3557187603)) (node (lf 9076798002144061571222) (lf 104464611246116) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3277077)) (node (node (lf 5436219409) (lf 9371909871923351961676) (lf 5436219409) (lf 5436219409)) (node (lf 466969) (lf 7231817309306648477710) (lf 466969) (lf 466969)) (node (lf 123710025179345) (lf 14899789894) (lf 123710025179345) (lf 123710025179345)) (lf 837769595174993974)) (node (node (lf 14564139161) (lf 8855446079352376918102) (lf 14564139161) (lf 14564139161)) (node (lf 963880284776317062) (lf 999887088138846228) (lf 963880284776317062) (lf 963880284776317062)) (lf 909411) (lf 1008905279020367918)) (node (node (lf 127005875298467) (lf 1022405086409916438) (lf 127005875298467) (lf 127005875298467)) (node (lf 62127843434573) (lf 127553416003606) (lf 62127843434573) (lf 62127843434573)) (lf 2007267) (lf 7896026217641687826484))) (node (node (node (lf 1384583) (lf 1026922976333381690) (lf 1384583) (lf 1384583)) (node (lf 31339638464533) (lf 124809469624400) (lf 31339638464533) (lf 31339638464533)) (node (lf 123159866687688) (lf 999917876343930928) (lf 123159866687688) (lf 123159866687688)) (lf 3195205)) (node (node (lf 1812127763) (lf 125351037141070) (lf 1812127763) (lf 1812127763)) (node (lf 9224227824150620029082) (lf 855780695753490446) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 57731139018789) (lf 1144016568994218042)) (node (node (lf 12684845205) (lf 9372026973210245202010) (lf 12684845205) (lf 12684845205)) (node (lf 13490512069) (lf 936830092528189460) (lf 13490512069) (lf 13490512069)) (lf 1859787) (lf 1008908577555300398)) (node (node (lf 7046897705) (lf 1022407286104293408) (lf 7046897705) (lf 7046897705)) (node (lf 1008921229187940496) (lf 7969876230037792391194) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 974903) (lf 9371864822732938641460)))) (node (node (node (node (lf 286739) (lf 9372026952319524274228) (lf 286739) (lf 286739)) (node (lf 102266058326154) (lf 1022413883576811558) (lf 102266058326154) (lf 102266058326154)) (node (lf 48933972254741) (lf 999900283083882528) (lf 48933972254741) (lf 48933972254741)) (lf 2056411)) (node (node (lf 13624254603) (lf 8412724206189379584058) (lf 13624254603) (lf 13624254603)) (node (lf 9002857885867424645268) (lf 87970325725196) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 53332555817045) (lf 12348784696) (lf 53332555817045) (lf 53332555817045)) (lf 3252619)) (node (node (lf 84023517546404981246148614) (lf 1080990361923141710) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 13624713411) (lf 999906878945787918) (lf 13624713411) (lf 13624713411)) (lf 128108608413863) (lf 125351037140999)) (node (node (lf 15100813457) (lf 1022398488803180558) (lf 15100813457) (lf 15100813457)) (node (lf 981896882577490058) (lf 855780696290361366) (lf 981896882577490058) (lf 981896882577490058)) (lf 16175194343) (lf 139646433083438))) (node (node (node (lf 1597603) (lf 1080963973643878454) (lf 1597603) (lf 1597603)) (node (lf 401425) (lf 15235153968) (lf 401425) (lf 401425)) (node (lf 122610110881943) (lf 118757993938976) (lf 122610110881943) (lf 122610110881943)) (lf 3211529)) (node (node (lf 9664848006) (lf 963882476215369804) (lf 9664848006) (lf 9664848006)) (node (lf 135802505322647) (lf 7231790287708884205582) (lf 135802505322647) (lf 135802505322647)) (node (lf 139653010940122) (lf 1556572) (lf 139653010940122) (lf 139653010940122)) (lf 125351036829701)) (node (node (lf 3825475609) (lf 1144037459110920276) (lf 3825475609) (lf 3825475609)) (node (lf 918844288368394372) (lf 5903633724897170210836) (lf 918844288368394372) (lf 918844288368394372)) (lf 7584161833) (lf 1144037459580928096)) (node (node (lf 125906229469349) (lf 1022407285298987028) (lf 125906229469349) (lf 125906229469349)) (node (lf 936861435992506508) (lf 999906879482658838) (lf 936861435992506508) (lf 936861435992506508)) (lf 8892402629997261095088) (lf 1144034160575987758))) (node (node (node (lf 1237127) (lf 918836583800078394) (lf 1237127) (lf 1237127)) (node (lf 92484965266054652776169490) (lf 124808529952848) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 1777753) (lf 96768163708966) (lf 1777753) (lf 1777753)) (lf 3211543)) (node (node (lf 14026940559) (lf 8855419052257054507084) (lf 14026940559) (lf 14026940559)) (node (lf 101717040857240) (lf 84671925010446) (lf 101717040857240) (lf 101717040857240)) (node (lf 123709958062288) (lf 14899871824) (lf 123709958062288) (lf 123709958062288)) (lf 981884783385329718)) (node (node (lf 12550627475) (lf 8855473100950141190230) (lf 12550627475) (lf 12550627475)) (node (lf 1035945575395639430) (lf 7231952420594004721684) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 811051) (lf 100060793061422)) (node (node (lf 1035927981128999046) (lf 124804636835862) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 62127843418129) (lf 7969714100451206758426) (lf 62127843418129) (lf 62127843418129)) (lf 2023635) (lf 8855256909476329340980))) (node (node (node (lf 1384581) (lf 963872580610719802) (lf 1384581) (lf 1384581)) (node (lf 101716973740197) (lf 124809469689944) (lf 101716973740197) (lf 101716973740197)) (node (lf 1008925627905540248) (lf 127555160834096) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 3162439)) (node (node (lf 12013707411) (lf 981902372551442510) (lf 12013707411) (lf 12013707411)) (node (lf 12685107381) (lf 828740402936217614) (lf 12685107381) (lf 12685107381)) (lf 130307766132933) (lf 981896878013235276)) (node (node (lf 12684894349) (lf 1022399588180606988) (lf 12684894349) (lf 12684894349)) (node (lf 14027399365) (lf 127553281785876) (lf 14027399365) (lf 14027399365)) (lf 1663147) (lf 1144016568389681198)) (node (node (lf 15637749927) (lf 124807187529760) (lf 15637749927) (lf 15637749927)) (node (lf 8855446076609772716176) (lf 114359544709146) (lf 8855446076609772716176) (lf 8855446076609772716176)) (lf 7986798679) (lf 1144013269854961716)))) (node (node (node (node (lf 1204357) (lf 8264979114614571089974) (lf 1204357) (lf 1204357)) (node (lf 26941189349415) (lf 1022435873809694758) (lf 26941189349415) (lf 26941189349415)) (node (lf 396363501956268052) (lf 972881983854805024) (lf 396363501956268052) (lf 396363501956268052)) (lf 8523792494)) (node (node (lf 11476885643) (lf 8486529196882861523002) (lf 11476885643) (lf 11476885643)) (node (lf 531455546046693398) (lf 828739303424589836) (lf 531455546046693398) (lf 531455546046693398)) (node (lf 6241869909) (lf 13154877508) (lf 6241869909) (lf 6241869909)) (lf 100064484048942)) (node (node (lf 819738705199775878) (lf 1026938369496236116) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 14161633475) (lf 999913476015652878) (lf 14161633475) (lf 14161633475)) (lf 9076870068535266394278) (lf 981902375571374166)) (node (node (lf 11208532131) (lf 1022413881966198798) (lf 11208532131) (lf 11208532131)) (node (lf 51132727140365) (lf 828744800982728726) (lf 51132727140365) (lf 51132727140365)) (lf 62129454063665) (lf 125351037141038))) (node (node (node (lf 303109) (lf 1144014369366638646) (lf 303109) (lf 303109)) (node (lf 16107577512) (lf 1022435875017654328) (lf 16107577512) (lf 16107577512)) (node (lf 122609976631447) (lf 1044957170078908448) (lf 122609976631447) (lf 122609976631447)) (lf 3326217)) (node (node (lf 2214731791) (lf 1035940071327039564) (lf 2214731791) (lf 2214731791)) (node (lf 9076626847213796245654) (lf 855766402102116366) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 53332555800657) (lf 114362363281476) (lf 53332555800657) (lf 53332555800657)) (lf 126452763508782)) (node (node (lf 10805780631) (lf 1080990361923141716) (lf 10805780631) (lf 10805780631)) (node (lf 1026932878649892996) (lf 999881590580625428) (lf 1026932878649892996) (lf 1026932878649892996)) (lf 132506789388489) (lf 1144039658604183652)) (node (node (lf 1026919682362613892) (lf 124807187431444) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 1062963875027648652) (lf 114359276273686) (lf 1062963875027648652) (lf 1062963875027648652)) (lf 974947) (lf 1035953265466703918))) (node (node (node (lf 335879) (lf 8265060181606887161914) (lf 335879) (lf 335879)) (node (lf 12148170899) (lf 1022431477910601798) (lf 12148170899) (lf 12148170899)) (node (lf 6510288981) (lf 999900284157624368) (lf 6510288981) (lf 6510288981)) (lf 3227941)) (node (node (lf 11879587985) (lf 8855464088253328293964) (lf 11879587985) (lf 11879587985)) (node (lf 1531963) (lf 7674566188674247294990) (lf 1531963) (lf 1531963)) (node (lf 827491) (lf 127557845188696) (lf 827491) (lf 827491)) (lf 918836587625283642)) (node (node (lf 14698373275) (lf 8486511200076538052698) (lf 14698373275) (lf 14698373275)) (node (lf 5973286983) (lf 882808890990297108) (lf 5973286983) (lf 5973286983)) (lf 1941731) (lf 1008906378532012078)) (node (node (lf 3288670247) (lf 1022407285701640218) (lf 3288670247) (lf 3288670247)) (node (lf 123709085556937) (lf 96767358402586) (lf 123709085556937) (lf 123709085556937)) (lf 1728691) (lf 7896044232040197341236))) (node (node (node (lf 1646737) (lf 1080966172667183162) (lf 1646737) (lf 1646737)) (node (lf 103916265447573) (lf 15235530844) (lf 103916265447573) (lf 103916265447573)) (node (lf 50583642456090) (lf 104465953423416) (lf 50583642456090) (lf 50583642456090)) (lf 3211601)) (node (node (lf 14161207443) (lf 1080981565829988430) (lf 14161207443) (lf 14161207443)) (node (lf 139650796044470) (lf 103363623223310) (lf 139650796044470) (lf 139650796044470)) (lf 128108474179749) (lf 119855827861582)) (node (node (lf 103364831690900) (lf 1022408384273760268) (lf 103364831690900) (lf 103364831690900)) (node (lf 15638077641) (lf 693636812161368086) (lf 15638077641) (lf 15638077641)) (lf 15906676941) (lf 981896874993221678)) (node (node (lf 12416589993) (lf 1022435873407041568) (lf 12416589993) (lf 12416589993)) (node (lf 6107619411) (lf 122056126201882) (lf 6107619411) (lf 6107619411)) (lf 17114783959) (lf 1026919677798547508)))) (node (node (node (node (lf 1204359) (lf 8043699250522946633782) (lf 1204359) (lf 1204359)) (node (lf 495422350444281870) (lf 1022418282294476848) (lf 495422350444281870) (lf 495422350444281870)) (node (lf 48934106587159) (lf 7969876233336327274528) (lf 48934106587159) (lf 48934106587159)) (lf 140204310257855)) (node (node (lf 9887797105876965343236) (lf 9371981919621785370682) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 105015777091735) (lf 114358605185036) (lf 105015777091735) (lf 105015777091735)) (node (lf 6241820749) (lf 14899707996) (lf 6241820749) (lf 6241820749)) (lf 8926117934)) (node (node (lf 1253401) (lf 1008926169741606996) (lf 1253401) (lf 1253401)) (node (lf 55531042054213) (lf 118756785979406) (lf 55531042054213) (lf 55531042054213)) (lf 7047274597) (lf 1026938371845161046)) (node (node (lf 12013854883) (lf 1022431474152505358) (lf 12013854883) (lf 12013854883)) (node (lf 114912724082885) (lf 882808891124514838) (lf 114912724082885) (lf 114912724082885)) (lf 132507192074449) (lf 981902372551442478))) (node (node (node (lf 1351813) (lf 8265123229802647207990) (lf 1351813) (lf 1351813)) (node (lf 131953274978448) (lf 15235268796) (lf 131953274978448) (lf 131953274978448)) (node (lf 135804653068439) (lf 96768029491236) (lf 135804653068439) (lf 135804653068439)) (lf 3326221)) (node (node (lf 3288473613) (lf 8265105227498765598796) (lf 3288473613) (lf 3288473613)) (node (lf 466999) (lf 675618015605342222) (lf 466999) (lf 466999)) (node (lf 53332488683600) (lf 127556503011396) (lf 53332488683600) (lf 53332488683600)) (lf 139647037456430)) (node (node (lf 12416393365) (lf 8412697199984778100822) (lf 12416393365) (lf 12416393365)) (node (lf 98530627489893313900199942) (lf 6789122476433113088020) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 8855486620552901755048) (lf 819754091852234798)) (node (node (lf 88858040197222780681601030) (lf 124804502618132) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 61028331806735) (lf 122055857766422) (lf 61028331806735) (lf 61028331806735)) (lf 679987) (lf 1144046255204073518))) (node (node (node (lf 598057) (lf 102260219166778) (lf 598057) (lf 598057)) (node (lf 12550824099) (lf 1044959921408114758) (lf 12550824099) (lf 12550824099)) (node (lf 6510288921) (lf 12752126000) (lf 6510288921) (lf 6510288921)) (lf 3309863)) (node (node (lf 1204243) (lf 9372026965513663807564) (lf 1204243) (lf 1204243)) (node (lf 105016045559963) (lf 90169483231246) (lf 105016045559963) (lf 105016045559963)) (lf 1892579) (lf 981886982408585274)) (node (node (lf 10805797013) (lf 8855464095949909688410) (lf 10805797013) (lf 10805797013)) (node (lf 7047028805) (lf 104463537504276) (lf 7047028805) (lf 7047028805)) (lf 1958115) (lf 102259816349742)) (node (node (lf 3825541157) (lf 1022431474957811738) (lf 3825541157) (lf 3825541157)) (node (lf 132505178579089) (lf 12617728026) (lf 132505178579089) (lf 132505178579089)) (lf 2023543) (lf 8855274923874838855732))) (node (node (node (lf 7379454317793767374980) (lf 8412679170193105797178) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 134702591025301) (lf 15571116136) (lf 134702591025301) (lf 134702591025301)) (node (lf 122610245066955) (lf 882806688208945208) (lf 122610245066955) (lf 122610245066955)) (lf 3178841)) (node (node (lf 1220629) (lf 1080983764853276750) (lf 1220629) (lf 1220629)) (node (lf 458800) (lf 891817189354029070) (lf 458800) (lf 458800)) (lf 9003056068993060733092) (lf 131950455947342)) (node (node (lf 2214813719) (lf 1022424876948422668) (lf 2214813719) (lf 2214813719)) (node (lf 6107537483) (lf 855771900197208086) (lf 6107537483) (lf 6107537483)) (lf 7584211023) (lf 1144026463994478638)) (node (node (lf 385067) (lf 15235022880) (lf 385067) (lf 385067)) (node (lf 14430134419) (lf 127553684439066) (lf 14430134419) (lf 14430134419)) (lf 16577650871) (lf 8265105214304626065460))))) (node (node (node (node (node (lf 155655) (lf 9371927873127721943092) (lf 155655) (lf 155655)) (node (lf 3959775267) (lf 124805576359972) (lf 3959775267) (lf 3959775267)) (node (lf 48933972369429) (lf 96767761055776) (lf 48933972369429) (lf 48933972369429)) (lf 7919566904)) (node (node (lf 9597722763) (lf 8486484160886587736122) (lf 9597722763) (lf 9597722763)) (node (lf 9002857885867424759956) (lf 999881590043754508) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1126021967331803290) (lf 972878680756518968) (lf 1126021967331803290) (lf 1126021967331803290)) (lf 3277149)) (node (node (lf 810731505810817156) (lf 1035953265466703950) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1597507) (lf 12751847438) (lf 1597507) (lf 1597507)) (lf 4353927053985891008550) (lf 123154228576340)) (node (node (lf 1318945) (lf 124809469067276) (lf 1318945) (lf 1318945)) (node (lf 13758980235) (lf 87970996813846) (lf 13758980235) (lf 13758980235)) (lf 8523735119) (lf 125351037091886))) (node (node (node (lf 1597579) (lf 981884780365332534) (lf 1597579) (lf 1597579)) (node (lf 7583703087) (lf 1022435874480783408) (lf 7583703087) (lf 7583703087)) (node (lf 122610110882003) (lf 108862389141536) (lf 122610110882003) (lf 122610110882003)) (lf 9408965512754617893054)) (node (node (lf 5301985295) (lf 1008918473160114252) (lf 5301985295) (lf 5301985295)) (node (lf 105015642841239) (lf 5534689832924518449166) (lf 105015642841239) (lf 105015642841239)) (node (lf 140202699612375) (lf 122060287754328) (lf 140202699612375) (lf 140202699612375)) (lf 117656804573230)) (node (node (lf 2214797333) (lf 1026943867054456916) (lf 2214797333) (lf 2214797333)) (node (lf 97926681115943860034904068) (lf 14899331086) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (lf 7047258185) (lf 1144034160575987719)) (node (node (lf 88255274414891845003001860) (lf 1022399588717477908) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 130306155323533) (lf 12751912982) (lf 130306155323533) (lf 130306155323533)) (lf 132506789224625) (lf 1008926169741606958))) (node (node (node (lf 319495) (lf 8486529194683838267446) (lf 319495) (lf 319495)) (node (lf 3959873587) (lf 127558584074344) (lf 3959873587) (lf 3959873587)) (node (lf 9076770979996205891734) (lf 12752027684) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3293461)) (node (node (lf 9731956877) (lf 8265123241897275113548) (lf 9731956877) (lf 9731956877)) (node (lf 101717107974313) (lf 7674539167076483022862) (lf 101717107974313) (lf 101717107974313)) (node (lf 123710025179297) (lf 127556637229126) (lf 123710025179297) (lf 123710025179297)) (lf 918834388602028086)) (node (node (lf 7969822190145161576596) (lf 9371954913417183887446) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1035937878814244998) (lf 87970862596116) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 909387) (lf 1080962874132037678)) (node (node (lf 819747502366670982) (lf 1022413882503069718) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 62128917192783) (lf 855771900465643546) (lf 62128917192783) (lf 62128917192783)) (lf 2007251) (lf 8043600170231632674868))) (node (node (node (lf 1646727) (lf 1035930175722340410) (lf 1646727) (lf 1646727)) (node (lf 30789882757156) (lf 1044959922079203408) (lf 30789882757156) (lf 30789882757156)) (node (lf 1008925627905540248) (lf 118759067680816) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 3227973)) (node (node (lf 3422740499) (lf 126450682986574) (lf 3422740499) (lf 3422740499)) (node (lf 9224227824150619963546) (lf 7674638246268285353998) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 57181383442500) (lf 112159246368844)) (node (node (lf 12684845197) (lf 9372026976508780085344) (lf 12684845197) (lf 12684845197)) (node (lf 14027399367) (lf 114359142055956) (lf 14027399367) (lf 14027399367)) (lf 1859755) (lf 1026922976333217838)) (node (node (lf 11342766245) (lf 1022408385615937568) (lf 11342766245) (lf 11342766245)) (node (lf 1080978823225868432) (lf 882790195534528538) (lf 1080978823225868432) (lf 1080978823225868432)) (lf 8523800679) (lf 1008905279020580916)))) (node (node (node (node (lf 548899) (lf 7527109351664846848054) (lf 548899) (lf 548899)) (node (lf 3288637453) (lf 1022418281623388198) (lf 3288637453) (lf 3288637453)) (node (lf 51132995510293) (lf 101165807632416) (lf 51132995510293) (lf 51132995510293)) (lf 2056379)) (node (node (lf 10403045515) (lf 8486511182484352008250) (lf 10403045515) (lf 10403045515)) (node (lf 1499191) (lf 96766418878476) (lf 1499191) (lf 1499191)) (node (lf 53332555817037) (lf 14899675192) (lf 53332555817037) (lf 53332555817037)) (lf 3187075)) (node (node (lf 100615582834835) (lf 1144040757645852750) (lf 100615582834835) (lf 100615582834835)) (node (lf 14161584323) (lf 107761669537806) (lf 14161584323) (lf 14161584323)) (lf 131407143297191) (lf 125353386082388)) (node (node (lf 123156108083344) (lf 1022399588314824718) (lf 123156108083344) (lf 123156108083344)) (node (lf 1679437) (lf 999895884366217238) (lf 1679437) (lf 1679437)) (lf 17114734831) (lf 117653516222510))) (node (node (node (lf 7158066364012550996100) (lf 1144014369366589494) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 925745) (lf 16845766704) (lf 925745) (lf 925745)) (node (lf 119311441649815) (lf 122056528855072) (lf 119311441649815) (lf 119311441649815)) (lf 3227913)) (node (node (lf 9597698182) (lf 981896874993287244) (lf 9597698182) (lf 9597698182)) (node (lf 135801968320663) (lf 666610816350584846) (lf 135801968320663) (lf 135801968320663)) (node (lf 139653010940118) (lf 1818814) (lf 139653010940118) (lf 139653010940118)) (lf 125353251864622)) (node (node (lf 5972959257) (lf 1035953265466703956) (lf 5972959257) (lf 5972959257)) (node (lf 8412634141899923931268) (lf 6789077440436839301140) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 132506789404901) (lf 1144037459715145824)) (node (node (lf 810740302977712260) (lf 1022408384810631188) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 8707800064226900869260) (lf 107762206408726) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 1085498367919390896) (lf 1026943867054456878))) (node (node (node (lf 1368199) (lf 918836584202731578) (lf 1368199) (lf 1368199)) (node (lf 12282405043) (lf 15235530942) (lf 12282405043) (lf 12282405043)) (node (lf 53332287348821) (lf 101166210285606) (lf 53332287348821) (lf 53332287348821)) (lf 3227927)) (node (node (lf 10805715085) (lf 9371927886321861476428) (lf 10805715085) (lf 10805715085)) (node (lf 833265998702641304) (lf 6493974567954688507918) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 123709958062240) (lf 127557308317776) (lf 123709958062240) (lf 123709958062240)) (lf 1008906381149601846)) (node (node (lf 14698111123) (lf 9371981935014948159574) (lf 14698111123) (lf 14698111123)) (node (lf 1646665) (lf 7969822183543728963604) (lf 1646665) (lf 1646665)) (lf 614443) (lf 100061195714606)) (node (node (lf 1035927981061849222) (lf 124809469149206) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 101553310987325458780586000) (lf 720660608948895770) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 2023603) (lf 9371765743541136310324))) (node (node (node (lf 1646725) (lf 981886979388637242) (lf 1646725) (lf 1646725)) (node (lf 101716973740181) (lf 1044959922616074328) (lf 101716973740181) (lf 101716973740181)) (node (lf 123159866572952) (lf 103366441795640) (lf 123159866572952) (lf 123159866572952)) (lf 3211591)) (node (node (lf 14161191059) (lf 1008923970718318670) (lf 14161191059) (lf 14161191059)) (node (lf 12685099188) (lf 999900281875922958) (lf 12685099188) (lf 12685099188)) (lf 130307766132901) (lf 1008918475777507404)) (node (node (lf 12684796045) (lf 1022401787203895308) (lf 12684796045) (lf 12684796045)) (node (lf 14564270277) (lf 855768601662275606) (lf 14564270277) (lf 14564270277)) (lf 9224444023323630321834) (lf 112155421147182)) (node (node (lf 11879653541) (lf 1022424878290599968) (lf 11879653541) (lf 11879653541)) (node (lf 1728595) (lf 972862188082102298) (lf 1728595) (lf 1728595)) (lf 7986798647) (lf 963869282075836468)))) (node (node (node (node (lf 1335429) (lf 8486340043499488362550) (lf 1335429) (lf 1335429)) (node (lf 216198623455920142) (lf 124805710577702) (lf 216198623455920142) (lf 216198623455920142)) (node (lf 414377900465750036) (lf 104464342810656) (lf 414377900465750036) (lf 414377900465750036)) (lf 1040502)) (node (node (lf 13624369291) (lf 8855464078357723643962) (lf 13624369291) (lf 13624369291)) (node (lf 105015777091763) (lf 101164465455116) (lf 105015777091763) (lf 105015777091763)) (node (lf 6241869901) (lf 13289095238) (lf 6241869901) (lf 6241869901)) (lf 102263507337262)) (node (node (lf 963853893275631750) (lf 1035945568885194836) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 8338874188302428700867) (lf 114358739402766) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 9076870067985174806694) (lf 1008923973201428566)) (node (node (lf 11476967587) (lf 1022418280012775438) (lf 11476967587) (lf 11476967587)) (node (lf 51132458639373) (lf 999900282412793878) (lf 51132458639373) (lf 51132458639373)) (lf 62129789796432) (lf 126450682986542))) (node (node (node (lf 565253) (lf 8043744286519220420662) (lf 565253) (lf 565253)) (node (lf 131953274978448) (lf 124806918537272) (lf 131953274978448) (lf 131953274978448)) (node (lf 118211661586583) (lf 14899478560) (lf 118211661586583) (lf 118211661586583)) (lf 3195149)) (node (node (lf 3288473615) (lf 1080976068271833164) (lf 3288473615) (lf 3288473615)) (node (lf 9076653868811560468630) (lf 7231799294908138962958) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 53332555800609) (lf 999917877686108228) (lf 53332555800609) (lf 53332555800609)) (lf 131950321729582)) (node (node (lf 12416393367) (lf 1144040757645852756) (lf 12416393367) (lf 12416393367)) (node (lf 1630279) (lf 5903651739295679725588) (lf 1630279) (lf 1630279)) (lf 132506789388457) (lf 1144039658738401380)) (node (node (lf 1368103) (lf 1022425976996937748) (lf 1368103) (lf 1368103)) (node (lf 44535523139655) (lf 972859989058846742) (lf 44535523139655) (lf 44535523139655)) (lf 974931) (lf 1144039658134208558))) (node (node (node (lf 204817) (lf 8486421110491804434490) (lf 204817) (lf 204817)) (node (lf 12550856883) (lf 1022435875957178438) (lf 12550856883) (lf 12550856883)) (node (lf 53332287332377) (lf 101166881374256) (lf 53332287332377) (lf 53332287332377)) (lf 3260709)) (node (node (lf 14027071633) (lf 9371972922318135263308) (lf 14027071633) (lf 14027071633)) (node (lf 3959832618) (lf 720654011879129102) (lf 3959832618) (lf 3959832618)) (node (lf 843875) (lf 1818716) (lf 843875) (lf 843875)) (lf 102263641718842)) (node (node (lf 120409073868947) (lf 8855446081551400173658) (lf 120409073868947) (lf 120409073868947)) (node (lf 7047028807) (lf 972880883537870868) (lf 7047028807) (lf 7047028807)) (lf 2056429) (lf 1026920777309929518)) (node (node (lf 3825541159) (lf 1022413882771505178) (lf 3825541159) (lf 3825541159)) (node (lf 132505178579145) (lf 828747000005984282) (lf 132505178579145) (lf 132505178579145)) (lf 9224480056518695862450) (lf 8043618184630142189620))) (node (node (node (lf 1384601) (lf 1144016568389894202) (lf 1384601) (lf 1384601)) (node (lf 134702859493557) (lf 127558583386204) (lf 134702859493557) (lf 134702859493557)) (node (lf 50583642390554) (lf 12752191544) (lf 50583642390554) (lf 50583642390554)) (lf 3244369)) (node (node (lf 12013756563) (lf 1144031961552699470) (lf 12013756563) (lf 12013756563)) (node (lf 17047216314) (lf 122058408312846) (lf 17047216314) (lf 17047216314)) (lf 9003074085041039229124) (lf 123154362794062)) (node (node (lf 103364831690892) (lf 1022413881831981068) (lf 103364831690892) (lf 103364831690892)) (node (lf 15638143177) (lf 999883789738131478) (lf 15638143177) (lf 15638143177)) (lf 1957999) (lf 1008918473160097838)) (node (node (lf 15637815465) (lf 124805307924512) (lf 15637815465) (lf 15637815465)) (node (lf 6107586579) (lf 1044919782925369370) (lf 6107586579) (lf 6107586579)) (lf 17114783927) (lf 1035926877187506228)))) (node (node (node (node (lf 1335431) (lf 8265060179407863906358) (lf 1335431) (lf 1335431)) (node (lf 495422350444249102) (lf 124807187660848) (lf 495422350444249102) (lf 495422350444249102)) (node (lf 48934106488855) (lf 882793494069411872) (lf 48934106488855) (lf 48934106488855)) (lf 1148555360443678942)) (node (node (lf 13758472331) (lf 9372026955618059157562) (lf 13758472331) (lf 13758472331)) (node (lf 135802505339063) (lf 118756651761676) (lf 135802505339063) (lf 135802505339063)) (node (lf 12839366271999406669900) (lf 1540188) (lf 12839366271999406669900) (lf 12839366271999406669900)) (lf 5234868231)) (node (node (lf 1677910037) (lf 1026940568519524436) (lf 1677910037) (lf 1677910037)) (node (lf 55531042086981) (lf 122055320895502) (lf 55531042086981) (lf 55531042086981)) (lf 7584161895) (lf 1035945571099918422)) (node (node (lf 8338730055520019054755) (lf 1022435872199081998) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 114912724082829) (lf 103364160094230) (lf 114912724082829) (lf 114912724082829)) (lf 132507191877809) (lf 1008923970718318638))) (node (node (node (lf 1613957) (lf 8412697182392592056374) (lf 1613957) (lf 1613957)) (node (lf 1466419) (lf 124807858847814) (lf 1466419) (lf 1466419)) (node (lf 135804116066455) (lf 101166076067876) (lf 135804116066455) (lf 135804116066455)) (lf 3178773)) (node (node (lf 5435957261) (lf 8412679180088710447180) (lf 5435957261) (lf 5435957261)) (node (lf 3825639465) (lf 999881590177972238) (lf 3825639465) (lf 3825639465)) (node (lf 53332488683552) (lf 114362497499206) (lf 53332488683552) (lf 53332488683552)) (lf 98964972617780)) (node (node (lf 14563877013) (lf 8486484176279750525014) (lf 14563877013) (lf 14563877013)) (node (lf 98531217785703672605851654) (lf 7231844334202947633172) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 1049465172316979368) (lf 837768490630152238)) (node (node (lf 88859811120682653817520134) (lf 1044959918052671508) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 495439394686681102) (lf 10067083286) (lf 495439394686681102) (lf 495439394686681102)) (lf 64877763379250) (lf 6863008549512073887796))) (node (node (node (lf 79791760605869320014184452) (lf 963872580610670650) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 12550824083) (lf 15235334214) (lf 12550824083) (lf 12550824083)) (node (lf 103971162662587912732344344) (lf 107763951239216) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (lf 3277107)) (node (node (lf 1543675923) (lf 117653516222542) (lf 1543675923) (lf 1543675923)) (node (lf 105015911276699) (lf 7305658328797149446158) (lf 105015911276699) (lf 105015911276699)) (lf 1859779) (lf 1008908580172857402)) (node (node (lf 10805797005) (lf 9371972930014716657754) (lf 10805797005) (lf 10805797005)) (node (lf 5973352521) (lf 12751896596) (lf 5973352521) (lf 5973352521)) (lf 2056431) (lf 102260219002926)) (node (node (lf 7046766629) (lf 1022435873004388378) (lf 7046766629) (lf 7046766629)) (node (lf 132506252353737) (lf 972881983452151834) (lf 132506252353737) (lf 132506252353737)) (lf 1040503) (lf 9371783757939645825076))) (node (node (node (lf 1138699) (lf 8486466146488078221370) (lf 1138699) (lf 1138699)) (node (lf 134702859460773) (lf 6493893502061884063756) (lf 134702859460773) (lf 134702859460773)) (node (lf 122610245066907) (lf 107764488110136) (lf 122610245066907) (lf 122610245066907)) (lf 3211609)) (node (node (lf 10182836929063844724740) (lf 1144034160575987790) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 458784) (lf 936853185627815950) (lf 458784) (lf 458784)) (lf 9003074083391570215076) (lf 139647037456462)) (node (node (lf 2214813711) (lf 1022425976460066828) (lf 2214813711) (lf 2214813711)) (node (lf 6107553867) (lf 7231844335302459260950) (lf 6107553867) (lf 6107553867)) (lf 7584210991) (lf 5637783598)) (node (node (lf 483371) (lf 1022408385884373028) (lf 483371) (lf 483371)) (node (lf 14698569923) (lf 738678305993293856) (lf 14698569923) (lf 14698569923)) (lf 7986815033) (lf 8855401024664405458996))))) (node (node (node (node (node (lf 548871) (lf 9371954894725486215220) (lf 548871) (lf 548871)) (node (lf 12550758563) (lf 1044959919126413348) (lf 12550758563) (lf 12550758563)) (node (lf 51133264076869) (lf 7969822190140798730272) (lf 51133264076869) (lf 51133264076869)) (lf 6980042808)) (node (node (lf 10403029131) (lf 8855419042361449857082) (lf 10403029131) (lf 10403029131)) (node (lf 9002839869819446395028) (lf 82472767504396) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1126020317460381850) (lf 118759604551736) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 3318163)) (node (node (lf 1237015) (lf 1080989262411497550) (lf 1237015) (lf 1237015)) (node (lf 4765294659) (lf 7969876223440722624526) (lf 4765294659) (lf 4765294659)) (lf 131407277777095) (lf 123151745449991)) (node (node (lf 794657) (lf 1044959917515800588) (lf 794657) (lf 794657)) (node (lf 14698504387) (lf 846766899965755414) (lf 14698504387) (lf 14698504387)) (lf 8523735087) (lf 126450682937390))) (node (node (node (lf 1335443) (lf 1008906378532208694) (lf 1335443) (lf 1335443)) (node (lf 7583703087) (lf 124806381666352) (lf 7583703087) (lf 7583703087)) (node (lf 119311441748119) (lf 114359947362336) (lf 119311441748119) (lf 119311441748119)) (lf 3162371)) (node (node (lf 79174434898054) (lf 1035940071326990412) (lf 79174434898054) (lf 79174434898054)) (node (lf 100617327796375) (lf 5682263785514463297550) (lf 100617327796375) (lf 100617327796375)) (node (lf 123160269373654) (lf 14497071192) (lf 123160269373654) (lf 123160269373654)) (lf 119855827861550)) (node (node (lf 3825410069) (lf 1035951066443415636) (lf 3825410069) (lf 3825410069)) (node (lf 125907840311491) (lf 127552879132686) (lf 125907840311491) (lf 125907840311491)) (lf 7047258153) (lf 1026943869403299936)) (node (node (lf 125905424130211) (lf 1022401787740766228) (lf 125905424130211) (lf 125905424130211)) (node (lf 130305886822541) (lf 7969876227838769135638) (lf 130305886822541) (lf 130305886822541)) (lf 1085498367919587536) (lf 1026940568519524398))) (node (node (node (lf 581639) (lf 8855473083357955145782) (lf 581639) (lf 581639)) (node (lf 3959840803) (lf 1859772) (lf 3959840803) (lf 3959840803)) (node (lf 9076798002144061472918) (lf 118758262374436) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3326229)) (node (node (lf 10805715087) (lf 8412697194487219961932) (lf 10805715087) (lf 10805715087)) (node (lf 101717107974297) (lf 693632414114856974) (lf 101717107974297) (lf 101717107974297)) (node (lf 123710025113761) (lf 118761215164496) (lf 123710025113761) (lf 123710025113761)) (lf 963870384741597238)) (node (node (lf 1269787) (lf 8486529212276024311894) (lf 1269787) (lf 1269787)) (node (lf 8486466154191170060422) (lf 6789140490831622602772) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 909355) (lf 837769590141796398)) (node (node (lf 1035920284480454790) (lf 124807187447830) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 62127843434513) (lf 7231844337501482516506) (lf 62127843434513) (lf 62127843434513)) (lf 2007219) (lf 8264961099116549947444))) (node (node (node (lf 1187973) (lf 1080966172667134010) (lf 1187973) (lf 1187973)) (node (lf 30789882757140) (lf 15235416144) (lf 30789882757140) (lf 30789882757140)) (node (lf 123159866687640) (lf 11811913776) (lf 123159866687640) (lf 123159866687640)) (lf 3260741)) (node (node (lf 10134659219) (lf 131948912214094) (lf 10134659219) (lf 10134659219)) (node (lf 9224218816401005428890) (lf 999895883829346318) (lf 9224218816401005428890) (lf 9224218816401005428890)) (lf 57181383442468) (lf 112159246417996)) (node (node (lf 10805747853) (lf 1022395190134030348) (lf 10805747853) (lf 10805747853)) (node (lf 14564270279) (lf 118757188632596) (lf 14564270279) (lf 14564270279)) (lf 2056395) (lf 1035930175722176558)) (node (node (lf 11879653543) (lf 1022413883174158368) (lf 11879653543) (lf 11879653543)) (node (lf 1080987069898653840) (lf 999907979262738458) (lf 1080987069898653840) (lf 1080987069898653840)) (lf 8523800663) (lf 1035926877187457076)))) (node (node (node (node (lf 77978150488493595035746308) (lf 837769591484006454) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3221569572) (lf 1022425978204897318) (lf 3221569572) (lf 3221569572)) (node (lf 414379549934633028) (lf 104466222415904) (lf 414379549934633028) (lf 414379549934633028)) (lf 2089087)) (node (node (lf 11476787339) (lf 8855446063959214129210) (lf 11476787339) (lf 11476787339)) (node (lf 31339772796967) (lf 7231952416195958210572) (lf 31339772796967) (lf 31339772796967)) (node (lf 6510321755) (lf 127555697705016) (lf 6510321755) (lf 6510321755)) (lf 3219847)) (node (node (lf 118209782161559) (lf 1144046255204073550) (lf 118209782161559) (lf 118209782161559)) (node (lf 13624729795) (lf 999907978457432078) (lf 13624729795) (lf 13624729795)) (lf 135805189808295) (lf 126452897726548)) (node (node (lf 2617548835) (lf 1022401787338113038) (lf 2617548835) (lf 2617548835)) (node (lf 51132727140421) (lf 96767089967126) (lf 51132727140421) (lf 51132727140421)) (lf 17114718439) (lf 119852807913518))) (node (node (node (lf 106501) (lf 981884780365381686) (lf 106501) (lf 106501)) (node (lf 7583703081) (lf 124807187726392) (lf 7583703081) (lf 7583703081)) (node (lf 135804250415255) (lf 1044923081460252704) (lf 135804250415255) (lf 135804250415255)) (lf 3260681)) (node (node (lf 1187857) (lf 1008918473160163404) (lf 1187857) (lf 1187857)) (node (lf 9076653869361651925158) (lf 999880490666328078) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 139652943790294) (lf 15570813032) (lf 139652943790294) (lf 139652943790294)) (lf 125351036829703)) (node (node (lf 5973155865) (lf 1080989262411497556) (lf 5973155865) (lf 5973155865)) (node (lf 1026930679425286276) (lf 7231799298206673846292) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 132506789404873) (lf 1035953267681312868)) (node (node (lf 1026913085091496068) (lf 1022413882368851988) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 1062963875027697804) (lf 108861718052886) (lf 1062963875027697804) (lf 1062963875027697804)) (lf 1085498367650955440) (lf 1080987063388209198))) (node (node (node (lf 1630343) (lf 7896125300132025040954) (lf 1630343) (lf 1630343)) (node (lf 12550840499) (lf 124807723843652) (lf 12550840499) (lf 12550840499)) (node (lf 5973401685) (lf 12617826342) (lf 5973401685) (lf 5973401685)) (lf 3326231)) (node (node (lf 11879456909) (lf 8412724216084984234060) (lf 11879456909) (lf 11879456909)) (node (lf 101717040758936) (lf 855771899660337166) (lf 101717040758936) (lf 101717040758936)) (node (lf 123709957996704) (lf 14496268376) (lf 123709957996704) (lf 123709957996704)) (lf 1080963975187660854)) (node (node (lf 12550627467) (lf 9372026971011221946454) (lf 12550627467) (lf 12550627467)) (node (lf 4899528773) (lf 828743701471100948) (lf 4899528773) (lf 4899528773)) (lf 60479716802602) (lf 963870381587218478)) (node (node (lf 1384489) (lf 1044959918186889238) (lf 1384489) (lf 1384489)) (node (lf 101553901283135817486237712) (lf 999887088541499418) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 1859795) (lf 7527109350565335220276))) (node (node (node (lf 1253521) (lf 1008908577555513402) (lf 1253521) (lf 1253521)) (node (lf 103915996995749) (lf 14496325720) (lf 103915996995749) (lf 103915996995749)) (node (lf 1794139) (lf 122058408656952) (lf 1794139) (lf 1794139)) (lf 3293511)) (node (node (lf 10403111059) (lf 1026938369496236110) (lf 10403111059) (lf 10403111059)) (node (lf 140200551866551) (lf 101164599672846) (lf 140200551866551) (lf 140200551866551)) (lf 134705812644037) (lf 1035940073541779532)) (node (node (lf 846764701211852940) (lf 1022405085738827788) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 15638012101) (lf 7231817313704694988822) (lf 15638012101) (lf 15638012101)) (lf 16175177957) (lf 112155823800366)) (node (node (lf 12416524453) (lf 1022425977802244128) (lf 12416524453) (lf 12416524453)) (node (lf 5839167571) (lf 999917874867535898) (lf 5839167571) (lf 5839167571)) (lf 7986667575) (lf 981883680853753908)))) (node (node (node (node (lf 1597573) (lf 918834385179476022) (lf 1597573) (lf 1597573)) (node (lf 495422350444281894) (lf 1044959919260631078) (lf 495422350444281894) (lf 495422350444281894)) (node (lf 414379549934518292) (lf 122058542678048) (lf 414379549934518292) (lf 414379549934518292)) (lf 1040494)) (node (node (lf 7453250302387237781643) (lf 9371972912422530613306) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 101717107957911) (lf 12617613324) (lf 101717107957911) (lf 101717107957911)) (node (lf 6510321749) (lf 13960183888) (lf 6510321749) (lf 6510321749)) (lf 102263641554990)) (node (node (lf 963870386017198214) (lf 1080981565829988436) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 1613893) (lf 972855591012335630) (lf 1613893) (lf 1613893)) (lf 1908841) (lf 1008923973335646294)) (node (node (lf 12013838499) (lf 124807187382286) (lf 12013838499) (lf 12013838499)) (node (lf 414375151351185476) (lf 101165136543766) (lf 414375151351185476) (lf 414375151351185476)) (lf 62129789796400) (lf 131948912214062))) (node (node (node (lf 1155205) (lf 8265105215404137693238) (lf 1155205) (lf 1155205)) (node (lf 16107577488) (lf 12348842040) (lf 16107577488) (lf 16107577488)) (node (lf 135804653068487) (lf 127554087092256) (lf 135804653068487) (lf 135804653068487)) (lf 3244301)) (node (node (lf 5435957263) (lf 1144026463994544204) (lf 5435957263) (lf 5435957263)) (node (lf 1515577) (lf 7305586271203111387150) (lf 1515577) (lf 1515577)) (node (lf 53332555735073) (lf 118760409858116) (lf 53332555735073) (lf 53332555735073)) (lf 131950455947310)) (node (node (lf 14563877015) (lf 1144046255204073556) (lf 14563877015) (lf 14563877015)) (node (lf 56630151028807) (lf 7231817312605183361044) (lf 56630151028807) (lf 56630151028807)) (lf 1080992019110461640) (lf 1080990363466727526)) (node (node (lf 56628003282983) (lf 1022431474555158548) (lf 56628003282983) (lf 56628003282983)) (node (lf 44535523139599) (lf 999917874599100438) (lf 44535523139599) (lf 44535523139599)) (lf 974899) (lf 1080990361923141678))) (node (node (node (lf 335889) (lf 8855355991966666555450) (lf 335889) (lf 335889)) (node (lf 12282388643) (lf 124807858061382) (lf 12282388643) (lf 12282388643)) (node (lf 5973385241) (lf 12617908272) (lf 5973385241) (lf 5973385241)) (lf 3309861)) (node (node (lf 14027202705) (lf 8855473095452583051340) (lf 14027202705) (lf 14027202705)) (node (lf 3959832602) (lf 999887087736193038) (lf 3959832602) (lf 3959832602)) (node (lf 811075) (lf 15570108508) (lf 811075) (lf 811075)) (lf 102263641767994)) (node (node (lf 120409073868939) (lf 9371954915616207143002) (lf 120409073868939) (lf 120409073868939)) (node (lf 5436416069) (lf 103364025876500) (lf 5436416069) (lf 5436416069)) (lf 1941707) (lf 1080963973643681838)) (node (node (lf 7046766631) (lf 1022418280818081818) (lf 7046766631) (lf 7046766631)) (node (lf 132506252353741) (lf 101165404979226) (lf 132506252353741) (lf 132506252353741)) (lf 16443547829) (lf 8264979113515059462196))) (node (node (node (lf 1646745) (lf 8043744288718243676218) (lf 1646745) (lf 1646745)) (node (lf 101716973625493) (lf 1859676) (lf 101716973625493) (lf 101716973625493)) (node (lf 414381199000682522) (lf 7674728341350577111096) (lf 414381199000682522) (lf 414381199000682522)) (lf 3260753)) (node (node (lf 14161240211) (lf 1008926169741606990) (lf 14161240211) (lf 14161240211)) (node (lf 17047216310) (lf 12617629710) (lf 17047216310) (lf 17047216310)) (lf 9003074085041039229092) (lf 125353251864654)) (node (node (lf 103364428988556) (lf 1022418279878557708) (lf 103364428988556) (lf 103364428988556)) (node (lf 1663051) (lf 84672461881366) (lf 1663051) (lf 1663051)) (lf 7584211047) (lf 1035940071326973998)) (node (node (lf 15637881001) (lf 124809469231136) (lf 15637881001) (lf 15637881001)) (node (lf 14698602707) (lf 10335518746) (lf 14698602707) (lf 14698602707)) (lf 16577781975) (lf 1080962874132299828)))) (node (node (node (node (lf 1597575) (lf 8855355989767643299894) (lf 1597575) (lf 1597575)) (node (lf 495421800352890894) (lf 1022424879364341808) (lf 495421800352890894) (lf 495421800352890894)) (node (lf 531473140380483654) (lf 999906880153747488) (lf 531473140380483654) (lf 531473140380483654)) (lf 1148555360443678910)) (node (node (lf 13758505101) (lf 112155823816780) (lf 13758505101) (lf 13758505101)) (node (lf 101717107859607) (lf 9395994636) (lf 101717107859607) (lf 101717107859607)) (node (lf 123710025195735) (lf 1818812) (lf 123710025195735) (lf 123710025195735)) (lf 9060335662)) (node (node (lf 2214797335) (lf 1035947767908483156) (lf 2214797335) (lf 2214797335)) (node (lf 97926090784102505085681668) (lf 1044913185855602702) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 7047274537) (lf 1080981567373705302)) (node (node (lf 1351717) (lf 1044959917650018318) (lf 1351717) (lf 1351717)) (node (lf 112713566560397) (lf 122058408378390) (lf 112713566560397) (lf 112713566560397)) (lf 132507057856721) (lf 1026938369496236078))) (node (node (node (lf 1105927) (lf 8855419040162426601526) (lf 1105927) (lf 1105927)) (node (lf 3691421747) (lf 124809066807384) (lf 3691421747) (lf 3691421747)) (node (lf 9076798002144061571270) (lf 103365099618340) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3195157)) (node (node (lf 3288604689) (lf 8486466156383682871372) (lf 3288604689) (lf 3288604689)) (node (lf 466997) (lf 82472901722126) (lf 466997) (lf 466997)) (node (lf 53332488618016) (lf 118760544075846) (lf 53332488618016) (lf 53332488618016)) (lf 98961684070407)) (node (node (lf 12416458905) (lf 8855419057754612645974) (lf 12416458905) (lf 12416458905)) (node (lf 98531217821732469624815622) (lf 7969714097152671875092) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 1080992019110232232) (lf 98961281417262)) (node (node (lf 100616656707747) (lf 15234924564) (lf 100616656707747) (lf 100616656707747)) (node (lf 1712209) (lf 1044957169407819798) (lf 1712209) (lf 1712209)) (lf 2023669) (lf 819754093462863924))) (node (node (node (lf 1187975) (lf 981886979388588090) (lf 1187975) (lf 1187975)) (node (lf 6863008549520194945170) (lf 1022435876628267088) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 123709622509769) (lf 108863462883376) (lf 123709622509769) (lf 123709622509769)) (lf 3309875)) (node (node (lf 1812111379) (lf 119852807913550) (lf 1812111379) (lf 1812111379)) (node (lf 105015911211163) (lf 747675609643401230) (lf 105015911211163) (lf 105015911211163)) (lf 1859747) (lf 1080966174210916410)) (node (node (lf 12684894363) (lf 8855473103149164445786) (lf 12684894363) (lf 12684894363)) (node (lf 7047094345) (lf 107762072190996) (lf 7047094345) (lf 7047094345)) (lf 1958091) (lf 963872580610506798)) (node (node (lf 3825606697) (lf 124804905271322) (lf 3825606697) (lf 3825606697)) (node (lf 132506252353681) (lf 122058542628890) (lf 132506252353681) (lf 132506252353681)) (lf 974951) (lf 918833285667848244))) (node (node (node (lf 1006739467) (lf 8855401027962940342330) (lf 1006739467) (lf 1006739467)) (node (lf 134702859460757) (lf 999877191997177868) (lf 134702859460757) (lf 134702859460757)) (node (lf 122610245001371) (lf 108863999754296) (lf 122610245001371) (lf 122610245001371)) (lf 3227993)) (node (node (lf 10182981044251920580612) (lf 1026943867054456910) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 393248) (lf 972881982646845454) (lf 393248) (lf 393248)) (lf 57731273252903) (lf 117656670355540)) (node (node (lf 2214780943) (lf 1022431474018287628) (lf 2214780943) (lf 2214780943)) (node (lf 6107521091) (lf 7674566193072293806102) (lf 6107521091) (lf 6107521091)) (lf 8523735143) (lf 117653516173358)) (node (node (lf 3154468899) (lf 124807187562532) (lf 3154468899) (lf 3154468899)) (node (lf 14698569875) (lf 855780696961450016) (lf 14698569875) (lf 14698569875)) (lf 7047159865) (lf 9371909858729212428340))))))
set_option maxRecDepth 524288 in
private def p21576 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x19a634486768ccb1a2c33246598d161962326c68b0c99190634586408cc3198433446718cc21a0a331c6610cf1197e33086708c671a1c319465b8d0e196a32bc6870cad19763478662801f1a34007424b8cba092a319c65f04950176319805c8c6318c402e462b8c560172314c62900b914662bb84d50a31139e26984e689d3134c274430f809e0c3a698c04b1a6136863048da09abf01246af4d9f89b6367a6dcc5711b7135ee0278d7a9a8718246a14d538c12354a6a7c6091a9d347e0258d1e9bbf07940e24d2d807234b2694c04f1a51118e02584629a6b161469a4d238c16348a690c60d1a41345e0f28d169a23024c6884d1983d634620e3c04d038d072602681c8839b01340e64347809e0d1a1a5c04f06950d1602783448687013c1a14349809e0d22310c6090c41187e304861e8c471824311461d8c121872312c6090c49336e3048cda839701340e541af807606ba242c60b0909120e305848285d3183417444898c161222240c60b0901121e3058486833b137c0ce431589ba0c52056c0490159145626d8514822b012c08a41198096046208bc04b022d02ae02480aa8153012405440a1806e0282082c0390209044e025811289ef136427b44fb89b213ea289c4db0a25144626d8510835b00ec0d641b3807606ca0d8c03b03610cb601e832c865700f41954331807a0cc2197c03d065d0cce01e833285c3183417042e38c1a0b8a172c60d05c90b9e30682e689f3136427c44fd89b213f25e6c0491799358e3058d629a8301346a04ddd908e20e43ab834910560ce41118c5e9bb70ce44154dd9830e30626ebc451163537563ab8839108e0d2441580ab014a189e19c8b10801f189c0074dd3889e20c26e8c4c508c9373e0be8ae8814f029c04780910ad9373602e80fd0c7e18aa6e5cb2702fa2fea6e4cc650bfe3152104c5650412081c2ea8dc787f20fec0164dc59822325c25c8c989b87304463882f918ad37060bc8173010e02825e6c0cb17990c3e1878344979b02440544bc78346083a30cc04f088117962c185e50c312e066468b7d85f230d215ac04b009a0ad2568cad116fa06045e34ad5979a2e040c08ad49b7f08042c386129b7b145c11085a89b7731045ac826318e136e601b803d07ae0eca6dbc37d19cd36d6262818c9b6708046994ceb840233aa6d8c58b0b5136be1778da09b5b061c17e4dab83fa34ca6cec2231b3936a62b085ac9b4f0d746ca4da583a2285a6cacd9500b9368e033806b046136862c6861e9b3f162c2894c3d991e30f42718c7c9b3b07ec10b4d9b830e30d2316c68b0c5a01726ccc4d3050e067c27346498d1a19226c4c13f1b1118be317805c9b2f19f431fc68f0c7d365631a862a9b23123c6c84d939236126c4624d91892a124c4574d8f87be01ea33fc68b0cfd363633986358d1e18d26c5c1411b13034c03d4d8781aa01ea48ec48f123918be31780ff0d12190a695c05d1a561a026c1c05d07a2360c3164d858cfe360e34586748ca71a2c3294d818e661cd403d4d7f828601ea6bec1fd05b135ee1fb8311068535e615a82af01de04d408a4d7784ba096c69e4d758c1217c42c7861e9ae7088c62b4d7181a606326aacd550c3d35be2c48d6d814a088c10d46138c2635ae2db82d499fb052467282d70a9a33f26b4c0790475359e0fe8ce49acb34dc2b6450589aa14126b1c5630b9e121a6b0c3390a01357e06480a89abb07cc1684d3f86de01ea670c60d19be0b9c670825b04ba34fa6adcd2b00b9337e306856b040e082466f4d59814a2c926abc50b0a7935562e682e09aa7163430e4d5182122f026a7c5f30c39353619c8cc29a97179c30a4d478c1a351c2414d498c1a054c24284830ad6351e2e982e89a8b161430b4d438b1a188a2f4c22305fd119e2f4861488c703bc08c444788c601dc233423783ea08c2119c23700e208ca220c4470b9611022bfc5e50afe184a6a0c4db09be071a69fc389070e00b269ec385070200b269dc095062603dc0164d39845a165a28cc5190a0534de26e84df005934d62f3861089230fc424884708a0b0ce42824d33848a0b52698c137022515762af855d090134be05680ab004201bc08a4d2d81ce04120e2c04d038934ae344862e856309642ea80f3056134a618483449a4f013428481c6851700ec0f2819303610a0614085c70515349602681e70389348e1fb848281d703b407585d49a43093c1704d1f822617ec08a4d1d898e16b268dc039027601ea68cc50b06d2342a286c4db0a1a15b268bc193035d34560f8853c9a27013c18783429a230b7c0cc820a99bb33741a48d0f86c60d941d4400180120004206831e9a1701346854d0d870615b2685c1c900560d1a21bc43708621752684c04f06d201ea683cc370b26309a682c4db0c1217c42ea4d0382ce05ac14446518d1e194267fc1e519fd340609f818c99ff01340c981c88cd71a343354cfd8b7611da67dc37300f533e616a854b0b790f9e037846487c30f8403983e699ef0f0425f4cf5889a12ea27ac4d909e933ce2fd85d499e3067c110820e99df182c1c1848699db0b5c2db861499d7090416a4ce9830e0b2e15f82fc85930b2c03a82c899cf0fc4249847099cb052416c4ce384460bea670c4870ba60b9a66fc48707fa0ffc0164cdd861e0d2a66dc5f50c4914e60378075047514de29b80790a71) (q (ReplayFast.packedGroup 6 0x9de13b81049d8b15bc29e465f8bae13f2327c65f0c9d3b0e2c786248cc30c7c330863a9d7f3afc29f4e8380f23a0a760c0791d7f01d42324ebd8b2208ca75dc141031938c60a08e3104053ae61b483489d6f15442af83ae99b301dc0c642178cc2191a101c14108d507fe2c98cd8801f0d7c2c98217043a07fc10180b7001d0e961ce83a50ad93ad60ed8033008604846ad4eb3803e01ea74ac0c51d291936326810a9d6303d42ea4eaf819602a2756c0dd01fd3aae27881b08a8313cc2a04ea985420a5c2ea4ea7854e1752752ce7501fd3a8e279832e9d43037c07f4e9f88720d0a32bc08f0151191632b86449d3b13bc1974e9b810a03140544e998ba2172415945b38b66184274bc0d31a0134fe01e8d3e9d2b0214050495392a6249c247891e92a7125c2498952980302d40598c00959b030405b8acc9d270d745324e9193e227240bf899a9427295450984ff14d93a3e20480fe9d1b0a6c08b4e8b80e201bc1684e8985363a1e09a82ce9d0b080410d4e8380ee0b3a6aac3631aa93a0601e8037075939fe306825519e539f609981169cf7031c055464b81fa18fc3254acf83022b3a721c3ef1c8539e612a82ef1cca399a172c2e305ca17342b0861e9cef095417782e29ceb18e43214e73830e397a738c24105ad39b608485ef1cd9339e0da821c8a8b15146734e6f81de0452736c2b9047e0a4a735c1fb1c7539a643383c110ad399e2fa82ef0c3d39962b082e89cc708046724e618bba185272fc453097939761ba85409cb7068c2734e598b0e185a72bc5d70ba909960d182649cab0fc423944e9863a13a271ec2eb1c79348612782091a41378e0c18de3077b0df42c483bc9ca70aec3024e51814a2b6210fc0a5043d393e10482e69acb188431185cd1ac939362fb85d49c9715cc724c5d709e9391e2a484709c8b02140164e438212390622784208bdb17b42f7894a9c7f04c40894e3d849e0b8a6bcc5891af138ee0528589043538e603c807508d938de09b8116839707a40e54e358b7e171c30f8d658ac20b820abc15702aa0b7c6b24e33828211b4718c073031938be09f82ce87d701bc1f54e2d849e0a12715c133022538a60a98ce09c4f054c6774e25849e1752424c44d097920ae15f82668d9f023c05646278c4e1b3c4158e1b1091388e2c286109c430bcc6564e1787e2385a70fc38309013876186832a9c3717c42c7861c9c2f124c70b84709c33061c22884bc9c2f15143084e1587de103a709c517066a1442367c82b0d9e2122708cc7f083a2e5a421c0a5160920fe0cb81ac8d9f1b3c41f483186120d0a367c4a11086129441c84511062111c3674e0f814a2bba41fc83f10560df467388309c1b163c2f885150a2207ac2a04e0b83161342424cd451091380e2ee86109beb05ec5d24de3866a041c2224d5983d6071265fc31f108f198402e4627997e189c41c882b108e20c419c85eb089e37d2313ce0b0c4e20ac418884710720ce442185df1c05189e4218de30c4e01cc6ac4e03889a37d61f7841e865315cc19484f48c4f189c65f4df1826a044a6e9c14308d932fe41587571bea029403780ab1649189e3138df1108e380c41c882b06920ce46b08dd3197d37c66f88de29c13146c3014df19be23822702c1f70a7d37c66f888429bf30bac1734d61828611a25f4c08d01592e065c08c68975f146c6974627975e381431380751bf2118429f8d6119b12ebe702862700de01d4423882b0a7e382c41c8349067231fc66285ff197e050409b8c25175e05fc0bd8be89c17211c701c4a31c0538167028e099072210c228884710560d2419c8447197d381e08586490c51381642188470c4e01bc6ac8e038afe2122700c4971bdd35666f88757015635644154df19062129441f848b1be137fe0468d5e97d32c445f48dfd811a02a26fcc82b108e20e41a48d4c8d9f125c66746279bf21b3c3ab8847105602942f288491bf62c9425188390692189a6fdc0cb015537e63678757108e0fa44158071019602940e5853f15de2b845938b250bfe13fc58d8b11085211aa67ac49719e937de1f98495103f0dec23846cf8d9e378c6fa84a3103d37d63ab882b014a2c9405580ad018e00840468c35022637ce5fc817b1781207e6f186cf1be6210c2f987570c3a332c2a8855f105602941e08b25103e02ac06283ad1a5211b46ee4df38d9e378c2528831108620fc247845308da333a6f8c4a5105637ac41f4def830e12f26f6c1ed036514ee0fa853a9bd70fc46f4c37d08e1379e01481129bcb03bc0894de38eae21242f288469bc3114c3004ddd888210fc1fd81129bb7127c6eac3f7090134be18e84e48d9f34bc42387570d9e376c1a4882b1baa02940648b109bb7376c41c4daf88a218026c4c0c9015535e60fd854e9ac332342ff8cd09aab0c241a34d2f8d9e377266ec51b0c01003e00786288d1f113c300449186f61242053c049014d1a3615a8d788d1717ac6b046898c123552343c04f19b91a0e3048dae8cf307cc6c44677809634ba272c4d309c903f601880fc8a03135428041a580660692190c03506410c7e01a831e864700d4191409b805e026a085c043021506f602281bc837701140dd410180620402192c035064903fe01880fe867b011c19e433f808e0cfa19dc0470675140e26a85028ccf1a2433346558d12195231cc6890c71) (ReplayFast.packedGroup 6 0x385624d8e14872f0de41cb4fa7845a16627d2c2270b2d3e8e1b283449f43121424383f709593e7e0528ae29f3b04cc7ce811507fe12027cec1331f373cc473784869f330fdc25284809f2f162c2884ead823a3ab27cac43902293e4e09a829b02253e4631a8f5a9f1f15bc27b4f8d80520d0a489c4e312253ac607b8eb09f170e4c7c3c07f1f0d3e2603a807103193e1e058809a9f0b00d41ab8d5a9f070d9c03d4f81898e06327bfc36b07460caa6e8c367028210a46e84d95810202f46ca8f609efb00840544f7b828211b2327c10b0c9e0cfa76bc027038a071c12c8ed69ef313cc29e443d887a11727bbc50b03913dd61b283429ee7050c1674f7182863d3a7b7c36f065d3db606380a89ed7050c7b4c37508d13d9e1b483428cdb1c643364e57849a395a7b2c30906c60caa7b1c36d08c93d8605e839101353d7e1c9809a9ebb02f41c98f5b8102026a7acc35106753d5e0fb807a9eab0ecc08a42ab854a0aac2ea4f5381ce045214ac29d052a17527a8c5f50c413d3e0fb82d09e9b0dc4264846a84bf004c00d807a832f065c12f42798022006403d426b84f209ac2ea4f4b872a026a7a4c06f00e611b2385c3710e153d1e0238307197d09ee0fb853c84db0414136827b0ba90226044808b0ad93d162158f409e230dc409b842b08c93a8e1b78ea283cb07947884f4385523492317c0310c5d3d0609b8e6e9e7f00dc066807a9b270c341984d919b22364c24b849911593cf606f840d1d910e76068839d0116028279dc0df04c603f22a0c36f0a810a2e278828a9e7304dc2158114831f063c02286310cb6088c0dd4f378cb606f20d8c07300e20cbc01581b09e6b037c799c1290812365e07f8d9708b93cc621980f302293cbe01280a887cf01cc1f34f2d83a2063c0d243e987d20f8c2b883b090630d8c4184cfb81ae33ea4dac03506b2356a4d6c9ad09fe26d2517c41d139d287650e82f9145d3c7678e8a2e933702cc4cd4f2b935204a44f9492d8a3a24b2387c06500c211b2386c4d909b61c3428d870e9e530dc42364f2789b6148428d88d7063a24ca6d2c9fd1b4a281a792c12d024a26e2791c13d08d93c8606180b513353c7e14887c09e3b26cc13189fe93fb07740eb89fc9e3702e4060897e9b9b00c46e64a298c8603f250bcf1b1452074c50b4f1b83c2075c5054d0b86ce342a4d2c9b5083a269278cc07700f20b4278bc8b30a3622c2753c2bb0f8d3a1e4eb89d304c6269a4f6c4e313d9245626c84db122a146c4894e2b8b92173c26d84dd068a11126abc40d0fe5355653d8a710bfe28e2695cd2b097212dc5344d2b94c212d452f4d1989b213741974d0b89b61374214834694d70adc17d4a2b86d60cba4e6c9fb14720be451546bf94b229ac20e89cc8a1f079c0e3443582a20534016442d8af2185a0cdc04303362afa166cd2b08b9066e0228ae1008e2c440cd8435053e2bbc166842d1636143c1b48d0a8a1f175c0228ae1008e2c442878d0a859b011c58882cd085a2c6a166cd2d156201145708435053e2bbc0cd804716221afc2058b0d06c60b3235fc04515c21afc1318adb051613c4685c5ff164d0b360cd8047162213ec27782cd164d1c2e06a83e28a1f07ac6ab44fb86120cba21ac047162210d421c8b24887b199c3404435808a2b840238b111a322c9c21a8b1b087a01dc03c85ff059e2bba21ec4351636011c588804515c234645938119033600a40738ab1059a175c1978b0d08161c2c2ff84e315de09e456d42cd808a2b8416685ff15dd10d60238b11026e0a9a0cdc0471622066c216c137085a0a9e1b384688337066c56c8133008a2b840238b111346268415384350a1e0ecc0894435808a2b840238b11134626847158029004e03c40e4843500f20d1a153c19b15b204cc0228ae1008e2c444d189a105520ab4153829f056210d408a419b808a2b840238b11134626840cd843509f610f41548b04887b011c58889a10336268c0228ae10a1e0ecc08c8435886a10f42ea419b808a2b8468582a7033635547438aee9aab0be46928ae89a17079c0f48ae905f22bba38cc63f01f913ee58d804515c2011c58889a3134235545868d0b19fe346456d84fb164e138c385844f0e31342e68582a9055a0a7c15881149a1701dc03a83471a160c441568ea69e2b07a40e44f139a3e3a9c0894d2d826234b2788c19303593c3e12d820705c1356628a8d590a213c3627e81f109e93c2e06780d707593c262b883db019a0eba783c0c71bf93c162d1859d0ad9397e1c184848b63123c72f45af8b6215442d74f038ae20f5c2d3468b89aa1a2a780c13302293bfe2e9847d19be0ba277ec5010c020cd4225843e8c4b12943124efb86ca0d2277cc57b09aa14743454ef7826a045a670c47d19c13bd629086009de7127c6914ef183da08c2202c49f1c3d099e2de8267080a1812777c25505c13bb6296858b0b4d3bae2c68d4e9dd317fc2074ee789421872772c1f103653b8e1b783329dc3123c6f44edf8c1217d476ec24d0ba93b6e11682fa9db307f416a4ed78bf2175276ac49f087d3b4e29084e49da30504767c0d503193b360a983f719dd34863068d209a630a9469843b381e603c42ea43ab8766155c1d54ecb84b6081c1734ec9869e0c1c07f8217063d0b3609a81e9053e0b32275c4eb07420cb2283c50706893b1e2cf859b0ad9))) (q (ReplayFast.packedGroup 6 0x1e7282dc52d0b55416615f8ceb1fe21e72400c54d100233ac3d250579b56153441d5053a0a60afc67190558f4a36dc3c15053900236dc3f250298ec61f5c1119028904f20ec6db8826a09341244405051814a2c62827c2231c76209a740c15305de38f2548c79d044638ec47643e980da00f401b806707d23a024a8c7a503fa088c77490230bd2083c16a82fb0132051c0c2819f0b760adc449817502e2254413f856f15214136248854d10a5412e15d8ce2a09336dc430504786d60cca822ce531025410e7588fb302b1122e2458deaa083093408182c7050940fe2c78510a07b00f401d84fc8603061c1804ea7857e3a9a729c5e31ca540ee1ff8ceea0731dec4548d6f840235ba720c3ef1c8140de1eb8571206b0e0c1d74ee9844607ec1084cf18c02101c27243fb82220fec07c48939a5e0c7477444f799e213da2a2c44f0d1e224c207421b844617a42a2821aa06704d46ae503184461dea817c2fb2033088c3d5500b8936124c4664ed3875e402c1d84cf9848a17bc67c45b99f6217522a5c54b0b720b52725c037007205c26fcc24f1bf1339e1af862c872f0c741cb48938a2e0c5c27a47d986f2153a32cc1811639191632280fc837b05f4160809b1d0a085431b85830cb206f232ec5890a9d100e30084031da518ce026804f0a2917f6113857d204640647424599828e35f22a6c49319f915262498e548a53088c3d442678bc6099a1ccc37b0731099e11f826688e3089c2be8301043705f4238854d0435135e6c683cc882b0bac714421982a6397a0c8c1531de5003616182c1057e124c1f8824b071a3f847ee82270afa064428b85290a3a17fc2fe859908ee103c208831701be00344498e4b0fb106462be83f1092615342a4837f06fa0642007c0df01f900362f885170b1e144c0da857d0432010405b800f0c62135c00686330b79092e0188035082908662c785f119ce144a0c8c2bf1fc23f7411385290bfe17f42cc840f082216f419080e10cba199c125867303220f3405b8218a05b1474815c5df0c0540a615f82faa04f0afc7e550258bd60ce4211502384020b62194c5d7065140862728211062e02641d5501f881630a280ec2c70206043c0a2501b87ee175212cc259005940660be82fea02f0c747695015828e3bca209c65f062e104a548c65f050e0c5c07d841488270a1c07d84128d1f17843474a8f95220e3c547501387861652808c58f0be2144a807c0e902092e561b6832a969f12847ed4b4b972a2d2c5a74fe99fd20562806c15901d205e2720c5e11c81402e1e9832ea0130dbc1954c8180520562549cc8107222a4a686c5711a19401e8018d5ca00b3d9427c500380ea01bc1184c79819e0282605c1f304612e7e0778f92972b2d3c204840d18f12bd65cf817f15e92bb65768c0a96972d2c2038b4c95db2bb45ca50019ffa37f27ffc3f106fa11e25c5cae302fe2e2a7fec07100de0b3a7fdc51d0b2d0e9e24184850ba615ac173439f873e0e9c2b64ff98aa23fde2af83a886170c2c1984ff583e60b3a6e0c179019e37027f9c30b06550b8e17b82e280bb017433183cc9fe3178422786049fdf04f40824fed826e0452642c22d04461eea5a7cc85169e102c63d4feb857e0aec3e64313862610026a3cd470ad61212281c5df0aee147428145058b0214127f4c02508013f9e5778e8d157d023e5f480ad011e0b9a7f2c28d02122e8473e84630cee30445ed8fe382fa2bda735c2231cd53f862908fdc82af0e0c2b881569fbf14847e44fdd8afa3e927edcfcd086a120c24283ff1fb30e240164fd7838606727e6c3fd070e12027e4c5e31f913d1e01d806b007201a41678280862300ac1888fcc9ddf3b2c0d74bc7844607ec5e34ed79cce1584777440587ee10126c7c3dd1b1d09061208ed8925b1484496421f8b12087a727c60d1c9d055e30681569d1f00f4747443d86b210f2136c34f1e8d04ee09d826c9093125c42442098c1a082275fcd411dad16ce1ba8ebe8a87150c2d94e438bde390a7e6c58f1f99361e0258d869e77049c79d4e5789b2395a693c1eb1a4d38262ef8e089fab0db42344fc3819e3f0a7bcc1f11ef113ae1b984ea8a0f0da42834eab83e23aaa7a6c1411e993d4e0988f529e23130c788454183e215027bbc1eb1eed1c2e264870a84ef04ec13b468b8b021a2a698c0f11a613bb62b78eec9d3f0d9474f4e9d86de3a727e9c1ed035d300605b8c00959b030c5664e8d826a3a32341c5f50d05066e020819a89f70d8c27d4fd186da3462761c5f11d853f3e1b2830e9bbf064c6ef4d2986c634a268bc03b1a2d3f362f88d5895db05fc5764fcb844e0bea777c2ef1ddd3ec61298fb09f930aec3014d978252365a194c53306513f1e1ba846c9aff07cc6bf4fc5865a00940504fc383da08ea7e0c1ed03593efe14c8d249f5712cc7d54fbd86ba030c3144fbb86e211a27bcc36f1ef13ee602181230c5939260d68e49035d3ede03c807304613ed6026802d0386044a759c0cb1bf93a3e1eb83df1d660caa18fc0df02523a3a003c0350cca18b4003831e8d0b18e43424e0d9c1a14da67dc1f519f53ece04a80930ad908d606b81f50b4a08d27d8c25100593ebe01581ae9f5b032c1f1415582aa00b26c3c1331b0d3eae1ab8407071e10f621e831e9f5317cc6d04e258c1a38920a7c2bf1c11052e0a7814b1a6d) (q (ReplayFast.packedGroup 6 0x14b42d446cd8b121f6232ec37d0cb913d62b784f4862b0c9c18a44139f9a3f6424042d98bc2113c1f7841f1c261a3a15ac17302f2021c0ac425984ae09620decc99194217fc63840e58be61752006c00d0e861b32006c2d9001a054c0de82eb01ca1e943eb82d881cb003416c815304aa0bbc2fa82b505d2054c2098cde801b03943ba800d20891dd607282d909d317cc252842185e21882006c447001a10842278ccf093613a2210c1fd1a6620da137c26f0ba903960de80e505d9104e0338069031a392a072c8070bea03943d68801089e0b641fe85f5049a111c006868f1fe2145c15b87750826364c21080ab0cee02b403980710566008c1a1903f038d104e1f685c50f62104c81e84f5035238740328fda8f63154430e47758eea229411190511b12318a3d6c44705b2182c0068e5709020ddc1c4830b0f622004056844f0843108418e8cb488431eb482888fe81cb09340de8261100e111c2fa82d90c1620041f7844f0bc2108420f868f1fe2041c0218355056e0b041618a6f056616f40728813103a11f45f8817b185605a46e68b66903b0adc12685f5020e0acc53882611cae3b7c68b827f188e2d9c75a8a28902702bc115895518c9201e16c87e587ee1294240855f20c51f5e2528d228f63214c3ba88a5119e07f43c1c58909a6153a312c3f7094a12220dec625037a0b643c1880705923a9c63847838f0618948244783837a0b640a9862507ee1294244856b1bf20b247538c6e8ea715ac24346258c4a1d0e2ee87830c21189616c81bd0e8618943eb474382a639da312c1bd05b21894366c7b103f6088c71d89028c4b0bbc48044e99b56207220bc03b00720a220dec1bd082e1d8c8258812882f105c1008d33209d105e6d58752848317cc31241bd837a0b6441d8417205213a425283f70a961b340a3848906ee07f4120854f0e8616243f2483b85ea324220bc417088e13a441d887889d3111c64c844f1521105e2fa8c9109360b6430583f71cae13a43b1888b0446105c17d44e98bea0b6430583f71cae12944404417856e0c742748d2f033e17fc14080fb082d220616c83f7001a220417d82fd1afa088c0a387ad091231bc0bd831d06160a6c5cd48818a960b641fb81fd1afa0b540a385bb0912224c1bb87ad1af223fa400ca9110f11f5e223883b128906f6006885303fa36ac3ba8ee90446408c2f482d501020bec05c824703791c5e5c58bfe85b30b6482982eb0e2d1ebe1648c8a8e2f1c5c00688010f5d1c5e00687af20ae003438b87af910212444294717801a364438b823318ce08b411187ae8e2f09340068d91209a2544462471585e232aa254cb69199e102c65c42d9801a364464e400d801a1f5c16c871509520b24753889118e231d416d8cef07ee1c5a006c7d705b21c5425482c91d4e00344488ecd1289224620c844f088e321a403c24f02a60b8a3cec5870c211cb62fc8d9e8e57057c6154715801a409c16c84a91cc21c5238bc5dd0c2216144764715888e2514403844f057e329c6438c991d16340414d82db18562ee40bd8bf089530b64006902709521774223879d0e2a1c5c20a8e17127112a600684470e5a1cac4a2844f082a12a4668479d889e12b466842d985b20034813844705ea329c22788791b7e1e7216cc00d112200340fe854d05b2255c0a3905587063e823c1c5870f05409e3eb83f7001a3984677814702a6224481187b08f0716143c147d78fae414a7f2c165075d3e96118809f07553b6e64c8c9308162d62740c36f1a311f5e00687d71d020bac00684ab193d3a064408273112139562e284489b93110c22083f9068925560f382308ff70bd465647d785a6003417a84ab195909ce2ee8e16801b09cc00689550f4b111c75382c9146e321c22787fb04ce20da006c2730f4a00341c18f991b921f5c0a98e788faf1f5c81387629b9341642fe874292ab25540064d6982a638f24aac3831f31250e28e8fa4920317cc25286209077113c64c482780e635a21f4cc2b163605fc5dc4273801a0e0c7cc87a507d2111c116823318ce319422784090f3a2d2462b82731b923f723d2c00d07060fa47cc84471286113c11987af04463192006c00d20a511c61778caa801b1e94006883b09260fc44139055057611c472a483b90760aec76d47a58f4a0fa44aa888f0926093c17587af1202023c218c0a5164100363d288f711020fa444787630afa089c2fa828d0c1200342cb85170a421474445888d1fe2395c70d903f086221e247bc2eb1dad1e961f4854d12aa23dc3d282271adf080471d46cda04639c43a143e98b1a35bc83184470c1241841f486cd05923a9c51c8c871a1a113c38a871710f2054c66f46cd8b1a418c3048e6720c90fa68308d6f0b1a418c1c185710c120fa4832815305d63a046fc8cdf0e2e3f943665065888e21e43b18861089e02945388b1b0d9e3432831c4a51a9d41868308d6f07063e6422382d31522113c1768c98a0c335bc1c18f99088e0b4c2b8858d0c122a442278a711a1a329c178824d0bea178422783ef0b1a107c210868f1fe20cd40838517056e40fc15985a90332143a548c79d04022a4282ec5f50c3d411643c844f208941262238c99089e41726dec09f046135be2b88d6f0b1a412441382bb1f9236f417d50499cce41226b7c54d11ee35bc3d2505f9bf62bda82ec8372096) (ReplayFast.packedGroup 6 0x1dba124c76f204608042c481470912153a10dce610bae171c2e285bf043609242c788451b220bac6ba82ef0f66124c3b9881b111622e43aa81091146023c13a47b385de0bac10985d70b8e1dbc40b8fe1116a255445587550212023c44f8275814a2afa124c8b70ea6402a10dce61049222dc42288cd07e209d410d877a84eb398445b8fff115109263d9824904ea22342a442758f66163c2df8275110a222e251861c84eb0bbc13a87b284931ecc44582ef049209d644a858f04e922563b8904b1031092610987b311160bbc124877310360aec7f088cb12063fc400689551171222e3d9858f0b7e3b0c16c8d6911151ece3d988ad112a35a23d9c7b3112b0bbc3b7904b102d1ece3d9888d828e38f23d9c7b308e9222e45c84a3110b00344628dee904b119c4124883863a385243ec521202521ee29381db09cd218e66584c9186921162e287529087215c202887e907b16142c3875a8ea7054c3a98df8905317142df8ed4900f088462341f983f23ef23d9c37d113d1e9e21a8cee89130ddc24446178c2e18542a38d6a8f27080432e475588c63a3408b8f5300ea3bbc140473587ae1342358c07319b1192e06e811d0c95179e2f38e168c8b134c476457f894a387a1dec3c519e90dfe06b83e4858715ec1e18fa68427084c2eb87931cd6238a109c2130bba175c30885850f3a1e12109c37f0426386c432800d0b7e0dfc109858f0bae128c25082c309260ef2161c21310ca003425084a30b7e0dfc2c785d705860ef616c893a85872194006821309460dfc2c785d707e21ac413ac5bf05b1092625287548427175c124821305e909262eb8249112e0bac648424984c2324413a827d04fe31d46228b5d05820b0c76c8247049219140d2437f86fe17743ce857e86ff0ef42eb837f0afe171439a82f519551cd624d849311aa257467782f50f4e24221bfc3bd0bae084e39a8733082a25746db8908836f160c2ef84d509260fc428e850310aa165c3478045036e115c109865d0a9e14042ca837f0496201c44547a797d2210a3aac5c70b8a0bac0a982e70ad612221dec57f077a0034238c1870bd10ef62bf85d70eaa1ecc23887a7105225543418e6310f6218c19c83bc9053124c1f88de9120d11c62eb857f0eaa1ecc2e285bf08e2126c4148201107a1e9c422483d8b061634773883c905316fc2eb85c510fa1644341882890fb14dc42282270a3a08cc635484591a62ee44ad44718b06175c2df87a7108a11c441448458bae08042ae883d9ada23e2414c883112a1ed62c68ee68f6724146db855d12b11d562bf85d70b8e1d5442289051b5602942d8855d05d62564047849316411d562df857f0eaa354c3d3862703720aec64681cb18a11e9e2c189428eab15fc2eb85c7094612843d98dab05761d5444188f912760bac41480a50212023c7f3475587e2124c72186b19bd223ba2bfc5d710ca00342bf87b50bae1ac43aa88f70eca15742a687a68abb17142df84a10aba3b9a358c5d70f0a1ac43568dab0eca10546db87a6905338d413a8c748f6720f46db88288aff175c2bf87b290e310ac223486588a6380242ac5df0a3a180240ad0031ae11e2e29085968afb15ec2be878a8ecf24bc28d893288f30fcc0a484788b63205443e8767111a061c81f885510e221942d8888490cb0e0c7cc88651a8a226a40ac767111a061c42488708ecf3f6443e87671136179c71188648ecf3f6443e903f10aa41144428bb909420ffc3b381191aa22052822c8711fb221f41f7849320893f6681f885510e210147ec888507e241166f48864a07f21c481f88851b6e219281fc871093621946a2889b207a22342508cd4a07b061c67b4899811a05623b3c5f51aa61d9c44c8865014a089c5928d8918d13d5e1b98f56a0772c940bf8bc0a0530afc3015027878a12ea7fbc22705fd3fbe0cc82b29fb3126c2498855080a22127ebc1990389099e13387f8946f033c11d4267851a0b2415d8dab146e390c7eb82670fb93f5e15d8a3704ce0aec3ff8903001a06444028493191536b615d8dac9f7b051c6fc4f5987e637a227bc56f0e8614b427b4c478ae2311a766c0dd0c5d395e32e88e89c9b0dec2a7477589b21dd2686c60b1a1923fe2b788fe9c97095c7eb4e0586ea38120c7c033031d391e2b885a89c2704943174dcd8b9612026a7c4a31a9d20061f88493100134ce2f8903e996b0f5c1d783ab1d6e0e047b78f0298c70f5c80185ae988f0f5c2d64bff894617cc21048cf87ae21e42658189119d2ee62508e1e973716347814b8b8a5a13e25afc40716bd2a4603783e294df146c6f04a298af60f142ca495589463baa4a8c20105a9251622083651b9124e61b082cc9207114c72949019ffa340247fc58b20b523b60fe854e919f11a42b883d706ea0db47fb8f0285270aec14948c588a60032452c89102861332449c5570abe16a2448c4cd1f76133a445c5970b2a3ef4300488181d23fba43cc3d7099d16f604e8385075d0c9e2b98d3d005a0c9c1d443bd814a0ef2201c4d3080503ee07d82808807100c2de481389b6204a3a1c58b0e8520ee08c8463207520de0f98d1a903b134c2de481387ee3932403c66b1eb1200672385bc8f630ecc08c47438ade1d0a3d6c37307c51e960a38cee8d9b0804366421f8372087a201c52108051dd626d853714f515161f785448e87)))) (q (q (ReplayFast.packedGroup 6 0x86c24781f9049238646f7818710d6112c42d875d0b8a16fc0528de28493123c67e421b8682115c13e821b11be22b46c8903c8437086c3be84710681086e22b82c30682084c07d84d30b8a11d43668249043622cc252851b051e22aa23ac76f030e100a22bc4570682061c17f82230f1d115e22b834104fa03ec2e2857f088e33bc0c3872b1931115e1a08451058603ec2e2857f0f1a1e9481142c386820b0c13e81f901f617142e1887310da216c2c6818708062134686885b0eba029470f86cf094a111c6eb886a8807126467b434184fa246c13e88e10f2209f40fc886f042617142c4820109a6408c0a387d919de22ba161c2130a4209f4201857b1452165c112879084fb07e407d85c50b7e0d0422b827d10da2ee43da884d058621ca13ec4570682084c07d84d304fa11d43c7892104021b342c688ad100e38ea23ac5bf01f6084c13e834109a617145dc87b5116a1b343cb427d88ae0d0410980fb0b8a3f8413e878f17721dba22bc1f9042603ec1a084571cd61d7222bc37d09a61e4c22b879712aa11e43c6445786fa15ec3224341868203ec2df840311be1ed4473440384263f843be43418efa07e4731885a8667178466e41f9908a0bac0fc8333046635ca199c0fb11ee07e410984570f2d07e60fc82eb01f6175c2df858d12aa187c30e86830eaa0ccc735874d0f1a04245d043338b1a237c199889f1e06311c0fa8340860302940848fe683f3100c18080fb0426134c47b84570f2e24a424781f911cd115e2908fdd1fbe1d32201c30104261e3c7f0892086030c041ddc78f08e2246a180c301091e0de20fcc37d0cba07e423a430186020de63c88e6b11c10c0607d82eb060239dc0a3847506fa11c43be4301860211c43a6430185763f2428b8187060212fc11083bf0b5d0cce2518df711b903ee73080fb077621d41bc8ce5124603ec73083bb10ea0ccc45b85c50b3233ba1ddce6101f60de419988b70426171471389230f32134c72b437983f61e62199c2131cc203ec1bc428f8bc236ba13ec57b10f9063e113878a81f703ec1998e610d1e063c147827d12ca0ede4628e00851f0a3c1998d38851f39842be427d9cc2253c20287b2831f084c19984e50636139c69780fb1cc2236c10d88d90bbe15dc28c8e090c02100c2cb8595051e074422b80c3031d03ee19982131a5e084c07d8e610436236413f827d001909fe2ef8a6e84fb398407d821b11b2177c13e833304fe230c300844b10520cd42808581115109fe34588a884fb03ec1998e61042634bc4668db7115106560ca820a81f703ec13f831707f62314006827d0ad615c424b83a9077e12ea13fc33309ca084a07dc33304261394730827d0ad615c41998213062e09fc1db80fa84ff0c5c13f88850ad615c41dbc3d7075109f673085c704fa12241db88fd07761522286c5df1df90eee0a3814905ce21a21dbc2131cc20ccc13e848901f6134c2eb85c70a1a0b9c6db83d70ae2222465a8e9b03fa2bdc64b83b70776153a286c213066609f407d83d709ce13940cf8317075605840ae8281056e181c2258734891309f41998213091203ee462800d092e139c6f08607033e16d415b80fb08211226199821307f60c5c27243fb8ae20f5c286427d84263984199857109ca0c5c26083d70a1a09fc25885911b7209f41d4427f892633c417585b71db2222213ec2130666139418b83ab1d3609fc1c683fb0bc609f21fdc4e50636139c01986010c06115c205887b16c62ab402080b71b0509f62af83330d1e09fc13e8e610b8e16fc2da85df0e2218cc2448377105a23d447e8e4b08ee34f40a383fa891316fc2af86330b8e37ac24488411c9634f40b283fa8e2324346f589608a1b0e0c1d444c1918a380400643418ae236f465a43338426148473084c10682236c49b8333121d1306109851b1cc2130448682130a3639841a084c111b20ccc49a44c189820d0410d8e6104260de626988e906f21c42260c5d70b7e162c28b851109f60d0410d8213072f0c7424d8cb88683084c28d85171cc20d0428687bb072e248c4b0858b1e06003424b84c0911b15ac1d443978426398428b850d0f760e5c28d89350b1615c478185a712560efc40dc48f097d0e5e3dd82130a36398440d858b072d206e28b850d0f76124c260c5711e06169c00688c5077e13023ddc2130a4239843dd450d8a1a398440d81871255206e0c3800c8a1b084c2908e610a1a1eee49b83410f67258c6db890e8a1b143428b85d70b7e15c42c58d9f07ae14442d581e709f63e923d3c0cf04611c466bc87988a1b0d04109851b1cc2258449a8397892637ac48643418426146c2e2834119de051c7138d7d0b610d062e28cef028e398410985210b7e145c1a085110b161eec2e28e27204622721a0c2130a4239842e283411c4e33bc2cc889c8683175c27d83830ae20ea42df85171b3e0e0c2e085710a1a06640278e610b8a0efc1eb839706821ecc38887a68f670034462849709750e5e2e283d7070612b424043338bae084c24d8397071a0c7419944899b6e2502199ccb909f60cc41998cc1004a01cc1dc80a91641086e73082d9043640e442c42d98b7e163c24487b3001a206c773858f11160b6445c481b8f66086c2498deb0a9a212a3d9c489115e163c2df87b31dce22b23d9c21b0ee7359c426448990ca09d60c382ff0446) (q (ReplayFast.packedGroup 6 0x1d4614f87508107020c4fa8083108a294242aca69083a272a422c3bf108a20e2358c6b11a3121160b58a4081070efc1a880b7008229442a9808313f620e40ae8167134e1d4c2de8d19108700f426c84df09ba019403c836f06da00b40d789e113ba036c4e981290812077431748398ac613642a984dd0c25020e2b185cf028e121c041848f092e237a3a9c4d909ba0cc2041c4d909ba1d4c1a880b701060f3433986350136060433a8641028e0efc2b285d11fa220e417389eb148625e44e38a3b147e0bd40668133031a0c7c2518f53136520e62b184d90aa61374309816b13e60c7c0b689a8906b136427d483394c60ee452c4829826639ba411c5c90b9e012c0278444903b158c2a9816707623642409c0491c89201e09e837108d51f660738d368f77039c79c433d89b6137419e47a5924e146c492479b808a075c3154793816602fc4c945b983d616e23c3c78702f605f44c6479189b6137c0f381c88f1703ec3604787938606044c8477f935a26f23abc75714a51d563aa89ee8efb1df41b0835f14bd1df67498a6c8eaf299427f8a108eab279427f89f88ea70e34198475189b6137c78a474f92f6260420589688e9b21d46d588328e5729ec52884e314111a163428a24829715942e8814a8e230dd4371470f8ab6154c2d485ad139a1c160fb85b88dc707d416c46258c4a34620a7c5df029d1b7e4e0898f02fe274236ec37505b11b6e0f38d408daf07ac0e346d589923b42369c5530ab616a2363c36b1a31052e0a582e68d6b136c26f850f1d311a5e4f689e28633158c2a98318886b137c26e84348d1f15dc2bd890c8d0b26bc2058a1e8cdb282451c8263137d10d621a8d628cbb136426f8fd28c8b0fcc8124633940a138c52746258ac613642a984dd06d6184e1d783308bd7098c61f45d78bf60bbc2bf45b986e60b622c0c0e1082e34822bfc4a30c4115f60698c0a8aeb0dc46c7846c8abb30c466784b91991070e01581c3068914660068704896f12dc25a8cc689cf088c11686b484b3096467944318a321b7422584310976101436b86db09ce385c37184c112aa16c442a86de886310c436a454796422ef40bf8c308863151c36f86d300be01941f283c30a321b74218804900962c4c5d8817f10c5151e218855d0a8e1b8a2aecd450da915266658cc307722c922a3c04f0daa130477585b11a9a1b62292c5f307ee122228cc4b10e1d1196032806108c9141636e84970dad139e2ee85df0dc613042d8443188621c3a269c5df19b910c621886db093e12ea218c43109261b5a260c58f0be218ca25dc06100ca11a2218c6d5009210c434b449d8812026c342849c8913012c027844888eb013c1fb860b0baa204c26e8d3700da0d1222bc41d1781107e0738e3e8823013c7c1421d826a39ba10ac21d0a8e0852207c2c918e90fbe72584f10a250d060be8b02867b0d941a343338bd6141218dc0e10c16158c1c485b8863302741d842d989b6136429e42c383fa184a147c1f1035d09fe12d820705d1084e5788c0f02fe2e620fcc0e105120a140f78e2e836f2e840bf8af6831f182c80d40fb81c200ec01c828681c30984109818f03f217841f7844f01f6124c40e8249081e1044302860106320384093851b1b6e0fbc20f866d067903ee0fc818f089e0fbc2f080fb042617142df821b001a0ccc441841f0c023bd419a85171a6609fc0db8b9b12bd09fe3da8bb911ad086e2278e00836f03ec16c88c8831f07e426080fb04fe128c4aa821b036e084c2df861d0aea0a3c0c7862684ff09fc147d04b043509fe0fc81b7051e0c6c2df80fb058609fa18dc6c70d92124c20a8834858739cc00687b5106a37ac411428f8b7e03ec0db827f05e2368213fc1b704fe0b0c147883884ff09fc161c2131fc2086a13fc1f90b8a1d4c4798db7127d09f65778b9702fe303210dc1b703f203ec2df821b04fe1d3c481800d0f6a09f43bf427f81f616fc6a9858d03f2084c831827f0bc60b0c3a8427f92aa2314006827f092e378425d8517077e333c2d784291b1234cc6608b2107721e1a13ecdb70f35086e10d81b704fa1e8a147cdab10fd09f60fc827d001a240c3ab427d81f607e410985c509461e2470d87b70a3634bc13e877917721ea210dc2130a4203ec0fc901706360d0410d85c5051d0d0626081f88637084c2908fc9036e07e4161cdb70e9506de10982c3036e148410dc57b1a7106de0db81f90436003416180fb0b7e09f418d87b512aa1e6a18dc0fb0aba1ea213ecdb703f106de0fc82c31b6e09f40fc821b001a0b0c10980fb036e0bbc2eb85bf0636128c4aa888b1c3615442af85370682257c052851b1a5e2c9c4658dfb0b7a02b21a0c9550c4a051c8118843175e16c218dc27d03f2086c00682c301f606dc17782130aba16242698877127e08042c680a50fb23a1440388b884fb0b0c2c4827c858707e410d800d036e03ec17782c30efe21741008ce50aba23aa161c0fb0b8a16fc25189551116157c161878910ce0804672848111f50b0e2df80fb111615d413ec27d04250a3e3c08bb90ed909f62908d38836f16fc07d81f9043600346d082130bae18846ba84a3094214dc0db893d0a3632ba0dbc0fb03f2086c00685bf0c42128c6ba8da11b6e1dfc47981b711e1092618d852509c9086e43281f9843609f40fc824910de052481187908493) (ReplayFast.packedGroup 6 0xdc042816702da27aa01bc00b08ea002c04285cf0ba203e41d6848d0b9e174407c8057001600dc02a80af0ac605ac243814d016e02d41cc84c906e20cf429d86130c9e06044ef464f81060c5c26d89531b220e3418c8d37009e1dfc027808301ba10347648a3c867b06044ea414d875a05ac4cb40578016053423a864f02d6265c0058057029a11d4327816b0b9e158c24380b707320cf451f43998302276a19ec4df001613647e9808301321afc19e853b073226ec4d589a5137a101c4894399947a03741cc464f810a12363c389d088eb02140ae816513d5053600580af0b9e17441d68dfd01f1015e2e7800b013202142e8805713ce27cc4d480b5018603744c889f10f260eb435f89ef01f205341ccc41d0731015e00585630b9e17440ae848701f20eb402b8475133a10742464475883202dc05a8a23144a0cf420e8a2080af016423a848d016e02d451186bf00ad12364c9899910863c8223ac5cf0016026402c85c9066a111402b80b5131603744ce80c307310eb601b84df09ba204a1ccc05500b2020c2058ec91b2e2444246839880af020c18b8a25135e1a1451380dd1b2e123c488400b88ea02ec33d86b50d7e0cf40058a21138a289420e8083062e158c2a983b1108a289a005c6b50cf61afc19e83ad010a02bc041831709b2136c29d870b00160a343c88d01138627cc4fc875513de10744a3865d0d2d002e36d870b0d6a14ec33d86bf067a0eb4042805500b2015c05780830e9e34044f989e50eaa27bc183841d067e193c337800b1e6d1d3e38583ad010a02bc68089c28e171ad433d853b1aa91afe2e485cf0e16111235ac67b075a11d405d80bd010a02bc04185d10b8627c44e48a2314be1b6c5088d0114621ad4148818d027226dc32e82870816280413187c08cf702bc1d68ebb010a27ea1d6c475010a0eb433d84c9098627da33dc0bd14cd0eb623a80bd0b92173c1d684450f26299a1d6c47501760214041874f075a21bc43b867b1386131c35f8845139521de04184db13e62894263853b0db61afc5348a13072a22fa437c083062e21562b18553076119ee25880bb010a015402c808309b2136c42a89e713de14ec36d8307083a1d5419f88bf128e19ac18e867b08b9215604184c70d7e211453b43ad8e9e11d405e8083062e158c2a983ad1392294c52f841d14be020c5308845872a101c455474f89b613741a5447592d611d44c2808512de02bc263897f016e259c6fe874f12d9210e19e870b86ca38aa23ac70b12fa136c26e834b0e1625f44b58083062e17242b185d10aa6170c3a7896d0762260c6c8814d02a211d23a7c0af030202ac4b3470b9086020c183896b010a25bc02a8317130a1c2c4bf80c312ea1b6c4b98855108a12c426289830e9e26041c7841d087921564b4896b01060c5c2e885c3027e050432e89770d6a1d3c4b8828704c63c7a422c085108a25ba385c985010a25bc42a89671086015405784c70e160e3475d896b12d2037404183170e9e3b22385c4c712d60cd404183170b92173c7d6870b06e61d3c4c08445130e107448a4855930a02144b780af016e02d44bf8975098e063429d8987027e05044bb85ff1301210e4b5808512de210c20e898513021314042896f02722116057818c9087020c183884312fe2614042896f02720154057808313063eac6da8980908702144b780af02723e044c24085810a02e405989671bf63c6a042c0b3010a2682309c04d0f2235fc35a4085810a357c309479389b613747d1453b86e614ea19dc3070675184e3c98e9b0c2520e673a8f5a906b0d446ad408394a23f4404147f189b2137c50b8fd31b4918ae7c8862a83e707cc11c47d989b2136c290851d0e5d1df602587d88d8f0d741e68d8508b9020e52884d909ba3dbc52886c70105184e05f80b912e9028e20e82cc8107020c0c284d101460adc0418d2b0c251d4e0238045141d1c6642a8a568c27136426d800d124e382449240a38146184c42246b1825628ca309c71914a2158c26c855309ba1d4c35881610c251d4e0be80828e33020c41c877d14a2158c26c855309be1d4c79283af0b7a34640328079035e2114020817d10de1c644ef8843134d1c663f8855314a21d4c2de803d1a6e036c2b183af010620e40b288350e3226ca437cf1d02ca3a1a422c99f133a17fc4ca48398182266a41ac4db09be18ac6d2850f14391fc601880331355028e0518a508fcf00343f846e394da28bc52d4177810a02340bb46b193ba27842ff89d686630984696408381060cc233cc1f71a350cc61988a508c4b156c26c855309b614dc37185ac86632684051ce9b0c49020e52885630ba213642a984df09ba170c04180a31a320cc47b78fd100f20dac3588ed30cf205ac0d782891e323552358c6b114a11d5e53283b914b5028e26d8d2913de0ee4422408394a2136404180a309f627ba051ca510d8e294441a883902d628f2041ca510106211436380a30cf3059c41c40a39d021b1c5328355066a292c4db85d109b6137c2e180a30a1e1d5c33c8a310cba280414382630fcd19e626d86f9136e00f433c836d14be21dc47240a394ca01040518a231e4207844378fd114be04a443b88630c5e272406d8f9290ef1024530486f9fa228c453285ff14bd218e08e8ecc90bb04cc0c6453b89b2136c29d48458d8e27c229dc5a50a75))) (q (ReplayFast.packedGroup 6 0x25ec6668355197925ee1af8351198925de34a842092eb2f4456c8181170925ce246895892e305fc573496f962a05fc5d94937968624dc557496d8256047c59640c58092031403d496798022b3457245678312062c03d45558aaa159c1d749658442370a4b1cb9717ae0604577495b97d6309c0bd8bb292b32a9c59a817f1651253e05a8ad2928f14fc260807a86c7013c1b1807a928705fc5b8494180822ada085c0dd0215028e02180a2927b2f0c0bf8b26927705fc5df493782fe2cca497c17f150924ae26f85530ba23924143492982823d8a48ac38f1e79244e1ab8d94921f0d5c1838660873334b40708398920f31340e98c54842f15b423f904281f7085c07d490583c6339a47ecb6d178a05fc560447588ea05f40bd8ab28733109c1cc448d91f212340bd8abc91f32f3c2468ad691ef049c3174845872a101c4228109102d23c647888f7153e0e3c54c48f787220e4c65c48f595d22f4c0c08b8e91e332cc54d8395199123be57483b918bd23ae0ed81df187519ce1ab800287170e2c62b4289827e0354144426f81c209ba000c38f06ae02f41e686750ce6199431a80011e952396094812d025e2cea1a1c0c71e5e0d0a471c0d70b4a0dcc1f248db89e6345a43bc3b31e0107ae6ef81eb10ed12360be848c91b308943a048d5988631cc1318b5a911f041c56a817b02fe2b1a064c0c900f512e66068c870972320a1e2c04d03d601ea01cc0391cd2223a01cc03910a60f1442548c997a62fac2c98bfa917f2dd40bf8ac8915f177481448a982a61b0417448a384a206ba44dc0ad0156008c03881c4912f0bbc7a8488b97823a34646431b870e0c6a442c19f056e0a0a1f5c07707d521f668b8cff09eb14b427a430d861a0cba43dc48701da041243bc477050609440e2486f817a3d6a330cf61072219823bcc22d04461de223bc24d05050dee1bd849508ed218e08182868e5b022405041c1838214c439646b587be382a1f8c2eb0d69092e1f8824a8efb190c003401180221df20a5c011029510d600884348aeb00442ba431b80220c6a208c011082109660088258864f004419344138022104a20ac011082921860088b4e908700446e0483580223f6a0abc01102ad204e0088d8e8f1700446c3477f80223ed23a7c0111f611ce60088d7e8e670044714470b802233ea381c0111dfd1bfe0088ce08def004472746e18022371a104c01104111b460088d3a8d8700446bb46c18022337a35fc0111a6d1af60088d08805b0044016407b802201ea051c12301451ae6111877087172a5c1068c40812b02541c546b58022052c35040e58c120392315c1931fa639242b78fc28bc7011c3154581849e1602149c5e3052505560498154800f0474003433b869e0cea2bfc5f30afd1ace07090408d5b038471646a181c2389234ac0e11dbd0a0e0708282850b038414245d981c21762292c4a50a49170e0708eaa8b8317042e185c50b7e04ea349c57119691a460708d988d0b0384681467b87ba3a3a136c03504d903f67938082802700441ba81f51b15001e06e80fc80070e4400386370136000c00480128cdf3cc4789428b81c20a2a32fc29f1be118ae06088348b6f2fb458b8181176914665de8181164113e60be8aba89cf123c24b87028793103406e811d1d910f0e030805f03190556008820702a90e6615285d4850f03841434385885638da19ec29b05910c8e09a8f311d52044c08b843b07650b562988db0851300447ab4253805e18aa07dc307069e0c8a036c2bf020101ae09e8fd480d31314236406781723d6a02bc35706be32c201ecc1905f231d201dc0e104a60a2201cc3c90786218200bc50f0565005601283850b7a28ac1d84013806a0e441ab8cbe8023015c00880390d59004602b80110d2601ac00a81c50d6a3f22008c01300ae1a5400b8011049a03ec15b80390d5a382435981fd05aa16dc3018517067900e600980570d2a004401d803d0cbe15bc27381fd0071015e11180130022015c17d82b701f6093415d86c280af07ec111803980220b5417d823d056e03ea00bc67b0d72088c33d801104c2005c5358398802f004c33d86e10d7236cc368401380ae0046033806b002208e4009806909ce0b4415f8c5480230044009c69103f6088c34240118cf601a4033806b00da0b4400886b9057e005c28b80130d7a360200bc67b057e00e4399866f002d00e633d82bf0d7a1ae200bc67b20561ce2009c03b007a13e2008c06b00d20b4400880130a2e396a009c011057e00ec01e8c3c802300ec01e801309f20afc35680670022005a009c2bf00ce004428c895500261ab400bc0a91c1e1bda009c03916a200f463e80690026005c036866f08d20d1c643840b022a384437f45198a320afc28b86bf08e21a8235fc8c50c0d1af601d82230346368c61c46b58cf61ae428b851b20221aca19ec01500d635d480881c505320cf234dc1b906651a1671d86bc8cdf15bc337467b8bba1e746a2869a8cdf00ec01e8b8a8c9f010c43144f98ade13e202bc2eb00ad184e0218e0689fb0aec17d44d78ade13f2246c1811705015e02b8f4688eb2f145678b7a882f307480f8b40875b04ac5a643998d8209343c5433d849a03ea0a6c5fb01c209340c7405781c2093420b40559f0e0ee426b403781960d947978344801702140058037138605ac4e340378016) (q (ReplayFast.packedGroup 6 0xdb42c8825f1c3614fc7dd84470d1e056c7a984b11cf6270c4e888c90102015a000c05d026e3eec000825f00ba04dc71b85f50c3a3f547fc400180ba04dc7dd825f054e01747f6800100420334050405d9d7a07fc1b8825f000201741ec8e1b0b221a3c74d83e512e20e3429f83a3045e30d40f080bf03e507fe12f800100ba386c2c884cf0b663a6c4ee41f383e6059457a8c3483e713e44b9848d11f2263c0928be7081a09b202ec001019a164402e81f30002033412f8e1b0b2201747028ebb0992332c0ff8c6880bb164429c8001019a05040ae8ebb0962132412f8e1b0b2214fc0008e9b04be386c34789b71386332c02e840d08d20db465d859318b901764db8ccb1192037c634805d0b26077c647405d806225044bd8787199601741e5862e87d705946e1405d8a9201741f3c0b701862ba21ecc3e701a2133a000c3d9026e0fac00043d9928611ac12f8001088e05c426783d91bfa22944b88b7d15d911ae00081411e9a11aa117c93b186500064a1859100020dc44d383e4800308bc33b825f1c36164429f8001045e269c6fe8946854f133c223422f8002097c70d85910d1e0a9c09b8f411c6e3f547a8829b13320aa44cd853f135626dc092822f135d0a9e12f8e1b0b2214fc4ee80018b2214e473d8f4d0b22097c70d853f1c620504234836d054e12c44e189b713a2332c47885490002229c28e8cba817702ec05e8c6087530ea431043cd8bea0bc21d4c6230b9a3992189c4c91d6d015e4ad89d112de0e4c04d863b0cc6015c2a483cc84bf097c189816107520c4c09e83eb88d23eec4f643a984be3d14189813d134e37f42c883eb02b611a41ba89a513cd0e7e2c88238836f06dc608431389de3a6c2c8825f13d60dd410184ef1e8a182422384bb134a269c7b5853f0942130c16c8e5d1aea163c2f8816513b60e342b9823b06260e7c1d48d13129e25b464b85410d7e1b0c4b289c08d8726144c88b4916c2265c13646bf8336274c475827c8a8330c45a28b85184a0f24610439f873e20c46888514862715cc2a084f10d7e0ea4758821706261b0c2ea49db934e097c04384ee93a7190c7c289d289df097c4ef89db04be16444f583750a7e080c6ba817905b627bc29f85f10b1e136c30483ab09de20c44f144ef875615cc2779035208527be261844693db0db41d549eb84be3d1422389a5134e131426189e78b22279a49ec93d186d278e1ba8e0c93b7111c262825f13c616441f5860913b6186c4f583750c4a27940708eb1135a1a5417849eb84be111c2c883eb134e37f44d284c51e8a279e11d89dc93cb0bb40bc49db888e276c12f49e3888e131412f817905b6276e4ed89df934e37f24edc4c513b6097a4c9c61b132527764d5893d12b2164c41349db9e8a148a4ebc0b301722a024e9cb0d02fe2eb24d6c47d1fd12676188840092df02f406180b714f9209e4b78c2684bf209c22384c50986097c7a9813d08d20db44ce83aa88d73f541d5425f904e111c26284c3135a3a6c4d28591146e027c4ce8f39026e097c1ba846a873f3f441cf49ad888e13140b84787823a049c5cb422f8f0e08bc17c8a9518fa244c5eb4787935a312a36fc7870dbd259e1768172929f259c4a749438b2214e2447c88f13a605f44a149d3958a05ec55c495b962a2fac0c08bb28a3314645fb4947935623240bd895b0cca164c5e148278b22274c4a3813d104e11a24eac9cd1831274e4a3813d1ed2111c262859107d611ac4d380aa93a32a345518593153527366fa8be0936f27345a449478b22251c22389a5098a28dc0b849478b220fac22384c5134e26942c881711d3611ac1ba8947026e25d2235c9ab135e26dc2c98dca8407131410143eb86e2130c1f5846a939b2dac2c98b64938b05f458249c39992319c2c98cd6931f2b444c7817d02f62ad24e0cc671692103462e49b79b9e23224cece9b12eb25d44ce8acb02fe2dda23ac47502e126be4d588c902fa2c524d6c04513322a3462e8c5517a60754489499d82fa05ec55f488f96fe2b4c0c08bc88ccb19945e944f9933a223c27c8ad49357341c602493b92762c8a043c0870141082e178820b04ae3fba451c5530ac60ea2140c28511460a0207cc5d10b9e03e24d4c74f050925060218940934b01e44d249a780e601bc234453f86ea14fc4d2c07508d126764478b728a73209c29c846888eb3a6c23a40c983ea03224bec2a90391234674586951ff91486290851d11a125b64b6897c8d1f0d9c1a4432d86da0cb2048c091015915e62bc868e84f3097c13c81589337011c022804115b92236011888c933300c401a802f150525060238940932f077c0ec8b4692fb25f45958121167526560128c8093270b742ea497192e2300a02bc35100ad223601381588d7f156444640f981f21afa4c8cb53130b3ab44c2498f958605fc5b74967817e259a4a7c94f12cd26360bd8bde930b2614080496d824a25b24b8c9711719253e061894e931700d43168637072a3d2c0048cbe930f3ecc01641e7809a079c03d49859722098c5c34981818e21724bfce6f17a525666028ae902fe2e3a332cc0502f62e3a291cb05183205fc5d2400387223d8400186370a46199419248fd91fa25621d6c8e5075919861ab866092fb049c092811d16f1032602480c891fb23f40be817b154923f65958181155111d623a88fc92f7) (ReplayFast.packedGroup 6 0xb64411831d0dc6013426d86ef0c3e113c50940d78022020c18b88a30096012453b80d70a420e3c74840d78092013c041831711460b64532899f071e1d5c37240118dda1b6c1628a7700221e4c2a9855b0b52035c1ef85c9098618742e783710dbe3eec32e81e70892194469683f10ecd1b7e2e485d109b6137c09e81370cba005c3c886508023158c2a984db09ba1b7c47286df0986172404183170b9e24b420689bf027a3eec224831900211b7e26185630b9e120436f470f8a421dd2376c4db09b214dc16287110e1d148626d84d90a42234c28d88d68db71b6c2ad85530b4e29dc0418317114610d436fc0fd0ee91b6e162855b09b2154c26d87110b5a14da30fc4d909b63c5a2b2c9cf02fe267a222c38f07a103f626c86ed01fa126c24988c6858b156c2a984db09be1334268871f0d6a0f5c1ee82c5094611147a985650dbe058c0b087390b5220dc2878e99108915966c4870e888b0b1453b8a4709a21c7c38d89df0b92156c30f84cd09461e4c43e855309b6137c39885a90db6362432e850f1b4a11147468d54888b020c01a800b0dbe356c4c581650c8625a4756896a858b134421a871f099a1e4c2e4855b0b9e17442a98737095e1114098841f1a5a204c16285650e720a0c0f685a88acb058c0b685650e1d1ce629d87051b851cde26884350e3e13343c985c90b9e12bc20c844514ee1c6c4ef855b0aa61cc42d486db0cba020c01a89fb14e229ec6aa80850f8a1d444fe47318a761c3a38fc08314ee25e4496466d90460b64027804b09b2136c38f87310e6e146c3714651810600d44fd8a7b143219b4042875306b619443cd40d781ae0dc439c49c793ae282c0ef8a0c925b1bb43ba476785ea2932376c4d909b624b426c84db0ecd15962b185650022362404b46e79046013c025808309b20c7437686e70e3126ce1c78a669363020c26c89b11aae26ca4bcc40714e121160418a3f138e25e44228a408147101c051471b8e36020a4d8c08313fe138c5224753824a04ac4d846db8db61d4a4ebc1d503a6286a4dcca75096a29b238dc407081a26e218ec08309b21ba4380831d0e3521f64eb80828d6321f435889f293bf3c94795487d825e04b44f447a5801a1e923a7c0e1009a21f43a78282933313fc38e4729918a2662393c7270a361ca216cc06500c60b624d6c4d50782265a46ec58d13b502462c685710d9e024226ac4d511b9241e4d68906812302442b6488f89f2263c1c7888e93bb327464c84b3192d276e2d78ec50b59275e1a7835914a926ae2538fa9095524e62fd82b291cb343c1a2482d8bba18122c9ccc70b26334a3e4cb691916098c62441cd839a071216ac5591b51073616a81cc8daf142c36b47c5896a24e239dc5d308891b36097812716a9153e15f854e8cb70afc39d463181ba184a2cbc59307a10eb61d688e50b2d091612288688b2f301c093812b167d153e15d87c08a970aec3e145038b6236ac3e445018faa36ac3e244d5889a26aa1e3c4d50b0639321a3c02b068d0ed615f82bb0f890dee0a3837a875f0f5c2b883ae866f0aec4064293849a0a1a122cdab1059081612282931ca506ee26a851d0bbe165c28185010b2a40b430081d3066e0f1c1da812f0c62153c32d8201040a36ac0dd441b8a961b32149ccf908360a4a15cc2b91f95096e103825b0339274e2ab855f0b4d26be2c98cc492e725cc60b48dd88a623724d6c1d503be312a47bc9d701622b6205ac1df016a23da3d8c0e1129e1ec2381c703090d09ae6048b4104c62ff20d9c0f7135902fe05f826b036526ae22888dc933712644cbc451132d2666228886a932f114c455499188a611443f6498d8a6a14cc03d497192e2304a4c3c36b1fe5261606a8d008dcf125c24c86e692f73abc0128f7492e725cc4c68b6c92e705ec5d1497197ba05f457f492f951224bc53f496f96062e8c0bf8c1692db03a40164965881a2d9a4adc0dd1c250f861c183e0929f038476e478d81a2021a0cac45308a21e32044c56d011206522aeca7714e212d44fd44b7896e157247cc8f919a9251e1ed83d500f5250e03b8a909283329c25a8c18896f12dc61584b3184d24ee068872c91f330d425a8cd08e57155c2af85ac8cdb020c18b8a09143219b43958f2c917f21046d58888874b0e942d646258ab6154c31285a6914f050c6ae4659977619645f948a5911a2654077898691230dc47d6483f86ea0dc42d7483981060d6c1a78a5a8e130aec15f87be8ddb1c24393831d0dd91e1e58e817d17e51c8611187988d87125c25e434186822f7a35fcd8912e919ce2af85511fc916ce6168bbb02fe2c72137cb05174a06045f0419784de065a19fc66b067d0a8e1518fd6891b123445f88f883ff07fc53b4541a07630d229fc1e1199907fe21a8d90813b02f43394015813a005202ac35100a9072e0e581fe875b04941d6448d828e123229cc0d31de1042e08e810a862b0e0418a42538172094a02ac0bd00a913be5908c3102fa2fda235c2f50a450f66273870909261c821e5ce1d1eca1122153c5bf1ca900f601e8c5a850302f441c425f97822fe40c08b2484a32a3c1c9839518ed08be0f2883f055d07fe6ef81cd04a20a0a0f9c1ed017f0a040d9405d9be630d202bcc3115160e5461040019286111c000813d04be015c0b3889080af111c12f8001027a2244000813d08d2))))) (q (q (q (ReplayFast.packedGroup 6 0xc922e7c1870019099e13387cc8b9317bc11f45b9809625d22cbc5b110d61a2c42d4587819e3bc22b6c40908b9159625184cc8ac72b841488abe8abb042455f400d801a0de22adc04b0c3114ee1758552848f04ac129406780ce0694461824711821a0c44a4247848e1f8415f8fcb0ee1091e45086e9082a22e46db88aa834b177430885870ee103c608c80f10a75019e42787710ab6019c45e82011b7e230c2fa8fe11182339445c87b5117622ac0c389970d85019e3b8884f0d72019c67587e080cf1384427820104c23ba42f4902300ce18dc107895105f6194c0ed82470349156e42787711b6620622a9c20f110a0bea2a5c29505910e8615d862687370e841cd83008a7b171c157453b883e3bdc1424537a0063f4c7fa82828a5315bc4c685a68a4314f42d3423f847e200228fc2eb0d5913fe6f4889e89c737741b28fa31bce37221bdc2eb01c2093c1a286f707da0dea26fc22d0a5113766d5881689b723643fb44d99d66150226bc2b3028a0f12005c00b1d8d02460058090817f002c05f448980161ec2236c00b127510f6005894e8113002c0444437801622921d2c00b0749065e0058196886b002c7aa4411801623421ccc00b07310fc60058976842f002c10b43df801621da1eac00b0e590f26005866e8647002c19140e5801603920a6c00b029909660058258831f002c0c743c18016410a1d9c00b1f650d6e0058d0c868b002c350434180163ac214ac00b052904ee005813a867f002c782433b80160eca190c00b1e250c7600586948633002c73f40a78016029a075c00b01d50ac600582b0860f002c21b4301801615b216cc00b0ba90b1607081a909ad0b0667e8874855715642b085a684db046408b802100de02a20ffc00b0c12264a0f3c5df0582147c30141dd88c6148a0e6c55f07121dfc28941c9834e06720d7c341182d053e00582ab05e5052e1b48d7a807f0d5c01f411b857e152a07ecd25039903e61af859681af1c0c6a34099813223da051c4c31121020e1cd898680070d5c001406d88320c0201ac03112250046092806c801700440328061006a11b400883f1006a002c04183170dce0f6442a815d1ac500d600882d9009e0124005855b0ac6173c2a98035014613142648a770902079c2d389a10a4220cc24a86f2814712c400880a30589004607c800b01ae05040088f2881f310d453b801101060c5c4518d9081af03e406b8a770e3610d4008800b01060c5c2b184d90aa6136c26e8d9112a60e3442a815d11ca03f413687a481fb020c53689bd13c2296c0948f3c81f310d453b80110016020c18b881c81af29dc38d84350022002c04183170ba2136426f8d9111462154147870502d61a1478e87e7091e1fba042c1331d9d004600580830ab6154c01a8a77002229dc21a800b0106021406b80f9080e1c6c0b48a3e81f300d4041811b0c3d035e28b800b031200d42e884d909b6137c0b3816b01fa1c6c3698fd30d0a357478e87f50a361fca042ca77006a10d4005808301ae053c07c816902b6052c0428407147d03e653b80d7029e1c6c07c414f8106046e1ca898881f300d42e884d909b622cc45885df029e1f7c34882b70c05035e005816b148d021642688ad0292276201fc391017a3d846c683d0806b002c0418317114613241eb871e8023132400885a713661c3a008c4db09b214dc00584c906ea1892005c083062e136426d84df010a018c026804f05b2002c3aa89f90e5e06bc34b400b810a0b64030806300ca0044041831709b2154c26d84df006a1c9c00584b51c9211b416c804f009a020c26c84db1406284c271872e8017021400883f1001610642324035810a0b6402580490ac9002e16c804f1072012c005804d007e020c01a89cb142a295c53a811f03ae0c1c27f833f0c5102160088083062e07fc06b88a306e23c8c06b8083062e0c640ff88a306e221541c680850022154c26f811b1c7211b428b8e49028604dc49580f902ca3c744d8411b810638e423686dd026e26f44e783c914f2342c52d408593ea02140ff80110106136426d84471e9238e420c86dd14ea1e9408d807b08220dc452b8a6114e6011c18388711396047c0e48047010629d41ad8035062e0f041c8833b130619ac31481e103ba1fc4513862b140907260418a7513ea021418b855309be3924041835b006a0c5c3198a0506420774423411b81061b7453a835b006a136c26f811b027a050c09b89bb146a272c06e81e30c260a3414881c9142909b628d891c83ff07fc00884db09b215743d241ff83fe0044041803509b2154c26d8a7513f229b404289b906b2101c09689250e0e10d448d8d91092a0c74166826d08321a1c52d431d89b2137c0e781a1035e281a0ffc01101060c5c26c84db09ba14dc06b838d11460f5429d87050b720d142ae86b1138e003449388e114ba0c1c1368339010a10f44f940d783fe00462e485cf0022035c05184c307bd079e16c8a7881470b64027804b0962208c1f880a307ae079c18e86e309361c32051c3f105b2013c026804b0cda1fc43ec88390016020c01a8a6d139e028c52d43f190460b64027804d0096136c53a8a1514ae1c644cc40d780220b642ad85530b4e035a1efc48909750b16041831711460b6402788390096002c026803510460c7438c81e7071e1fc452f8a53014627220f3c04f0096) (q (ReplayFast.packedGroup 6 0xb3c0048aef00c2018c4d1829d087a0b4200ec0fb01fd0026026804b157e158c04d801d001201545584009818e2a04017804f1622018400f806301de02640048355069e0d441a98b27161a2c5458d8ea315b6023433d8fc68013026c026804b15c22afc090800901c62b2c0b18af681df05a457b40c782da2bda00ec01d00c6098406381ad15b5031e025826315622bdc0b480af82c625d204dc04b157e013c588841d1636106425d408d80be018c106823900050156325810a801307541488612800703bc001808d180a015400488f5018e04e40c64055811a301400480ef11ea01545a4808d180a00240778bd311ea031c0018ebb18ce319418f86431bf618e47ae8c6080fb033475d404584e20b62007c3690dae142c1a3400980122d2409980031302066c5748c5b10ba3e2476780cd1d1231845468c55024e003c5e98de518ce0aa4483807d1e923192007c1330006260442e8ecf18c22ba40668a8d001e18dc150400f80122d2462d80031f123a2462a812710ba04cc7678c61015e26040cd80310c82241479d8ea1001e31ac61d8261138213cc0d840098012315451680e70266316c780841f1a3e059c1cc82a9151a31946338c4b120e04bc022809a80fb02c4017807c813700bc099800310ba3b3c05780c718c22ba403ecda71f150026073809a8007000c5c7800900fa31940948b4901ce04bc62a809b9f26316a03ecc5b0012000c5c78d3100fa3d4c7468b49024e315203ec00900062e3c516842f084e0b640708d2d1692049c19e8c548013047c00482a280ab3a6c546400998d2000c5c780091692047c0ad8bd30896319c2588f53098e10640928c6106ba059c22e8a8d0cfa0e4c05d8f908013047c6348003171e015409a8c67081200c42588a2d098e0c8c630835d01362f4c18f80df1e6a18fc0048419151a3c0408b8027053e312c022807d0c5e1e6c0e88c6b0b8630ea04dc4c718c2319c2048107013501566338055063e2f4c077c0ef023d041e78383e681df057c62b409b80062e3c4148419026603bc63384b1098e3e546308f0711de1b1c1c9819680ab047c62a8055151a17fc63586430caa000c5c78133019a026c08383730f160f140e781f1189630ec02282631e5a26d42708c5d07463f12083c09b00062e3c0998c5500aa2a3463384b10c8e19c42ff8c6b0c8600c45168c6106ba15b420c8f01022e3a6c0cd8d5b120e23ac154828b055a0ac204dc055151a06ac630807d9d360f9a02ac009011a06ac60240098c8e19c432186390896319c0018b8f09623184268835d072604cc2b6886f083225fa001c11f03560b745a4800301760c82001c4b10356085c633829718ca0b745a4800300123174630835d02722f4c03e8c5f020e059c546802f0102015404d8ae90c6e18ec02480c71f72198c0e783d10a5634fc635410787260c8203ec1ab042e319c6308107024623d474d8f6d151a01f47af4123896206ac10b8c67052e319416e8b490006002462e8c6106ba048c31b867f08ba0494418400998c20d740918107080e3eac22e800911ea19f474d8635151a02ec7a5400398c20d740918bd30832107462f8167151a02ec0408393013618ec331883107a23174203866100060c147b38c6a8643059c54642dd98ce0b7410b8bd318ce047407181ab18c212c407f86430c720a5c632835d1b2e106420e8c5f106231741c7886f151a033474d83e70ba20c9210bc21702b62d2210bcc67035631847838ae90642047406e82168643056c5a48c6705bb1024151cc65052f13146344217832e075e7528f8a8357131c634419782ba2a32092cc6718ca101c62e8c65145a02346028139024a2e3c073841f1a3e34b421e816908660fe42658c5b06d61e2c7c9832f035611da092c08d180a056c5e9813918ce1064083812301c623d46348c5b094604943678f6d1d363184010807d151a041405d83931bf2026c1798637051a1932092c4c7023f023460241158532377a046c08d030a25645f48664817f10a4418408d98d2061c14b8c65011a1064219843b0872317c1f58b49006204541a98047023e02fc166840918cd045605c80b3151a3a6c57440bf811a10cc21d811517a60fac0928a2d039e075c62a890703c623ac0c98c6b05160c8416c810f1a4e142416e82a3042e065c27680be8a13061401e41d7824a28b409a83230cbe038462581d71e9e31aa1f5ca2d0a110456046843918be10ec2198125145a316c7c98c5507d604545a48509883e10f4696411582fa2ba408f81151bf631821f5cc55039e241c0f188eb032625f41548c6b0a12356208ac0310bc6190c15f800e811b02346308dfb052e31940468c610b823d4c0928115026a2d2408c819b15d202cc62d82a9120e0faa2e0c35906a6317462f83091d3d0fae62a8031023e356c3218c6708120042046cc5b052e31941ae80c1024a045409a8c551ea62d24018806f00ea046408f81850552312c48380451ab6190c0468ae902fa2f4c1f580c1169200c43168637151a0a867c58c66811b2d2408f80a9004602345e98f3b001e30ec13081ac824b03bc092429798d23d1479c812597a600840be80ad15d1047e516812d0256047c0928c6518aa2e3c5a4841f01ce3d4c15082970b82109c16c45d180c201d403b8566864b047406e864f01fe073c32186bd06c6199c6358c5d0a4e) (ReplayFast.packedGroup 6 0x1b42fb824f068a063c1f682011cc222dc4aa8d9109fd01b6455806d1a9622da036c5f100da1ed413a837880db227c10088ab0bc201b471188b680db01b4341877280db17c46ba85e10b16205c13183350a2a205c3b7889b057601b2131c10907e6108a113cdbf0edd08561c38486841f07f41074201842a21b41dd82270402248c07188de819708b406542278f1e248411380ca84b3137c06542158f1e07ec10a822309fa20bc12a855305f60afc3f74215842a0964491421587760bac3f78215040325541008910842b1e3c49082b9105e0bbc100891112aa128c46f89211d8616241138ffb123d0806138841904c6248c10a868310da1e3c2fa8d5311be080420d88ac8403098c491868310da1e3c100858d094e311c46f82211c7509c641782bb19c61e3a10ac419042a098c49142158f1e24842fe886d0f1e0bbc490822711be029410a86cf04662b8a10ac25505de17d411382e90d1a06d410a42639a96244212ccd4511bd08ee07e89da819708cc00140a78196029a10fc3ed1bd10026004837a842f0024294420d80120a22104c0091319035e00480d683d7002421b41d1801226a20ddc0090acd06c600488a88027002400941ad801215d20d5c00910c10696004831a832f002412c418d801210520abc009064d05560048412823f002441a40fd8012204a063c0091e7d01ee004873280cb0024385405f80121b82027c0090d8100b6004802c809b002403d404b894e0024175858080930bac004824f009a01247d4858d0be6038437b860920063bac1838e6700963fd428a81eb1a650136004858d1cce093c07085710c1216a42d6837307b6013477585f30412039437b830706020e941cd83f907661b44162804f0e9e0a0c28a8d14809f00240fb8e2f0cf205e2026c0090b1a311c2b885a90b5a0dcc0268d431b4235d417286890b963ae402f827b062a05544d5404d8b1a311c2b885a90b5a093c73380e10c12013416c861b009e017c0fb8e2f00c723e4006405f8012093c142828303e2040c4a3404f823e201c142404d8012163462385cb1aa61bfc25340498012093c2c68e670ae2012476582e701fa400c29b856b1fea048c14181ed0462251c7858f790b4d01260048049049e03842b8858d0c120b7c0ab83010702012c2f88d0506821002025c6090b1a15c416f830107020ecc1278e67001215c48018ff5050a0a0c07481ed005a08c44a381a900e61482024c24f0b1a399c6d08d7505ca1a2478785cb0126002429b900306523fd41a48285062a25b200cc57b03750026031801900120124025804f0e02013428c805f0926126c72f8064809f0064004820d0092012c10f8049041a0064004804f00961104264848c80c70064004820d0092012c10f80090092012c2468019041a1324027804b00c3334422b8cc2809b006400481d080330024024804b078625d2004c019009a00240a983d8801300240268505003100260638008809b013400c806300c2124c14e4061841a012402580610ab613242a04061828e0024389815300c1019600486eb032e0692031c06302a60024032818d0de5019669a800880c701341068049009601944b786d500c50196004860f05e9018e027804b19462e8c20e8ca4809b01340a9820d098e00243078049009611aa030cced0db1017e0d58712809b0834263806300c2019402f82790092012c02682eb036d0136004860f041a12bc26181b10032131c030804d0092012c03182d1127209f4077c54f09260ed200cccd5041a018402f8f810092012c2a340098012085c00c823a803704245cb401984c6006425087b502a603ba00cc26312aa08341eb801b0032056434181ac84c7255410683d704c61a0c08381ac84c707440778d5283a3083426381d0843f131c4ba41d1809216e20d6c4c104c613040e886ef00ce1b940d6864483a312540e88297043e0f1c34f421f892a3d64138821f0d910a5e37c8f590e3907460e881fb0d3d074602481d104e337dc35242638e461bcc36586a703f6087a004c009042d06b603381090d8900261318049001206b437a4263841a098c1388701092e0a5a138c04900c2012c29284e704e1098e20c8263053b012400486f1014a1a8a14bc049041a018402582719d9e151a131c44d092e1194667420d841a08ee131805f00c608ec11c42638df6012400480a50d6d08e61168002841b398410682178dfa012400480a50d750836031806509822374031805f0461074605280088363013c02585cd0e7506b605286a88357124c3804197809e012c1fb84050892119c2fd86c4831b179c37841398922246209ac175110205e2092c233190a000a091c52d2021048611187a281a30344050411f9d823dca083c4a1090a120c2af85cb1dcd03ee2c6835a81df0f346a140e38b0a0b0a063c14719d902be60f8b0b02fe2eaa04dc2e305e5026615f87d4811b30644e28be0803f03340c6400980962bdc004801f015e2ac200fc00915b2007c57b804f1622012c55f80dd12ea148c16d8b210862061c58d841d00ab0d4c799400980122bbc02f8d01009e2c4457b815f1596012c55f816915622c8402a8b24803f2bdc0278b1100962afc00f816902be2ac45908acb164a0f0c02ac4b1098e131458a8b1b06a2107479a401f80960b4c0048aef00c2017c031806512ea1504291827908fa))) (q (ReplayFast.packedGroup 6 0x50c0038c9304c20db40198f71188232840f780f9018a0e4c54b40b7813630440028ba102f62f6c03e8c97193e0d441ab8c95017e324a051c1d303be07646278c71022a310204dc011098a327a03fc15d152d004604d807f192e00145d0803516b2037408e801101463c1c0ae80b595ee2a5c0eb8c9c814700440028be9036d00460028ba117b600440bd8c10813b00140db409b8136173c608409b806a2d6464e840d19260db47bd407f80fe2f6c0028ba10302417a03fc6d500fb001475981b6806b00d40ad801197b600145d08181002101a66fd8c9680b305745ed40519062324a01acc11000a2e8401a8c11000a05d407481b71bfe000c17c8c7104ee0e2a01ac161005f05ec5ed4005800a327a008ce7b15ed0016002809b18e201fc5ed8011098a10ac3dd8f3916b2049c6e88c95008e3c4464b8035005e01f454b403598e207540ef81e303b6313c62b8ca101da3102017c0351252324a008c005002200bc54b80bd00a100be0088059005e325202cc00502663a6c7ca8af7005202dc051402f805e324c002809b18e201fc0b38bdb16b2326464e812f122a01460288c96805f001404d8c7100fe00440b38bdb16b2037c64c8c9d081200bc62b813300a2325c05b85ff15ee32841b780c880a3131c042402f96b2014402c80b515ee05dc7b64011993200140088a9702ce32745ac840900fe2f6c5ac80df013631c4097802f192a011c1a9862f03be076c0358c571882324c0f984e1003900be03f8bdb01be0014066809b18e204bc0998e9b0182066c31781cf03c61af46504011813631c464c812f00fe2f6c00281330022325421c80c11f2a3d4c01480db16b23a7c64b802f05020e44649806900d618ba017c8311db5004603f8bdb005e026c6388c99025e00140998f311492011c1a980111ab6190c04e8b59063e327204ecf530516107a008c07f17b6020404d8c71000a04cc0ef81e3040601ac62b8ca10022019464b407f813631c400288291e8a056c20c843919321b345ac8c9502ba2a5c7838af7193a01fc0588409013a021464e8c99192e27741c982b10d8d027664c8353008e2d640188c710d9a12c426382cd192e01ac008409b800a292419185c719223a24746829b173e3e24251809a80a70a7c0f4865f004e0712008cc931db6243a002c00501ce044c64a8005182202cc638812b025a3264060816f106225ec74d8f5319263b6c64b8a970022014c04e416f822632540968c990182304400280b303363d4c008412d822632541b380051f1a3ce2089cc1102263d145ed812d18e205f479c8af70042357c098c2f9000504b600280e6822700147a98c9906a63044023800501660044073ce8d192100465ac8c99002202e62048c9c80d731c40ed806a802330440188c7105f2315c09680b91ab6190c00840b998e207540ed8c4f1882064c7a18c9080d701ac62040058172039c2158c990872325460880b3000a12d464e400598e22d6464c8353182204b420c8005193902e608980b917b5044e0898c111d363f8a089c0e702de02e65cf8c90816702e40598a971d362bda073c13101ce10cc5248113051709c469642038262039c52481d503c6076c6278ca118820a2c1e440c186ba0744051ce9f192d01ae63881d503c6313c46d8ca080d3011c4188c9480670db4034806b006501a66e984c3192e0d7c1a88ca1192a10a47b540339742030420c814316b200cc1b6820300d2304405182b9039e07640268c57019e05e215ccba1023a18c41469001036d01a60a180688407050c1b6806902e501ae1b68f450856080c0b9842b00d503061b680c1027a11a2060c36d040630440518d6116b2067c6388dbb1d6a1df2051c0c1017202cc64b8a9715ee0e8c05142b187723c1c57b428f89da0a3a0e8c35306b232541848c9281db064c07681d118e23efc64840ed851607b452480ed1d7d074615b8021005207440f2428185023a82156c495093608020f8c1f109e63ebc75142a38ac20f52080c3090a0e13ac7bb850b03323f3c1804005806210242b68d970cfa1a04002863f1ab60af408042a18a2e3e3a14ec29d126105fe5438a8102fe2a2a14ec8e906fa1e640fd8782833b06fc0ce429781ca1e5c119822300050a2615a834102e509ee11c8763030e09ec3af88490eb90a0e11c82830ec508e614e87610eba0a5c13d875f0512128470d82390b621d643ad8ef9119e1da211cc27b0ebe113c070849b11061d942a2856f04710a763ae8db70eb50a5e13d875f0e7a0afc7f8875c84f709ec3b4875d052e1d8c24b8453204e1d6a14bc29704f610b43b442978eba1dac251875b0be6386c2d8827b0ed214742bd850d1b6e0fdc3b0427b84f61d8c4aa82898ed620f4701427b84f60a0e141876084f709ec3b5875d07ee1824481874704e233a439e4283891e39cc3ae427b9a8a1d6a11cc23304721da213cd00d02e909d64a18ece84e317ec21e426389621ca2113c2bf0fa1048e03680e58b22032a036c06d109a1dbc1118d6f113d01b607288b500da22cc3b785830d06205c0dc8d9c81cb01b43b788b70bca22ca036c8b500da1dbc0728e59116d03963ef80e511622f1c3b740e58a5a15bc0918d3303ca4012036c8b504c621340368227116d01b6131884d01c201b42fb895501ca093426e40e581ca063c1f682011b220524239426381c2) (q (ReplayFast.packedGroup 6 0x35677380d481af00e4066885700ce17c42d88ef91095033601c80670b1a03342df85f5101a0cdc08480d70c36222a06bc6090c4631d41918ba4819b212c3da80cd10a100e601c80d590a20334425403981aa215c01c8f9881ab17cc3da8853030e0fdc30480d5101a10f416587ce81ab17cc3da88531206048a066cdb7024500e6066859107c20e0c01c855f20c600040068cc713363322066c55f0942188c1e68ee6818b033407640978b7a055a02fc0971112017c6d5884080bf406406a896100be20141268125012e222402f880501c2177c107819f018a0adc704860305422572062c1e7012e22240fe8211041e067c2ef800f024a017c40280e10e4a0a1c081816902c608040628f8f12ba146c5d78e0909a6092461b8bfb025e094a062c003024a145c0628de10c0225744ab844b0d6a082206ac2010bf204942c58097111207f402f880501c21c94001820f042213dc4ae81a1018a14443d584fb0492408c2f48397048e0bea062c097111207f428b82351a5e408446640978f5607ec111805f100a0bac127855280bf0afc817403582d200d2027c37502860132017c2eb074d00b60b28212803311ec0d24007809e09fc06b82e9070e0e2412e802c800b001400384a31c3617cc44b818903a5001617880071cf6128c70d85f30fca132c4a282a9054a00142f984a31c36132c4a280d51a9e157c2b0855112aa05a40af816b012e00643c583e5076234a421f805f03920c3200cc4cb06d60f4c0358123005e0802003c019000d00be24a8cd48033039422589550946006444b8e530c4d00663f28955094600640c2802f0f5203143cb418590e6221c062c49319a900be4aa87e51cc6096200ccd4f02d60c4c22f84c91cf6066c2518e1b0be61f940c28ff7050600bc1e588f10d321db400c8776805f353c26589550be61f94213816b005e0c4c06282ef05d9031617880c503ab03bc66a41d389c6132a0e8c06b00fd073e31186210abe37320e2c1cf03a607446d587c3038a086c00641c5839e074c6d587bf1cc207140ea81d10f86075c0ec85010f6a12842f885030d1e35320ecc4931eb1075e73081c5039e07440e98dab0f86113c66884a1199e124c28041d5839e07440e98dab0f86113c73081c50f9600040ea87c70f7e36dc66884a10a0107561de87be83a71ef40e887d3021239040e741d183a200341db81ce83a339845ff81c4839f39840e281cf0be6074400684a3084107466d687c0839f1f043e882050fd907163ee8dab0f99028e0518b56838317d43da40b982ea05e40d980b8836f37ec73d84d0833b3acc78384d08327054c083418f8576196a0bdc2450e9a36dc45f41778242064402c416f86763fb2073c23301cd01b624c849700d905562ef9028828304f47dd406b80d612a44b28cb682770e242b585c701da118407e81c11f9e0a9c088819d0059004e26784cb0e56274c0a08012825b31f41ca8a94820309445498c7a819b3bcc24f8101019904ae73781279ea605c207cc0f9082e306c2048b3c807f020401f4121829a03b208ecefb09a100a608b811900ea00a401381c500a1045619c80a515f5044e2e58bb8821707b411741018ba6095c07a815481f3105c203840d167d03b624f819109d23882073c0330005036e6a288fa819b17ec0c740c985d6056c06040c780de0412062c2330592314c3bc8c89092a126c26f8191006608b426d8e6d0c4d030612781f8817f109c138404581c2011205ecee51bda16a205cc0e9027502de0528866816b134425b800c81670a547b94063899a018a058c15f05d1029e15f87ea814717ac636409d892a080204dcdff0a8d01ae03584a880ff23c4091407d85ea054c4ba406b88122d7a034cb9506560dac265406583ea1ad4118405b84e6048c40f85b50c290166176800e80a314547b3851280873b8c82385ae806708b409040318ab20a8a017c34507e1004e00980650995007663a8ca70bfe32ba008c5bf0a79003e007801101663042008c00f000a2e840088af70162060402c8a9680233a6c0078a97017a01a2007c007001e27740088005036e007464a8365001e12c406a83e3071a00c40088af7000a2e8401a8b5901ba047407f81810c862f6c31c8f8700fd0076008800f0962001c64c8005174200d45ac80dd023a010c1a980310c5e027406a802f192600145d0803516b2037408e8ec9003a0e3429387ad194100be1b581cf00d604fc0264011801e001c0028ba11cf630446e28eb3005d003e0078035000e00cc0088c988067001c64c8005174200d45ac80dd023a29246cb80ff06ba0d641b0835303a218f464b8c931942325427586490a0e042c1468101189e0a4463880a7041a06da007c007193200145d0803516b2037408e80430832107464a803101fe190c00789b500a1003e0028ba1006a2d6406e811d006203fc3218669000e326420e8c95193e10640198c1100b631c40de81d5001e313a02dc05b039e04fc03e8ca103c214ac62b80d31d2e0d8c2638c93192e111464e407d827e00145d0803516b2037408e820d06d2325c1a180c7016900ce0c28005174206dc0bd8be917b500c60038c99006a004605c8b58800f004404d8c11016612c40028ba1006a2d6408e8031008606dc0bd8bdb1922327c03e8dff192e000c64e80a3016e0be43168d5b12b631c433a8643081a) (ReplayFast.packedGroup 6 0x4d20d2c1cb128504d600688f90143111c1fb84a5022a09042f98f49045e072c7198233046a08dc1c481a5014204d211bcf99088d08d62238dd505b6111c1fb81a505d908ce3eb8446845f111c25283f70ad61202116c2ed1085088e63c81708437362410d41a18bea068210dcbcd03f9078e2bb851d0b29071601b80e5034103760f1878d016d015606e841d09660152077c0ef1d660b242a080590386054c25740ef89a23dc40a18d5d016d032e06587090a9e03bc6f583b48197086c2a781c5006e032c77388651d4d071615f81c484373fac2ee86110b0a1c22065c0e5022900a6065802880cb0194014419b833600a201dc03b005107060e08028817b02f40144013802600a209dc13b005103ee07d80288087010c0144217a06e00a2109c23b0051012602480288423085c014420f875e00a2106c8dd0051002e005802880bb017401442099f2e00a2102c9d30051080e104802883fb1cac01441f7907e00a20f9c59106fd07be35a802883d313d401441e7912600a20d6c1ad0051078e723802883c30fec01441df988e00a20eec7350051076e47f802883b3318c01441d792aa00a20eac8cf0051074e3498028839f21e401441cd8e8600a20e5c35b00510726781802881fb03f401441c38d0600a20dcc33f005106d6784802883573bb401441a99b4200a20d0cd530051067e68e8028832714b401441858a6a00a20c1c533005105d62988028829314bc01441398b4a00a2097c5a3005104962d080288243167c014411d8b3a00a208dc59b005104562c68028822715c401441098ade00a2082c3d70051036e1ee8028818716ac01440bf8b4e00a205bc5af005101960328c46812f26bc65e4095896a322a048c47f012900be0a9802e806315a4018404f83ee013a02ec6090121016e1c6849500b501062b981a9012d00a614b8029092e061c25e8453005100ae24b8187097a115425f82ff05fa077c0618040805300a473081248053017400680bf0052036c08288870356041c250802b1c360d2c2d8886706722fa413d80b7161d041600680bf1afa051c083825881b7003401480bf00ba24fc43f8599020d02fe2a6800d092600a46f5886680bb003402e80bf01b604844058191113a405473840db817e01743d940bf801a09cc0bb80da80bb00346a7855f09460014266801b0c1200a46ea82f1020a0afc08480bf0a822fa402e41098fb6200c7318744820b04245f481050a81042602e810585363232078cdf7027103ae4a08caa81cf148c7a2808c800b001400d40d597b22e740c08af2819735c42d740c982be003a058c1131dcd01960328f02814b0bbc00d408f8ad6009c0158e4b09e20732030c55f0ad617ec224844308be0c3c0e183ee808312fc1ae849109160f3c33a824b0c5a3ee40208182807b125c2478200807716bc14785ac803715fc00d858d1b424174030867717d239ec4ea401b8036032c6ba857f016200f401d893f0f52257c3138339014a41747a880c91cf6131c04740c981921a3c08e40c99622309433b8be9139902c600d80cb007a23ea00dc0cb0036032c0588cab0926239a058c57f01960df4058823908f21e8a058c57f0196029406480b1092621ca064c149160a2fa45f0408f8aa21ea447d808f014a20c43438b0115fa2be41c788ca8163219c7ac887e811f24fc3d488fb022a257a022c17102ea011408240618afe061465580d3007a17340af815b03f203bc207403d8942073a019d00f02f100a6072801b8036175c2bf80610c4e112c729401b806e006c01482ef04aa3b5c73c811b02be1a340da8033007a1e2419987b6807b08cc01e8223043a1c5a019c2330f4623cc0198f9e8053064c00d8627007600a448b88e70f2e1a6c499403b927e1ea447d869b12bd00a600d80291b6e1e22014c4930c4e00a4479890b021206e405882eb01e2072c5c440298926189c2f680a5047e00a412782eb01e2072c047855d129606e456f402990121a6c3fe401b806e163c73380290076006a058c8f30b921fa200dc01b01cd00ee2c78e67006e064c30480e105d60d14188899d00a203ac6ef803a80c300142b240378be617d409780b10c3600dc2668e37099e136402e4037806e02c42fa85f31cfa186c09780d50be203241ee84c906920182064c0b10bea17cc30d812f0be2068478380c90592067c26541a1825e062c01b80b10c3617d42f885f3033637e416484cb1cf6067e34785490e1232320cdc2d5046e0aaa01bc0b1006e17d430d812f0326032416481d51919006e16486270742006a01bc0b10bea17cc73e861b025e03542f8819b00022f045fc806103022c9401b84ca83373544313418f9e0e37fc01e40b18bea173408d85f30162034e0ee808c8163063c09785cd0336131c0698233046207d415580b105c1066e0cd83a8831f17d42f9819f007a39f42e6811b0342000c63a8223031d0686064826e833f173408d85f50be60b2477b8523019238f20cdc15f1ac906160468e7d04dd055e2088dc2825f0034097815708a203520abccd10c36329a097c5f3088d046e3678be905d103562fa85f301aa046c06bc2eb001d03562f980e70bb6180c28b858d0be217cc67182fb0f42088470485a90ade1e7a066c2bf191900e601c8e6110b100e601c885308e209ea01cc03900ce033442b80d701aa212c2c78ef90b61)))) (q (q (ReplayFast.packedGroup 6 0x12c44788067089e32dc5f88a9d007e331a002c0c9000a004e1858d93090d001600084c500d5000600280010ff5001607280010036047c7e681891a92054c0178219090612142e2855f0aae004c03480fd1e1a0bdc05e81bf04b5000600d800b000a000400b800e8037006c0628fcd1bb6047c26784cd08c21764011813b034e06b2011c01b099a11846ed811f01da17ec06284050bb20fdc030808f099e0dc41df837703221f940f985790006078c2d888ed044a150c3dc401b823e008c2678eaf0a82047c0138fed0999001e00380e50015001e006801b000e359c1db82008037006c003c0e5000d006e072800d004a006c0c3802905fa02640c382fd005200ac113402985de032c17e401b804a00340c380e500360bbc02484710e96100c3a4401b80360032012c00d004a00a400dc187007a006c100881110b6087c18e4029806e012c3104025801a061c072811508e2006c0128741091e12f422d845910360efc00d82bf060608841158229005200c408481db01861e5428b815480631abc3c286ab1ab637a432185bb07ea03fc41540298346099413485bb04863b8434e862e804b080400dc8c50d85005e08384a102be1332005c00b014a005c0e281d7003600941c2841f08c6046426881dd02e20084068402581ae029416480cb04f9006e05281d7022a02ac6c4889b015a01cc038806f004a014410940178036002c0e280a503ae04540c4818b1cfa39ec26284c700ca08440cd8035009e032c1648031002e05740268028809f0bac060403183ae002c0c581c5098a029408a8065098e066c01a8e7b1cfa032c164803102ba00a44188b9716a231fc6438055190501362ec8d9303fd00a65a58028806b39ec0528e7d02b637e406580318592258a00bcb9315d606045ea4015820a08440e9400b801600d4029800b098a005c00a818b0afa14e4118829303ea0bb40de40298202048a00bc00b0036005c05b84c70051005e08a81df0016062c0c482031dc6005c003803100d6027409140318016062c0c48017022a077c00d81d7000e1824029861b033e131c08480b70a2e00c40db85d91dc610d4027804d02be3b6a027c2011ace165a026c08901f100c60ba8149009900a60d082f0802f075c36a8f69016d002e029800b002e05c474d81730036186c0eb8007022a182401481c9009e033c176822300620f540708025011606e408484d102de0cb427c88fd131e223c2068122809f072405b80d105da00940108401091225d2014c609022a006c029800b002e00a40b88e9b02e6186c0eb82ed01c2013c037843512e9013e07081df07aa048401dc4d102de25d2014c17103ea1e9a00bc00b03ae3d4c4ba81d71b1237ec268813d00b9002e02980070016058400b84d10c1207744ca80910036058c13c80930372075c30d86090172370a005c05303ae005c00581dd0036045401d81b3005100ee11680dd13c9002e00d80530c3618240038115002e134409083c103ba03842e381eb03ae07bc26889950122002c049815901d2036c17880ef09ad005e050806d00a6005c0bc80070986223400d861b022a1824057803b05da03841a0889901b2013c14982f0815f0bb409280e1078102860368053002e075c00389950986051c00d861b022a072405b80bf045a042419681b301c204540e4860905b208f447882d70071005e03680530036186c003860902ca0ad414480f501ee0384003801b0986075c7a0888d0c36028445385d90356005c17840a182ca04540ef8157010d01b60b1800e80bb07dc234405383420056178801a800f0454304800700363b9c05881d7094207042df85cd0b96014c26689a5134e02cc0838e371f9a01a42678dfd02822bb449b80af0b66032c20682850246059400a4053822a001c77385cb0b9a16fc0e0810702b6057c0fc84a100361824065854b18dd00561ca892e800f001c0648135000e12940508115016a3acc00a905d01a5005609a8007001e129423e80150c12186c029848905d9014e09a8007014202d4759800d094a11f400a814707d2098c0148e71132100a618e82f0802b054c003c135002a063401484a50142070c00680cb00a6001c73e896280a739ec6fd84b8802b005409a84a5001a01b40c384bf135a12f200ac135094a00a4304811301f6017467785c50ba6172c0d4800d000e0bc47c4881507be0acc1058199002a07340e3402980a6045482e82990bea02840068029000e37ec05a4029822a04fc4c28e971a023e240148073082208340a58514822f266c0d74053822e03ec4808ffd0cae014a08bc0a1001a3ff47418d0107c612da07cc0f9022e10245d48be503022c2208bcba7160e06045f140f995562cbc0c08b36811316dc2058b31155a060459c4053801a001e4ba80f9026a129405081150c123d4c029811712e213540c38403132e044c1c1883b000e259c0b880890525045e09a84a5022a0aa408b81cb00ea3f5c0d240f981f20ff410a40f992ea04d4252808d1d1a045402881cb1ea602841a581711efe061c1d680f9032a308c59f8bcb183630a406f84991d91065626a8e510329072e05084b6835f135481e8996826b068409a81cb038a045417881ae80a317c402841af8482336c4b9826d035d072e09a80a10906121472f8d2307fe0e24780800d1eda19644cd8bef176e060458c41358192) (q (ReplayFast.packedGroup 6 0x357401180210abe08141ce80830392007415f812c8043039400680112006008c0108027003a0724072800d041e003c339816b0d7e133c01e84d0804f0ab4005402181ca00340058105055a0072008c0e5001a002c01180b7020a007402582ac801700dc0058011053632aa008c00b04c234b4007800d004237ec008802700aa0b6c66a84c709dd015601b80110042009c12a81b1006e098446a81e5055e17ec0178ca8804f00340188c5918e60be460a84c7195100860728023016e0046006800b00aa00440c5802102d208c40f687c88043002c008805500be0cc400540118042008c00580550022302461785ff18510046010800b004636240088055004e2bac58f85ff162d00ce082812f023a11b2013c02302fa2f545fa85ff17d9004601080630022098402c401181ca002c0a98037004600bc21c85fb041210cc18c80550066004401382070a1d00ce005805505b600cc0b08587014500ce16d800b006e054c017810f04c200ca013c00b02a600dc01785fb04aa015413082e10216058c46a4021801600842158cd48043002c7f680f30042009c09b8e6f1ea60154130812b04463f0404f8cef04d63df4017878680ab0984819400b80160154130900680170034005826100aa3a2c055405580c201541308e9b1cf602b405581710042031a030cbe900ab01542a3405f8a72028a02ac0550a72017c0af851880bf028c0ad80d480ab0034005c0e50046151c00584c7016d002e0058c9a806f00dc13080cb081d012e0728003001900f62158f9b005d008e28b88af0a2e00f40119028807b0394006851700aa05dc0278061003a060c0c281bb00bd008e006805502ee013c2da85df0046124c025402381ca145c6f4803d0326396c0114061892a40a42da881e80bf00340728105001a0afc303844b09a1015600680e500be145c030800303c20c5c73084e5004a064c457805520510186006826100ca0624017806080cb00bc13080e5001a073c033405f81ca0034130841900be000c017806500cf133c47184cd1ee22e02032c00d01ca106402f8003005e09840c480619e9e033202fc41904c20164029803b81ca00343068105022640d403d81531c4e3a6c0b585c50b9600ea029c0e500a6003202ec0cb0f5d00a623386170051015e2ee879d00ae351442f405781c61e0202ac5df0085014e01781d4805b3a6c0164007800e029a028c00701e1013e003805e809b001c0bd404b800e0a72024c00704cd011e00382c0808b001c3a64043800e253201fc0070ffd00f6003890c8073001c4344037800e0bda01ac00705e500c600382f4805f001c257402b800e1faa012c0071291008e0038908803f001c3fc4019800e2462006c007003e00ac2568023031a0534179800d1cf6032400384ad1f4209bc21d8018801b001c01584ad003e008c0c6814d05e637640064023800e007c01584ad07ee182c072800d004600bc82a8031043625d4215843b096e00944a1839d02220112018c007003e00bc7d04013800e004a017c007004600ac00f800d02a6054417a80ad01ce03aa011c0c9000e007c072905504ea003c0b58fa100460e1c80482048057007c01580c91a46001c015801f019238cc82a800d022e334200fc02f000e12ac6568007095639ec00f80070062039417a881503fa003c04282db04bd00c600380e505ea003c16d825f036a217200fc0070956007413a8ccb1cf6007c550839319a9007e00f815d0266097a017c007095600ae6cd800c80533514407400b8b66057c32c400781ca002c0068dad000d008e1d58022804b032c1648c0d012a321a011c8f1003b008c01c801d1cc21dec81881fb05f60aec15f88210fc6095429d4023803a398481c401d82460394005800d1206001a00bc217000500162678f4509a1000e730800100060014011847d0016005c0c680e1093e182c0128f41043a053c00e40258002000c002802308fa002c00b818d01c2182c012819d0a460fa449e82f30bfe0a5413e4025802e000c0028023028e0634000849f0986269c05b8dfd010e026c413817f072635f401c402380060634005802305ea2752011c18d0002127c0058f5302e23a6c009c2f50119000e02c81530046004c0018e9502e221ec03780aa800701640a9801312ea01640a98023090e0ffc00580011a5a3cc479c807700ea01bc70e823100d61c84001402380b2054c00b8001093e0e240f38205043631e4263812712e9006e2f08600802f005c0098001093e0dd40058469134e04dc055807d0a45005e0098001093e13440f781390242046c00180170036008c61582f9190e329c7468dfb07d1008e24d844f00cd006e0018c3105f232ac6458dfb1d1a151a00bc5170026000424f84a10c1623a448c868b126a073402185e102460f54301813100ad004e0648001098a131c00b80130035005e00084c5098e005c00dc00f02d205ac0e8401780020dbc24f8831000a1314263846f0962003c1a6807900e605a40b5839f13a226dc4e188c9000602ec06f80810b26025c24e84090252011c1c9853f0c5d001600084c5098e0324002807b02d605a40e8801306de3edc05b40139c3a3fcc24340058192001400084c7093e12840c58189040602dc1028d8905ea3e741374005819200042638013000a01fc0b5800e800b00140b38001093e032400984c5098e) (ReplayFast.packedGroup 4 0x16f40af8165039e134410783ab0aaa10941c082051d3a065a009c0131cc2013a009c01300a6124400e40138026014c00e401380b637dc00c400780760162000c0e5001a009c0038001098611840c4806f0006003c01d81130b7a085c05481650025001e00680e5004e112c0378075000e1774300851703b20074156802b046202da003c007002e009c126804f001a03940a1886301c204f4230844b0052145c0f886910c02006c01285df03d2010a014c0e5001a11840ec80510039001e005800d004e11842258029009e00fc00f85e10c0a36dc003402b801a130c66a40279cc2003400580e5004e06240ee8003009e00ac6db801e805317743ce800b1a8a1cfa013c00d002e062408182c7028a04341268863203a1acc03b8027005e1332013c0e5001a000c10b81e1020a01040b2830d19dd008e6a28824802f003401180170312009c06b8028804f009c06b804c804f003407281dd0005008e00580219cc2012200bc00b0896005c02480cb1059005e0068189026e04f40a1851f006a27540c78522800b00340ae80050059004600680e50c1605dc10b8cef02da05ac2e5847502de0772005c26100b200343068011001605dc03d8017019e00840b58231134a134200bc00d01ca005a010c00d01ca00ca005c0e5001a0984008800b2006))) (q (ReplayFast.packedGroup 2 0x240238db70071002e0058001003a39840278491003d0056000801d055a1c5406b805c8003000400a80d7006a32ac00b8023009d005e2498e610089005600580210003039400681050026000400780170032062c0b58eb70029006600680e5022604142de81cf09a210ac0568974802f00340728113020a) (q (ReplayFast.packedGroup 1 0x85c0828031001e0014008400781ca0034000800302ee001a000c001003a002c004805b001e0bac02b4009802a002c0098001003a17ec156804f19fa) (ReplayFast.packedGroup 0 0x800701c2063400680e50006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21576 : (runProg 6 (evenMask 217) (s21576,get4 s21576 0) p21576).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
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
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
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
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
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
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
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
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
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
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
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
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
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
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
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
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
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
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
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
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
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
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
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
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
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
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4205 := (m.poolC true [22, 37] [1] 0 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4211 := (m.poolC true [22, 38] [2] 0 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4216 := (m.poolC true [22, 41] [2] 0 1 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4229 := (m.poolC true [22, 49] [1] 0 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4231 := (m.poolC true [22, 49] [2] 0 0 (by decide))
  have Z4232 := (m.poolC true [22, 49] [2] 0 1 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4599 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [22, 37, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [22, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [22, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [38, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [38, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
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
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [6, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 29, 33] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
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
  intro h15 h22 h31 h32 h47 h60 h62 h64 h78 h86 h87 h96 h103 h106 h110 h124 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u30 := (R u62 (R u32 (R u22 Z1515 22) 32) 62)
  have u53 := Z2719
  have u117 := Z2720
  have u54 := (R u62 (R u53 (R u22 Z2762 22) 53) 62)
  have u57 := Z2912
  have u121 := Z2913
  have u58 := (R u62 (R u60 (R u57 Z2947 57) 60) 62)
  have u61 := (R u62 (R u57 (R u53 Z3110 53) 57) 62)
  have u126 := (R u62 Z3158 62)
  have u190 := (R (R u62 (R (R (R (R Z3180 u30 30) u54 54) u58 58) u61 61) 62) u64 64)
  have u206 := (R u190 Z3873 190)
  have u207 := (R u190 Z3874 190)
  have u208 := (R u207 Z3875 207)
  have u210 := (R u190 Z3876 190)
  have u212 := (R u190 Z3877 190)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3882 u208 208)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u143 := (R Z3460 u205 205)
  have u150 := (R Z3531 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3566 u209 209)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u166 := (R Z3675 u211 211)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3710 u209 209)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s21576 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z5390,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u53 Z1038 53),Z6378,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R Z2131 u106 106),Z7428,(R Z2131 u106 106),(R Z2131 u106 106)⟩,(R (R (R u60 (R Z3073 u58 58) 60) u64 64) u188 188)⟩,⟨⟨(R u1 Z180 1),Z5559,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1335,(R (R Z6730 u64 64) u128 128),Z1335,Z1335⟩,⟨(R Z2342 u110 110),(R Z7719 u110 110),(R Z2342 u110 110),(R Z2342 u110 110)⟩,Z3729⟩,⟨⟨(R Z466 u14 14),(R Z5734 u103 103),(R Z466 u14 14),(R Z466 u14 14)⟩,⟨(R (R (R u32 (R Z1631 u31 31) 32) u64 64) u160 160),(R (R Z7005 u31 31) u110 110),(R (R (R u32 (R Z1631 u31 31) 32) u64 64) u160 160),(R (R (R u32 (R Z1631 u31 31) 32) u64 64) u160 160)⟩,(R Z2634 u179 179),(R Z4556 u106 106)⟩,⟨⟨(R u15 Z716 15),Z6010,(R u15 Z716 15),(R u15 Z716 15)⟩,⟨(R u117 Z1903 117),(R Z7198 u110 110),(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R u53 Z2818 53),(R (R Z5260 u87 87) u103 103)⟩⟩,⟨⟨⟨(R u65 Z28 65),Z5453,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1182,Z6466,Z1182,Z1182⟩,⟨(R (R Z2212 u47 47) u171 171),(R (R Z7467 u64 64) u128 128),(R (R Z2212 u47 47) u171 171),(R (R Z2212 u47 47) u171 171)⟩,(R Z3260 u128 128)⟩,⟨⟨(R Z277 u86 86),(R Z5654 u103 103),(R Z277 u86 86),(R Z277 u86 86)⟩,⟨Z1377,(R (R (R Z6882 u47 47) u64 64) u128 128),Z1377,Z1377⟩,⟨Z2430,(R (R (R Z7768 u30 30) u64 64) u128 128),Z2430,Z2430⟩,(R (R Z4214 u87 87) u106 106)⟩,⟨⟨(R u4 Z554 4),(R Z5764 u106 106),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1735,(R (R (R Z7033 u64 64) u110 110) u128 128),Z1735,Z1735⟩,(R u60 Z2677 60),Z4624⟩,⟨⟨(R u22 Z877 22),(R (R Z6098 u64 64) u128 128),(R u22 Z877 22),(R u22 Z877 22)⟩,⟨Z1962,(R (R (R Z7256 u30 30) u64 64) u128 128),Z1962,Z1962⟩,Z2898,(R Z5280 u87 87)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z5487,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u57 Z1242 57),(R (R Z6554 u30 30) u110 110),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2237,(R (R (R Z7530 u30 30) u64 64) u128 128),Z2237,Z2237⟩,Z3415⟩,⟨⟨(R u4 Z352 4),Z5676,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u60 (R u32 Z1412 32) 60),(R Z6923 u31 31),(R u60 (R u32 Z1412 32) 60),(R u60 (R u32 Z1412 32) 60)⟩,⟨(R (R Z2480 u64 64) u176 176),(R (R (R Z7829 u64 64) u110 110) u128 128),(R (R Z2480 u64 64) u176 176),(R (R Z2480 u64 64) u176 176)⟩,Z4310⟩,⟨⟨(R u68 Z590 68),Z5795,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1805,(R Z7078 u110 110),Z1805,Z1805⟩,(R Z2718 u124 124),(R (R Z5198 u87 87) u106 106)⟩,⟨⟨Z952,Z6170,Z952,Z952⟩,⟨Z2032,(R (R (R Z7291 u47 47) u64 64) u128 128),Z2032,Z2032⟩,(R u121 Z2931 121),(R Z5317 u106 106)⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z5535 u103 103),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1288,(R Z6658 u110 110),Z1288,Z1288⟩,⟨Z2275,(R (R Z7677 u64 64) u128 128),Z2275,Z2275⟩,Z3613⟩,⟨⟨(R u1 Z395 1),(R (R Z5710 u103 103) u106 106),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1495,(R (R Z6970 u64 64) u128 128),Z1495,Z1495⟩,Z2560,Z4418⟩,⟨⟨(R u78 Z683 78),Z5831,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u4 Z1838 4),(R (R Z7157 u64 64) u128 128),(R u4 Z1838 4),(R u4 Z1838 4)⟩,(R u117 Z2745 117),(R Z5227 u87 87)⟩,⟨⟨(R u4 Z989 4),Z6286,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R Z2077 u103 103),(R (R (R Z7369 u31 31) u64 64) u128 128),(R Z2077 u103 103),(R Z2077 u103 103)⟩,(R u60 (R u57 Z3002 57) 60),Z5354⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z5408,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u117 Z1069 117),(R (R Z6398 u64 64) u128 128),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2149,(R Z7440 u110 110),Z2149,Z2149⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨(R u65 Z207 65),Z5565,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1339,(R Z6790 u47 47),Z1339,Z1339⟩,⟨Z2347,(R (R Z7727 u47 47) u110 110),Z2347,Z2347⟩,Z3823⟩,⟨⟨(R u15 Z512 15),(R Z5742 u103 103),(R u15 Z512 15),(R u15 Z512 15)⟩,⟨(R u65 Z1689 65),(R Z7012 u110 110),(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2646,(R Z4564 u106 106)⟩,⟨⟨(R u78 Z797 78),(R (R Z6026 u64 64) u128 128),(R u78 Z797 78),(R u78 Z797 78)⟩,⟨(R u117 Z1917 117),(R Z7223 u110 110),(R u117 Z1917 117),(R u117 Z1917 117)⟩,(R u53 Z2822 53),(R (R Z5264 u87 87) u103 103)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z5458 u103 103),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u32 (R u22 Z1193 22) 32),Z6486,(R u32 (R u22 Z1193 22) 32),(R u32 (R u22 Z1193 22) 32)⟩,⟨Z2220,(R Z7479 u110 110),Z2220,Z2220⟩,Z3351⟩,⟨⟨(R (R Z329 u79 79) u103 103),(R Z5662 u103 103),(R (R Z329 u79 79) u103 103),(R (R Z329 u79 79) u103 103)⟩,⟨Z1384,Z6886,Z1384,Z1384⟩,⟨(R Z2450 u79 79),(R (R (R Z7791 u31 31) u47 47) u110 110),(R Z2450 u79 79),(R Z2450 u79 79)⟩,(R Z4228 u87 87)⟩,⟨⟨(R u4 Z561 4),(R Z5770 u106 106),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1750,Z7037,Z1750,Z1750⟩,(R u60 Z2683 60),Z4656⟩,⟨⟨Z899,Z6110,Z899,Z899⟩,⟨(R Z1971 u110 110),(R Z7268 u110 110),(R Z1971 u110 110),(R Z1971 u110 110)⟩,(R Z2907 u128 128),(R Z5288 u87 87)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z5505,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u57 Z1254 57),(R (R (R Z6568 u30 30) u64 64) u128 128),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2241,(R (R (R Z7563 u64 64) u110 110) u128 128),Z2241,Z2241⟩,Z3422⟩,⟨⟨(R u68 Z366 68),Z5682,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R (R Z1442 u96 96) u124 124),(R Z6929 u47 47),(R (R Z1442 u96 96) u124 124),(R (R Z1442 u96 96) u124 124)⟩,⟨Z2498,(R (R (R Z7839 u64 64) u110 110) u128 128),Z2498,Z2498⟩,Z4336⟩,⟨⟨(R u15 Z615 15),Z5806,(R u15 Z615 15),(R u15 Z615 15)⟩,⟨(R Z1816 u103 103),(R (R Z7117 u64 64) u128 128),(R Z1816 u103 103),(R Z1816 u103 103)⟩,(R u53 Z2731 53),(R Z5210 u87 87)⟩,⟨⟨Z967,Z6210,Z967,Z967⟩,⟨Z2044,Z7301,Z2044,Z2044⟩,(R u121 Z2936 121),Z5322⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z5541 u103 103),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R (R (R Z1314 u30 30) u58 58) u154 154),(R Z6674 u110 110),(R (R (R Z1314 u30 30) u58 58) u154 154),(R (R (R Z1314 u30 30) u58 58) u154 154)⟩,⟨(R (R Z2292 u106 106) u124 124),(R (R (R Z7686 u47 47) u64 64) u128 128),(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,Z3641⟩,⟨⟨(R u65 Z418 65),(R (R Z5716 u103 103) u106 106),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1499,(R (R Z6981 u64 64) u128 128),Z1499,Z1499⟩,(R (R (R Z2585 u54 54) u58 58) u178 178),Z4480⟩,⟨⟨(R u78 Z690 78),Z5958,(R u78 Z690 78),(R u78 Z690 78)⟩,⟨(R u68 Z1854 68),(R (R (R Z7169 u64 64) u110 110) u128 128),(R u68 Z1854 68),(R u68 Z1854 68)⟩,(R u117 Z2750 117),(R Z5231 u87 87)⟩,⟨⟨(R u68 Z1004 68),Z6306,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R Z2081 u103 103),(R (R Z7382 u64 64) u128 128),(R Z2081 u103 103),(R Z2081 u103 103)⟩,(R u57 Z3012 57),(R Z5369 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5421 u106 106),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R (R (R u22 Z1100 22) u30 30) u54 54) u150 150),Z6426,(R (R (R (R u22 Z1100 22) u30 30) u54 54) u150 150),(R (R (R (R u22 Z1100 22) u30 30) u54 54) u150 150)⟩,⟨(R (R Z2159 u58 58) u170 170),(R (R (R Z7452 u30 30) u64 64) u128 128),(R (R Z2159 u58 58) u170 170),(R (R Z2159 u58 58) u170 170)⟩,(R (R (R (R Z3232 u47 47) u61 61) u64 64) u191 191)⟩,⟨⟨(R u65 Z214 65),Z5571,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1349,Z6833,Z1349,Z1349⟩,⟨Z2353,(R (R (R (R Z7740 u30 30) u31 31) u64 64) u128 128),Z2353,Z2353⟩,(R Z4190 u87 87)⟩,⟨⟨Z535,(R Z5753 u106 106),Z535,Z535⟩,⟨(R u65 Z1700 65),(R (R Z7021 u64 64) u128 128),(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2660,(R Z4586 u106 106)⟩,⟨⟨(R u1 Z825 1),Z6042,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1937,(R Z7238 u30 30),Z1937,Z1937⟩,Z2859,(R (R Z5270 u87 87) u106 106)⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z5469 u106 106),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R (R (R Z1229 u86 86) u87 87) u96 96),Z6510,(R (R (R Z1229 u86 86) u87 87) u96 96),(R (R (R Z1229 u86 86) u87 87) u96 96)⟩,⟨Z2226,(R (R (R Z7485 u64 64) u110 110) u128 128),Z2226,Z2226⟩,Z3357⟩,⟨⟨(R u4 Z335 4),(R Z5666 u106 106),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1390,(R (R Z6900 u64 64) u128 128),Z1390,Z1390⟩,⟨Z2454,Z7801,Z2454,Z2454⟩,(R Z4232 u87 87)⟩,⟨⟨(R u68 Z574 68),(R Z5778 u106 106),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R Z1763 u106 106),(R Z7049 u110 110),(R Z1763 u106 106),(R Z1763 u106 106)⟩,Z2699,Z4680⟩,⟨⟨Z914,Z6126,Z914,Z914⟩,⟨(R Z1975 u110 110),(R Z7280 u47 47),(R Z1975 u110 110),(R Z1975 u110 110)⟩,(R Z2911 u128 128),(R Z5297 u87 87)⟩⟩,⟨⟨⟨(R u4 Z144 4),Z5524,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨(R u121 Z1270 121),(R (R Z6626 u64 64) u128 128),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u60 Z2248 60),(R (R (R Z7631 u47 47) u64 64) u128 128),(R u60 Z2248 60),(R u60 Z2248 60)⟩,Z3489⟩,⟨⟨(R u68 Z373 68),Z5693,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R (R Z1446 u96 96) u124 124),Z6938,(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨(R (R Z2506 u110 110) u128 128),(R (R (R Z7847 u47 47) u64 64) u128 128),(R (R Z2506 u110 110) u128 128),(R (R Z2506 u110 110) u128 128)⟩,Z4366⟩,⟨⟨(R u78 Z634 78),Z5817,(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R u4 Z1825 4),(R (R Z7127 u64 64) u128 128),(R u4 Z1825 4),(R u4 Z1825 4)⟩,(R u117 Z2737 117),(R Z5214 u87 87)⟩,⟨⟨(R u4 Z973 4),Z6234,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z2056,(R (R Z7306 u64 64) u128 128),Z2056,Z2056⟩,(R u121 Z2943 121),(R Z5330 u106 106)⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z5546 u106 106),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1320,(R (R Z6686 u64 64) u128 128),Z1320,Z1320⟩,⟨(R (R (R Z2316 u47 47) u61 61) u173 173),(R (R (R Z7696 u30 30) u64 64) u128 128),(R (R (R Z2316 u47 47) u61 61) u173 173),(R (R (R Z2316 u47 47) u61 61) u173 173)⟩,Z3651⟩,⟨⟨(R u65 Z427 65),(R Z5720 u103 103),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R (R Z1600 u79 79) u87 87) u96 96),(R (R Z6992 u30 30) u31 31),(R (R (R Z1600 u79 79) u87 87) u96 96),(R (R (R Z1600 u79 79) u87 87) u96 96)⟩,Z2601,(R (R Z4516 u103 103) u106 106)⟩,⟨⟨(R (R u78 Z700 78) u110 110),Z5974,(R (R u78 Z700 78) u110 110),(R (R u78 Z700 78) u110 110)⟩,⟨(R u68 Z1862 68),Z7182,(R u68 Z1862 68),(R u68 Z1862 68)⟩,(R u117 Z2782 117),(R Z5249 u87 87)⟩,⟨⟨(R u68 Z1012 68),Z6326,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u57 Z2089 57),(R (R Z7391 u64 64) u128 128),(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u121 Z3036 121),(R Z5375 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z5445,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1152 u151 151),(R (R Z6446 u64 64) u128 128),(R Z1152 u151 151),(R Z1152 u151 151)⟩,⟨Z2189,(R (R (R Z7460 u31 31) u64 64) u128 128),Z2189,Z2189⟩,(R (R (R (R Z3237 u31 31) u47 47) u61 61) u191 191)⟩,⟨⟨Z228,Z5577,Z228,Z228⟩,⟨Z1372,(R (R Z6862 u64 64) u128 128),Z1372,Z1372⟩,⟨(R u62 Z2362 62),(R (R (R Z7762 u30 30) u64 64) u128 128),(R u62 Z2362 62),(R u62 Z2362 62)⟩,(R Z4205 u87 87)⟩,⟨⟨(R Z545 u79 79),(R Z5760 u106 106),(R Z545 u79 79),(R Z545 u79 79)⟩,⟨Z1720,(R Z7028 u47 47),Z1720,Z1720⟩,Z2667,Z4599⟩,⟨⟨(R u65 Z849 65),Z6074,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R Z1948 u54 54) u166 166),(R (R Z7248 u30 30) u31 31),(R (R Z1948 u54 54) u166 166),(R (R Z1948 u54 54) u166 166)⟩,(R (R (R Z2883 u54 54) u64 64) u184 184),(R (R Z5276 u87 87) u106 106)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z5477,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R (R Z1233 u87 87) u96 96),(R (R Z6530 u64 64) u128 128),(R (R Z1233 u87 87) u96 96),(R (R Z1233 u87 87) u96 96)⟩,⟨Z2233,Z7501,Z2233,Z2233⟩,Z3376⟩,⟨⟨(R u4 Z345 4),Z5672,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u32 Z1395 32),Z6911,(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨Z2472,(R (R (R Z7814 u64 64) u110 110) u128 128),Z2472,Z2472⟩,(R Z4250 u87 87)⟩,⟨⟨(R u68 Z583 68),Z5789,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1782,(R Z7064 u110 110),Z1782,Z1782⟩,(R Z2714 u124 124),Z4706⟩,⟨⟨Z935,Z6150,Z935,Z935⟩,⟨Z1984,(R (R Z7286 u64 64) u128 128),Z1984,Z1984⟩,(R u57 Z2927 57),(R Z5306 u87 87)⟩⟩,⟨⟨⟨(R u4 Z154 4),Z5531,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u121 Z1277 121),(R Z6642 u47 47),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u60 Z2259 60),(R (R Z7656 u31 31) u110 110),(R u60 Z2259 60),(R u60 Z2259 60)⟩,Z3501⟩,⟨⟨Z384,Z5701,Z384,Z384⟩,⟨(R (R (R (R Z1471 u30 30) u31 31) u61 61) u157 157),(R (R Z6945 u64 64) u128 128),(R (R (R (R Z1471 u30 30) u31 31) u61 61) u157 157),(R (R (R (R Z1471 u30 30) u31 31) u61 61) u157 157)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R (R (R Z7852 u47 47) u64 64) u128 128),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z4388⟩,⟨⟨(R Z651 u79 79),Z5823,(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R u4 Z1833 4),(R (R (R Z7136 u30 30) u64 64) u128 128),(R u4 Z1833 4),(R u4 Z1833 4)⟩,(R u117 Z2741 117),(R Z5223 u87 87)⟩,⟨⟨(R u4 Z982 4),(R Z6254 u30 30),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z2071,(R (R Z7358 u30 30) u110 110),Z2071,Z2071⟩,(R (R (R Z2998 u106 106) u124 124) u126 126),Z5335⟩⟩,⟨⟨⟨(R u68 Z173 68),Z5552,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1329,(R Z6702 u47 47),Z1329,Z1329⟩,⟨(R (R (R Z2321 u47 47) u61 61) u173 173),Z7707,(R (R (R Z2321 u47 47) u61 61) u173 173),(R (R (R Z2321 u47 47) u61 61) u173 173)⟩,Z3696⟩,⟨⟨Z436,(R Z5726 u103 103),Z436,Z436⟩,⟨(R u32 Z1623 32),(R Z7001 u31 31),(R u32 Z1623 32),(R u32 Z1623 32)⟩,Z2609,(R Z4536 u103 103)⟩,⟨⟨(R (R u78 Z704 78) u110 110),(R Z5990 u30 30),(R (R u78 Z704 78) u110 110),(R (R u78 Z704 78) u110 110)⟩,⟨(R u53 Z1874 53),Z7191,(R u53 Z1874 53),(R u53 Z1874 53)⟩,(R u53 Z2808 53),(R Z5254 u87 87)⟩,⟨⟨Z1023,Z6342,Z1023,Z1023⟩,⟨(R u121 Z2123 121),(R (R (R Z7396 u47 47) u64 64) u128 128),(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u121 Z3040 121),(R Z5381 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z5393,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u53 Z1039 53),Z6382,(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨Z2138,(R Z7431 u47 47),Z2138,Z2138⟩,(R (R (R u60 (R Z3074 u58 58) 60) u64 64) u188 188)⟩,⟨⟨(R u1 Z186 1),Z5560,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1336,Z6740,Z1336,Z1336⟩,⟨(R Z2344 u110 110),(R (R Z7722 u64 64) u128 128),(R Z2344 u110 110),(R Z2344 u110 110)⟩,Z3732⟩,⟨⟨(R u78 Z478 78),(R Z5737 u103 103),(R u78 Z478 78),(R u78 Z478 78)⟩,⟨(R (R (R u32 (R Z1632 u30 30) 32) u64 64) u160 160),(R (R Z7006 u31 31) u47 47),(R (R (R u32 (R Z1632 u30 30) 32) u64 64) u160 160),(R (R (R u32 (R Z1632 u30 30) 32) u64 64) u160 160)⟩,(R Z2635 u179 179),(R Z4560 u106 106)⟩,⟨⟨(R (R (R (R u15 Z730 15) u31 31) u47 47) u143 143),(R Z6014 u110 110),(R (R (R (R u15 Z730 15) u31 31) u47 47) u143 143),(R (R (R (R u15 Z730 15) u31 31) u47 47) u143 143)⟩,⟨(R u117 Z1905 117),(R Z7199 u47 47),(R u117 Z1905 117),(R u117 Z1905 117)⟩,(R u53 Z2819 53),(R (R Z5261 u87 87) u103 103)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z5455 u103 103),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u32 (R u22 Z1184 22) 32),Z6470,(R u32 (R u22 Z1184 22) 32),(R u32 (R u22 Z1184 22) 32)⟩,⟨(R (R Z2215 u47 47) u171 171),Z7469,(R (R Z2215 u47 47) u171 171),(R (R Z2215 u47 47) u171 171)⟩,(R Z3261 u128 128)⟩,⟨⟨Z281,(R Z5655 u103 103),Z281,Z281⟩,⟨Z1378,(R (R Z6883 u64 64) u128 128),Z1378,Z1378⟩,⟨Z2433,(R (R Z7779 u31 31) u47 47),Z2433,Z2433⟩,(R (R Z4216 u87 87) u106 106)⟩,⟨⟨(R u4 Z555 4),(R Z5767 u106 106),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1736,(R Z7034 u47 47),Z1736,Z1736⟩,Z2679,Z4632⟩,⟨⟨(R u22 Z882 22),(R (R Z6100 u64 64) u128 128),(R u22 Z882 22),(R u22 Z882 22)⟩,⟨Z1963,(R (R Z7262 u31 31) u47 47),Z1963,Z1963⟩,Z2901,(R Z5281 u87 87)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z5490,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u57 Z1245 57),(R (R Z6558 u30 30) u47 47),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2238,(R (R Z7535 u31 31) u110 110),Z2238,Z2238⟩,Z3417⟩,⟨⟨(R u4 Z353 4),Z5679,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u60 (R u32 Z1413 32) 60),Z6924,(R u60 (R u32 Z1413 32) 60),(R u60 (R u32 Z1413 32) 60)⟩,⟨Z2485,(R (R (R Z7831 u47 47) u64 64) u128 128),Z2485,Z2485⟩,Z4314⟩,⟨⟨(R u68 Z592 68),Z5798,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R Z1813 u103 103),(R Z7079 u47 47),(R Z1813 u103 103),(R Z1813 u103 103)⟩,(R u53 Z2726 53),(R Z5201 u87 87)⟩,⟨⟨Z958,Z6174,Z958,Z958⟩,⟨Z2033,(R (R Z7292 u64 64) u128 128),Z2033,Z2033⟩,(R u121 Z2932 121),Z5318⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z5536 u103 103),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1302,(R Z6662 u47 47),Z1302,Z1302⟩,⟨(R (R Z2289 u106 106) u124 124),(R Z7679 u47 47),(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,Z3633⟩,⟨⟨(R u1 Z398 1),(R (R Z5711 u103 103) u106 106),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1496,(R Z6973 u31 31),Z1496,Z1496⟩,Z2576,Z4420⟩,⟨⟨(R u78 Z684 78),Z5834,(R u78 Z684 78),(R u78 Z684 78)⟩,⟨(R u68 Z1848 68),(R Z7159 u110 110),(R u68 Z1848 68),(R u68 Z1848 68)⟩,(R u117 Z2747 117),(R Z5228 u87 87)⟩,⟨⟨(R u4 Z990 4),Z6294,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R Z2078 u103 103),Z7372,(R Z2078 u103 103),(R Z2078 u103 103)⟩,(R u60 (R u57 Z3003 57) 60),Z5362⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z5414,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z1070 u86 86) u87 87),Z6402,(R (R Z1070 u86 86) u87 87),(R (R Z1070 u86 86) u87 87)⟩,⟨Z2151,(R Z7441 u47 47),Z2151,Z2151⟩,(R u121 (R u117 Z3148 117) 121)⟩,⟨⟨(R u65 Z208 65),Z5566,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1340,(R (R Z6792 u64 64) u128 128),Z1340,Z1340⟩,⟨Z2349,(R (R (R Z7729 u64 64) u110 110) u128 128),Z2349,Z2349⟩,Z3854⟩,⟨⟨Z517,(R Z5743 u103 103),Z517,Z517⟩,⟨(R u65 Z1692 65),(R Z7013 u47 47),(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2649,(R Z4567 u106 106)⟩,⟨⟨(R u78 Z799 78),Z6030,(R u78 Z799 78),(R u78 Z799 78)⟩,⟨(R Z1919 u103 103),(R Z7229 u31 31),(R Z1919 u103 103),(R Z1919 u103 103)⟩,(R u117 Z2833 117),(R (R Z5267 u87 87) u103 103)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z5460 u103 103),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u32 (R u22 Z1196 22) 32),(R (R Z6490 u64 64) u128 128),(R u32 (R u22 Z1196 22) 32),(R u32 (R u22 Z1196 22) 32)⟩,⟨Z2222,(R (R Z7482 u64 64) u128 128),Z2222,Z2222⟩,Z3352⟩,⟨⟨(R (R (R Z332 u79 79) u87 87) u103 103),(R Z5663 u106 106),(R (R (R Z332 u79 79) u87 87) u103 103),(R (R (R Z332 u79 79) u87 87) u103 103)⟩,⟨Z1386,Z6893,Z1386,Z1386⟩,⟨(R (R Z2451 u79 79) u103 103),(R (R (R (R Z7793 u31 31) u64 64) u110 110) u128 128),(R (R Z2451 u79 79) u103 103),(R (R Z2451 u79 79) u103 103)⟩,(R Z4229 u87 87)⟩,⟨⟨(R u4 Z563 4),(R Z5773 u106 106),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R Z1760 u106 106),Z7038,(R Z1760 u106 106),(R Z1760 u106 106)⟩,(R u60 Z2684 60),Z4670⟩,⟨⟨Z905,Z6114,Z905,Z905⟩,⟨(R Z1972 u110 110),(R Z7269 u47 47),(R Z1972 u110 110),(R Z1972 u110 110)⟩,Z2908,(R Z5291 u87 87)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z5521 u103 103),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1256,(R Z6578 u31 31),Z1256,Z1256⟩,⟨Z2242,(R (R Z7577 u64 64) u128 128),Z2242,Z2242⟩,Z3424⟩,⟨⟨(R u68 Z367 68),Z5683,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R (R Z1443 u96 96) u124 124),(R (R Z6931 u64 64) u128 128),(R (R Z1443 u96 96) u124 124),(R (R Z1443 u96 96) u124 124)⟩,⟨(R (R Z2501 u110 110) u128 128),(R (R (R Z7841 u47 47) u64 64) u128 128),(R (R Z2501 u110 110) u128 128),(R (R Z2501 u110 110) u128 128)⟩,Z4340⟩,⟨⟨(R u78 Z631 78),Z5807,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R Z1817 u103 103),Z7120,(R Z1817 u103 103),(R Z1817 u103 103)⟩,(R u53 Z2732 53),(R (R Z5211 u87 87) u103 103)⟩,⟨⟨(R Z968 u87 87),(R Z6218 u110 110),(R Z968 u87 87),(R Z968 u87 87)⟩,⟨Z2046,Z7302,Z2046,Z2046⟩,(R u121 Z2937 121),Z5323⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z5542 u106 106),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1316,(R Z6678 u47 47),Z1316,Z1316⟩,⟨(R Z2293 u124 124),(R (R Z7687 u64 64) u128 128),(R Z2293 u124 124),(R Z2293 u124 124)⟩,Z3642⟩,⟨⟨(R u65 Z421 65),(R Z5717 u103 103),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u78 Z1532 78),(R Z6988 u110 110),(R u78 Z1532 78),(R u78 Z1532 78)⟩,Z2598,Z4484⟩,⟨⟨(R u78 Z692 78),Z5962,(R u78 Z692 78),(R u78 Z692 78)⟩,⟨(R u68 Z1857 68),(R (R Z7172 u64 64) u128 128),(R u68 Z1857 68),(R u68 Z1857 68)⟩,(R u117 Z2751 117),(R Z5234 u87 87)⟩,⟨⟨(R u68 Z1006 68),(R Z6310 u30 30),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z2082,(R (R Z7387 u64 64) u128 128),Z2082,Z2082⟩,(R u57 Z3013 57),(R Z5372 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5424,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1130,Z6430,Z1130,Z1130⟩,⟨(R (R Z2160 u58 58) u170 170),(R Z7456 u31 31),(R (R Z2160 u58 58) u170 170),(R (R Z2160 u58 58) u170 170)⟩,(R (R (R (R Z3233 u31 31) u61 61) u64 64) u191 191)⟩,⟨⟨(R u65 Z218 65),Z5572,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R (R Z1364 u31 31) u155 155),(R Z6835 u110 110),(R (R Z1364 u31 31) u155 155),(R (R Z1364 u31 31) u155 155)⟩,⟨(R u62 Z2354 62),(R (R (R Z7747 u30 30) u64 64) u128 128),(R u62 Z2354 62),(R u62 Z2354 62)⟩,(R Z4194 u87 87)⟩,⟨⟨(R Z540 u79 79),(R Z5755 u106 106),(R Z540 u79 79),(R Z540 u79 79)⟩,⟨(R u65 Z1703 65),(R Z7024 u47 47),(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2661,Z4592⟩,⟨⟨(R u65 Z840 65),Z6054,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1939,(R Z7244 u110 110),Z1939,Z1939⟩,Z2878,(R (R Z5271 u87 87) u106 106)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z5472 u106 106),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R (R (R Z1230 u86 86) u87 87) u96 96),Z6514,(R (R (R Z1230 u86 86) u87 87) u96 96),(R (R (R Z1230 u86 86) u87 87) u96 96)⟩,⟨Z2228,(R Z7486 u47 47),Z2228,Z2228⟩,Z3359⟩,⟨⟨(R u4 Z339 4),(R Z5667 u106 106),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1391,(R Z6908 u31 31),Z1391,Z1391⟩,⟨Z2465,(R (R Z7807 u64 64) u128 128),Z2465,Z2465⟩,(R Z4234 u87 87)⟩,⟨⟨(R u68 Z577 68),(R Z5779 u106 106),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R Z1764 u106 106),(R Z7050 u47 47),(R Z1764 u106 106),(R Z1764 u106 106)⟩,Z2704,Z4690⟩,⟨⟨(R Z916 u86 86),(R Z6130 u30 30),(R Z916 u86 86),(R Z916 u86 86)⟩,⟨(R Z1976 u110 110),(R (R Z7282 u64 64) u128 128),(R Z1976 u110 110),(R Z1976 u110 110)⟩,(R u57 Z2920 57),(R Z5298 u87 87)⟩⟩,⟨⟨⟨(R u4 Z146 4),Z5525,(R u4 Z146 4),(R u4 Z146 4)⟩,⟨(R u121 Z1271 121),Z6630,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u60 Z2254 60),(R Z7640 u47 47),(R u60 Z2254 60),(R u60 Z2254 60)⟩,Z3491⟩,⟨⟨(R u68 Z377 68),Z5694,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1447,Z6940,Z1447,Z1447⟩,⟨(R u57 (R u53 Z2512 53) 57),(R (R Z7848 u64 64) u128 128),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z4376⟩,⟨⟨(R u78 Z635 78),Z5818,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R u4 Z1827 4),(R Z7129 u30 30),(R u4 Z1827 4),(R u4 Z1827 4)⟩,(R u117 Z2738 117),(R Z5215 u87 87)⟩,⟨⟨(R u4 Z976 4),Z6238,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z2067,(R (R Z7342 u64 64) u128 128),Z2067,Z2067⟩,(R u121 Z2944 121),Z5331⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z5547 u106 106),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1326,(R (R Z6690 u47 47) u110 110),Z1326,Z1326⟩,⟨(R (R (R Z2318 u47 47) u61 61) u173 173),(R (R Z7701 u31 31) u110 110),(R (R (R Z2318 u47 47) u61 61) u173 173),(R (R (R Z2318 u47 47) u61 61) u173 173)⟩,Z3690⟩,⟨⟨(R u65 Z428 65),(R Z5721 u103 103),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1602 u79 79) u96 96),(R (R Z6997 u30 30) u110 110),(R (R Z1602 u79 79) u96 96),(R (R Z1602 u79 79) u96 96)⟩,Z2602,(R Z4524 u103 103)⟩,⟨⟨(R (R u78 Z701 78) u110 110),Z5978,(R (R u78 Z701 78) u110 110),(R (R u78 Z701 78) u110 110)⟩,⟨(R u68 Z1863 68),(R Z7184 u110 110),(R u68 Z1863 68),(R u68 Z1863 68)⟩,(R u117 Z2785 117),(R Z5250 u87 87)⟩,⟨⟨(R u68 Z1013 68),Z6330,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u57 Z2095 57),(R (R Z7392 u47 47) u110 110),(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u121 Z3037 121),(R Z5376 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5446,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z1153 u31 31) u151 151),Z6450,(R (R Z1153 u31 31) u151 151),(R (R Z1153 u31 31) u151 151)⟩,⟨Z2193,Z7463,Z2193,Z2193⟩,Z3256⟩,⟨⟨(R Z250 u14 14),Z5580,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1373,(R (R Z6873 u64 64) u128 128),Z1373,Z1373⟩,⟨(R u62 Z2365 62),(R (R (R Z7763 u30 30) u47 47) u110 110),(R u62 Z2365 62),(R u62 Z2365 62)⟩,(R (R Z4210 u87 87) u103 103)⟩,⟨⟨Z546,(R Z5761 u106 106),Z546,Z546⟩,⟨Z1726,(R (R Z7030 u64 64) u128 128),Z1726,Z1726⟩,(R u60 Z2668 60),Z4600⟩,⟨⟨(R u65 Z851 65),Z6078,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1951,(R Z7249 u30 30),Z1951,Z1951⟩,Z2891,(R Z5277 u87 87)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z5481,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R (R Z1234 u86 86) u96 96),(R (R Z6534 u30 30) u31 31),(R (R Z1234 u86 86) u96 96),(R (R Z1234 u86 86) u96 96)⟩,⟨Z2234,(R (R Z7511 u64 64) u128 128),Z2234,Z2234⟩,Z3380⟩,⟨⟨(R u4 Z346 4),Z5673,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u60 (R u32 Z1401 32) 60),(R Z6913 u110 110),(R u60 (R u32 Z1401 32) 60),(R u60 (R u32 Z1401 32) 60)⟩,⟨(R (R (R Z2475 u47 47) u64 64) u176 176),(R (R Z7817 u64 64) u128 128),(R (R (R Z2475 u47 47) u64 64) u176 176),(R (R (R Z2475 u47 47) u64 64) u176 176)⟩,(R Z4252 u87 87)⟩,⟨⟨(R u68 Z586 68),Z5790,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1787,Z7071,Z1787,Z1787⟩,Z2715,(R Z5193 u87 87)⟩,⟨⟨Z938,(R Z6154 u110 110),Z938,Z938⟩,⟨Z1987,(R (R Z7287 u47 47) u110 110),Z1987,Z1987⟩,(R u57 Z2928 57),(R Z5309 u87 87)⟩⟩,⟨⟨⟨(R u4 Z157 4),(R (R Z5532 u103 103) u106 106),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u121 Z1279 121),Z6646,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u60 Z2261 60),(R (R (R Z7659 u31 31) u64 64) u128 128),(R u60 Z2261 60),(R u60 Z2261 60)⟩,Z3505⟩,⟨⟨Z387,Z5704,Z387,Z387⟩,⟨Z1476,(R (R Z6958 u64 64) u128 128),Z1476,Z1476⟩,(R u121 (R u117 Z2544 117) 121),Z4392⟩,⟨⟨(R u78 Z679 78),Z5824,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R u4 Z1834 4),(R (R Z7141 u31 31) u110 110),(R u4 Z1834 4),(R u4 Z1834 4)⟩,(R u117 Z2742 117),(R (R Z5224 u87 87) u103 103)⟩,⟨⟨(R u4 Z984 4),Z6270,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z2072,(R (R (R Z7361 u30 30) u64 64) u128 128),Z2072,Z2072⟩,Z2999,Z5336⟩⟩,⟨⟨⟨(R u68 Z174 68),Z5553,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1330,(R (R Z6710 u64 64) u128 128),Z1330,Z1330⟩,⟨Z2332,(R Z7708 u110 110),Z2332,Z2332⟩,Z3725⟩,⟨⟨Z440,(R Z5728 u103 103),Z440,Z440⟩,⟨(R (R (R u32 (R (R Z1628 u30 30) u31 31) 32) u64 64) u160 160),(R Z7002 u31 31),(R (R (R u32 (R (R Z1628 u30 30) u31 31) 32) u64 64) u160 160),(R (R (R u32 (R (R Z1628 u30 30) u31 31) 32) u64 64) u160 160)⟩,Z2610,(R Z4540 u103 103)⟩,⟨⟨(R u15 Z706 15),Z5998,(R u15 Z706 15),(R u15 Z706 15)⟩,⟨(R u53 Z1879 53),(R Z7193 u31 31),(R u53 Z1879 53),(R u53 Z1879 53)⟩,(R u53 Z2809 53),(R Z5257 u87 87)⟩,⟨⟨(R u53 (R u22 Z1027 22) 53),(R (R Z6346 u64 64) u128 128),(R u53 (R u22 Z1027 22) 53),(R u53 (R u22 Z1027 22) 53)⟩,⟨(R u121 Z2125 121),(R (R Z7397 u64 64) u128 128),(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u121 Z3041 121),Z5383⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z5396,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u53 Z1041 53),(R Z6386 u110 110),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z2140,(R (R Z7433 u64 64) u128 128),Z2140,Z2140⟩,(R (R (R u60 (R Z3075 u58 58) 60) u64 64) u188 188)⟩,⟨⟨(R u65 Z202 65),Z5561,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1337,(R Z6761 u47 47),Z1337,Z1337⟩,⟨(R Z2345 u110 110),(R Z7723 u110 110),(R Z2345 u110 110),(R Z2345 u110 110)⟩,Z3746⟩,⟨⟨(R Z490 u106 106),(R Z5738 u103 103),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1659,(R (R (R Z7008 u31 31) u64 64) u128 128),Z1659,Z1659⟩,(R Z2639 u179 179),(R Z4562 u106 106)⟩,⟨⟨Z758,(R Z6018 u47 47),Z758,Z758⟩,⟨(R u117 Z1907 117),(R (R Z7201 u64 64) u128 128),(R u117 Z1907 117),(R u117 Z1907 117)⟩,(R u53 Z2820 53),(R (R Z5262 u87 87) u103 103)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z5456 u103 103),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u22 Z1186 22),Z6474,(R u22 Z1186 22),(R u22 Z1186 22)⟩,⟨Z2216,(R (R Z7473 u64 64) u128 128),Z2216,Z2216⟩,Z3263⟩,⟨⟨(R u15 Z301 15),(R Z5656 u103 103),(R u15 Z301 15),(R u15 Z301 15)⟩,⟨Z1379,Z6884,Z1379,Z1379⟩,⟨Z2439,(R (R Z7788 u31 31) u47 47),Z2439,Z2439⟩,(R Z4220 u87 87)⟩,⟨⟨(R u4 Z557 4),(R Z5768 u106 106),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1738,(R (R (R Z7035 u47 47) u64 64) u128 128),Z1738,Z1738⟩,(R u60 Z2680 60),Z4647⟩,⟨⟨Z888,Z6102,Z888,Z888⟩,⟨Z1966,(R (R (R Z7264 u31 31) u64 64) u128 128),Z1966,Z1966⟩,Z2904,(R Z5285 u87 87)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z5494,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u57 Z1248 57),(R Z6562 u30 30),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2239,(R (R (R Z7538 u31 31) u64 64) u128 128),Z2239,Z2239⟩,Z3418⟩,⟨⟨(R u68 Z361 68),Z5680,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1422,Z6926,Z1422,Z1422⟩,⟨Z2487,(R (R Z7832 u64 64) u128 128),Z2487,Z2487⟩,Z4324⟩,⟨⟨Z595,Z5801,Z595,Z595⟩,⟨(R Z1814 u103 103),(R (R Z7081 u64 64) u128 128),(R Z1814 u103 103),(R Z1814 u103 103)⟩,(R u53 Z2728 53),(R Z5204 u87 87)⟩,⟨⟨(R Z964 u87 87),Z6186,(R Z964 u87 87),(R Z964 u87 87)⟩,⟨Z2038,(R Z7298 u31 31),Z2038,Z2038⟩,(R u121 Z2933 121),Z5319⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z5537 u103 103),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R (R (R Z1310 u30 30) u58 58) u154 154),Z6666,(R (R (R Z1310 u30 30) u58 58) u154 154),(R (R (R Z1310 u30 30) u58 58) u154 154)⟩,⟨(R Z2290 u106 106),(R (R Z7681 u64 64) u128 128),(R Z2290 u106 106),(R Z2290 u106 106)⟩,Z3635⟩,⟨⟨(R u1 Z401 1),(R (R Z5712 u103 103) u106 106),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1497,Z6976,Z1497,Z1497⟩,(R (R (R Z2581 u54 54) u58 58) u178 178),(R Z4472 u103 103)⟩,⟨⟨(R u78 Z686 78),Z5849,(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R u68 Z1851 68),(R (R Z7162 u64 64) u128 128),(R u68 Z1851 68),(R u68 Z1851 68)⟩,(R u117 Z2748 117),(R Z5229 u87 87)⟩,⟨⟨(R u68 Z999 68),Z6298,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R Z2079 u103 103),(R Z7373 u110 110),(R Z2079 u103 103),(R Z2079 u103 103)⟩,(R u57 Z3010 57),(R Z5366 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z5419,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u22 Z1088 22),Z6406,(R u22 Z1088 22),(R u22 Z1088 22)⟩,⟨Z2154,(R (R Z7443 u64 64) u128 128),Z2154,Z2154⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨(R u65 Z212 65),Z5567,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1341,(R (R Z6828 u64 64) u128 128),Z1341,Z1341⟩,⟨Z2350,(R (R (R Z7731 u47 47) u64 64) u128 128),Z2350,Z2350⟩,Z3866⟩,⟨⟨Z522,(R Z5746 u103 103),Z522,Z522⟩,⟨(R u65 Z1694 65),(R (R Z7015 u64 64) u128 128),(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2658,(R Z4568 u106 106)⟩,⟨⟨(R (R Z809 u79 79) u96 96),Z6034,(R (R Z809 u79 79) u96 96),(R (R Z809 u79 79) u96 96)⟩,⟨Z1924,(R Z7235 u47 47),Z1924,Z1924⟩,(R u117 Z2834 117),(R (R Z5268 u87 87) u106 106)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z5463 u103 103),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u32 (R u22 Z1197 22) 32),(R (R Z6492 u64 64) u128 128),(R u32 (R u22 Z1197 22) 32),(R u32 (R u22 Z1197 22) 32)⟩,⟨Z2224,(R (R Z7483 u47 47) u110 110),Z2224,Z2224⟩,Z3353⟩,⟨⟨(R (R (R Z333 u79 79) u87 87) u103 103),(R Z5664 u106 106),(R (R (R Z333 u79 79) u87 87) u103 103),(R (R (R Z333 u79 79) u87 87) u103 103)⟩,⟨Z1387,(R Z6897 u110 110),Z1387,Z1387⟩,⟨(R (R Z2452 u79 79) u103 103),(R (R (R (R Z7795 u31 31) u47 47) u64 64) u128 128),(R (R Z2452 u79 79) u103 103),(R (R Z2452 u79 79) u103 103)⟩,(R Z4230 u87 87)⟩,⟨⟨(R u4 Z564 4),(R Z5774 u106 106),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1761,Z7042,Z1761,Z1761⟩,Z2693,Z4672⟩,⟨⟨(R Z911 u86 86),Z6118,(R Z911 u86 86),(R Z911 u86 86)⟩,⟨Z1973,(R (R Z7271 u64 64) u128 128),Z1973,Z1973⟩,(R Z2909 u128 128),(R Z5292 u87 87)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z5522 u106 106),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u121 Z1265 121),(R (R Z6590 u31 31) u47 47),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2243,(R (R Z7587 u64 64) u128 128),Z2243,Z2243⟩,Z3425⟩,⟨⟨(R u68 Z371 68),Z5686,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R Z1444 u124 124),Z6934,(R Z1444 u124 124),(R Z1444 u124 124)⟩,⟨(R (R Z2503 u110 110) u128 128),(R (R Z7842 u64 64) u128 128),(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,Z4344⟩,⟨⟨(R u78 Z632 78),Z5810,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1818,Z7123,Z1818,Z1818⟩,(R u53 Z2735 53),(R (R Z5212 u87 87) u106 106)⟩,⟨⟨(R Z969 u87 87),(R Z6222 u47 47),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨Z2052,(R Z7303 u110 110),Z2052,Z2052⟩,(R u121 Z2938 121),Z5326⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z5543 u106 106),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1317,Z6682,Z1317,Z1317⟩,⟨(R (R Z2294 u106 106) u124 124),(R (R Z7693 u30 30) u110 110),(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩,Z3644⟩,⟨⟨(R u65 Z422 65),(R Z5718 u103 103),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R (R Z1548 u86 86) u96 96) u126 126),(R Z6989 u47 47),(R (R (R Z1548 u86 86) u96 96) u126 126),(R (R (R Z1548 u86 86) u96 96) u126 126)⟩,Z2599,Z4488⟩,⟨⟨(R u78 Z695 78),Z5966,(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R u68 Z1859 68),(R Z7179 u31 31),(R u68 Z1859 68),(R u68 Z1859 68)⟩,(R u117 Z2752 117),(R (R Z5247 u87 87) u103 103)⟩,⟨⟨(R u68 Z1008 68),Z6318,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z2083,(R Z7388 u110 110),Z2083,Z2083⟩,(R u57 Z3014 57),(R Z5373 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5426,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z1150 u31 31) u151 151),(R Z6434 u110 110),(R (R Z1150 u31 31) u151 151),(R (R Z1150 u31 31) u151 151)⟩,⟨(R (R Z2161 u58 58) u170 170),(R (R Z7457 u31 31) u110 110),(R (R Z2161 u58 58) u170 170),(R (R Z2161 u58 58) u170 170)⟩,(R (R (R (R (R Z3234 u31 31) u47 47) u61 61) u64 64) u191 191)⟩,⟨⟨(R u65 Z219 65),Z5573,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1368,(R (R Z6838 u64 64) u128 128),Z1368,Z1368⟩,⟨(R u62 Z2356 62),(R (R (R Z7753 u30 30) u64 64) u128 128),(R u62 Z2356 62),(R u62 Z2356 62)⟩,(R Z4198 u87 87)⟩,⟨⟨(R Z541 u79 79),(R Z5756 u106 106),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z1706,(R (R Z7026 u64 64) u128 128),Z1706,Z1706⟩,Z2665,Z4594⟩,⟨⟨(R u65 Z843 65),Z6058,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1942,(R Z7245 u47 47),Z1942,Z1942⟩,(R (R (R Z2880 u54 54) u64 64) u184 184),(R (R Z5272 u87 87) u106 106)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z5473,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R (R Z1231 u86 86) u87 87),(R Z6518 u110 110),(R (R Z1231 u86 86) u87 87),(R (R Z1231 u86 86) u87 87)⟩,⟨Z2230,(R (R (R Z7487 u47 47) u64 64) u128 128),Z2230,Z2230⟩,Z3373⟩,⟨⟨(R u4 Z340 4),(R Z5668 u106 106),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1393,Z6909,Z1393,Z1393⟩,⟨Z2467,(R Z7809 u47 47),Z2467,Z2467⟩,(R Z4238 u87 87)⟩,⟨⟨(R u68 Z580 68),(R Z5782 u106 106),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1765,Z7053,Z1765,Z1765⟩,Z2705,Z4692⟩,⟨⟨Z917,Z6142,Z917,Z917⟩,⟨Z1978,(R Z7283 u110 110),Z1978,Z1978⟩,(R u57 Z2921 57),(R Z5302 u87 87)⟩⟩,⟨⟨⟨(R u4 Z152 4),Z5527,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u121 Z1274 121),Z6634,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2255,(R (R Z7642 u64 64) u128 128),Z2255,Z2255⟩,Z3493⟩,⟨⟨(R u68 Z378 68),Z5697,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R (R (R (R Z1469 u30 30) u31 31) u61 61) u157 157),(R Z6942 u110 110),(R (R (R (R Z1469 u30 30) u31 31) u61 61) u157 157),(R (R (R (R Z1469 u30 30) u31 31) u61 61) u157 157)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R (R (R (R Z7850 u47 47) u64 64) u110 110) u128 128),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,(R Z4380 u103 103)⟩,⟨⟨Z644,Z5819,Z644,Z644⟩,⟨(R u4 Z1828 4),(R Z7132 u30 30),(R u4 Z1828 4),(R u4 Z1828 4)⟩,(R u117 Z2739 117),(R Z5216 u87 87)⟩,⟨⟨(R u4 Z978 4),Z6246,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z2068,(R Z7349 u110 110),Z2068,Z2068⟩,(R u121 Z2945 121),Z5332⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z5550 u106 106),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1327,(R Z6694 u110 110),Z1327,Z1327⟩,⟨(R (R (R Z2319 u47 47) u61 61) u173 173),(R (R (R Z7704 u31 31) u64 64) u128 128),(R (R (R Z2319 u47 47) u61 61) u173 173),(R (R (R Z2319 u47 47) u61 61) u173 173)⟩,Z3691⟩,⟨⟨(R u65 Z430 65),(R Z5724 u103 103),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R (R Z1603 u79 79) u87 87) u96 96),(R (R Z6998 u30 30) u47 47),(R (R (R Z1603 u79 79) u87 87) u96 96),(R (R (R Z1603 u79 79) u87 87) u96 96)⟩,Z2607,(R Z4528 u103 103)⟩,⟨⟨(R (R u78 Z702 78) u110 110),Z5982,(R (R u78 Z702 78) u110 110),(R (R u78 Z702 78) u110 110)⟩,⟨(R u68 Z1864 68),(R Z7185 u47 47),(R u68 Z1864 68),(R u68 Z1864 68)⟩,Z2806,(R Z5251 u87 87)⟩,⟨⟨(R u68 Z1015 68),(R Z6334 u110 110),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u57 Z2102 57),(R Z7393 u110 110),(R u57 Z2102 57),(R u57 Z2102 57)⟩,(R u121 Z3038 121),(R Z5377 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z5447,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z1154 u31 31) u151 151),(R Z6454 u30 30),(R (R Z1154 u31 31) u151 151),(R (R Z1154 u31 31) u151 151)⟩,⟨Z2198,(R Z7464 u110 110),Z2198,Z2198⟩,(R Z3258 u128 128)⟩,⟨⟨(R u78 Z263 78),Z5583,(R u78 Z263 78),(R u78 Z263 78)⟩,⟨Z1374,(R (R Z6877 u64 64) u128 128),Z1374,Z1374⟩,⟨(R Z2370 u14 14),(R (R (R (R Z7765 u30 30) u64 64) u110 110) u128 128),(R Z2370 u14 14),(R Z2370 u14 14)⟩,(R (R Z4211 u87 87) u103 103)⟩,⟨⟨(R u4 Z548 4),(R Z5762 u106 106),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1729,(R (R Z7031 u47 47) u110 110),Z1729,Z1729⟩,(R u60 Z2671 60),Z4604⟩,⟨⟨Z859,Z6082,Z859,Z859⟩,⟨Z1954,(R (R Z7253 u30 30) u110 110),Z1954,Z1954⟩,Z2895,(R Z5278 u87 87)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z5482,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1235,(R Z6542 u30 30),Z1235,Z1235⟩,⟨Z2235,(R (R Z7521 u64 64) u128 128),Z2235,Z2235⟩,Z3412⟩,⟨⟨(R u4 Z347 4),Z5674,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u32 Z1405 32),(R Z6914 u47 47),(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨(R (R (R Z2477 u47 47) u64 64) u176 176),(R (R Z7822 u64 64) u128 128),(R (R (R Z2477 u47 47) u64 64) u176 176),(R (R (R Z2477 u47 47) u64 64) u176 176)⟩,(R Z4270 u103 103)⟩,⟨⟨(R u68 Z587 68),Z5791,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1788,Z7074,Z1788,Z1788⟩,(R Z2716 u124 124),(R Z5194 u87 87)⟩,⟨⟨Z941,Z6162,Z941,Z941⟩,⟨(R (R Z2003 u47 47) u167 167),(R (R (R Z7289 u64 64) u110 110) u128 128),(R (R Z2003 u47 47) u167 167),(R (R Z2003 u47 47) u167 167)⟩,(R (R (R (R u57 Z2929 57) u58 58) u61 61) u185 185),Z5313⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z5533 u103 103),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u121 Z1280 121),(R (R Z6650 u64 64) u128 128),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2264,(R (R Z7666 u64 64) u128 128),Z2264,Z2264⟩,Z3559⟩,⟨⟨(R u1 Z389 1),(R (R Z5708 u103 103) u106 106),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1485,Z6964,Z1485,Z1485⟩,(R u121 (R u117 Z2550 117) 121),Z4396⟩,⟨⟨(R u78 Z680 78),Z5827,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R u4 Z1836 4),(R (R (R Z7144 u31 31) u64 64) u128 128),(R u4 Z1836 4),(R u4 Z1836 4)⟩,(R u117 Z2743 117),(R (R Z5225 u87 87) u106 106)⟩,⟨⟨(R u4 Z986 4),Z6274,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z2073,(R Z7365 u31 31),Z2073,Z2073⟩,(R u60 (R u57 Z3000 57) 60),Z5339⟩⟩,⟨⟨⟨Z175,Z5554,Z175,Z175⟩,⟨Z1332,Z6719,Z1332,Z1332⟩,⟨Z2334,(R (R Z7711 u64 64) u128 128),Z2334,Z2334⟩,Z3726⟩,⟨⟨(R Z461 u14 14),(R Z5731 u103 103),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R (R (R u32 (R (R Z1629 u30 30) u31 31) 32) u64 64) u160 160),(R Z7003 u31 31),(R (R (R u32 (R (R Z1629 u30 30) u31 31) 32) u64 64) u160 160),(R (R (R u32 (R (R Z1629 u30 30) u31 31) 32) u64 64) u160 160)⟩,Z2611,(R Z4552 u103 103)⟩,⟨⟨(R u15 Z707 15),Z6002,(R u15 Z707 15),(R u15 Z707 15)⟩,⟨(R u53 Z1885 53),Z7194,(R u53 Z1885 53),(R u53 Z1885 53)⟩,(R u53 Z2810 53),(R (R (R Z5258 u87 87) u103 103) u106 106)⟩,⟨⟨(R u53 (R u22 Z1032 22) 53),Z6350,(R u53 (R u22 Z1032 22) 53),(R u53 (R u22 Z1032 22) 53)⟩,⟨(R u121 Z2126 121),(R Z7407 u110 110),(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u60 Z3061 60),Z5386⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z5402,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u117 Z1067 117),Z6394,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2147,Z7439,Z2147,Z2147⟩,(R (R (R u60 (R Z3078 u58 58) 60) u64 64) u188 188)⟩,⟨⟨(R u65 Z206 65),Z5562,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1338,(R (R Z6763 u64 64) u128 128),Z1338,Z1338⟩,⟨(R Z2346 u110 110),(R (R Z7726 u64 64) u128 128),(R Z2346 u110 110),(R Z2346 u110 110)⟩,Z3756⟩,⟨⟨Z493,(R Z5739 u103 103),Z493,Z493⟩,⟨(R u1 Z1663 1),Z7011,(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2645,(R Z4563 u106 106)⟩,⟨⟨(R u32 (R u15 Z768 15) 32),Z6022,(R u32 (R u15 Z768 15) 32),(R u32 (R u15 Z768 15) 32)⟩,⟨(R u117 Z1914 117),(R Z7205 u30 30),(R u117 Z1914 117),(R u117 Z1914 117)⟩,(R u53 Z2821 53),(R (R Z5263 u87 87) u103 103)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z5457 u103 103),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u32 Z1191 32),(R Z6478 u110 110),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z2219,(R (R Z7478 u64 64) u128 128),Z2219,Z2219⟩,Z3317⟩,⟨⟨(R (R Z328 u79 79) u87 87),(R Z5658 u103 103),(R (R Z328 u79 79) u87 87),(R (R Z328 u79 79) u87 87)⟩,⟨Z1381,Z6885,Z1381,Z1381⟩,⟨(R (R Z2449 u79 79) u103 103),(R (R (R Z7790 u31 31) u64 64) u128 128),(R (R Z2449 u79 79) u103 103),(R (R Z2449 u79 79) u103 103)⟩,(R Z4224 u87 87)⟩,⟨⟨(R u4 Z560 4),(R Z5769 u106 106),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1744,(R (R Z7036 u64 64) u128 128),Z1744,Z1744⟩,(R u60 Z2681 60),Z4652⟩,⟨⟨Z894,Z6106,Z894,Z894⟩,⟨Z1969,Z7267,Z1969,Z1969⟩,(R Z2906 u128 128),(R Z5286 u87 87)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z5499,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u57 Z1253 57),(R (R (R Z6566 u30 30) u64 64) u128 128),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2240,(R (R Z7560 u64 64) u128 128),Z2240,Z2240⟩,Z3420⟩,⟨⟨(R u68 Z365 68),Z5681,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1423,(R Z6928 u110 110),Z1423,Z1423⟩,⟨Z2489,(R (R Z7836 u64 64) u128 128),Z2489,Z2489⟩,Z4334⟩,⟨⟨Z599,Z5802,Z599,Z599⟩,⟨Z1815,Z7084,Z1815,Z1815⟩,(R u53 Z2729 53),(R Z5208 u87 87)⟩,⟨⟨(R Z966 u87 87),(R Z6194 u30 30),(R Z966 u87 87),(R Z966 u87 87)⟩,⟨Z2040,Z7299,Z2040,Z2040⟩,(R u121 Z2934 121),Z5320⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z5538 u103 103),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R (R (R Z1311 u30 30) u58 58) u154 154),(R (R Z6670 u64 64) u128 128),(R (R (R Z1311 u30 30) u58 58) u154 154),(R (R (R Z1311 u30 30) u58 58) u154 154)⟩,⟨(R (R Z2291 u106 106) u124 124),(R (R (R Z7684 u64 64) u110 110) u128 128),(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩,Z3637⟩,⟨⟨(R u65 Z415 65),(R (R Z5713 u103 103) u106 106),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1498,(R Z6979 u47 47),Z1498,Z1498⟩,(R (R (R Z2582 u54 54) u58 58) u178 178),(R Z4476 u106 106)⟩,⟨⟨(R u78 Z689 78),Z5954,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R u68 Z1853 68),(R (R Z7166 u64 64) u128 128),(R u68 Z1853 68),(R u68 Z1853 68)⟩,(R u117 Z2749 117),(R Z5230 u87 87)⟩,⟨⟨(R u68 Z1002 68),Z6302,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R Z2080 u103 103),(R Z7380 u47 47),(R Z2080 u103 103),(R Z2080 u103 103)⟩,(R u57 Z3011 57),(R Z5368 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z5420 u103 103),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R (R (R u22 Z1098 22) u30 30) u54 54) u150 150),Z6422,(R (R (R (R u22 Z1098 22) u30 30) u54 54) u150 150),(R (R (R (R u22 Z1098 22) u30 30) u54 54) u150 150)⟩,⟨(R (R Z2157 u58 58) u170 170),(R (R Z7444 u30 30) u31 31),(R (R Z2157 u58 58) u170 170),(R (R Z2157 u58 58) u170 170)⟩,Z3211⟩,⟨⟨(R u65 Z213 65),Z5568,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1343,Z6831,Z1343,Z1343⟩,⟨(R u62 Z2351 62),(R (R Z7732 u64 64) u128 128),(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3868⟩,⟨⟨Z529,(R Z5749 u103 103),Z529,Z529⟩,⟨(R u65 Z1698 65),(R Z7019 u47 47),(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2659,(R Z4572 u106 106)⟩,⟨⟨(R u1 Z814 1),Z6038,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1935,(R (R Z7237 u64 64) u128 128),Z1935,Z1935⟩,(R u117 Z2843 117),(R (R Z5269 u87 87) u106 106)⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z5465 u106 106),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u32 Z1200 32),(R Z6494 u30 30),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2225,(R Z7484 u110 110),Z2225,Z2225⟩,Z3355⟩,⟨⟨Z334,(R Z5665 u106 106),Z334,Z334⟩,⟨Z1389,(R Z6898 u47 47),Z1389,Z1389⟩,⟨(R (R Z2453 u79 79) u103 103),(R (R (R Z7796 u31 31) u64 64) u128 128),(R (R Z2453 u79 79) u103 103),(R (R Z2453 u79 79) u103 103)⟩,(R Z4231 u87 87)⟩,⟨⟨(R u4 Z566 4),(R Z5775 u106 106),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R Z1762 u106 106),Z7045,(R Z1762 u106 106),(R Z1762 u106 106)⟩,Z2698,Z4676⟩,⟨⟨(R Z913 u86 86),Z6122,(R Z913 u86 86),(R Z913 u86 86)⟩,⟨(R Z1974 u110 110),(R (R Z7277 u64 64) u128 128),(R Z1974 u110 110),(R Z1974 u110 110)⟩,(R Z2910 u128 128),(R Z5294 u87 87)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z5523,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u121 Z1268 121),(R Z6614 u110 110),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u60 Z2245 60),(R (R (R Z7596 u30 30) u64 64) u128 128),(R u60 Z2245 60),(R u60 Z2245 60)⟩,Z3430⟩,⟨⟨(R u68 Z372 68),Z5687,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R (R Z1445 u96 96) u124 124),(R Z6937 u31 31),(R (R Z1445 u96 96) u124 124),(R (R Z1445 u96 96) u124 124)⟩,⟨(R (R Z2504 u110 110) u128 128),(R (R (R Z7845 u64 64) u110 110) u128 128),(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩,Z4356⟩,⟨⟨(R u78 Z633 78),Z5813,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R u4 Z1822 4),(R Z7124 u110 110),(R u4 Z1822 4),(R u4 Z1822 4)⟩,(R (R (R (R u53 Z2736 53) u54 54) u61 61) u181 181),(R Z5213 u87 87)⟩,⟨⟨Z970,Z6226,Z970,Z970⟩,⟨Z2053,(R Z7304 u47 47),Z2053,Z2053⟩,(R u121 Z2942 121),Z5328⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z5544 u106 106),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1319,(R (R Z6685 u64 64) u128 128),Z1319,Z1319⟩,⟨Z2295,(R (R Z7694 u30 30) u47 47),Z2295,Z2295⟩,Z3649⟩,⟨⟨(R u65 Z424 65),(R Z5719 u103 103),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1592,(R (R Z6991 u64 64) u128 128),Z1592,Z1592⟩,Z2600,Z4496⟩,⟨⟨(R u78 Z699 78),Z5970,(R u78 Z699 78),(R u78 Z699 78)⟩,⟨(R u68 Z1860 68),Z7180,(R u68 Z1860 68),(R u68 Z1860 68)⟩,(R u117 Z2780 117),(R (R Z5248 u87 87) u106 106)⟩,⟨⟨(R u68 Z1010 68),Z6322,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u57 Z2086 57),(R Z7389 u47 47),(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u57 Z3015 57),(R Z5374 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5444 u106 106),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z1151 u31 31) u151 151),Z6442,(R (R Z1151 u31 31) u151 151),(R (R Z1151 u31 31) u151 151)⟩,⟨(R (R Z2162 u58 58) u170 170),(R (R Z7458 u31 31) u47 47),(R (R Z2162 u58 58) u170 170),(R (R Z2162 u58 58) u170 170)⟩,(R (R (R (R (R Z3235 u31 31) u47 47) u61 61) u64 64) u191 191)⟩,⟨⟨Z225,Z5576,Z225,Z225⟩,⟨Z1370,(R (R (R Z6847 u30 30) u64 64) u128 128),Z1370,Z1370⟩,⟨(R u62 Z2360 62),(R (R (R Z7758 u30 30) u64 64) u128 128),(R u62 Z2360 62),(R u62 Z2360 62)⟩,(R Z4200 u87 87)⟩,⟨⟨(R Z544 u79 79),(R Z5757 u106 106),(R Z544 u79 79),(R Z544 u79 79)⟩,⟨Z1712,(R Z7027 u110 110),Z1712,Z1712⟩,Z2666,Z4596⟩,⟨⟨(R u65 Z845 65),(R Z6062 u30 30),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R Z1945 u54 54) u166 166),(R (R Z7247 u64 64) u128 128),(R (R Z1945 u54 54) u166 166),(R (R Z1945 u54 54) u166 166)⟩,(R (R (R Z2881 u54 54) u64 64) u184 184),(R (R Z5273 u87 87) u106 106)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z5474,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R (R (R Z1232 u86 86) u87 87) u96 96),(R (R Z6529 u64 64) u128 128),(R (R (R Z1232 u86 86) u87 87) u96 96),(R (R (R Z1232 u86 86) u87 87) u96 96)⟩,⟨Z2232,(R (R Z7488 u64 64) u128 128),Z2232,Z2232⟩,Z3375⟩,⟨⟨(R u4 Z341 4),(R Z5671 u106 106),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1394,Z6910,Z1394,Z1394⟩,⟨Z2469,(R (R Z7811 u64 64) u128 128),Z2469,Z2469⟩,(R Z4240 u87 87)⟩,⟨⟨(R u68 Z581 68),(R Z5785 u106 106),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1771,Z7060,Z1771,Z1771⟩,(R Z2713 u124 124),Z4696⟩,⟨⟨Z924,Z6146,Z924,Z924⟩,⟨Z1981,(R Z7284 u47 47),Z1981,Z1981⟩,(R u57 Z2922 57),(R Z5303 u87 87)⟩⟩,⟨⟨⟨(R u4 Z153 4),Z5528,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u121 Z1276 121),(R Z6638 u110 110),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u60 Z2258 60),(R (R (R Z7651 u30 30) u64 64) u128 128),(R u60 Z2258 60),(R u60 Z2258 60)⟩,Z3495⟩,⟨⟨(R u68 Z379 68),Z5698,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R (R (R (R Z1470 u30 30) u31 31) u61 61) u157 157),(R Z6943 u47 47),(R (R (R (R Z1470 u30 30) u31 31) u61 61) u157 157),(R (R (R (R Z1470 u30 30) u31 31) u61 61) u157 157)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R (R (R Z7851 u64 64) u110 110) u128 128),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,(R Z4384 u106 106)⟩,⟨⟨Z645,Z5822,Z645,Z645⟩,⟨(R u4 Z1831 4),(R (R Z7133 u30 30) u110 110),(R u4 Z1831 4),(R u4 Z1831 4)⟩,(R u117 Z2740 117),(R Z5218 u87 87)⟩,⟨⟨(R u4 Z980 4),Z6250,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z2070,(R (R Z7352 u64 64) u128 128),Z2070,Z2070⟩,(R u121 Z2981 121),Z5333⟩⟩,⟨⟨⟨(R u68 Z172 68),Z5551,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1328,(R (R (R Z6698 u64 64) u110 110) u128 128),Z1328,Z1328⟩,⟨(R (R Z2320 u61 61) u173 173),Z7706,(R (R Z2320 u61 61) u173 173),(R (R Z2320 u61 61) u173 173)⟩,Z3692⟩,⟨⟨(R u65 Z431 65),(R Z5725 u103 103),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R (R Z1604 u79 79) u87 87) u96 96),(R (R (R Z7000 u30 30) u64 64) u128 128),(R (R (R Z1604 u79 79) u87 87) u96 96),(R (R (R Z1604 u79 79) u87 87) u96 96)⟩,Z2608,(R Z4530 u103 103)⟩,⟨⟨(R (R u78 Z703 78) u110 110),Z5986,(R (R u78 Z703 78) u110 110),(R (R u78 Z703 78) u110 110)⟩,⟨Z1871,(R (R Z7187 u64 64) u128 128),Z1871,Z1871⟩,(R u53 Z2807 53),(R Z5253 u87 87)⟩,⟨⟨(R u68 Z1016 68),(R Z6338 u47 47),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u121 Z2121 121),(R (R (R Z7394 u64 64) u110 110) u128 128),(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u121 Z3039 121),(R Z5378 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z5450,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z1155 u31 31) u151 151),Z6462,(R (R Z1155 u31 31) u151 151),(R (R Z1155 u31 31) u151 151)⟩,⟨(R (R Z2210 u47 47) u171 171),(R Z7465 u47 47),(R (R Z2210 u47 47) u171 171),(R (R Z2210 u47 47) u171 171)⟩,(R Z3259 u128 128)⟩,⟨⟨(R u78 Z269 78),(R (R Z5653 u103 103) u106 106),(R u78 Z269 78),(R u78 Z269 78)⟩,⟨Z1375,(R (R (R Z6880 u64 64) u110 110) u128 128),Z1375,Z1375⟩,⟨Z2428,(R (R (R (R Z7767 u30 30) u47 47) u64 64) u128 128),Z2428,Z2428⟩,(R (R Z4212 u87 87) u103 103)⟩,⟨⟨(R u4 Z551 4),(R Z5763 u106 106),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1734,(R Z7032 u110 110),Z1734,Z1734⟩,(R u60 Z2675 60),Z4608⟩,⟨⟨Z864,Z6094,Z864,Z864⟩,⟨Z1957,(R (R Z7254 u30 30) u47 47),Z1957,Z1957⟩,Z2897,(R Z5279 u87 87)⟩⟩,⟨⟨⟨Z88,Z5484,Z88,Z88⟩,⟨(R u57 Z1239 57),(R Z6550 u30 30),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2236,(R (R Z7527 u30 30) u110 110),Z2236,Z2236⟩,Z3413⟩,⟨⟨(R u4 Z351 4),Z5675,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u60 (R u32 Z1407 32) 60),(R (R Z6916 u64 64) u128 128),(R u60 (R u32 Z1407 32) 60),(R u60 (R u32 Z1407 32) 60)⟩,⟨(R (R (R Z2478 u47 47) u64 64) u176 176),(R (R Z7826 u64 64) u128 128),(R (R (R Z2478 u47 47) u64 64) u176 176),(R (R (R Z2478 u47 47) u64 64) u176 176)⟩,(R Z4275 u106 106)⟩,⟨⟨(R u68 Z589 68),Z5792,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1789,Z7077,Z1789,Z1789⟩,(R Z2717 u124 124),(R (R Z5197 u87 87) u103 103)⟩,⟨⟨Z945,(R (R Z6166 u64 64) u128 128),Z945,Z945⟩,⟨Z2030,(R Z7290 u47 47),Z2030,Z2030⟩,(R u121 Z2930 121),(R Z5316 u103 103)⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z5534 u103 103),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1282,Z6654,Z1282,Z1282⟩,⟨Z2273,(R (R Z7672 u64 64) u128 128),Z2273,Z2273⟩,Z3560⟩,⟨⟨(R u1 Z392 1),(R (R Z5709 u103 103) u106 106),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1487,(R Z6967 u110 110),Z1487,Z1487⟩,(R u121 (R u117 Z2551 117) 121),Z4408⟩,⟨⟨(R u78 Z681 78),Z5828,(R u78 Z681 78),(R u78 Z681 78)⟩,⟨(R u4 Z1837 4),(R (R Z7151 u64 64) u128 128),(R u4 Z1837 4),(R u4 Z1837 4)⟩,(R u117 Z2744 117),(R Z5226 u87 87)⟩,⟨⟨(R u4 Z987 4),(R Z6278 u110 110),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z2076,(R (R Z7367 u31 31) u47 47),Z2076,Z2076⟩,(R u60 (R u57 Z3001 57) 60),(R Z5353 u106 106)⟩⟩,⟨⟨⟨(R u1 Z176 1),Z5555,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1333,(R Z6728 u47 47),Z1333,Z1333⟩,⟨Z2336,(R (R Z7717 u64 64) u128 128),Z2336,Z2336⟩,Z3727⟩,⟨⟨(R Z462 u14 14),(R Z5732 u103 103),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R (R (R u32 (R (R Z1630 u30 30) u31 31) 32) u64 64) u160 160),(R Z7004 u31 31),(R (R (R u32 (R (R Z1630 u30 30) u31 31) 32) u64 64) u160 160),(R (R (R u32 (R (R Z1630 u30 30) u31 31) 32) u64 64) u160 160)⟩,Z2623,(R Z4554 u106 106)⟩,⟨⟨(R u15 Z710 15),Z6006,(R u15 Z710 15),(R u15 Z710 15)⟩,⟨(R u53 Z1888 53),Z7196,(R u53 Z1888 53),(R u53 Z1888 53)⟩,(R u53 Z2817 53),(R (R Z5259 u87 87) u103 103)⟩,⟨⟨(R u53 Z1036 53),(R Z6362 u30 30),(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨(R u121 Z2128 121),(R Z7425 u31 31),(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u60 Z3072 60),Z5389⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21576 ok21576)
