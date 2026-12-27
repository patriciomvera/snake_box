import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1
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
private def s28716 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 8926216220) (lf 90117) (lf 90117)) (node (lf 6912598055) (lf 9297996778346138517550) (lf 6912598055) (lf 6912598055)) (node (lf 14564270277) (lf 124807187726396) (lf 14564270277) (lf 14564270277)) (node (lf 679987) (lf 882808893406216252) (lf 679987) (lf 679987))) (node (node (lf 1384601) (lf 1026938371845161046) (lf 1384601) (lf 1384601)) (node (lf 8781505959783715651726) (lf 9298185936127558189114) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 5839167571) (lf 5903633720499123699724) (lf 5839167571) (lf 5839167571)) (lf 141304358953199)) (node (node (lf 14027071633) (lf 1035941170838618140) (lf 14027071633) (lf 14027071633)) (node (lf 94905178124558541550600218) (lf 139652339056726) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 14564368537) (lf 6493947549655459119124) (lf 14564368537) (lf 14564368537)) (lf 3211559)) (node (node (lf 10404224881745549475850) (lf 963886879093735508) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 175926021685296) (lf 1022405086409916438) (lf 175926021685296) (lf 175926021685296)) (node (lf 7047274569) (lf 828759099197227040) (lf 7047274569) (lf 7047274569)) (lf 3440987))) (node (node (node (lf 1204359) (lf 1294469) (lf 1204359) (lf 1204359)) (node (lf 11342766245) (lf 8486529190285791756334) (lf 11342766245) (lf 11342766245)) (node (lf 1679437) (lf 1022431477239513148) (lf 1679437) (lf 1679437)) (node (lf 1024117) (lf 891816086621175868) (lf 1024117) (lf 1024117))) (node (node (lf 7453250302387237781643) (lf 15435874309) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 3959857203) (lf 125358016593996) (lf 3959857203) (lf 3959857203)) (node (lf 48933972369429) (lf 8560009903114404757516) (lf 48933972369429) (lf 48933972369429)) (lf 3326211)) (node (node (lf 7748434236364146507923) (lf 139646433181724) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4094124085) (lf 139654889193596) (lf 4094124085) (lf 4094124085)) (node (lf 1576329145188302926) (lf 6936768486617095995412) (lf 1576329145188302926) (lf 1576329145188302926)) (lf 3522869)) (node (node (lf 18143888187405) (lf 16912728188) (lf 18143888187405) (lf 18143888187405)) (node (lf 55531042086981) (lf 1022431474957811738) (lf 55531042086981) (lf 55531042086981)) (node (lf 1007727) (lf 846764697184600096) (lf 1007727) (lf 1007727)) (lf 3342697))) (node (node (node (lf 1351813) (lf 1026919680013271092) (lf 1351813) (lf 1351813)) (node (lf 3154468875) (lf 8412670159695316156468) (lf 3154468875) (lf 3154468875)) (node (lf 13758931085) (lf 1022435875822960708) (lf 13758931085) (lf 13758931085)) (node (lf 17114783975) (lf 140751984640088) (lf 17114783975) (lf 17114783975))) (node (node (lf 9961593089371192508422) (lf 112155286667292) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 101716973740197) (lf 13825163342) (lf 101716973740197) (lf 101716973740197)) (node (lf 1761367) (lf 7674692288364302270476) (lf 1761367) (lf 1761367)) (lf 3162383)) (node (node (lf 954862087250813060) (lf 1294380) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 33538661785629) (lf 1022431474018287628) (lf 33538661785629) (lf 33538661785629)) (node (lf 811043) (lf 6125039690877872898070) (lf 811043) (lf 811043)) (lf 3424579)) (node (node (lf 105014031999119) (lf 1144026463994478636) (lf 105014031999119) (lf 105014031999119)) (node (lf 98531217785703672605851654) (lf 124805307940896) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1859755) (lf 140749837746214) (lf 1859755) (lf 1859755)) (lf 3424633))) (node (node (node (lf 598033) (lf 13691297868) (lf 598033) (lf 598033)) (node (lf 34637770711055) (lf 9371864826031473524794) (lf 34637770711055) (lf 34637770711055)) (node (lf 1071971074416656526) (lf 140752723837016) (lf 1071971074416656526) (lf 1071971074416656526)) (lf 14020088513050675347516)) (node (node (lf 3288473615) (lf 927843783054671900) (lf 3288473615) (lf 3288473615)) (node (lf 9002857885867424645268) (lf 1144030862041104468) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 972895731106496662) (lf 7969741115451901263886) (lf 972895731106496662) (lf 972895731106496662)) (lf 3195163)) (node (node (lf 5972893717) (lf 102265185321018) (lf 5972893717) (lf 5972893717)) (node (lf 8523341871) (lf 124804099981326) (lf 8523341871) (lf 8523341871)) (node (lf 9003074083391570215076) (lf 1153009475872096282) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3457359)) (node (node (lf 12013854883) (lf 139646433181740) (lf 12013854883) (lf 12013854883)) (node (lf 1646665) (lf 1022431475763118118) (lf 1646665) (lf 1646665)) (node (lf 7449927759) (lf 846773493277622320) (lf 7449927759) (lf 7449927759)) (lf 3408255)))) (node (node (node (node (lf 548871) (lf 1105948) (lf 548871) (lf 548871)) (node (lf 783718705347707014) (lf 8412643134799017001006) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 15638143177) (lf 124807858815046) (lf 15638143177) (lf 15638143177)) (node (lf 2007267) (lf 140750106329148) (lf 2007267) (lf 2007267))) (node (node (lf 1138699) (lf 14362386518) (lf 1138699) (lf 1138699)) (node (lf 3288719405) (lf 139650460008506) (lf 3288719405) (lf 3288719405)) (node (lf 6107619411) (lf 828747003226963980) (lf 6107619411) (lf 6107619411)) (lf 1153061709118619886)) (node (node (lf 1543675923) (lf 963886874261880860) (lf 1543675923) (lf 1543675923)) (node (lf 105016045559979) (lf 15435874394) (lf 105016045559979) (lf 105016045559979)) (node (lf 12765696389844702937114) (lf 6493974571253223391252) (lf 12765696389844702937114) (lf 12765696389844702937114)) (lf 3391789)) (node (node (lf 837756402512576650) (lf 117658348109910) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 175925887369248) (lf 1022424877619511318) (lf 175925887369248) (lf 175925887369248)) (node (lf 13282128667113555558440) (lf 7674638256163890004000) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3162463))) (node (node (node (lf 1597579) (lf 113258757996588) (lf 1597579) (lf 1597579)) (node (lf 11879653541) (lf 126455514972206) (lf 11879653541) (lf 11879653541)) (node (lf 12249124497688531386436) (lf 124807186989116) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 8389566565) (lf 1153040264479834172) (lf 8389566565) (lf 8389566565))) (node (node (lf 42334217707533) (lf 17046741118) (lf 42334217707533) (lf 42334217707533)) (node (lf 12550840499) (lf 138552156323916) (lf 12550840499) (lf 12550840499)) (node (lf 12544308436063486623812) (lf 6936723446222775697420) (lf 12544308436063486623812) (lf 12544308436063486623812)) (lf 3547567)) (node (node (lf 46731190542357) (lf 1144039658134208540) (lf 46731190542357) (lf 46731190542357)) (node (lf 33539064504365) (lf 1022399588180606988) (lf 33539064504365) (lf 33539064504365)) (node (lf 1777825) (lf 855785094202769428) (lf 1777825) (lf 1777825)) (lf 3359035)) (node (node (lf 10478020867438799962132) (lf 963865983540641836) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 97926681115943860034904068) (lf 140752723329050) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 811051) (lf 140748226543648) (lf 811051) (lf 811051)) (lf 3539307))) (node (node (node (lf 319495) (lf 1144013269854748677) (lf 319495) (lf 319495)) (node (lf 11745452171) (lf 8486466143189543338036) (lf 11745452171) (lf 11745452171)) (node (lf 52232238784583) (lf 1022431477910601798) (lf 52232238784583) (lf 52232238784583)) (lf 206715971502168)) (node (node (lf 113811198713999) (lf 125351036813340) (lf 113811198713999) (lf 113811198713999)) (node (lf 103916265447573) (lf 9298185947122674466894) (lf 103916265447573) (lf 103916265447573)) (node (lf 48934106488855) (lf 1153024868095590412) (lf 48934106488855) (lf 48934106488855)) (lf 3326223)) (node (node (lf 118207768879251) (lf 95668115554350) (lf 118207768879251) (lf 118207768879251)) (node (lf 139100906021045) (lf 140752723214348) (lf 139100906021045) (lf 139100906021045)) (node (lf 1859747) (lf 140749837615126) (lf 1859747) (lf 1859747)) (lf 3260741)) (node (node (lf 855771900802154638) (lf 1144027563506122796) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 118211393167559) (lf 124806919127076) (lf 118211393167559) (lf 118211393167559)) (node (lf 8389501029) (lf 846777896827060272) (lf 8389501029) (lf 8389501029)) (lf 3539321))) (node (node (node (lf 79791760605869320014184452) (lf 954876376337989639) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 105015240155307) (lf 113262180548666) (lf 105015240155307) (lf 105015240155307)) (node (lf 1513254010252525640) (lf 639588119208902668) (lf 1513254010252525640) (lf 1513254010252525640)) (lf 17249050869)) (node (node (lf 5435957261) (lf 1135009369000722460) (lf 5435957261) (lf 5435957261)) (node (lf 170428463366166) (lf 9371972926716181774420) (lf 170428463366166) (lf 170428463366166)) (node (lf 1108003719927611542) (lf 7674638246268285353998) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3490077)) (node (node (lf 12416393367) (lf 927853684028194892) (lf 12416393367) (lf 12416393367)) (node (lf 8523341871) (lf 1022405086275698708) (lf 8523341871) (lf 8523341871)) (node (lf 13208364209916567371814) (lf 1153018271965249562) (lf 13208364209916567371814) (lf 13208364209916567371814)) (lf 3260753)) (node (node (lf 55528894341157) (lf 1144039658134208556) (lf 55528894341157) (lf 55528894341157)) (node (lf 7047028807) (lf 846773493613166640) (lf 7047028807) (lf 7047028807)) (node (lf 7449731119) (lf 7674701315354766327856) (lf 7449731119) (lf 7449731119)) (lf 3539327)))) (node (node (node (node (lf 548883) (lf 112160790323276) (lf 548883) (lf 548883)) (node (lf 1035923583015338118) (lf 116559910174766) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 6107537483) (lf 17181376611) (lf 6107537483) (lf 6107537483)) (node (lf 2023635) (lf 140750643200068) (lf 2023635) (lf 2023635))) (node (node (lf 5033287691) (lf 737285) (lf 5033287691) (lf 5033287691)) (node (lf 11215841098488869093392) (lf 9298086866831360507980) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 14430150867) (lf 1153006176397639692) (lf 14430150867) (lf 14430150867)) (lf 1148555360443678910)) (node (node (lf 10403094675) (lf 1144030862041055260) (lf 10403094675) (lf 10403094675)) (node (lf 105015911276699) (lf 1144052852273938522) (lf 105015911276699) (lf 105015911276699)) (node (lf 2072789) (lf 7674566191972782178324) (lf 2072789) (lf 2072789)) (lf 3408175)) (node (node (lf 102264984453258) (lf 125354929586266) (lf 102264984453258) (lf 102264984453258)) (node (lf 13356277955) (lf 124804636852246) (lf 13356277955) (lf 13356277955)) (node (lf 1049465172316979368) (lf 936849888300892192) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3342687))) (node (node (node (lf 7158066364012550996100) (lf 11677319173) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15637815465) (lf 9372080992216517935150) (lf 15637815465) (lf 15637815465)) (node (lf 114912724082829) (lf 140752723607612) (lf 114912724082829) (lf 114912724082829)) (node (lf 7852564533) (lf 8560262135479863541828) (lf 7852564533) (lf 7852564533))) (node (node (lf 81000834017446539126980612) (lf 113260301500444) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12550824083) (lf 116562057658446) (lf 12550824083) (lf 12550824083)) (node (lf 14564368581) (lf 7231916387398939181068) (lf 14564368581) (lf 14564368581)) (lf 3227913)) (node (node (lf 83418980840614172431630340) (lf 1144052852273938460) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 68723570860077) (lf 1022408384273760268) (lf 68723570860077) (lf 68723570860077)) (node (lf 17248755921) (lf 7674692292762348781588) (lf 17248755921) (lf 17248755921)) (lf 3506491)) (node (node (lf 88521357615247) (lf 98962086723628) (lf 88521357615247) (lf 88521357615247)) (node (lf 7822338331541218279556) (lf 124806919094304) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1958125) (lf 140749837729828) (lf 1958125) (lf 1958125)) (lf 3391859))) (node (node (node (lf 1368199) (lf 1026922978548154426) (lf 1368199) (lf 1368199)) (node (lf 59926403915789) (lf 1144013269855060020) (lf 59926403915789) (lf 59926403915789)) (node (lf 100949364644900102929465414) (lf 140752723689542) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 1040507)) (node (node (lf 113811198828687) (lf 927837185984806940) (lf 113811198828687) (lf 113811198828687)) (node (lf 134702591025301) (lf 139651802185806) (lf 134702591025301) (lf 134702591025301)) (node (lf 119311441748167) (lf 5903624714399380570126) (lf 119311441748167) (lf 119311441748167)) (lf 3277077)) (node (node (lf 7895918115861830975622) (lf 927840489888661556) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 16912982202) (lf 1022405085873045518) (lf 16912982202) (lf 16912982202)) (node (lf 107598678076771388835266596) (lf 1153024868766679062) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3227975)) (node (node (lf 1297054836503805968) (lf 1144030862041055276) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 127007486173379) (lf 124805576376356) (lf 127007486173379) (lf 127007486173379)) (node (lf 8389500973) (lf 101166881685552) (lf 8389500973) (lf 8389500973)) (lf 3391869))) (node (node (node (lf 1646727) (lf 13825531982) (lf 1646727) (lf 1646727)) (node (lf 105015240155279) (lf 9371900854828492554298) (lf 105015240155279) (lf 105015240155279)) (node (lf 1513254010252492816) (lf 828743704692031500) (lf 1513254010252492816) (lf 1513254010252492816)) (lf 16980484285)) (node (node (lf 9731956877) (lf 112156226453532) (lf 9731956877) (lf 9731956877)) (node (lf 12416614552) (lf 1026938369496268886) (lf 12416614552) (lf 12416614552)) (node (lf 5973385289) (lf 846754801579950094) (lf 5973385289) (lf 5973385289)) (lf 3244321)) (node (node (lf 14563877013) (lf 13691502668) (lf 14563877013) (lf 14563877013)) (node (lf 140200551768223) (lf 1022420479438716948) (lf 140200551768223) (lf 140200551768223)) (node (lf 128108608413863) (lf 140749837647898) (lf 128108608413863) (lf 128108608413863)) (lf 3490133)) (node (node (lf 125906229436579) (lf 17046683692) (lf 125906229436579) (lf 125906229436579)) (node (lf 5973352521) (lf 1022424879364341808) (lf 5973352521) (lf 5973352521)) (node (lf 17114718415) (lf 7969876242132420296752) (lf 17114718415) (lf 17114718415)) (lf 98964972404764)))) (node (node (node (node (lf 1204357) (lf 117658348478550) (lf 1204357) (lf 1204357)) (node (lf 7046766631) (lf 9298122879135705120814) (lf 7046766631) (lf 7046766631)) (node (lf 13758980235) (lf 882808887701962812) (lf 13758980235) (lf 13758980235)) (node (lf 1859763) (lf 1153025970828460092) (lf 1859763) (lf 1859763))) (node (node (lf 13624254603) (lf 138547391594586) (lf 13624254603) (lf 13624254603)) (node (lf 97318457376912) (lf 117661435084876) (lf 97318457376912) (lf 97318457376912)) (node (lf 14430134419) (lf 7010483400919983849484) (lf 14430134419) (lf 14430134419)) (lf 3195139)) (node (node (lf 12013723795) (lf 1135024762163740700) (lf 12013723795) (lf 12013723795)) (node (lf 9224227824150619963546) (lf 139653278580836) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 52232909938767) (lf 828752501322055700) (lf 52232909938767) (lf 52232909938767)) (lf 3375413)) (node (node (lf 33537319477275) (lf 1135032461027147876) (lf 33537319477275) (lf 33537319477275)) (node (lf 8338874188302428700867) (lf 846761398985261082) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 893027) (lf 7010609512704666730528) (lf 893027) (lf 893027)) (lf 3457381))) (node (node (node (lf 303109) (lf 927840488210939956) (lf 303109) (lf 303109)) (node (lf 3154485291) (lf 113261777895476) (lf 3154485291) (lf 3154485291)) (node (lf 15906513101) (lf 1022431477373730878) (lf 15906513101) (lf 15906513101)) (node (lf 16980549813) (lf 972886377472131142) (lf 16980549813) (lf 16980549813))) (node (node (lf 112159850864772) (lf 1294364) (lf 112159850864772) (lf 112159850864772)) (node (lf 33538661720085) (lf 117661569302606) (lf 33538661720085) (lf 33538661720085)) (node (lf 16443416773) (lf 855785093665898508) (lf 16443416773) (lf 16443416773)) (lf 3178765)) (node (node (lf 810731505810817156) (lf 117658348077100) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 8389107765) (lf 1022420478901846028) (lf 8389107765) (lf 8389107765)) (node (lf 140751985574048) (lf 1153024868632461332) (lf 140751985574048) (lf 140751985574048)) (lf 3408193)) (node (node (lf 105014166282383) (lf 918836583665713196) (lf 105014166282383) (lf 105014166282383)) (node (lf 8412670172896167501956) (lf 1022424878290599968) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 1958115) (lf 7010555472807673069606) (lf 1958115) (lf 1958115)) (lf 3539315))) (node (node (node (lf 139269) (lf 1135009369605242938) (lf 139269) (lf 139269)) (node (lf 1433647) (lf 918836584605384762) (lf 1433647) (lf 1433647)) (node (lf 131405666967695) (lf 140752723771472) (lf 131405666967695) (lf 131405666967695)) (lf 2089211)) (node (node (lf 7600842271574514024582) (lf 1026919677798285340) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 9002857885867424759972) (lf 117661971955796) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 135804250415255) (lf 6493974567954688507918) (lf 135804250415255) (lf 135804250415255)) (lf 3227927)) (node (node (lf 1677910037) (lf 1144013272002838580) (lf 1677910037) (lf 1677910037)) (node (lf 4228341807) (lf 1022420479036063758) (lf 4228341807) (lf 4228341807)) (node (lf 130307497435301) (lf 828750302701420570) (lf 130307497435301) (lf 130307497435301)) (lf 3440973)) (node (node (lf 1335331) (lf 1144031961552699436) (lf 1335331) (lf 1335331)) (node (lf 8486430125394151096454) (lf 846767996055027750) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16980484301) (lf 7231970450385677025328) (lf 16980484301) (lf 16980484301)) (lf 3506557))) (node (node (node (lf 1646725) (lf 14228168788) (lf 1646725) (lf 1646725)) (node (lf 131404458745999) (lf 9298122885732774887482) (lf 131404458745999) (lf 131404458745999)) (node (lf 14027448465) (lf 666609716973174796) (lf 14027448465) (lf 14027448465)) (lf 1720444884832075870)) (node (node (lf 10805715085) (lf 954876376337989660) (lf 10805715085) (lf 10805715085)) (node (lf 1531963) (lf 9371972927815693402198) (lf 1531963) (lf 1531963)) (node (lf 119311441764553) (lf 1153035863346249742) (lf 119311441764553) (lf 119311441764553)) (lf 3227941)) (node (node (lf 1269787) (lf 1026933975342153806) (lf 1269787) (lf 1269787)) (node (lf 4228358193) (lf 1022435872601735188) (lf 4228358193) (lf 4228358193)) (node (lf 9076870067985174806694) (lf 1153025968546758682) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3227993)) (node (node (lf 8412526037914533249156) (lf 7600896323561772761134) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 14027399367) (lf 140752723509296) (lf 14027399367) (lf 14027399367)) (node (lf 958547) (lf 1153040263674527792) (lf 958547) (lf 958547)) (lf 113258757996572))))) (node (node (node (node (node (lf 155653) (lf 125353251864604) (lf 155653) (lf 155653)) (node (lf 88859811084653856798556166) (lf 112161863598126) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 15638012101) (lf 103366442049596) (lf 15638012101) (lf 15638012101)) (node (lf 13651140117477859147826) (lf 936852088934760508) (lf 13651140117477859147826) (lf 13651140117477859147826))) (node (node (lf 1646745) (lf 1035945568885194759) (lf 1646745) (lf 1646745)) (node (lf 8781505959783715618958) (lf 9371972912422530613306) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 6107603027) (lf 6936651388628737638412) (lf 6107603027) (lf 6107603027)) (lf 141304358953151)) (node (node (lf 14027202705) (lf 13825064988) (lf 14027202705) (lf 14027202705)) (node (lf 94905178115550791936065562) (lf 1035953265466703962) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 977398781112287384) (lf 828747003763834900) (lf 977398781112287384) (lf 977398781112287384)) (lf 3227943)) (node (node (lf 10404368996933625331722) (lf 116558836482132) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 175926021685280) (lf 1022408384944848918) (lf 175926021685280) (lf 175926021685280)) (node (lf 7047274537) (lf 6936768493214165762080) (lf 7047274537) (lf 7047274537)) (lf 3473755))) (node (node (node (lf 1335431) (lf 1294343) (lf 1335431) (lf 1335431)) (node (lf 11879653543) (lf 125356003328046) (lf 11879653543) (lf 11879653543)) (node (lf 44535388921869) (lf 972880880249536572) (lf 44535388921869) (lf 44535388921869)) (node (lf 958565) (lf 1153030368875036732) (lf 958565) (lf 958565))) (node (node (lf 15944059559947) (lf 15436128358) (lf 15944059559947) (lf 15944059559947)) (node (lf 483379) (lf 9298185946023162839116) (lf 483379) (lf 483379)) (node (lf 46734814781461) (lf 1153009474932572172) (lf 46734814781461) (lf 46734814781461)) (lf 3416479)) (node (node (lf 1220629) (lf 1035953265466703900) (lf 1220629) (lf 1220629)) (node (lf 4094124077) (lf 138001326563388) (lf 4094124077) (lf 4094124077)) (node (lf 1576329145188270158) (lf 7010555462912068419604) (lf 1576329145188270158) (lf 1576329145188270158)) (lf 3408183)) (node (node (lf 33537319477269) (lf 17046945918) (lf 33537319477269) (lf 33537319477269)) (node (lf 97926090784102505085681668) (lf 1022435873004388378) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 909387) (lf 8560136014899087638560) (lf 909387) (lf 909387)) (lf 3359083))) (node (node (node (lf 1613957) (lf 1035926879268028468) (lf 1613957) (lf 1613957)) (node (lf 3959775267) (lf 116560312827956) (lf 3959775267) (lf 3959775267)) (node (lf 15906480269) (lf 124807723860036) (lf 15906480269) (lf 15906480269)) (node (lf 17114783959) (lf 1153049062452035672) (lf 17114783959) (lf 17114783959))) (node (node (lf 81605370723237347941498886) (lf 113254932512796) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 101716973740181) (lf 1135020364117262414) (lf 101716973740181) (lf 101716973740181)) (node (lf 48934106587159) (lf 7969840193544191967244) (lf 48934106587159) (lf 48934106587159)) (lf 3211535)) (node (node (lf 1237015) (lf 138549069316140) (lf 1237015) (lf 1237015)) (node (lf 68723570810925) (lf 1022435872064864268) (lf 68723570810925) (lf 68723570810925)) (node (lf 1876195) (lf 6936768487716607623190) (lf 1876195) (lf 1876195)) (lf 3178821)) (node (node (lf 720663361889681550) (lf 963883575726948396) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 98531217821732469624815622) (lf 1044959918857977888) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1663147) (lf 846767995719483430) (lf 1663147) (lf 1663147)) (lf 3449251))) (node (node (node (lf 335897) (lf 1135019264605519877) (lf 335897) (lf 335897)) (node (lf 91277957943850287122169894) (lf 7896134307331279798330) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1071971074416623758) (lf 127558583386206) (lf 1071971074416623758) (lf 1071971074416623758)) (lf 1711436586065756220)) (node (node (lf 5435957263) (lf 102260621656092) (lf 5435957263) (lf 5435957263)) (node (lf 4228177943) (lf 8486529211176512684116) (lf 4228177943) (lf 4228177943)) (node (lf 1108004270019068054) (lf 1153012773601722382) (lf 1108004270019068054) (lf 1108004270019068054)) (lf 3244315)) (node (node (lf 5972959257) (lf 1026922980225876026) (lf 5972959257) (lf 5972959257)) (node (lf 4228341807) (lf 1044959917650018318) (lf 4228341807) (lf 4228341807)) (node (lf 1892455) (lf 828759098794573850) (lf 1892455) (lf 1892455)) (lf 3178833)) (node (node (lf 8338730055520019054755) (lf 1035953265466703916) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 4899528773) (lf 1044959919260631078) (lf 4899528773) (lf 4899528773)) (node (lf 7449927727) (lf 8560136023695180660784) (lf 7449927727) (lf 7449927727)) (lf 3441023)))) (node (node (node (node (lf 155659) (lf 138547391594524) (lf 155659) (lf 155659)) (node (lf 8486285992611741450374) (lf 113261375242286) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 8560262142083443769540) (lf 124808529903696) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 2007251) (lf 936853188446388286) (lf 2007251) (lf 2007251))) (node (node (lf 1006739467) (lf 14362001415) (lf 1006739467) (lf 1006739467)) (node (lf 3288719401) (lf 9372080998813587701818) (lf 3288719401) (lf 3288719401)) (node (lf 5839151171) (lf 6936669403027247153164) (lf 5839151171) (lf 5839151171)) (lf 9445881521099734106302)) (node (node (lf 1812111379) (lf 116554273030172) (lf 1812111379) (lf 1812111379)) (node (lf 105016045559963) (lf 1135033558256894042) (lf 105016045559963) (lf 105016045559963)) (node (lf 12765696388194831515674) (lf 828750302298767380) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3440941)) (node (node (lf 86871821664394) (lf 1026938373388664918) (lf 86871821664394) (lf 86871821664394)) (node (lf 1597507) (lf 1022425977131155478) (lf 1597507) (lf 1597507)) (node (lf 128108541542600) (lf 1153018272367902752) (lf 128108541542600) (lf 128108541542600)) (lf 3244383))) (node (node (node (lf 1335443) (lf 1089580) (lf 1335443) (lf 1335443)) (node (lf 12416524453) (lf 9298194936729743179822) (lf 12416524453) (lf 12416524453)) (node (lf 12249124497688531386380) (lf 1044938474623098940) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 8389566549) (lf 140750105591868) (lf 8389566549) (lf 8389566549))) (node (node (lf 42334217805837) (lf 17046683655) (lf 42334217805837) (lf 42334217805837)) (node (lf 12148170915) (lf 139651667968076) (lf 12148170915) (lf 12148170915)) (node (lf 12544308436063486623764) (lf 828759097855049740) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 3383707)) (node (node (lf 46732801187861) (lf 15435874332) (lf 46732801187861) (lf 46732801187861)) (node (lf 33539064504349) (lf 1022401787203895308) (lf 33539064504349) (lf 33539064504349)) (node (lf 2105553) (lf 882806691967041556) (lf 2105553) (lf 2105553)) (lf 3391803)) (node (node (lf 10478020867438799962124) (lf 95663551791148) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 125907840311491) (lf 1022407286104293408) (lf 125907840311491) (lf 125907840311491)) (node (lf 1007659) (lf 1153049058693939232) (lf 1007659) (lf 1007659)) (lf 3285391))) (node (node (node (lf 581639) (lf 1144013269854748679) (lf 581639) (lf 581639)) (node (lf 12550758563) (lf 9298122882434240004148) (lf 12550758563) (lf 12550758563)) (node (lf 44535523106831) (lf 1022435875957178438) (lf 44535523106831) (lf 44535523106831)) (lf 25233883240)) (node (node (lf 96217938911371) (lf 360476) (lf 96217938911371) (lf 96217938911371)) (node (lf 134702859493557) (lf 126457662455886) (lf 134702859493557) (lf 134702859493557)) (node (lf 52232641470487) (lf 1153025967607234572) (lf 52232641470487) (lf 52232641470487)) (lf 3178773)) (node (node (lf 118208171548823) (lf 1026916383156109358) (lf 118208171548823) (lf 118208171548823)) (node (lf 12685099188) (lf 1022398488803180558) (lf 12685099188) (lf 12685099188)) (node (lf 1876069) (lf 7305757412386998288406) (lf 1876069) (lf 1876069)) (lf 3342661)) (node (node (lf 1318945) (lf 116554273030188) (lf 1318945) (lf 1318945)) (node (lf 127007486189767) (lf 846766896543399972) (lf 127007486189767) (lf 127007486189767)) (node (lf 7315693645) (lf 855785096081817648) (lf 7315693645) (lf 7315693645)) (lf 3187075))) (node (node (node (lf 1187975) (lf 963883575726948357) (lf 1187975) (lf 1187975)) (node (lf 97318524510351) (lf 9298086856935755857978) (lf 97318524510351) (lf 97318524510351)) (node (lf 12396576851988690042896) (lf 5682263784414951669772) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 17249050861)) (node (node (lf 3288604689) (lf 1144016568389681180) (lf 3288604689) (lf 3288604689)) (node (lf 1396149972701069334) (lf 126458065109076) (lf 1396149972701069334) (lf 1396149972701069334)) (node (lf 1777753) (lf 1153018271159943182) (lf 1777753) (lf 1777753)) (lf 3522845)) (node (node (lf 14563877015) (lf 954875281792467020) (lf 14563877015) (lf 14563877015)) (node (lf 105015911243935) (lf 1022408384810631188) (lf 105015911243935) (lf 105015911243935)) (node (lf 13208364209366475784230) (lf 846777895350665242) (lf 13208364209366475784230) (lf 13208364209366475784230)) (lf 3342673)) (node (node (lf 88253503491431971867082756) (lf 15435874348) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 5436416069) (lf 1022420481317765168) (lf 5436416069) (lf 5436416069)) (node (lf 17114718439) (lf 7969849220534656024624) (lf 17114718439) (lf 17114718439)) (lf 10604290076)))) (node (node (node (node (lf 548899) (lf 113260301951054) (lf 548899) (lf 548899)) (node (lf 1384489) (lf 9371900848231422787630) (lf 1384489) (lf 1384489)) (node (lf 6107553867) (lf 17181728952) (lf 6107553867) (lf 6107553867)) (node (lf 2023603) (lf 140751448506448) (lf 2023603) (lf 2023603))) (node (node (lf 9597722763) (lf 1089626) (lf 9597722763) (lf 9597722763)) (node (lf 97318457376912) (lf 116561923440716) (lf 97318457376912) (lf 97318457376912)) (node (lf 14295916739) (lf 6493974566855176880140) (lf 14295916739) (lf 14295916739)) (lf 17249067261)) (node (node (lf 12013707411) (lf 117653784674332) (lf 12013707411) (lf 12013707411)) (node (lf 105015911211163) (lf 126459138850916) (lf 105015911211163) (lf 105015911211163)) (node (lf 2072781) (lf 720657310548230164) (lf 2072781) (lf 2072781)) (lf 3457327)) (node (node (lf 837756402512576650) (lf 1294426) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 13624713411) (lf 1044959918186889238) (lf 13624713411) (lf 13624713411)) (node (lf 128108541313192) (lf 972878685319921696) (lf 128108541313192) (lf 128108541313192)) (lf 3514795))) (node (node (node (lf 1089541) (lf 11678031918) (lf 1089541) (lf 1089541)) (node (lf 15637881001) (lf 9297996781644673400884) (lf 15637881001) (lf 15637881001)) (node (lf 13758980237) (lf 140750105829436) (lf 13758980237) (lf 13758980237)) (node (lf 7852433461) (lf 140750642462788) (lf 7852433461) (lf 7852433461))) (node (node (lf 79174300680324) (lf 116558836432924) (lf 79174300680324) (lf 79174300680324)) (node (lf 837768498751226002) (lf 9371900865823608832078) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 14564368533) (lf 7674638245168773726220) (lf 14564368533) (lf 14564368533)) (lf 3260681)) (node (node (lf 83418980840616371656237060) (lf 95668115193900) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 68723570860061) (lf 1022413881831981068) (lf 68723570860061) (lf 68723570860061)) (node (lf 14564335777) (lf 7969840197942238478356) (lf 14564335777) (lf 14564335777)) (lf 3522875)) (node (node (lf 105014166282395) (lf 12080021548) (lf 105014166282395) (lf 105014166282395)) (node (lf 8412634141899923931268) (lf 846764697520144416) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1941731) (lf 1153024869706203172) (lf 1941731) (lf 1941731)) (lf 3424627))) (node (node (node (lf 1630343) (lf 12482723845) (lf 1630343) (lf 1630343)) (node (lf 90673421238059478307651620) (lf 126455917625396) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 100949364644899552838074382) (lf 1022435876628267088) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 1007707)) (node (node (lf 6420178585566483398790) (lf 954858784151683100) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 103915996881045) (lf 963886874530332756) (lf 103915996881045) (lf 103915996881045)) (node (lf 119311441748119) (lf 6124994650483552600078) (lf 119311441748119) (lf 119311441748119)) (lf 3326229)) (node (node (lf 963853893275631750) (lf 98966650437684) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 16912982196) (lf 1022408384407977998) (lf 16912982196) (lf 16912982196)) (node (lf 134705812644037) (lf 140747555454998) (lf 134705812644037) (lf 134705812644037)) (lf 3260743)) (node (node (lf 10805829785) (lf 117653784674348) (lf 10805829785) (lf 10805829785)) (node (lf 127008023044291) (lf 1044959919126413348) (lf 127008023044291) (lf 127008023044291)) (node (lf 7315497005) (lf 1044936280431722544) (lf 7315497005) (lf 7315497005)) (lf 3416479))) (node (node (node (lf 1187973) (lf 1135020364721520718) (lf 1187973) (lf 1187973)) (node (lf 131404458762415) (lf 963872580879171642) (lf 131404458762415) (lf 131404458762415)) (node (lf 1513254010118275088) (lf 6936642381429482881036) (lf 1513254010118275088) (lf 1513254010118275088)) (lf 9445872513900345131196)) (node (node (lf 10805715087) (lf 1026932871938015260) (lf 10805715087) (lf 10805715087)) (node (lf 101716906541208) (lf 14362034262) (lf 101716906541208) (lf 101716906541208)) (node (lf 5973385241) (lf 1153024868229808142) (lf 5973385241) (lf 5973385241)) (lf 3277089)) (node (node (lf 12416458905) (lf 1144026466142371916) (lf 12416458905) (lf 12416458905)) (node (lf 105015844126878) (lf 1022424877485293588) (lf 105015844126878) (lf 105015844126878)) (node (lf 135805189808295) (lf 7674692296060883664922) (lf 135805189808295) (lf 135805189808295)) (lf 3424599)) (node (node (lf 125906229469349) (lf 1144052852273938476) (lf 125906229469349) (lf 125906229469349)) (node (lf 7047094345) (lf 1022425978875985968) (lf 7047094345) (lf 7047094345)) (node (lf 17114718383) (lf 1153029268558086192) (lf 17114718383) (lf 17114718383)) (lf 98965106622492)))) (node (node (node (node (lf 1335429) (lf 10604290138) (lf 1335429) (lf 1335429)) (node (lf 3288670245) (lf 9371909855430677545006) (lf 3288670245) (lf 3288670245)) (node (lf 13893198019) (lf 1022424880169648188) (lf 13893198019) (lf 13893198019)) (node (lf 1728691) (lf 7969876248729490063420) (lf 1728691) (lf 1728691))) (node (node (lf 10403045515) (lf 1035953267547095140) (lf 10403045515) (lf 10403045515)) (node (lf 11879645328) (lf 9298122895628379537484) (lf 11879645328) (lf 11879645328)) (node (lf 963886882651390098) (lf 7674566187574735667212) (lf 963886882651390098) (lf 963886882651390098)) (lf 3227907)) (node (node (lf 14161207443) (lf 1144031961552699420) (lf 14161207443) (lf 14161207443)) (node (lf 9224218816401005428890) (lf 9372081021903331885156) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 69825364451415) (lf 6936714443421567451156) (lf 69825364451415) (lf 69825364451415)) (lf 3391797)) (node (node (lf 15944730714125) (lf 1144039660281905252) (lf 15944730714125) (lf 15944730714125)) (node (lf 1613893) (lf 1022420479841370138) (lf 1613893) (lf 1613893)) (node (lf 893003) (lf 7231970441589584003104) (lf 893003) (lf 893003)) (lf 3506533))) (node (node (node (lf 565253) (lf 954862085975212084) (lf 565253) (lf 565253)) (node (lf 3959791659) (lf 9371873829932193398836) (lf 3959791659) (lf 3959791659)) (node (lf 14027432077) (lf 140752723623998) (lf 14027432077) (lf 14027432077)) (node (lf 16443547861) (lf 140750776680518) (lf 16443547861) (lf 16443547861))) (node (node (lf 1171471) (lf 138549069316124) (lf 1171471) (lf 1171471)) (node (lf 11363716799950764785700) (lf 9298122896727891165262) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 14295802005) (lf 882806691430170636) (lf 14295802005) (lf 14295802005)) (lf 3195149)) (node (node (lf 954846693886673028) (lf 10603937836) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 4094009373) (lf 1022421578413490188) (lf 4094009373) (lf 4094009373)) (node (lf 827491) (lf 1153025968144105492) (lf 827491) (lf 827491)) (lf 3440961)) (node (node (lf 87421577519247) (lf 12482723884) (lf 87421577519247) (lf 87421577519247)) (node (lf 1630279) (lf 1022425977802244128) (lf 1630279) (lf 1630279)) (node (lf 1958091) (lf 1153018272770555942) (lf 1958091) (lf 1958091)) (lf 3252619))) (node (node (node (lf 204805) (lf 1144016568860000314) (lf 204805) (lf 204805)) (node (lf 34637904994343) (lf 8412634134196832010298) (lf 34637904994343) (lf 34637904994343)) (node (lf 1071971074416656582) (lf 124809066037336) (lf 1071971074416656582) (lf 1071971074416656582)) (lf 2056379)) (node (node (lf 1187857) (lf 12080021532) (lf 1187857) (lf 1187857)) (node (lf 9002857885867424759956) (lf 1026937269984641108) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 118211661586583) (lf 7231844330904412749838) (lf 118211661586583) (lf 118211661586583)) (lf 3277079)) (node (node (lf 2214797335) (lf 918836589168787514) (lf 2214797335) (lf 2214797335)) (node (lf 8523341883) (lf 1022424877082640398) (lf 8523341883) (lf 8523341883)) (node (lf 9003074085041039229124) (lf 6936696432321592819738) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3457357)) (node (node (lf 2617548835) (lf 126450683035692) (lf 2617548835) (lf 2617548835)) (node (lf 8486466154191170060422) (lf 1022420480646676518) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 138554371768524) (lf 7305757426680649449520) (lf 138554371768524) (lf 138554371768524)) (lf 3539325))) (node (node (node (lf 1253521) (lf 14228185172) (lf 1253521) (lf 1253521)) (node (lf 7010555477762724118670) (lf 1026922976333479994) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 14027432137) (lf 8559955859918876213260) (lf 14027432137) (lf 14027432137)) (lf 1720444884832075838)) (node (node (lf 11879456909) (lf 963883575726948380) (lf 11879456909) (lf 11879456909)) (node (lf 32439015923739) (lf 126458199326806) (lf 32439015923739) (lf 32439015923739)) (node (lf 14564384969) (lf 140747018584078) (lf 14564384969) (lf 14564384969)) (lf 3309861)) (node (node (lf 32437539397651) (lf 1035941174596911182) (lf 32437539397651) (lf 32437539397651)) (node (lf 4228358177) (lf 124804502634516) (lf 4228358177) (lf 4228358177)) (node (lf 1908841) (lf 140747823890458) (lf 1908841) (lf 1908841)) (lf 3277145)) (node (node (lf 1026919682161262724) (lf 7896044228741662457902) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 14564270279) (lf 140749300523056) (lf 14564270279) (lf 14564270279)) (node (lf 958515) (lf 140749300285488) (lf 958515) (lf 958515)) (lf 116553869918215))))) (node (node (node (node (node (lf 548869) (lf 125353386082332) (lf 548869) (lf 548869)) (node (lf 127005338443943) (lf 9298077843139431333934) (lf 127005338443943) (lf 127005338443943)) (node (lf 14564335817) (lf 104465953480766) (lf 14564335817) (lf 14564335817)) (node (lf 2023669) (lf 972880885953790012) (lf 2023669) (lf 2023669))) (node (node (lf 1646761) (lf 1035945571099918422) (lf 1646761) (lf 1646761)) (node (lf 8781505959233624260750) (lf 126456320278586) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 5704933443) (lf 5903651734897633214476) (lf 5704933443) (lf 5704933443)) (lf 141304358887615)) (node (node (lf 7674638256168252850316) (lf 1135020364117164060) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 94905178124557991190806554) (lf 15301640282) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 12765696389844703002698) (lf 6936669407425293664276) (lf 12765696389844703002698) (lf 12765696389844703002698)) (lf 3326247)) (node (node (lf 102815008776339) (lf 1026937273877037140) (lf 102815008776339) (lf 102815008776339)) (node (lf 1441185969645944864) (lf 124806919012374) (lf 1441185969645944864) (lf 1441185969645944864)) (node (lf 7047258185) (lf 7010555469509138186272) (lf 7047258185) (lf 7047258185)) (lf 3490139))) (node (node (node (lf 1204363) (lf 1294471) (lf 1204363) (lf 1204363)) (node (lf 12416524455) (lf 9298185929530488422446) (lf 12416524455) (lf 12416524455)) (node (lf 44535388872717) (lf 1022435875286089788) (lf 44535388872717) (lf 44535388872717)) (node (lf 958549) (lf 1153035866433257532) (lf 958549) (lf 958549))) (node (node (lf 42333143932939) (lf 16912523388) (lf 42333143932939) (lf 42333143932939)) (node (lf 417827) (lf 126457528238156) (lf 417827) (lf 417827)) (node (lf 48933972254741) (lf 828752500785184780) (lf 48933972254741) (lf 48933972254741)) (lf 3449251)) (node (node (lf 46732801122323) (lf 15301640220) (lf 46732801122323) (lf 46732801122323)) (node (lf 4094124061) (lf 1022395190134030348) (lf 4094124061) (lf 4094124061)) (node (lf 1777873) (lf 1153018271562596372) (lf 1777873) (lf 1777873)) (lf 3424567)) (node (node (lf 33537319477261) (lf 1144052854421438588) (lf 33537319477261) (lf 33537319477261)) (node (lf 97926681079912863791333380) (lf 124804905287706) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 909355) (lf 1153024869437767712) (lf 909355) (lf 909355)) (lf 3391851))) (node (node (node (lf 122887) (lf 12080685108) (lf 122887) (lf 122887)) (node (lf 3959775243) (lf 9298113875234985246772) (lf 3959775243) (lf 3959775243)) (node (lf 8707800064226900869260) (lf 1044959921273897028) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16577781975) (lf 140753058463838) (lf 16577781975) (lf 16577781975))) (node (node (lf 9961593105863934074886) (lf 116553870049308) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 103915996995733) (lf 8486529207877977800782) (lf 103915996995733) (lf 103915996995733)) (node (lf 52232775721031) (lf 846753702068322316) (lf 52232775721031) (lf 52232775721031)) (lf 3244303)) (node (node (lf 10256777027746147745798) (lf 139648580960300) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 68723570810909) (lf 124803965763596) (lf 68723570810909) (lf 68723570810909)) (node (lf 1892579) (lf 7010555464011580047382) (lf 1892579) (lf 1892579)) (lf 3195205)) (node (node (lf 855771900802187414) (lf 13825065004) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 98531217821735768226848774) (lf 140752723378208) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 9224444023323630321834) (lf 1153024869840420902) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 3473785))) (node (node (node (lf 598041) (lf 1135019264605519879) (lf 598041) (lf 598041)) (node (lf 91277957943850287122169870) (lf 927843783860142138) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1071970524325265550) (lf 17181728862) (lf 1071970524325265550) (lf 1071970524325265550)) (lf 1711436586065690684)) (node (node (lf 2214731789) (lf 1026922976333217820) (lf 2214731789) (lf 2214731789)) (node (lf 170428463464486) (lf 125358553464916) (lf 170428463464486) (lf 170428463464486)) (node (lf 9076770979996205891734) (lf 6936768483318561112078) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3277083)) (node (node (lf 10268893333) (lf 12483543098) (lf 10268893333) (lf 10268893333)) (node (lf 8523341883) (lf 140752723230734) (lf 8523341883) (lf 8523341883)) (node (lf 57731273252903) (lf 6936768489915630878746) (lf 57731273252903) (lf 57731273252903)) (lf 3211601)) (node (node (lf 1351717) (lf 15301640236) (lf 1351717) (lf 1351717)) (node (lf 5436416071) (lf 140752723427366) (lf 5436416071) (lf 5436416071)) (node (lf 8523735119) (lf 1153024870511509552) (lf 8523735119) (lf 8523735119)) (lf 3473791)))) (node (node (node (node (lf 548875) (lf 98966650789940) (lf 548875) (lf 548875)) (node (lf 1035920284480454790) (lf 9298086850338686091310) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 1663051) (lf 124809066774616) (lf 1663051) (lf 1663051)) (node (lf 2007219) (lf 972881985465417790) (lf 2007219) (lf 2007219))) (node (node (lf 1812045835) (lf 14362402902) (lf 1812045835) (lf 1812045835)) (node (lf 3288703017) (lf 7896134317226884448332) (lf 3288703017) (lf 3288703017)) (node (lf 6107586627) (lf 7674539165976971395084) (lf 6107586627) (lf 6107586627)) (lf 1153061709118619838)) (node (node (lf 1812127763) (lf 1035944469373550620) (lf 1812127763) (lf 1812127763)) (node (lf 103916399648923) (lf 16912449626) (lf 103916399648923) (lf 103916399648923)) (node (lf 104576584825607806998102042) (lf 6936696429023057936404) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 3457325)) (node (node (lf 102265185853586) (lf 14362591318) (lf 102265185853586) (lf 102265185853586)) (node (lf 4765294659) (lf 1022431474689376278) (lf 4765294659) (lf 4765294659)) (node (lf 128108541542568) (lf 846777895753318432) (lf 128108541542568) (lf 128108541542568)) (lf 3277151))) (node (node (node (lf 1597587) (lf 810743599364210734) (lf 1597587) (lf 1597587)) (node (lf 15637749925) (lf 138550143057966) (lf 15637749925) (lf 15637749925)) (node (lf 12249124496039062568972) (lf 1044959920737026108) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 8389566517) (lf 1153049060572987452) (lf 8389566517) (lf 8389566517))) (node (node (lf 80999653353768227677749252) (lf 17046757502) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12148170899) (lf 7896161339924160348238) (lf 12148170899) (lf 12148170899)) (node (lf 12544308434414017740820) (lf 6936768482219049484300) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 3178761)) (node (node (lf 83417800140907063963435012) (lf 16912449564) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 68723570860085) (lf 1022405085738827788) (lf 68723570860085) (lf 68723570860085)) (node (lf 1712289) (lf 140749837598740) (lf 1712289) (lf 1712289)) (lf 3440955)) (node (node (lf 10478020865789331144716) (lf 11677319212) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 125908377182403) (lf 1022408385615937568) (lf 125908377182403) (lf 125908377182403)) (node (lf 614443) (lf 6936768495413189017636) (lf 614443) (lf 614443)) (lf 3482023))) (node (node (node (lf 1171591) (lf 954865384510095418) (lf 1171591) (lf 1171591)) (node (lf 12550758539) (lf 9371909858729212428340) (lf 12550758539) (lf 12550758539)) (node (lf 52232238784527) (lf 124807858077766) (lf 52232238784527) (lf 52232238784527)) (lf 25233883224)) (node (node (lf 113810124955787) (lf 138546786959388) (lf 113810124955787) (lf 113810124955787)) (node (lf 101716973625493) (lf 9298194954321929224270) (lf 101716973625493) (lf 101716973625493)) (node (lf 52232641372183) (lf 140746884366348) (lf 52232641372183) (lf 52232641372183)) (lf 3195157)) (node (node (lf 118208171532435) (lf 11678236718) (lf 118208171532435) (lf 118208171532435)) (node (lf 138551150198964) (lf 1022399588314824718) (lf 138551150198964) (lf 138551150198964)) (node (lf 57731139018789) (lf 7969840199041750106134) (lf 57731139018789) (lf 57731139018789)) (lf 3162439)) (node (node (lf 2214830105) (lf 1026937269984591916) (lf 2214830105) (lf 2214830105)) (node (lf 127008023060679) (lf 1022420480512458788) (lf 127008023060679) (lf 127008023060679)) (node (lf 7315693613) (lf 936849889374634032) (lf 7315693613) (lf 7315693613)) (lf 3219847))) (node (node (node (lf 1253511) (lf 963883579015348302) (lf 1253511) (lf 1253511)) (node (lf 105015240155303) (lf 8412670162993851039802) (lf 105015240155303) (lf 105015240155303)) (node (lf 12396576851988690042896) (lf 5903624713299868942348) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 17249050813)) (node (node (lf 5436088337) (lf 954875276826345500) (lf 5436088337) (lf 5436088337)) (node (lf 101716906541208) (lf 138552693194836) (lf 101716906541208) (lf 101716906541208)) (node (lf 5973401685) (lf 846777894545358862) (lf 5973401685) (lf 5973401685)) (lf 3178785)) (node (node (lf 10805780629) (lf 963882481047224396) (lf 10805780629) (lf 10805780629)) (node (lf 140200551866543) (lf 124806918995988) (lf 140200551866543) (lf 140200551866543)) (node (lf 135805324288199) (lf 855785094605422618) (lf 135805324288199) (lf 135805324288199)) (lf 3375445)) (node (node (lf 88255274414891845003001860) (lf 1135033558256893996) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 5973286981) (lf 1130506872374657072) (lf 5973286981) (lf 5973286981)) (node (lf 16040911055) (lf 855780692532379696) (lf 16040911055) (lf 16040911055)) (lf 10604306460)))) (node (node (node (node (lf 77978150488493595035746308) (lf 113260301967438) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 2751782949) (lf 8412679163596036030510) (lf 2751782949) (lf 2751782949)) (node (lf 13893214411) (lf 17181376635) (lf 13893214411) (lf 13893214411)) (node (lf 2056419) (lf 140751985377368) (lf 2056419) (lf 2056419))) (node (node (lf 10403029131) (lf 737287) (lf 10403029131) (lf 10403029131)) (node (lf 11879694504) (lf 9371900864724097204300) (lf 11879694504) (lf 11879694504)) (node (lf 14295916691) (lf 828750301761896460) (lf 14295916691) (lf 14295916691)) (lf 17249059068)) (node (node (lf 14161191059) (lf 1026938369496236060) (lf 14161191059) (lf 14161191059)) (node (lf 9224227824150620029098) (lf 9371981942711529554020) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 16980287693) (lf 8560009907512451268628) (lf 16980287693) (lf 16980287693)) (lf 3260721)) (node (node (lf 18143888236565) (lf 1035953269224816740) (lf 18143888236565) (lf 18143888236565)) (node (lf 13624729795) (lf 1022405086678351898) (lf 13624729795) (lf 13624729795)) (node (lf 128108407095464) (lf 101165807943712) (lf 128108407095464) (lf 128108407095464)) (lf 3375461))) (node (node (node (lf 106501) (lf 11677319175) (lf 106501) (lf 106501)) (node (lf 8560118009301034123428) (lf 112162266251316) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 14027432133) (lf 140754334220348) (lf 14027432133) (lf 14027432133)) (node (lf 16980549861) (lf 1153049061109858372) (lf 16980549861) (lf 16980549861))) (node (node (lf 918813498284261508) (lf 117658348077084) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 1482805) (lf 8412679181188222074958) (lf 1482805) (lf 1482805)) (node (lf 134704738771141) (lf 1153018271025725452) (lf 134704738771141) (lf 134704738771141)) (lf 3293449)) (node (node (lf 99516071190675) (lf 98966650126380) (lf 99516071190675) (lf 99516071190675)) (node (lf 4094074925) (lf 124806918930444) (lf 4094074925) (lf 4094074925)) (node (lf 17248755873) (lf 846758100114833428) (lf 17248755873) (lf 17248755873)) (lf 3350935)) (node (node (lf 88521357582479) (lf 1135006070465789996) (lf 88521357582479) (lf 88521357582479)) (node (lf 8412670170696942895236) (lf 1022420480244023328) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1941707) (lf 828759099599880230) (lf 1941707) (lf 1941707)) (lf 3473779))) (node (node (node (lf 139271) (lf 12483338298) (lf 139271) (lf 139271)) (node (lf 90673421238059478307651596) (lf 139650057355316) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 114912858300559) (lf 124808529166416) (lf 114912858300559) (lf 114912858300559)) (lf 1007675)) (node (node (lf 7600770206283894702214) (lf 11677319196) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 134702859460773) (lf 8412679184486756958292) (lf 134702859460773) (lf 134702859460773)) (node (lf 135804250415303) (lf 1153003977508569102) (lf 135804250415303) (lf 135804250415303)) (lf 3162391)) (node (node (lf 963857191877664902) (lf 1035926880945750068) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 1564735) (lf 1022413881966198798) (lf 1564735) (lf 1564735)) (node (lf 134705812644005) (lf 1153049058022850582) (lf 134705812644005) (lf 134705812644005)) (lf 3342663)) (node (node (lf 10805829777) (lf 14362001452) (lf 10805829777) (lf 10805829777)) (node (lf 127008023109831) (lf 140752723410980) (lf 127008023109831) (lf 127008023109831)) (node (lf 16980484325) (lf 140749837828144) (lf 16980484325) (lf 16980484325)) (lf 3441021))) (node (node (node (lf 1253509) (lf 1135020364855738446) (lf 1253509) (lf 1253509)) (node (lf 131403519221903) (lf 8412679170193105797178) (lf 131403519221903) (lf 131403519221903)) (node (lf 14027448525) (lf 7010429357724455305228) (lf 14027448525) (lf 14027448525)) (lf 2089087)) (node (node (lf 11879456911) (lf 13690830876) (lf 11879456911) (lf 11879456911)) (node (lf 12416516248) (lf 1135024762163773526) (lf 12416516248) (lf 12416516248)) (node (lf 12691760790363645214744) (lf 1153025967741452302) (lf 12691760790363645214744) (lf 12691760790363645214744)) (lf 3326241)) (node (node (lf 14563942553) (lf 963883580558852174) (lf 14563942553) (lf 14563942553)) (node (lf 139650796044462) (lf 1022425976996937748) (lf 139650796044462) (lf 139650796044462)) (node (lf 9076870068535266394310) (lf 7969840201240773361690) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3178841)) (node (node (lf 810740302977712260) (lf 98967723868206) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 7047159881) (lf 1022431476434206768) (lf 7047159881) (lf 7047159881)) (node (lf 16040714415) (lf 1153030368069730352) (lf 16040714415) (lf 16040714415)) (lf 102263507337244)))) (node (node (node (node (lf 1597573) (lf 126454441484390) (lf 1597573) (lf 1597573)) (node (lf 7046766629) (lf 1026916379263713326) (lf 7046766629) (lf 7046766629)) (node (lf 13893197963) (lf 891816086956720188) (lf 13893197963) (lf 13893197963)) (node (lf 9224480056518695862450) (lf 1153029269363392572) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 11476885643) (lf 15301910628) (lf 11476885643) (lf 11476885643)) (node (lf 1466419) (lf 13690945612) (lf 1466419) (lf 1466419)) (node (lf 1744981) (lf 7969714092754625363980) (lf 1744981) (lf 1744981)) (lf 3260675)) (node (node (lf 12013756563) (lf 125351037190172) (lf 12013756563) (lf 12013756563)) (node (lf 9224227823600260169882) (lf 138553901154406) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 69825364451407) (lf 6936723450620822208532) (lf 69825364451407) (lf 69825364451407)) (lf 3424565)) (node (node (lf 33537051025429) (lf 15436333158) (lf 33537051025429) (lf 33537051025429)) (node (lf 55530505150531) (lf 1022424877887946778) (lf 55530505150531) (lf 55530505150531)) (node (lf 892971) (lf 7674692299359418548256) (lf 892971) (lf 892971)) (lf 3359079))) (node (node (node (lf 1155205) (lf 963869285229969460) (lf 1155205) (lf 1155205)) (node (lf 3154468899) (lf 7896161325630509187124) (lf 3154468899) (lf 3154468899)) (node (lf 130306155323533) (lf 1022425980218163268) (lf 130306155323533) (lf 130306155323533)) (node (lf 16443547829) (lf 140751447769168) (lf 16443547829) (lf 16443547829))) (node (node (lf 43433863553039) (lf 98959536521244) (lf 43433863553039) (lf 43433863553039)) (node (lf 11363716799950764785684) (lf 9371909873022863589454) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 16443416725) (lf 140749837533196) (lf 16443416725) (lf 16443416725)) (lf 3244301)) (node (node (lf 7822230218758660702340) (lf 125354929586220) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 8389107757) (lf 1022424876948422668) (lf 8389107757) (lf 8389107757)) (node (lf 843875) (lf 140747421237268) (lf 843875) (lf 843875)) (lf 3522881)) (node (node (lf 105014032031895) (lf 1135009369000722476) (lf 105014032031895) (lf 105014032031895)) (node (lf 56630687948871) (lf 1022431475360464928) (lf 56630687948871) (lf 56630687948871)) (node (lf 1958059) (lf 855785095410728998) (lf 1958059) (lf 1958059)) (lf 3375481))) (node (node (node (lf 204817) (lf 927853678659469317) (lf 204817) (lf 204817)) (node (lf 26941189316623) (lf 112162668904506) (lf 26941189316623) (lf 26941189316623)) (node (lf 936862535504150670) (lf 1044959922616074328) (lf 936862535504150670) (lf 936862535504150670)) (lf 2072701)) (node (node (lf 1140973581) (lf 1135006070465789980) (lf 1140973581) (lf 1140973581)) (node (lf 9002839869819446395028) (lf 14227816532) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 135804116066455) (lf 7674566188674247294990) (lf 135804116066455) (lf 135804116066455)) (lf 3326231)) (node (node (lf 5972893719) (lf 927843788423544890) (lf 5972893719) (lf 5972893719)) (node (lf 516143) (lf 1022431474152505358) (lf 516143) (lf 516143)) (node (lf 9003074085041039229092) (lf 7674566195271317061658) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3490125)) (node (node (lf 11208532131) (lf 737324) (lf 11208532131) (lf 11208532131)) (node (lf 8486466157489772093574) (lf 1022424878693253158) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1957999) (lf 7674692308155511570480) (lf 1957999) (lf 1957999)) (lf 3359103))) (node (node (node (lf 1384593) (lf 1135023663256404052) (lf 1384593) (lf 1384593)) (node (lf 8781505959783715651750) (lf 12482986042) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 941365585509941392) (lf 1153002877862707212) (lf 941365585509941392) (lf 941365585509941392)) (lf 1720444884831944766)) (node (node (lf 14026940557) (lf 113255738097692) (lf 14026940557) (lf 14026940557)) (node (lf 94905178124558541550665770) (lf 9298194958719975735382) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 14564384921) (lf 6493929535256949604372) (lf 14564384921) (lf 14564384921)) (lf 3326245)) (node (node (lf 50029725442067) (lf 13825720398) (lf 50029725442067) (lf 50029725442067)) (node (lf 4228259873) (lf 1044959918052671508) (lf 4228259873) (lf 4228259873)) (node (lf 7047274597) (lf 828752502127362080) (lf 7047274597) (lf 7047274597)) (lf 3359067)) (node (node (lf 1368103) (lf 8412553062806469427246) (lf 1368103) (lf 1368103)) (node (lf 15638012103) (lf 140754334122032) (lf 15638012103) (lf 15638012103)) (node (lf 811091) (lf 1153049059767681072) (lf 811091) (lf 811091)) (lf 116557292929052))))) (node (node (node (node (node (lf 90119) (lf 1089564) (lf 90119) (lf 90119)) (node (lf 127005338427555) (lf 7896134300734210031662) (lf 127005338427555) (lf 127005338427555)) (node (lf 15638077641) (lf 124807724597316) (lf 15638077641) (lf 15638077641)) (node (lf 2056437) (lf 103366441812028) (lf 2056437) (lf 2056437))) (node (node (lf 7379454317793767374980) (lf 14362001413) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 1450033) (lf 138550948364346) (lf 1450033) (lf 1450033)) (node (lf 5704933395) (lf 6493947545257412608012) (lf 5704933395) (lf 5704933395)) (lf 140204310388927)) (node (node (lf 1204243) (lf 1144027563506122780) (lf 1204243) (lf 1204243)) (node (lf 105016045559987) (lf 1135032458745249882) (lf 105016045559987) (lf 105016045559987)) (node (lf 12765696389844703002650) (lf 1153006176934510612) (lf 12765696389844703002650) (lf 12765696389844703002650)) (lf 3375405)) (node (node (lf 102815008776331) (lf 14228373588) (lf 102815008776331) (lf 102815008776331)) (node (lf 175926021586976) (lf 846759199962005526) (lf 175926021586976) (lf 175926021586976)) (node (lf 7047258153) (lf 7231916398394055458848) (lf 7047258153) (lf 7047258153)) (lf 3539291))) (node (node (node (lf 1335435) (lf 138549069389948) (lf 1335435) (lf 1335435)) (node (lf 15637749927) (lf 9371972905825460846638) (lf 15637749927) (lf 15637749927)) (node (lf 59928820162573) (lf 103360737558588) (lf 59928820162573) (lf 59928820162573)) (node (lf 958517) (lf 972880879913992252) (lf 958517) (lf 958517))) (node (node (lf 42334217674763) (lf 17046683653) (lf 42334217674763) (lf 42334217674763)) (node (lf 417811) (lf 9298194953222417596492) (lf 417811) (lf 417811)) (node (lf 64327403610133) (lf 7231862344203410636812) (lf 64327403610133) (lf 64327403610133)) (lf 3514795)) (node (node (lf 29139004497941) (lf 1135032458745249820) (lf 29139004497941) (lf 29139004497941)) (node (lf 8389107771) (lf 1022398488668962828) (lf 8389107771) (lf 8389107771)) (node (lf 2105561) (lf 846777894948012052) (lf 2105561) (lf 2105561)) (lf 3473719)) (node (node (lf 33537050976269) (lf 918829986595848236) (lf 33537050976269) (lf 33537050976269)) (node (lf 97926681115941660810297348) (lf 1044959918455324698) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 811083) (lf 1153025968949411872) (lf 811083) (lf 811083)) (lf 3457387))) (node (node (node (lf 188423) (lf 1135006071070359604) (lf 188423) (lf 188423)) (node (lf 12550791339) (lf 9371900851529957670964) (lf 12550791339) (lf 12550791339)) (node (lf 1695823) (lf 140752723673156) (lf 1695823) (lf 1695823)) (lf 139654554501334)) (node (node (lf 113810124972175) (lf 6040158236) (lf 113810124972175) (lf 113810124972175)) (node (lf 103916265447589) (lf 125358150811726) (lf 103916265447589) (lf 103916265447589)) (node (lf 52232775720983) (lf 8560136003903971360780) (lf 52232775720983) (lf 52232775720983)) (lf 3260687)) (node (node (lf 87421443301523) (lf 810743601041932334) (lf 87421443301523) (lf 87421443301523)) (node (lf 68723570745373) (lf 1044959917515800588) (lf 68723570745373) (lf 68723570745373)) (node (lf 1859779) (lf 1153018271696814102) (lf 1859779) (lf 1859779)) (lf 3227973)) (node (node (lf 855771900802187406) (lf 1135020364117164076) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 98531217821735768159698950) (lf 1022408385884373028) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1941613) (lf 1153025969352065062) (lf 1941613) (lf 1941613)) (lf 3506553))) (node (node (node (lf 598057) (lf 954876376337989637) (lf 598057) (lf 598057)) (node (lf 91277957943850287122137102) (lf 8412643141396086767674) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1712209) (lf 140753059471464) (lf 1712209) (lf 1712209)) (lf 14020088513050675347516)) (node (node (lf 3288473613) (lf 12482723868) (lf 3288473613) (lf 3288473613)) (node (lf 170428463464470) (lf 9298185950421209350228) (lf 170428463464470) (lf 170428463464470)) (node (lf 1108004270018969750) (lf 7010555459613533536270) (lf 1108004270018969750) (lf 1108004270018969750)) (lf 3473693)) (node (node (lf 10805780631) (lf 1135009371282964538) (lf 10805780631) (lf 10805780631)) (node (lf 69823216705583) (lf 1022401787740766228) (lf 69823216705583) (lf 69823216705583)) (node (lf 13208364209916567371846) (lf 7010555466210603302938) (lf 13208364209916567371846) (lf 13208364209916567371846)) (lf 3244369)) (node (node (lf 55528357437477) (lf 1135032458745249836) (lf 55528357437477) (lf 55528357437477)) (node (lf 5973286983) (lf 124806919225392) (lf 5973286983) (lf 5973286983)) (node (lf 8523735087) (lf 7305766433879904206896) (lf 8523735087) (lf 8523735087)) (lf 3506559)))) (node (node (node (node (lf 286739) (lf 102265185673274) (lf 286739) (lf 286739)) (node (lf 1035923583082487942) (lf 8412670156396781273134) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 5167996995) (lf 127558584041576) (lf 5167996995) (lf 5167996995)) (node (lf 2023651) (lf 140750240546878) (lf 2023651) (lf 2023651))) (node (node (lf 1812062219) (lf 1135024762768031830) (lf 1812062219) (lf 1812062219)) (node (lf 3288702993) (lf 113263388508236) (lf 3288702993) (lf 3288702993)) (node (lf 6107586579) (lf 7969687071156861091852) (lf 6107586579) (lf 6107586579)) (lf 1153061709118554302)) (node (node (lf 10134659219) (lf 14227767324) (lf 10134659219) (lf 10134659219)) (node (lf 103916399583387) (lf 17046683738) (lf 103916399583387) (lf 103916399583387)) (node (lf 1745101) (lf 7010483405318030360596) (lf 1745101) (lf 1745101)) (lf 3522861)) (node (node (lf 102265185853578) (lf 1135024764445753430) (lf 102265185853578) (lf 102265185853578)) (node (lf 97322144410151951708749891) (lf 1022435872735952918) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 1049465172316979368) (lf 855785095008075808) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3318163))) (node (node (node (lf 1597603) (lf 837765197128482862) (lf 1597603) (lf 1597603)) (node (lf 12416589993) (lf 139649654702126) (lf 12416589993) (lf 12416589993)) (node (lf 14027432139) (lf 140750105632828) (lf 14027432139) (lf 14027432139)) (node (lf 7852564565) (lf 140750239809598) (lf 7852564565) (lf 7852564565))) (node (node (lf 81000833945388945089052676) (lf 102265185058844) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 12550824099) (lf 8412670173988967317582) (lf 12550824099) (lf 12550824099)) (node (lf 14295916741) (lf 7010555458514021908492) (lf 14295916741) (lf 14295916741)) (lf 3211529)) (node (node (lf 83418980732527781374738436) (lf 17046683676) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 33539064438813) (lf 1022407284762116108) (lf 33539064438813) (lf 33539064438813)) (node (lf 2105505) (lf 7010609506107596963860) (lf 2105505) (lf 2105505)) (lf 3473723)) (node (node (lf 88521357615255) (lf 837768490630152236) (lf 88521357615255) (lf 88521357615255)) (node (lf 125908377247941) (lf 1022413883174158368) (lf 125908377247941) (lf 125908377247941)) (node (lf 109412288176133264657432618) (lf 846777896021753892) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3359091))) (node (node (node (lf 1237127) (lf 963872583764852794) (lf 1237127) (lf 1237127)) (node (lf 26941055082509) (lf 12080332852) (lf 26941055082509) (lf 26941055082509)) (node (lf 52232104501263) (lf 1044959921408114758) (lf 52232104501263) (lf 52232104501263)) (lf 1024123)) (node (node (lf 113811198697611) (lf 139646432804892) (lf 113811198697611) (lf 113811198697611)) (node (lf 134702591025317) (lf 138552290541646) (lf 134702591025317) (lf 134702591025317)) (node (lf 12617996333166656897094) (lf 1153049057351761932) (lf 12617996333166656897094) (lf 12617996333166656897094)) (lf 3227925)) (node (node (lf 711652314142883974) (lf 1135002774213197870) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 138551150198964) (lf 1022401787338113038) (lf 138551150198964) (lf 138551150198964)) (node (lf 107598678076773038304280644) (lf 846759199626461206) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3211591)) (node (node (lf 2214830097) (lf 14227767340) (lf 2214830097) (lf 2214830097)) (node (lf 118211393151171) (lf 1022424878559035428) (lf 118211393151171) (lf 118211393151171)) (node (lf 8389501005) (lf 972878686393663536) (lf 8389501005) (lf 8389501005)) (lf 3375485))) (node (node (node (lf 1384583) (lf 13825515598) (lf 1384583) (lf 1384583)) (node (lf 97318524477583) (lf 116560715481146) (lf 97318524477583) (lf 97318524477583)) (node (lf 1513254010252525584) (lf 6493920523659648335884) (lf 1513254010252525584) (lf 1513254010252525584)) (lf 16980549821)) (node (node (lf 5436219409) (lf 963882476215304220) (lf 5436219409) (lf 5436219409)) (node (lf 12416614568) (lf 139652204838996) (lf 12416614568) (lf 12416614568)) (node (lf 5973401625) (lf 140749837549582) (lf 5973401625) (lf 5973401625)) (lf 3211553)) (node (node (lf 12416393365) (lf 112160789971020) (lf 12416393365) (lf 12416393365)) (node (lf 140200551866527) (lf 846758100450377748) (lf 140200551866527) (lf 140200551866527)) (node (lf 135805324288167) (lf 891813891624452122) (lf 135805324288167) (lf 135805324288167)) (lf 3424597)) (node (node (lf 99517145063587) (lf 16912449580) (lf 99517145063587) (lf 99517145063587)) (node (lf 7047028805) (lf 1022421580829409328) (lf 7047028805) (lf 7047028805)) (node (lf 16040911023) (lf 1153025970023153712) (lf 16040911023) (lf 16040911023)) (lf 2953019399)))) (node (node (node (node (lf 1138821) (lf 117658348462166) (lf 1138821) (lf 1138821)) (node (lf 3288670247) (lf 117659421818926) (lf 3288670247) (lf 3288670247)) (node (lf 13758980291) (lf 855787289937690684) (lf 13758980291) (lf 13758980291)) (node (lf 1859795) (lf 17181376606) (lf 1859795) (lf 1859795))) (node (node (lf 11476770955) (lf 1106010) (lf 11476770955) (lf 11476770955)) (node (lf 11879694480) (lf 963882476483821644) (lf 11879694480) (lf 11879694480)) (node (lf 14430134467) (lf 6936696424625011425292) (lf 14430134467) (lf 14430134467)) (lf 3162371)) (node (node (lf 10403111059) (lf 14362001436) (lf 10403111059) (lf 10403111059)) (node (lf 9224227824150620029082) (lf 138553766936676) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 16913170636) (lf 1153009475469443092) (lf 16913170636) (lf 16913170636)) (lf 3309873)) (node (node (lf 18143888236557) (lf 15302115428) (lf 18143888236557) (lf 18143888236557)) (node (lf 14161600707) (lf 124806919045146) (lf 14161600707) (lf 14161600707)) (node (lf 909421) (lf 140749837697056) (lf 909421) (lf 909421)) (lf 3424613))) (node (node (node (lf 172037) (lf 11678048302) (lf 172037) (lf 172037)) (node (lf 1400875) (lf 9371864822732938641460) (lf 1400875) (lf 1400875)) (node (lf 114912724033677) (lf 1022424880303865918) (lf 114912724033677) (lf 114912724033677)) (node (lf 16980549845) (lf 1153035867104346182) (lf 16980549845) (lf 16980549845))) (node (node (lf 112159649513604) (lf 125354929586204) (lf 112159649513604) (lf 112159649513604)) (node (lf 33538661834773) (lf 8486466157483194499150) (lf 33538661834773) (lf 33538661834773)) (node (lf 119311307415701) (lf 846777894411141132) (lf 119311307415701) (lf 119311307415701)) (lf 3326217)) (node (node (lf 117110136283283) (lf 112160789856300) (lf 117110136283283) (lf 117110136283283)) (node (lf 4094074909) (lf 846753702403866636) (lf 4094074909) (lf 4094074909)) (node (lf 17248690337) (lf 8560136008302017871892) (lf 17248690337) (lf 17248690337)) (lf 3375425)) (node (node (lf 105014166282391) (lf 1144013269854748716) (lf 105014166282391) (lf 105014166282391)) (node (lf 8412670172895966150788) (lf 1022421579755667488) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1941675) (lf 6936768496512700645414) (lf 1941675) (lf 1941675)) (lf 3506547))) (node (node (node (lf 204807) (lf 12482723847) (lf 204807) (lf 204807)) (node (lf 90673421238057828838834188) (lf 9372080995515052818484) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 114912858267791) (lf 1044959922079203408) (lf 114912858267791) (lf 114912858267791)) (lf 2072827)) (node (node (lf 7600842263877932630150) (lf 837768490630152220) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 6936804533563976614036) (lf 8486466160781729382484) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 119311441649815) (lf 6051252710184853962766) (lf 119311441649815) (lf 119311441649815)) (lf 3211543)) (node (node (lf 1253401) (lf 12080889908) (lf 1253401) (lf 1253401)) (node (lf 516155) (lf 846754801915494414) (lf 516155) (lf 516155)) (node (lf 128108474179749) (lf 6493974574551758274586) (lf 128108474179749) (lf 128108474179749)) (lf 3375437)) (node (node (lf 88521290481808) (lf 1135024762163740716) (lf 88521290481808) (lf 88521290481808)) (node (lf 7896134315035445444742) (lf 124806919143462) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 15906676941) (lf 7010609521500759752752) (lf 15906676941) (lf 15906676941)) (lf 3473789))) (node (node (node (lf 1384581) (lf 1026937272199315540) (lf 1384581) (lf 1384581)) (node (lf 105015105904783) (lf 117660227125306) (lf 105015105904783) (lf 105015105904783)) (node (lf 14027448521) (lf 7674512144379207122956) (lf 14027448521) (lf 14027448521)) (lf 69826438225983)) (node (node (lf 14026940559) (lf 1144026463994478620) (lf 14026940559) (lf 14026940559)) (node (lf 101716906541208) (lf 125358687682646) (lf 101716906541208) (lf 101716906541208)) (node (lf 14564384981) (lf 1153030365788028942) (lf 14564384981) (lf 14564384981)) (lf 3195173)) (node (node (lf 14564139161) (lf 113260301598798) (lf 14564139161) (lf 14564139161)) (node (lf 139650796044446) (lf 1022431474555158548) (lf 139650796044446) (lf 139650796044446)) (node (lf 9076870068535266394278) (lf 1153024869035114522) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3211609)) (node (node (lf 1026913085091496068) (lf 9297969756748374245422) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 13490512069) (lf 140749300326448) (lf 13490512069) (lf 13490512069)) (node (lf 958563) (lf 1153035865627951152) (lf 958563) (lf 958563)) (lf 112159246352412)))) (node (node (node (node (lf 1138823) (lf 1294341) (lf 1138823) (lf 1138823)) (node (lf 7046832169) (lf 11677679662) (lf 7046832169) (lf 7046832169)) (node (lf 927853687049044106) (lf 936852083230507068) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 2007157) (lf 7969885255928744820796) (lf 2007157) (lf 2007157))) (node (node (lf 13624369291) (lf 1135032459349426276) (lf 13624369291) (lf 13624369291)) (node (lf 434227) (lf 8486529206778466173004) (lf 434227) (lf 434227)) (node (lf 48933972369477) (lf 720652912501719052) (lf 48933972369477) (lf 48933972369477)) (lf 3293443)) (node (node (lf 14161240211) (lf 737308) (lf 14161240211) (lf 14161240211)) (node (lf 1548349) (lf 139653412798566) (lf 1548349) (lf 1548349)) (node (lf 69825364418639) (lf 828759098391920660) (lf 69825364418639) (lf 69825364418639)) (lf 3473717)) (node (node (lf 33537051025421) (lf 1135033560538775654) (lf 33537051025421) (lf 33537051025421)) (node (lf 46734412161093) (lf 1022425977399590938) (lf 46734412161093) (lf 46734412161093)) (node (lf 909411) (lf 7969840204539308245024) (lf 909411) (lf 909411)) (lf 3457383))) (node (node (node (lf 1220741) (lf 98964972716084) (lf 1220741) (lf 1220741)) (node (lf 3959808043) (lf 954862083089530932) (lf 3959808043) (lf 3959808043)) (node (lf 15906480325) (lf 1022431477776384068) (lf 15906480325) (lf 15906480325)) (node (lf 16443416757) (lf 1153049061915164752) (lf 16443416757) (lf 16443416757))) (node (node (lf 9961448974183116652550) (lf 102258474057756) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 93091568025196665124454420) (lf 1026933971449757774) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 9002984002601856041108) (lf 7010609501709550452748) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3260685)) (node (node (lf 954862087049461892) (lf 126454441230380) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 8389107741) (lf 1022425976460066828) (lf 8389107741) (lf 8389107741)) (node (lf 811075) (lf 5903651740395191353366) (lf 811075) (lf 811075)) (lf 3547567)) (node (node (lf 105014032031887) (lf 13690830892) (lf 105014032031887) (lf 105014032031887)) (node (lf 98530627489893313900199942) (lf 1022435873407041568) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1859787) (lf 1044936279760633894) (lf 1859787) (lf 1859787)) (lf 3408249))) (node (node (node (lf 335889) (lf 927853678659469319) (lf 335889) (lf 335889)) (node (lf 34637904994319) (lf 9298077849736501100602) (lf 34637904994319) (lf 34637904994319)) (node (lf 8781587041621250719886) (lf 140751984681048) (lf 8781587041621250719886) (lf 8781587041621250719886)) (lf 1711436586065756268)) (node (node (lf 2214731791) (lf 1144013269854748700) (lf 2214731791) (lf 2214731791)) (node (lf 9002857884217955877012) (lf 1135023662652145748) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1108004270019068102) (lf 6494001589552452780046) (lf 1108004270019068102) (lf 1108004270019068102)) (lf 3162395)) (node (node (lf 2214797333) (lf 963872585442574394) (lf 2214797333) (lf 2214797333)) (node (lf 1040447) (lf 1022435872199081998) (lf 1040447) (lf 1040447)) (node (lf 9003056068993060733092) (lf 7969714100451206758426) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3539277)) (node (node (lf 11476983971) (lf 138546787336236) (lf 11476983971) (lf 11476983971)) (node (lf 8486466157489704943750) (lf 1022425978204897318) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 8523735143) (lf 7969840213335401267248) (lf 8523735143) (lf 8523735143)) (lf 3383707))) (node (node (node (lf 1646737) (lf 1144030862511161428) (lf 1646737) (lf 1646737)) (node (lf 8781442908838841073806) (lf 125356808634426) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1728595) (lf 5682272791614206427148) (lf 1728595) (lf 1728595)) (lf 14093884496544365527102)) (node (node (lf 11879587985) (lf 1026933971449659420) (lf 11879587985) (lf 11879587985)) (node (lf 94905178124558541550665754) (lf 138552827412566) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 14564368585) (lf 5903651739295679725588) (lf 14564368585) (lf 14564368585)) (lf 3162407)) (node (node (lf 50031738724379) (lf 1135020366399242318) (lf 50031738724379) (lf 50031738724379)) (node (lf 4094042145) (lf 140752723279892) (lf 4094042145) (lf 4094042145)) (node (lf 57731273498665) (lf 6936723457217891975200) (lf 57731273498665) (lf 57731273498665)) (lf 3391835)) (node (node (lf 3154452519) (lf 102266258800686) (lf 3154452519) (lf 3154452519)) (node (lf 14027399365) (lf 103366441852988) (lf 14027399365) (lf 14027399365)) (node (lf 811059) (lf 855787295641944124) (lf 811059) (lf 811059)) (lf 117656804573212))))))
set_option maxRecDepth 524288 in
private def p28716 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x33d412e8dc69eef35a40cb8cb49eeb34b40ca8d709ee7124425f4f7182ee0bb27b7c41508c13db600f802103153dae72587949ed314f42f18f689ecf0d9c7b34f69840215a27b3c5e70fbb193c3ee4f658c521724330c64f0cc11c963e1872505cd1c363d6870c9ec7104c7284f6183362e527afcd571a12066c6494e4d9c9a0e0a7aec2011b793d6e11f8efa8cc7193c3314f4584023d12730c23f1cc13d6668b819b19453d5e68b8ca303363582755c4890a36141a3eec6611d561f723b0c7ad0ec13d5628d86789ea7322c64b819b1ab5322e0ca81a119153d463ed8f4f8d520e027a6c64f1db619827a5c4d10c393d2611d83231df53d1e38c82ba9e8b0a7c172472f8e261cba385c70b0c052f8e10a8be29e6b3cd40344f4384d609c418e47999cee1cda360c7ad0f31030602287cb0d8203027a0c04501813cfe2ef85668d631eec35880688deb1dac0e887350de93cf62388f179e2e01a278ec0691e3a07aa3cbc7970f861f52136c26d04153cee3ba86d58f961b5279cc79f0f053c8e0b98f228f631f4c3d886029e1f074478786d89e6f1ddc366c7cd0d993cd679386ae9e6704240a24ea382d6053a35dcea30d753cc617387e31e5f1f0c39249b5866e0cec4da47b38f861ecc301471b8fa61c6a796c6c50ef31eec3bc4f2b8dda3ca63e586c09e1f1eec3784ac395863c3c57a4ac38a36147c5614f278f9a1aea792c1751e4703fc0434f218202021a78fc6bb0f9a1b5a78ec6f70d5d3c6e39587228d6701a4359877a9e2f3c5c3584f198ef23c5e3dd87669e2b013414246f98f761be2789c0f7010d3c467268380831f05dc043418d831e00940c64f0f8a3a2aea786ce510c56166c32f4f0b8ba20cf43324f0985620abc20b4ed58cb217cc76a47338e661cfc3c34f078cb219042f5868a8cfb19541b2867c8ee71f0c3b94f058206021a73dc65502fe39ea781c73f0e653c06393879f8f5a1e7a75ac65506ca3ad277fc28904c91f763ee8ec49dfb39dc3e74efb8caa0d5c75a4ebb8cb619cc30683149cdf14f475d4495892a39ba77cc0ab074210b277bc403010d1b7e3e586de9deb1bcc779c6b300d13b9e27b8ee69de3196c1b6868e9ddf15c42c84eb78d5619e23d3c7a70b5d1f4632186888eff193c33e46a38d461f42355c6530fba1f8435586a30f9e1dfc75b859b0cc93bb612385c49dd7196c123836d0be61a44309831c9dd303442304ee78922138a772c65b048e0db42f983150c261a423bec7df0ef939be3298e6e9dc7168c33c467f8ca219fa770c64f0ba20cf41448665070a139e3e887d30e71125632787dd0fc21aac35187cf0efe1424283859b0bf2197a249c493092a00c214bc65b06de1a4214ac29700fa0a52270c4e70c22138233dc5e70ca20da433d4edf883a106c0184edd8ca2197c76dcebd1db319442ef867a8ad714f42b54ed78a8a17b41ea86450af13b561b6868a9da7089c110855c8f4b15142a4820a8f471aac3d185ae8f0b16bc13187a50fa61c42353c6a70f093b462e78ecf8a3a1944766865f0f9e1aac3ee8d1a9d9b147420985e50ca217e433c8e750a0910663e9877e882f106420b80309ceb39d43bf4ecb805a062a764c5470a9200c2763c51f0cf11d6e3d6875a9d8b194433d4ec38a8618d42ea855c9d8319441af867a9a77369c69d81a119953afe068824706d60a0275eceab0fb93aee1de856a9d7316bc3c187ad0f4d3ade32985050bf2198a75ac2a305f93ace2dc85b11d6519e632886789d6718d42ae4eb18a0a10ac757c77d0fbe1d5a756c77d1d571f7c3e747138f5a1c4a754c2090bde0832359c7ab0d653a9e1c883d885c3010411081dd03f10b5e16b860d05c13a963668ea38f9a1bba750c1150226187274fc2a906293a76309861b09bd3a6e01f816f010d3a6631e82da9d2f07740fb4e9585b60b5c31e822d0b213a4e16d863f0aa60ed2748c053072a10541eb4e8f97760f945de4e8d82ee1024745c051044a021a744c11102710dce1b985f306ed3a1e0b981d6879b014c1fe808687970f2c1e68a629d0b151432c86410c393a0e08882cd027106261858188816700f405946f78f9a1bda73fc0511cfd3a06110805103ba083273fc20d0036021a73ec0510446083a000c00d000e000403483bf0d5a1d363e5874c9cf70c0c300850a868307a41a082568e53195c2ea86350ce5199e73d86670f9e1aac39487af05fa16a43014e7b8b32167430182fd0e171ecc3e1872c8d4b043c09f4257874218bc055853b0aa21e5c352870b0eb2095c2d6842c9cf317d42324e778fbe1ca273ac6a30fc139ce1e780309ce302ac6654e6f8cf2168c28442578ba6095a72fc53b0c62173472f4e6d85520b7a735c1c504e2070a2adc5430ab539a636c87bb0d89346e32885e50cf11cf60958d1a8d531aa439e43ab875600c21d7c543075e1582733c62d0ba20d0c3304e658ca219f272ec2ff0bf63972731c7e10e571f4c39542578156095a730c2a105f9397e0f485509cbb0c042ce86609cb7100c2c94e598ca21df43bf86ab0d461f3c3f0865f0b2e19e272bc6c10f961d8a178c5af0fc21f4c3d242ef85e202041774e558c42173c3304e538c4e1932728c65309061412727c2890bce0d841c0867b1c9b1cdc725c7df0fb9392619d80ab192d391e19d80ab0355163603d80810535162e2c580850b19) (ReplayFast.packedGroup 6 0x40ee1d08550a0730aa47bf8e9ea06f1a8c33050358cbe3af473250339efe0c6a805c68d0d1e184c8054fe988ea10542f68fe8a06318f42ad502f812600c2816c5e714513f2e3168fcaa05719142bc50298b9e3eb2813c165029d40961008262a04717444df4f019e020b92810c53d0f653a4e2f48e92a03f093418c501d88261044547501b8f22193280cc6b50f9d405e35886c4a02b12242418ad8a0270a8c17f501182d60552807c7210c054036112820ea01716f418a500980fe0eca803c289070140160b982f4a0070cfc332500185520b6a7ffc30b03193ff60b3814e9ff7166c32f4ff986463fde11d83009feb1e443964f1785521872236cf1708d93fce3f086a30cbd3fc62e486290cbd3fbe125824d09253fb624187cc9fd71ba40d54fe987aa116a7f3c6410bd61a227f2c179063939663108e589dc7174419e86609cb33964282859b0b46197c75e86788f9b18ac3e68e590a0a1f847714fe38e7e1d9a7f0ce4b1dc614127efc57b09d619227eecebd0cc13f6e1c883d69fb33bf417f4f338c4612242768f329faf1ecc3c085049fab089c2ca4fd3844e08227e8c16f05d93f3e2528d3c9f9b10642824fcb868a19827e4c3a30e9601a27e3c7690f793f1612382849f4f17547d34f3387423cca7e1c09b01a53f0635187be9f7f045c0b4814e9f7b11e429c4fbb9e1a00b41ec458f8466163a7dcc6231f6f15f432547738c9a1e443c044cf899e1dcc3c04fb582de04e27d9c2470629036604d80d89f6315f4785c5cb1e153cce7998e509f5f1f8420c8e509f5b3ab433047cd88321a8c3e64fab8d321b0a7d4c6d50d413e9e31a855a9f4b026c06a4fa388ea105422d4fa18be61f427cfc5f30d1d3e762a78f9b89521dc43cd4f998b9e197a7cbc6211f2b173c7c68ead0cbd3e4e3b087829f2317643394f8f8be21f427c6c4891f1710442824f438a2a0ed279fc4130a093cce254876f0f013c8e08b814e9e1b138426f8499029d3c2e1d0854e9d6308c42c94eab8be21a22749c2390f4111762dd845c9d070e441ed4e7b8962140a730c6970d41397627686489ca310447284e4f8ca63ac2645c0431d251f7e32786668fa7104473d47cd8c9e3c323e5c64f1cb91f0e3288e4e84af174c12b47c18a3a346a3ddc65b1e851ee60d18c8a8f6f195473047b5808e3cca3d7c53d1e7d09b6028826c8f5b08bc79147ab8ca23aaa3d4c64f1e151e9e0b482ec8f3b05bc7414189812a06223c9c0fb05350c0632a83008a9f14ec2a7412d806e04b22b3c53d0acd07b601c81ec83d700e40f543a580760e921d1c03b07450e9e01d83a6816300d405840ad806a02b2057c035015d05160238144826300dc09840bf808a02fa061c0450185031602280c4840701241014133806e04ca1d4c03b075104be01b812e8783012c1e043c380960f0a1dfc04b077d0f1e02583c6878b012c1e245698a7a15a2384c7d30e111ad63ef86b48ed31f7c3ce469d8f561a723a4c7ab0e911afe3d586be8e2b1eac38a46c78f561b1a3a9c7ab0ed11d463d587528d371eec34d47478f761d1a381c7bb0e051b663dd86d88d9f1eec367473f8f761d42390c73f0e411c3e39f870e8dd71cfc37547718f261dc23aec7930eb91ba63c986e88f431eb43d3438f8f860e3a3c8c7c30f811c763e1871c8edf1f0c3b747358e6a1e423a5c7350e951e3e39a87a08ed71cd43b547558e6a1d5238bc78f0e2d1bee3c786fa8d331f3434c47458f9a1d12370c7cd0dc11a5e3e586968f131f2c3c446ff8f961bfa301c7b90c051d063db86028d6f1ed430146b58f5e180a2d7c7a90b5d0e3e3a0838e80d31adc03446af8d6a01a2356c6af00d11a863568068802b1a8400a469d8d3a005234fc69f00291a6e34d80148d331a6400a42fd8caa0bf2182c65506090bfe32a82fe86071954181465f8c9e197a332c64f0cc939563278e548a13194c284450d8ca61432282c6530a09141e32985068a17194c28545518a7615421a0c5d306813a8e0278ea29de317cc77847d18cb21f42754c0511d513e2607d80b29da7150c7694ea780a63a9a75fc5f51d7d3b1e2f28ec69d3f196c74f4e9784423a5a744c03f1d113e1e04a80b284130144104420b80a2082a106c05104190846028821087b7014c1ed43df80a60f7a1ecc05307b10f5e02983d687bb014c1ee468d8cb21a32345c6590d151a3e32c868e8d13196434446918cb21a42107c051041d07de02081f6863b196c18e40b7807a02da0f1c54903c50e662a38398827f00fc09f413b807e04ea09cc03f0271035e02680d681b3013406c45798a8a15e2352c03f0d490546027815082a7013c0a94155809e0552069c04d01a5035602680d4816b00f405a40b9807a02e209ec03f0279053e027814e828300fc0a0455d8a8615722afc5430abd15de2a285768aeb15142ba41f5808207d20fcc04103f107ee02081fa8767010c1d943b180860ec21dbc043076d0ed602183b48773010c1dc43158cb60c5218bc65b062d0c6632d83188637196c18d4e678c9e399a2b0c5430ac119ce32b86729ef3193c7bc47a580a21e9234bc69700293e16034812d0d9a1aba7c1ca2d051227ba1cbc3db0a8e0e5c30e4f818c3a04847bd4f7f8b820934125861d1efb125c24c80309ef717042df80a11d91094e2e681e904a53de632986511621371e02984e099eb)) (q (ReplayFast.packedGroup 6 0xbd25a9c049008a2d4a8e3c09301ad47160d28b26a3870b7c17751c18db605125b5c54516fa2ddc5b58b750892159456551bf832a2e928decbb9032a2e728ddcbbd032a2e828dccb050a322b1a8dbd19918cd46d6041808505ed46ce22484c5155946c60b391af836e075a8d6c16d028146ae0ae84c71e77051479d84f49fc713147f151a9822204fa8d3c197234d45f60b2917ca34f039404680ad0d771aec0e851a587ca1ab28c3c5430a92461a8d1c025016946862a68bb8a33f056c0a2519d8096011c5c54ad78a86151456b857d15a9466e307861709c546662a18545125615f449251978a8a152410651958a8615142c551938a86152411681f89f3b172c1d08f9ca323311c2528c60a31f2ee42528bbe8fe7150c2a384b107691fc63f887f3010d463621a83ff0765460e01f9182a31705bc0a051898dfe1a828c3c22b03f12e466268c5b09922e428c2c23305d9460e08880951d9145c625990849ddf0ff47774cd5808e45c466a46b38d6613d27f1c3f108920efc7f1846aa30316c42db828085671d443bd41e183c20aca86cc16b21b145fe0168152a2fb043c09c517b82d6135c8bb4eef844e3bba8bcc391076945de1fd8502a2eb15cc106517382a6136e26d84dd0c3945c60248ce322e2426c6775171844a33ba8b7c6ef0d9a04b28b6c225041945ae087816502a545a60ee81f4a2cf0abc1258314a2cb05b409c51638ac208b42ad516186be399480d87e2a2bf0c5418f8662a2bb05cc17b47cd890614743e6515b805607e28acc5450c8a40a28abc441097d414e1a49044a05312448294f8da0523e327eecfdd0cf14556756850aa2a717c414b46499f8219228a8cded06f637828a7c3d5209a452427485791d46089c0158208a29b3f04326514b8ed21f3a8a4c3d50c8a137a8a3c35f1db13f3e7198fcf1c810ebe31d83ae8acf19247e38566a28b17c422d51439d8a169417e51418e3a1e443d982bd0942193217dc5a905f61ec289fc1d309fa14e23d1c7a30e0d44f63d086b6a277423c762513985de37527dec1d51f79403e85e829f201d44de3608782a26b1d743cd5133853e1ad2898c3571e921e663cc8380a25f0d7c732512d82d208cc17a512b855239b416c816f027544a62ab84be865b18b41968660a073196c81c5099805600940a49098a0ef0f6c1eb8e9120ed449e0a991258236046430e5123812603c405940118022002c2258f41077e1b263aa86c8a243038c05786bd0e7e112c1df511f81e606c40eb511d8966444a88dc4a52233042409851178b6216ec2224433888610cc2e246f581da1bd42355115855e092c18d50f987c60e3409790f90745444e0b6813aa2231bc40e8413381ca00d40af81330da21afc7798007015d1c162b28203078a1d54382510f806a03a4350510d8ada13541ed510b8056009c0c8510982e603cc77b5107834204ba882c10b032a04ba881c2cd0279440631e8560a1ff1d5436e4463894a0e341d1445d88ba118a38bc5eb0d211abe35787170521417e040905ea1fb08bc2c682f49edf17c47b750fb8be60dc434750f98e961b4a87bc17705e943d636a87b48183023c06050f3822e3a8a878c3e90d6110f60428298886310c421e85c4a1df08cc82550e982b2042409790e91e8143b608e8095061a0642875c2ad05e543a636786c4a1cf155c1da50e5823a1872871c109025d438623c83d6a1bf15540fc50dd8442082286dc12d001602b286cc4d702a5435e2b68590a1ab044409d50d38216066c09750d1812a02d2867c5530b2943360458f41015e432e79386c2a19304b483c81448187022c06150c7896604ea371c10d0306051436c86e2896b154c25a83b4a18b024c07880d4a18717fc731cec51cc60bf2860c0fd016939ce7be909909be053473950bf845607da85ec29f057542ee0ad8df1021a1b1436c81449def010c77b50b987e203b479e50b786ea03441bb50b58f22192a72cc51b1cb12b7e244848115bd42ce31f8493097d42c62cb8ec4a15f1ad43de50ad85461f7a3cbc7970a9d42ae07080df1b1142a60b782c905ed37c60478f4099b303b40718cd888df0fc41f58df088d311a4030846ea14f0fc462b50a582de0b7a851cb8d098e3152850c083010a0bd284ac07d2129427e03e807b05ed4276244848115c11f16310864b0f8a1efc3cf86a30ace165c330509b82d20bd2523c6250c4e291a84ccf7d09c5425e309861b09c5425603d82f4a127020c17a4e8387ee3a0a848cfb9211f1e443f141eb83b607aa846c321066a0cdc45f508b84e203d41495089867a0c9c19c89aea10f1744332508582e20502841cebd0cc94206158831aa0ff3af4331507d81f202e283dc16702a941e636686d6a0ef17b42e250758136062a839c0f1017141be19b906ea0e318e41a482a90ce616dc18d506f8e3a41b6319829f20d704ac15e50699caa2a72833c21d1de541961b682471daa184c18e50638c42198a81dc5cb20754186192833b1375417e03d8298a0bb091c18e442d882210b224dc11f093600a40c5505b867e411a82cc11702a1415e14f82e6a0ab16f418e50538c7e1872828c07b0275413e055842ca09b17b432283d50ae9412e20485948f6f0cb43db50498bce19fa823c62b0cc5411631c8672a0871674330504183d20aea811c5cf204540fe2e485d113c940f62f9836d0d21) (ReplayFast.packedGroup 6 0x4a4e920926d85ea3722920c1771b9144a61f383e31bbe322c6ec50f7899a378279bd0ff0785322e204802b005a439c2ab81f9055a3cdc6454ea982b2011c2b98025080e100c6ee8dd9221e487c65645738ae63722750c17508b115ce7548de3043a36b4015821303ea084c0158ea91bc608646db820d043a36b40108019004a3a84249849d00c6041c5f58bed056a04dc1678d210ae604c46ed86cb21ee13fc6ef50f78daa49b46a18063020e4872754c021003200ac0128ea10926084c0168beb17da43dc6908ea91bb60ff42b88db7042a36b4920863f059e15b488691290b2149067b881f921be44a287bc1371fa13aa675490eb856a0bba754c1231d4212749368d4300c6084c08381310d961b547548dd91e6e48746ef4f37880600b45f68177250612d47b890eb05be45642ab85909d53041c0318ea1093a04c4368874924da350c033821317da0e3479b83a71bbe152c0bb928308123dc42c890eb22b13a869368d43042600b47508ddb05de0ad41568ea92482348494982df21ce43da949d2411a423aa417782b51d42376c9368d43042600b431e928721ef376479b90f6a4833aa417782ad042600ac5f58bed022a0b44920861d248736dc2b7820c9e6f132403380632236129479b4ea980563a8475482131bc608646db820d0c8a0bbc936821d1b5a0b346908ddb1a86490c6ec929321ef43dc6ef52938992129456c524384260bd40158ea10426378c10c8db7041a158c177926d043a36b41668d21056a376c6a1806700c6017c083802d010601ec0bb81730762377c6c1842109924a4465681a1025a1b2c368874d0d7e490c1e15291804a02ca910c3c324420e9a754c2131bc608646db820d1d5215d2946ce5708e14a2e2208cac8ae315c41064ea180c6017c109810700562fac5f6928b1bbe4a347508d21200a0bbc6c182b5055a0b7c9488de3043236dc10685730c3a047c6b2819522df45bc0e85291a4da350c0318107005a439c6ec911b0d961b548cf926d1a8645d62638de09d43084c0158beb17da05bc75082f3248245d46db528da51a0bba947c2091b6d4a36305860517d62fb4167863d1b5a085410e8db71dde378a945c21321ed4a260cd925ea50f100c1da528587fa0f6a941c4ff24ed4a060cd927f995a49f607c927b888202d293cd273195949de0bb84090a0549d6010801907fe3c82939c42124e303e405a526f898a3782936cdc902d2084c17a526b816a32b2934c11b0056449416790dea4cf08346db5265893a12941d88dd8a4c70e441fb83b0a4c303a421280aea4bf02340574f118c863c4292ec7670eca1cfc793924324b70f941df525782b63c3c0a2524d8466021a923c0dd084a11348665059835e416273dc08b11e303747a044ff89fe3782280d12319c913fe92692471b0613fc27b8501093a149c25985251cf6143c6908ddd1bb203b44788cad24ae350c92c8d65032a042c7525259822e054a92bcd8302123a940ca8d6521a2495603e82f51c1123c61f58425034223c437a851911dd488e0dd9222a4a7111c22b8ddb071a494626683bea49f11ac3b387630e8e3ca41d1800d1e8149369238d8309ee14040af815b1a42350c0878152a49739a46f852498be21a3a923c5351bc949161f5846aa48700340575241842a37241668daca47f044486350f1809643c291ec0190042021a91dc017003e021a91ccea102750b3e16782c10c3948de1f2844908d5436e79390daa46b1104919c4b1076148c6025838d1f9104f609e82c305a21872917c5ed0aed44160af9104812f025c04c85c4a45b155c1d9522b889a3d02873c40321cd45a613080be844308848b4522988963d028f8c03723e1489e01b816107e247c2912c38d0aca0f027e1c1bf1f85488e0b5905888b300f407c808688ab115422c85c4a4431d143a74f118be21a4213ac35f1e223b12135c26b04ea171290fc3e100fe1d0c23184210169487626481448163093c05842e18aaa0b8290dc02f03f1419e01c815d008e0fd48335219825e3cde79b84f4a42f0f741ef807f0052035a863c171218d485610a81db03d9484e119822b0ab9484603d807f0a05483e3a88ef3000a0efa752c1d11d4a04ba906c03b07da3bca905c3ff086a482625d83b0a40f023c05f4c6b8f7231ac0cc8c72a3db47b40d28199165548162648b92a40708bc3d3520186d6062a8ffc09b1d9142ee06f90baa3fb0a1414c51fb9792300415c8b6ca3f3037c5ae51f78c2e18241cd84a5097e243a8fac4b323bd475e5b48161177d2f8e2a2857d154a0e845754bd3a3ae31141f58c56978f2f1c5f18bd2a3e7058c0af8b78a3e33bcc368812ea3df03c404980d2a3db2e6c0cb8b38a3d743d435051e99802069459a51e781ca479604680aca3c730041bf8be6a3c303bc0708b5c9e873d0c1d951df82ca043c09d51dd86e21a42849c5450a8608cc84985909fc70e347f151db81ee024c8ecc43b0169429617790a505e92f1e10e8219178d475e1f983ef187d3c760ed8f1ca3ab47540d1819916cd47565b881951735474e8478ed8a3a303940768b40a1b71b3486d51cf897611041db4ad7894a2b5a8e2d1c5167206845b851c5834647128e6c01f00d602d25b5c5b90b7e116c5b58b7aa367183c30b84df0b7216fc22d8b69177a2eec5df918f23662f028c3c2cd230d472e0b791c9845e))) (q (q (ReplayFast.packedGroup 6 0x23400c8409004205ac043806502be360c6e48555253e03cc9418ddd19ca130426b8ddb071a4482099cd2117d62fb4099815902c2350c6ef8dc921ae4492099ccad059e04a4690810700420064016812f0266036c07280e901ba360c6ee8ce5080e15540438ddf02ce103c6ed845721820e3a207d2991a850e3e0108019005a115c128d09907ad04ce65682cf0252041c690812f0da21afc36586d51d2a04cc6d680370ae600940108019005600b45f48beb17da47c41f091570842461491383ed07ce37746ec8ddb0762124c87491250c3a350c08e8d650ae202346db80ad03b6094434e840f08521d641c7848b028943a65f58bed0c2615b41ed83d909b6111c22b8d4319ca022c87451859a4204a465682cf22ae108474a81070ae647c41f0812f0d961b540168ddf230a48cc6ec518587c2041c0168beb17da0f8c1f58ddb1bba44342aa91251b06350c6e4919f09824a0a8abce95020e15cc8f883e1025e1b4435f8021003200b45f58bed015e02340458d6519ca045c08f811d1a8618748ab8ddf221a376c1f28ddd01ee4a528abc1070ae647c41f0812f005a489c94c8ddd1bb6115c860c56d07b10b3e74a8d21006e15cc016849d059e377c0b084a51bb2100c1d88421086a377407483f10d62154e3b38472859f12740948d21081200b45f58bed059e350c0b585030a5245ec26c85251b06376c8928de11bba057c25a844907ca376421286f4859f056408382cf025a0ad46e4839f82ee4612167c409020e1b2c36a92410a52360c8ab8502825304cc6d68d21059e04a4095922d218232b40cd8d65022e047c08e8d4321f20e7c023849d006e15cc015802d17d62fb425292651bb210d41da8ddd0a96154c07483f10c3a1ab437b921524854306012802101f202d47508ddf094a4302750c4091d4148b6094849d006e15cc0838025005a360c0ca81a11aca32b408b915d1a86011c1cf90e11bbe48d46ec91291bba0fac77986db233e130493b85271c1144a607e80b2a1c3129493290c188823762167cd21004a0b3c22c8d4321c2360c0ca81a11aca32b48948ddf22ba48b41f883ed1bba376421a90c0a45b056402380370ae6041c77986d102620ad41778dc8a2bb036c07690d1087637728abc4c1233d44a6920923d0a4e4952870cd21059e11646a18c8b247a43e40808ddd01b6056402380370ae6041c1f88ef30da204c4754c2b522ba3722645c1731b91116601081171aca06540cd8d83195a059c22c42cf80fe0f841fe84070812100c6ed8ddd1bbe37640b0839f059e350a1cfc4091bbe05841fe8ddb07c2041c94b8ea8859f00dc2b98025022e35940cd8cad224602d4672842122ad04ce69080370ae6009401082cf1a86045c6b2839f0266360c0b390e12252322c0cd8cad08b203e489180b508764a041fe8ce5084237746ec8ddb22af038c9185129805a12748738dd9094a43e62948dde991734841678d4321c23a540998d8302ce0e7c2b98107004a008400c8c8b23e2376406d8087079a101c6ed8ddd21f203a4210926aa1c32fac5f681611bbe372493490d789b24a0a74ac02b2251322e1678d430266360c0b3839f1a4215cc083802117d62fb486b8ef71bb6036c02591f082670e7c1678d43022e359408d8d210ae600ac01681951d2a376420190e70aae48b4645849d03f2108415a863f0266455c6564e959a420b3c6a181171aca06540af839f0ae6041c01080190056438474a8ddd080e021c0b58ddf094a44a48f880e501be14062808caca253012c0248ddb0ae236da74ac2cf1a86045c6b28d2101da437c6ef816b08123a5286fc0ed032a057c08390dea1c334841678d43022e35940ca815f073e041c03f807b01b643846ee8e951bbe437e2528ea49d2b34840af84ff059e350c5f58bed073e046469080370ae600ac8bd85031bb6130426c804b224a49a46f086a121be3a54224874d0ac60f12870c0db022e35940ca815f0ae6041c07b8ce5008a47c474cc4a50a4a377a1cfc2cf1a8600b45f58bed07c244a46ed90d71bb20fb41f58ddf1bba05ac26b90e124790b3e690810700322fac5f6929b1bb60ff486b8dd9059e0fb41f58ddf1bba15546c192a107d63774030815901ee03f46728cad0342022c1cf86ef03a10e7e0d080611e4e1b34057839f220d15560ba810124790b3e94d8ddb07fa00ac0168555221a4a8c03d82cf03ea07dc1568e98859f0094010801900562fac5f692831efa0b3c17952a380324a8692083cc8aab00ac6ef855503e94a7e03d8459020232b42128ddc8aab4a7c2aa854b1a422fb45f5929b1bb6435c6ec84a502b2011c01b8573004a006415a82ad22360b6c36887491de60ea406d8421079a02d40b98cad01ca360a94fcbed17d64a6c6ed90d71bb234840ac8047006e15cc01581f9056a446c3688ef31b92006406d83cd005607e41fe802d17d62fb40b98d830b2203b406f856d1bba3394167845709320f5a859c0250042006401590b2a1af0ff40128021003200ac01690e70aae124c0fc82ad0c7e435c30e529b9a42056402380370ae6041c0128021003200ac01691292526377c94d8dd90806439c2ab922d093a124c0fc82b50c7e04c48ab86d1086a32b4779929d81d2377294dc159020e00ac1c684a52532446c15a81f90a960e9c94b8742a533041c36592978daa487294ad241010d) (ReplayFast.packedGroup 6 0x30c08b8d6505da051c0b382511bba040493a80871bb20fe42528ddb009648c48f88421033649aa128c0c3028e059c9498ddf1a4209442528dd908b2012c0228ddb19ca0fdc079923c88b3348408380250186045c6b281472526377c12884a51bb24a0409981291bc60fd42b982ed006e3bcc368812d056a1e9c6e44251828e0bb406181171aca04a46f192931bbe0fd40998d21006e15cc08380250056094422c819b00fe32b4938912324f610846728dd9008a3bcc35686d10e8a448409842518186051c0b382ed0252378c9498ddf07ea04cc6908573020e0094010801923e204bc0258045000e00243688ddb19ca1afc3a480f3010e0fdc6ec926124f20e8a0a3c2ed0186045c6b281291bc64a4c6ef81331a42360c0a38ddd04a2437c6ec4251822e35940ca81071d4a045c6b28195006e15cc12883f71bb611a6878911084a3045c6b28195005a49948708421195a02340a4c6bb015d051e69080c3022e35946c1819505da04a46f192931bbe0fd409980370ae6041c0168147195a023412883ff02921ab48f88f271d5249920a4c021003200b402580451bb6339422b80f707ae0524043425185da030c08d81291bc64a4c6ef83f5026634842b98107004200640168dd9094a47c402580450ff6376c67284bf07f2115c07b860504a2021a0a3cd210186045c6b28d83032a0bb40948de32526377c1fa81330ae6041c0128021003203f42348dd9094a47c402580451bb633941fc8457010e051c06a446981fa322a176c0c32526377c690802d05da12946ec84691b0603b40728ddd195a0ffc870446981b600940b3927524f6154a176c0db0186008400c84690a020bb46ed80c3022e35940948de32526377c1fa81331a42009401583ff1bb20e343658cad243e1d348748eef078543a69498ddf05da3c3e9378dda8d97036c07280dd21a6360c67286cb036a03543a6844724de0efa280cddd079303a4071850085db036c06192931bbe3484012802d202e0bb40a4814d247a0fe41e48ddd01aa3c3a80bc49d094a37641fb926321c210d42a9d29d19590bb606181171aca04cc690810705da04bc8698459195a448c1fc901685db036c061802100320bb46ec83f708d3021c0b48dc885db030c08b8d652526377c690802d05da360c86f80df1bba33941fc845707ad0bb636887530186036c0128167247a0fe46ee80e901c632b46729273036a4314223846881874a4c6ef81331a42041c6a180c305da3764252917521d10bb60618d430252378c9498ddf02663484083917505da360c2a990e9825e43d4365455387ea43ac2a990e8a1d7011c01b8573020e0ffc6ee80ed1de61b4409682b5236a37222a9c3f5006e15cc016926521c2108421a8cad1bba03948788552a1d30fd402380370ae6041c0168ddb07ee438465680e51de6372436890cfa1d604b27c2c42108d50bb601282ed24fd322e012915c85db030c6a180470252378c9498ddf07ea04cc69080370ae6041c6e48c8b24ea0bb46ee82b501d23e12777c5630aca499a754c421015d030e6a180470252378c9498ddf07ea04cc69080370ae600ac7778ddb0992433c6c18ea91bb243a406d80f901e6040487886a1195a33946ee86c50e9a112c06183c504b215949474ea9a526377c0998d2125323aa488d50e9a1d246162968ddca2bb10dc05a50e98252378c9498ddf026643a46905157a4f632b2874c04707ea15cc012927b195a43d488750cf9bc6377c1fa80250342103c8678cad081601fc93d4eef9a8604a46f192931bbe0fd40998d211dde0fdc6ec84a522ea43a2890c3a9056a152c2a681f91b5943a627a90f50ee93bbe6a180470252378c9498ddf07ea04cc69080370ae6008400c8eef0982433c6c190e90db63bcc06d8c8b010d43a609987b51a41433e01b8573005a06540d08d65195a457487086b29ddf350c777802d07ae011c0948de32526377c1fa81331a4200dc2b980250042006436d8ef301b6021c8678ddd08ae339406e90d7a3b232b2867c0ed1916360a80bcddd1e1f038c6724eef9a864a4c6ef8133020e3a868ba81449d2b03b402385559de6122e37981d088c7113c6f0440f834244a465642cf832a0742099cd2102be058487c8d828253348401081330252057c0b08d831d42377a094c1331d2a04a469080370ae6008400c82cf1bbe10247508d832482021c27f80db01e203f42608ce51bba3c3c3da8d43022e135c6b28ddb011e0f9480b9228871f1bb40e842cf82663a540948d210ae6041c00c802d059e04bc36586d10dfe1d241c7840f084211046ec83ed241a118c1d483a31bb6152c00983fd079a3bbc2c88db70ac6080c12c8c8b1b06037c0768ce51bba115c8e3440f9a4204a474a8133005a0b3c8d1838f8ae6041c06d80fd244e3772167c49d094a37642018441076104ce69081291d2a32b416781330916377c0b090d7020e04bc36886050ae6433c2aa923d1bbe058407280e901ba360c6ee8ce502ce0e3c2078ddaa1af15cc08383e1080e4a748f850cf820e058409786d11d2a15cc06d8555a41a433c6ec448b9d2a15cc0838021003200b420484b51bb2122c6a18159025e1b2c36a9241010e13fc06d84c123e20fac6ee8555233e360a27fc4ff0a05122e2048e950ae6041c010801902d6021c06d848b23e20f8c6ed90c189fe45ea245c1171aca)) (q (ReplayFast.packedGroup 6 0x4c26083c900263c3c00284dd025200142188005010a00b400984c10186350c0878119046a04bc1d74013800a07e408d8dd9096a377c0098ddb09fe103c0618d43021e348401b81171aca00140428573005a140480b92650842110465692890d7a1ac402484628a03046c6ec8501096a377c0098ddb09fe103c0618d43021e348408392188a03030c6a1810f1a42045c6b2800500fa00940cd91568237046c00284dd8456372208dc005086215ec00282350026376c0618d43023613745f6811917d6053425a8ddf021e3484252898720520bba08dc4b51bbe030c6a1810f1a4212941cd857b0026376c08d8005010a00b428083af0c0a12fc6e4822b1b5a157c2a68ad48a0310c400244b5802612d46ed44ff8186350c0948de307ea43046ef41298252001225ac0c32182350a009c0c31a8600140408085005a2fac5f6801307ce0f8c1f48ddf1bb2378c25a84ff09b24492009c0050026118e6db8431844a3722009cdc900263394012800500fa012c21880d304b203542238573045608cc6d68de303b61c12218c40f0186350c0878d21006e045c6b28573036a360c0ca85551b06001403e802501da039486b8ddc8027118c0618d430096103c0878d21006e15cc2188013077e1d3435080df01c646146c14431800a10c41e2856503f110c60618d43022e3594047804b081e043c6908037000a01f42b98107004a1d3c3a686990d420e3407180dd1bb237748ae8cac881f030c6a1810f1a42045c6b28005010201f40428573004a019402e81611bbe372411290c1045608cc6db8ddb1b5a378c2b281db09fe13040a68de1028e3394047844f1e821b241e2414781aa034c22382590e09030e0618005010a13040408147079313fc6ef43af87ae48bc1ed411f823e43920a3d175018504be30291c28227022c09740c38226030c0a38d8284a3175c1d741478a6e3792097c0dd015d044e0618d831bba051c08941158bae1572089c047000a01f42b98107004a00b40978d210226045412883c9028a1b6c36a8133221e455c6ec43c9800a01f401280e9016632b213cc38d24b509de224925a825f00dc02380050ae604bc1e48ef307e607e66f181298466372208ec08100fa075a061c0470ae600b40ad80c31aca047c08e81111a4200dc0948ddd01da09448f5412f8db61ed2094c0c31aca0444690815b020e0094207919f0dae1b34097849d1d3237640028085005a10d41d840c3820e05e48cf86d70db61b343a880c319ca07e46ee812900c209dc2a985011bb109de0728cad0396050c002807d17d62fb401280d701aa071413c8277086202d22a9d2531bc104a6023815b020e467c36d812924ad14060028085005a10d490583b11a42127488241f9808e056c083919f0db604a40769256826700ec1f58ef28253001403e8573004a00b40ca81971a4232b4089811524f602d46ec843b0076377407681288187041c8cf86db02b6011c002807d0ae6009401680df018606540cb8d21195a044c08a927b016a376421d803b1bba04a61288ef28187041c0fc40058252360c06181111aca00146ee81331bbe154c07e8cad032e05c435d850119ca043c6a1810703f2130427f41f981be495a099c6bb0252360c2808ce501be00146ee80c3021e350c0ad81111aca011c2b98107005a07e46ed920b1bb200ec1f6920d0d421b6c794813283f304a46c1850119ca037c061810f1a86056c0238573020e487436d920d03f2376235dc1291b06140467280df000a3774061810f1a86056c0238573020e0fe420283ff1bb6377c6ec921d241a1b6a280c0051bba03dc28091db19591406061810f1a8604a46c1815b0222359407281970a0207422a9c021003205c420280868a0307e46ec803b0186043c6a181291b06056c02385730de21bcc358920d07c2377c0b8923c83f300146ee80c3005a482a002c1291b06030c0878d430222359408a81130ae60094016825105da32b4280803b1bb20014078927a800b140400281f91bc600b40618113022a09440948d8301da04446b2802b19ca154c6ed845908961b1439f8eef0781154e280803b1bb2030c01683f72412140401d8dd90ae6030c0888d65021e350c0948d83005a044c08a825105da4a2a280c02d0186044c08a82510252360c076810f1a86056c0888d65008e15cc08386a11e521b540a284c10a02376c2a98ce51be2111c1eb808324d9154e061810f1a8604a46c1815b008e00b4089811504a203b42b986a10a02376c0888d6505da32b4010801901e2154c6ef81710aaf0fec0434553820e15cc061810f1a8604a46c1802d02260454128815b008e03b435086d51d411406061810f1a86041c0948d8302b61b5487b814488b3023c91441f9805a030c089811504a204a46c180ed021e350c0ad80470ae6041c0fc86a10daa11640a28ddb098248746ef8171081213fa0fcc0c3005600b401d80391bb236b48738557026e07e222cc3fd020e15cc06181111aca043c6a181291b0600b4089811504a20bb465680ed02b6008479486d5028a13041eb8dc9088e3a6c6f880f119c909461f083f307ca378c1288dda85db065c01a815b1d2909465f58bed07d60fc46ec8ddf096a443430e414782ba43e2099cdf1028a111c26083d6825314bc6f240c38ae6041c01280210032348401b81291bc604cc9498ddf07ea) (ReplayFast.packedGroup 6 0x360a3dcc7b9134535968e3921f076127860148eca8f7314ac29785270c6a144c2ea8dcf19ca27cc14a849d0f7206140c3912b016e27844974ce586d644824f0c9e11b06324c0d38d09059a36024f0c17913c20cec6f08dd71bbe377465681bf07e202ac35d8ce493c327844e084830822378c28582cd0f0e1aa41c081a3034a31ba3dcc2a923860c6c14a824d016e24bc3dc8d831aaf355c0cf8c928f731ee419d8cfd995a065c6b247b98f72378c90982f5213605bc67e8c6b21be34026f1ccab034a37226e7c52f0a4e18d428985d5093a378c1778dcf13e60dac6c7837f1bfd373e6e791a9234d378e2ea86350a860a54123836b062a459c8e3921f1e1217bc6f151a79b02372468f81a311be0cd44674dcf8a86196c88a91c7243e0ec40148393016e373c14a826b06d6071a6e7cdcf1b02358c6e48cab02c606648d39209866a237a8bac52f1b091dce3b983490d2945ce03f808303ad291e276864c946315ec0f2855c93e748544f847738cda0d4a39ec7730e7a1a4c90e473d86aa1dcc8b38a47093a45cc58d89f31462091c890831914ae07ec0f48335126246a439e4a3186ba28c28b9c3550a2612748ba8e3994aa27c44978b1906822aaa1e9c05307a600c2105c22504152bf604285028ee7291c336923106aa0d4c57e85f30a4e1c5c81e86050c1e190c4d08569848e48cc154831d02f212740c291730ad22b3c904820d0ee600bc1ef8b0d15fe13b428c83bd1c7148ce74b827d050a08a48f352318cda1a52917c0ff03ad48561448a2e948f4854349866d0a26149c523522d8906142a758c04f009a0722523c355148e4484758509da4c6156c1fe8592948f0d548b385d50c6a127452391c70736498c7588fb31d3a2c0424e909d09da48ae25487c78ee21f1c3264eb382060a6a758c35d145d378e31a85d5243e3ac46f18eb2a4530abc3db831c9e13010c123865b0b8a0e4c1d88f0900a23c52912c3b10b27458c2c9855aa43f471c042840303ea157290ad215243b1a547728afca42b48544d052198ca6120c3d84ed39da6157472d8560a42b1a541a982a9242a470c57e521586aa05e40c2830f022a2bf61ae8a2c822b0aa431e87170a8612742f99173207a190c56791f70ad21dcc2f0811516191dce5858afd0c4a120c20984ed0ee6142a08ac49d0906104c08a456984fa0a142c680f502760a6c11782dc822b18f40fe9209041a00bc2b48e5b022a020c09d920f85ea0b722b4c63d0abe15ec2b48f390a154826040822502760b728fbc1f31d0209f48f5c28523cf03d414d51d981a2071a1d5c1f1075545ce8e18185048e196c75f80d11dde1634111829b020603fc0e4917308b9471e2b0916303e93ba62fa8ee8a387091c1b5831c8b5f10442d787a11e061e0c3e94fcd9eaa122428d8fcd0fc146163db915ca2f3025405b515d855245728bac63922ce0aa418b915da2ae044473690bf05b5455e154912b03ee0204115813b05b51c9e11f82a304020b9413187130e4d44c61ab835f14e144861238e9e818f031c22e4151821e054288dce4b1cee3b142d28efaa223169476245cd8b9a0a2412a81970709443631087390e6e1a8c72590b10cc144260208077007e01d417a82d6a20f1edc88a510394de243c0bf8adca1f30c9c11f8f6521ef3bf477d4f698afa3da287ac3270cc21f3c73b835b1df616943ee47b7804e00ac0c5425384a61c3c3ed432d865a3bf43db50eb89d647da819c65b20650bc632882f09d4b057c752411b81d2046a09ec16f027943a6025920ea173058c85c4f7f8cb63dfa1cbc053072d393e2088e4e8f4f0fc43d35099821a495a167c15b059d00460718010a04f01d484c45ab821e409a17dc5ab05f5430e2cf90c29d530a8c75444ff809e13fa22cc0e308b102c607380b0a1cf038c91450e581c648aa871c3ef244943860ae921ca1bf056c8d350dd82be441a866c0dd219942ce1199108826f04dc8594571844e15c286bc40124694306321903c83d708540f550ab832e479a818c16f2205405e204910c9fe708a40fb4fdb81c642aa66cc0ef19b11ed60ac87b484db088c136479d807e1e723c9c22f0f253f060b690d499ab011466a4f2187ee45e278bc0f1238d1fce20087f28e2f190438b4f0f87ee3f6a753c3f71d4d3a5e0208e969ddf17d406882849d5308ec1b282fc85e314f41788ed88a6f3fcc76242ad855a14da750c1a11a4d3a660b092189d2b14742844e919cea19fa2cec5970b3a398a72bca8706c628b20c7c22f031d378e11481f49bb71ec439182e4876b05bc0a082d1247104561d881150769376607e80b89b5b18ec2af42b3898a36b415984f49b5b131422483be9a87011c0ae86b0991707d481881f697db11340624ad58b6a11823fdc22f20be0bd23d3c44d08d51c1601d87470d6200241d146cb81f63e1a35dc0dd011611349158e5708d515ce07e843b21a1027e07b80d6813b027c04e85c48aa710d425892628a6f0aac018450183ba437227fc1671e41137632d8f16896b0ce47b28fc11f71118e191913088633f2c14f9018881f0fe41ec428381be1b141b080c484f70a0c2de827a8793151c2a183b4875f03cc7d2423581f23e1a0fcce4b1d8d04be1f5838d08924942094c15921c5046e91b844924b9030e22e8e8324c63a442f6846080270ec4931839308b5001600280850102)))) (q (q (q (ReplayFast.packedGroup 6 0x16a42ff82fc8fbf12043ef4e398a5e368218cc31d06320aa41a94d678a9a0e922adc57b0736156a4f4c3f308d520de23a89e88e2b091c1b583188cbb0aa48e1400f801e197438a869484cf012402282668e2b003c41b83570e29348e77e8ee28e2b348c193862b1ace198c3ed86a90f9e39dc3ea87911e5e0c9c31582a3048a192c7a482fb05ce0b948a8864d07060e040bd815d028a08640e7829185221c5436d4d67847e0c9c31590f70cc5348e3158327090642b22f4c5e90f41339e73b877d090605fc2d646e380a2014c2bc42458f9e39dc3ea87911e5e0a8c17d8efb22a21934173824509e61b8a41bc00f106e26ec3158ee30fb61aa43ea8791067a454453b864319ce0e0414489ff0be61a441b8896499cf0d541ae86910be627fa602cf2b0faa198a41bc837001d2fbe1ae894c906f197441b83531dca197441b8353208e1f6c35487d523ee484c327829505de30146e4837d19cd20de82387cf0efa1f543c89213093a0aa471c8837048e43048e1817917de3afc6918de922a22bca691d151157120de9098717208e1f5c389870d23ee127414a883713ba287c8b7891f1612174411c82550bc60d7411c8ee104ca072c0d080bb1ace348a41bd213208e20dc1ae9214906f1c5c514883710660aa43e7877d0faa1e448a88fb9142e288c3218f110c7a282c7bf8fe4a42b484c38b862b208e1f543ed86a90f223cbc3eb879f23ee45441c0828913aa27ac2f182010ad6193417483bb09d6050c2704e39a426127490a824724520aa471c82470be61c5c5f7903d04fa1814740820d0102089486a82dca42b411c3ed86a90f9e1df43ea87910fae1c348fb91511172264c4a0898d129a17447888289047225f41c4841f04aa37a40e68148980b0e046028f2b2311484e1aa836d06de47dc9099047a3ee411a909c7db0d520e04904c941051225328fbc33d067e232a8c4c9f5051226ca8b7c9dd0512287a7f2cfe51bd14086208842a9e570a7c76542a585ce0ba415280492312080a657cf2b03a1052604680e5032e0522455c10b0259229e085815f22dd0d6601b803b095904560bf832505f5003e6578115151222ac453892f048632bc4978115151227cc4f88259051e0a3419288a71156195431282a306ae3d243968e771e5e1e4439b82e505ce4544326838302b613c43508b0f0daa1bfc24181452042003c101430186b208fc18051a795122aac4978b0f090b0c940bf91410f0e3c0c17dc3572025090e192862505460d5c1c0873b0e723cbc3c8872b05ce19348a88efb202613cc121824502f60bec0a284850d3a1b6a89ad135085946163c48522a2eb12a43b88740a2af05fc8a08733060139763128e5c8f7304ac3dc91508b5b142c2d68300a2a318945234f098c4a3c228a0c17f1bc544de012813aa24306cc0eb5101823e064286fc77d0a150c1680983050e5a142c82ec5a70f6532be08a8693195e2a1c4f7862508c63d247c1872d0be60dc43c886910c9a190c2768afe9f533ea48cf4f098a7a4862182c6550f021e1c3d98f030b520c12765c625228137ae20083b09bd3120c209850a8f331e6477d48bb882a22ea6f3c20703c536160fe85768e7b440439e855c9a8b0c9419188cc8e7b100c1d8441f8156174c12a4257845e0a4a08ac73d022a095a1c9c393083d339e2978d8c938305bc86a4919833a3562219c4130a190456349811508663b947c144338d26270421948bb88ea1182219c1151dca10cc08a8693093a0a548ba8dd7123222ec4a1c33b128524666eb8dcb22ce06148a882ef1d3e16dc2de82970c0a190c8ae921322560bd4166817702d2348c6f58d450346131c48c4433822a10cc1b78caf8d2626822b4c07d21350eae31e83aa88670c6418b85bd0237184c3484115893a1a4c1a9811b06160c3c5f787170a4e0aa42198f830be640f4140827d0c0a026c7408ecb207a190c30786050be61c5c0bc8185022a15a25f7c71705520a542c685f3207a43543028d8488671a4c295811b061645d4185830f093a145c32d843312592c5e58b857d163910ce6f68bef0e2e0d4c6738433195e068469182c91b95339e6f485f1159e11342248ce71bce448c75391169d971edc0c5820d0222089416e4d85a3920b748fb92329acf477c0e4411b8d26149c297852b06a60aa471c8f83052a127428b811b13830dbc4d0411b9c720c7438b8deb0b7a092c3488643042236e408d899f0402253a08dcde91ace36146f68421038e27048918e83195e379c0cb84c5023538e61b6905c9bff14f41008dda8aa318bc1d085511bc7120c6ef4c7b8346069463d4ddf8822142a6eec1a3034a31c26c3cdff1b960dfc6c7425784ae1a522a8d1370aa127a620a8ee893830c740e385b70b86448c222477381f602e212bc7730e7a196c24e866d04ae0a5412385270a2619a433589c1055233948c2831a938316348e48295093a05044f889e91bfe30047028d2704e612942e28e0107260eda12bc66d093a2704289866913e224bc58c8e3915560cec8ae8257005607948954cb18d521f224f4cddd241127063369115093a144c334852f1c720aa48ab831b005a009412383b7016e27cc00289c1067624ba4e0c9e9119e27041d08d87034a32c26eec33b066e26da3dcc7bf0e360af23b9c73d0ee61ee434a43ab8bae156c1d5855c9b9f07c40184cfd99fa) (ReplayFast.packedGroup 6 0x50c0e584eb0a72190c27083f924e5121e1928323118d0c160bd8b0f00b33fd402c8323119501662418ff506ae1894151805885230c9c7ec8662848b0c94193893084870a4412183570c4a0a8c18283270cce4aec3ef8663090e1c8c39c87bf048a0b9c1728383070219340e782171f510c160bd800f0c4a12745888f8f1fce2bd45858adf09da14f48574291a4ca05ec007824305460a447c78fe7060a1efc3958f091e9227b2182d15115fd0a467fa926502f624c4121c24302f6003c1518655060a19c433782908ab718949364291961e0a447c78fe715e6156c5844305848605ec00782a30caa1ca4148cb0f160a3e3c7f3853b15e62c242be8e5c848705ec00783570c4a0a8c7fa84830a26090c394831f00b33b8418287230e721efc77a82e70706454402c90988487120c7fa817b001e0a8c32a8625125e23d44928f8f22ea13b448b417b85222314312836502f63b142cf8ed90cfa0a8c1218ff50906486428d86030f7e0c8c325857b122e41344f54243852218941b282a31122225448f83250486450c88d86031e5e1e4439b848709020b9c172864d25a60e0a462c29106ca05ec76285e515823fd4965487b8c8a4b42148c36502f63b142ee867b1db219f4462829115ba2bac4c3887b142221e428d80d115b219141ea904d0af211742328407044e081c23c841d010e13f473942918a220a42462c29106ca05ec76285e50a222ac2148cea9052218941b2817b1d8a17942ee859f1db219f45678365054619545868b1d0906146c6ed8faf15fd0a46754817b15da4b3c586417b8fc21cac7a488cb0fc63cbc1b282a305ca1e4446286250c9608648a882e70fc21cac7a487e90d520c94731901307020e0c0bd8290918b1f843958f49119a0d9428888c525be272a466c8cd1d530c9c97048cd8fc21cac7a48d451d52233296fc32525bd2376192832111b94b9e1c883b29fbf1efc3de86a31c963f7a79dc15d1e750bae024804705d54b3e1b2867d1db24b9c96752e98c4e192a815c375038d3ebe0fe902a8cff3ebc33f50c3a592147486152dd8bea4b72973c51b15fe124427b914916391ebe1dd87aea5cb124427b84e109c6181432292e39d4e12fa970c621258d4b6624892d8a5bf05fc80952dd81a209fa96dc2b506954b6627b91488523467c0758290a5af13ac8a4504f8822174c82752d582fe377a969c21701d63ea6278804702b622447d452d187aa13a2967cec50bca2b3a815c3d520554b3621281489d530d948098ea902fe277a965c91f12064b262f2851d0cfd26ae11f89aaa583179c96052c7854616761b2859ca58b34e468b8199034a341c8688c7c9fd73fac39852c3833e328a960c5e5141945d629d83a122e9484e31292129b9f18f46e74537890614da957cebd1fe114de95785990b3e14da6c2c5eb0c82361295fc71d057544ae15482df022244aa80cc53b20323fc21e7c3cf0731156e240853d09da18942ad52bd84021cb479782e4a5771cac351904305f94ae619987dea56f05a40a952b5982244ca959c3491d3e16dc8294fb18c4a3ec2958c227041d4abe32787b10f661f843ea8fdea55b179c73ac7ab1cea3d5272ec62509023972955c5450b16319a909c48124254aa604a92708ab71ad43b687bd0ab5398e1b385e7047e398a89ec6510a7a177c89e50b181760a1282ed05d0a1917a620985e89fbf42c432f4f67a09a3f7c8a44331866217447b34ffb88321a8c7fd922ca54f3a4c3eb52a5847e0c0a951c3330cc540fe81f865ea54318242a18e9705b14a7e321861c9cd339a47a0529d8bca49d26e7d2331b9d409611c828920491c1e7258706a4bb010401f82de89cf139c92e415182ca054294dc5df05e1046e08d831c9e573cac3ea50338c8a40ca3c2c53d0bc608043c24f338a363cca77ac2a306ae189477087230e721efc77a52999cea43d294bc3bb040215aa87ac51d1ec5180e32886028b3b167487a526d890249b2932c62524c949b69368ee18caa1cac77052958a363fb2949c5e71d894a3e19f8662a5170cd43e150c39cea3cfa765c35b0ca20a8419090c31d96450e39691428c07430c30187b31e06450e3f19142a5073b6478487e0a18716a4861528186761f0a93fc1c9038a026c06b507f8bce0d8419f907f1d8949e67148e1d094a34e293ac5d1067a1f72939c4e309c2125c1ec429384460a4a937c6590be63bb2936c7bf22a110f603f843ca4d71294708526986de1a32255c48109da12aa92bc33f09da495a933c30f0b893b8677087b0a4cb120c33342978c860a5a92ec33d200d48ae312922a9deb0e0c77a8380a4af453433144ab8c4a04ac2554ff58c4a120c7fa51018d520e1a7fac32502fe0c1632a835705460c1217dcff505f5321604e91008f8f069c64244ab8f8e12aa7facff50c9949563878786a4a727942be89eaa487193489987bca15f195415190af0c9939768578e5ca48310041dc52358c864772919c043008215826e7cdcf0e7948a632184dea3bb17cc8ee521f992e36742128d9a914f0654453521d8faa48563c89150a42713b42adce5d0ab612a287bc7210fb5401e1ae9006a1830ce419f88de883f08e4144841ea15b025c05b4ef581d64544325864d21320fd410f84f305d207440248ef4a08f3ab47f84667864e193c1ab82a30ccd1f7e151862b0fbd3f9641b8ad09dc3)) (q (ReplayFast.packedGroup 6 0x252e2f28ec0923b18f455f46499192249c31e864915461f344a54649924e18f4324891d13c61f5456f8e59106e258a4f1c4ed0c3e406a324c9270d1618f430f860b1fd245248268e5909d615ec3248ade91931a2c464800f1fcd266e1fe822d0b29252e02c8a7a923b016453a48e58bda453a464c63d16311a2e34589270c7a187c47285e7123a0d8493a88c8923b1a2c47289270c3e41fa472c8e50c7a1a2c58a89270c3e28943eb879f123a13ac2768af90bc6182c302929709bd247630f863d124e23948a68a2491cb19d4007863d132e181431e926913cd1a2e31e88e50d16289c007863d0c0a01644fe926912951a2e48e88e50c7a2c6447286050be6003c345491d8c7a239448e8a8306e218f44b1491d86da0dac4cd48e5950224741aa89270c7a187c53388e514b62a146a283330f9e392c67389e291cb01644724a6786aa249c31e836b124a187c4ca8a5b9a463b6249ed10d0705247654089270c7a187c306835f127a247453d8fb3063e198c3e78e4b13c52476493863d127a278c3f086a31a8a24724f1ced9160524f602c89270c7a187c4f189951dba174449e49e3924e3fb428e863d0c3e18344f18ed91dba1f842e78ffb02f2470c52d883714cd278e31e860d158a2a1441b8fb323862a7c4f191790596248c0558cb895470164533496380b2258a540c63d14452896947892893cf016453f499986be383a493c63d0c7218fc5738e890c7a18e45408b1b0c7e2b9c3068999124e28948e18179160e279c35387e70f822b2441b851693cf37a46f18ac9106e2a8a493c63d0c722a0458d89272502279a3d5c51b1d221eaa540c6390c7a18fc57386050cea003c75e8a8124d2266275ec6390c7a18fc02c8ae69d13016454041f983f21ef272cc05914b52a0e02c8a829c9f2b942be8aea9c2301644714d239d7a4a3a60ac3fb07b5301607f829a9807101c9264b1188223f3252bc5d30156393a52ac5191f2929463518ff0949b122472c4a37882617947e64a318c7615723d8c29f0c661ec224cc499032125661ea909c9263085478e48df811602fa467c42124c5212e2008043009a03d40c748499bf234942528df28fbf189c38e8791217a28c497447c98822174c055842b07d610b23dcc16d1d111cb61be8e0e8e4327b41d0913489e313c452a471b8cda36c2278c4f10e5a0c7c31282ef053e1c6c2bd872111ee42f446781e503d23b0c4944721853e189438c87210f9219340078c1518221ad42508c028e37189432587bf0e360a7c47b800f182228da278c72d063e189400784f110920a7c3ef87b912611f7e260864f0fbd21263128a5724ae237a278c72d069e003c18f8625093a0bbc5888a571092212c52688df0c9e304494787d50f9e1f6c3c8877d0d52192c32684f109e6294428b84830d6a0a746028d2d235a45f40a0813f2352256403d8025227e470c0e1847501ad301621084a51c22110421a8cbd1c2606840cd80e9071237a410f846c96232c4414f872d001e0c7c31282ef0ca6120c602893111ee4ad438c4c058ca618946088c049623003c396831f05de2c42601c625093a30546088d2d0c9a44cc84291ad027e127c29c802d24163842588c625162224847bc928f18223caa396c72d001e0bbc7048c0306720cdc4984c038e5a430452b472d8e5a237c1778c03067626da601c00f1c1123de19b906a8e5b0a7c39684210c4a1274177800f0e5223dc19b812b18062ffc8358d270e3242148d68141027e46a48998e051b1a020c03d80251ad6127c0cb83b9016a32ea47bc29f001e24843948625125214ec24186530d6e1b0457e81e9119d1cb6396851311ed28de90c89208e5b0bbc3968513146d1cb6312849d066e0a7c0958c031a4e2ffc8359085235a050409f91a90e3238146c6807b02ae00946b591330292127c396927b1c011cde05b9179049a0c6a09cc02500f604e2396ccb703323252159c3e70565130e733834303d24afc3ea42fb8912146479f42eb9e6a42aa122c8cd02f6144417d872d02f6091426182eb16210bee17d86211dc10bee0bd824505f6130e4678d2312610bae1ab82a300b239e473987230e721efc17582e705ca0e0c1c0864b02b6085c0e783f50986000a396c62116210bee1ab82a300b2195496f817f0e5a1cc473b82fb1e5e1e44353873705d60b9c172864b0706056c1fa8219039e000c24484c720b9000e79d80030d653d260bd892e8987130c3334f0b8a323e32739c3271ce53c2626182e69a47348c7a44efb88221e8277ac4890ccd3b860bd8b209cf3188432687bf1ce71cac35190431df539762a192aa9bb718649504d458c564a8a20fc33b083d317e1938d448f4f038c3d34bed81c62fb2008c3e500212c2e036902695fb18bc81d4af58c861a3256fc62b1f3127b63178f0a9397013485949ab879a021c026845c886318b421841478432051a466c05902f62bba462c57d1631225615192bd1eb516a64b78991068224ea181c7810f0e1ecc78185a906051f7e27684810c4a12748a887bf0f62304462f817715fa0bca1b9c68906e61a322adc0830ab5077e0ef82108cdf1754919460381a239e22adc07b08f90c167f8914b1ed10bf608490c8848708fc17e405985460d5c02c817b001e0c14243855b048618945798fa10c061cac7a489ab05f9180e7f387230e721efc17383830c9a) (ReplayFast.packedGroup 6 0x104c17d8f9308a520de20c861e8f5f068465f479789123cfa219c48908651e561fc83da83c3151432283d50bda21ec30e8579224a07823b4c41d019a1192397c5450a861642345c5cf204119f635387e70cf9098e1b18f5b04021cbc13142af845a07da125c2af04960c72324c20505be0b6c11590048c7f08e414487848c731784737461f88263a522cec13f235242022bbc0950061159e30085f9064e167221fc205008200fc16e43cb840a01dc020803f00ea483a182c3a124550b5674b8579133615da153c23b22ad081630f864905aa10fc2768205229a3fc2102c2050c722682102c649087e0b54102861f0ace291a102c6050c7208141e5843f0d160b54324861f001e49a47f3805909da2a141538a6a85ab1da421f86490f2a0b5431f8059060a2a1216ac3cb087e081430282d48f2b18fc32483cb0ed210fc1028605001e3f9c9348305133918fe1e587690c9218f431c861f0c7e3f9c58e8b170c963f1c7b447698c7e10fc1e586050ed2285c76a805914ed1da61e5843f0c0a3e8402c89ff24d2253231fc43f040a003a303c05912c117ae02c8a868b0b012449842d58bd60b522bac3271cf110fe21f863f14de28541e586490c7e18142ba91dd130d15d687c8a10854f0ef42f082a6887f15d431f843f142115d650a83cb0c9218fc30285c90c9e14ec4878add067e3d943eb898722a62ac42098e93139d10fe1e586052079105e2e487971fe10f2e3248417087e0f2a2b3ca510f7d13ce6f48fe4887f081431f8aef087e192431f820515de105c587860d09e62b442b38de902f2268c7f887d708261724327853b238627c47498a2e8acf1924823841689e71924102857d163e15ec8268b010c7e2bbc20b921d1fe1052e305860509fa052c271443f80b22a2220bc2050c722c82149c0f504de0a4a1d7c1b1075d0da602c8a6085ab003c34442d194123b62102c20513260814324863905a2179c1b489fd13410b46168851b0a3a081432486390c3e0b544bf898f129e28744cf857d05950b561af82d10a3a08144be86490c3e3f7c2e48edd05a2146c102898d040a279c4ce420582f60812153c57d0acd08161538205144d0b2e1af91d30c950a9e1028a2505a218e428e851b054e0b2c27982d512c6281216ac2d10a36147431e86390c1a182c304860719ca470c12382d5030a061c2ba883710ea2aec56688730bde379c01883d3082e0e6421f85c48aeb0dac1238a9115362a9c75f8eef209a4524111904a89e7108450c42cb8c92177c1af90911d890a9e46382d10a36147424186490c72187c3058605140229ac53c883714be0a9c542857d1f623e743ca84eb0ed21ebc26f42a78c3e182c82691490af613ac7ce4205944a231c324860d05963fc43e7877d1c9608144f1884f0c9215d42c385850af6231c30f84831fe21f543b783590fb61aa43c88f2f0ca24064168851b0c1618141af864d054e27f427584f30bba15dc0fe82e90286011c0a284e30db626a4779833d051e0e02427c6490aea15f451445758c920f2e7f887d50f220f2a102c6491fe21f543c882d10a36147430f820513f227ec4f38fb7150908163248ff10faa1e441e5857d040a2a121e5c61f0c95081630285ef0dc619244638ff10faa187c241876f06b21f3c3be87911e5e194480c82d10a361474305857b0b0a161c2ba857706be193415383cb03fa08144fe84eb09e60ba42d18143008e051491684e30db605e4531884f1de6034406d81c303a6021a165c8c70c3e0b2c53387d50f9e1e44725835f0c963b1476c91510af617945428a73209a2992533d28f11c5296e85a87d4859728941658ce5143d0b2e50f82cb0c720dac33a835f0d2a383a515c35f253928963248a25144e0b4428d851d0c3e19ec3f187910c9618f431c8acf15fe279c58b4a278c722c32512d2af0cf528762fa863d0c1618148a483d5209a13ec7ea8578918f231c50cc6390c7e145a463c6390c7e2bb4463863f130d231e31f88c7124e28641b08a10943319244fed2af1d89231e31f883706be2ac432485c905a2187c2f2851d0fba49d419f88c685a30b4432485c90c3e27f2168c61f142a458427586750c7a18e431f860b0c0a286426f8f210d2a385c1688fce9433187c50a916109da18e457f4a158c7218fc5764a0f8efa3f82504cf6b1f6127f61af9034939b05ec535498582f62a1a4b1ca0d14323fa451549278bce284248ec3612091232624183a1095922de1d0913515f91c2e32882a30e163ad2345c00f1d5514360bc850c8c9318f4324863f0c3e249c3458a0f139a139e2738ee28d1718fc31e864915b618f4324863f130a1924493863d0c7e181434591dd15d11a2e0bd8a6d19ca0c7c1af910d139a0e042e882871d9e3afc5574649916e1f3c72587d50f22192446489270d1618f448e8fed0f9a146c4b189e70cf6285248ec8b70f9e392c32488c90c7a24724b1c67b1411247633d8a1c916f18f4493861f207d1926493863d0c92091c48e896306d6187c94788b692c7249c30f860d22bd247631e89270d16232432487d50f221f3c3be8e4b123a258c4f3861f148e2bc24f3c61f0c163d9a4bcc4eb0c99258e7f6851b12c6187c306860b2386193496b898a923b18f449388c90c921f3c725877d0c1a24743e6897913c7470c4b1c17906be48b42d18ec4923b23243e78e4b123a))) (q (q (ReplayFast.packedGroup 6 0x12746218c3f019a095c07684f50eea1de479486f121ca07445ad819705d5306e6218c3d18822e2475e810d188e14ac61f83f101da3cec84c800f033219d49188c1a82a303640a88b72987b149c6234c378c1e185c027805309c9301e026902e98032be43394bf1821e3b225e7d13701652ee62598af896370ad48be4a9b88763762531c04d14c5297e3eb86c10afa153a3cac5450a8e1e520a8c15b02c62e248fa8c40819b310c06c8b73007e16e42df85450a8e130475e84c5171230f4027815107be033476440d981b2301a2c7cbcf177115de2a48547007a15da2b4c22304de1e92175d0731679095e1f083f107ca2a6c6204215811a039c05640d98ad23c9c06c858f17e20bac5dc8a5f01d62c6c10a8f87042a163c5f882eb17720dfc60d837d186e0c2c0758a5f02be15a459e825725b6436a58dc0fd01ee2cf45ad8257011602b252fc21501b206842b98b3c8d5f09c47e1458f9636036210ac21505d714b406c4215973a042c2b486cd177246f40af90ce81b3048c01b86170c3215242a38cbf17ba012452f821517e2085c5e78bb902be0df461b86af04b209745ad804d01b20bac01e80f1012600c460080d285d703645e78cbf17ba08545f882170092163c01b8b3d04ae0baa06cc21517e232fc5ee80370092297c10b8bcf1772057c61f858f06fa30dc357825d16b609643588767037e036422384708d5f163c35886c50d5e0dfc12b8c4718362cf48918b5b240e2e741858c458cda0d425e7c52f188d1e4e0b9912084af150c2a4824f217e2f3a10accbf17ba297c2c7803719ce2d6c3c98b3d1d222ee47598a6504ae2f3c12c8215188a06dc29488df171231046a186c49d673a445dc80ff19ce08bc65f85b90b8247f2748c793167a32fc5ee8a5f0092163c01b815f14ca06845e782150aa93a260858e9099cf32fc5ee822f211630dc1718ec3171131160b9922e94bf30fc07780e301d23acc5f8458f87c2163a2b4ccbf0ad22e2436b87b51d7a310a2c7c5430a8a3b722b4c5691d862fc22b4ce89186e05a45ee8049006e16e42e085450a8e0a1c10b856904fe07040aa814f004a31142c7807f019203cc07b83d9177230fc61e815f2349163e0b48e89186e17042dc82870ad209fc0e08155029e00946228bdd042e012401b85430a8a297c5dc815f0b1d297e0b48e89186e17042dc82870ad209fc0e0814f004a03540aa8c4517ba085c02480370c1e297c6208f0d02c2115c35683f1187d297e2dc85bf0a66297a622c60f01b603bc07580d5187e2ee422b85331e1915a67448c370ad2036c07380eb01c22cf45dc8b5b012606dc069456997ba085c2b48e89186e2f7402480370a861514770858f8d5a0f84673858f18893b860b4815f235e2ee276ec58f17a53a261aa8e889dab162c6224ec382d2472275ec4c10a8a151c26384cd1882305461e4eb5809208643564ce787c2339c1f48a9b953630f2759cb5b167a3a560498f889d23057c09648f1811615142a390e511e230fc223844f081e30f2744c60f0b721a441af88c49cf3037c0758b549cdf177c4f54e598a8a1524111820c96ff2dfc02885b90b820dac78a8b7f8c322dfa71bc1971651298e01f85490a8e026c0888030918b298c8ca88c5181d30060e08120963f18642a185490c123fcc16c472798022ec40d191e923062db21b1c5e306c61c9a531d093163e1a545318de78a86151c2888513076d33ee67d8bba963f319c462c5430a8a231458f4d539aa60fd41f98c529aa7429c62e4d458a86151c8c64d2398ae15945f04cfb975a15945e14cb99972319a67cc22b0a92150c0fb4ce787de0fd46204cbf8a8a15248b64cb997ca15946284b7f95e2470a531c5490a8642fc5314b1b845e3aca58ad18f16d12c1e19d89d095f30b248c54a638a862c642a28b1f0afa2be40078aef0a22298a581cc67188e15345ea4a7b94f62f0a57cd0930a86319c6238bd50a9a2c62578c185030e3b22574c1411f6a143c8d1436986d22a52573c40915b52abe5578adf8342065c5b34adb84621cba566c5430a8a08cc5664ad59672306c2128c20959b100c2c84ac9a3222dfa562cb2d175e093c5d54abf84ba2eb2557cf6116d12a8e0d781d6953f0e6c25f4a9b8a8a151c26b83da952312dc5354a838a1e0eca540cf511ec929ee8d08baa819b03342304a79989230f42128b3e94eb2f545fc824f169129ce30786170c32185430481b703663e02536c223053529ae20083c894cf478c5d84a658a8615247f942eb97722cf45ce80e502be0baa531c6951cb9298608b91fe94bf135c22d4a51840a497481c414b840a052c17b425781fe095a41bc4051e251c4641b87e08e131c243884a2786a60c5a512c5b115a928765a48b7f03422f1250cc343068e1fc2009c40300252856288850294134a643e04a0599f2113c71b4a019c7a38ec2258cfa93fb104c7e649fb9dd21e5430143d787f6436426b802d07ad27e611c8efe93cf0cf42e8836121064a4a4f1c4f115dd26a6027805309d1267e316906b21ee4a3a4cdcfab1e81263e26284c91aa525fe22690cc92c70dfc1be8e188aaf014c2ab496185460d5c1008f010c7124c619780ab1fd624c24a7c1bd21e524c61978ff691ef07f485848c79e7218e2131c5e304c50bc62ef823b0ba60bc243dc3f908f921d631988f690e717441a38660909f) (ReplayFast.packedGroup 6 0x2174287886710d242e242ec85d10be01a252fc0bf1a8a31242628c54921b06545354905817e3514058877b81b607ac8e8809324f516460b184f50eea1d342c880ed01d607ac6248bf5078a15a4691459189ea1dec46190e91891079e48280be82a302c40b180bf1a8a150c2a2854718ae03b40a88ea707ee3a0c79084470766130424e84211185054605880bf1a8a315c07681631aa6313c02581e7168e00d40a8855483cf313c02580b1017e351462b80ed02c6354c2a18547239e11045be83b7006e127435986ad03ce1b341069105174d11a605f890d08d202c42c88d451aa6150c2a38a5f093a12ec6068c0b166a2db40768441006e0ecc1fb8c0900961acc35684c90d9a2e14882820d172d29ae08591f094bf02fc48684690a86151c1db8441166924362a185490426303c10e81f7179111a62348c0e82a302c405f81a1032e2df40a88ba688d302c405f84690342065c5b68151172d11a605f80b101ca00d42c8890508d23022484cb7721aa2e82482c5430a8e0fdc5418f2091ff08cc77b48f9965e461c59a48f1921224341de88f891a3013c5f848c387e211ac78c84f4916301bc397484b81d6039459947a582c6056c5c746f9809601245ef459182c63032272c2130f4a2f1a0f5c0ed23f1079e62e9205189d02c6272852f03ce02fc5a880b1159a2ec2058cd45178616445d5821d0072013402185450a922ef41f9884b15222efc4588baf176203bc05886f91a862e040878ec901262b148b68bad163607aa058ca63172a1af42a185470976473c1db8b2d0842023405848b19096472c5d8484b97862ef41f98b690ec62cb407488c3116205845d8884b177d22c62c88bab0ad22eb40248bc3043a00e402185430a8e1ab479386cd11a22e5494488b121a523462b48bad01ea01345308b8105c61abc5db48c38ec62f0c2c885430a8a2b1492948b1893a10841db486b976e15a45d682e317011d8e22090728b2333e45d8458f85a6464a272c0bf03fe13943f9860f0b7216fc30b85430b223c842c745918b7202fc30785bf0c2e150c2a3850f07660fdc2c7c4df08b6314462c8c6118ca112443544038a86151c2018a83250d15fe2a48547009a024c01886170c3206d40d8812083ff46548db41e783fe079c05f84e50a8a111c75385430b1646642bbcc570896313a272cd45017d0d961b288c485fb056417e4417997222120f3c1ff03ce105a22fc5b90b7e118220bc0bf1a8a02ec05f85b90b7e15142c785bf0b7202ec22f8543017e105c20185450b2202ec2dc85c10462089c5f98bdf04fe09744684417817616e42df8a5f08be313c2a18545082d079e0ff80bb017e16e42df85430a8a0eec0f391951a8a117c62b8417920215f447f41e7877607fc05d85b90b7e119c22f81e7017e150c2a388ff09ca15ec2018f43082e2412272c5451202150c47f857d1785079e05f8577017e07fc2df83bb0b7202ec233845f03ce1fcc307861709be0bac2bf42d189763f020f3c0bf077616fc2dc80bb08ce117c3fc80431ef61394168860f0c2e041c07180450fe6079c26f8c5b11fa23ec28d88b1118a29cc34841e7817e1fcc24e88c30a8623fc1dd860f0c2e152426f88fb098a2dec913821303ce07dc5e842d18c1e185c2a18547076e29ac47c842109be23ec27682d089cb0eec30786171522043c272857f8a9e23ea168d0cd168507fe05f81ff05a223c42bf40c188d603043b148f18a86151c22083b300fe02e22bfcb95165a2abc0cf8bb509762be45d842d183fe02ec05f85b90b7e15fc3f98d45156a117c59e88f10976477c2a780d905a123c605f80bb156a23c459e85bf1a8a16e422f8ab7017e35143f98b7303362d0c5a08b5b16892dce05f8d450fe62ddc5bd8b7916b7112c4354b3d956a1fcc307861709bd2ade59f819b16e92ad66a28a5f8b7216fc2a2858e91e302fc6a28ba101762e7c2258b9f0b7e02fc6a285b908be1fcc5d1860f0c2e137c5d2886b898a0b422c7c4611d4d15fe05f857781f2110405c41ff8aee07fa1b3c367118915de05d80bf0b7216fc2a28d4508c23a9c2bb80d981b231542258c4c8aef02fc3f985451d4e185c30784df05d6153c16844178c52105a168c0bf1bce0b422a7c54f17210b4655d833f05a1153e2a784c5098e2e2a2a7cc4b099a2e3a175c16720b10b462a18545156a2adc55d85c90c52297c33041ff83fe011405d80bf0c1e16e42df86170a8615145e08b69006e35142308bbd1d4e038c2268bbb1d1e1fcc5df84df02c2131455a8ab70a72095c59681a7176a19b455d85c90c523fc43eb86c10a9e15fc79e42578a86151c04a8441201249ea106c04f022e15da0ffc0bf02a3044425d83c9010604ea06cc44d089e3122066d0cb015902fe2c780d916e6150c2a28257173a48fc62080bf07ea3b5205fc0bf05d630fa05fc0d916e6095c5ce923f1882298c5ad811102a2119c6238c43019a02fc5c4804f23be460c24e8b3d09ea3cb447840bf81b22dcc5318b5b188611342dc84670b7e11846208111019a037c0e5860f0c2e150c2a2814309c625d44358ab510da2adc0e480bf23060d5427a8b3d001e0b4435d40bf808a15142a487750ef63ca436a8ef3028a084c005820d017e07fc5ee425782a203645b98c3d1882306c8ef850f04ae0bae2958c4684af013c06c8b73007e043c764808923be)) (q (ReplayFast.packedGroup 6 0x6400b804300ee100c2038193029e0bd440783b30c0a184c308843f097e1444406834f0a521fac41383391ea6349a1d9c81b1d563b9c3498817104e188477a401d8806204c203801d00ea006428785110fd6206c4088827067e18847858817029e3b9a00ec0750032005c00e807700f21904321881d07b6205c17a83bd0fd6062c40d83b31add100e01f804321f6100c8ee45c786a244222c8c5c70b9248cc44e45658a4e1a22234cd7d0572363221ec32711b9101e01f80431de240f4201c6050c220f2629384be876705fc407436798e634340cb8d0484e309c443c805910a90d9602c885103d62162138c2710be60db4123807500e601dc03c87171cfe09f40398077053509c643f84f107960914154885a84af0e8472f41eb8c6a19ba0c1c3f725cd02f60c282b123850186071813280ab42141029238802b00540308055171a038c8918b4c80ab02fc00a8b8100c210ec83e401580c22a6c00a806101b602f40c1817300aa00f42bf8e8680ab472402a4183817a0054000839b0c2e18240c18529097d060e00a806120fa02f400a80010736183c2dc86170c32150c2a4860903063fcc16e85130a5214bc2718689118a0d4c8fd8ac9147e28f45268a4483b700041cd8ac8830701848918054817b005403080db2522032c88980550a1e1dca02ad1e116aa038c5fa401580c202fc06d8183017e095c5ca810d03d602fc5ca8061007a036c2a1854901962d44070808f175e3fcc0f38bab1cb20054029879507f2466c0c78bb0802b000405f8bbb071a2f0c02a805f00762eb467d81db002a1a643aa870121c602f41014257817e018412b85731779095e05f80db01c603bc5a88baf0d5e21aa0f5c061004a44a20c1cbbd01c62d4404980b2819700f42a48547180d01860c180610a4a03a405f8bbd0a6a3162030c60f0c2e138c05f80610a5a14ac5e2406183d6060c07380dd01d202fc000839b0b7216fc2d98445177a2e345ae8bf518a615a40658c5508b60182065cbe1037209c2030c06101b6032c7d28ba083d7060c07380dd01d20184000839b0c1e16fc30b86190c2a16cc2a285470c121e5494283df072e11145c68b5d17ea314c62b8c55098e07ac0658ba114c612fc56b8b7683d716fc2a2854713f610f20c1c0bf165a14bc5a440cb898e00042a1810d1e76262c1d0896c817f018400080e501be02fc0f591d1164a079c2b48b471662095c59f838d0aca032c5948183165604341b283c321fe467a1b2c257167e13345a241838002095c59f838d14c62c9c5a284cd01a73cdc3da40cb81ca07ac05f91d103ce2d1c06f8b250ad22cc412b8b3f0aca034c0268a610195034e00085430a8a010444d854d165d032e069803f11a207ac07280bf01be2c942b48b3123a2079c5a38257167e159400085430a8a2994597854d019607044ca40cb8c1e16e42e086190a86151459d831d150a2654065869106ce2882069c0e503d62cac05f80df164a15a459891d103ce2d1c12b8b3f0aca036c30785b90b8218642a28a650306034c59d831d150a1a441b2418383d6039405f80df164a15a45988b2f03b600048e881e7168e2c9c085819504ae2cfc2b2838d00aa018401d8089002a1a743aa86e521c60f0c0c18519168909c61718c3883d72a6c05f8e9503d5095e22b85450a8e103a069c1c104e2034a0f3c40715b505461c683be817f03ac0768e791096476c5fa40b587d23bca000c0bf0fe602fc20180008017084c2a1854903ee2f1a000c001042611a42a1854903ee002a058c0f50d5d002e65f8bc6800311a405f8d451aa602c42a185470002314c00584bb239e05bc5a190d517460bb48ef8b8e801700040f38c4b08d21be405880bf1a8a314c0768c5d1aa6150c2a391f316f200dc87886ad0d7a1b3405a849d076e1084220800b168502d60008b79016247cc23481e70df202fc6a28c5301da354c4868ba3016a095c5a140b5800202c405f8d4523e62de462980ed03ce00dc62e8c4b21e21bc40d081d0800311a405f8d451aa6079c37c81510162058c2a18547000210841db849d09760f2405a885d0d660ecc5ba84c516f50ece37c8163093a2174359919903422cfc2628b44816b02fc6a28d5308d2079c2a38543000210841db849d09760f242c883b300fe1be4058816304ae41cc05a80890ef600dc48686b1173e2d3c36290e68ef72dd45b38b4b08964a3422c45918df202c40b180bf1a8a297c5bb80370d650f2605f8d45016207ac83991d0800302fc6a280b10ef602fc6a28d5308d2079c00086f90162058c2c8886710ba0f2435680691e4e1dac42f886916ea2e7c25d89c090d3351443484bb02de11cc484486996ee11245bd43c98df202c40b1885d00d21dac1e44867817e35142a18547239e11045bb8b75089641cc5a54591817e35146a9846903ce1be405881630a86151c01b86ad00d23c9c366876b00160f2422083b7093a1acc2398a5e879302fc6a28b41167e48dc5a2400b88d202c405f81a1015e002c86e812d093a0ad48da83c880031be40588163017e351402185430a8e164424e83c9076e01c4041844123a2217435680691e4e1dac2358c491682217c4848ba1034202bc089800116ba13245308b8c90bf065c92f485d806e00e401a88f9164d1be665f86f88b2302c405f8d450b22241452f846b0ed6058c2dc85bf08b6) (ReplayFast.packedGroup 6 0x4142401c035007632ea1acc5cf06b103f607e847c857f00e401b82be90030d7c86147f583a607540434359806a00ec21642bf8ede1c741ac8601057d085607382171e6a08523f9c20f0422021401783d8802f005c46847f1802e20da3f5c01714c11f7600b8b7e8f9b005c57847b3802e29ca2bfc0170afd155e00b85568f5b005c4d547ab802e40ca1e9c01707a50eae00b83aa89ff005c27f42ad802e0ab20c7c017031d1e5600b8fee8f1f005c7be477b802e3dfa3b4c0171f011cf600b8f7a8e67005c3d64731802e3b7a249c01709251cb600b8e8a8e43005c74643cd802e0f32018c0170061021e00b80868e37179c3d54705a5d2171c3de47018cb24a7a37cc017080a3c12357c675001d01560b880548d4b0aa4528469d8a32213a2c2c0390b09180e301800080c30114030467d8c5e2322337c5cb0e4119462e588b68aa3172c2a8400d82b2003206ac0f701a905461f18150892f06547444249883a092203ac3fb00e90f3e24b83ce8c7b037446f4631840a400226ec20509b90b6610282d885bf081416f42db840a0b6a314c20522b910c63278430828f0fa40a34603824643aa2f4c64511c91736102912a8b93194c2f445c78c4e44ca2d7c6210ccd164631e873c8b132f8c0004231802e10241188f248af332bc872401b835e16aa006c1090259001e21287050d7a02bc003800d00350b8610282e0866b109419a453782b2042426683bf2381115e19f845689d3058c32642dd840a0b7225ec205097a1a92261c09324e1128e00b8c02893f133484c445786720cf445e43bf8d8e1d447a0800d077d10fe2a684a51481100e1c683e3074d0f2e11582cd22b640c206ac45701a90ece210838b0761062608b81bd03110d9632d82a922b10d3606885f506d63f12103c0170bea19141ea85790c061da41038edf1efa053427443438a3e262219ac0e510bd0cc63c88f2f25d20b942bd8d8480870a7c021432d9a720684664432b805200b40c842f78e5a365a179c3ed07450a6e0de8fbe853305740a242498492033c05042638e623c0c35387db0a16166c3324209a5be1ccc6ef407781c6112c062407589ae436401683da806718ac7d6922c803700ec21283eb1f91005e00d80170066171a00dc3cb002d00662e18444802f005c00c88a8802f208401988a5108a01dc03a82f704c6005c419801b06de215487c8059065a227443c863b0b21006e03b8017003608244198dbd0e2e08044514263802e0d7441942538912142a128c357112907ae0d08195190d01ce11f8262808718c4820403f840218e2019c1eb113a00fc00b807300ee0a6401982891055010632985ae80671444289803310f20e8443040338066010c6f9403380321a4c007851110fd006600c81eb007e00cc3f287e10fd21c3439586a906c22274128804110aa442411f882b063e3fe42e6880684a3006401f882b251621141a49108808300fc42a884500820cac4034019803222920c9c19b1ad101e61028e6c80830a84731403f802e20ca00cc019108a18b401f8f990f9e392c019c0170cf620ca00cc0171066179c0198879007e08143378019111100fe4158033002e00fc0208079040a21e4419886104a22274314833110aa39b418f828906c22a0203cc033002e010443c883310c2211411c82510672399c1448253113900ce0198079107e0ce414f899f100101e61af862b002e01d4039807700f214dc14f882d20fe1fc2019c62b002e00cc1e5882f20fe1fd2019c62b064e4b1a00ec5d31df100665888892802f007400b80190c4220ac019829b02f621341e5819310750a6e415801900ea01cc03b80790536286414d83cb003220ac1a3801d02f61fd214dc033003200747b287d50f221944415853b053618843258fb90c9a45442bd82f30f660a7419a843f108620f4826883f0f9a20e219ac07500ee0bd2179c075007e010c03b84a1093e0bd4695429b9cce0d0c7954033803a006441586211dc61f6c35487d50f223cbc19e85d104b200cc1af864b0c9a09c47a6838307ea058c10f828f0b120a943c7804700d100f61af87dc803320ac00e8019002e21f401e88591d96171c423403d803200f41e58846807b006400b887d00ea01dc15a833505ee0d4c312801d0ca200fc0218bff1c02349c25284a32485006600c807700ea00f415a82f703d2010414d83351b5d0a6e020871a807b00f48848844807b00f4422834910a900f60bd801c803307ac00b887700322104884834906c900660f5801710ee01d403b82b505ee07ac039803f007a010403b8803025631c468c824f0536347a00bc82b0766005c201863b0a22227c0f482050986202c0558075007a010403b82f31949005e00b83b3040a130c288807500ee0bdc1a69089007a010c7048e01196e14ac2128e02802f0ecc102860d0a220d4c1238019002e3ecc900831a8767130c2e4867d0c420eca33ec66f0a22130c00e8899111e146c244869d10b219f496a880a8d3b007428888990cde223c28d85c907960d7c4238e65211e4ba22e4c5110986172400e466f807e010c24884f7097d172602180410af636b444988a51da2293444e857d11462224826886e8987143c4304407999e38d42128e3e87970aa41e54403840a18dc423427186be0e0200ec271003a22a21d9ca5b1f31064e14f84c2803b007403a803f007a))))) (q (q (q (q (ReplayFast.packedGroup 6 0x21d2383c91d0e0e107a5bfcb731b292de66858c9503363562420c66d1077210441d437986fa0de2420c841193e068c63c4b779b4a2abc2598d3893f727ec0e347958c361e525b9cb731c0d2a7e3048617153e0002222c001073611123cac79506392dd601b803518e522fe45f8d9296e70dfc6e84b6d9bc233c412e8dc2825b0584096437986f236324b1c9631bca0dec6f74b6799560dfc65b4b5b9ac60dfc6b548bf9c0a0dec70640cd811603321dcc1091e750ede1dc83b7010a486a437c86f117d0de66c383791b01026689180b71bb202642304b55848a2a225a0cd3d199a06846d44b3f9e92239a59ecd7b199a066c69e4b3b86c2393433d48eb922201644754b35a00e32c43264a8b848a2a2a3f6c021003e062c52887ec96670134029845c96630dbc57a4b2f94fa3d6c50f47c183920c2c0e146639d9a198c3e78e4b0f812cae355912e96530d6c1b089fe95d308ec89e42ed80020e6c5e98bc318ae2d1c5d382ed172509ce5748d2c84d309a413985c4964f33d412d825f19c5034e1f280d2909f0f94427419383263492592c08f0af12c6e1c683e307852ba60d08cbc916722cc69247b3821a467a20ac4152289001e07480068af303b42bc41b983721eca502c16f15d10afe31982be868714741a14921866e41b248dc1592231244e07c8a048abf18ec2af443787fe10da410c22b10411fae02687ea879f106c1e7400382ba000a31fc35d0c7d241e0e48eb1022e00c247ec5bd08c10bde17b8dd4861b196c18687cd0c3920be483882f11fa147c48949079236248428c890695fb45f40e24a6186f633b2502d1a3222528065308d8a90b7216c5028a0095e3038c0778cea95bf45e40e14adb86a20d9a56bc0e701d237da55fcabf0d190cb61968da4959b0bbc14a88a291533d5c42f88a91a0d2b161b79269157f1a3c309905490ab112442a4ab7834a068c63e4ab585f20602539ca73032e065463848e9845e3dc2459c1a1196922be4598059115d22fe62f88bf067a23a2557c195034635da0f5c1eb1ebd2a4655f8b509507066c0ce8cc891530684648489f9152227a4d7d08d067626ba451c8a31ba92a068dd8b7694f70c641a84a619a4a06546b4448b83161cc42454a0f94c2283c63781a51a4129866c18c93034e342220ed1230be211847b7841d016d283e0d081a3195900662db8018937b0aa439b486f864a0cfc19d89bc9073298450741eb94f607ac0cb8c6e85b7093406b42d785ae0b6a419d167106621ba16bc83905ad21ae185835090c305c486a45778aee2d8a3e3cd11034e326a1b3c86b06ce21843e38cfe94f707ac6804a73991206846814a6b864a0cfc4b34a6198f6331c0d08d3694bf068c0d28c7694b70ce44744a51955e2cb456f8b27032a2caa522cd1f06fe349a482c9051b2128fe64d819f1ab928f628c8f969443425416b4a1986de0722507cda31a2a069c65049fba4b207224d5c35d1b95267e0188493073126566c88e0b06f6380a234c4691a1524360b59258845308a48f5829491932324486420f8426083c43c498b8092011c6a048c981d62322486c8c901de039c64d43118622187247cc45d07f623e2484ca7b158a2792245c09b08c104ce076804702b604cc245489981e2024c44c90c491bf011c46f49059c060dfc6e648f98be2118422e841b07b522a607588a884d709ac14a489f913e22a2472c6590d060c1c30e489f81de227a46fc049008a334a0f9c89d03e6060a421c04d108523766b48cb5066a37ca468cceb08b237d2464c8c901ca03b465948c9992603a46c448bd86e2072245bc04d01e2021a454cfdb19b233a2452c229045e0b72451ce0906fe365a44fc0e119b9227602983f7010d226e08691aa819b033473d4899a3ba035a44ac16924b1224e6d5837f1c5902d602580b48da3057c882890d0da200243a483a2911f1ed483c8128888b16cc2df844482a3112c22c86c902a122260e085aa90ff32740cf8d5e90fb12dc8ef487990f2087c10b8dbe90f336d410c8dd290ef132487090ff078921be80f803090d70d9c0d28c6a85cb08041724869815610b2433d08d11ae0c8c45e4861833a067c63643679ea60d9a42fc197032a31f229bc44f0a6d21761f284490a6d216e500844d089233da003c3eb000d064e0c98cb48b27162c1fe8ea70b2521661c88e9c8abf0eb42af44cf8912133c17d44a382e6040425144f9892213e425f47f1809a1fc242ac3e524a121460b081631a15213e22584590d920f02426c3f502c61aca425c44121a1205e19f8a0f0f9e205a423c9bb00b2273a422c51b1ca11eb60bf8964818f031c3d6484381ea021a420c1a7034a344a41fc47908ee021a41ec5b50b6201340298464905f146c28e88fa8f5f1ebc64c8d99034e343a3d7c7af034620ba41dccc51a6a06846d04041865e010201cc03b007200d46534191a47648f40c840418476174c02047af8f5e34ba41cc2ab03ed20de0d18ca290670ac40c28316905f343c0d28c74905b069c64a482b87423e6c57e422d845a08cc16e48278bbe40b2410c2c703e910de21b83b0903b0d7c726912e8b3f168c2cf8fd690370a2450148178cca165c75b481386de402a408c1c5216e070a17fc60105fd203e20891551f3120360bf8301864e0c0478182630fb617e4331456f8ade3a02405c6531df5201e05b80b9004a) (ReplayFast.packedGroup 6 0x143c55440bd806601cc1b78717070a477487d87dd048e02f47728eeb0c0a184c308831f02f2061c1e4822904fa188483187d70faa1f3c3ec875b0f221df43748ab9111a2bec4ea8de90ba2192c56c8fb90af60af457b83ab153109f6244862120c6203c3ea87cf0f221df417d82530a0e10349378a8f1596175c7dc91b884532bcc18f85f30e2e19d456088971612277400783bd0f522b743e287d70af615f43cf8b050c7207f413e822903c6157c01843c980e600cc1c283531dc9039e52488a11106039a1c2c03300e60e14327836f0e2e0f2450b8ab915f62754209833f20c614f42e892a687930dbc38b833f20c61f5c3e787130efa0bec5058acb0c3e27121c2ca1f13ba095631084e6824f2434908927e806700cc590807304aa00cc1e481270552470c0bc8495070a2aea093c03307922b0c24a8abb024e292a24ac3c9006628dc567425580660f2412a8b20868b1e0c286425595862bfc96089fd04a9049e19b812684ab09544e3403387921a54039859b068a00cc5808ad105f61a9c3ec8ce5063e06ae84389f0806701cc2ff877f0552470c0bc8ce5063e0dac4e185d1210e1f3c3be84950356168c33b8033155a143c8bc8e7115190d16039859b06d6091c1e485c906320d4c22b817916023ecc14e865309120d1417d86a70fb214144064345891228ec4e485d10689203684389b68b930f243bf85ff1571166e1e486950b362b444068a1b13b20a2411c85d10f521f5c2e4829517ed20365e98ad08e230cfc831461f86ba178c812459b8bfe1dfc50389e7138516661ae8f448a0b1f643168fcb0b321d021e4cb0d07922c3a229c3bd0ec21e7c22988f70c7110c682d862b0faa1e4452343c99582252c3f086a307921ea44e943c9867e10c2142c5190ca61784142430386063e2a1c2c711158644ba12ac33b09124b045068f5506c208e414487e50fc21fa438684190d520e14282859b04aa065c73a42bd815610b40d6839b02460f220d5c33f0cc617fc4e187a90f9e392c760412788260a7c897881d0fc61f8438e84190a0a17e415e81950c3d039e285860125d2394c15d82bd07ea087409386b3039e06ac07383888f93003c54a45a7801e2aca218c9dd161a2c3c56086210ba2169a08ad0d100f627ea039c1150f2e01cc383869321f617c42898fe7150a1a3c1aa8a5d137610c44ff470780e62a240398a770f2e045438380730a26144440685f50132034412c844714ba29bc4dd8a7d090202ac28d884514ae31a43c180e30eb603143e4928c901b20dc4ff8a6f165229f42f3880c906f0a5452c89b91036146c6fd470780e629dc08a80730e0e003c2888a708e0f04543cb80730a261c1c2fa809914fa29744dd851b06762eda383c11500e6144c53e851b13fe297438389ba8413109471940738f2e0454122807300b2144456c40738d2617c4289868f06aa3f9c87d883702fe12241928209137e280c552881b00e520de02c88178a222b72181d255083d01062088041065e0c0a3cbc115102e1e5c34990fb1fce2a1453e8a6914ee231c4ff469d8d3a43d23cbc81714d22a2453b85e50a3e19e43f084190f2e29f240bc115048a1a4c87d8511102e016441b47a38f46107a41bcfe717ba2b6240bc059156108fe11d823f13591a7635387e71a3517de3c0871d10e90c0e2fb8302822b045434e8a86901b146c33f428b82fe0a2a34ec1150d3a016457647cb8a5e492234ec1150a1e0d5c34e46ab9b4a33240cb8d768d3b2bfc586869d1551195620e83668b5b4b1441b832c8867477c454407588ba01d40e14371a2d612fa145c3570411045621985ad022a0a2c2878621067e418c3ea879114de291c53b428b822a0a2c1b890fb0c4229dc52e8a7d0912203c0bc852f23b10a2e08a8447067e18844ff885710a6297453e835d1caa10443eb87d50f9e1f6c3ad87910efa1aa4326838107060a2c85c868b14ee065c1294115822a0ccc33a86ab21f6199c831800f0f9e195456941158666143c33386210f9639543e78e77022a2bca3e5ca9705460d5c0bf82908d57199c406469d82fe2eaa2d6c69d16022a241ab85ad15de2c3c0bf84890412143c555469d9d5229dc1af8a7d067e146c35545ff8a36122440b4285877a14f42448f3f0d3a2eec3c180bb046e1e7c5bc82848acf0cfc59542638ace0d6c13187cb1d5a0bfa181c5fd0bfe0c0c285477f867e198a355c6ab0efd2f7e02c8a9488672f7c5438acf15fe10cc5864bdf97be29dc5798be182fe18841ab82a305212036579880d142d2f7e3338a7d14d22f4e17d833f17a5231e17d8201118d199e3108e730aea199c15183570e463c225eeca1112c22baa5e9c6a70fb2418a5d0ce211c3e131c6a546559cee0452219cba1086516b61ab92b88867146421945a78bca147c7ee44318bc6195217fc2ff0b590cc614f8330868b18b41a2866108621f3c2d390de97a30aa41a48ce50e6e0a546564bbb88263ae417d4bb7815633343368cc48183038c06047099c5235442638e2a8cab107c384902486071954181443382fe10ca5d6c48925a92de60fe863894e729cc5bc4bab891208225d0c7871e0604525cfca0f06f21eba5cec3751a75217e42f8f58906f069c41b40199d0600625c8d1d517692e2e69c8da5032a35da5c4c29f1bfd2e163368366948b29140ca8b5a923b3ddc6c548758542)) (q (ReplayFast.packedGroup 6 0x14bc00286431dce0ba41b78685069e0c0c1a28385012a1594321849909c50e163218303066e0d3c177827c868b070c44c83668607050409f908516150ba62978005246a190c38b927f00fe149c9394285a2ce442a133c325135d09960078a428483389c2648d4e80330d744fa4005800a144c00c41279a5a35c40cd8cbc800b001400c807300661a4c1b78ef1157e0bbc0c38511024e14a41d782eb052a385470b8d4919de383c6ea84c704be285a093c1270a72027c2ad89fa83f319b46ce41f18d8e39ea0ecc325067e28ca09cc19716cd04d6757801c818b17cc14240c39eb63bf4831403380e600cc1b78693249102f60bd8a7c817713142668d4c81330bbc65e40058066144400280bb0132104c05e85e50a3a3f3434e8ad8817b2bbc58082fb242a1e0204cc033000a144c28880bb013228ec55e84ab156502ee5608b0f15ba293c57984ed03f2394a04cc075156228e45478e5120de1e0203ac0750a3a146c55c40759582147c579402f816e04e405c4005806601cc03a83490552144c6728737052a0014959907120a614440df81b3144a173423c88a30f3a16b2002c073006601d404c834919ca00142888073006614bc0c381790692339414a82a90a261cdc2e6850104820ba4507916b1382218486a866b0a56241403688c9017600bc0df8134805f055c03680810106111c46f845d018602f4237802f03b207c41ed85950ac621e441886b10d421b1437f80c50406337a05dc1870552179c1b0867b0fca1c4c1338303017606fc13282371d3d0c0e0ab806d0102020c223845d018602f423781f10b2a21e44018f3c85d30c0c174424196fe1e7442041359d3e459c2de85c3017a116a002c29505520d2410285130e6e196c88a831b0a2219ac295852f0b7a17042e1824d1666116c5c29263024602f409d92390c8e15b47d38135000a07be6ab8199034a321a09ac2bd026a28445118a171e66287a09ac67b05121f8c4f289cf13ba1dbc33e40bd840a02040b7813505b200c40fb83d1213902661a48ce513e60a5415485130e6e0264959907120a6144439481bf0b9a06cc314883d144a07bc507847908ee3a6c45140998a22003c1a48ce513e6144c3e489d101560cec5e84075806601cc120809900ea02f456683ab051e0e22181c289070a277203ac5130482144405e807513e60a541818345075706c40c281b322ce14b45998a250e6223f475d43458a2201d41a283039146462c5074099863e01cc0198241017a0c0c04c81cb05de2cec1748e168713072c05e851300ea0e2428891ac87132cf459d82e8857b206c4df409980e600cc289807501320c3c1848afd115102660398033017a0a5415e8098870b4ab41acc28913a9026632d851300ea22a48be87c105de304c8b885390ce2115203ac0990bda01d2181c073060600ca1a2d1ad03250c0e12080bd13e60a5489c42bd86160bbc17b427d996e3a846c64255838a45f45c24241857a144c32d86470cda09048918dd922f202e439b907d08be070c03d860d224d090633680bd05de0af42898255104e0c0c13e85bd0b860902181c295143e285c1748b1116e6269c19d8e3885d3287c28d8a16857b17b417780bd052a0ba42e1866d04aa0af4120c29505de19ec12087e50e260d842f3852b0a5e11845bf80bb0a3627e44ea42e9817a0a5417785ed0a260264336825504fa0af650f8a170a3614bc5bf427d852a19ec3f0841904f90a3e19b833b136509061209281066e26c213ec5110a5e16745078b85051205e44e789dd1bc626fa12ac29505de27cc0078dc90a222c1a120c7c313b908f60078ae080eb41f48918dd922f201d429c403380e600cc0d5836f0e2e02f414a823d1f0628b458e835d0402372c8068db8847b01cc01981ab06de492405e87170cea111c19f800f01ce08f4514862120c61f5c3ea87db0eb61e443548a17135a20d44188a110c9619342c1858109de143c50180ab0d1642e479e828f071108f619f823d0c42418c3eb87d50e261e7c79787910bc60d74100864d0c3e0ba42b584c913a908f619f90630fb61aa480389ea81cf287c19f80e7047a1f5c831423d8e26187c4ee40e784aa276a00cc1ab006601cc177801901ce0d4c05e8f83052a27dc19b8dc881cf0dbc17782591f060a544d54019835600cc03991530c260dbc513817924921c5c33a8447001e0d4c05e83150032408c0738a1f20061f3c3be8a030822094c50b40e7867e09f40738aa520c61f5479785991469039e19f85cf082239543eb87d50f9e1f643ed875b0f3e1c743c8877d0dd21aa41ac8ddf0a12094c2fc85fd091a123c291878b01ce178c4058241047a1a6c02580490ad5039e12980e684fb0cfc83487d51e5e2c242cc8a4e803311d420a841d003108a62e9853d0472178c3d141ab80e600cc0d58695017a3e0c14a8dfb164228b433d87e90d5209f428d822913ad09f64ef8229867609c20d5c1ab00e600cc05e8229143e17fc50b422984fa08a20d5c03300e602f4517833f03561f6c354900713e109f62ff827c817b0dac0688ebf017a0d3213ec9e713a908a64f389dc817b16341118c0513f500ce039803306de02f411490fb15fe3e0c14a8b0d159e28b428c835d1bd908a657f836f0e2e19d45868489159e2c7420985190bc2003c57682290be6091c7758453068908a64f78a2d0606) (ReplayFast.packedGroup 6 0x186430b860f153e15142a3812109c6032c2b6c1c308be0f7c2a789810ada003a32ac22f2151193e60982c985920d4a30dc4450c35191e609861f8592427c502461b953e145a2a6c001179a1534616460d981e08645eb45058bfa14122f1c0010a86178a0fdc5430a920b4c0fd450580020e6c2a185048c0720bc632437f894a1b42127cbf9178a0dfc6184215800200ec6128b9b0b4e2ce45e68beb17b60fb41278049042917f6000839b0b6615241158c8a8be7186416f88668bd702fc5de80ef175d178e40287fd07421fda2f0c54f11691766000839b176a2b5459c81491735169e5da8163184916165ea858517c90f4e612860316e109fe2dc85c104fe227c2d685c9000200ec1e985550b4e234a2ebcbe704362f2228fc7a50a3d16562ca8c0c8b9300041f583ed18a516b68f991d687a7000401d889f07a62d4c8f985548b4f00041cd8b148b472f048df8b7a8b3b16ac3e68c4482a313240a84131894a04c22cdcb4f16a206545a545998b6618242888c008b2b058c5d8457b97822e940cb8b448adb151c2a2845f07be158e4ba834381b20d0c5b0413996a6000401d80bf02721acc3628c5b18a643945af455f9da225b228fcbbf02ba2e0228ac049008e2e0a20ec1ab1d0d06765c891d5172a06745b4419fa3da1074596819f17291436010806d02750d1e5b38c94865f0cbc1a389668a0b2c0c53a89e485bb229484d82dc89f32c0c4cb44ef80e222c216dc35114f60aa48e182da893345ac45444958daa0a62126cd791b4e065c665424b86a229ec125824c88d312646a441ef83de33f20d3d1c5165a2ed40d38b68882b2e2c23484151a2d009e013887f034a0664647448d892a1aaa22acbbf1746065c5a143958ef60c721c2c833030e00c21a2d13b0c9902d610c80b4824f427c05c400585de001207bc0f710f500661a28384800b115400c800509820e5428891ad024e06bc0d882350a5a1232093c01908aa0e5428891ad024e0e5422a851320f90e561ca801908aa14448d482730957144c8bc448d9c2e34b46a48cef197a384c3da844d0116038c7344395891a006422a8395091d123600c848c89330b8c6e04495892a4b0c6b0449583320694648448f9b2e35c40cb8cbc84e709cc6cb445586a6115400c8e08891b3dd46cb44778ae6114a0f8c52303e21e32237cd31198206846ce4469955e06746b04453865a2adc65181a71a2d10fe24883f907fe137c30284f8882b066468343db94fa147453443d395222eba130cb271bde36ec1308cea872b00bc28a839487930f240d2819918fd0f26640819f1a7d0e6636c8298872b050409f807b25210de621288c284fb09f46ee8378849b09344cf4345868a068c48c4379882a3632181cca91a3a06846bf428f8cb6499a135c31710b220ca12ac6050c16138a0fcc44d1be1000e023800283eb17648bc41df89aa3d2a09cc7790d6213d4024804519c100e623583f108ed009e6cf83db1ae9006609c82ef22fa006434a85110cda149c23780390a5e41cc8bc80b701721dcc0e3802900fe0ec4013836b04ce29141e44027817201f405b802703ea1dcc1778a4508d246241478d82827311bc01c852f20e62b7a01cc46f0032001429786950a22149c295866d0cd619a412a8039009e05348be8b8503f206f40dd818722ce1e3c00c8695170a459c0c38907000a0bbc09c92631d3a3ecc14a8b9e8273459c3d7869510820bbc1e791c703f604e41e9858b107222fc0ef844d14c211a466b8cd1087e336a0efc35f0b4d04e674e83990b860c5201cc00504aa0bbc00c86950cd219ac336852b0a4e1444297846f09c2498c13591a9060616740a081c307a2445438a8645049a16340ef807b02ae471c0fd80d70b1600e4223820f11920bbc147813908a6262c90f846c84d7006434a8527000a1384029825505de19ac33686570a5e2e140c281870f9a09ac1b582ef052a283c8c4833704f909ae27080530f5e07248b38031072a09ac1bc8a0e84ab006434a866d0a2214bc12a917d170a06f43d7913106be003a12ac0190a4e001427086950a2214bc24691a90606050409f825503861914041802d216e0f62246c2ef04ce006434a866d0a5e09f2237c01908dd11de1f583f31c610eae1d58d9e88df144c34a445786be3cc4760445588ae26d2229c3f107d6386a1e4c3c91a1907e60fc8a5f0f8d10768f68bb4882b20b468543db832e330a1a2cd030332342a0fccd31068a07e21e8c3d1147e06640d28c8c87a333046b9819703f10f266cd8d9f094a440c6ad43ab9a660684661413982722d6a1a2c1a11981006634980050c8600648a9852f069e0d1418185f11e2214ac28b88bb037e19521a2c0050032190c8a9834f1e2214bc773917d037a0d9c295841c85d317ac576426593fe016450841d989224b8c914401980320ba433a826480331a4c002849109ee48a43218ee722fa0ba491a81d9037a1c5c3f982ef13ea00647ae8a5283b30ba4297834506de0d3c17781d907090ba6349835305d10e261f886b285d30cdc00282e9071206f40dd917d05de14bc33a84c10a4e14ac4ca800f117e21441f884f51c0e33b43ba844d23090e26174917d05de14bc1a2836f069e0cdc1c2cd6b1a4e06546c643458a5e001432187170d22071c2de889906ce0d3c293852b063a3a74306861b1d4e12fc88b851685d3))) (q (q (ReplayFast.packedGroup 6 0xe4255820d10d6072427c40399502168c226859a802f15142a1858b00020e6c5818ac6802b00041cd8ac903f63972005c37b1875001e30785b90c2e16cc30480070a22144c005852f20fa19cc34480390b1a48bc00a814123be0d24271870703fd00562d986090ce641f42dc860f0d1200e42c6922f00020e6c30b85450a8e00540d7830d0362076c271870708be23b41ef88f114f1005600a820b02ce41f42e08619007248bc0dc81b5063a1cf40a68072802b183c304907d0c2e186430a87690b661824339907d002e00e2005c0070a2200041cd86190a8616cc2a28549001614e4336858b010a477c00a90d5235227040408c8b05b1005600a85450a86162c0cf919918ba2f0c6318b93174e131c84c40858a8a150c2c58001034e04c200bc085002e0d2a042c619114a479a00bc6190f760a52005c5130a2200041cd86190b6615244039179017201fc03e872f1916002c3368737033a17cc1e9400b9826425405c4007800e002c08280850036005c2df85c1014204860da85aa820b001c29780850c9e041453185470a8a185c30784e308be0f7c2a785b90d12231410787cd0ac50416003852f010a193c2e086190636083a065c65518250216005861a8073150c2a28c130b161412005c5c100721864005820d0636001c297820e801700e400380f90b7214bc30786890c2e170430c84e30016460c0428315031a15fc0d5845f019502163c98c128017001c29780850015032e2dc860f0d12180a042c16d01f2021483e4039800e03e429785c1019600e4106816703ae06dc53d40cb8a5e191a01cc6170c1e138c07c85b90d12304c20e820a8017185c30784e30b721a2446285c9000218642a285470242032c22f83df0a9e002c06c834316be2d345a581ab0212129474c400b953e00041cd8ac91559001e2e48039001604140b280070fd6084410a80070fd6005c044917d0c32150c2a4816f0b2a0b64157813882df172400387eb02de084210ac72702df170430c829b062a21ba003d1df093a005c00085bf0b8218642a18545033e0c6c050816f0b1629942b48bc710de308459c85a7000d05be0cf91df093a45f430c85430a9208542ca82d91bb60abc0b742158b82186418d819f230e32fc43782148273466409c421180020e6c6108b3915aa2d6435d8c2882df18348cc800118ae001c5a341399786315c631857916c504160058445007200041cd860f0c2e150c2a285470a3e138c0b2821114c6117c1ef854f020a23bc47d891514f203641ce83a116be2d741598b60820b059401c800b04224654082872714ca1864304822f214904162a385450c2e183c2718a6308be0f7c000839b0816153c28f8a6714c604142a48547022200c404485c900020e6c2a1918702de270474d89090e5a127410981388423147c2e08619063621bc2ec41658c36002e01c800b0422477c0b2917d0a1e09fc8e48b1e84ff005c049845f14ce043c30786170a8a151c05c807f07b2137c95b42118016460c01c86170c1e138c30c85c1063615142a3912308be070c1ef854f127222d44c4895f065e05fc5cd420f90de30c20cccbc5186206645d440858a1e2f3a005c0390b8218642a185450a922a7c042820d033a0c6c28b84210016162c7f982df240647ec46c88d7087a1532005c20d033a299c2f5820d0b92000465f912d0016466462e8bc316fa0dfc5d3420b953e00042a185450b1604c68cc8c5d16fa12944874085810a1b2c01c8a67007202141058619012a04c42fe82de8417424c53341fb8a8615147274131a13e02ca042c0390c1e185c30c85450a8e067409080cb09c6117c0e183df0bc100e629c8039010a04c42ce85c1002e16fc050888914f504c629c80850072125c222831f0a2e127409886550a8a150c2c58e590c1a0bb4143860f0b721a5458b90630d221f6c1aa8f4e8263147c2e48001059204c40fd8bc318ae2e9c9668b4683f7466422a857b172e226c71b8b808263185c30784e30a3e0054000803b0a8a151c2c792850bae46742a786a10d661b545df8b8f0f662e8a042c61b007314e401c9183010a1dcc74a850f23be082a042c61f0b2a07ec2eb8085002e024c00b808923be127408781650bd61724000803b0c1e15142a485ab0d2a054c8ee84c104222d4c09c86b3177d02160fd861f0bae17ac098850f0c1e082c04288990d29021621086170c1e138c28f85d70bd61724000803b0b72186430a85450c12111c7d18397010a465c28a86a108da2e5c36a8bbd171a314c85187b28417185c30784e30a8a151c2b641318c2e183c271851f0b92000401d85450a8e41cc403845f038612741ef919d0a9e1acc4ba80d916bd00e629c861900722994365835305ba19da01cca9f0a7204c41058517084208341a885c10c320c742f585ad153e1724000803b0c1e150c2a285490b161a541b7903d042247bc1078b5300d21dac13f800107362a042cd85a3089a00e2105c5390416125e30785b910d61a4434a420b8cee14e2098c5390a92208409886170c1e0834271854910422a7c2dc85430a8a162c34a86911ffe0c2c0df88bd00e6082c272851504fd04c633b8cbf0a8615142c58bc72136021417782b5224615142a1858b197e17ac2d68a9f0b92000401d839b0c1e185c2a3845f16a60f6435684df23662dac36692b7092e041c0988ba28cef) (ReplayFast.packedGroup 6 0x143c08a800506de08141548539033e190c78880e70d4a1c040bc831f08fe418c3e7877d0a16104c0078ab0833f19d4019800f15621c443e7877d05f62b6208ac0190a1e045429c413f930e25f47b1803f8f061e7c4a6899d007e263209bc32505fd047e3038982823721cc4ee4119a28e2672073c20505520e52018c5df1639006628b800102ca006407384bb095e12e401886430e02047c773829d06aa050c49680c50c42197c39287d4806300640188105925a245c0ff84890b5e239a018c0e702ca006445c892d0062240c48b88f5147a247a018c36f0e2e3a0c8a9811b228a184c0bc840d0b860c5418f80310f9e1df448b8253123d03162e788f480f3247c4968a4d122d00c672a88f48033145c00081650cb2039c25d84af0972006400285390062190c9148701023e3b9c26e839103061a140de82ad00f2025c2ac8351144202e203cc00109ba2b6a018c005097601cc01982a906de041401881c7062e0b6c84a8a7280630004002807306de12bc26e864109760aa43408033093a05e40c28187072601e418f830f051e176c1d685590062078c0fe81191552031458641198066418c3eb87d50f9e1f643cf87910efa1ba431081c903b501e60c280790c6207ec142822b03ed006607384b9095e12ec0b280190c8614e4773811f000204dc3808119029e01ec09f80b915b504fe18380b906cd04de09b818c823f1c5c78881d8803300640b28a6b1342418c4c987d70f9e1c343be898d033e25c200cc0e702ca12ec25784b90a722684000811f1dd60064107821509ba0bbc5f7813e842b19643098681063a16dc05f420f86ce0c7c83187d70eb60e6c811820e8033000434188e509ba0bbc00c411b8be21c5c08d8e830b86451208fc11f132625f44c68a3d12e104de00086590d060c4208fc00102f219642f881370562047c74286831d06451420685c3062a0c7c83187cf0efa264c129898c808305fc020421185de00648bc827c841f25c44a08869132507de1d681f6841b1cdc1b3420b845a396a0a0c46f07560c0c10b8388827f363c69481951ad9020e09f8141005a020c1d841ff8cce238a0fdd167070906b60d682cb0c9a160435941e792de1dfc4b441b98002124476c8ec50b4a17944bb897b0fa619144ae8ee709ba050c82b8950835b160c32541a7867e250a09bc7b70915039e0008517034e059432c80e7123e23d449686211f321f5479781370c8648d477388d502860d741739057053a40a446d41378c423e643e7877d0822245c52a8253120605e433388e706de454c3ca81c50c0a0dc2073c001000a08140738b0d155203142488643246a1c0477384dd145a395c14e8143150e0b9c1928f1b04850316208865300e62bfc019836f159e1c5c4f78b1d0ba608a40628a2c81cf0004002820501ce124432192351ee61c0477384dd02460a740a1833f20c61f543e787d91e5e39dc3748b2f026e05fc95281ad140602ac4d6413793fe0d7417340e7800a04dc0398033055206e40bc80e683b72bcc56086391611039e310800500e60dbc811865f0fb21ba43e7877d0faa1e4438b8033040a12740e48a9d13ba0cfc07380ab23ba06b43088123097d072680e82531532222c44389d515f6391c325864d039e160c426417b82f6297205ec0bd161d06e61b787171dd60c5c0e38319242e170c12541a7934222e44c986210a2e05944b885cf067e19843eb87d50f9e1c343be819f131a190c77385ab1ee6081431d8957132e12d44ce871706aa0cc20cfc41104a62eb40bc89651dd6253420f8940833b06745878ea914f9067619f819d16563aa41af83db14ba452472a8edb150906765558a89054605fc14583570bf20a420ccc9a3132626840b7c5ff131902ce0bf80b282cb1a5429c414d801e2bb209cc8cd14dd04c62788910822b1a5433a800f130d04168398115038d040e25281ac81b30a547c1891c819b179448140cb801e244205fc001215902ce19382628143101421f408581ba0332040c26710cd01460918366807316842cf401787ce21da00ac519099d002e317882a8003002c294800b000214bc61b84ef00a6014402785450029002e000806d00d6007c037807100161444289850d0166178c0d387ed14a200141a4819080170004277805300a2013c30786170a8a26a400585250a5600562a78416801716e4000804d0b7e014c23286170c1e26a4277804f0a86151400585270a9e2204442886d0afa15da005c5b9000201342df805308ca185c30789a900da008403886890a72140c863850f16ca473406c87ed03561fe2003c103080a063a000c007002e079c2958525002a14b401c85b30c1219cc00085430a8a15245e28c611862319c05f83ed02c6304c0058b17230e09b419c833d0b0900e600a8007002e14ac0654017800e0054295852d049e14ac3278599182500560038525153e14ac00a40078002150c0038527002e111404084b300722b9c0428c668073149c2948039049d021662c8b490b1210945504081802e001c2938529143a07fa00bc007002e020491f85c10c320c6c293860f0b7215942948199167d020600385271826001c00b80810a8615247f9861905be23a2040c017000e149c294824e802f001c293801700732ee460940178a4e152400b88211825005e29385450a86162c0ff852900020e6c891845f002e)) (q (ReplayFast.packedGroup 6 0x19ec6f187830eb615440028ce51446285c50589ad1b9e0f3c1cd904e826f378c3c087910ede4ab49098a22823f00bc0028019069233941548411040a194c2898511023219ac2958137137a0c6c18b8295041a08dc1aa81ef23be27cc493811f15b23b1427087ab0fca427409f929b0f4214ec5714137800a0d2467281790b9a04dc0028ce5052a26f44648501139e0cec0558e4919520d1c65681cd00920b345ba8140826f104412987830e1a047c509841f13a1047e4938fcc82330d24829907102320a544e088a2805f006401781370a22047a09bc1370a2222ba09bc5130a2204dc4ad805912d504de2888987090604da09fc5cb15c900be00c802f11721a4c2888513013205944c1896f1276254c1a0892113221c7c2ea8635027e1c34832841f1291059628886930a2602644c3816512e21a4c20880ab0ba605a429c8467085641bc3ac41698822194c7f38ef112aa08a44a341658906194c04c8937126a18cc0b287811bc605e47f38ef1157e24fc4998355171105968378934829f0c7c8228080827f27843db8d64805f0064288802f115e264c28885131346261c4b8896522820d6c19286a722ae1f9c888411b86b605fc0fd402f91720064017851312e102661a4910701f900be00c85130a22268c04c852b132619b44c3894114120cec055811b137a00bc108411b9046250440f8cc31982325c85c828d196e43f465640999326268c00c85130a22195c08d86710692261c4ab894114124a2c055897d129a17d405f80988237144c288910701fa14e403c91a9014103f639480fc823310540fa845281fb18a483840a19bb2123203cc4770829006600c80790142046429590fb1fce03f446a892d1256239c1938250820b235448b892b1206258447340fd803214ac03c8fe70142046408280730c862bd407e850f08f610ec93981bd086503f6295811900e600141028af50c863f9c08286590a2e12440ec81ad1dce48a416281bd07f203f424641059f1e027e01981048137026c04f41198a5643ec1b78b31158a49240c3809f143227ec0b4905f05ed028605088b881772e8405d82408143268400c852b00f202840c6811908760d4424641198a56046c1b940a182ca006429580791fce0284287842f08f610e421d813f033a2afc32c8499023222a40ed848e823319643438119131a069c1848708827f3bc47f3814f15ea264c4be813f0a3226320a7cfe713c20f6477886591ffe0c4c08c8687029e126c0e782ef235209f20a7cfe724e63c347df905f1145028600c816500f2145c2958ef11fce156c08d80a11dce264c01fc97d131a00fc17d40a18b5605540a780a11f75046e321811a833b190c219927282cb01e400c852b1f1e11d44d0811b9326046c4c6848912e204de145896482373bc4310894d0167139c4a04079816601e458640b380f2247c00c8079016611d43108b0f02361f3c725894b158102ce0598079123d02ce28b8137016601e40b28a9d1582173c2f2833f0c4200f20b2d2d9153a2c242e78164833318847a6413780f22c3a059c079123e06ac0cc4079816624b4059801900f2143c23a892f121e3fb406cc51d120501e603c80b3018a24bc76789030a2e031496c86210cbe1f3c7259147125501e60598079125d02ce00c80d9087611d428780b30a562c840ce8da91682333470b8197138235ea06cc0b30032119c28b80d903be06ac545835f026e273428e84130bca4b243f287e30fc21d84797841908a23cfc1dd860109c2050c173413786be06ac96c80311d8a1f8420c872b026e05fc5434137826e2a1a0efc0d901660064295818d134a077c1af81fb86ee35e20efc17f12cd000600081de83ef000413441e7800232120f1c0010e0101560008054813b000404e41db80020ed20e7c00109b9025e00080968393000491c413d800204f20dcc00109b506b60009028833f0004892414d800241da08cc0010b89039e000861c81b3145c05980190a56039c08c800503560d9426080d9029a067628e8ace81b3145c0d5800506ca14ac23c819d0fc61f84797841902de067c0bc8a9b01b1067e5548ddf0c022c741af82e5145906760188ec082df0d345368ebe829b00c428b849d1b52390433c81630fc61f843c88419039e05340cb8a9b199905362848507082217e4553886310ca06b208cc0b31341039e59080b38032039c23a8119029a159c28e80b314d1053608c801901ce10e42178475067e000432d866320c61f3c7258ec10cf617747768a0a8233006407384750a1e14ac21d833f0e221f3c3be8aef15a237a40bc885f091e2be435540e78a2e039c0d58491033a046407381ab000a145c00c8365067e053483187cf1c96451c552414d867e00141b284671caa1f5c3ad868b015639543e78e4b1cde3b0208cc01908ce0cfc55590630fae1d6c34580ab13e1039e0a681190a2e2934073833f03ce1c443ea87cf06be3cbc3be8e4b1cee06e208cc517029a05bc248914902310596310835f067e3d3208cc7110f9e392c08c414d8032119c38887d70eb625cc34580ab1289045620784e081cf157c4ba401982ca19d407380190a1e14e4007890e81cf039c0b280190a1e14e433a800f15b9039e0b286750032143c073814d0a71039e0b286750032143c073811500e614e491a800f14de440c1808a1081cf00040b286750032) (ReplayFast.packedGroup 6 0x37dc22683f123be006c25d8d691be6109406040018286005c6c580011bee14946fd8df9098e004400c804d003e05048948819196a01cc0d287c11bc9004600b80011bee14946fc8dfb098e00640a087fe800302b46fc83f1012233ac00080170032014c2868df5093a13240088f3a815b02446758001002e362c91f84b302e237ec6b4844d2176130426691771be90246891804d0002005c65a80ad01222472056c04d0002005c6c580ed08ce056c0e886ef1e4e02b493080af1be6108425d92631bea37ec29c849f247e35a2056c017011a35a4048d23f0031000600b8d8b01da056c5fd8bf71a4a04240008cb51166074475286ed0dde1bcc79486d51e4e1b343a9919f001a120414f86330d6a1adc3b6809119d6013400c84eb09520fac21284728123044c31e8e7b0116108c2138e93015900066928109002e362c0768bfb17ee069c6fc8dfb00020b3c45381950dda426424f8ea51e52132c6fa829f0c660fec35a876d095204cc1098dd502ee22dc0ed4001a246005c6fd8d690002132c0848d8b01da056c5fd8bf719d611340a681d11d4a15e437686ef01223ca43c486cd17da003414f87b10c661d043f086a70cf6094c290414d802e37ec00084cd1bea0fec2608d8b02862ff40d18de5039a1f041879179088627840a641cd80e60632000c0171bf6362c076815b17fa1ed436d86dd0daa1d4c36387350dda07440d18de5039a37d48918ceb089a2fb429183611bde43b47ff830b000a01cc1028000839b21740e69236834f005c23384eb0a71005e2968df7034e35a408685291bf637e426383f11e760a6424e86d70db63c9c37086c7002e349442481d9196a49f4220809324c623420ecc10d15ae02340cd91e503020bf419482f9056a0d2c6f240178a5237e46fd84c7034e35a408682990db61b1c2968df707e23cec24e816d0a1a076465a8ad7002e03cc0edc1f919d5005e1f8815d008e131c14c86d5221e084c36d875308e610946f9889d1dee37d46fe84490b06005a0ecc5291bf2069c6b4810d1bf6131c2968df707e23cec24e816d01f22f3a0e6cceb084241ca0d3c1cd034e37cc2968df70a520b446fd8df91a4a131c1f883b8839b12747e08d25034e37cc2968df70a5237ec6fc84c707e207346758af10a6e1ed46fa86db24c61d4c21087a6839b03cc0d88e871ba9069e1cd81d9034e14a442441a783b234940ac852d1bee07340ed81df224632d456b85291bf6069c6fc41df8a5a37dc0ed81cd07d633ac578924e83b7111c1d78ceb089a37ea0eccdfb1f8212742968df7039a0fac0e38ceb15e2113492741cd884210949548cb4838f04440d89074838b16ac89188b2834f131c461419d84660f320bec4f7003105a60cf8ea282cb13a41c14141809e371a09fc4910c6e078a09bc349000904c63a986e482330ce431682750702165c81b873881870c9c061411586be0d12081c03303550286071844b077d026e4978917121e4a5448f4051843a36ca00ac3bd002900be56e805914f9009e1508ae880330064017802700721a4c288851300a2242c29c809b1c21014634985391fce43ec32b8005040a01446ec80730c862bd47c782950ab602840e4916f03d500e6013891f004e02f40178005004e0064288834919ca046411e89dd2502287a013c02f0032009c01c85130a221a4c29c809b121e03de02c88e6813743ec1b78b31158a49240c2809b0ab6054c50c40398072009c59f40cb8a2223aa01cc027005e0064289851101ee19a4335852b0cda032c47a8115121e00e446d8483053e0d7c94188cb2516040c495820711a900e646d89170a3600e208ac2a919ca235447a85e70ca6104408f8fcd122e0d8433d87e50fc210644878de321ea05e418d87ab046e16f42e187a1253614ec480813f124500e6319835f053e120c01c867e81ef009c01780190a26144407b8114823f174c465411582620bbc46588db06be4a2c707836b11a903de1a490710e5233940bc85cd11aa079447a80f70cf61f8420c8de3121d040e400890281ef24442a88928804f00bc00c85130a22195c0028205004e1a4c29c8fe71bb20144039864315ea3e3c2ad81c91152028619581bd022901461a48812804f00642888513004e01440bd836880a3009c01780050032144c288834900a21f240028ce5137e4a045014051805e001400c834919ca144408c4027814200bc01380190a261444028866b0cda003c00286570206047c1ba8137170a477c4088a09138a29a40bf80f6826f081440380bf017202dc2f7807f00fa4254014922505ad040e0bc917901ee09144dd40f79bc61e1c37587830eb602ac19d904f0206330a028c7070a26144429c8dd9000a014445491df09c2204407b81c280a33764233841102f20cac6f187830eb601443388141026e172c2e989e48283164416982c704e504de214842b074202ac4f240a1804e028400c411f838a071c8ef907317090286288813880a301e405089c121aa16344514027805e001410280190a261444154834919ca047c24181190cd614ac0078137137a009c0288295041a0f441f888c923be18942768a0908e21d9c36c81410fc61f843b78419095a378c212817d05320f246414141862e0d549498ed9142e1eac514413f92b2116a09bc00519ca08140bc8185030e17346f181e50d4e15443f381371412)))) (q (q (q (ReplayFast.packedGroup 6 0x1bec903916903da09645ec8501179507360328b230a7e14f40e6874f03c22e1c8b5917d0982081416183c3037230720f0c15d03bf308c29a8c2e839b0194031853f0a761bdc3a281cd22fa462c5c3849d03b705741d38c23096e30620e6c5410a760ad416681cc83b3150429d87b90f3a0ad40e6c1ed179507160d281331c79070e2968018834b14940d241ad82ce2a8a0d3c34919c9069629680388347120c1d0867d02c212a20c9c18b0322064c0c58349130e3394508836115ba05e40d1871b15b1068e48783490b9a339450883610a020a544e78289067636dc6eb8201037e2bac5b68ed70a3a2ac20c9c18b031e2bba0c5c18b121d06460999070831f1a4c959836f0131062e0028986831318943138623148105a60b491ad003105fe002891e82fb390c6aa84c71c8905a6288908482ab01c4542414da2de02820a5c4f7121d004e1ea8012826714bc2938018803f007c0994141803e05f201cc01f0071006600f8018800f007c003413f803e128a07ec01f04d5031e00f87f48177007c47f4087803e1be2038c01f040d01be00f823080db007c6e7406b803e063a029c01f1ded013e00f8732809b007c2494023810e007e037801f0d26008c412401f803e01ac446401f80de0134029801f08ba01ac404804f00e22054002879700da0d2405d833b1051008e404800500de0134029801f08ba01ac01187970692144407e4071915a3b1c3f0841905f6225a036c06f00d601b40388a1480df0134029801f08ba21c442d8809104a01ac0278797035614bc50c406b80a6013c270806b00de205400f8053009a149c42d406f803e2cca035c1410a52013402781c3018e1434036806b00de01c417a819110120014026804f0f8218c200fc825003e14b4758401f82963db40a6814b101201b4035806f00e2064400f830b027e11f428981ab0a4a050209fc809000a0814029804f107a14ac2928673027d05360a5806d00d644820a5c52d009a013c0e18824827f13840d5402186de1e5a00fc06d00d6008400f804d009e01bc038818b14320642064ce41131e38ea063c4f70281030e3498fe6802741342048ed7044e19142f686e325b23e8c27e904b107e031c043845b08ba004c2da80c90bd214043058560813f0a544f98000812b0254289809e812b025406140f793fe26ec20f8a5c812b03dc2f886591f1e3c4491a8643052e0d543578095047e052c3cc4095813e3e3c3578f1106aa17c414b923501ee19644ff8a7d1376297453782390ca610442e98637027e12443c280951509052e2318321135a273c4d9836313d608140d68491012904f60bf893081ef04f47f38f8f21f60af48b78653082200cc07b4149851626ea09ec693013d047e46a82891195040e1ac8a1681ef24ac46a88cb023e18fa061c09f0be2144434980330d1e243c1b780f6813f040c0619235013d030e08180c3150e27bc7c184628187040c06189ff0c42139c4dd40c3818623545f08a1e8267081415680e682070dbc08187cb0265040e2f8829706de492401981030e2e13ac29888cb11f20cf431080d1166a2352099c36f1d620062081c92d0be20a5c08140af897611044894097812e0922050c295000102560f08ed7209a0aac7e9409382d213648084011821e00440a94091859a0882013c1dd0ae1004626c84d3027900060008d4717fa00446fc85290a4a47d46c58dfb1bee3494076803702be024c0488a011166068c0578117012a379466a8ceb031211340138def09b2134c26b8df507ca02843c6852305ee0a0c35890ed0316084c0a580e6815f06ec0e24091812600446fc85291b1600046a391f51a4a057c2928df701da37ec0e886ed0de61d343a9809109ee13ec26b8df5089209e413b9237076637ca048c093012222d2049c0111bf200046a3816b09820554048c0111bf214a42928df70002351c8fa8d25004e33ac9118a011b1603b40af81d10de61d4c6fd80af012603c40488447105e43ec78b40af8002351c0088df90a5214946fb91f51a4a009c67592231402362c0768d6902163a9424e815f03a21bbc793816b196a23740a48401084245fc1d84091a0e649ec21092451be5009e6c58dfb0002351c0b5802724b235a2042c07303564acc002402782be065459240118002351c02784eb003214b46fd8011098213146fa916b0002351c1758d691bee0fc46fd8d2502c2009c65a80f9224633ac22680ae804f00dc0008d4705d635a46fd8df702ce2b5c0cd802703aa06d466a8ceb089a37c492386c51be61ac4109889c804f000483d8d46802300046a3804f09d600640b38011035e3c8a008c0910002351c02784eb003214b40998cb5004e16ac00881b519d5009e6b48cb51bee0fc46fd80011a8e059c2758d2502c2042c74c849d094e2124250802719d603cc0da81d6804f042c046844d12fe021473d81f10842108c21386c50d86498c39f86cf0dc237d44558181004e0f12099cd690002351c02784eb003214b46fb83f11bf6448c6758af1015b1134047928d1e8102460008d47009e13ac00c852d1bee0fc46fd809101f2448c675844d015a35a4057c0c1084202e2056c117012a06bc0c540918002351c02784eb0032059c04881b50b563c8c0c940918002351c02784eb003232d467580110326005e08b81af1ff900460008d47009e13ac00c8dfb0a5a) (ReplayFast.packedGroup 6 0x3c3c9318447084227a4615927717fd01360358c1f008a2e1c5ab808716de0424026808b166e016c6118c1f007630640228b87096211049318c1d00ca1334613408780b648fc611406b983e01145c38b99021a01ac5ab808f009901ae5cc806b0112023459b80f1007649ec60c406b80ba2ecc0228b87021a307c01d8c19008e015c2a0853f0d321bbc0358763166d01ae0cb806280cb14fc29e80d280b7012402e8bb2809b038c01d8c19008a2e1c02380570a8214fc34c804d0dae111c2258145183a1304787404d8a8214fc4cd404989d6072c00c403b8a7e14ec01d807718460fb403283a5074e2dbc210849d0092307c2128b3712260062024c077038500ee01d83eb183e0fb42928c22807701245d9805b184602940268b6f00761d2c02d8c23008a2e1c023805700d201ac5f48217043e086c5ff8bd918562f2c39082cd213d01ae0228b87008e015c3a5803b00d2084c02d8c23009a2dbc0b88745010e307c0358b57108610246158eb5043a2f645e5826f0a0101ae02d8c23009a2dbc0b8804917661d1c35e87430e9a00ec0358c1d014603ec59b8335247e2e62035c53f0a7a0352026c03b0e9601245d9805b18461d1437787430daa1d340228b87008e015c2a0853f0a7a042434b80890f6a13040588069012601345ab8be901162cdc07d8bff000e01ac60f83fb183a035622583c0816301245d980a581d603b45f48c1f000e2ffa049c045170e1ed4260804700ae01a40268be90126305c05882cf1731024e07a8045170e0b8c5ff8bd904de1c842808c2b043a2f2a026cb23042e087c10d8bff17b230ac5e5839f03ba0b8493b856f05820134073405b839a012601d80930092127402d8c23094a2dbc0b690d502022e6202dc0930e961d0c01d8045170e011c02b85410a7e029406d80ff01e603e40348be916ae2cdc02d821b01162f645ff8bcb0d2e02440848b6e814b14cc60f817501261d0c3a6803b008a2e1c0518c1d025e309a051c74b008a2e1c023805707f6155c109806901de2fa40358bfe81270fac1f78c1f185604fc5ff40498e961b4c3a287650e861d3401d8045170e011c2a0853f0a7a01245b781090252246c34b82b5011200140498b9901c22cdc04580a501462d5c1d784470782307406a846b183d0386024874b0da601145c38b6f025214fc01d8743008e15040848697012608d45cc409396de066c047809280931d0c01d8045170e011c2a0853f0092041c088869701c22e62024c049223a308a080c743008a2e1c02385410a7e043434b80e1811e0234049cb5722462cda024cc270e8a1ddc0228b8700ae131c27a404580ae14fc29d8049183201145b7810f22d613040808c1d21b2308c1f68093074e1d143bb84f4812701145b7810f01c2024a080c093008a2dbc8b584c1021e012460c853d0a762c6c3a787450806038624e9112808b024c00b8b990092306401d85410a7e042c07081b516ae011404786970e8601940ef40e18126012460c80570a7a41ec26080e10e9e1ddc58d8c1d09ae308c1f684a509e9038604980171732042c0248c190076150429f853b0e8a019461184d7183a012c1f18699074a023c046842116ae130c59b4093803201de2938c2e8093012402ec52f185d012602e80490b562dbc5cc815b176501760248fbf17fd01266138049183e017461183f101262fa40778077036e06d460b8b5704be11349468bec80ef006402ec0771732017408040778092307c0498be90a7e045c4a7890d0376309c86c8c1709822d5c60e825f04ee1b2403b405d80ba2ecc0498be9028e023c0704147821601745d98195006e024c5f48049183e03bc02b85410a7e018c75286ed093a1a5c025917b183901760248c1f01262fa42a0853f0a7a005c0db81b51732305c6138b57109e097c022808f183a2fb486c86c3020e043c34c803716dd01260248c2300ba14cc5d9405d828e0124611805d020321f45b7405d83823074025809317d203ac0248c2302d6015c01b816303a21bb43a686ff03b21274613805d02a649640ab802d173210dc0468b3680bb05ac29f853d098201741e183c71856019c227810116ae2f6411387f083b3015c0e886ef0d9a1bb43a6816b0a7e14f47529105020e2e640a981bb0982309c5ab844f078d070602485531845051e2d58b6f02c622e2024c049039904062a0853d0406096c12e8c1703822d5a070cb5703820df460b404987fe024c5f480570a8214fc0b384ff002e04041098b9903b241ec7fe85ab098200940838b6f006e2ffc05d872d18562f641fa8049028e2d5c070808f1cc1051e2a080d5028e30720ecc0171732084c0498be90a8214f40db81b5182e2d5c070825f240e1b14381820317b208945ff41cd89d600620b1c1a1032a2cdc2b98b9882b7065445c41578a8214fc0a981070d2e0e3a049cec317fd01961f6853f0a7612941d3406381da074202ec53f0a7a130426b8c1d07d20f0a02dc21704322fa40378c2a80af015c5d9815b170e057c5b7810f17fe058c611806502ae2c8c29f853d0a7645ac00890d90982127425b8c1d2442306202bc06500c614fc29d8057002e2e1c0ac8b6f17fe3f040ec849d0dfa1d2c0ed405797fe2e640e68b6f05de05645c381611846042c02e805b00ae018c59185410a7e14ec15a8205012606dc0da8c1716ae023c34c869f0d86)) (q (ReplayFast.packedGroup 6 0x388c1f38e2b089211c2008c00d1c52008c69c8025004e49e424e80071aa2498c21084350882389466483f1005a00d46bb80110d7a1d9c089846b19e6111c1d74011801a38a40038d51004634e401b80111a8500d608492891e3e0a62016c00d0031009e0038d510046223c69c4025801a001c384401184264014704400d800e35440118d3902120564619803b0a5236940278011004a3a940e8849d0dda1bbc36a86cd0f6a003426084810c660a7c8998e090e3249dc15d821d1c59009601380251c45009e29480231c5601e4712832d0022019c6d2804f000e354469c810902b21124266885d028a33cc36d90730ea63e12012c0230a52105419686cb0022000410b821f0436371471680271b6500462948da5009e001c6a880231a72056401b8047004a33cc01680791c4a0044715844d1e7900b62948da5009e001c6a880231a72056401b8047005a1552012c025005b00442928e24802314a46d2804f000e35440118d39021205641f283f307d6388c7168e1d072200b475281d1093a1bb436a87b509820042016c5290046435c19640258a52369402780071aa2008c69c8159006e011c2aa802322460cb2011c02500ae0094011805b1aee036c0798cf300aa38a40038d51021a38ac384844d24960a62011c0551c520fc40038d51008e008c0ae80351992443c36a805b1aee043401640358046009471480071aa2057402d8d77021a02bc70e912319e6018436d802d8e120a62011ce29004a05b4109805f0046014466480af1c3a012c210802d1c5a0f3401a8e22805b00b4704404b804a02bc70e805b1aee001c6a884c319e6054471183fd00963822028c213004a05b402e8421084a387425d80831c12014c16680511c59017602f8e2907e2001c6a8805b1aee0434239870907321d9a02dc0071aa20094088911d1c5205747e084bb1c3a12740e3850f1c561c2467992a919920374226837880af14b471240558a520092026c4950d41012e716802d843a08646d980911b89009600c8171000e35446d28e2b186a013c01284c109ee04ec4308055005a041c6bb84d5233e426471186db091a1d4429290d71c4a38742248278804b38ac00c8da5009e00942598018804b05c40038d511b4a30d409d886100aa00b401281071aee006c711849f099a12348cf91290db6435c7128751025e387200dc3fb009a3052008d2771c11001e003801b0031001e008804b003636940b5805b22d6054c69c81071d4a03b40758e251bca001c704401180c638a424e917b0036369402780631c52016c24e805d1c46015c71283e500220744379875308e1016e025801b121a016a031c01b0399013e072804f1991012e260805d0036369402b8e250a7203b426b84f71c46012c1f280651a7200dc0af806308da01a4210875500d5018e00d8da500ca34e40af80570a72135c71184fb09ee05ac71284c10426008c03b80630036015c29c90f300b501de00d8da500ca34e40af80570a72135c71184f71c4a1304031805b08a606f407d896280c70f9402e801b1b4a018c37a86ed08421d34035c27924b638741c58dea80cb015c00d853909ee136461a805480af006c02b401182d6006c6d28c3502be38240088d3880bb006c02b801b088e38ac7128539089201aa00dce2b0a5a389402e801b089a0484679401b80ba16ac61a805d003635dc087852d1c4a01dc26081b519e6038c6f886c50e7e444c25e91650976387413c8e231c120b0c0dc405d8a5238a42968e2507e238ac69c805d00ca33cc226807d035e35dc54180c1084241f2032c05d1a72448c032407d80ba34e40b381d701f20196541806480bb14a403b84c11c5214b471283f11a72005c6bb810b1d3249e424e807d1992110402e407d8a5201dc2608e290a5a38941f88d39002e35dc0858e9924f21274074807d24be108402ed26300ba38ac2968e251c46112403b8529036a06dc07e845d1c320d5c470407d802e35dc046852900ee1304714852d1c4a0fc469c810b1d3249e424e86b90dbe01740db80fd0302386457a835b11d5017602e8e0880ef41ec17585291c5606d42968d771c5233cc71283f101c602b2037c13f1c1101ae1eb8e2280cb005c6bb405da13601f4743405b96ee477c20a40578a4a0062027c0df224633ca004ce25199203a40b980ff001238b40ce80bb00de388c70e8e29084a00d67f18e2a80131d247128cc901d2013c11780091b66016c714906721363542004ccc91c4a013c117803500ca002201ac7490d7e1b1c7128cc901d2013c1f081731c4600d42008e1d084a0e3402b83a5093a152c1e58d392512017201ace23045e00d469c8065859a3f4201ace290d8e389466480e9006a05cc0b080b51b8a01ac02ecd7700ba0192035c6c708b20a4c6794065a45e06c473d8cf280bb111c22583af19e500263a480e91a720f841fd83f71c52387493c8161084a0ea4179854b0012483474b82191b89016e1f083fb0802388c70e838d084a359a02bc38d07c60e8a022c6431dcd00ee03b81c300763064591853d00b6308c2008045006e22845b78171096e0154026c6450a05011660f805d176603b402d8c23007630640228b8700ae14fc0268b37184e01ac5b7810903423a940e8849d0dda1bcc3a686d50ea621548cf8c1d09820192035c08700d50136035804d00763064078884a80cb) (ReplayFast.packedGroup 6 0x2a4c53789cf001204cc02085dd0fa2405414540098a26002c00e80210012007c2888029004e0034099802d000e236c0c4802b003500b600e82ee8037006c696402b98220adc15c92191b621efc1db926b0c990086004801d02660014003833b066e24d2005c511003a062a004c01d06960c7c006801d0a22062401386530326120c004800b11b6230447981e90a76403a005c009003a00144b840098a22064c00e8133001200840264009801a249400e851111b6009c0c98411063e00a42e583a100121e0c3c086c10eb61dbc15f8e5f13da10a4216802d0fde0fcc2c380e914123cf2004c01d0a22236c01381930052232c45c90f51bc60e842e58411090607a412b865100161e6c05480a70eba1dc4214867d07e204942388131001100a600e851113c5007e010801d805600a409985110a26003400e85290066010c14a801f008e0d245948061069240ac8918375049901868bc88611739011e09980010a52081433988a3000e16c487790610676224c0c8806124a5007e0198133003a14a40158029034a144c0398047010a007c8298191137a06fc8638a2500ea20ea021c033003a13ac01580290a22144c013800d034e01cc09c817b1412104402189e5158e29fc038835b05e22c4a021c483060900760328029006600640318073039600ac2888513004e41840218a6f14ba26ec24184110156007433787570ebe1df43878f8b01ee15f40aa83da8087010c4df8485139d010e29d823b00862a4c241862f0e150196014801900c600cc0e5802b0a26009c00689e51542010c53f406382664acc0d9819080870d6c09e4033801a2494013802b0a22243c241804f005214ec31780330ce2339447388cb0646010a019c1330a22243c317853b20a600cc465804391ce08ec385402b925e00ac54480290266144428992b3069206444de836b0366006414a89f310c2283a015c513005614445ef402b8a22009c006802b090a2742015c41115de2c6409a91408053268c45c80270266144404c818d02362592013c1330052009c2888099017900a6013800d0a26205c4a985a91171009e05e817f0266144c9598349032226f41b5818503660064027829522de431c507400d801a018c09980430baa414c28991a6801b019401581330086175482985130c6a144432b8067004e003405c80bf016e01fc2f780292449009e09981a5008600ac03180670baa414c2898027017a120c504817b051629a2006c18d001a3244055897080cf019c099872900860a54032806300561754829831f0a262ca400082bd05120a9c4ff406782660532032c9dd00c6120c0158133008617548298513029226fa031c1330a2217540219053027100ae288890f0056013e14a811f00b900ae02188b9009e0694013891f1412240a013c1330baa414c28986350a22195c06885f51dd2009c22e85c30836498c0368fa722c600ac1fe8571018e4b7400c901703ce067c735404f8266010c2ea90530195010e03180430a2614440328005001a261c4b8896512ae013c4c940658a22239c4878ecb11b5010e09987290a22064c0318021063e144c31a85d5009a232c02188b8809b01340028971025600144a080ab1a5a049c63e404d809a255a031c1330e5214441a584f10325010e002804d25162354031871d0fbe010c492406386be1cec3f182711d8a0a1c75f80cc80c30d9432282d50b99017e4b28059130d0176099800080b72614590405190de014202ac01721e60062025c1030001000e193862105460d5c33385751ce61c8c39c87bf05ce0e0c1c0864b01d6087c1fa8002806b25344d08621016500862888168803f00140398021030a06440d5401b8cae015433a872905de08143398f910b6216d42888019034a13ac0bb92410096052c01a86250c9a1ef4725805b08c2116c1e780cf0036134400f405b819a19e406c891e809705dc33a81a522ee484422d80b9105e012c47a405782e60bbc80291c905520474112805a80ab01540b981cb05de40148e482a9023a089402b831f1676235402dd1c306d6447c13d4057a00a0474177867500a6072c67288d50cf6232c3f482892201015633a8b3e80a70d7c497405186a2001a027c5f71bc5013600288da809707141048ccc808f04dc039403b87aa004c270403783ee0a5201ac295023e0002019c14f10dd006e26a801a805b18bc0d1402180660082013c09d012d00961af8118804714940e1401188d2383a006c7ad132500260028ab50695001e0038009009e3692004c007001233cc06e8cc901c62a6c7124009a246001c66480e900ad001e00680070e1200440068e29000e35440118d390212009c79d802d1c12004401380250ece003471480071aa2008c69c8109093a49e414c86db003214b47158e25006a00246794035801a38a40118d39000e354429b87a7119e388a004c9cb224638b4004821f000100b60088027001a38a40038d51004634e40848159006e011c0264027801a38a40118026804b00440068e2900460094013c3f107ea3894716806f00f100960038d51004634e40068e29006e350c1098e09200a0062008c00d1c52001c6a880231a72042401b8c330076009401384a70942004471183e7005a1b3c6a1812d053e1c142e3821d1e8d00b60118d39000e35440ac86f10ece00b40e88da4805b015c0068e290022))) (q (q (ReplayFast.packedGroup 5 0x13dc08a86250059004e0a1802f0026006401884eb08ae17ec08a402f836e266402b805e8057025400f40298016007c014804106de0002014c675003e013c022400d82660032013c67b23ee18848a3835f0c9619348978271002205941fa821f098e03ac152402386be18848fb8fdf221a0e0c024864c803704cc57789e316aa24bc04f905b13461f3c32e877d00562c3c0bc84f2802f000427b8008802347dc49e400d800e3aaa005c1330035000e24e801f00062592000c1331f3e04cc57a800d0d1a0004783800b00e60412006c99302663c1c57a800b007d00260068018800f00041b7836d001100060998ef100021fec32080011cfa001c0998abf00aa0042000c13300024824003c00b0266001c3208643158a061c14a8017212a428444a900d24fe035c1ee8261004614a4064401782660a54562800b0c820bdc70b81b1004609849588016804704cc003814d0a32282a00bc133158a0bdc0d881d5035a000434785b1000e1904302828904c23a04769852924a605f2005c1332491001e321800702663bc2003c1330015001600280170266001c0138ce5067e017a00bc047063e143c027802903aa001410284f7004604cc89f8365055241f402e805f06d6470c02b816f048e447c00b803525ca138437382d305a20eec3cf8061230209ec1408593146207f42ee804d0ad6101c0174061980a088c008405f8096028202ec04f000a0d940ea913f20c61f3c3ec8e4b0dd200d432e809f104e3b0201ac2a906ca072c102849109ee05e488f80170352138409184bf25ca07cc0c1820b144a1572004c0090069016e004805a80b30024174405180122612018c0090061013e00481aa809b002458b404b80123e0a023c00906a10116004892c80870024567404180122c8201cc009161900ce0048b1c805f0024553402d80122bb2015c0090a2d00a600481410a2d009e004886e801b003401381331fce3e3c3219173005249cc03d8fbb1ff900a68b991b124e5003600480270266190c32c81b706de074c0228255212e072400683510c91009e27b8175004248bc00a402182660dbc00d401f80122682009c013003100564c38133000200544c681331f42482200ac1330002264c0998fe7133a13b400a897d2492017c1b69208803b13dc01c401b80120142006c009000a236c1a78007087a296a005c29500950026004800b026622e487d804e80170024005801b0a22063c017400b8a2604cc006800b0a220024061865300be025487d8847203a099402c8a850452297200dc133001a0d2c0408006801b04cc0048ef1052a017428880090266063c0028ef12411002e28881930a22) (ReplayFast.packedGroup 4 0x1c45c8013000e00044c380090efe268c00b8bd31319001e0998011000e002a008c0090002004c008890f0efe2bba008c00900260044027892f1da2143c47a4011802605040e58005125e014c0084007800e49a2007c50f018a004a004c00914fa003c579866700250026448800f15e6004c310813323ee00243ea87cf0fb63cbc3c88e4b0d52009c587800724d2264a007c993002a2c3c1af801323ee003c0008add13ba174400f8021149e0d940cc8b0880430054587800f002618b40128a2b050e3afc560401f93ba2c3c00989e7143d0056007800115ba124432181cf02fd003e53e8487001e1f3c73b891f14fa004c19980bd165e48d44c9400980022b7400986610b9e0022007c00115ba004c72a80098a1e2a72000c49d0026002400f8023001e268c32c80010fa200542d885bb006d007e45c80130862263200dc8b90026268c2ff89928013004c24e80090032013c04d401980420002004c01323ee18ac83187d50f220064000897900110066009849d0036008c009c133003e0064020805b00260d7c717836b00bd00660148643002e0164934801e802700e4014801300861474020801f002e00041b78058802700a40158041003e04cc1af8051002600ec0198031228e1fa4354802d00323ef40e5838702de012a016c02909d6)) (q (ReplayFast.packedGroup 2 0x24bc00389030006002c0048001121e00341b580d102de01ec0ea801d13f5003600991f70002243c46a867b0fc21a8c007866480130064001c0070002261c4be8009001a000a004c0110026188400440118002261c00985cf0a1e25c2004c9a30002261c003897d0036263496c899d0bbe004c8fb803c800f) (ReplayFast.packedGroup 0 0x130046000c00380090002001457740078012))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28716 : (runProg 6 (evenMask 217) (s28716,get4 s28716 0) p28716).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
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
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z188 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z230 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z237 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z238 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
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
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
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
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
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
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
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
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2734 := (m.upC 52 0 [60, 20] (by decide))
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
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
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
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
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
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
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
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3974 := (m.poolC true [13, 14] [1] 1 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3979 := (m.poolC true [13, 21] [2] 0 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4011 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4012 := (m.poolC true [13, 41] [2] 0 1 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4074 := (m.poolC true [14, 37] [1] 1 0 (by decide))
  have Z4078 := (m.poolC true [14, 38] [1] 1 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4102 := (m.poolC true [14, 50] [1] 1 0 (by decide))
  have Z4105 := (m.poolC true [14, 55] [1] 0 0 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4107 := (m.poolC true [14, 55] [2] 0 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4237 := (m.poolC true [22, 55] [1] 0 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4239 := (m.poolC true [22, 55] [2] 0 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4469 := (m.poolC true [37, 38] [1] 0 0 (by decide))
  have Z4471 := (m.poolC true [37, 38] [2] 0 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4507 := (m.poolC true [37, 61] [2] 0 0 (by decide))
  have Z4513 := (m.poolC true [38, 41] [1] 0 0 (by decide))
  have Z4515 := (m.poolC true [38, 41] [2] 0 0 (by decide))
  have Z4517 := (m.poolC true [38, 42] [1] 0 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4603 := (m.poolC true [42, 50] [2] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4605 := (m.poolC true [42, 55] [1] 0 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 55] [2] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4633 := (m.poolC true [44, 55] [1] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [22, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [38, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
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
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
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
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6495 := (m.poolC false [27, 29] [60] 0 0 (by decide))
  have Z6497 := (m.poolC false [27, 30] [48] 0 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6531 := (m.poolC false [27, 63] [60] 0 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6567 := (m.poolC false [29, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h27 h32 h46 h56 h60 h64 h78 h86 h91 h96 h109 h110 h111 h112 h120 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u28 := (R u60 (R u32 (R u27 Z1401 27) 32) 60)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u60 (R u57 (R u27 Z3003 27) 57) 60)
  have good : Claims4 f s28716 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4018 u78 78) u109 109),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u27 Z935 27),Z5233,(R u27 Z935 27),(R u27 Z935 27)⟩,⟨(R u68 Z1859 68),(R Z6494 u28 28),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u57 Z2928 57),(R Z7689 u28 28),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u68 Z171 68),Z4600,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1179,Z5575,Z1179,Z1179⟩,⟨(R u57 Z2086 57),Z6749,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3242⟩,⟨⟨(R u68 Z378 68),(R Z4854 u78 78),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1471,(R (R Z5813 u56 56) u120 120),Z1471,Z1471⟩,⟨(R u112 Z2281 112),Z7056,(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3500⟩,⟨⟨(R Z620 u15 15),(R Z5012 u15 15),(R Z620 u15 15),(R Z620 u15 15)⟩,⟨(R (R u32 (R Z1628 u28 28) 32) u64 64),Z6174,(R (R u32 (R Z1628 u28 28) 32) u64 64),(R (R u32 (R Z1628 u28 28) 32) u64 64)⟩,⟨(R u60 Z2674 60),(R Z7423 u28 28),(R u60 Z2674 60),(R u60 Z2674 60)⟩,Z3737⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R (R Z4106 u15 15) u56 56) u120 120),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u68 Z999 68),Z5298,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1924,Z6546,Z1924,Z1924⟩,⟨(R u60 (R u57 Z2947 57) 60),(R Z7751 u111 111),(R u60 (R u57 Z2947 57) 60),(R u60 (R u57 Z2947 57) 60)⟩⟩,⟨⟨Z225,(R (R Z4693 u56 56) u120 120),Z225,Z225⟩,⟨(R u57 Z1242 57),(R (R Z5694 u56 56) u120 120),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2140,Z6791,Z2140,Z2140⟩,Z3327⟩,⟨⟨Z436,(R (R Z4882 u78 78) u109 109),Z436,Z436⟩,⟨(R u32 Z1501 32),(R (R Z5871 u56 56) u120 120),(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨(R (R Z2425 u15 15) u48 48),Z7108,(R (R Z2425 u15 15) u48 48),(R (R Z2425 u15 15) u48 48)⟩,Z3570⟩,⟨⟨Z663,(R (R (R Z5052 u15 15) u56 56) u120 120),Z663,Z663⟩,⟨Z1729,Z6270,Z1729,Z1729⟩,⟨(R u53 Z2727 53),(R Z7450 u111 111),(R u53 Z2727 53),(R u53 Z2727 53)⟩,Z3800⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z4290,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u53 Z1039 53),Z5376,(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨(R u110 Z1968 110),Z6610,(R u110 Z1968 110),(R u110 Z1968 110)⟩,⟨(R u121 Z3036 121),(R (R Z7847 u64 64) u111 111),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R Z303 u15 15),(R (R Z4756 u78 78) u86 86),(R Z303 u15 15),(R Z303 u15 15)⟩,⟨Z1316,(R (R (R Z5728 u56 56) u109 109) u120 120),Z1316,Z1316⟩,⟨Z2189,Z6842,Z2189,Z2189⟩,Z3382⟩,⟨⟨(R Z492 u78 78),(R (R (R (R Z4917 u15 15) u56 56) u86 86) u120 120),(R Z492 u78 78),(R Z492 u78 78)⟩,⟨Z1517,Z6006,Z1517,Z1517⟩,⟨(R u57 (R u53 Z2525 53) 57),Z7189,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,Z3625⟩,⟨⟨Z748,(R Z5137 u86 86),Z748,Z748⟩,⟨Z1788,(R Z6338 u111 111),Z1788,Z1788⟩,⟨(R u117 Z2748 117),(R (R Z7587 u28 28) u64 64),(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3860⟩⟩,⟨⟨⟨(R u4 Z154 4),(R (R Z4498 u56 56) u120 120),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1146,Z5531,Z1146,Z1146⟩,⟨(R Z2027 u111 111),(R Z6686 u64 64),(R Z2027 u111 111),(R Z2027 u111 111)⟩,(R Z3180 u64 64)⟩,⟨⟨(R u4 Z340 4),(R Z4815 u78 78),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1340,(R Z5767 u109 109),Z1340,Z1340⟩,⟨(R Z2237 u111 111),Z6966,(R Z2237 u111 111),(R Z2237 u111 111)⟩,Z3443⟩,⟨⟨(R u4 Z561 4),(R (R Z4971 u15 15) u109 109),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u32 Z1562 32),(R Z6090 u111 111),(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨Z2611,(R Z7306 u64 64),Z2611,Z2611⟩,Z3684⟩,⟨⟨(R u65 Z851 65),(R (R Z5171 u86 86) u109 109),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1818,Z6426,Z1818,Z1818⟩,⟨(R u53 Z2818 53),(R Z7649 u111 111),(R u53 Z2818 53),(R u53 Z2818 53)⟩,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R (R Z4036 u56 56) u78 78) u120 120),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z964 u91 91),Z5262,(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u68 Z1864 68),(R Z6506 u28 28),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u121 Z2932 121),(R (R Z7696 u28 28) u64 64),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z175,(R (R Z4606 u56 56) u120 120),Z175,Z175⟩,⟨(R u32 Z1184 32),(R (R Z5583 u56 56) u120 120),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨(R u57 Z2095 57),(R Z6768 u28 28),(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R Z3258 u111 111)⟩,⟨⟨(R u1 Z389 1),(R Z4859 u78 78),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1475,(R (R (R Z5828 u56 56) u109 109) u120 120),Z1475,Z1475⟩,⟨(R Z2319 u46 46),Z7070,(R Z2319 u46 46),(R Z2319 u46 46)⟩,Z3528⟩,⟨⟨(R Z646 u78 78),(R (R Z5021 u15 15) u109 109),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨(R (R u32 (R Z1632 u28 28) 32) u64 64),Z6202,(R (R u32 (R Z1632 u28 28) 32) u64 64),(R (R u32 (R Z1632 u28 28) 32) u64 64)⟩,⟨(R Z2689 u56 56),Z7428,(R Z2689 u56 56),(R Z2689 u56 56)⟩,Z3750⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4148 u86 86),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u68 Z1008 68),(R (R Z5303 u56 56) u120 120),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R Z1945 u46 46),(R Z6558 u111 111),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u57 Z2951 57),(R Z7762 u64 64),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z244,(R (R Z4718 u56 56) u120 120),Z244,Z244⟩,⟨(R u121 Z1268 121),(R (R Z5703 u56 56) u120 120),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2157 u46 46),Z6808,(R Z2157 u46 46),(R Z2157 u46 46)⟩,Z3339⟩,⟨⟨Z453,(R Z4893 u78 78),Z453,Z453⟩,⟨Z1505,Z5962,Z1505,Z1505⟩,⟨(R u112 (R u110 Z2493 110) 112),(R Z7119 u28 28),(R u112 (R u110 Z2493 110) 112),(R u112 (R u110 Z2493 110) 112)⟩,Z3589⟩,⟨⟨(R Z675 u46 46),(R Z5064 u86 86),(R Z675 u46 46),(R Z675 u46 46)⟩,⟨Z1738,(R Z6290 u64 64),Z1738,Z1738⟩,⟨(R u53 Z2732 53),(R (R Z7487 u64 64) u111 111),(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3809⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z4309,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u117 Z1065 117),Z5385,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1982,Z6630,Z1982,Z1982⟩,(R (R u60 (R Z3073 u59 59) 60) u64 64)⟩,⟨⟨Z317,(R (R Z4762 u78 78) u86 86),Z317,Z317⟩,⟨Z1326,Z5741,Z1326,Z1326⟩,⟨Z2198,(R Z6847 u64 64),Z2198,Z2198⟩,Z3390⟩,⟨⟨Z523,(R (R Z4929 u15 15) u109 109),Z523,Z523⟩,⟨Z1533,(R Z6026 u64 64),Z1533,Z1533⟩,⟨(R u121 (R u117 Z2551 117) 121),(R (R Z7247 u28 28) u64 64),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3637⟩,⟨⟨(R Z756 u111 111),(R Z5147 u86 86),(R Z756 u111 111),(R Z756 u111 111)⟩,⟨Z1796,(R Z6358 u28 28),Z1796,Z1796⟩,⟨(R u53 Z2758 53),(R Z7633 u28 28),(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z3864⟩⟩,⟨⟨⟨(R u4 Z158 4),Z4515,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1157,(R (R Z5538 u56 56) u120 120),Z1157,Z1157⟩,⟨(R (R Z2051 u48 48) u56 56),(R Z6728 u111 111),(R (R Z2051 u48 48) u56 56),(R (R Z2051 u48 48) u56 56)⟩,(R u110 Z3196 110)⟩,⟨⟨(R u4 Z347 4),(R Z4824 u78 78),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R (R (R u27 Z1366 27) u28 28) u59 59),Z5778,(R (R (R u27 Z1366 27) u28 28) u59 59),(R (R (R u27 Z1366 27) u28 28) u59 59)⟩,⟨(R Z2241 u111 111),Z6976,(R Z2241 u111 111),(R Z2241 u111 111)⟩,Z3456⟩,⟨⟨(R u68 Z580 68),(R Z4991 u15 15),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u27 Z1571 27),Z6110,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R Z2635 u59 59),(R Z7342 u64 64),(R Z2635 u59 59),(R Z2635 u59 59)⟩,Z3692⟩,⟨⟨Z882,(R Z5182 u86 86),Z882,Z882⟩,⟨(R u4 Z1828 4),Z6453,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2822 53),Z7654,(R u53 Z2822 53),(R u53 Z2822 53)⟩,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4074 u15 15),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z969 u91 91),(R (R Z5273 u56 56) u120 120),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u53 Z1879 53),(R (R Z6529 u28 28) u64 64),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u121 Z2937 121),(R (R Z7711 u28 28) u64 64),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u1 Z188 1),(R (R (R Z4633 u56 56) u109 109) u120 120),(R u1 Z188 1),(R u1 Z188 1)⟩,⟨(R Z1205 u56 56),Z5661,(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u121 Z2112 121),(R Z6778 u64 64),(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R Z3263 u111 111)⟩,⟨⟨(R u65 Z418 65),(R Z4867 u78 78),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1485,(R Z5837 u109 109),Z1485,Z1485⟩,⟨(R u112 (R u110 Z2386 110) 112),Z7076,(R u112 (R u110 Z2386 110) 112),(R u112 (R u110 Z2386 110) 112)⟩,Z3538⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R (R Z5030 u15 15) u109 109),(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨(R u65 Z1689 65),(R Z6222 u111 111),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2716 u124 124),(R Z7438 u28 28),(R Z2716 u124 124),(R Z2716 u124 124)⟩,Z3757⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4237 u56 56) u120 120),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u68 Z1015 68),Z5312,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1954,(R Z6566 u64 64),Z1954,Z1954⟩,⟨(R u57 Z2955 57),Z7810,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z251,(R (R Z4740 u15 15) u78 78),Z251,Z251⟩,⟨(R u121 Z1280 121),(R (R Z5713 u56 56) u120 120),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u110 Z2173 110),Z6821,(R u110 Z2173 110),(R u110 Z2173 110)⟩,Z3353⟩,⟨⟨Z464,(R Z4903 u78 78),Z464,Z464⟩,⟨Z1509,Z5978,Z1509,Z1509⟩,⟨(R u112 Z2497 112),Z7131,(R u112 Z2497 112),(R u112 Z2497 112)⟩,Z3595⟩,⟨⟨Z733,(R (R Z5080 u86 86) u109 109),Z733,Z733⟩,⟨Z1760,(R Z6306 u28 28),Z1760,Z1760⟩,⟨(R u117 Z2737 117),(R (R Z7521 u28 28) u64 64),(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3835⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z4398,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1095,(R Z5396 u109 109),Z1095,Z1095⟩,⟨Z1998,(R Z6650 u64 64),Z1998,Z1998⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨Z327,(R Z4773 u78 78),Z327,Z327⟩,⟨Z1330,(R (R Z5749 u56 56) u120 120),Z1330,Z1330⟩,⟨Z2217,Z6886,Z2217,Z2217⟩,Z3417⟩,⟨⟨Z541,(R Z4941 u15 15),Z541,Z541⟩,⟨(R (R (R Z1550 u78 78) u86 86) u96 96),Z6042,(R (R (R Z1550 u78 78) u86 86) u96 96),(R (R (R Z1550 u78 78) u86 86) u96 96)⟩,⟨Z2585,(R Z7256 u64 64),Z2585,Z2585⟩,Z3645⟩,⟨⟨(R (R Z780 u15 15) u48 48),(R Z5156 u86 86),(R (R Z780 u15 15) u48 48),(R (R Z780 u15 15) u48 48)⟩,⟨Z1803,(R Z6390 u111 111),Z1803,Z1803⟩,⟨(R u53 Z2762 53),(R (R Z7640 u28 28) u111 111),(R u53 Z2762 53),(R u53 Z2762 53)⟩,Z3874⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R Z4540 u56 56) u120 120),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1163,Z5550,Z1163,Z1163⟩,⟨(R (R Z2055 u48 48) u56 56),(R Z6737 u28 28),(R (R Z2055 u48 48) u56 56),(R (R Z2055 u48 48) u56 56)⟩,(R u110 Z3204 110)⟩,⟨⟨(R u68 Z361 68),(R (R Z4841 u78 78) u109 109),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R (R (R Z1443 u91 91) u96 96) u124 124),(R Z5790 u109 109),(R (R (R Z1443 u91 91) u96 96) u124 124),(R (R (R Z1443 u91 91) u96 96) u124 124)⟩,⟨(R u60 Z2256 60),(R Z6998 u111 111),(R u60 Z2256 60),(R u60 Z2256 60)⟩,Z3471⟩,⟨⟨(R u68 Z587 68),(R (R (R Z4998 u15 15) u56 56) u120 120),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1599,Z6130,Z1599,Z1599⟩,⟨Z2649,(R (R Z7352 u28 28) u64 64),Z2649,Z2649⟩,Z3713⟩,⟨⟨Z899,(R (R (R Z5189 u56 56) u86 86) u120 120),Z899,Z899⟩,⟨(R u4 Z1836 4),Z6462,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2846 117),Z7662,(R u117 Z2846 117),(R u117 Z2846 117)⟩,(R Z3986 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4088 u15 15),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u4 Z980 4),Z5283,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u117 Z1907 117),Z6537,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u121 Z2943 121),(R Z7740 u64 64),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u65 Z208 65),(R Z4642 u109 109),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R (R Z1233 u96 96) u120 120),(R (R Z5676 u56 56) u120 120),(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,⟨(R u121 Z2125 121),Z6784,(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3319⟩,⟨⟨(R u65 Z427 65),(R Z4874 u78 78),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1497,(R (R Z5859 u56 56) u120 120),Z1497,Z1497⟩,⟨Z2412,(R Z7084 u28 28),Z2412,Z2412⟩,Z3563⟩,⟨⟨Z655,(R Z5045 u15 15),Z655,Z655⟩,⟨Z1706,Z6253,Z1706,Z1706⟩,⟨(R u53 Z2722 53),Z7444,(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3780⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z4270,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u53 Z1027 53),(R (R Z5369 u56 56) u120 120),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u110 Z1964 110),Z6578,(R u110 Z1964 110),(R u110 Z1964 110)⟩,⟨(R u121 Z2979 121),(R Z7824 u111 111),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R (R Z280 u78 78) u86 86),(R (R (R (R Z4747 u15 15) u56 56) u78 78) u120 120),(R (R Z280 u78 78) u86 86),(R (R Z280 u78 78) u86 86)⟩,⟨Z1305,(R (R Z5721 u56 56) u120 120),Z1305,Z1305⟩,⟨(R u110 Z2179 110),(R Z6830 u28 28),(R u110 Z2179 110),(R u110 Z2179 110)⟩,Z3372⟩,⟨⟨(R Z487 u78 78),(R (R Z4912 u15 15) u86 86),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R u32 Z1513 32),Z5990,(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨(R u112 (R Z2505 u111 111) 112),(R Z7136 u64 64),(R u112 (R Z2505 u111 111) 112),(R u112 (R Z2505 u111 111) 112)⟩,Z3615⟩,⟨⟨Z739,(R Z5103 u86 86),Z739,Z739⟩,⟨Z1764,Z6318,Z1764,Z1764⟩,⟨(R u117 Z2742 117),Z7569,(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3841⟩⟩,⟨⟨⟨(R u4 Z148 4),Z4414,(R u4 Z148 4),(R u4 Z148 4)⟩,⟨Z1129,(R Z5524 u109 109),Z1129,Z1129⟩,⟨Z2013,(R Z6670 u64 64),Z2013,Z2013⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨Z333,(R Z4793 u78 78),Z333,Z333⟩,⟨Z1336,(R (R Z5757 u56 56) u120 120),Z1336,Z1336⟩,⟨Z2225,Z6934,Z2225,Z2225⟩,Z3425⟩,⟨⟨(R u4 Z548 4),(R Z4951 u15 15),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u32 Z1555 32),Z6062,(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨Z2605,(R Z7296 u28 28),Z2605,Z2605⟩,Z3674⟩,⟨⟨Z811,(R Z5164 u86 86),Z811,Z811⟩,⟨Z1814,Z6409,Z1814,Z1814⟩,⟨(R u117 Z2787 117),Z7644,(R u117 Z2787 117),(R u117 Z2787 117)⟩,Z3878⟩⟩,⟨⟨⟨(R u68 Z167 68),(R (R Z4574 u56 56) u120 120),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1175,Z5557,Z1175,Z1175⟩,⟨(R u112 Z2065 112),(R Z6745 u111 111),(R u112 Z2065 112),(R u112 Z2065 112)⟩,(R (R Z3232 u59 59) u64 64)⟩,⟨⟨(R u68 Z371 68),(R Z4849 u78 78),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1447,Z5806,Z1447,Z1447⟩,⟨Z2270,(R Z7026 u64 64),Z2270,Z2270⟩,Z3491⟩,⟨⟨Z599,(R Z5006 u15 15),Z599,Z599⟩,⟨(R u32 Z1608 32),Z6150,(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨Z2665,(R Z7369 u64 64),Z2665,Z2665⟩,Z3727⟩,⟨⟨Z914,Z5224,Z914,Z914⟩,⟨(R u68 Z1851 68),(R Z6490 u64 64),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u57 Z2917 57),(R Z7681 u64 64),(R u57 Z2917 57),(R u57 Z2917 57)⟩,(R Z4008 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4026 u78 78),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z940,(R (R Z5254 u56 56) u120 120),Z940,Z940⟩,⟨(R u68 Z1860 68),(R Z6495 u28 28),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R (R u57 Z2929 57) u59 59),(R Z7691 u28 28),(R (R u57 Z2929 57) u59 59),(R (R u57 Z2929 57) u59 59)⟩⟩,⟨⟨(R u68 Z172 68),Z4603,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1180,Z5576,Z1180,Z1180⟩,⟨(R u57 Z2089 57),Z6754,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3244⟩,⟨⟨(R u68 Z379 68),(R (R (R Z4855 u56 56) u78 78) u120 120),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1472,(R Z5823 u109 109),Z1472,Z1472⟩,⟨(R Z2292 u124 124),(R Z7057 u28 28),(R Z2292 u124 124),(R Z2292 u124 124)⟩,Z3501⟩,⟨⟨(R Z621 u15 15),(R (R Z5013 u15 15) u109 109),(R Z621 u15 15),(R Z621 u15 15)⟩,⟨(R (R u32 (R Z1629 u28 28) 32) u64 64),Z6182,(R (R u32 (R Z1629 u28 28) 32) u64 64),(R (R u32 (R Z1629 u28 28) 32) u64 64)⟩,⟨(R u60 Z2675 60),Z7424,(R u60 Z2675 60),(R u60 Z2675 60)⟩,Z3738⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R (R Z4107 u15 15) u56 56) u120 120),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u68 Z1002 68),(R (R Z5299 u56 56) u120 120),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1928,Z6549,Z1928,Z1928⟩,⟨(R u60 (R u57 Z2948 57) 60),(R Z7753 u64 64),(R u60 (R u57 Z2948 57) 60),(R u60 (R u57 Z2948 57) 60)⟩⟩,⟨⟨Z230,(R (R Z4694 u56 56) u120 120),Z230,Z230⟩,⟨(R u57 (R u27 Z1248 27) 57),Z5696,(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩,⟨Z2145,(R Z6792 u64 64),Z2145,Z2145⟩,Z3331⟩,⟨⟨Z440,(R Z4889 u78 78),Z440,Z440⟩,⟨(R u32 Z1502 32),Z5914,(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨(R (R Z2426 u15 15) u48 48),Z7109,(R (R Z2426 u15 15) u48 48),(R (R Z2426 u15 15) u48 48)⟩,Z3574⟩,⟨⟨Z664,(R (R (R Z5053 u15 15) u56 56) u120 120),Z664,Z664⟩,⟨Z1734,Z6274,Z1734,Z1734⟩,⟨(R u53 Z2728 53),Z7451,(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3801⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z4294,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u53 Z1041 53),(R (R Z5378 u56 56) u120 120),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u110 Z1970 110),(R Z6618 u111 111),(R u110 Z1970 110),(R u110 Z1970 110)⟩,⟨(R u121 Z3037 121),(R Z7848 u64 64),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨Z304,(R (R Z4757 u78 78) u86 86),Z304,Z304⟩,⟨Z1317,(R Z5730 u109 109),Z1317,Z1317⟩,⟨Z2193,Z6843,Z2193,Z2193⟩,Z3384⟩,⟨⟨Z493,(R (R Z4919 u15 15) u86 86),Z493,Z493⟩,⟨Z1518,Z6010,Z1518,Z1518⟩,⟨(R u121 (R u117 Z2538 117) 121),Z7228,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3632⟩,⟨⟨(R Z753 u111 111),(R Z5139 u86 86),(R Z753 u111 111),(R Z753 u111 111)⟩,⟨Z1789,Z6342,Z1789,Z1789⟩,⟨(R u117 Z2751 117),(R Z7594 u111 111),(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3861⟩⟩,⟨⟨⟨(R u4 Z155 4),Z4505,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1151,Z5533,Z1151,Z1151⟩,⟨(R Z2028 u111 111),(R Z6702 u111 111),(R Z2028 u111 111),(R Z2028 u111 111)⟩,(R (R Z3181 u46 46) u64 64)⟩,⟨⟨(R u4 Z341 4),(R (R Z4818 u78 78) u109 109),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u27 Z1358 27),Z5774,(R u27 Z1358 27),(R u27 Z1358 27)⟩,⟨(R Z2238 u111 111),(R Z6970 u64 64),(R Z2238 u111 111),(R Z2238 u111 111)⟩,Z3445⟩,⟨⟨(R u4 Z564 4),(R Z4973 u15 15),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u27 Z1564 27),Z6094,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2613,(R Z7332 u28 28),Z2613,Z2613⟩,Z3689⟩,⟨⟨Z859,(R Z5178 u86 86),Z859,Z859⟩,⟨(R u4 Z1822 4),Z6442,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2819 53),Z7650,(R u53 Z2819 53),(R u53 Z2819 53)⟩,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4042 u78 78),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z966,(R (R Z5264 u56 56) u120 120),Z966,Z966⟩,⟨Z1865,(R Z6510 u28 28),Z1865,Z1865⟩,⟨(R u121 Z2933 121),(R Z7699 u28 28),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u1 Z176 1),(R (R Z4607 u56 56) u120 120),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u32 Z1187 32),Z5586,(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨(R u57 Z2097 57),Z6769,(R u57 Z2097 57),(R u57 Z2097 57)⟩,Z3259⟩,⟨⟨(R u1 Z392 1),(R (R Z4860 u78 78) u109 109),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1476,(R Z5830 u109 109),Z1476,Z1476⟩,⟨(R Z2320 u46 46),(R Z7071 u28 28),(R Z2320 u46 46),(R Z2320 u46 46)⟩,Z3530⟩,⟨⟨(R (R Z647 u78 78) u109 109),(R Z5023 u15 15),(R (R Z647 u78 78) u109 109),(R (R Z647 u78 78) u109 109)⟩,⟨Z1659,Z6206,Z1659,Z1659⟩,⟨(R (R Z2713 u120 120) u124 124),(R Z7433 u64 64),(R (R Z2713 u120 120) u124 124),(R (R Z2713 u120 120) u124 124)⟩,Z3753⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z4174 u56 56) u86 86) u120 120),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u68 Z1010 68),Z5305,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R Z1948 u46 46),Z6561,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u57 Z2952 57),(R (R Z7767 u64 64) u111 111),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z248,(R (R Z4719 u56 56) u120 120),Z248,Z248⟩,⟨(R u121 Z1270 121),(R (R Z5704 u56 56) u120 120),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2159 u46 46),(R Z6818 u28 28),(R Z2159 u46 46),(R Z2159 u46 46)⟩,Z3341⟩,⟨⟨Z459,(R (R (R Z4894 u56 56) u78 78) u120 120),Z459,Z459⟩,⟨Z1506,Z5966,Z1506,Z1506⟩,⟨(R u112 (R u110 Z2494 110) 112),(R Z7120 u28 28),(R u112 (R u110 Z2494 110) 112),(R u112 (R u110 Z2494 110) 112)⟩,Z3591⟩,⟨⟨(R Z676 u46 46),(R (R Z5065 u86 86) u109 109),(R Z676 u46 46),(R Z676 u46 46)⟩,⟨Z1744,Z6294,Z1744,Z1744⟩,⟨(R u53 Z2734 53),(R Z7488 u64 64),(R u53 Z2734 53),(R u53 Z2734 53)⟩,Z3823⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z4311,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u117 Z1067 117),Z5388,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1984,Z6634,Z1984,Z1984⟩,(R (R u60 (R (R Z3074 u28 28) u59 59) 60) u64 64)⟩,⟨⟨Z321,(R (R (R (R Z4764 u56 56) u78 78) u86 86) u120 120),Z321,Z321⟩,⟨Z1327,(R (R Z5743 u56 56) u120 120),Z1327,Z1327⟩,⟨Z2202,(R Z6855 u64 64),Z2202,Z2202⟩,Z3412⟩,⟨⟨Z526,(R Z4931 u15 15),Z526,Z526⟩,⟨(R (R (R Z1547 u78 78) u86 86) u96 96),Z6030,(R (R (R Z1547 u78 78) u86 86) u96 96),(R (R (R Z1547 u78 78) u86 86) u96 96)⟩,⟨Z2560,Z7250,Z2560,Z2560⟩,Z3641⟩,⟨⟨Z758,(R (R Z5149 u86 86) u109 109),Z758,Z758⟩,⟨Z1797,Z6361,Z1797,Z1797⟩,⟨(R u53 Z2759 53),(R Z7634 u28 28),(R u53 Z2759 53),(R u53 Z2759 53)⟩,Z3866⟩⟩,⟨⟨⟨(R u68 Z160 68),Z4517,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1158,Z5540,Z1158,Z1158⟩,⟨(R Z2052 u48 48),Z6732,(R Z2052 u48 48),(R Z2052 u48 48)⟩,(R u110 Z3198 110)⟩,⟨⟨(R u4 Z351 4),(R Z4825 u78 78),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R (R u27 Z1367 27) u59 59),(R (R Z5779 u56 56) u120 120),(R (R u27 Z1367 27) u59 59),(R (R u27 Z1367 27) u59 59)⟩,⟨Z2242,(R Z6981 u64 64),Z2242,Z2242⟩,Z3458⟩,⟨⟨(R u68 Z581 68),(R Z4992 u15 15),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1593,Z6118,Z1593,Z1593⟩,⟨(R Z2639 u59 59),(R Z7343 u28 28),(R Z2639 u59 59),(R Z2639 u59 59)⟩,Z3696⟩,⟨⟨Z885,(R (R (R Z5183 u56 56) u86 86) u120 120),Z885,Z885⟩,⟨(R u4 Z1831 4),Z6454,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2843 117),Z7655,(R u117 Z2843 117),(R u117 Z2843 117)⟩,(R (R Z3974 u15 15) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4078 u15 15),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z970,Z5276,Z970,Z970⟩,⟨(R u53 Z1885 53),(R (R Z6530 u28 28) u64 64),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u121 Z2938 121),(R (R Z7722 u28 28) u64 64),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u65 Z202 65),(R (R (R Z4634 u56 56) u109 109) u120 120),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R (R Z1229 u86 86) u96 96),(R (R Z5668 u56 56) u120 120),(R (R Z1229 u86 86) u96 96),(R (R Z1229 u86 86) u96 96)⟩,⟨(R u121 Z2117 121),Z6781,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u112 Z3293 112)⟩,⟨⟨(R u65 Z421 65),(R (R Z4868 u78 78) u109 109),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1487,(R (R Z5853 u56 56) u120 120),Z1487,Z1487⟩,⟨(R u112 (R u110 Z2388 110) 112),(R Z7079 u111 111),(R u112 (R u110 Z2388 110) 112),(R u112 (R u110 Z2388 110) 112)⟩,Z3540⟩,⟨⟨(R Z651 u109 109),(R (R (R (R Z5032 u15 15) u56 56) u109 109) u120 120),(R Z651 u109 109),(R Z651 u109 109)⟩,⟨(R u65 Z1692 65),Z6226,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2717 u120 120) u124 124),(R Z7439 u28 28),(R (R Z2717 u120 120) u124 124),(R (R Z2717 u120 120) u124 124)⟩,Z3763⟩⟩,⟨⟨⟨Z35,(R (R Z4238 u56 56) u120 120),Z35,Z35⟩,⟨(R u68 Z1016 68),Z5338,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u110 Z1959 110),(R Z6567 u64 64),(R u110 Z1959 110),(R u110 Z1959 110)⟩,⟨(R u57 Z2956 57),(R (R Z7816 u64 64) u111 111),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R (R Z275 u78 78) u86 86),(R (R Z4741 u15 15) u78 78),(R (R Z275 u78 78) u86 86),(R (R Z275 u78 78) u86 86)⟩,⟨(R Z1282 u91 91),Z5716,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R u110 Z2175 110),Z6823,(R u110 Z2175 110),(R u110 Z2175 110)⟩,Z3355⟩,⟨⟨Z466,(R (R Z4904 u15 15) u86 86),Z466,Z466⟩,⟨Z1510,Z5982,Z1510,Z1510⟩,⟨(R u112 Z2498 112),Z7132,(R u112 Z2498 112),(R u112 Z2498 112)⟩,Z3596⟩,⟨⟨Z734,(R (R (R Z5084 u56 56) u86 86) u120 120),Z734,Z734⟩,⟨Z1761,Z6309,Z1761,Z1761⟩,⟨(R u117 Z2738 117),(R Z7530 u64 64),(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3837⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R Z4405 u56 56) u120 120),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1098,(R (R Z5408 u56 56) u120 120),Z1098,Z1098⟩,⟨Z2003,Z6654,Z2003,Z2003⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨Z328,(R Z4774 u78 78),Z328,Z328⟩,⟨Z1331,(R Z5753 u109 109),Z1331,Z1331⟩,⟨Z2219,Z6904,Z2219,Z2219⟩,Z3420⟩,⟨⟨(R Z543 u91 91),(R (R Z4944 u15 15) u109 109),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R (R (R Z1552 u78 78) u86 86) u96 96),Z6050,(R (R (R Z1552 u78 78) u86 86) u96 96),(R (R (R Z1552 u78 78) u86 86) u96 96)⟩,⟨Z2600,(R (R Z7291 u64 64) u111 111),Z2600,Z2600⟩,Z3647⟩,⟨⟨(R u112 Z791 112),(R (R Z5157 u86 86) u109 109),(R u112 Z791 112),(R u112 Z791 112)⟩,⟨Z1805,Z6394,Z1805,Z1805⟩,⟨(R u53 Z2763 53),(R Z7641 u28 28),(R u53 Z2763 53),(R u53 Z2763 53)⟩,Z3875⟩⟩,⟨⟨⟨(R u68 Z164 68),Z4546,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1164,(R Z5551 u109 109),Z1164,Z1164⟩,⟨(R (R Z2056 u48 48) u56 56),Z6738,(R (R Z2056 u48 48) u56 56),(R (R Z2056 u48 48) u56 56)⟩,Z3206⟩,⟨⟨(R u68 Z365 68),(R Z4843 u78 78),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R (R Z1444 u91 91) u124 124),(R (R (R Z5792 u56 56) u109 109) u120 120),(R (R Z1444 u91 91) u124 124),(R (R Z1444 u91 91) u124 124)⟩,⟨(R u60 Z2258 60),(R Z7000 u64 64),(R u60 Z2258 60),(R u60 Z2258 60)⟩,Z3472⟩,⟨⟨(R u68 Z589 68),(R Z5001 u15 15),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R (R Z1600 u91 91) u96 96),Z6138,(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,⟨Z2659,Z7356,Z2659,Z2659⟩,Z3719⟩,⟨⟨Z905,(R Z5192 u86 86),Z905,Z905⟩,⟨(R u4 Z1837 4),Z6466,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2847 117),(R Z7666 u64 64),(R u117 Z2847 117),(R u117 Z2847 117)⟩,(R Z3988 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4090 u15 15) u109 109),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u4 Z982 4),Z5284,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u117 Z1909 117),Z6538,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u121 Z2944 121),Z7743,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u65 Z212 65),Z4674,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R (R (R Z1234 u86 86) u96 96) u120 120),Z5678,(R (R (R Z1234 u86 86) u96 96) u120 120),(R (R (R Z1234 u86 86) u96 96) u120 120)⟩,⟨(R Z2131 u109 109),Z6787,(R Z2131 u109 109),(R Z2131 u109 109)⟩,Z3321⟩,⟨⟨(R u65 Z428 65),(R Z4875 u78 78),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1498,Z5862,Z1498,Z1498⟩,⟨Z2413,Z7085,Z2413,Z2413⟩,Z3564⟩,⟨⟨Z657,(R Z5046 u15 15),Z657,Z657⟩,⟨Z1712,Z6254,Z1712,Z1712⟩,⟨(R u53 Z2724 53),Z7445,(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3782⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z4274,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u53 Z1032 53),Z5372,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u110 Z1965 110),(R Z6598 u64 64),(R u110 Z1965 110),(R u110 Z1965 110)⟩,⟨(R u121 Z2980 121),(R (R Z7831 u64 64) u111 111),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z281,(R (R Z4749 u15 15) u78 78),Z281,Z281⟩,⟨(R Z1310 u28 28),Z5723,(R Z1310 u28 28),(R Z1310 u28 28)⟩,⟨(R u110 Z2180 110),(R Z6831 u28 28),(R u110 Z2180 110),(R u110 Z2180 110)⟩,Z3373⟩,⟨⟨(R Z488 u78 78),(R (R (R Z4913 u15 15) u86 86) u109 109),(R Z488 u78 78),(R Z488 u78 78)⟩,⟨(R u32 Z1514 32),Z5994,(R u32 Z1514 32),(R u32 Z1514 32)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z7144 u64 64),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3616⟩,⟨⟨Z742,(R (R (R Z5111 u56 56) u86 86) u120 120),Z742,Z742⟩,⟨Z1765,Z6322,Z1765,Z1765⟩,⟨(R u117 Z2744 117),(R Z7577 u64 64),(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3854⟩⟩,⟨⟨⟨(R u4 Z149 4),Z4418,(R u4 Z149 4),(R u4 Z149 4)⟩,⟨Z1134,Z5526,Z1134,Z1134⟩,⟨(R Z2024 u111 111),(R Z6678 u111 111),(R Z2024 u111 111),(R Z2024 u111 111)⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨Z334,(R (R (R Z4795 u56 56) u78 78) u120 120),Z334,Z334⟩,⟨Z1337,(R Z5762 u109 109),Z1337,Z1337⟩,⟨Z2230,Z6938,Z2230,Z2230⟩,Z3427⟩,⟨⟨(R u4 Z551 4),(R Z4967 u15 15),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u32 Z1557 32),Z6070,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2607,Z7297,Z2607,Z2607⟩,Z3675⟩,⟨⟨(R u1 Z814 1),(R (R Z5167 u86 86) u109 109),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1815,Z6410,Z1815,Z1815⟩,⟨(R (R Z2805 u86 86) u120 120),Z7645,(R (R Z2805 u86 86) u120 120),(R (R Z2805 u86 86) u120 120)⟩,Z3879⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R Z4576 u56 56) u120 120),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1176,(R Z5560 u109 109),Z1176,Z1176⟩,⟨(R u112 Z2067 112),Z6746,(R u112 Z2067 112),(R u112 Z2067 112)⟩,(R (R Z3233 u59 59) u64 64)⟩,⟨⟨(R u68 Z372 68),(R Z4850 u78 78),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1464,(R (R Z5807 u56 56) u120 120),Z1464,Z1464⟩,⟨(R u112 Z2273 112),(R (R Z7035 u64 64) u111 111),(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3495⟩,⟨⟨Z605,(R Z5007 u15 15),Z605,Z605⟩,⟨(R u32 Z1609 32),(R Z6158 u111 111),(R u32 Z1609 32),(R u32 Z1609 32)⟩,⟨Z2666,(R (R Z7396 u64 64) u111 111),Z2666,Z2666⟩,Z3729⟩,⟨⟨(R Z915 u86 86),Z5226,(R Z915 u86 86),(R Z915 u86 86)⟩,⟨(R u68 Z1853 68),(R Z6491 u64 64),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u57 Z2918 57),(R (R Z7686 u64 64) u111 111),(R u57 Z2918 57),(R u57 Z2918 57)⟩,(R Z4011 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4028 u78 78),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z950,Z5256,Z950,Z950⟩,⟨(R u68 Z1862 68),(R Z6497 u28 28),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u121 Z2930 121),(R Z7692 u28 28),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u68 Z173 68),Z4604,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1181,(R (R Z5577 u56 56) u120 120),Z1181,Z1181⟩,⟨(R u57 Z2091 57),Z6764,(R u57 Z2091 57),(R u57 Z2091 57)⟩,Z3246⟩,⟨⟨Z384,(R Z4857 u78 78),Z384,Z384⟩,⟨Z1473,(R (R (R Z5824 u56 56) u109 109) u120 120),Z1473,Z1473⟩,⟨(R Z2316 u46 46),Z7058,(R Z2316 u46 46),(R Z2316 u46 46)⟩,Z3506⟩,⟨⟨Z637,(R Z5015 u15 15),Z637,Z637⟩,⟨(R (R u32 Z1630 32) u64 64),(R Z6190 u28 28),(R (R u32 Z1630 32) u64 64),(R (R u32 Z1630 32) u64 64)⟩,⟨(R u60 Z2680 60),Z7425,(R u60 Z2680 60),(R u60 Z2680 60)⟩,Z3739⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R (R Z4108 u15 15) u56 56) u120 120),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u68 Z1004 68),Z5301,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1937,Z6550,Z1937,Z1937⟩,⟨(R u60 (R u57 Z2949 57) 60),(R Z7758 u64 64),(R u60 (R u57 Z2949 57) 60),(R u60 (R u57 Z2949 57) 60)⟩⟩,⟨⟨Z237,(R (R Z4714 u56 56) u120 120),Z237,Z237⟩,⟨(R u57 (R u27 Z1250 27) 57),(R (R Z5698 u56 56) u120 120),(R u57 (R u27 Z1250 27) 57),(R u57 (R u27 Z1250 27) 57)⟩,⟨Z2151,(R Z6795 u28 28),Z2151,Z2151⟩,Z3333⟩,⟨⟨Z450,(R (R (R Z4890 u56 56) u78 78) u120 120),Z450,Z450⟩,⟨(R u32 Z1503 32),Z5954,(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨(R u112 (R u110 Z2491 110) 112),(R Z7117 u64 64),(R u112 (R u110 Z2491 110) 112),(R u112 (R u110 Z2491 110) 112)⟩,Z3575⟩,⟨⟨Z666,(R Z5056 u15 15),Z666,Z666⟩,⟨Z1735,(R Z6282 u111 111),Z1735,Z1735⟩,⟨(R u53 Z2729 53),(R Z7452 u64 64),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3803⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R (R Z4298 u56 56) u120 120),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u53 Z1043 53),Z5380,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z1973,Z6622,Z1973,Z1973⟩,⟨(R u121 Z3039 121),(R (R Z7852 u64 64) u111 111),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R Z306 u15 15),(R (R Z4758 u78 78) u86 86),(R Z306 u15 15),(R Z306 u15 15)⟩,⟨Z1320,Z5738,Z1320,Z1320⟩,⟨Z2194,(R Z6845 u111 111),Z2194,Z2194⟩,Z3385⟩,⟨⟨(R Z515 u15 15),(R (R Z4920 u15 15) u86 86),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1519,(R Z6018 u111 111),Z1519,Z1519⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7229,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3633⟩,⟨⟨(R Z754 u111 111),(R (R (R Z5144 u56 56) u86 86) u120 120),(R Z754 u111 111),(R Z754 u111 111)⟩,⟨Z1790,(R Z6346 u64 64),Z1790,Z1790⟩,⟨(R u117 Z2752 117),(R Z7596 u64 64),(R u117 Z2752 117),(R u117 Z2752 117)⟩,Z3862⟩⟩,⟨⟨⟨(R u4 Z156 4),Z4507,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1153,(R Z5534 u109 109),Z1153,Z1153⟩,⟨(R Z2029 u111 111),(R (R Z6706 u64 64) u111 111),(R Z2029 u111 111),(R Z2029 u111 111)⟩,(R (R Z3182 u46 46) u64 64)⟩,⟨⟨(R u4 Z345 4),(R Z4820 u78 78),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R (R (R u27 Z1363 27) u28 28) u59 59),(R (R Z5775 u56 56) u120 120),(R (R (R u27 Z1363 27) u28 28) u59 59),(R (R (R u27 Z1363 27) u28 28) u59 59)⟩,⟨Z2239,Z6972,Z2239,Z2239⟩,Z3446⟩,⟨⟨(R u68 Z574 68),(R (R (R Z4975 u15 15) u56 56) u120 120),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u27 Z1566 27),(R Z6098 u64 64),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2623,Z7333,Z2623,Z2623⟩,Z3690⟩,⟨⟨Z864,(R (R (R Z5179 u56 56) u86 86) u120 120),Z864,Z864⟩,⟨(R u4 Z1825 4),(R Z6446 u64 64),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2820 53),(R Z7651 u64 64),(R u53 Z2820 53),(R u53 Z2820 53)⟩,Z3884⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4058 u15 15),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z967 u91 91),Z5266,(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1871,(R Z6514 u28 28),Z1871,Z1871⟩,⟨(R u121 Z2934 121),(R Z7700 u28 28),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u1 Z180 1),(R (R Z4608 u56 56) u120 120),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u32 Z1193 32),Z5654,(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨(R u57 Z2100 57),Z6773,(R u57 Z2100 57),(R u57 Z2100 57)⟩,(R Z3260 u111 111)⟩,⟨⟨(R u1 Z398 1),(R Z4863 u78 78),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1479,(R (R (R Z5833 u56 56) u109 109) u120 120),Z1479,Z1479⟩,⟨Z2321,Z7072,Z2321,Z2321⟩,Z3531⟩,⟨⟨(R (R Z648 u78 78) u109 109),(R (R (R Z5025 u15 15) u56 56) u120 120),(R (R Z648 u78 78) u109 109),(R (R Z648 u78 78) u109 109)⟩,⟨(R u1 Z1663 1),Z6210,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2714 u120 120) u124 124),(R Z7434 u28 28),(R (R Z2714 u120 120) u124 124),(R (R Z2714 u120 120) u124 124)⟩,Z3754⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4190,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u68 Z1012 68),(R (R Z5308 u56 56) u120 120),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R Z1949 u46 46),Z6562,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u57 Z2953 57),(R Z7768 u64 64),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z249,(R (R Z4720 u56 56) u120 120),Z249,Z249⟩,⟨(R u121 Z1271 121),Z5708,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2161 u46 46),Z6819,(R Z2161 u46 46),(R Z2161 u46 46)⟩,Z3351⟩,⟨⟨Z461,(R (R (R Z4899 u56 56) u78 78) u120 120),Z461,Z461⟩,⟨Z1507,Z5970,Z1507,Z1507⟩,⟨(R u112 (R u110 Z2495 110) 112),(R (R Z7127 u28 28) u64 64),(R u112 (R u110 Z2495 110) 112),(R u112 (R u110 Z2495 110) 112)⟩,Z3593⟩,⟨⟨(R Z677 u46 46),(R (R (R Z5069 u56 56) u86 86) u120 120),(R Z677 u46 46),(R Z677 u46 46)⟩,⟨Z1746,Z6298,Z1746,Z1746⟩,⟨(R u53 Z2735 53),Z7502,(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3830⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z4382,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u117 Z1069 117),Z5389,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1986,(R Z6642 u111 111),Z1986,Z1986⟩,(R (R u60 (R (R Z3075 u28 28) u59 59) 60) u64 64)⟩,⟨⟨Z322,(R (R Z4766 u78 78) u86 86),Z322,Z322⟩,⟨Z1328,Z5745,Z1328,Z1328⟩,⟨Z2207,(R (R Z6882 u64 64) u111 111),Z2207,Z2207⟩,Z3413⟩,⟨⟨Z532,(R (R (R Z4933 u15 15) u56 56) u120 120),Z532,Z532⟩,⟨(R (R Z1548 u86 86) u96 96),Z6034,(R (R Z1548 u86 86) u96 96),(R (R Z1548 u86 86) u96 96)⟩,⟨Z2576,Z7252,Z2576,Z2576⟩,Z3642⟩,⟨⟨(R u32 Z770 32),(R Z5151 u86 86),(R u32 Z770 32),(R u32 Z770 32)⟩,⟨Z1799,Z6362,Z1799,Z1799⟩,⟨(R u53 Z2760 53),(R Z7637 u28 28),(R u53 Z2760 53),(R u53 Z2760 53)⟩,Z3868⟩⟩,⟨⟨⟨(R u68 Z161 68),Z4520,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1160,Z5545,Z1160,Z1160⟩,⟨(R Z2053 u56 56),Z6733,(R Z2053 u56 56),(R Z2053 u56 56)⟩,(R u110 Z3200 110)⟩,⟨⟨(R u4 Z352 4),(R Z4839 u78 78),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R (R Z1441 u91 91) u96 96),(R (R Z5784 u56 56) u120 120),(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨(R u60 Z2245 60),(R Z6982 u28 28),(R u60 Z2245 60),(R u60 Z2245 60)⟩,Z3469⟩,⟨⟨(R u68 Z583 68),(R Z4993 u15 15),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1594,(R Z6126 u28 28),Z1594,Z1594⟩,⟨Z2647,(R Z7344 u28 28),Z2647,Z2647⟩,Z3707⟩,⟨⟨Z888,(R Z5185 u86 86),Z888,Z888⟩,⟨(R u4 Z1833 4),Z6456,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2844 117),(R Z7657 u111 111),(R u117 Z2844 117),(R u117 Z2844 117)⟩,(R (R Z3976 u15 15) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4080 u15 15),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u4 Z973 4),Z5279,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u117 Z1900 117),(R (R Z6531 u28 28) u64 64),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u121 Z2939 121),(R (R Z7726 u28 28) u64 64),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u65 Z206 65),(R (R (R Z4635 u56 56) u109 109) u120 120),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R (R (R Z1230 u86 86) u96 96) u120 120),Z5671,(R (R (R Z1230 u86 86) u96 96) u120 120),(R (R (R Z1230 u86 86) u96 96) u120 120)⟩,⟨(R u121 Z2119 121),(R Z6782 u28 28),(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R (R (R Z3312 u96 96) u120 120) u124 124)⟩,⟨⟨(R u65 Z422 65),(R Z4870 u78 78),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1495,Z5856,Z1495,Z1495⟩,⟨(R u110 Z2391 110),Z7080,(R u110 Z2391 110),(R u110 Z2391 110)⟩,Z3548⟩,⟨⟨Z653,(R Z5042 u15 15),Z653,Z653⟩,⟨(R u65 Z1698 65),Z6234,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2718 u120 120) u124 124),(R (R Z7441 u28 28) u111 111),(R (R Z2718 u120 120) u124 124),(R (R Z2718 u120 120) u124 124)⟩,Z3775⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R Z4239 u56 56) u120 120),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1018,(R (R Z5359 u56 56) u120 120),Z1018,Z1018⟩,⟨(R u110 Z1961 110),(R Z6568 u64 64),(R u110 Z1961 110),(R u110 Z1961 110)⟩,⟨(R u121 Z2977 121),(R Z7817 u64 64),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R Z277 u86 86),(R (R Z4742 u15 15) u78 78),(R Z277 u86 86),(R Z277 u86 86)⟩,⟨Z1288,Z5719,Z1288,Z1288⟩,⟨Z2176,(R Z6828 u64 64),Z2176,Z2176⟩,Z3357⟩,⟨⟨Z469,(R (R Z4905 u15 15) u86 86),Z469,Z469⟩,⟨(R u32 Z1511 32),(R Z5986 u28 28),(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨(R u112 Z2499 112),(R Z7134 u111 111),(R u112 Z2499 112),(R u112 Z2499 112)⟩,Z3613⟩,⟨⟨Z736,(R Z5086 u86 86),Z736,Z736⟩,⟨Z1762,Z6310,Z1762,Z1762⟩,⟨(R u117 Z2740 117),(R Z7567 u28 28),(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3839⟩⟩,⟨⟨⟨(R u4 Z144 4),(R (R Z4406 u56 56) u120 120),(R u4 Z144 4),(R u4 Z144 4)⟩,⟨Z1100,(R (R Z5414 u56 56) u120 120),Z1100,Z1100⟩,⟨Z2007,(R Z6662 u111 111),Z2007,Z2007⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨Z329,(R (R (R Z4780 u56 56) u78 78) u120 120),Z329,Z329⟩,⟨Z1332,Z5755,Z1332,Z1332⟩,⟨Z2223,(R Z6916 u64 64),Z2223,Z2223⟩,Z3422⟩,⟨⟨(R Z544 u91 91),(R Z4947 u15 15),(R Z544 u91 91),(R Z544 u91 91)⟩,⟨Z1553,Z6054,Z1553,Z1553⟩,⟨Z2601,(R Z7292 u64 64),Z2601,Z2601⟩,Z3651⟩,⟨⟨(R u112 Z793 112),(R (R (R Z5161 u56 56) u86 86) u120 120),(R u112 Z793 112),(R u112 Z793 112)⟩,⟨Z1808,(R Z6398 u64 64),Z1808,Z1808⟩,⟨(R u117 Z2784 117),(R (R Z7642 u28 28) u64 64),(R u117 Z2784 117),(R u117 Z2784 117)⟩,Z3876⟩⟩,⟨⟨⟨(R u68 Z165 68),Z4548,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1165,Z5553,Z1165,Z1165⟩,⟨(R u112 Z2058 112),Z6739,(R u112 Z2058 112),(R u112 Z2058 112)⟩,Z3211⟩,⟨⟨(R u68 Z366 68),(R (R (R Z4845 u56 56) u78 78) u120 120),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R (R (R Z1445 u91 91) u96 96) u124 124),(R Z5794 u109 109),(R (R (R Z1445 u91 91) u96 96) u124 124),(R (R (R Z1445 u91 91) u96 96) u124 124)⟩,⟨(R Z2264 u48 48),(R Z7008 u64 64),(R Z2264 u48 48),(R Z2264 u48 48)⟩,Z3475⟩,⟨⟨(R u68 Z590 68),(R Z5003 u15 15),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R (R Z1601 u91 91) u96 96),Z6142,(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨Z2660,Z7357,Z2660,Z2660⟩,Z3725⟩,⟨⟨(R Z911 u86 86),(R (R Z5204 u56 56) u120 120),(R Z911 u86 86),(R Z911 u86 86)⟩,⟨(R u4 Z1838 4),Z6470,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2848 117),(R Z7672 u64 64),(R u117 Z2848 117),(R u117 Z2848 117)⟩,(R Z3994 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4102 u15 15),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u4 Z986 4),(R Z5286 u109 109),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u117 Z1913 117),Z6541,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u121 Z2945 121),(R Z7747 u64 64),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u65 Z218 65),(R (R Z4678 u56 56) u120 120),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1235,(R (R (R Z5683 u56 56) u109 109) u120 120),Z1235,Z1235⟩,⟨Z2136,Z6788,Z2136,Z2136⟩,Z3323⟩,⟨⟨(R u65 Z430 65),(R (R Z4877 u78 78) u109 109),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1499,(R (R Z5864 u56 56) u120 120),Z1499,Z1499⟩,⟨Z2415,Z7097,Z2415,Z2415⟩,Z3566⟩,⟨⟨Z658,(R (R (R Z5047 u15 15) u56 56) u120 120),Z658,Z658⟩,⟨Z1718,Z6262,Z1718,Z1718⟩,⟨(R u53 Z2725 53),Z7447,(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3784⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z4278,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u53 Z1036 53),Z5373,(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨Z1966,Z6602,Z1966,Z1966⟩,⟨(R u121 Z2981 121),(R (R Z7841 u64 64) u111 111),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z291,(R (R Z4752 u78 78) u86 86),Z291,Z291⟩,⟨(R Z1311 u28 28),Z5724,(R Z1311 u28 28),(R Z1311 u28 28)⟩,⟨(R u110 Z2181 110),(R (R Z6838 u28 28) u64 64),(R u110 Z2181 110),(R u110 Z2181 110)⟩,Z3375⟩,⟨⟨Z490,(R (R Z4915 u15 15) u86 86),Z490,Z490⟩,⟨(R u32 Z1515 32),Z5998,(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R (R Z7171 u64 64) u111 111),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3619⟩,⟨⟨Z743,(R Z5113 u86 86),Z743,Z743⟩,⟨Z1782,Z6326,Z1782,Z1782⟩,⟨(R u117 Z2745 117),(R Z7579 u28 28),(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3858⟩⟩,⟨⟨⟨(R u4 Z152 4),Z4469,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1135,(R (R Z5528 u56 56) u120 120),Z1135,Z1135⟩,⟨(R Z2025 u111 111),Z6682,(R Z2025 u111 111),(R Z2025 u111 111)⟩,Z3158⟩,⟨⟨(R u4 Z335 4),(R Z4797 u78 78),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1338,(R (R (R Z5764 u56 56) u109 109) u120 120),Z1338,Z1338⟩,⟨Z2235,Z6940,Z2235,Z2235⟩,Z3430⟩,⟨⟨(R u4 Z555 4),(R Z4968 u15 15),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u32 (R u27 Z1558 27) 32),Z6078,(R u32 (R u27 Z1558 27) 32),(R u32 (R u27 Z1558 27) 32)⟩,⟨Z2608,Z7301,Z2608,Z2608⟩,Z3677⟩,⟨⟨(R u65 Z840 65),(R (R (R (R Z5168 u56 56) u86 86) u109 109) u120 120),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1816,Z6418,Z1816,Z1816⟩,⟨Z2806,Z7646,Z2806,Z2806⟩,Z3880⟩⟩,⟨⟨⟨(R u68 Z169 68),Z4582,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1177,(R (R (R Z5562 u56 56) u109 109) u120 120),Z1177,Z1177⟩,⟨(R Z2079 u120 120),(R Z6747 u64 64),(R Z2079 u120 120),(R Z2079 u120 120)⟩,(R (R Z3234 u59 59) u64 64)⟩,⟨⟨(R u68 Z373 68),(R (R Z4851 u78 78) u109 109),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1469,Z5809,Z1469,Z1469⟩,⟨(R u112 Z2275 112),Z7041,(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3496⟩,⟨⟨Z606,(R (R (R Z5008 u15 15) u56 56) u120 120),Z606,Z606⟩,⟨(R u32 Z1614 32),Z6162,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨(R u60 Z2668 60),(R Z7400 u28 28),(R u60 Z2668 60),(R u60 Z2668 60)⟩,Z3733⟩,⟨⟨Z917,Z5229,Z917,Z917⟩,⟨(R u68 Z1854 68),(R Z6492 u64 64),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u57 Z2926 57),(R Z7687 u64 64),(R u57 Z2926 57),(R u57 Z2926 57)⟩,(R Z4012 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R (R Z4034 u56 56) u78 78) u120 120),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z956,Z5259,Z956,Z956⟩,⟨(R u68 Z1863 68),(R Z6502 u28 28),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u121 Z2931 121),(R (R Z7694 u28 28) u111 111),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u68 Z174 68),(R (R Z4605 u56 56) u120 120),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1182,(R (R Z5582 u56 56) u120 120),Z1182,Z1182⟩,⟨(R u57 Z2093 57),Z6767,(R u57 Z2093 57),(R u57 Z2093 57)⟩,Z3255⟩,⟨⟨Z387,(R Z4858 u78 78),Z387,Z387⟩,⟨Z1474,(R Z5826 u109 109),Z1474,Z1474⟩,⟨(R Z2318 u46 46),(R Z7067 u64 64),(R Z2318 u46 46),(R Z2318 u46 46)⟩,Z3527⟩,⟨⟨Z639,(R (R (R Z5017 u15 15) u56 56) u120 120),Z639,Z639⟩,⟨(R (R u32 (R Z1631 u28 28) 32) u64 64),Z6193,(R (R u32 (R Z1631 u28 28) 32) u64 64),(R (R u32 (R Z1631 u28 28) 32) u64 64)⟩,⟨(R u60 Z2681 60),Z7426,(R u60 Z2681 60),(R u60 Z2681 60)⟩,Z3741⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4114 u15 15),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u68 Z1006 68),Z5302,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1940,(R Z6557 u111 111),Z1940,Z1940⟩,⟨(R u60 (R u57 Z2950 57) 60),(R Z7760 u111 111),(R u60 (R u57 Z2950 57) 60),(R u60 (R u57 Z2950 57) 60)⟩⟩,⟨⟨Z238,(R (R Z4717 u56 56) u120 120),Z238,Z238⟩,⟨(R u57 (R u27 Z1251 27) 57),Z5700,(R u57 (R u27 Z1251 27) 57),(R u57 (R u27 Z1251 27) 57)⟩,⟨Z2152,Z6798,Z2152,Z2152⟩,Z3337⟩,⟨⟨Z452,(R Z4892 u78 78),Z452,Z452⟩,⟨(R u32 Z1504 32),Z5958,(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R u112 (R u110 Z2492 110) 112),(R Z7118 u28 28),(R u112 (R u110 Z2492 110) 112),(R u112 (R u110 Z2492 110) 112)⟩,Z3577⟩,⟨⟨Z669,(R Z5061 u86 86),Z669,Z669⟩,⟨Z1736,Z6286,Z1736,Z1736⟩,⟨(R u53 Z2731 53),(R Z7460 u64 64),(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3806⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z4306,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u117 Z1064 117),Z5381,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1977,(R Z6626 u64 64),Z1977,Z1977⟩,(R (R Z3050 u91 91) u124 124)⟩,⟨⟨Z316,(R (R (R Z4760 u78 78) u86 86) u109 109),Z316,Z316⟩,⟨Z1325,(R (R Z5739 u56 56) u120 120),Z1325,Z1325⟩,⟨Z2196,Z6846,Z2196,Z2196⟩,Z3386⟩,⟨⟨Z520,(R Z4921 u15 15),Z520,Z520⟩,⟨Z1520,Z6022,Z1520,Z1520⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z7237 u64 64),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3635⟩,⟨⟨(R Z755 u111 111),(R Z5146 u86 86),(R Z755 u111 111),(R Z755 u111 111)⟩,⟨Z1791,Z6350,Z1791,Z1791⟩,⟨Z2753,(R Z7604 u64 64),Z2753,Z2753⟩,Z3863⟩⟩,⟨⟨⟨(R u4 Z157 4),Z4513,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1154,Z5536,Z1154,Z1154⟩,⟨Z2030,(R Z6710 u64 64),Z2030,Z2030⟩,(R Z3183 u46 46)⟩,⟨⟨(R u4 Z346 4),(R (R (R Z4822 u56 56) u78 78) u120 120),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R (R (R u27 Z1364 27) u28 28) u59 59),Z5777,(R (R (R u27 Z1364 27) u28 28) u59 59),(R (R (R u27 Z1364 27) u28 28) u59 59)⟩,⟨(R Z2240 u111 111),Z6973,(R Z2240 u111 111),(R Z2240 u111 111)⟩,Z3455⟩,⟨⟨(R u68 Z577 68),(R Z4977 u15 15),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1568,Z6106,Z1568,Z1568⟩,⟨(R Z2634 u59 59),Z7334,(R Z2634 u59 59),(R Z2634 u59 59)⟩,Z3691⟩,⟨⟨Z877,(R Z5181 u86 86),Z877,Z877⟩,⟨(R u4 Z1827 4),(R Z6450 u28 28),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2821 53),Z7653,(R u53 Z2821 53),(R u53 Z2821 53)⟩,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4066 u15 15),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z968 u91 91),Z5271,(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u53 Z1877 53),(R Z6526 u28 28),(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨(R u121 Z2936 121),(R (R Z7704 u28 28) u64 64),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u1 Z186 1),Z4614,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u32 Z1196 32),(R (R Z5659 u56 56) u120 120),(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨(R u57 Z2102 57),Z6774,(R u57 Z2102 57),(R u57 Z2102 57)⟩,(R Z3261 u111 111)⟩,⟨⟨(R u65 Z415 65),(R (R (R Z4864 u56 56) u78 78) u120 120),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1481,(R (R (R Z5834 u56 56) u109 109) u120 120),Z1481,Z1481⟩,⟨(R u112 (R u110 Z2385 110) 112),Z7073,(R u112 (R u110 Z2385 110) 112),(R u112 (R u110 Z2385 110) 112)⟩,Z3534⟩,⟨⟨(R (R Z649 u78 78) u109 109),(R Z5027 u15 15),(R (R Z649 u78 78) u109 109),(R (R Z649 u78 78) u109 109)⟩,⟨Z1680,Z6214,Z1680,Z1680⟩,⟨(R Z2715 u120 120),(R Z7435 u28 28),(R Z2715 u120 120),(R Z2715 u120 120)⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4198,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u68 Z1013 68),(R (R Z5309 u56 56) u120 120),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u110 Z1952 110),(R Z6565 u64 64),(R u110 Z1952 110),(R u110 Z1952 110)⟩,⟨(R u57 Z2954 57),(R (R Z7795 u64 64) u111 111),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z250,(R (R Z4737 u15 15) u78 78),Z250,Z250⟩,⟨(R u121 Z1279 121),Z5711,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u110 Z2167 110),Z6820,(R u110 Z2167 110),(R u110 Z2167 110)⟩,Z3352⟩,⟨⟨Z462,(R (R (R Z4900 u56 56) u78 78) u120 120),Z462,Z462⟩,⟨Z1508,Z5974,Z1508,Z1508⟩,⟨(R u112 (R u110 Z2496 110) 112),Z7128,(R u112 (R u110 Z2496 110) 112),(R u112 (R u110 Z2496 110) 112)⟩,Z3594⟩,⟨⟨Z732,(R Z5074 u86 86),Z732,Z732⟩,⟨Z1755,Z6302,Z1755,Z1755⟩,⟨(R u53 Z2736 53),(R Z7512 u28 28),(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3833⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z4386,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1088,(R (R (R Z5393 u56 56) u109 109) u120 120),Z1088,Z1088⟩,⟨Z1995,Z6646,Z1995,Z1995⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨Z323,(R (R Z4767 u78 78) u86 86),Z323,Z323⟩,⟨Z1329,(R (R Z5748 u56 56) u120 120),Z1329,Z1329⟩,⟨(R Z2210 u59 59),(R Z6883 u64 64),(R Z2210 u59 59),(R Z2210 u59 59)⟩,Z3415⟩,⟨⟨(R Z540 u91 91),(R Z4935 u15 15),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨(R (R Z1549 u78 78) u96 96),Z6038,(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨Z2581,(R Z7254 u111 111),Z2581,Z2581⟩,Z3644⟩,⟨⟨(R u32 Z772 32),(R (R (R Z5153 u56 56) u86 86) u120 120),(R u32 Z772 32),(R u32 Z772 32)⟩,⟨Z1802,Z6370,Z1802,Z1802⟩,⟨(R u53 Z2761 53),(R Z7638 u28 28),(R u53 Z2761 53),(R u53 Z2761 53)⟩,Z3873⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R Z4538 u56 56) u120 120),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1161,(R (R Z5547 u56 56) u120 120),Z1161,Z1161⟩,⟨(R (R Z2054 u48 48) u56 56),Z6736,(R (R Z2054 u48 48) u56 56),(R (R Z2054 u48 48) u56 56)⟩,(R u110 Z3203 110)⟩,⟨⟨(R u4 Z353 4),(R Z4840 u78 78),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R (R (R Z1442 u91 91) u96 96) u124 124),(R (R Z5785 u56 56) u120 120),(R (R (R Z1442 u91 91) u96 96) u124 124),(R (R (R Z1442 u91 91) u96 96) u124 124)⟩,⟨(R u60 Z2252 60),(R (R Z6991 u28 28) u64 64),(R u60 Z2252 60),(R u60 Z2252 60)⟩,Z3470⟩,⟨⟨(R u68 Z586 68),(R (R Z4994 u15 15) u109 109),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1595,Z6129,Z1595,Z1595⟩,⟨Z2648,(R Z7346 u28 28),Z2648,Z2648⟩,Z3710⟩,⟨⟨Z892,(R (R (R Z5188 u56 56) u86 86) u120 120),Z892,Z892⟩,⟨(R u4 Z1834 4),Z6458,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2845 117),(R Z7659 u64 64),(R u117 Z2845 117),(R u117 Z2845 117)⟩,(R (R Z3979 u78 78) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4086 u15 15),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u4 Z976 4),(R (R Z5281 u56 56) u120 120),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u117 Z1903 117),Z6533,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u121 Z2942 121),(R (R (R Z7731 u28 28) u64 64) u111 111),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u65 Z207 65),(R (R (R Z4636 u56 56) u109 109) u120 120),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R (R (R Z1232 u86 86) u96 96) u120 120),(R Z5672 u109 109),(R (R (R Z1232 u86 86) u96 96) u120 120),(R (R (R Z1232 u86 86) u96 96) u120 120)⟩,⟨(R u121 Z2123 121),Z6783,(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3317⟩,⟨⟨(R u65 Z424 65),(R (R (R Z4872 u56 56) u78 78) u120 120),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1496,(R (R Z5858 u56 56) u120 120),Z1496,Z1496⟩,⟨(R u110 (R (R Z2399 u78 78) u109 109) 110),(R Z7081 u64 64),(R u110 (R (R Z2399 u78 78) u109 109) 110),(R u110 (R (R Z2399 u78 78) u109 109) 110)⟩,Z3550⟩,⟨⟨Z654,(R (R (R Z5043 u15 15) u56 56) u120 120),Z654,Z654⟩,⟨(R u65 Z1700 65),(R Z6250 u28 28),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u53 Z2721 53),(R (R Z7443 u28 28) u64 64),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3778⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R Z4240 u56 56) u120 120),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1023,Z5362,Z1023,Z1023⟩,⟨Z1963,Z6570,Z1963,Z1963⟩,⟨(R u121 Z2978 121),(R Z7822 u64 64),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R (R Z279 u78 78) u86 86),(R (R Z4745 u15 15) u78 78),(R (R Z279 u78 78) u86 86),(R (R Z279 u78 78) u86 86)⟩,⟨Z1294,Z5720,Z1294,Z1294⟩,⟨Z2177,(R Z6829 u28 28),Z2177,Z2177⟩,Z3359⟩,⟨⟨Z476,(R (R Z4909 u15 15) u86 86),Z476,Z476⟩,⟨(R u32 Z1512 32),Z5989,(R u32 Z1512 32),(R u32 Z1512 32)⟩,⟨(R u112 Z2500 112),Z7135,(R u112 Z2500 112),(R u112 Z2500 112)⟩,Z3614⟩,⟨⟨Z737,(R Z5087 u86 86),Z737,Z737⟩,⟨Z1763,Z6314,Z1763,Z1763⟩,⟨(R u117 Z2741 117),Z7568,(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3840⟩⟩,⟨⟨⟨(R u4 Z145 4),(R (R Z4407 u56 56) u120 120),(R u4 Z145 4),(R u4 Z145 4)⟩,⟨Z1101,Z5417,Z1101,Z1101⟩,⟨Z2010,Z6666,Z2010,Z2010⟩,(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨Z330,(R Z4785 u78 78),Z330,Z330⟩,⟨Z1335,Z5756,Z1335,Z1335⟩,⟨Z2224,Z6932,Z2224,Z2224⟩,Z3424⟩,⟨⟨Z546,(R (R (R Z4948 u15 15) u56 56) u120 120),Z546,Z546⟩,⟨(R u32 (R u27 Z1554 27) 32),Z6061,(R u32 (R u27 Z1554 27) 32),(R u32 (R u27 Z1554 27) 32)⟩,⟨Z2602,Z7295,Z2602,Z2602⟩,Z3671⟩,⟨⟨(R (R Z805 u78 78) u96 96),(R Z5163 u86 86),(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨Z1813,(R Z6406 u28 28),Z1813,Z1813⟩,⟨(R u117 Z2785 117),Z7643,(R u117 Z2785 117),(R u117 Z2785 117)⟩,Z3877⟩⟩,⟨⟨⟨(R u68 Z166 68),Z4566,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1169,(R (R Z5555 u56 56) u120 120),Z1169,Z1169⟩,⟨(R u112 Z2061 112),Z6742,(R u112 Z2061 112),(R u112 Z2061 112)⟩,Z3231⟩,⟨⟨(R u68 Z367 68),(R Z4848 u78 78),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R (R Z1446 u96 96) u124 124),(R (R Z5803 u56 56) u120 120),(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨(R u112 Z2269 112),(R Z7021 u64 64),(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3489⟩,⟨⟨(R u68 Z592 68),(R (R Z5004 u15 15) u109 109),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R (R Z1602 u91 91) u96 96),Z6146,(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,⟨Z2661,(R Z7361 u64 64),Z2661,Z2661⟩,Z3726⟩,⟨⟨(R Z913 u86 86),Z5206,(R Z913 u86 86),(R Z913 u86 86)⟩,⟨(R u68 Z1848 68),(R Z6489 u64 64),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u57 Z2916 57),(R Z7677 u64 64),(R u57 Z2916 57),(R u57 Z2916 57)⟩,(R Z4004 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R (R Z4105 u15 15) u56 56) u120 120),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u4 Z989 4),(R (R (R Z5288 u56 56) u109 109) u120 120),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R Z1919 u109 109),Z6545,(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨Z2946,Z7749,Z2946,Z2946⟩⟩,⟨⟨(R u65 Z219 65),Z4686,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u57 (R u27 Z1239 27) 57),Z5693,(R u57 (R u27 Z1239 27) 57),(R u57 (R u27 Z1239 27) 57)⟩,⟨Z2138,(R Z6790 u111 111),Z2138,Z2138⟩,Z3325⟩,⟨⟨(R u65 Z431 65),(R (R (R (R Z4879 u56 56) u78 78) u109 109) u120 120),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1500,(R (R Z5865 u56 56) u120 120),Z1500,Z1500⟩,⟨Z2418,(R Z7107 u28 28),Z2418,Z2418⟩,Z3568⟩,⟨⟨Z660,(R Z5049 u15 15),Z660,Z660⟩,⟨Z1723,Z6266,Z1723,Z1723⟩,⟨(R u53 Z2726 53),Z7448,(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3789⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z4282 u109 109),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u53 Z1038 53),(R Z5374 u109 109),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u110 Z1967 110),Z6606,(R u110 Z1967 110),(R u110 Z1967 110)⟩,⟨(R u121 Z2982 121),(R Z7842 u64 64),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R Z302 u15 15),(R (R Z4754 u78 78) u86 86),(R Z302 u15 15),(R Z302 u15 15)⟩,⟨Z1313,(R Z5726 u109 109),Z1313,Z1313⟩,⟨Z2186,Z6839,Z2186,Z2186⟩,Z3376⟩,⟨⟨(R Z491 u78 78),(R (R Z4916 u15 15) u86 86),(R Z491 u78 78),(R Z491 u78 78)⟩,⟨(R u32 Z1516 32),Z6002,(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z7173,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,Z3620⟩,⟨⟨Z745,(R (R (R Z5134 u56 56) u86 86) u120 120),Z745,Z745⟩,⟨Z1787,Z6330,Z1787,Z1787⟩,⟨(R u117 Z2747 117),(R Z7586 u28 28),(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3859⟩⟩,⟨⟨⟨(R u4 Z153 4),Z4471,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1137,Z5530,Z1137,Z1137⟩,⟨Z2026,(R Z6685 u64 64),Z2026,Z2026⟩,(R (R Z3179 u46 46) u64 64)⟩,⟨⟨(R u4 Z339 4),(R Z4798 u78 78),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1339,(R Z5766 u109 109),Z1339,Z1339⟩,⟨(R Z2236 u111 111),Z6959,(R Z2236 u111 111),(R Z2236 u111 111)⟩,Z3441⟩,⟨⟨(R u4 Z557 4),(R Z4970 u15 15),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u32 (R u27 Z1560 27) 32),Z6082,(R u32 (R u27 Z1560 27) 32),(R u32 (R u27 Z1560 27) 32)⟩,⟨Z2610,Z7302,Z2610,Z2610⟩,Z3679⟩,⟨⟨(R u65 Z849 65),(R (R Z5170 u86 86) u109 109),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1817,Z6422,Z1817,Z1817⟩,⟨(R u53 Z2817 53),Z7647,(R u53 Z2817 53),(R u53 Z2817 53)⟩,Z3881⟩⟩,⟨⟨⟨(R u68 Z170 68),Z4586,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1178,(R (R Z5573 u56 56) u120 120),Z1178,Z1178⟩,⟨Z2083,Z6748,Z2083,Z2083⟩,(R Z3235 u64 64)⟩,⟨⟨(R u68 Z377 68),(R Z4853 u78 78),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1470,(R (R Z5812 u56 56) u120 120),Z1470,Z1470⟩,⟨(R u112 Z2279 112),Z7053,(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3498⟩,⟨⟨Z609,(R Z5010 u15 15),Z609,Z609⟩,⟨(R u32 Z1620 32),(R Z6166 u64 64),(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨Z2670,Z7413,Z2670,Z2670⟩,Z3735⟩,⟨⟨(R u27 Z922 27),(R (R Z5231 u56 56) u120 120),(R u27 Z922 27),(R u27 Z922 27)⟩,⟨(R u68 Z1857 68),(R Z6493 u28 28),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u57 Z2927 57),(R Z7688 u28 28),(R u57 Z2927 57),(R u57 Z2927 57)⟩,(R Z4016 u78 78)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28716 ok28716)
