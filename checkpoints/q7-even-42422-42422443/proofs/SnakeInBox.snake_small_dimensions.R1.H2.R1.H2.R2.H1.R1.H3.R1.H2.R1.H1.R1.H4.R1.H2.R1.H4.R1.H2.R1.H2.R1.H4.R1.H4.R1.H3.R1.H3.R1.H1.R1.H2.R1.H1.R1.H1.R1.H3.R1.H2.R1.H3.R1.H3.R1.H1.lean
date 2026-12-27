import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1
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
private def s37939 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3539285) (lf 7010591500505180471332) (lf 90117)) (node (lf 11879653543) (lf 1135033558861054054) (lf 11879653543) (lf 11879653543)) (node (lf 12322920481182758518798) (lf 9371981929517390020684) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 1941613) (lf 828739301277106188) (lf 1941613) (lf 1941613))) (node (node (lf 11476770955) (lf 3416479) (lf 127555697705016) (lf 11476770955)) (node (lf 31339638579237) (lf 1008919572671741980) (lf 31339638579237) (lf 31339638579237)) (node (lf 1540295949653041222) (lf 9298276032309361573990) (lf 1540295949653041222) (lf 1540295949653041222)) (node (lf 2007267) (lf 9529950222) (lf 2007267) (lf 2007267))) (node (node (lf 810731505810817156) (lf 131948911902727) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 68723570810909) (lf 1117005965339246638) (lf 68723570810909) (lf 68723570810909)) (node (lf 140202833862863) (lf 138003608682518) (lf 140202833862863) (lf 140202833862863)) (node (lf 1121531563521802424) (lf 104463537258516) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 2214813711) (lf 1144026464598868044) (lf 2214813711) (lf 2214813711)) (node (lf 5436416071) (lf 9372062981116543303732) (lf 5436416071) (lf 5436416071)) (node (lf 135805189808295) (lf 15235514428) (lf 135805189808295) (lf 135805189808295)) (node (lf 3244321) (lf 999887088541499418) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1204363) (lf 3490139) (lf 828753594928267302) (lf 1204363)) (node (lf 12550758539) (lf 1144050653720461432) (lf 12550758539) (lf 12550758539)) (node (lf 131406606491791) (lf 9298239990318203011150) (lf 131406606491791) (lf 131406606491791)) (node (lf 1941709) (lf 999880490666328078) (lf 1941709) (lf 1941709))) (node (node (lf 1171471) (lf 8925855772) (lf 8560262132181328658494) (lf 1171471)) (node (lf 828761849185206420) (lf 1080987063388209180) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 122609976533143) (lf 1022425976460066828) (lf 122609976533143) (lf 122609976533143)) (node (lf 991349) (lf 5903633724897170210836) (lf 991349) (lf 991349))) (node (node (lf 1677910037) (lf 1008905281503756340) (lf 1677910037) (lf 1677910037)) (node (lf 12819308721) (lf 1080990361923141678) (lf 12819308721) (lf 12819308721)) (node (lf 123710025179345) (lf 1022407286104293408) (lf 123710025179345) (lf 123710025179345)) (node (lf 139105000128732) (lf 7010456384819777716246) (lf 139105000128732) (lf 139105000128732))) (node (node (lf 6509830173) (lf 1144027563506122759) (lf 6509830173) (lf 6509830173)) (node (lf 14564335817) (lf 9150512904345811009594) (lf 14564335817) (lf 14564335817)) (node (lf 108807751488355205487591464) (lf 1044959922079203408) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3522869) (lf 999903581216161818) (lf 3522869) (lf 3522869)))) (node (node (node (lf 122887) (lf 3424615) (lf 14765309990) (lf 122887)) (node (lf 26941189316623) (lf 139646432821276) (lf 26941189316623) (lf 26941189316623)) (node (lf 101553901350691461164236816) (lf 9150666042126304673878) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 16040911055) (lf 7969687072256372719630) (lf 16040911055) (lf 16040911055))) (node (node (lf 3288604689) (lf 131948911755269) (lf 127556503011396) (lf 3288604689)) (node (lf 11437512784544570687510) (lf 1135043453861691420) (lf 11437512784544570687510) (lf 11437512784544570687510)) (node (lf 6510288921) (lf 1044959917650018318) (lf 6510288921) (lf 6510288921)) (node (lf 8523817079) (lf 7010483405318030360596) (lf 8523817079) (lf 8523817079))) (node (node (lf 14563877013) (lf 918836583665713159) (lf 14563877013) (lf 14563877013)) (node (lf 8338874188302428700867) (lf 9297996781644673400884) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 811043) (lf 1022431475628900388) (lf 811043) (lf 811043)) (node (lf 9408965512754617893054) (lf 990888685111476246) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 1351717) (lf 1135024762768031830) (lf 1351717) (lf 1351717)) (node (lf 44535388921869) (lf 8486529196882861523002) (lf 44535388921869) (lf 44535388921869)) (node (lf 9150666052579048063176) (lf 7674485122781442850828) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3195197) (lf 792721499374354464) (lf 3195197) (lf 3195197)))) (node (node (node (lf 1253509) (lf 3391859) (lf 990910677089189936) (lf 1253509)) (node (lf 1450129) (lf 1026922976333217820) (lf 1450129) (lf 1450129)) (node (lf 8265082710607389065360) (lf 9372026976508780085344) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 132506789224625) (lf 7010510423617259749390) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 3422724115) (lf 102263507337262) (lf 14899937368) (lf 3422724115)) (node (lf 11584834534455804051498) (lf 1008908577555300398) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 9150593986187843141784) (lf 1022435872601735188) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 2039929) (lf 990888684977258516) (lf 2039929) (lf 2039929))) (node (node (lf 18143888236565) (lf 1135009369605242938) (lf 18143888236565) (lf 18143888236565)) (node (lf 56630687948871) (lf 8412724202890844700724) (lf 56630687948871) (lf 56630687948871)) (node (lf 128108474179749) (lf 1022424879364341808) (lf 128108474179749) (lf 128108474179749)) (node (lf 3293453) (lf 108861718052886) (lf 3293453) (lf 3293453))) (node (node (lf 1035920284480454790) (lf 1080989263955099748) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 130306960629957) (lf 9150512914241415659596) (lf 130306960629957) (lf 130306960629957)) (node (lf 13355938164704931299370) (lf 990876589812301836) (lf 13355938164704931299370) (lf 13355938164704931299370)) (node (lf 3440973) (lf 108862389141536) (lf 3440973) (lf 3440973))))) (node (node (node (node (lf 548875) (lf 3473751) (lf 855774093315112996) (lf 548875)) (node (lf 12416524453) (lf 1144040757645852679) (lf 12416524453) (lf 12416524453)) (node (lf 114912858300559) (lf 9372081008709192351820) (lf 114912858300559) (lf 114912858300559)) (node (lf 8389501029) (lf 999903580276637708) (lf 8389501029) (lf 8389501029))) (node (node (lf 13624270987) (lf 3539325) (lf 13153894460) (lf 13624270987)) (node (lf 33538930286629) (lf 1117005965339246620) (lf 33538930286629) (lf 33538930286629)) (node (lf 122610110882003) (lf 9372063014101892137072) (lf 122610110882003) (lf 122610110882003)) (node (lf 2023651) (lf 8560172033800502018062) (lf 2023651) (lf 2023651))) (node (node (lf 98966248267908) (lf 138546786975749) (lf 98966248267908) (lf 98966248267908)) (node (lf 4228341807) (lf 1117010363385823278) (lf 4228341807) (lf 4228341807)) (node (lf 139653010940118) (lf 16845553686) (lf 139653010940118) (lf 139653010940118)) (node (lf 2072827) (lf 107762072190996) (lf 2072827) (lf 2072827))) (node (node (lf 4228128783) (lf 1026933973664432206) (lf 4228128783) (lf 4228128783)) (node (lf 5973286981) (lf 8265060181606887161914) (lf 5973286981) (lf 5973286981)) (node (lf 9076870067985174806694) (lf 15235268670) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3309861) (lf 999890387076431898) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1597587) (lf 3408225) (lf 101166210285606) (lf 1597587)) (node (lf 11879620749) (lf 1144052852877934716) (lf 11879620749) (lf 11879620749)) (node (lf 8781650092566125297806) (lf 9372081009808703979598) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 7584211023) (lf 5903633721598635327502) (lf 7584211023) (lf 7584211023))) (node (node (lf 79174434898054) (lf 102263641554972) (lf 14899724350) (lf 79174434898054)) (node (lf 1098979476296204436) (lf 1035953265466703900) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 9076798002144061571222) (lf 124809469067276) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 8389566517) (lf 82473304375316) (lf 8389566517) (lf 8389566517))) (node (node (lf 2214797333) (lf 1035926877187244037) (lf 2214797333) (lf 2214797333)) (node (lf 12752191664) (lf 1117024657037197358) (lf 12752191664) (lf 12752191664)) (node (lf 123709890961569) (lf 124805307662368) (lf 123709890961569) (lf 123709890961569)) (node (lf 210015244697710) (lf 84672461881366) (lf 210015244697710) (lf 210015244697710))) (node (node (lf 10625756950164750401552) (lf 1026938369496236037) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 5302231115) (lf 8412679170193105797178) (lf 5302231115) (lf 5302231115)) (node (lf 128108608659657) (lf 1044959922616074328) (lf 128108608659657) (lf 128108608659657)) (node (lf 3473719) (lf 114359544709146) (lf 3473719) (lf 3473719)))) (node (node (node (lf 1171591) (lf 3309929) (lf 8560118009296671146032) (lf 1171591)) (node (lf 91277957943850287122169894) (lf 963869282075574300) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 132505178595529) (lf 9372062999808240975958) (lf 132505178595529) (lf 132505178595529)) (node (lf 62129856913489) (lf 6125039686479826386958) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 10805715087) (lf 136347495137287) (lf 8560262136579375169606) (lf 10805715087)) (node (lf 8120639541) (lf 918833285130780718) (lf 8120639541) (lf 8120639541)) (node (lf 103972048137830297584074776) (lf 1022401787740766228) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 8523800679) (lf 999887088138846228) (lf 8523800679) (lf 8523800679))) (node (node (lf 7969822190145161576596) (lf 963872583764852794) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 6778626117) (lf 8855355988668131672116) (lf 6778626117) (lf 6778626117)) (node (lf 1859747) (lf 1022413883576811558) (lf 1859747) (lf 1859747)) (node (lf 3514795) (lf 101165136543766) (lf 3514795) (lf 3514795))) (node (node (lf 10773348927599102173188) (lf 1035951066443415557) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 12249124496039062568972) (lf 9371972912422530613306) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 9150666052579047833768) (lf 6789068428839538032652) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3350935) (lf 7969822190140798730272) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1384593) (lf 3539315) (lf 127555160834096) (lf 1384593)) (node (lf 16174686353) (lf 1135009369000722460) (lf 16174686353) (lf 16174686353)) (node (lf 8855446076609772716176) (lf 8855473108646722584676) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 1085498367919390896) (lf 7674638246268285353998) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 12013707411) (lf 113254932529157) (lf 15571075176) (lf 12013707411)) (node (lf 11584834533905444192282) (lf 1116994970222805038) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 23220273178) (lf 15234924564) (lf 23220273178) (lf 23220273178)) (node (lf 13872496543863466164312) (lf 7969822183543728963604) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 33537051025429) (lf 963882479369502796) (lf 33537051025429) (lf 33537051025429)) (node (lf 98531217821735768226848774) (lf 9371954894725486215220) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 8707908163813707907236) (lf 15235153968) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3227925) (lf 122060555862038) (lf 3227925) (lf 3227925))) (node (node (lf 1384489) (lf 1135032458745249797) (lf 1384489) (lf 1384489)) (node (lf 8707854109071898132676) (lf 8486466156383682871372) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1941707) (lf 720652910220017676) (lf 1941707) (lf 1941707)) (node (lf 3408207) (lf 122060555943968) (lf 3408207) (lf 3408207))))) (node (node (node (node (lf 1138821) (lf 3227993) (lf 8560181053094384680996) (lf 1138821)) (node (lf 15637881001) (lf 1144046255204073477) (lf 15637881001) (lf 15637881001)) (node (lf 122609573945487) (lf 8855446074954330406990) (lf 122609573945487) (lf 122609573945487)) (node (lf 16980517101) (lf 114358605185036) (lf 16980517101) (lf 16980517101))) (node (node (lf 1155085) (lf 3441023) (lf 14899970108) (lf 1155085)) (node (lf 93091568025198314593337364) (lf 1026938369496236060) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 135804653084887) (lf 1022398488668962828) (lf 135804653084887) (lf 135804653084887)) (node (lf 2056403) (lf 108861181181966) (lf 2056403) (lf 2056403))) (node (node (lf 712727) (lf 139646903238702) (lf 712727) (lf 712727)) (node (lf 69823216705583) (lf 1117015860944044078) (lf 69823216705583) (lf 69823216705583)) (node (lf 53332287299617) (lf 1022425977399590938) (lf 53332287299617) (lf 53332287299617)) (node (lf 208915598835820) (lf 8560262109091584475156) (lf 208915598835820) (lf 208915598835820))) (node (node (lf 4228046863) (lf 1080977169192976462) (lf 4228046863) (lf 4228046863)) (node (lf 7047159881) (lf 9150503897146556252218) (lf 7047159881) (lf 7047159881)) (node (lf 66528037642343) (lf 1022435875957178438) (lf 66528037642343) (lf 66528037642343)) (node (lf 3440943) (lf 999900282681229338) (lf 3440943) (lf 3440943)))) (node (node (node (lf 106501) (lf 3375461) (lf 11140562982) (lf 106501)) (node (lf 96768433094796) (lf 113254932529180) (lf 96768433094796) (lf 96768433094796)) (node (lf 53331750412365) (lf 9371954913417183887446) (lf 53331750412365) (lf 53331750412365)) (node (lf 7449927727) (lf 7305586271203111387150) (lf 7449927727) (lf 7449927727))) (node (node (lf 1187857) (lf 117653515763717) (lf 7969930296323065118788) (lf 1187857)) (node (lf 4228325415) (lf 1144039658134208540) (lf 4228325415) (lf 4228325415)) (node (lf 1777753) (lf 1022399588314824718) (lf 1777753) (lf 1777753)) (node (lf 16980582645) (lf 7674539170375017906196) (lf 16980582645) (lf 16980582645))) (node (node (lf 5972959257) (lf 1116991672560844852) (lf 5972959257) (lf 5972959257)) (node (lf 12349472928) (lf 1144050653250650158) (lf 12349472928) (lf 12349472928)) (node (lf 8302034753247350751392) (lf 1022435873407041568) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 1720444884563640382) (lf 990879889018322966) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 1335331) (lf 1035945571099918422) (lf 1335331) (lf 1335331)) (node (lf 614411) (lf 9298122885732774887482) (lf 614411) (lf 614411)) (node (lf 136904835915945) (lf 2056412) (lf 136904835915945) (lf 136904835915945)) (node (lf 3277113) (lf 1044956070164627482) (lf 3277113) (lf 3277113)))) (node (node (node (lf 335889) (lf 3539307) (lf 11811651632) (lf 335889)) (node (lf 1450033) (lf 1080962874132037660) (lf 1450033) (lf 1450033)) (node (lf 123709085556937) (lf 9150612004428334268512) (lf 123709085556937) (lf 123709085556937)) (node (lf 13577312605488510992432) (lf 7674566188674247294990) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 11879456909) (lf 138547525812252) (lf 127556637229126) (lf 11879456909)) (node (lf 12416622745) (lf 1026919677798285358) (lf 12416622745) (lf 12416622745)) (node (lf 136903762043081) (lf 1022408384810631188) (lf 136903762043081) (lf 136903762043081)) (node (lf 974951) (lf 7305649324896429572116) (lf 974951) (lf 974951))) (node (node (lf 3959660571) (lf 1008908577555300359) (lf 3959660571) (lf 3959660571)) (node (lf 918844288368394372) (lf 8855364995867386429492) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 107598678076773038304280644) (lf 1022425978204897318) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3211529) (lf 10066821142) (lf 3211529) (lf 3211529))) (node (node (lf 15369314469) (lf 1135030260326170720) (lf 15369314469) (lf 15369314469)) (node (lf 112713566560397) (lf 9371981919621785370682) (lf 112713566560397) (lf 112713566560397)) (node (lf 893003) (lf 7969660049559096819724) (lf 893003) (lf 893003)) (node (lf 3293509) (lf 936836688792485920) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1646761) (lf 3424633) (lf 7969849224932702535736) (lf 1646761)) (node (lf 483379) (lf 1008918473160097820) (lf 483379) (lf 483379)) (node (lf 5973254165) (lf 9298240002412830916708) (lf 5973254165) (lf 5973254165)) (node (lf 958563) (lf 990893082621181966) (lf 958563) (lf 958563))) (node (node (lf 14161207443) (lf 117656804573230) (lf 14161207443) (lf 14161207443)) (node (lf 1126004372998078634) (lf 1026932871938015278) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 138553499295948) (lf 1022418280549646358) (lf 138553499295948) (lf 138553499295948)) (node (lf 13872496542763149099064) (lf 936830091722719252) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 33537319477261) (lf 1035940073407561804) (lf 33537319477261) (lf 33537319477261)) (node (lf 127008023109831) (lf 9371972909123995729972) (lf 127008023109831) (lf 127008023109831)) (node (lf 57731273252903) (lf 1022425979412856888) (lf 57731273252903) (lf 57731273252903)) (node (lf 3375389) (lf 14899396630) (lf 3375389) (lf 3375389))) (node (node (lf 7046766631) (lf 1144039658738401380) (lf 7046766631) (lf 7046766631)) (node (lf 8707854107422429315212) (lf 9371909871923351961676) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1958091) (lf 990879888347234316) (lf 1958091) (lf 1958091)) (node (lf 3244369) (lf 14899478560) (lf 3244369) (lf 3244369))))) (node (node (node (node (lf 1138823) (lf 3359067) (lf 6789194543922755797030) (lf 1138823)) (node (lf 1400995) (lf 1135043453861691397) (lf 1400995) (lf 1400995)) (node (lf 122609439694991) (lf 9371972923417646891086) (lf 122609439694991) (lf 122609439694991)) (node (lf 15906676941) (lf 127552744914956) (lf 15906676941) (lf 15906676941))) (node (node (lf 9887797112474236461060) (lf 126452897726469) (lf 15570108476) (lf 9887797112474236461060)) (node (lf 101716973625493) (lf 1135024762163740700) (lf 101716973625493) (lf 101716973625493)) (node (lf 135804250415255) (lf 1022407284762116108) (lf 135804250415255) (lf 135804250415255)) (node (lf 9224480056518695862450) (lf 14765113358) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 963853893275631750) (lf 927840484519739397) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 1040447) (lf 1080989262411497518) (lf 1040447) (lf 1040447)) (node (lf 1585320401054597152) (lf 124809334964250) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 1711436585663037500) (lf 14765162516) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 1288063580033433614) (lf 1117005966346223694) (lf 1288063580033433614) (lf 1288063580033433614)) (node (lf 15638012103) (lf 8265069188806141919290) (lf 15638012103) (lf 15638012103)) (node (lf 66527500738633) (lf 16845946950) (lf 66527500738633) (lf 66527500738633)) (node (lf 3244337) (lf 122056125939738) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1155205) (lf 3506533) (lf 108862791794726) (lf 1155205)) (node (lf 129753781928076) (lf 126450682675228) (lf 129753781928076) (lf 129753781928076)) (node (lf 62127843434513) (lf 9298185951520720978006) (lf 62127843434513) (lf 62127843434513)) (node (lf 16175194343) (lf 82472901722126) (lf 16175194343) (lf 16175194343))) (node (node (lf 5435957263) (lf 125353386082332) (lf 118760409858116) (lf 5435957263)) (node (lf 4228276247) (lf 1144040757645852700) (lf 4228276247) (lf 4228276247)) (node (lf 5973401625) (lf 124804099702798) (lf 5973401625) (lf 5973401625)) (node (lf 16980549813) (lf 84672327663636) (lf 16980549813) (lf 16980549813))) (node (node (lf 12416393367) (lf 1144013269854748677) (lf 12416393367) (lf 12416393367)) (node (lf 13624713411) (lf 8264979113515059462196) (lf 13624713411) (lf 13624713411)) (node (lf 1013430876934635680) (lf 16845635616) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 1148555360443678942) (lf 747680005542428694) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 11476967587) (lf 1117010363385823237) (lf 11476967587) (lf 11476967587)) (node (lf 13893198019) (lf 8855446063959214129210) (lf 13893198019) (lf 13893198019)) (node (lf 136904835899593) (lf 15571116136) (lf 136904835899593) (lf 136904835899593)) (node (lf 3440955) (lf 127553684439066) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1253511) (lf 3441009) (lf 107763951239216) (lf 1253511)) (node (lf 11216124826914795094032) (lf 918836583665713180) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 132505178579089) (lf 9150621011627589025888) (lf 132505178579089) (lf 132505178579089)) (node (lf 132507192074417) (lf 7674584203072756809742) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 14027202705) (lf 139647037456412) (lf 127557308317776) (lf 14027202705)) (node (lf 16711622809) (lf 1144013269854748718) (lf 16711622809) (lf 16711622809)) (node (lf 1117015867454570696) (lf 1022424877485293588) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 16712130775) (lf 7010510426915794632724) (lf 16712130775) (lf 16712130775))) (node (node (lf 12483518610) (lf 1116994970222804997) (lf 12483518610) (lf 12483518610)) (node (lf 1026932878649892996) (lf 8855401024664405458996) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 107598678076771388835266596) (lf 1044959919260631078) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3326217) (lf 107762206408726) (lf 3326217) (lf 3326217))) (node (node (lf 3154452519) (lf 1035953267547095140) (lf 3154452519) (lf 3154452519)) (node (lf 114912724033677) (lf 9298276008120105762874) (lf 114912724033677) (lf 114912724033677)) (node (lf 909355) (lf 6789095450437302304780) (lf 909355) (lf 909355)) (node (lf 3227975) (lf 990896382364074016) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1812045835) (lf 3187075) (lf 118759604551736) (lf 1812045835)) (node (lf 12148170899) (lf 1117004865827602460) (lf 12148170899) (lf 12148170899)) (node (lf 186924761907220) (lf 9372081021903331885156) (lf 186924761907220) (lf 186924761907220)) (node (lf 811059) (lf 936826793187835918) (lf 811059) (lf 811059))) (node (node (lf 1220629) (lf 126450682675205) (lf 1220629) (lf 1220629)) (node (lf 9224227823600260169882) (lf 963883575726948398) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 16913244364) (lf 1022435872735952918) (lf 16913244364) (lf 16913244364)) (node (lf 136905641107641) (lf 7305766418486741418004) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 10478020867438799962124) (lf 1117004866700378188) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 8486466157489772093574) (lf 9150666023434607001652) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 108203214782563297027211302) (lf 1044959920468590648) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3408159) (lf 7010483408616565243930) (lf 3408159) (lf 3408159))) (node (node (lf 3825606697) (lf 1117019159478976517) (lf 3825606697) (lf 3825606697)) (node (lf 43435743043599) (lf 9371954907919625748556) (lf 43435743043599) (lf 43435743043599)) (node (lf 2056395) (lf 91268860657676) (lf 2056395) (lf 2056395)) (node (lf 3391829) (lf 91270471270436) (lf 3391829) (lf 3391829)))))) (node (node (node (node (node (lf 548869) (lf 3359063) (lf 990893084097576996) (lf 548869)) (node (lf 12416524455) (lf 1135033558995271782) (lf 12416524455) (lf 12416524455)) (node (lf 12322920480632667160590) (lf 9372026965513663807564) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 7584194661) (lf 101164465455116) (lf 7584194661) (lf 7584194661))) (node (node (lf 13624254603) (lf 3441021) (lf 122058541875260) (lf 13624254603)) (node (lf 31339638579221) (lf 1026933971449659420) (lf 31339638579221) (lf 31339638579221)) (node (lf 1540295949653041174) (lf 9372063008604333998182) (lf 1540295949653041174) (lf 1540295949653041174)) (node (lf 2007251) (lf 990896381156114446) (lf 2007251) (lf 2007251))) (node (node (lf 83572884127876) (lf 136347495284741) (lf 83572884127876) (lf 83572884127876)) (node (lf 1423171021246464028) (lf 1135020364117164078) (lf 1423171021246464028) (lf 1423171021246464028)) (node (lf 140202699579599) (lf 1044959918186889238) (lf 140202699579599) (lf 140202699579599)) (node (lf 9187586568371679461560) (lf 7305793440084505690132) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 4228128795) (lf 963883579015348302) (lf 4228128795) (lf 4228128795)) (node (lf 5973286983) (lf 9372080995515052818484) (lf 5973286983) (lf 5973286983)) (node (lf 9076870068535266394310) (lf 127558583386172) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3277089) (lf 87971265249306) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1335435) (lf 3539291) (lf 990893084231794726) (lf 1335435)) (node (lf 11879669925) (lf 1144052852273938437) (lf 11879669925) (lf 11879669925)) (node (lf 8781650092566125297862) (lf 9372026966613175435342) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1957999) (lf 8559955861018387841038) (lf 1957999) (lf 1957999))) (node (node (lf 43433863553039) (lf 9060073500) (lf 118760007204926) (lf 43433863553039)) (node (lf 1098979476296319140) (lf 1117015860944044060) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 135804653068439) (lf 1022431474018287628) (lf 135804653068439) (lf 135804653068439)) (node (lf 8121131061) (lf 7969669061156398088212) (lf 8121131061) (lf 8121131061))) (node (node (lf 2214797335) (lf 1026919677798285317) (lf 2214797335) (lf 2214797335)) (node (lf 12819308705) (lf 1117019159478976558) (lf 12819308705) (lf 12819308705)) (node (lf 123710025179297) (lf 1022408385615937568) (lf 123710025179297) (lf 123710025179297)) (node (lf 139105000063196) (lf 7674539171474529533974) (lf 139105000063196) (lf 139105000063196))) (node (node (lf 6509830169) (lf 1144027564110495822) (lf 6509830169) (lf 6509830169)) (node (lf 15638077641) (lf 9298086856935755857978) (lf 15638077641) (lf 15638077641)) (node (lf 108807751488355205353373736) (lf 15235416144) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3359031) (lf 104463939911706) (lf 3359031) (lf 3359031)))) (node (node (node (lf 188423) (lf 3457383) (lf 14899527718) (lf 188423)) (node (lf 34637904994319) (lf 837768490630152220) (lf 34637904994319) (lf 34637904994319)) (node (lf 123709085573325) (lf 9298239994716249522262) (lf 123709085573325) (lf 123709085573325)) (node (lf 17114718415) (lf 990876589946519566) (lf 17114718415) (lf 17114718415))) (node (node (lf 5436088337) (lf 131950321729564) (lf 7969930297422576746566) (lf 5436088337)) (node (lf 11437512784544570589206) (lf 1144050653250650140) (lf 11437512784544570589206) (lf 11437512784544570589206)) (node (lf 8120901705) (lf 15234875406) (lf 8120901705) (lf 8120901705)) (node (lf 8121147495) (lf 7674566191972782178324) (lf 8121147495) (lf 8121147495))) (node (node (lf 12416458905) (lf 927843783054671877) (lf 12416458905) (lf 12416458905)) (node (lf 1613893) (lf 9371783757939645825076) (lf 1613893) (lf 1613893)) (node (lf 1876195) (lf 1022435873675477028) (lf 1876195) (lf 1876195)) (node (lf 3162371) (lf 96767089967126) (lf 3162371) (lf 3162371))) (node (node (lf 55528894308389) (lf 1144031961552699399) (lf 55528894308389) (lf 55528894308389)) (node (lf 44535388872717) (lf 8855464078357723643962) (lf 44535388872717) (lf 44535388872717)) (node (lf 9150666052579048063144) (lf 78074720927756) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3244349) (lf 7674638256163890004000) (lf 3244349) (lf 3244349)))) (node (node (node (lf 1384581) (lf 3424627) (lf 118759067680816) (lf 1384581)) (node (lf 1974449) (lf 1035930175722176540) (lf 1974449) (lf 1974449)) (node (lf 8855378520966094717072) (lf 9298276029010826690656) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 1085498367919587536) (lf 7305658328797149446158) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 3422773267) (lf 102258474074119) (lf 127557845188696) (lf 3422773267)) (node (lf 11584834534455804051482) (lf 1026922976333217838) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 1117015867454455960) (lf 120956211978260) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 66528440295513) (lf 96766955749396) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 18143888236557) (lf 1144016568860000314) (lf 18143888236557) (lf 18143888236557)) (node (lf 98530627489893313900199942) (lf 8855446060660679245876) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 134705543946405) (lf 1022431476434206768) (lf 134705543946405) (lf 134705543946405)) (node (lf 3162383) (lf 990906277297782806) (lf 3162383) (lf 3162383))) (node (node (lf 1035920284480454790) (lf 1117018059967332357) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 121509793800333) (lf 9371873843126332932172) (lf 121509793800333) (lf 121509793800333)) (node (lf 1958125) (lf 999883789067042828) (lf 1958125) (lf 1958125)) (node (lf 3457357) (lf 990906277968871456) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 548883) (lf 3490135) (lf 120957285400612) (lf 548883)) (node (lf 15637749925) (lf 1144040758250029158) (lf 15637749925) (lf 15637749925)) (node (lf 122609573945543) (lf 8855401038958056620110) (lf 122609573945543) (lf 122609573945543)) (node (lf 7315693645) (lf 104463000387596) (lf 7315693645) (lf 7315693645))) (node (node (lf 11476885643) (lf 3359103) (lf 13288128572) (lf 11476885643)) (node (lf 33538930286613) (lf 1135020364117164060) (lf 33538930286613) (lf 33538930286613)) (node (lf 119311441748167) (lf 9372081028500401651824) (lf 119311441748167) (lf 119311441748167)) (node (lf 2023635) (lf 107761669537806) (lf 2023635) (lf 2023635))) (node (node (lf 1237015) (lf 138547391594542) (lf 1237015) (lf 1237015)) (node (lf 516155) (lf 1135024762163740718) (lf 516155) (lf 516155)) (node (lf 139653010940110) (lf 1022405086678351898) (lf 139653010940110) (lf 139653010940110)) (node (lf 2089211) (lf 8560181044298291658772) (lf 2089211) (lf 2089211))) (node (node (lf 1812127759) (lf 1035941170838618117) (lf 1812127759) (lf 1812127759)) (node (lf 7047028805) (lf 8412634134196832010298) (lf 7047028805) (lf 7047028805)) (node (lf 1908841) (lf 16845881406) (lf 1908841) (lf 1908841)) (node (lf 3162407) (lf 91269800181786) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1597603) (lf 3440993) (lf 855775192826740774) (lf 1597603)) (node (lf 15906250917) (lf 98959536537628) (lf 15906250917) (lf 15906250917)) (node (lf 8781650092566125265038) (lf 8486511197877514797142) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 7584210991) (lf 6124994650483552600078) (lf 7584210991) (lf 7584210991))) (node (node (lf 927820697673220230) (lf 112159112134684) (lf 127556100358206) (lf 927820697673220230)) (node (lf 4228325427) (lf 1080989262411497500) (lf 4228325427) (lf 4228325427)) (node (lf 9076770979996205891734) (lf 1044959917515800588) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 958565) (lf 6493947549655459119124) (lf 958565) (lf 958565))) (node (node (lf 3825410069) (lf 1035926879268028468) (lf 3825410069) (lf 3825410069)) (node (lf 12752191648) (lf 1135039055815114798) (lf 12752191648) (lf 12752191648)) (node (lf 123709890896033) (lf 1022424878290599968) (lf 123709890896033) (lf 123709890896033)) (node (lf 1720444884563640382) (lf 7010483406417541988374) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 15100813465) (lf 1026938369496236039) (lf 15100813465) (lf 15100813465)) (node (lf 630859) (lf 8486466146488078221370) (lf 630859) (lf 630859)) (node (lf 136905372803303) (lf 15235481688) (lf 136905372803303) (lf 136905372803303)) (node (lf 3522871) (lf 999917874867535898) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1237127) (lf 3342697) (lf 101166881374256) (lf 1237127)) (node (lf 91277957943850287122169870) (lf 1008905279020367900) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 132506252353743) (lf 9372081014206750490710) (lf 132506252353743) (lf 132506252353743)) (node (lf 62129722695761) (lf 6493974567954688507918) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 11879456911) (lf 136348502523932) (lf 118760544075846) (lf 11879456911)) (node (lf 8120639529) (lf 927840484519739438) (lf 8120639529) (lf 8120639529)) (node (lf 123709622509769) (lf 1022405086275698708) (lf 123709622509769) (lf 123709622509769)) (node (lf 8523800663) (lf 87970862596116) (lf 8523800663) (lf 8523800663))) (node (node (lf 1269787) (lf 963872580610506759) (lf 1269787) (lf 1269787)) (node (lf 97926681079912863791333380) (lf 9150503893848021368884) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1876069) (lf 1022418281623388198) (lf 1876069) (lf 1876069)) (node (lf 3547567) (lf 855766396733718550) (lf 3547567) (lf 3547567))) (node (node (lf 12148056227) (lf 1035951068658057312) (lf 12148056227) (lf 12148056227)) (node (lf 114912724082885) (lf 8855473085556978401338) (lf 114912724082885) (lf 114912724082885)) (node (lf 9150666052578913616040) (lf 666609714691473420) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3547567) (lf 999900283083882528) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1646737) (lf 3252619) (lf 855785088431390776) (lf 1646737)) (node (lf 1466419) (lf 1144016568389681180) (lf 1466419) (lf 1466419)) (node (lf 14430134467) (lf 9298194966416557129828) (lf 14430134467) (lf 14430134467)) (node (lf 1085498367650955440) (lf 990888684574605326) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 14161191059) (lf 113258623778862) (lf 14161191059) (lf 14161191059)) (node (lf 105015911276699) (lf 1135009369000722478) (lf 105015911276699) (lf 105015911276699)) (node (lf 23220273178) (lf 1022401787874983958) (lf 23220273178) (lf 23220273178)) (node (lf 13872496543863466164280) (lf 990893083023835156) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 33537051025421) (lf 963882479503720524) (lf 33537051025421) (lf 33537051025421)) (node (lf 118211393167559) (lf 8486529193584326639668) (lf 118211393167559) (lf 118211393167559)) (node (lf 9003056068993060733092) (lf 16845766704) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3277077) (lf 1044956069896192022) (lf 3277077) (lf 3277077))) (node (node (lf 2751782949) (lf 1135032459349426276) (lf 2751782949) (lf 2751782949)) (node (lf 8117504253868195217548) (lf 8855401037858544992332) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1941675) (lf 7010483400919983849484) (lf 1941675) (lf 1941675)) (node (lf 3457359) (lf 1044956070567280672) (lf 3457359) (lf 3457359))))) (node (node (node (node (lf 1204357) (lf 3277145) (lf 14765293604) (lf 1204357)) (node (lf 1400875) (lf 1144046255673950320) (lf 1400875) (lf 1400875)) (node (lf 131405666967695) (lf 9150593980134220103758) (lf 131405666967695) (lf 131405666967695)) (node (lf 16175177933) (lf 122060555780108) (lf 16175177933) (lf 16175177933))) (node (node (lf 9887580933094851559428) (lf 3473791) (lf 127558113624124) (lf 9887580933094851559428)) (node (lf 93091568007182266614972436) (lf 1035945568885194780) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 122610110881943) (lf 1022399588180606988) (lf 122610110881943) (lf 122610110881943)) (node (lf 1859795) (lf 114358739402766) (lf 1859795) (lf 1859795))) (node (node (lf 118207768879251) (lf 139647037456430) (lf 118207768879251) (lf 118207768879251)) (node (lf 8523341883) (lf 1135030259721961518) (lf 8523341883) (lf 8523341883)) (node (lf 193520556769360) (lf 1022431474957811738) (lf 193520556769360) (lf 193520556769360)) (node (lf 1711436585663037500) (lf 118757188632596) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 1288063580436119574) (lf 1080977169327194190) (lf 1288063580436119574) (lf 1288063580436119574)) (node (lf 13490512069) (lf 9298077849736501100602) (lf 13490512069) (lf 13490512069)) (node (lf 62129454243913) (lf 124809469542470) (lf 62129454243913) (lf 62129454243913)) (node (lf 3457327) (lf 101165404979226) (lf 3457327) (lf 3457327)))) (node (node (node (lf 172037) (lf 3391845) (lf 990896382766727206) (lf 172037)) (node (lf 129754184630436) (lf 117653515911196) (lf 129754184630436) (lf 129754184630436)) (node (lf 62127843434573) (lf 8486529212276024311894) (lf 62127843434573) (lf 62127843434573)) (node (lf 8523735119) (lf 7674521152677973508110) (lf 8523735119) (lf 8523735119))) (node (node (lf 1140973581) (lf 117656670355484) (lf 8560226106682844512324) (lf 1140973581)) (node (lf 4228325399) (lf 1080990361923141660) (lf 4228325399) (lf 4228325399)) (node (lf 6510288983) (lf 1022401787338113038) (lf 6510288983) (lf 6510288983)) (node (lf 16712114405) (lf 7969687075554907602964) (lf 16712114405) (lf 16712114405))) (node (node (lf 5973155865) (lf 1116991671687872519) (lf 5973155865) (lf 5973155865)) (node (lf 1597507) (lf 1144052852273938478) (lf 1597507) (lf 1597507)) (node (lf 1013431976714764448) (lf 124809335013408) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 140204310388927) (lf 999887088273063958) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 2617548835) (lf 1080981565829988357) (lf 2617548835) (lf 2617548835)) (node (lf 13893214411) (lf 9371909862027747311674) (lf 13893214411) (lf 13893214411)) (node (lf 136905372803301) (lf 127558584352872) (lf 136905372803301) (lf 136905372803301)) (node (lf 3309881) (lf 14765211674) (lf 3309881) (lf 3309881)))) (node (node (node (lf 335897) (lf 3285391) (lf 990896383437815856) (lf 335897)) (node (lf 62125695688745) (lf 1116991671687872540) (lf 62125695688745) (lf 62125695688745)) (node (lf 132505178579145) (lf 9298185957018279116896) (lf 132505178579145) (lf 132505178579145)) (node (lf 111225344864161882050265136) (lf 990879888481452046) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 14026940557) (lf 139646432673797) (lf 8560262142076933308496) (lf 14026940557)) (node (lf 16711622837) (lf 1080962874132037678) (lf 16711622837) (lf 16711622837)) (node (lf 136903762043033) (lf 1022413882368851988) (lf 136903762043033) (lf 136903762043033)) (node (lf 974935) (lf 990882087907393556) (lf 974935) (lf 974935))) (node (node (lf 483355) (lf 1026922976333217797) (lf 483355) (lf 483355)) (node (lf 8412634141899923931268) (lf 9150512901047276126260) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 107598678076773038304280612) (lf 1022431475763118118) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3227913) (lf 990896381692985366) (lf 3227913) (lf 3227913))) (node (node (lf 15369412773) (lf 1144037459580928096) (lf 15369412773) (lf 15369412773)) (node (lf 121509793849485) (lf 9150666026733141884986) (lf 121509793849485) (lf 121509793849485)) (node (lf 892971) (lf 990873291277369356) (lf 892971) (lf 892971)) (node (lf 3342661) (lf 122056528592928) (lf 3342661) (lf 3342661)))) (node (node (node (lf 7379454317793767374980) (lf 3449251) (lf 104465953177656) (lf 7379454317793767374980)) (node (lf 417827) (lf 1026932871938015260) (lf 417827) (lf 417827)) (node (lf 186924762071108) (lf 9372026978707803340900) (lf 186924762071108) (lf 186924762071108)) (node (lf 958515) (lf 999900281875922958) (lf 958515) (lf 958515))) (node (node (lf 12013756563) (lf 123154228576302) (lf 12013756563) (lf 12013756563)) (node (lf 1126004372998078618) (lf 1117004865827602478) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 15034196172) (lf 124804636573718) (lf 15034196172) (lf 15034196172)) (node (lf 136905775456473) (lf 120956211658772) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 33537050976269) (lf 1035940073541779532) (lf 33537050976269) (lf 33537050976269)) (node (lf 7896134315035445444742) (lf 8855473082258443518004) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 108203214782563847118798918) (lf 1022431476971077688) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3490077) (lf 127553416003606) (lf 3490077) (lf 3490077))) (node (node (lf 3288670245) (lf 1080990361923141637) (lf 3288670245) (lf 3288670245)) (node (lf 8707854109071898083468) (lf 8412724216084984234060) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1958059) (lf 87970325725196) (lf 1958059) (lf 1958059)) (node (lf 3260753) (lf 127554087092256) (lf 3260753) (lf 3260753))))) (node (node (node (node (lf 1204359) (lf 3391835) (lf 990888686185218086) (lf 1204359)) (node (lf 1532075) (lf 1135043454465704056) (lf 1532075) (lf 1532075)) (node (lf 131406606491847) (lf 9150621001731984375886) (lf 131406606491847) (lf 131406606491847)) (node (lf 1941733) (lf 5903624714399380570126) (lf 1941733) (lf 1941733))) (node (node (lf 13758472331) (lf 138547525812229) (lf 114361960628286) (lf 13758472331)) (node (lf 134702591025317) (lf 1144031961552699420) (lf 134702591025317) (lf 134702591025317)) (node (lf 122609976631495) (lf 1022408384273760268) (lf 122609976631495) (lf 122609976631495)) (node (lf 2007157) (lf 1044957168870948878) (lf 2007157) (lf 2007157))) (node (node (lf 117657945956486) (lf 927840488210939956) (lf 117657945956486) (lf 117657945956486)) (node (lf 8523341871) (lf 1117018059967332398) (lf 8523341871) (lf 8523341871)) (node (lf 123710025212121) (lf 1044959918455324698) (lf 123710025212121) (lf 123710025212121)) (node (lf 139104664527069) (lf 14899380244) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 1318945) (lf 1135020364117164037) (lf 1318945) (lf 1318945)) (node (lf 14027399365) (lf 8412643141396086767674) (lf 14027399365) (lf 14027399365)) (node (lf 66527500738601) (lf 1022435876628267088) (lf 66527500738601) (lf 66527500738601)) (node (lf 3309873) (lf 1044919782925107226) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1220741) (lf 3539301) (lf 114360350015526) (lf 1220741)) (node (lf 129754184581260) (lf 131948911902748) (lf 129754184581260) (lf 129754184581260)) (node (lf 62128917192781) (lf 9371972927815693402198) (lf 62128917192781) (lf 62128917192781)) (node (lf 17114734831) (lf 5903651735997144842254) (lf 17114734831) (lf 17114734831))) (node (node (lf 2214731789) (lf 126450682527749) (lf 122060556238916) (lf 2214731789)) (node (lf 4228177943) (lf 1117024657037197340) (lf 4228177943) (lf 4228177943)) (node (lf 66526963769431) (lf 1022431474152505358) (lf 66526963769431) (lf 66526963769431)) (node (lf 16443547829) (lf 6493974571253223391252) (lf 16443547829) (lf 16443547829))) (node (node (lf 14563877015) (lf 1144013270325116980) (lf 14563877015) (lf 14563877015)) (node (lf 14161584323) (lf 8486340042399976734772) (lf 14161584323) (lf 14161584323)) (node (lf 827491) (lf 1022408385884373028) (lf 827491) (lf 827491)) (node (lf 1148555360443678910) (lf 7305658333195195957270) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 12013838499) (lf 1117010364258517078) (lf 12013838499) (lf 12013838499)) (node (lf 13893197963) (lf 9150593969139103825978) (lf 13893197963) (lf 13893197963)) (node (lf 136904835899561) (lf 5903597691702104670220) (lf 136904835899561) (lf 136904835899561)) (node (lf 3473723) (lf 990882088712699936) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1384583) (lf 3457393) (lf 108863462883376) (lf 1384583)) (node (lf 1369155862660448272) (lf 927843783054671900) (lf 1369155862660448272) (lf 1369155862660448272)) (node (lf 132506252353737) (lf 9371981940512506298464) (lf 132506252353737) (lf 132506252353737)) (node (lf 132507191877809) (lf 8560027918612425900046) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1204243) (lf 98959536537605) (lf 122060556402776) (lf 1204243)) (node (lf 1116994424494424216) (lf 918836583665713198) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 1008925627905540248) (lf 1130511268542185492) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 17114783975) (lf 990883187419037716) (lf 17114783975) (lf 17114783975))) (node (node (lf 12483518602) (lf 1116994971095728186) (lf 12483518602) (lf 12483518602)) (node (lf 1630279) (lf 9150548929844295155764) (lf 1630279) (lf 1630279)) (node (lf 130307766132901) (lf 15235072038) (lf 130307766132901) (lf 130307766132901)) (node (lf 3195149) (lf 990900779739562006) (lf 3195149) (lf 3195149))) (node (node (lf 6912598055) (lf 1035953267681312868) (lf 6912598055) (lf 6912598055)) (node (lf 130306960662733) (lf 9372062984415078187066) (lf 130306960662733) (lf 130306960662733)) (node (lf 811083) (lf 693631312455745548) (lf 811083) (lf 811083)) (node (lf 3260743) (lf 999903581618815008) (lf 3260743) (lf 3260743)))) (node (node (node (lf 2885787659) (lf 3219847) (lf 122060556140600) (lf 2885787659)) (node (lf 12550824099) (lf 1135019264605519900) (lf 12550824099) (lf 12550824099)) (node (lf 1531287650886516756) (lf 9150666050922397696102) (lf 1531287650886516756) (lf 1531287650886516756)) (node (lf 1666396741098553394) (lf 120955809005582) (lf 1666396741098553394) (lf 1666396741098553394))) (node (node (lf 1946361877) (lf 126452763508782) (lf 1946361877) (lf 1946361877)) (node (lf 33539064504349) (lf 1008919572671741998) (lf 33539064504349) (lf 33539064504349)) (node (lf 138553499295948) (lf 124809334931478) (lf 138553499295948) (lf 138553499295948)) (node (lf 136904835801273) (lf 7674701299961603538964) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 10478020865789331144716) (lf 1135019264605519877) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 8486466157489704943750) (lf 9298239976024551850036) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 131407277777095) (lf 15235219512) (lf 131407277777095) (lf 131407277777095)) (node (lf 3490079) (lf 7674566195271317061658) (lf 3490079) (lf 3490079))) (node (node (lf 7046832169) (lf 1117019160351539302) (lf 7046832169) (lf 7046832169)) (node (lf 12322920481182758551622) (lf 8486529206778466173004) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 2056363) (lf 7674638245168773726220) (lf 2056363) (lf 2056363)) (node (lf 3424597) (lf 6789194542823244169252) (lf 3424597) (lf 3424597)))))) (node (node (node (node (node (lf 90119) (lf 3408215) (lf 8560118002699601379364) (lf 90119)) (node (lf 15637749927) (lf 1144040757645852677) (lf 15637749927) (lf 15637749927)) (node (lf 114912858300615) (lf 9298276018015710412876) (lf 114912858300615) (lf 114912858300615)) (node (lf 8389533805) (lf 855760899175579660) (lf 8389533805) (lf 8389533805))) (node (node (lf 10403045515) (lf 3473789) (lf 12751192124) (lf 10403045515)) (node (lf 33538661834773) (lf 1035941170838618140) (lf 33538661834773) (lf 33538661834773)) (node (lf 12618104419557713690646) (lf 9372081023002843512934) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 2007219) (lf 999903580410855438) (lf 2007219) (lf 2007219))) (node (node (lf 810731505810817156) (lf 136348368306222) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1423205656064114716) (lf 1144027563506122798) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 1144037465621446862) (lf 10067140630) (lf 1144037465621446862) (lf 1144037465621446862)) (node (lf 1121531562716496056) (lf 7969876226739257507860) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 2214780943) (lf 1008919575154917454) (lf 2214780943) (lf 2214780943)) (node (lf 7047028807) (lf 7600977394952135344186) (lf 7047028807) (lf 7047028807)) (node (lf 9076870068535266394278) (lf 1859644) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3195173) (lf 999889287564787738) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1597579) (lf 3318163) (lf 999900283486535718) (lf 1597579)) (node (lf 11879669901) (lf 1144052852743716988) (lf 11879669901) (lf 11879669901)) (node (lf 8191291231262545068174) (lf 9298276019115222040654) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 7584211047) (lf 81373390077966) (lf 7584211047) (lf 7584211047))) (node (node (lf 5301985295) (lf 98959536390151) (lf 122060556189758) (lf 5301985295)) (node (lf 1098979476296319124) (lf 1135030259721961500) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 9076798002144061571270) (lf 1022435872064864268) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 8389566565) (lf 990874391325884436) (lf 8389566565) (lf 8389566565))) (node (node (lf 3825410071) (lf 1026919680013271092) (lf 3825410071) (lf 3825410071)) (node (lf 12819243169) (lf 1135033558256893998) (lf 12819243169) (lf 12819243169)) (node (lf 123710025113761) (lf 1022413883174158368) (lf 123710025113761) (lf 123710025113761)) (node (lf 1139548161054703836) (lf 990876590483390486) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 6509830161) (lf 1008923973201428566) (lf 6509830161) (lf 6509830161)) (node (lf 15638143177) (lf 9371873833230728282170) (lf 15638143177) (lf 15638143177)) (node (lf 132506789404901) (lf 124809335472216) (lf 132506789404901) (lf 132506789404901)) (node (lf 3408183) (lf 107762474844186) (lf 3408183) (lf 3408183)))) (node (node (node (lf 319495) (lf 3506535) (lf 127554489745446) (lf 319495)) (node (lf 25841409253391) (lf 918833285130780700) (lf 25841409253391) (lf 25841409253391)) (node (lf 132505178595533) (lf 9372026971011221946454) (lf 132505178595533) (lf 132505178595533)) (node (lf 1144046262788341966) (lf 999883789201260558) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 5436219409) (lf 131948911755271) (lf 8560226107782356140102) (lf 5436219409)) (node (lf 11437512784544167936022) (lf 1144052852273938460) (lf 11437512784544167936022) (lf 11437512784544167936022)) (node (lf 8120901657) (lf 16845488142) (lf 8120901657) (lf 8120901657)) (node (lf 8121147479) (lf 7969714097152671875092) (lf 8121147479) (lf 8121147479))) (node (node (lf 14563942553) (lf 927843786745823290) (lf 14563942553) (lf 14563942553)) (node (lf 6778560579) (lf 7896125296833490157620) (lf 6778560579) (lf 6778560579)) (node (lf 1892579) (lf 1044959919126413348) (lf 1892579) (lf 1892579)) (node (lf 3416479) (lf 828744798835245078) (lf 3416479) (lf 3416479))) (node (node (lf 10773132748219717271556) (lf 1144031962157006934) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 12249124497688531386436) (lf 9150611983537613340730) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 8855486620552901755048) (lf 5682263784414951669772) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3277117) (lf 990888685782564896) (lf 3277117) (lf 3277117)))) (node (node (node (lf 1646725) (lf 3473779) (lf 14765391920) (lf 1646725)) (node (lf 16174686353) (lf 1080966172666970140) (lf 16174686353) (lf 16174686353)) (node (lf 8855446076609906966672) (lf 9372063005305799114848) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 1085498367919587504) (lf 990883187016384526) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 10134659219) (lf 102263641554990) (lf 1818844) (lf 10134659219)) (node (lf 11584834534455803985946) (lf 1035930175722176558) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 2834506) (lf 124809334915092) (lf 2834506) (lf 2834506)) (node (lf 66528440164409) (lf 828743699323617300) (lf 66528440164409) (lf 66528440164409))) (node (node (lf 33537319477275) (lf 927853682350473292) (lf 33537319477275) (lf 33537319477275)) (node (lf 98531217785703672605851654) (lf 9150593965840568942644) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 9003074085041039229124) (lf 1022435874480783408) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3178773) (lf 114359276273686) (lf 3178773) (lf 3178773))) (node (node (lf 126455112851590) (lf 1117018060839911524) (lf 126455112851590) (lf 126455112851590)) (node (lf 130305886822541) (lf 8265105227498765598796) (lf 130305886822541) (lf 130305886822541)) (node (lf 1941731) (lf 84671790792716) (lf 1941731) (lf 1941731)) (node (lf 3490125) (lf 114359947362336) (lf 3490125) (lf 3490125))))) (node (node (node (node (lf 548899) (lf 3178841) (lf 11006345252) (lf 548899)) (node (lf 12416589993) (lf 1135039055815114757) (lf 12416589993) (lf 12416589993)) (node (lf 114912858267791) (lf 9150548944137946316878) (lf 114912858267791) (lf 114912858267791)) (node (lf 8389501005) (lf 8560172032700990390284) (lf 8389501005) (lf 8389501005))) (node (node (lf 13624369291) (lf 3383707) (lf 13959299132) (lf 13624369291)) (node (lf 31339638464533) (lf 1144027563506122780) (lf 31339638464533) (lf 31339638464533)) (node (lf 119311441748119) (lf 9372081032898448162936) (lf 119311441748119) (lf 119311441748119)) (node (lf 2023603) (lf 999907978457432078) (lf 2023603) (lf 2023603))) (node (node (lf 204823) (lf 138547525812270) (lf 204823) (lf 204823)) (node (lf 8523341883) (lf 1144031961552699438) (lf 8523341883) (lf 8523341883)) (node (lf 139652943757518) (lf 1022418280818081818) (lf 139652943757518) (lf 139652943757518)) (node (lf 2056379) (lf 108861583835156) (lf 2056379) (lf 2056379))) (node (node (lf 4228079639) (lf 1035941172919189582) (lf 4228079639) (lf 4228079639)) (node (lf 5973352521) (lf 8486421110491804434490) (lf 5973352521) (lf 5973352521)) (node (lf 62129454243941) (lf 15235317828) (lf 62129454243941) (lf 62129454243941)) (node (lf 3359023) (lf 96767358402586) (lf 3359023) (lf 3359023)))) (node (node (node (lf 7158066364012550996100) (lf 3490145) (lf 120957419618342) (lf 7158066364012550996100)) (node (lf 15906250893) (lf 102258474074140) (lf 15906250893) (lf 15906250893)) (node (lf 8781650092016033906830) (lf 8855446079352376918102) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 8523735143) (lf 675618013457858574) (lf 8523735143) (lf 8523735143))) (node (node (lf 113259362508934) (lf 113254932381701) (lf 990900782826569796) (lf 113259362508934)) (node (lf 3825623079) (lf 1117018059967332380) (lf 3825623079) (lf 3825623079)) (node (lf 9076798002144061472918) (lf 15234859020) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 7852564533) (lf 6789095454835348815892) (lf 7852564533) (lf 7852564533))) (node (node (lf 5972893717) (lf 1080962875541815348) (lf 5972893717) (lf 5972893717)) (node (lf 12752126112) (lf 1144046255204073518) (lf 12752126112) (lf 12752126112)) (node (lf 123709622460577) (lf 1022425977802244128) (lf 123709622460577) (lf 123709622460577)) (node (lf 210015244697662) (lf 7674566193072293806102) (lf 210015244697662) (lf 210015244697662))) (node (node (lf 15100813457) (lf 1026938371845161046) (lf 15100813457) (lf 15100813457)) (node (lf 647243) (lf 8855401027962940342330) (lf 647243) (lf 647243)) (node (lf 132506789404873) (lf 16846094424) (lf 132506789404873) (lf 132506789404873)) (node (lf 3211577) (lf 118757591285786) (lf 3211577) (lf 3211577)))) (node (node (node (lf 1368199) (lf 3359083) (lf 120958090706992) (lf 1368199)) (node (lf 91277957943850287122137102) (lf 1026919677798285340) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 123709085573265) (lf 8486529217773582450784) (lf 123709085573265) (lf 123709085573265)) (node (lf 62129454063665) (lf 720654009731645454) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 14026940559) (lf 138546786828293) (lf 14765572166) (lf 14026940559)) (node (lf 11511308765289616048152) (lf 963869282075574318) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 136904298930391) (lf 1022407285298987028) (lf 136904298930391) (lf 136904298930391)) (node (lf 1040503) (lf 7010501419716539875348) (lf 1040503) (lf 1040503))) (node (node (lf 3959660571) (lf 1008908577555300357) (lf 3959660571) (lf 3959660571)) (node (lf 125907840311491) (lf 9371864822732938641460) (lf 125907840311491) (lf 125907840311491)) (node (lf 59930430971941) (lf 124805710315558) (lf 59930430971941) (lf 59930430971941)) (node (lf 3383707) (lf 936831191234347030) (lf 3383707) (lf 3383707))) (node (node (lf 15369281699) (lf 1117015861816655968) (lf 15369281699) (lf 15369281699)) (node (lf 121510062301387) (lf 9150620990736868098106) (lf 121510062301387) (lf 121510062301387)) (node (lf 909421) (lf 7010429357724455305228) (lf 909421) (lf 909421)) (node (lf 3195205) (lf 101165807632416) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1384601) (lf 3375481) (lf 120958627577912) (lf 1384601)) (node (lf 434227) (lf 927853678659469340) (lf 434227) (lf 434227)) (node (lf 14430134419) (lf 9371981942711529554020) (lf 14430134419) (lf 14430134419)) (node (lf 1085497268139327664) (lf 96766553096206) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 10403111059) (lf 117653515911173) (lf 10403111059) (lf 10403111059)) (node (lf 105015911211163) (lf 1144016568389681198) (lf 105015911211163) (lf 105015911211163)) (node (lf 23220273178) (lf 1022405086409916438) (lf 23220273178) (lf 23220273178)) (node (lf 13872496543863466033208) (lf 101165002326036) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 18143888187405) (lf 1026932874152804428) (lf 18143888187405) (lf 18143888187405)) (node (lf 127007486173379) (lf 8855464075059188760628) (lf 127007486173379) (lf 127007486173379)) (node (lf 9003074083391570215076) (lf 124806918275128) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3293461) (lf 14765178902) (lf 3293461) (lf 3293461))) (node (node (lf 3288670247) (lf 1144039658134208517) (lf 3288670247) (lf 3288670247)) (node (lf 8707800064226900869260) (lf 9150548943038434689100) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1958115) (lf 7674566187574735667212) (lf 1958115) (lf 1958115)) (node (lf 3490127) (lf 14765260832) (lf 3490127) (lf 3490127))))) (node (node (node (node (lf 1335429) (lf 3293529) (lf 14899511332) (lf 1335429)) (node (lf 3959808043) (lf 1144046255204073479) (lf 3959808043) (lf 3959808043)) (node (lf 122609439695047) (lf 9298167932724164952142) (lf 122609439695047) (lf 122609439695047)) (node (lf 1974509) (lf 14765096972) (lf 1974509) (lf 1974509))) (node (node (lf 81000833945388945089052676) (lf 3506559) (lf 1802300) (lf 81000833945388945089052676)) (node (lf 93091568025196665124454420) (lf 1080981565829988380) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 135804250415303) (lf 1022401787203895308) (lf 135804250415303) (lf 135804250415303)) (node (lf 1859763) (lf 118756785979406) (lf 1859763) (lf 1859763))) (node (node (lf 83573018345606) (lf 837768495663366196) (lf 83573018345606) (lf 83573018345606)) (node (lf 516143) (lf 1144037459110920238) (lf 516143) (lf 516143)) (node (lf 193520556769312) (lf 972862188551864346) (lf 193520556769312) (lf 193520556769312)) (node (lf 208915598835772) (lf 122060555845652) (lf 208915598835772) (lf 208915598835772))) (node (node (lf 1288063580436119566) (lf 1117005965339246597) (lf 1288063580436119566) (lf 1288063580436119566)) (node (lf 14027399367) (lf 9371864826031473524794) (lf 14027399367) (lf 14027399367)) (node (lf 66527500754985) (lf 1044959921408114758) (lf 66527500754985) (lf 66527500754985)) (node (lf 3522863) (lf 936833390257602586) (lf 3522863) (lf 3522863)))) (node (node (node (lf 303109) (lf 3424613) (lf 104464745218086) (lf 303109)) (node (lf 1062946280492531852) (lf 123151745138716) (lf 1062946280492531852) (lf 1062946280492531852)) (node (lf 53331750412361) (lf 8855464093750886432854) (lf 53331750412361) (lf 53331750412361)) (node (lf 8523735087) (lf 990874390923231246) (lf 8523735087) (lf 8523735087))) (node (node (lf 2214731791) (lf 117656804573212) (lf 114362363281476) (lf 2214731791)) (node (lf 3825524759) (lf 1117019159478976540) (lf 3825524759) (lf 3825524759)) (node (lf 5973401673) (lf 1022405085873045518) (lf 5973401673) (lf 5973401673)) (node (lf 16712114357) (lf 990876590349172756) (lf 16712114357) (lf 16712114357))) (node (node (lf 10268893333) (lf 1135006070465789957) (lf 10268893333) (lf 10268893333)) (node (lf 4765294659) (lf 7527109350565335220276) (lf 4765294659) (lf 4765294659)) (node (lf 1013431976714698912) (lf 1044959918857977888) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 140204310257855) (lf 87970996813846) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 2885984291) (lf 1080981567239487574) (lf 2885984291) (lf 2885984291)) (node (lf 13758980291) (lf 8412724206189379584058) (lf 13758980291) (lf 13758980291)) (node (lf 132506789388489) (lf 1859806) (lf 132506789388489) (lf 132506789388489)) (node (lf 3359035) (lf 1044957169676255258) (lf 3359035) (lf 3359035)))) (node (node (node (lf 79791760605869320014184452) (lf 3375473) (lf 104465416306736) (lf 79791760605869320014184452)) (node (lf 62125695688721) (lf 1135006070465789980) (lf 62125695688721) (lf 62125695688721)) (node (lf 132506252353741) (lf 9371972933313251541088) (lf 132506252353741) (lf 132506252353741)) (node (lf 13577312605488510795824) (lf 999887087736193038) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 11879587985) (lf 139646903238684) (lf 14765654096) (lf 11879587985)) (node (lf 136901614280873) (lf 1116991671687872558) (lf 136901614280873) (lf 136901614280873)) (node (lf 136904298930377) (lf 1022418280415428628) (lf 136904298930377) (lf 136904298930377)) (node (lf 17114800375) (lf 8560027921910960783380) (lf 17114800375) (lf 17114800375))) (node (node (lf 102264984453258) (lf 1026922978548154426) (lf 102264984453258) (lf 102264984453258)) (node (lf 1026930679425286276) (lf 9298086853637220974644) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 107598382910851810972958756) (lf 1022435873809694758) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 3260681) (lf 999903580947726358) (lf 3260681) (lf 3260681))) (node (node (lf 8412526037914533249156) (lf 1144037459715145824) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 121510062301381) (lf 9298239979323086733370) (lf 121510062301381) (lf 121510062301381)) (node (lf 909411) (lf 81373255860236) (lf 909411) (lf 909411)) (node (lf 3162439) (lf 1044923081459990560) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1138699) (lf 3473785) (lf 108863999754296) (lf 1138699)) (node (lf 12550840499) (lf 1035940071326973980) (lf 12550840499) (lf 12550840499)) (node (lf 186924762071060) (lf 9298276031209849946212) (lf 186924762071060) (lf 186924762071060)) (node (lf 974947) (lf 101164599672846) (lf 974947) (lf 974947))) (node (node (lf 14161240211) (lf 125351036829701) (lf 14161240211) (lf 14161240211)) (node (lf 1126004372998013082) (lf 1135019264605519918) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 16913268957) (lf 1022425977131155478) (lf 16913268957) (lf 16913268957)) (node (lf 136905641238745) (lf 1044916484390223892) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 10477894764999764770828) (lf 1080976069681348684) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 8486430125394151096454) (lf 9150620987438333214772) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 108203214782563847118798886) (lf 1022435875017654328) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3522845) (lf 6493974574551758274586) (lf 3522845) (lf 3522845))) (node (node (lf 3825541157) (lf 1080990363332509798) (lf 3825541157) (lf 3825541157)) (node (lf 1695823) (lf 9150593979034708475980) (lf 1695823) (lf 1695823)) (node (lf 1859787) (lf 738667308729532428) (lf 1859787) (lf 1859787)) (node (lf 3342673) (lf 7674593222366639472676) (lf 3342673) (lf 3342673))))) (node (node (node (node (lf 1335431) (lf 3440987) (lf 8560081975002093977638) (lf 1335431)) (node (lf 1400971) (lf 1135043453861691399) (lf 1400971) (lf 1400971)) (node (lf 122609439662223) (lf 9298194954321929224270) (lf 122609439662223) (lf 122609439662223)) (node (lf 16980484301) (lf 7010429358823966933006) (lf 16980484301) (lf 16980484301))) (node (node (lf 13758505101) (lf 138547391594503) (lf 990910678028714046) (lf 13758505101)) (node (lf 134702591025301) (lf 1026943867054456860) (lf 134702591025301) (lf 134702591025301)) (node (lf 122609976631447) (lf 1022418279878557708) (lf 122609976631447) (lf 122609976631447)) (node (lf 8389599349) (lf 14899331086) (lf 8389599349) (lf 8389599349))) (node (node (lf 117657878806662) (lf 963869282075574277) (lf 117657878806662) (lf 117657878806662)) (node (lf 17114325179) (lf 1135032458745249838) (lf 17114325179) (lf 17114325179)) (node (lf 123710025212113) (lf 15234973722) (lf 123710025212113) (lf 123710025212113)) (node (lf 1139548161054703836) (lf 127553281785876) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 2214830105) (lf 1135020364721520718) (lf 2214830105) (lf 2214830105)) (node (lf 14564270277) (lf 8486430117691059191866) (lf 14564270277) (lf 14564270277)) (node (lf 66528037642313) (lf 124809335406672) (lf 66528037642313) (lf 66528037642313)) (node (lf 3375413) (lf 10335256602) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1351813) (lf 3359079) (lf 118758396592166) (lf 1351813)) (node (lf 26941189349391) (lf 136347495284764) (lf 26941189349391) (lf 26941189349391)) (node (lf 101553310987325458780586000) (lf 8855473100950141190230) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 16175194319) (lf 7010456380421731205134) (lf 16175194319) (lf 16175194319))) (node (node (lf 3288473613) (lf 126452763508764) (lf 14765555780) (lf 3288473613)) (node (lf 7986274327) (lf 1135039055815114780) (lf 7986274327) (lf 7986274327)) (node (lf 6510288969) (lf 1022435872199081998) (lf 6510288969) (lf 6510288969)) (node (lf 1135043461982748852) (lf 6789122476433113088020) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 10805780629) (lf 1144013269854748679) (lf 10805780629) (lf 10805780629)) (node (lf 13624729795) (lf 8855274923874838855732) (lf 13624729795) (lf 13624729795)) (node (lf 843875) (lf 1022418281489170468) (lf 843875) (lf 843875)) (node (lf 1148555360443547838) (lf 990883187553255446) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 11476983971) (lf 1117010364392734806) (lf 11476983971) (lf 11476983971)) (node (lf 927853687049044106) (lf 9298167921729048674362) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 136905372803273) (lf 6124958620587021942796) (lf 136905372803273) (lf 136905372803273)) (node (lf 3506491) (lf 90170691190816) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1646727) (lf 3482023) (lf 990906279042613296) (lf 1646727)) (node (lf 1450153) (lf 963872580610506780) (lf 1450153) (lf 1450153)) (node (lf 132506252353681) (lf 9150666047623862812768) (lf 132506252353681) (lf 132506252353681)) (node (lf 132507057856721) (lf 90169483231246) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1543675923) (lf 98964972404782) (lf 1044956074325377112) (lf 1543675923)) (node (lf 1531963) (lf 927843783054671918) (lf 1531963) (lf 1531963)) (node (lf 1117015867454570648) (lf 1022425976996937748) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 17114783959) (lf 999890386673778708) (lf 17114783959) (lf 17114783959))) (node (node (lf 102264984453258) (lf 1116994970222804999) (lf 102264984453258) (lf 102264984453258)) (node (lf 56630151028807) (lf 9298122882434240004148) (lf 56630151028807) (lf 56630151028807)) (node (lf 134705812644037) (lf 16845684774) (lf 134705812644037) (lf 134705812644037)) (node (lf 3244301) (lf 999907978994302998) (lf 3244301) (lf 3244301))) (node (node (lf 88859811084653856798556166) (lf 1080989262411497477) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 121510062301325) (lf 9372080998813587701818) (lf 121510062301325) (lf 121510062301325)) (node (lf 811051) (lf 7674539165976971395084) (lf 811051) (lf 811051)) (node (lf 3342663) (lf 104464342564896) (lf 3342663) (lf 3342663)))) (node (node (node (lf 9597722763) (lf 3375485) (lf 14765457464) (lf 9597722763)) (node (lf 12550824083) (lf 1144026463994478620) (lf 12550824083) (lf 12550824083)) (node (lf 1761367) (lf 9298240003512342544486) (lf 1761367) (lf 1761367)) (node (lf 2023669) (lf 122055320633358) (lf 2023669) (lf 2023669))) (node (node (lf 3557007381) (lf 131948911902725) (lf 3557007381) (lf 3557007381)) (node (lf 68723570860085) (lf 1035941170838618158) (lf 68723570860085) (lf 68723570860085)) (node (lf 123710025162959) (lf 122055857823766) (lf 123710025162959) (lf 123710025162959)) (node (lf 1121531563521933528) (lf 7969849205141493235732) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 10478020867438799912972) (lf 1135019265209892940) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 1646665) (lf 9372026952319524274228) (lf 1646665) (lf 1646665)) (node (lf 131407277777063) (lf 16845832248) (lf 131407277777063) (lf 131407277777063)) (node (lf 3522847) (lf 7969714100451206758426) (lf 3522847) (lf 3522847))) (node (node (lf 7046897705) (lf 1117019160485757030) (lf 7046897705) (lf 7046897705)) (node (lf 100949364581849158054887438) (lf 9371972922318135263308) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 1663147) (lf 990888684440387596) (lf 1663147) (lf 1663147)) (node (lf 3473749) (lf 8560081973902582349860) (lf 3473749) (lf 3473749)))))) (node (node (node (node (node (lf 155659) (lf 3424599) (lf 101166076067876) (lf 155659)) (node (lf 11879653541) (lf 1144040758115811430) (lf 11879653541) (lf 11879653541)) (node (lf 122609573945547) (lf 9372062994310682837068) (lf 122609573945547) (lf 122609573945547)) (node (lf 7584194637) (lf 9395732492) (lf 7584194637) (lf 7584194637))) (node (node (lf 11476787339) (lf 3506557) (lf 1044942872669356092) (lf 11476787339)) (node (lf 29140480991253) (lf 1080977167783411740) (lf 29140480991253) (lf 29140480991253)) (node (lf 1540295949585793046) (lf 9298276037806919712880) (lf 1540295949585793046) (lf 1540295949585793046)) (node (lf 2056439) (lf 104463134605326) (lf 2056439) (lf 2056439))) (node (node (lf 98966046916740) (lf 136348502523950) (lf 98966046916740) (lf 98966046916740)) (node (lf 1564735) (lf 1080981565829988398) (lf 1564735) (lf 1564735)) (node (lf 123160269340878) (lf 15234940950) (lf 123160269340878) (lf 123160269340878)) (node (lf 1121530463204868280) (lf 8560172037099036901396) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 4228128791) (lf 1026933971449659397) (lf 4228128791) (lf 4228128791)) (node (lf 5436416069) (lf 7896125300132025040954) (lf 5436416069) (lf 5436416069)) (node (lf 9076843046387410583718) (lf 2056252) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3227941) (lf 90170288537626) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1335443) (lf 3375457) (lf 8560118003799113007142) (lf 1335443)) (node (lf 11476967565) (lf 1144052852273938439) (lf 11476967565) (lf 11476967565)) (node (lf 8781587041621250719886) (lf 9372062995410194464846) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 8523751535) (lf 5682272792713718054926) (lf 8523751535) (lf 8523751535))) (node (node (lf 81605370723237347941498886) (lf 98965106622492) (lf 14765506622) (lf 81605370723237347941498886)) (node (lf 1098977826827436180) (lf 1144037459110920220) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 8191327264458147414166) (lf 124809334849548) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1024117) (lf 999881590580625428) (lf 1024117) (lf 1024117))) (node (node (lf 5972893719) (lf 1026919677798285319) (lf 5972893719) (lf 5972893719)) (node (lf 12416589985) (lf 1144040757645852718) (lf 12416589985) (lf 12416589985)) (node (lf 123709890961617) (lf 1022418281220735008) (lf 123709890961617) (lf 123709890961617)) (node (lf 2089087) (lf 999883789738131478) (lf 2089087) (lf 2089087))) (node (node (lf 53328528777241) (lf 1008923973335646294) (lf 53328528777241) (lf 53328528777241)) (node (lf 1663051) (lf 8265105217603160948794) (lf 1663051) (lf 1663051)) (node (lf 136904835916005) (lf 124809469689944) (lf 136904835916005) (lf 136904835916005)) (node (lf 3424567) (lf 990906277566218266) (lf 3424567) (lf 3424567)))) (node (node (node (lf 581639) (lf 3539303) (lf 990893084902883376) (lf 581639)) (node (lf 34637770711055) (lf 927840484519739420) (lf 34637770711055) (lf 34637770711055)) (node (lf 123709085573321) (lf 9298276023513268551766) (lf 123709085573321) (lf 123709085573321)) (node (lf 1974385) (lf 84671925010446) (lf 1974385) (lf 1974385))) (node (node (lf 9731956877) (lf 136348368306204) (lf 114362497499206) (lf 9731956877)) (node (lf 1515577) (lf 837768490630152238) (lf 1515577) (lf 1515577)) (node (lf 66526963769369) (lf 1022399588717477908) (lf 66526963769369) (lf 66526963769369)) (node (lf 991351) (lf 990879888884105236) (lf 991351) (lf 991351))) (node (node (lf 14564139161) (lf 963872580610506757) (lf 14564139161) (lf 14564139161)) (node (lf 6778593349) (lf 8412634130898297126964) (lf 6778593349) (lf 6778593349)) (node (lf 1859779) (lf 15235055652) (lf 1859779) (lf 1859779)) (node (lf 3482023) (lf 999900282412793878) (lf 3482023) (lf 3482023))) (node (node (lf 10773348921001831055364) (lf 1026943869403299936) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 100344827885064449117683724) (lf 9298185936127558189114) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 9150634525732254580904) (lf 6051198665889813790732) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3309885) (lf 96767761055776) (lf 3309885) (lf 3309885)))) (node (node (node (lf 1253521) (lf 3506547) (lf 14899609648) (lf 1253521)) (node (lf 16174686377) (lf 1116994970222805020) (lf 16174686377) (lf 16174686377)) (node (lf 8855446076609906933904) (lf 9372081019704308629600) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 8892402629997261095088) (lf 91268994875406) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 10403094675) (lf 112159112134702) (lf 15571058792) (lf 10403094675)) (node (lf 11584825526706189451290) (lf 1080966172666970158) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 2834458) (lf 1044959918052671508) (lf 2834458) (lf 2834458)) (node (lf 66527500640313) (lf 7010591491709087449108) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 15944730714125) (lf 927853682484691020) (lf 15944730714125) (lf 15944730714125)) (node (lf 98531217821732469624815622) (lf 9298167918430513791028) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 9003074085041039229092) (lf 1044959919931719728) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3195157) (lf 118757322850326) (lf 3195157) (lf 3195157))) (node (node (lf 126455045701766) (lf 1117018059967332359) (lf 126455045701766) (lf 126455045701766)) (node (lf 130306960629901) (lf 8412679180088710447180) (lf 130306960629901) (lf 130306960629901)) (node (lf 2056429) (lf 6493974566855176880140) (lf 2056429) (lf 2056429)) (node (lf 3359055) (lf 118757993938976) (lf 3359055) (lf 3359055))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3211609) (lf 104464611000356) (lf 77978150488493595035746308)) (node (lf 15637815465) (lf 1135039056419192944) (lf 15637815465) (lf 15637815465)) (node (lf 131406606508239) (lf 9298122896727891165262) (lf 131406606508239) (lf 131406606508239)) (node (lf 16175177957) (lf 108861046964236) (lf 16175177957) (lf 16175177957))) (node (node (lf 7453250302387237781643) (lf 3408255) (lf 14496235580) (lf 7453250302387237781643)) (node (lf 33538661720085) (lf 1008923970718318620) (lf 33538661720085) (lf 33538661720085)) (node (lf 122610110881991) (lf 1022395190134030348) (lf 122610110881991) (lf 122610110881991)) (node (lf 2056419) (lf 8560181040999756775438) (lf 2056419) (lf 2056419))) (node (node (lf 188435) (lf 139646432821253) (lf 188435) (lf 188435)) (node (lf 4228341807) (lf 1080987063388209198) (lf 4228341807) (lf 4228341807)) (node (lf 1843297) (lf 124804905009178) (lf 1843297) (lf 1843297)) (node (lf 2072701) (lf 114359142055956) (lf 2072701) (lf 2072701))) (node (node (lf 4228079631) (lf 1080977167783411717) (lf 4228079631) (lf 4228079631)) (node (lf 7047094345) (lf 8855355991966666555450) (lf 7047094345) (lf 7047094345)) (node (lf 66527500755045) (lf 1022431477910601798) (lf 66527500755045) (lf 66527500755045)) (node (lf 3408175) (lf 828746997858500634) (lf 3408175) (lf 3408175)))) (node (node (node (lf 1089541) (lf 3514795) (lf 122056931246118) (lf 1089541)) (node (lf 15906152589) (lf 112155286683676) (lf 15906152589) (lf 15906152589)) (node (lf 1712209) (lf 9298167937122211463254) (lf 1712209) (lf 1712209)) (node (lf 7449927759) (lf 7010438366023221690382) (lf 7449927759) (lf 7449927759))) (node (node (lf 113259295359110) (lf 113258757996572) (lf 108864805060676) (lf 113259295359110)) (node (lf 3825623063) (lf 1135032458745249820) (lf 3825623063) (lf 3825623063)) (node (lf 9076798001593970114710) (lf 1022398488803180558) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 958517) (lf 693635710502256660) (lf 958517) (lf 958517))) (node (node (lf 3825475609) (lf 1116991671687872517) (lf 3825475609) (lf 3825475609)) (node (lf 104465954111648) (lf 1135043453861691438) (lf 104465954111648) (lf 104465954111648)) (node (lf 1013431976714764496) (lf 1022431475360464928) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 210015244632126) (lf 7969714098252183502870) (lf 210015244632126) (lf 210015244632126))) (node (node (lf 123156108083344) (lf 1035945570965700694) (lf 123156108083344) (lf 123156108083344)) (node (lf 614467) (lf 9150548933142830039098) (lf 614467) (lf 614467)) (node (lf 136904835915977) (lf 1859804) (lf 136904835915977) (lf 136904835915977)) (node (lf 3227961) (lf 122060555894810) (lf 3227961) (lf 3227961)))) (node (node (node (lf 1630343) (lf 3457387) (lf 122057602334768) (lf 1630343)) (node (lf 91277957943849737030778894) (lf 1035926877187244060) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 132505178595473) (lf 8855464099248444571744) (lf 132505178595473) (lf 132505178595473)) (node (lf 13577312605488510992464) (lf 7010483402019495477262) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 10805715085) (lf 138546786828295) (lf 14899789894) (lf 10805715085)) (node (lf 12416622761) (lf 1008905279020367918) (lf 12416622761) (lf 12416622761)) (node (lf 123709622509721) (lf 747678908648046612) (lf 123709622509721) (lf 123709622509721)) (node (lf 7986798679) (lf 7231862348601457147924) (lf 7986798679) (lf 7986798679))) (node (node (lf 237595) (lf 1008908580038639674) (lf 237595) (lf 237595)) (node (lf 125907840344261) (lf 8486430114392524308532) (lf 125907840344261) (lf 125907840344261)) (node (lf 57731139018789) (lf 1022421580158320678) (lf 57731139018789) (lf 57731139018789)) (node (lf 3178761) (lf 122055857504278) (lf 3178761) (lf 3178761))) (node (node (lf 12148088997) (lf 1117015861950873696) (lf 12148088997) (lf 12148088997)) (node (lf 114912724082829) (lf 9298194943326812946490) (lf 114912724082829) (lf 114912724082829)) (node (lf 893027) (lf 7674512144379207122956) (lf 893027) (lf 893027)) (node (lf 3227973) (lf 855771894291857440) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1646745) (lf 3408249) (lf 12348522552) (lf 1646745)) (node (lf 3959857203) (lf 963882476215304220) (lf 3959857203) (lf 3959857203)) (node (lf 117661905731730) (lf 9150666049822886068324) (lf 117661905731730) (lf 117661905731730)) (node (lf 974965) (lf 828740400788733966) (lf 974965) (lf 974965))) (node (node (lf 12013723795) (lf 117656670355502) (lf 12013723795) (lf 12013723795)) (node (lf 102816351084699) (lf 963882476215304238) (lf 102816351084699) (lf 102816351084699)) (node (lf 139103322218701) (lf 1022408384944848918) (lf 139103322218701) (lf 139103322218701)) (node (lf 113643491687329514818043960) (lf 855765297222090772) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 33537319477269) (lf 1035940071326973957) (lf 33537319477269) (lf 33537319477269)) (node (lf 127008023044291) (lf 9150611980239078457396) (lf 127008023044291) (lf 127008023044291)) (node (lf 1892455) (lf 1022421581366280248) (lf 1892455) (lf 1892455)) (node (lf 3326229) (lf 1044957169407819798) (lf 3326229) (lf 3326229))) (node (node (lf 3825541159) (lf 1144039658604183652) (lf 3825541159) (lf 3825541159)) (node (lf 8707854109071898132620) (lf 9298122895628379537484) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 2056431) (lf 7969714092754625363980) (lf 2056431) (lf 2056431)) (node (lf 3211601) (lf 1044957170078908448) (lf 3211601) (lf 3211601))))) (node (node (node (node (lf 1597573) (lf 3342681) (lf 127554355527716) (lf 1597573)) (node (lf 3154468875) (lf 1144046255808168048) (lf 3154468875) (lf 3154468875)) (node (lf 113813078204559) (lf 9371954909019137376334) (lf 113813078204559) (lf 113813078204559)) (node (lf 16980484325) (lf 14899314700) (lf 16980484325) (lf 16980484325))) (node (node (lf 9887797105876965343236) (lf 3539327) (lf 1818684) (lf 9887797105876965343236)) (node (lf 101716973740197) (lf 1117010363385823260) (lf 101716973740197) (lf 101716973740197)) (node (lf 119311441649815) (lf 1022405085738827788) (lf 119311441649815) (lf 119311441649815)) (node (lf 1728691) (lf 122060555796494) (lf 1728691) (lf 1728691))) (node (node (lf 963853893275631750) (lf 918833288956182580) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 8523341871) (lf 1035953265466703918) (lf 8523341871) (lf 8523341871)) (node (lf 193520556703776) (lf 1022435873004388378) (lf 193520556703776) (lf 193520556703776)) (node (lf 208915598770236) (lf 1044956069761974292) (lf 208915598770236) (lf 208915598770236))) (node (node (lf 1288063580436086798) (lf 1117005966212005966) (lf 1288063580436086798) (lf 1288063580436086798)) (node (lf 14564270279) (lf 7896134307331279798330) (lf 14564270279) (lf 14564270279)) (node (lf 66528037642341) (lf 15235334214) (lf 66528037642341) (lf 66528037642341)) (node (lf 3211569) (lf 120956614311962) (lf 3211569) (lf 3211569)))) (node (node (node (lf 565253) (lf 3457381) (lf 8560172046994641551398) (lf 565253)) (node (lf 129754184630412) (lf 125351036829724) (lf 129754184630412) (lf 129754184630412)) (node (lf 62128917192783) (lf 9150611998930776129622) (lf 62128917192783) (lf 62128917192783)) (node (lf 7449731119) (lf 999881590177972238) (lf 7449731119) (lf 7449731119))) (node (node (lf 3288473615) (lf 125353251864604) (lf 8560262135479863541828) (lf 3288473615)) (node (lf 4228276263) (lf 1135033558256893980) (lf 4228276263) (lf 4228276263)) (node (lf 8120901719) (lf 1022413881966198798) (lf 8120901719) (lf 8120901719)) (node (lf 16980549861) (lf 999883789603913748) (lf 16980549861) (lf 16980549861))) (node (node (lf 10805780631) (lf 1135006071070359604) (lf 10805780631) (lf 10805780631)) (node (lf 13356277955) (lf 7600896326860307644468) (lf 13356277955) (lf 13356277955)) (node (lf 1013431976446263456) (lf 15235022880) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 140203773386943) (lf 90170020102166) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 11208532131) (lf 1080981567373705302) (lf 11208532131) (lf 11208532131)) (node (lf 13758980235) (lf 8486511182484352008250) (lf 13758980235) (lf 13758980235)) (node (lf 132506789388457) (lf 2056414) (lf 132506789388457) (lf 132506789388457)) (node (lf 3391803) (lf 14899429402) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1187975) (lf 3408241) (lf 990899681972748336) (lf 1187975)) (node (lf 1369121227842846736) (lf 1144013269854748700) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 123709085556881) (lf 8855473106447699329120) (lf 123709085556881) (lf 123709085556881)) (node (lf 13577312605488242360368) (lf 87970459942926) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 14027071633) (lf 139646432673799) (lf 14899871824) (lf 14027071633)) (node (lf 16711622825) (lf 1135006070465789998) (lf 16711622825) (lf 16711622825)) (node (lf 136904298930329) (lf 124804502355988) (lf 136904298930329) (lf 136904298930329)) (node (lf 16712130791) (lf 90169885884436) (lf 16712130791) (lf 16712130791))) (node (node (lf 10403070090) (lf 1080966174076698682) (lf 10403070090) (lf 10403070090)) (node (lf 1026932878448541828) (lf 9371873829932193398836) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 107598678058756990325784612) (lf 138003608813606) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3293449) (lf 104463671476246) (lf 3293449) (lf 3293449))) (node (node (lf 1368103) (lf 1035953265466703877) (lf 1368103) (lf 1368103)) (node (lf 130306155323589) (lf 9372026955618059157562) (lf 130306155323589) (lf 130306155323589)) (node (lf 909387) (lf 82472767504396) (lf 909387) (lf 909387)) (node (lf 3211591) (lf 10737909792) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1006739467) (lf 3506553) (lf 114361557975096) (lf 1006739467)) (node (lf 12148170915) (lf 1080976068271767580) (lf 12148170915) (lf 12148170915)) (node (lf 1531287650886516756) (lf 9372063007504822370404) (lf 1531287650886516756) (lf 1531287650886516756)) (node (lf 974899) (lf 855761998687207438) (lf 974899) (lf 974899))) (node (node (lf 7748434236364146507923) (lf 125353251864622) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1126002723126591642) (lf 1144026463994478638) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 138553499295948) (lf 1022431474689376278) (lf 138553499295948) (lf 138553499295948)) (node (lf 136905641238713) (lf 9932603412) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 10478020867438799962132) (lf 1117004865827602437) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 8486466154191170060422) (lf 9371981916323250487348) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 108203214755541699262988326) (lf 138003608961080) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3359007) (lf 720660606801412122) (lf 3359007) (lf 3359007))) (node (node (lf 7046766629) (lf 1080990363466727526) (lf 7046766629) (lf 7046766629)) (node (lf 44535523106831) (lf 9298167931624653324364) (lf 44535523106831) (lf 44535523106831)) (node (lf 1859755) (lf 90169349013516) (lf 1859755) (lf 1859755)) (node (lf 3375445) (lf 8560036937906308562980) (lf 3375445) (lf 3375445))))) (node (node (node (node (lf 1597575) (lf 3473755) (lf 96768163708966) (lf 1597575)) (node (lf 12550758563) (lf 1144050653250650117) (lf 12550758563) (lf 12550758563)) (node (lf 131405532684431) (lf 9371981930616901648462) (lf 131405532684431) (lf 131405532684431)) (node (lf 2072813) (lf 990873291411587086) (lf 2072813) (lf 2072813))) (node (node (lf 918813498284261508) (lf 139647037456389) (lf 999917877283455038) (lf 918813498284261508)) (node (lf 134702322458773) (lf 1035951066443415580) (lf 134702322458773) (lf 134702322458773)) (node (lf 135804653068487) (lf 124803965485068) (lf 135804653068487) (lf 135804653068487)) (node (lf 8121131109) (lf 127552879132686) (lf 8121131109) (lf 8121131109))) (node (node (lf 1253401) (lf 963869285229969460) (lf 1253401) (lf 1253401)) (node (lf 17047216314) (lf 1144039658134208558) (lf 17047216314) (lf 17047216314)) (node (lf 123710025212065) (lf 16845586458) (lf 123710025212065) (lf 123710025212065)) (node (lf 139105000128748) (lf 5903651740395191353366) (lf 139105000128748) (lf 139105000128748))) (node (node (lf 2214830097) (lf 1144027563976278094) (lf 2214830097) (lf 2214830097)) (node (lf 15638012101) (lf 8855364999165921312826) (lf 15638012101) (lf 15638012101)) (node (lf 108807751456828358694338600) (lf 124809469624400) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3424565) (lf 990896381961420826) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1613957) (lf 3408231) (lf 122060555993126) (lf 1613957)) (node (lf 34637904994343) (lf 138546786975772) (lf 34637904994343) (lf 34637904994343)) (node (lf 101553901283135817486237712) (lf 9150621006130030886998) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 17114718439) (lf 7674539167076483022862) (lf 17114718439) (lf 17114718439))) (node (node (lf 5435957261) (lf 126452897726492) (lf 14899773508) (lf 5435957261)) (node (lf 11437512784544570687526) (lf 1144046255204073500) (lf 11437512784544570687526) (lf 11437512784544570687526)) (node (lf 8120967257) (lf 124809334865934) (lf 8120967257) (lf 8120967257)) (node (lf 2023543) (lf 720657308266528788) (lf 2023543) (lf 2023543))) (node (node (lf 12416393365) (lf 918836587491065914) (lf 12416393365) (lf 12416393365)) (node (lf 14161600707) (lf 9150422829054728552500) (lf 14161600707) (lf 14161600707)) (node (lf 811075) (lf 124805576097828) (lf 811075) (lf 811075)) (node (lf 1148555359906676926) (lf 91269531746326) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 12013854883) (lf 1135024762163740677) (lf 12013854883) (lf 12013854883)) (node (lf 1679437) (lf 9371954898024021098554) (lf 1679437) (lf 1679437)) (node (lf 136905372803241) (lf 6493893502061884063756) (lf 136905372803241) (lf 136905372803241)) (node (lf 3522875) (lf 91270202834976) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1187973) (lf 3359091) (lf 114361021104176) (lf 1187973)) (node (lf 16174686377) (lf 1008908577555300380) (lf 16174686377) (lf 16174686377)) (node (lf 8855446076609906966728) (lf 9298240000213807661152) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 132507057660081) (lf 747675607495917582) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1812111379) (lf 102258474074117) (lf 14765719640) (lf 1812111379)) (node (lf 34638710399003) (lf 963872580610506798) (lf 34638710399003) (lf 34638710399003)) (node (lf 1117012018962432152) (lf 1022431474555158548) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 16577781975) (lf 91269397528596) (lf 16577781975) (lf 16577781975))) (node (node (lf 102264984453258) (lf 1135009369000722437) (lf 102264984453258) (lf 102264984453258)) (node (lf 56630151012419) (lf 9371909858729212428340) (lf 56630151012419) (lf 56630151012419)) (node (lf 134705812644005) (lf 124806381404208) (lf 134705812644005) (lf 134705812644005)) (node (lf 3260685) (lf 8560181045397803286550) (lf 3260685) (lf 3260685))) (node (node (lf 92370185240710) (lf 1080989263820882020) (lf 92370185240710) (lf 92370185240710)) (node (lf 130306155323533) (lf 7896134317226884448332) (lf 130306155323533) (lf 130306155323533)) (node (lf 614443) (lf 7969687071156861091852) (lf 614443) (lf 614443)) (node (lf 3375437) (lf 990899680899006496) (lf 3375437) (lf 3375437)))) (node (node (node (lf 10403029131) (lf 3391869) (lf 14899675192) (lf 10403029131)) (node (lf 1482805) (lf 963883575726948380) (lf 1482805) (lf 1482805)) (node (lf 48934106488855) (lf 9372026979807314968678) (lf 48934106488855) (lf 48934106488855)) (node (lf 2056437) (lf 1044913185855340558) (lf 2056437) (lf 2056437))) (node (node (lf 83417800140907063963435012) (lf 131950321729582) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 68723570860061) (lf 1080977167783411758) (lf 68723570860061) (lf 68723570860061)) (node (lf 140202833862871) (lf 124809469149206) (lf 140202833862871) (lf 140202833862871)) (node (lf 1121531563521933496) (lf 999903580813508628) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 2214813719) (lf 1144026464464650316) (lf 2214813719) (lf 2214813719)) (node (lf 4899528773) (lf 9298276004821570879540) (lf 4899528773) (lf 4899528773)) (node (lf 128108608413863) (lf 124807857881148) (lf 128108608413863) (lf 128108608413863)) (node (lf 3211553) (lf 990879889286758426) (lf 3211553) (lf 3211553))) (node (node (lf 11342766245) (lf 1135033558256893957) (lf 11342766245) (lf 11342766245)) (node (lf 12322920481182758551566) (lf 9298194953222417596492) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 9224444023323630321834) (lf 96766418878476) (lf 9224444023323630321834) (lf 9224444023323630321834)) (node (lf 3490133) (lf 96768029491236) (lf 3490133) (lf 3490133)))))))
set_option maxRecDepth 524288 in
private def p37939 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x206689a8818a4631b4c9184745a4822cfc3a28b810bd6179c2f1831d2447488c39d480790e6201a920d2410c3e2dfa929c82f0fd949460a3820d01b201ca927c7cb0f7d49063108b4b248221f44468819249b0eac91f524b8f52210e42e8842a4930c2c170524786e2160a445c88b0f6a1cac33b82e0a48b20a428a5243a27221f2920c6010e221a9430d8b6ea47f054c27451338e1a44ca91ec881105148ee1b08d96a47321f43f3c88d0fcd46be29e91aea46f0c6488a52358d9218b43945233819602aa918c111058948be1b085728e8b1d1456a522d810a055a899d13305e11c7e308871ea4571114213522987660fa28dec39f00e51d1618b86350e5e223c3a2881b2379489e0ed824ea25710bc2c586628e431c3439087230d0a44aa3aac75500a91ebe43587ae8f6720943d951bda37a139a912c6130cc5488e34682f0a443189c394484f909e178290fc63b0e7148760888f70a4371b7439c521986c2433a90bc74510fd47fe1d584e48e9b20b43a684e6a3db47fc403474d90321ca43a6866f23d948564468818a42706847f8521180d601bc0d7520f8c761cfa906c0a51d0920b644787451036139a3a4c7491059465e02a91970599482e076811ca413189c8a344dd89ee439226cc4d900de1372256c70d0dba0c7439e44a7895a1a2c25352078c6a1b34902c3170e55480e0ed9032a40318f42ff51ff90e622428fec3bb077200b28fdc7110e8e47e6364862d0e5515e629e8578a3ef151432083710dbe1622841c3b3238538267048173210547d610281ff0acd07862a2854903c121363a6884d0bc147ce2f0887d111a2132410c8210b86451a8f8c615230207828f7c749104147b643e8710a3d718348f1d1e323d31c448f3c87d23cb1d3440c911ea3c70eb4319866f23761ca28f0c8811035477e31391dda3821ca28edc3b7076a00b2232c465103547660148156a3af187c11951d58b1a15d28e9c841112147462a385490059473e3658728a39b22143f1c85d0fc5472e277861d0e45472643e874d1116451a8e3c6a50e254716328887f1102215a8e1c62122f947061d591baa37f1c3438f51bd829e294a8ddc88f23731d1440d84e4a36f21f43a6888b0e511ede0df81e68f2b150c30d917c8e8f466c44543f98a7a1edc3dd87450e8e1e3c41f884f049e15e41fc85e08e971d2c3ca51b58aea46ce3c8884190e621028d8c5f30bde0bc28d7c3610af146b6421885d101146ae3989199049146a62f0881f10ba213a11ec5d30bbe195411e83fea34f10dc8d2c24f0bbe0ffa8d1c0a5022206628d0c21504e20ba28cfc819111a1f7a8cec8192337223443e479390ba1e4a8ccc79310ba224a08bc0af015a0084033811683bf01340ef4101807203ac08051978f621d564298754a32b0cdc1ba5193809a15f40f042a9807a07fc0db81d485430a8434282a8a323013410081de81d703ac0748698a31f09d4178518d80761ad4084518b8d1a1a5c25251898a4a19a28c3c48909221a628c2c03b027e01ca8b9c57f073245ca8c1c04f067a0ecc1b95181840207fc119517f882a0cf41b9517d8e1a086c2ff517b8c8245e61d985fea2e701348b9517781ce04028bac0e7027e04028afd15f04ad45ce0f1802b06ed126e24f849b0d3145c61ca840b08cd45be027839900e545b67f9864d1fc9459e01c9166a2d70c847e351698a8a1c2c36d8698a2cf039c14c8100a2cb027c8b1c62104654586191832720a9457e3cb878590f61e128aec1ff009a06dc0f14005809a08040f2400180120014000805506c61d3c3eac8790fa9456e2288072a2b30ba40cc91578f6e22043bc5155a2a613a417188190ce61c663a6887d0e31454e3de91518e922084273514f861e02940ca514d843608e411982f700fe034404f514b8e12185c35b871ea2930b5c16c8072a28f1b3418c8730a28b0e8c0395143a2861c6443e874d0f6a217c17085dd0cf5450e2e785d30cf60b848a0c86310e61ee289fc0e5020d44f603384daa27712c428a5139911a1ed289bc2710d9a0ba4888872aa26b223441344658e8a223a22fc45f00d61192899c6850e3d44c6386821b05e944be3db87bd0e8a1d2444788210e52175c274512d8c3e08da895c5eb05e144a630e84f2a24f09d4153512590320d243a687f708e5448e2598512a243150c2b2511f875a139288ec2d3054944661ce86fca203054c1744c7ba1d6209a634d10118f631fc6348c7d222f1ac487ec70921f9444e0888192a1fb187c38f4c6998d22f2c18990fd222531a618c8c6910fa1d34445911498d3445c63490fb8d4e1c52634d11b22321a94634861b21f5446e386821b05ed446638886010c1243ec634511784ea2dcc354871506022aca88ac6cd0e59444e559910d829a44343a6887d0e2a19bc339872d05c64446447910f91021eda886c7b51116442e17186770e5944260a684eca20f09bc17051058e121c7a880cc7f063231fc3609100a20710c428951018e5a222c3a688271566068425f8514a1ff1ae4392c7090c3e1c9287ec2ff156543ee10d90fb05d62acc1808b730d76074c1198321054543ee38682f104ea2acc1808b72a1f3206440d874d0e8a21f444790f78e2243d62e68728a1e7054c27350f18d3a183438950ef866e0e4c3598354a1db054c17250eb911a222a2e1c749112917062e080710b85) (ReplayFast.packedGroup 6 0x216a41ac87310e11e7e439879e8ff721cc3fd47d390e620d23e4c7c90fa521263e4884a902f1f2440b47f58f921fd23eec7c90fb9209641288488f8f20943e3479b904a1e6a3c4c8250f111f3643d87cc8f8321ec3e0400f90f2003a3c5c8790f1519ee434867a90bf219c33d485190ca19ea3acc85f0cf5178642885e080ab1d6402a47578eae01523a8c75100a91d3e3a78054a5eb0d2430586ab0792024411c81c10ab14756312853d23a94bce189815305c60b942ef86770bb24bc6395881b911e220440d84ea8aa714ec2a945578a76155a2aac53b0aa9156629d8558a517012c94552b58e164ad294ac70b252948ce0249232a527151494952c9888a4b2295fc613257d4ace30992b28a0b1c24282520f8e16483a38fc7090e3d487e385921ea4371c2c90d47b7809a1eda8c9c20123254bbe0ff81dea3eb150c8fa5195809e46528ebc21b23ad482e025920aa3971c248e552ed8c66473a8c7c70d231d45fe027917ea2eb00ec8ba5173840a45ca8bbc03b22ed459e09f916683c701340f141e7809a079a1bbc04f06ed0dee027837a86eb013c1ba4373809e0dca1bcc04f06f11cf6385873c8e771c2c39d473f8e161cfa39cc70b0e711d06385874083cb01340f242f98e1a0be204fc039013d0d062a38340820f00ec08341038076040a057c049015d16262a28588a27f00ec89f41198096046208ec04b0239046e025811a815b012405640a9809202a2055c0490155041601d8104822b012c08a4109807604222b3c5430acd15ae2a1856a8b0f15142c345858a8a16122c1c5450b05075601e81d486a700fc1a94351807e0d421abc03f06ad0d5601f835486b300fc1ac42f18e1a0bc2179c70d05e50bd638682f485ef1c3417b45698a8615a22b6c5430ad91c8e38487228e3b1c2438e401d807a00726d6c60f1b59078602681e0a1df00fc877479982a6454c87647538c121a948fd4743863a0562007c743001d096e02a875310d61e6412d529da53a093a975c111160d4ba60548087011217fa973c05501fe1d9c3a852e59f163efc0c08e66a0774114326903aa5c73a7c0c08fb8a5c3076c2c89044867f0ddc2a3833f0d314b6634c80f725b14b7e2fb8221043e1a6496ec46b08da00b296dcfd7211a144484752d98bee17d404791d08fdb101c28e84608e6318b42ba45c38c660ffc39885c30fd9466631a80a5228e466412752d78d6616cc37e52478db218f42a285ab248d4b5602784a6a5a718c43648730a5a315242fb81d5046944661d4843107fd3f7e74382412069159635991190ac93eee36c84a90d061c02383cfdf0a9e3eea382c7050cfa1c1a967c53911e313544784de182c205b46f052cd827604e438052cb89a612aa964c63d258f0ecc21452c589a6129a77dcf1502da384a77cc4f90a71007602d801d03a9387670e8efb07ee3be2961cf7f1e62062c72952c18032006c0ab52bf8c7a111433452bd8c7a113c33452bba1d620c291ec53d0c621b4495d4ddb8622376a43fd23d10fd4aee0ed85749e77076c79d4ddb8c6a376a95cc683091a1c028d9d1b304914ade35286090e254aae2a292aaa56b1b5494a52b3807200fc22a83f2a5630afc3d38882a55f059c68552ad8c7a112c2155107842a441a79dc11106c23cea955c5ab0dae4a4a954c2510491466e7658df302ce3e0a7bbc63d089619a26f4c5ab0c7219926edc7131117466c44547eb90ba1faa3dac7191bd2059c7bb471982c205b46ed42e185c21c643da52a789161a62952c93725470b4c15052a184c608ea94fc5f30cd14a763c987baa283450433d51b589fa14da126c6310da2076c8da824c8f1b22343c6529b83d635626bbc0551aee026294cc03f21814a5e31e844b0cc54a5631d873aa52718e42c252918db2133437e528f84c64a3a6d6c5431b594a3e01c803d047549e6447910f05c136b635985b30ac914162828039007a49e42fd8dad0cc208d241bc85d106d36b62f78daca4eb18b42b9526d90d61d4c02a5267a4ce0152282c5ef0a0a36b613186689b33015493681c49abb20d443988829a0304e4039481190221322478c4d700e5218644088610cf5141693c92751a021a1c33f85050e0219848a48dad1ad61a44343804b009201340278d09198a35746cc84ab048211fc478476790f61d9a1e3c3a9078d4a363cb825a9b6301540498d778eb61d426abc781035114162828d0188ba11646d845058df616fc28285212512012c6808d57056a35da6abc04d1aad14166d884450a0a01340258d7d1a120ad46ae45058e1601cc2698504a51704ec08a528989ae4a1e22e8072a50b0b0444887a790e61e9a941c6ad10c721cc431867a8ec721e43b14811902221ac3c052818d9218b4213835b0e62474c2b9527f90861eea8d6c6cf090246b42b9527d8fde1d6e43d875aa4f7051406a8072a4f317bc93bc2630cc949d634385ef0cfe16f433183a10df949ce06b8072a4e3098c1984db189e236c2282c5051b6d49be3fb8474a4db1e143a85267a4ce1d4a935c44124d32044933c86b0fe11e1e4358786a4cb27bc4f88072a4c70334039415b828e01ca0acc15b00420562930c26904ce01ca92fc4e50d4e49762e88710a4b70b94276c7bf09d949660d08516a4af09f413d91daa4ab09c40a9915322011efe3df87cb1045490638586db0c7e1cea89ac30d2229)) (q (ReplayFast.packedGroup 6 0x88417a54578b161612a2ac3152841514e36386ed0a2a0b240d08a50a8a30c2c13882ff05c5513e18086a90e295136052863704954df60a9827126f9512e3e1876901fd512608e920b01de0bcaa23c75910f951160a89418a88709c4918544180e201b4271543f83b640d29b3c6c726cd4466052863722314e269c48482a87b1a74997543b84da2cf2a1cc11109054df644084e70bba4df288ec6b5223950de2fe8236a86b044436994338966120aa18c1110da6120aa17c3ad014a18dc1ff542da842064c5cf81110a062eb2a15c30b285309c41715427a2a60b8aa12c13b0235508e18a830b15cd50861d680a509d20654a0fc77d10455076a0d8b7b05f62f52a0dc30105fe2cf2a0cd1531079505e51d8a65282b085444054138766141aa08c20303c9503e034806d035d50362f185eb10d5502e33e868523621ceaa04c143035e01a416d540780ce11a2a02c14d05c5500e13a82a4a80304dc08a53ff8ece1d429fec1d327f7186c2b653f980ce138a9fbc31d27b94fd630c8354a7e71a9c99453f1a33a47fa9f7c26f05cd21a61898868a7db086c17853eb84ea1a629f4c7fb106a218c23a82830dd94f9e1c781fd27cb499c21f53e3a3de225439653cd8d824f329f0c88f242e1c429efc6090d4a1c429eec21b231d4f6e0e58232a7b3050c03953b58dae4ed29ebc77302f14f561b88422a1ef43dc28a53d38b4e1bf29e8c6db0c7e1ce29e7c6cb279b1a749e151b7a36e1c429e5c6af10c54f2635393c3a69243e4272888f27854f1e0c18514a447220c1ad9222a3db47b424150f79052209c90b90eb21ed4f1687584e52787175c39453c18b161bf29dfc58b06b6160a9dac5a70b06161c2f191f527694ef62c584b10dd14eee3a38712a77303f418084790e261ffc44353b78dae169c37e86ff09620b5c240835b0b06161c2f193b583be06dc2b353b3866e0dca989d313110d4ec60bf8482a75f1c4c92182e2a647053499153ad8e2221f490a84e4a757029473a53899016217a9b0c69d0d8a4d8425b84e506b620749c48582a7531a7c25b9304a68b13bc9a253a78c7e1b6c1cb83a50b054e76352939ca74b13542d786fca74705fc7ab4fe19fca3f841fb8e56a74306fc9cfc20503bd4e763049324a737221c3885399837e077a9cbc4711e354e561808712a7271a9c99753918c2e1adc38e538fa6c621c29c6c6e92717200c4365389906a162c37453878e22485c40253858b7215929c1c619069e44829c0c861111d4dfe16382a2a6fb47bc42f53478c2e4d1a982c34926094dee04280a8a6f3485c437440d881a433a9bbc0ed26eb04e408a5373889a14da9b8c02906e94dbe0d69148a6db08442e2536b8d3e163c3755369896649169a49244a6cf1a7425f934910de1bb29b2d1e1223d4d8e1d6883f108a4784929880b09d6100c0c58486a6c312dc272935f89024d76403881c8f371e6c3ab535b827e04129acd34d09d14d5e0118154a6ab0214057535381d6041212cc7570f3609629a8c58f2597182c9655305a60a47fa9a7c1d3054546868d090e8a69b4674389534b8342053c99b5349a3c2485c92f53478d6e4482968c6d900da134c38292d10e014d1630e871ca46702149195343810a02aa9a0c4430766108a99fc6d50e714cf62588704a4330de490c533b82b2054c7d6533984de0ba299bc4e71032145299ac551266711cc3ff8838a66313cc38e532f8c1a1c42991c21526454cb62e0858f21d14cae34e93298c1a4c9e8ff9325a33a1c42991c2ff0e26490c1725321819a02b2987c3ad261e139298fc7eb103d4c7630e9104a637190c90d5319897e144a98bc0d7035d4c560c08516a6271d2428953118c86140439c530f903e1fac1ff530d9f6e05fc7b8530b814a3a62984ce57030e38e2983c20f0b8946b613091aca60b11cc981c7fb10394c060148114a5ff03b408a52fd8d424bee25f86e8a5f3053c97bc3ab09d14ba625384a508da0452968c6b30b894b2e1a48550a57312ec37452a1842a0ba2944c20f0b9149d60c28ff0a4ab1b54917c6430e71488e4038480a3e3032c05644258be210928d6c25d00e540f681e85712195468683f86e721c1466619b8376801f003c3a7516b896e1ba21fcc63707f135de0188d76847b18dc11e514d8e1a45328b2c04925d144de2a192d0a21b14f48d6488d88b64a22440c30b24a921ee02691f0820304f4080487980724592439c315233115962a18564849b14f412648718d9e48ba435c70b244521a617f910c90cf0c3489b47ed879a1fb2398c53d0e61219634592b88e3305bc38c485d8a7a49d242dc6152541214e36c92ca822f012c08b483d86124682419c32322d515de29e85768aa314ec2a840ff806603fa2b9c53d0ae5071e01a81c6838b00d40e2434b806e0d2a04bc031012d024e0188092812b00c404a409980620262053c041014d077602281dc839300d40e44365808e0d921b3c04706cd0d8e023836286d3011c1b445758a7a15d23fcc8810ff120be44088328eb322343ac4803911a20f23f9c88d10051e8e44687a28eef22343bb475f90a61d7a3edc8530fe51f6642987da8f9f21ac3e7476990d61da23e5c86b0fb11eae3e587aa8f431f2c3d0477d8f961df23bac7cb0ee9202e417880a8fff20bc3ff47e5905e1f923bdc82f0ef51dce4178772909f2174427484b90ba) (q (ReplayFast.packedGroup 6 0x533632086df06e2160aa65c3a50b95532607e8abea923452c8f78895103e20dc28494910c02187438d923718c2300c63986ab260a0d2425884bf0aa232242c586d90df952468a591ef112a2074a6091050d361ac4a48923718e62df429d94c784da218aa49c31b0e59516e189872f0e5a176433b82e8a85b0bf488351a38b16154a007c00f281a5154007940d2346187c882869b0d62524c9be51a3903a201c3d3800f281a468c28185010c862eb408886d3090612c4a2d86d50d621c04a3f873b058e50ec18382c0a347208c3be881d100e003ca068b9f285a13fca2e8bad02221b4c24383611796490418391a2a85b003ca0688230efa2ee4573831528ba29940d0942ca81b0c74a05940d220953163618862a98703540d754c18d724412a5fc30f042a4402a5ec5d305cd52ee18782151046493c88054b98ba61c4aa5bcabb296b053c27354b386921562a57c1d3054d527613a92df231d4bae1d686370805085e10b92eb17aa0c2c1388153293a322ca3b84e90bbe175c8809111228d51de138830b28ed4bae10b800f295e322c27a8abd029e13e497584e6a9630c64a0fc11109ce507c0c954af863a1cf439f8b2b0d1a17cc321831505f24d549068c20a95b076c91854aba3fa17fa33dc7ab0cf5178605283a9049e1d2c2f0534f8d764d3aa54c7110e8e1cb2a51c2ff02a2509aa43d2df05ed085ea328216a7ab51c45b153d3899a285a975c319104647bc3be8895228e523c31186350c5a110c1d9842916421f2c05092eb0331085ea4e821717ae0c2c1388153284e0bfc55f421789ea52749e98c892922003c34e8abf09f2053c273881f103a47bc4218807110e521c59693d5042e52146224217877e2854508847d042e308ca46c44328430ecc3e553d5965a1a7463f81db247a410c2c7871103ca31cc30086bb23e91f2e32093d4842f0c540a784e7103a1fec40f88430fd6143c1d69421014a18dca17819b033a067c201842f070214dc22084b10fe211cc3e5926d066a085c1b353d3a93a528c9e953b58d664ed29e9cb7d0d522afc0a780fd09ce20748f787fb291a221c23a86d7290e12c49e954a78bb61392a51c2750d6a0b4c15280f9293a2cb435394a3294b139c0a78abea9470b4c40f881d10861fec23a84b11cbe1c1463f858b247952863fc8804a93b003ca4e945d293f05647db549d801e526e18e94998e7a1cfc34691b0a92f1b5439e549580fa00b2a49c6c728f72ca4a0a8bd2a8b72ee425d8bd2a8ab51742735451863a51f439f4c3d814a09321afc5610b89003e61e800f19160d7c8f78895228e18d459554178dae16221afc35f09cd36f6316946316a322448a3400f987a003c27a851b1b7a2d429dbc6b3276d4e56a388b489df318d45904e5f8dae52026dec3190d9a516ca388a511b7a4f3455d4dbda9020b4c36b87051566162c3168a3b28d2451a5a8cc450da62afc0a784e7103a47bc443948702221b4c0a784e7103a201c241881f10862d4425b8c8896a3520416986d70e0a31fc2c5923d1659285e36c94808b2b1aa49ca400f89ea13f461e800f19163084a4483ad111e4784274835f829e2af2007c4f509fa30f4007945d06be308c5438b9f05fe454c979435fa8ba0eb4274882323de493c44a9489157e51445eb400f89ea13f461e851f0a3a146c00742178b2a48f2007d47b103a47bc443889516a2524410b9489001e521a10bd4911846076618c872c801f51ec40e91ef110e22545a8881f0f265224644869d001e463c1968b2d04260944a0b400fa8f647bc44a9489157e053c50a8a11142e284c1d6827510461df440f88430fd61e4c40e8307165a029431b9455285e100c0cc819d033e0e041ad810b021e076436f8c7f03b60d7c91e9463049e16541398217001d0766386850f09561a0c77c846d25be0efc17b844126aa055c3f8802300fe49b40f481d903be36f40b88e5ea9231b343638c8896a31b64a4093d3290e451ca4485d516a209b43548862a90f2afc5be826d0d520c04a438862a91f451ca44863515fd52365be8c7f291709b43549462a91318cc8a353d38cde1b343688abf16fa31fc18087130c1231cc35993d2987b13d428d84ff0a0230f46218c2102221b4c1d684e5103a1e9c403848706b60d8463e86db248218fc2c48307063a075c5ea8271058951fe36a9480a87709c4a1d5417862a513261ed417187a51fa8d1cb9f175a468c573547fa8fe1a9ca3d881d100e4df45e98bad290b0444a41c4b7090551fe36986c7188130f618e924128f64f7461e54178daa5204a0b541b8c1a4d32a0bd47b104647bc927888728fe5174a0b941b187a49041839483290a09b4354885f290f173c3895485967a511456954838cee1b4c1718baca9031ad41698700a8ff0c74920873b187a51f62f9918ea8f7139427383ad029e2a1a61ecc3d103a47bc403888728f609b4354886328c6173c9ca8ab2a8f730f45a88b5916e651e60888361090d30f636886d3187951de41191ef249e225488085d9228d51d60a994739102139c2ec8820a8e31b3413686af28db51aca3684e4a8df074c2b3546d8bae176c9c09146a8d71b3440e91ef10c622542ea9146a8d3474c91e54678da2076c91e924ba4960afaa32c6cd2791518e29e86d110c5518613a82f2a8bf0c2c5eb545d82a6053c532545b829e5166416872c8443) (ReplayFast.packedGroup 6 0x5334ae984af0b124a2c10295e3804e077aae8d1b72ba15786a068a3eabbf0c7492055dd86b610bc21155db8272046aaecc80310f9575e442884b0c9d575618e9496aba70dc436f84a49aaf49b46ab52fb8c3608da8dbd2fb146a1c8451f86050c4e1c8451f959d0d9a46daacfc5970dd14bee36686270e52224c44788951096485c3a49575147e4bec51e86b1220a452c300861d146e28bc21d85130c9e12c42c5858d0dfa1b5c51c52fb8c4e1ca444792172aea28fca068a410d82189c3948891106a4bec2cb959ea5f71b043908a352b3a4beaae8d40d148145ee2a2917aa72f42fc9cb90e0ab9f190cae6c31d0e75572e44888350dd155feabf8552ab871c8451f55b98eba024a3cbc0bd04ae024c3ad8796aa1b55fc374514d84f203ac1534721a1fa1ac451e86b914561adc51b91cb145e0d24ae18a2d0e42570c51690fd0d6e28dc8e58a2f0692182c3588a3d2b7214ec35c8a2b0d0a567438d914d0ab256a4418514d914207048a647218e461c8430883071476165ca068a4105925432ae1d5c921fa1ae4515826f0d6e28dc8e58a2f0692182c3588a3d2b7214ecace871b07561d6441885510b2e570c51d55c98c3e1c8aae3c6eb2b8b20d442c55c38b16567429d860b0692163c4288a390fc618e4ae0c3c5085e198aadfc5a52b7b18e433155bb8c76486aadcc6c314721b143608a33148256de27f93d0ab6b53ec39555b38a024f42ad8c50124a956be41b881eab5b1f9441c428385061d62ad5c39f06b156a61368758ab4b1fac1fd559dab4a5672ad3c15302223ca2ad2c61f0d364412ad1c6730cde1a6c3d388070582120c16384b10e0156861b0910cab3f452c51b559d8d4e28faacdc61d298156662c582510ca1565e119823904c2027aacac4432451564e10585c4ab230c64889537f9126224441b88350aa61bac0e0937eab1f1a34151558d8c0a1c5aabdd57b1125562e13a9127054604fc081558983a6186c1195587905e215aa88d511112156162cb85532afe1baaac1c5970aa1560634e86a915a955fe417886eaafb08ec11b81cb043a00b2abdc84b0ca155e60a5911aaaef4aec2a955758c0a559aab9c6050e2155c635482fd0e2555be63d8728aadb1814ab5c6a90e2155a631083e8a8df186ca37549d8e1a5272ab3c6a70e2155966348c56aac748f40ed87ab908e1eac16253998b624e642c4555faabe4a2aab0c5bf251e01caaafc0ef01e253faaaec0d70a5a06baa7fc6f50de61a62089c0270042044ca7f555b81d65542a6ec37706e6460ca6e55598232555e07880ef0d31555603e80c701510fce2f185f107d90fae1f985e907d50f9e1f383d30bfd002e005834aaaa709ec10f82f6aaa304f408141dd8ae20772aa7c61b0acd553609c820305b545e61aa83510c3245e29abc02726ad10ae30785c6884b1094215554b8c7e1d02aa4c51121c1551e03684e0a1c70364234503da07a438aaa2c3dd08d1550e0698466aa830f3c234553f87320de2963c643258d54f62f185f107dd54ee076928aa38b18148e25539870a49b21efc5e90bfa08ca1e7c3cf07be17faa9bc1f5006a010c0928754aa6b007c039553387b2034c012809eaa63210c428552f8ac20d52a96c0f30d3154ae0dd81d4853f082c01380eb053e54a62af81d4aa4f15842e5400781fe001c049552581ce040aa91c6fb05b554862668118aa3f102c2508372aa3b01fc04f551b8116055aa8cc3372332169c1aa40a780ee029aa8bc07d018e02aa93cd2790e55545604080d3013d544e10381d4a38b471438851fda3fa53728dec03f2379336e019803719b5544641a86eaaa1f1b1425d8480aa1b1a7c36086eb10ea21b441b90eb0aa21734395550b8eb221b2a84cd5d0aa1541e05b80b51f85541606180b91c95540e1c68da0aa031e243ab54ffa5ba12a29dcc6a9277153f63468697095146661c99198a9f720d444854f983660712a7bc30f042a453c8ab82e4a9eb1b34a5454f38e5e31ec28b54f18b161c12439c1db10e553be38682750d6a0bdc2fb8698a9db050408454eb828a136c03581aea9d343f410d94e78d0a0bdaa72c3f7090d538e13e82f6a9c304dc08d54df819202b2a6ec6410bfd536e03f8156a9b344a488254d78c6a1caa727c18b1c9d53563cf8290a9a703f4148543384da518a9cac4b3272a50caa68c69d0e29533e17982f50d1a17cc39d54a58c1652caa48c75f0ed5523e1d583c8a8bb03f423c545b8d821cb2a2ac895246d514e07a846f004a055a9eac60d0e2d4f060768118a72b14543f98826a35709b41604c6f973e10c45c74c358be60be25a4c21521d929de25893c0842f1b04a54400f801e085c53b93d50a3e13bca2a881f103a1f8c3fd8c3523de2254411924f103a1fec40f87e302b251748a5945b14ca2e3c5e183ab169130d60ac8c03157e0eac8a58c7316931aac305834908f20f2404881730f6929de9ea84ef14ee452c40e87fb28a6523c30f94c1220a1a6c358939529222d2407e847908ea0d2461a84b718dd2d6631a91aa96932d645a48b6d27522de2a48d47114a1523e8a5945323de225427e948ea8a720743fd881f106e31cc6018abf0d56182c1a484790ab203e407e81c116fa1ae489353d5a9224f5253bc4e709ca053c1d58a76a7ab5294279861d298244149ea869b0d6252dc91b8891112a20d43a484bf28a5)))) (q (q (ReplayFast.packedGroup 6 0x58ae2a185452c55598609e8108acbf0b8c0bb965d8ee61ef2b23c0e7020d58aeb1596472cb716442cb8aa8acb316345bc56578a8615246c95655989e31342cb8c56989f163c2c88c4eaca744e43ce56518042027a695c54f1a5533d6023804319e9593e060825aac9b1a2434985450a8e12ac254840b06e9592e6dc8dab0dce35eab24c3a50b8d591e2a185451566163c55556458bbe13aab21c5430a92590610581d4ac7f4c0c23a53358c160d2499a563d9b1a11c46d5563b8822545a132c2650cd158e62a1854706a944de02f806901a6036489b56378a8a151c2478376ac6b22844518072ac6736ac6d185111a6d58c61ea839b06a558be12f82110cc958b615a8cecac3b00ecb0e562b8a861514b14caad1576163455a5627827e0422b12c5430a8a017402d85c4ac47329c0b68ce4aa8b034caa256218f36095ab0fc0d308c1364e10481d499ff364c6d3847f19fd5876073807f23a1586e2a185452c3301bc03685c4ac2f0eb4274546f874619848b9c0d908cd26ae31386c10e55249e35d946e8ac7010c2b18e388df3186c8904581866e0d522b1c0471d22585c2b1806f0235158e37c8e95008e3a440228e6722e63a7c08e85810052039471289ab0ac61aec1aa89268ac716040228e672a9a39d4373893308e20a347458e5d0ac60d524d5c0471d2243bc493c4711d151be60238e91008a399c8b98e9f0b0204ec1cb811909be039435a90ef0df21acc7128e8b1cea0aa472e828d0a9e249a2c0c0451cce011c7488cc5198626ac09d8497072e046401495570b020dda4d5c9ab008e3a44b0bc4a11d3958563bf89e78ece03fa4d5c0451cce011c74889ab0b02330c6629557023926ae74a80451cce011c74891991d1658548ae91731cba15ac74f854f135612dc4f35615a2e6585409c8704ac2b04648b980270e0a584e10181e2ac23039409a8118ac1f15fc2c086fcac1b0754154820b0b09087e13d821f05e1582e2c4939f0b0558262b6820b2241581e3108238ac0705048bb55838d3e560ab00c6d52b9957f606b80d90659574606880d907d955be25f86c12ade14528dbc0c926f516b632f865b0bfd15968db8a3b0aca57fc52085ad14661b2cb0185ad146646dc51d940d0e3e29048a586b10d7257443658a37147a28ac18395fd0e5957fe18e920eabf314dc0d581ad262616f4af5c66b064e1c12989d14900e616fc38252df89f214d28dfc115094d28be1d984450f9516b6af58a410b5a519451f45ad8aca46dc51d85ad2b7629022d6d1b7147618442d691bf147916b636086e10e4246dc51d8565145e48d43948a390c6628c4a6685ad0e3e0dc436f86832ba612bc09d84e2945f28bc51592df0d6e57f451b52dfa36e1c7c51d4a2fa36e578451d4565a36e28ecafc8a410aca28bc51e92df26261c7c51f5313abf2290451793cd14794b7e36086b92c0528be3868a2f1466159413a86b51146228436c92df0d6a09d450b82d305ee134ca9282a48acb28ac5178a33236e28ec45088a32bfe28f42b29313146d46fe35891bea62757fc51e91b714761854b008a39262655dab00d5ff147a445c51f821b2bf229048db8a3b246a224c41b93132c0155de31c85ab0cc54c4e8db8a3b0c2a086cafc8a4126261a1435882f1147e0c1c3049577147258161318de8aaef56748fd5313885e46dc51d8615043628bc51986d92bf22904ace90fd147e182498986fd0b1616ac3308a39046648d40e09576a62712c42668a352626559a2b2c6d90c1e1acc2d992d70ace1bfc2b284d3041201cc131821b046e034c33555ffabf2290436095ff2c074f2451f56018c2a567430482630466468e33581c1234557feafc8a410d8246dc51d959d0e4228d438f914b0d0a28dc29d84bf2bfa1cb439483070bae0bcc0a584e927d22072afec721146a12fc29d86c12b3a4fa444855fb897e4912afcca2f146657ae36e91b71476579e31d95ccabc31844a60541ba83647faae8d1b714761844899c21b226519b6930866b8cda178c335538f8c26115433148718a7a21c2517d1b7147657443908a3f2b3a4ca4517861308aa4e3c52093c38d964f0a9c7d1b7147618ec280831d0cc628c494a92410b161afc51c862f271d574623e91b714761424ae7c31d252a4eb634693eca36f46dc520959d275a28c4af094ef8c0a47a29d6d3ad0d1646dcae78a409033206498c53adab3a574451f860529de4eb29c7c53d0a0228c41b0938ea9df574451f94ef147a1814af38a33236e2904ace83ad1462190caf586db1472164418e95f5146a57de280873eabeb1b1425d95f38e2257c69bc86e8abd746dc52083ad1462190cae88a3f29de28f4af38a330d8a1814ace95eb146a12ec3888883100e20d4a8786e906b6162c2c88583147157ae1d68a310c860eac51783a72b3a1404221842306b604449c38486a9df574451f86052bce28cc8db8a412bd6176c36a959d0e2221f490a84e7029653bc51595ef84da1b4c3ac55eba36e290436a95cd2bce28cc8db8a412b3a17cc2f686430c7e28c451c853d0d9e57ac13595ed90c6207488f55eb8daa5674386869905ee1ad40a58a2b09d650cc40e55e7a36e2904ace95e709fe140c51a8a312bc24c5621b83ad0c521814388888510fa221c3f592150e920ffc98a84e8abd31b7439e55e7a36e290436e873d236e0c7452055e586e2) (q (ReplayFast.packedGroup 6 0x50b2bc5c58d24795e26137978785f65012bc2c2c90d8e1baa2f0c6370bc15b1e29e96c6aa83034caa055618b7a55828fec54523f9521e3869486a50314f494053e18c0a4f82bbac6052ee95e0e34293ecaa6b00fca9a568b8bca5a2a001c04700054e663469398867f013c19f56cf8e1a5b3a089c0610225558e3689562a90b1b4ca4253058d564c12968c06f25a15dde31f9776af03189c3975273809649cab94c20d2e51025e05e8096ac5f1854b17555d827a55720eec1f103b954661cf9518a74b1b5c9d2536b8d864daabbfc39d09bd5c061059700aefb1044990575584165d52ba1c3a32e8554a61059528ada70514b6956c384125b0ab5fc5212d7d549e1059526aa470844a9156f9840a5be2230c52d08c153e60f594f8a26f179489b55838c06560ab4fc5e52d3d21c63178870aef703bc94555bf8c1e56faa8fc3952a3d029e05980a6aa0f02e4a835505818a5412398c6c90e612176364885c945b15945165779827a54922b1c0410ac516061c98580aa970e74b1c53fd8db6552a9d9c6bb27f9179e1c993b28a0b179c282519587264652bbbc6db2c1539ce0c28e72a7c34f84397574184f25d02bbad3bb0e5d5dce92788890e295dc636a921e8b6b16d49c1576fa3de13a2435c31d10d55db63df82e6aed7119439557698b9a174c93c5767874a138a0adc20d02b55d961d186612ec7083c2e5576190c21e9415f429d827e0a72bafc3a109bd5d761ca840b06f15c061cf9700853b0a74b64575b8086049c93641c783e2153c0d9c1b3038d5d663598566aeaf03342089342aeab15840ea553588aa1174a9a8350aea704cc936575181964deaba7c5f30bfa10b2ba6c75b2e355d2e06983dd2a395d2600f8354ae8f178c2f98232a28b083c8a2408b811a022c2ff574581ae11a2ba1c66125115c36069970cae8309dc01652ef836e4bbab9fc63d0766184c2ff573daca60a42b9dc60d07560f12939c13724e55ce636e9294a7d71c349f557378c264b24b9ac0cb22c95cce1d483c4ae631ac49a2572f8b2a09b4a23572d8d061a2c3804865894e1b6443284a4ae570e541ba5729841208c2ac8c6430c7e2bf2426c53d0c4a213244bc8972b215c9e13a911c912f1df444b9146a7eb4fd41f75725910a20dc2ac5721ae420652b91c0c926855c863bd8894ae3f10dc0528e92811f0874047571d89420462409c7551026132219cc3512dd20ce4211408386e6020c1bb552d81ea54b2b8dc07701660252b8cc2270bfd5c5e00681c6ae2b0f3c04f5713872e01ca627cc4f2ac95b3606496ccae23011c6ab570f8fba0152b86c3d9013d5c2e28f8159063a1422b42c0d32d095c2620880cd01555c1e3ae8095077e0d423d9c7b305995c16294814509c508ee1d29702846308c42f5823aae07051420957018ac2171ab7fc56f03c55bf60b696fb8352001c3bf5615ac2a06a2a91c1472a455be62bf81e2adef0e7c1aa56f587320ddab79c6f903a95bc606796ef87c6027ab76c1470df60e9426f4811902206a2b75c0cf013d279e4f387d6add30cdc1c98350adcf0e7426d56e580f20252b71c6dd0a065ae2b70c38106c55b7e1088072adbb17a421656db8b66183c33256d980fa031c04f56d7841645bab6ac6430e7d5b4e1d0852d09c15b4603f8878ad5f039cb575539808e54e2b67c6b504ea461ab66c013003601cab65c011003201cab62d6c502055b260758102852f0a6c14b8698800f1d6c00344618742035c230435386720d4ab63c861107e15e2b62d18d01d55b0e14b81d4ad8308442e340838c821612040c081010617fab5dc4932d755afe1d0813b0926136aa97c39f2a5d5af65308a4d05fa2aba132c61504c95aee09d93c0882700e406780728813102420985fead73190c3a056b78d3a1c4a98dc5032635107e3079296882f105c20f85fead6b01b4037857f0b91549e1cf9526ad67147c0d756b18276124c08c56af8282040a89ec06b22791f6620e934280071f643aa800306c55ab61c9841d2765451606c91449b8b00dc1c48754853b0a74b1347198e3237140b28dcaace31ae435b81d4993f187cb384c95993e05c40b28c94ad5707541194d0388fe340ab54c5532d4f20bc41f51d1810a4742b52cd170a22344ab4fc5f72d3d5a8e2888d749a7b335c69e8d6d051e3352b50c0b519755a7e11c9691046d02661e180bf01314a6e145812b01fd35162a1854516d62dbc2c88b6c9a7734ec94d8d44ad3b04c40948ce0ad3701f40544c9f9a1e058c64f56999ada05c464e5697807a00e411c568b8bee1a542a185490d0208dc119961d2d155a563aa86e70f620b32b49c07901255a462a185492a255a3e0a084e2ad1b031405b8cbaad170a940ea5689826a03940815659acb22dd266bd68919ae0a24666568985160a3469f5687819a01f4b42c3dd013d34ee0fb81f11a755a0e0d98d98ad035a040b7816519915a0666b81611a1d59fe05d80c3194559f693687510eba001e3b38006acf70f8c1ab4cd9806600dc66c5679acd6327c0b68cd6acd705bcb3556778032015c04f5675846659ce14c9656ace31a04882566f9b4214446d4566da302078ab35c1711921359eae286509a9335246b381ed1ab135260fd81f11a9158de1cb96369b4f367c2888da6acd333842888cdeaccf051c1cb84e2accb19849b64cc799ba11fc66356639b72) (ReplayFast.packedGroup 6 0x185411b525da3c2485c92e84eaa9af0c44a6b57f186025fc2626c59718991b9613786a1103a208c8f787fb0f3e493c23a829105ce1b942ee885ea4931c44c698605177130ae441887d242a30ac31f93bf2492139a615c883100e22144218c2ab1a71c4438a860505fe2a82c68c2ff0e294efe36284b7100e20d424093bf22d55dce17e9772b19f467427354838c06213a924c153174d30b689c9248985730b4c27980b185530b662b8c2d0d86520ac66c30f2f1946a68d4984096930c3c5a44bf797ee30542198c5eb197224488a58c9a11e4264373906eb18f1b7434c58c5807a00ec15358c386e21b7c320960ab1830dc4b05472da3821cb2c5fc68d0e8162f636f9486b0331f8c41b853b0c16606497a52bb93564aecc1858bb8b4a5332ae0c60b06920eac31d861123fe207c41b87e32b824b2ac5cd5ab06b20e6c33155c18b165702c5bc53b2281608e1a49822b16b3c6486f98b388e242f2c58c86320e34784a534efda0e2589c77e58af9fce3d9c0bf8facb15b4f7c54e58ab88ca447ac54d1f93042223ac53c14f1059629627a90a6aee75dcc88358a3a11e42242388ef6b1432ef49e68bbeb13f0e64253589d8952129c2358374ae6f5cdc95f589b9d2a06147b35899a0fa589c78c58979fda3c640b68e14b12b531c5b35893a98e2ce2b29d6532f1153de0a694f6b123447c5cc5873888a61cac47c3cf046d623630984453009622eb718b989fb33a0c7a981851fb16226222988787660fb2c42c39b06b12fce38893df0c1a2fcac41cbbd27be2ed2c00c08b3001206621b8819223d6206c0883f0ab531b1cad4587f8c7e160ac3ec6b70c2e15b2c3dc4bf266561e601f803d0ad961de36e84a4a6671a841a49333306161d60649164ad8f0d84b6354c58a7a5312c33d86708e51b8e3fd86a70a764b2c1a488630dc611cac39c3b30c7a184c21192c90b020fb404d809d0151608e43e921525ee220c3fd88850fc6608ca47514384e21a9c8a158718d4e515ac37c06f08c561b62a7834aaa43135ca9054e582221b4ca7281989ebf16347af586b86925ccac34c0fd1275619e2c5986586864482c31c14b2c2d618636b8582b0bf04ac23a585d83163a5ac2dc637109d450e3699142b0b30544b0b585782c211d2c2ac04d009e1622c29d84d11ed61464938bc2b02b1b1c13698148497060427285df049549f693e843cb09f18942c886c30ae9613630d8568b097037c07f4b3b9782249c59d5849806600dc23c58478fe21f3c1a558458b221b0c375584395ba2b7ca668ae4b083054cb0b54578a7a515ac1fc0eb020d60f621997328c930d24355853b0756181c41b87e3109e4b2c32483c4b07703e423a55adab5a523ac1cc4730ffe217ac1bc7bf05c960d690a92f6a2d71a848b557db8d425f6ac10c6a1304160ce2ef82e6b0630d24ac1582f80fe0572c16c77502ed45ae362916ab05701bc03685caaedb5db497b5829b02e609e3dc84eb304b176c431582382ce11e2a2bc6cf10c5359e30185971ace5e92124c7931096092432881d728ad608629e86c310c1607e31582150c0e4bdcbff86750cf2605ac0ec63f0db61612c0dc4b708e96066109884eb02f20744118863249e177417458158d42218a9b1c36126c621c2bffc3ab2ffd604e28096b8b02317a42fe8238b01f00f401c8230a4b7054c1d5925ab01b075c2c25803804a600ac04c33b3011602e3629482b0130e7c1a85807888660161d983eeb00700a40af5801aa5a057aa57c6bb295d531e36394c6afff46a497b4fcb896e312a7a7d44d2c2e47843c74f479e9e061473e4e739f9639cc7a357fd827e5492bfdc21b04ea0bdabe5c1db2f955fe62c8824cafef321c638858f18f90f962cb8c8087a30f441f285feafeb14f43ac57f38a7a1b440ed9760afd71aac1a497eb25ed5fc607e8ef2afdf20dc3f192f4ab0b180cac257ed8102027a3d1c2c10f4621b2acbd59700fe08e2ac3d5870ca15faead78558afd3178c2f883e8afcf0e741aa57e58d56180c2cb834907561544ad784eaafc71b5c2c251d9804a4762bf0c0550fea10f2befc6b30b4e4ed4beec5670ad60e4c19b861906a15f6e36284b70dd95f660a0810486df013c1b7802cafaf09b443050dd896e4372beac58d19095f4e2c88c6cafa3582c2f88340a99353245be57cfa3164a2c25757cd86a25826b0485c922415f2e36186250b2215d49c586eaa0c318bc1b093630af1415e8308ee108e2415a8ddd1bb239d5f2635c90fcaf8f098cbe2c6150cd11ea610a827103b60afc12487930f51563e33e958ea7b708649ed57c3a6aa02bc04382f6af83576c08d813505495efe0e097bd8c121a942a957bb805a013cbbb515b88ae456abdcc6152f6f086c11957b5af46554abd9d511135546ce0ed91b32f155ec630892950cfa4412bd7c2110b9555ee31386031356165cabd57ad8daa1cea925c1db24965eae2c7923caf53054c39785d90bae496abd3c747246d5e9635685972f095c8631a80a52e421caaa89c6212c0e544c11b57a38046009c0ab57a187564d62bcfc7230e4a5e762f1867d0e755e6e87e867d0c3e18ec90f82630a3a19a2bccc635042a5e5e4279795903e13aaae3d5c70ca144ce30f9132af27165cbc856a98c061634b54978aaf230c5cbc294fb13554eee9dd872aa50f116c943578f85121c4abc6d5712486))) (q (ReplayFast.packedGroup 6 0x253636386a1129a314c5de8b130a76053413891411079253635096a710de0aac18390a1110a20dc4a6814d3219253636386a1129a25445da8ae11772165cac1862b2eea471437497bd068e09cc1298255098a3662bb4c2ab060e18e431e8c5b182e5eac2c780a5107e093441782512f7a0704bdc56a7a21e485c8508bbd1626053441e50a1b1a2620a77ec14d275d2d86b53861f2d4e452c85096a72ed23bf41558307314a2d82bb4d6a72ed25ed438f98e7298213cc10d826329d2544c119974b2a5219aac52c6c704da2b3cc4ac635185d2d865b096a72ed23bf407e82c905561b1c18386a1312a22443cf87a705260b040e0821b23ae08e419083252aaa3f340c28e74a1435304b534efd8d8e0aac18386a11542428454e89ab04d609b430185971dfa292abb4d6a70c3e5304bb458a183a64ecc1f18230b12b1b1cc50582984e22b3c0a89828aed31b1c350937d2ed1594e16482fb01fa594c148576994be2ce4136814f28d55a9e36398a52792053c55253bbaed24eec2ec82e0a6a32fe458a834926a2316cc4a93a918614d46bd596a726a1625631c86df312a582c28596e92175626631e9736b12b1b7cc6053ab85924eaa615c01b18555b8636396e0b12303bc08e58658c2a19922d2c6390b49606e57086a10c0a1c44442888310fa210c90a990331222edc32186db26364efc5d3580d95c21b1cc068ba7096e50e49a48804b01b18ec98d8b992f9b18dc052930f2f4b10bcbe347a38f465f6aa86c6a106925432bc1d485100e632abbac6a131615d86313977499c718fc36d980c985f053c416872897e7053cc6749d58d42606a155c2ab13aa503436386a127da44c49ee826b02962fcc5b3990709ea2a9407e8ce324de6254617881d2dc6585c60a51fd8a7a076c18a976097e70aac4ea940d09ea4fb4346929504fa1a149ee913104361b848ec815700fe02345f985e30c8618fc11b823904ba0984a9591fd2f9a01bc90882db065547f62f191fc97e70aac9f6913102961a543ca91c30d42633c5f951fdaa7a0fc41cd84669857016408249d585561c3435086e13132087cc7d89d313aa63a45b482c90c3e086c9f6913118565e0c13e814b18c22a9c58a97cb18b647f460b80fd04da1b1c35098ef2c2e21bc40e97852f4a1fec2c58c5530ca11e2ac5c275054e039cac558fbb1320aac3708c2b27da09ac898814b0d8e1a84c8298fd0d4263eac82cb0f292663ee44798efa3c213ac2ed8860b1d30aacc829899855662649ee970eb16314eca2393dea9a70b24136830129a5626627a98b1214e63a4c4c8f1905665a247b658e9a79a2d9c07e8aa4a8d751ac27358b1a7ba0aaac52c31928b16286a4989ab161d5ce60a181aeae1f1a846338aa716d20b24136944f01fa0c04a6ad4d511050aae36382ab2dc31a849be562f82a2139a2eac2710ba93bf635c937e96c75c3cb704b6196c63bf45b050a195422a7477ed8e9135530ae30894c104c60cb4194814305b61bbe10497472c5d0ae60ed87b90f4e0afa155c2ab0d421b1c15c9241176e1bbc5dc859118562e9c77e853d0d8e1a84a428809100a210c43082b7309d3bf635082ab0d8e0ae49208bb70dde2ee42c88c2b174e12dc37084d90e4e42842e08617298263ec52f82c901fa3bf2615d241176e14f439386dd0e762b842f1923d298220fcbeb98fa8ddf0aacbd882b9977e0c645df82b9177226ac44791e1296a297a15ccbbf0d8e0aac30894c1167209b415c8bb70c5a6084c7742b985561844a608b3904da1b1c350826328d647fc5c486390b4a4afc5da8b990a764e04a4442abb14a0c2cc5286a10d8e6284615863b31625ce415c82ab174e602c25b88050fe64784436911f23fe1bbc5cc8b890b1648962229224985762843638c2b321149fe41e927f24796436138924910fa44e4171883d05fe28d28a1c2ff2285169630785a4b217189c9f045e1842a076c2f058b18d8e49045db9821100a6424b9c9485174d59160a89135ac8a0ba22ead135316222442ea8862b2131a845de8bb90c0a622e38894a7910621f44319215294d54362cb950d2b0530ae3508271177a2ee43028711110621f441a921518565f6cc458ba698571a841388bb90c0a1c4443e9215110a210c15682af309e2edc36d8c2b3117447cc455907ac8e041c13e82f2b20b463c2f594c0a6bb04440a7848326ba139ac55c63331561caa9a8c6a126a1640e0ed984eb20309c40a9990109d6177c2ed914122016406185827102a6605ac7fc5910ae563f63609220b1f72ce4a068b68a39f139c23291ceb1f3189c8e758f784c64afac58c729112262c444758f58a8a17046dc58f39dee591c7ce58f180fe5baab2ed65d02f563be447872aa4f30c4431a821524f149be35084b70eb249ba140c5970c061b043508893112263a441b88350aa60a0437558ed912a524ac75c63523b94c0e23a930309c963a629d86c10d424e02a59c60b29664b2c0e0858b2e8e1992c73c6110e45443625b910cb1cb054cc14d829297d638e40f825131bb1fac334842f285d16962d28664a1db054c87687bd249e47bc44498dcb0b70eb4c2d58e18e761cf43218506b1bf098c19658dd8e26174427546e581fa1a84137815105f61b9427585df0bb6450417358db8be608dac6cc8830ff611d2c6bc34d068163563198728a77b53349de95d2b1a7) (q (ReplayFast.packedGroup 6 0x3edc7d9851d0a02146c2778fa9173a3eb45c684b708662f345e586d50c2218eccb392d731723e92572cae509fe655a572cbb715ca0c549c24b3ba696298a397cbc10e1e13d4cb78bc1176e1cbc5e890f7179a5e9c59d5369a1d648da397d96f1fda1cbc5e08bb726364da45d550f78d4e12fc36090f6b2df2f04cb78bb6b2f3190c2114bc1978265e45e84bc1b2a22eac9f98b8d0d4e4d24402886f32f62e748f486010c0a18245e58bc108aa18ec331858b0b6645ac5e6597b8a024954a428bccb2a34fcc5c686a732f22f4498d98fb173a2f2cca891e8b2f34d24447920715c965de2119975872e0ddacb7c1a114c54c9e13198d28cdf18343379326a8b31aa498a5385a8b2298a928c60f0b665b6c96b93850cc6494437f54598342053c27388230efa06540c980a5022265ba9cdc503245d1cbe5ce8ae5014a537c74c45cd905a139ca2c872f23de19bc2e6939ab2e704447b6597182b23ecab6fc3a32dbd65be5d5931b173965b60ac9954929b05644a6596b875646eacb4d21523fd659e1a183491b5a2f02cb2c5b332c7098c335487f886e1814289887f0e2165863608728b2bf0d24784563fa23e03f4b1f4b3baace4f7c3028bc1179616cc59d944f14c5657613686af10c1656e27a83e8b2b31cbc9a4888eb2af05645319955829e3edaca9c36b08496546301860517822f3c35b9344b29f18443098b92ad0707acb41594d8236045436c9556b2971ac438e5949a0c63b8c2389058b28f04f48bb594584fa0be2ca1d2cb069256b243bc4b710de21dc8f087f90e92139c4ea81610a2965060108067020964fe31491c4b27b5ef46ae93deb1eb184cc9551118756213a377c3132221097e12f86eeb1a3150cc7a58898d4e6342c36c38b30d9044e02c8112aed31b2cbb454a58d565292b61c61331114b2e35592ca837706ecb61537f8d3e4dfa9f4c6a327d1160e2c5858f0b063212c9dc58b0b1e160c63f59398c261992c9bc58f18e55cce30597329df73bec7f442b984e20ae45a4593589fe486ac0bc3310cd20b3cc0b59338cfa487ac98c73d0e7e19f42f19104b0ff1b6cc3f592f88aa0fbc1f5953d076a5bdc9c7592d834205348abc83d22ae453ac95c4550cd1177640e882310c6493c2ee82e6b2531114211592782223d5abeed2ef2fb9649622a99238c765f1ac90c2070661647e35c934496db16442c78b6c85d30c2c174591d84e20c2c0bf82e8b21364249ef46178c2e61e2ac4c2632766074cac4974710b60874b8697c6ae670d24b99591b910a1f8cb9959098b1e64229fcc06b27f15cce2189732b233180cc8bc5972b3e5714c8a540584e20c2ca0259158c5210dc3275913885e4c62c88c30915b1643e88f8c22b21b185ca60512b897e220c44388350e924bf48958512b2134de497e5905a7be5764bd5538b8d8e1644c81938b25f94d1e1a1858b268d1f263e4876f01fd619ec3392fcaa1714eca85959eb1f713fcadd57838dbe5e0ac74c21903bd44d688791e12269632e31e8426b183162c97e54ab8c7a52aaaccc9272b325622c5bc69d3215629631c97c6b1271154be3588f84c6620e30a8f76af0b17c41f852f18d465e12897d12f25e1175636386a10ba960e627998e6b053068421d8516ab3f1a7cacf5827a3821caac0dc6352ed54bc617485d90bbe4bc2c0bc2d1250d206e40d9768af5313f429755158c2a098c118974704665454be352f38976144a888d2f322225ea2c06c6111eed5efec0b84eaaf070dc425757758c7a4892bb4c6330e554eee138830d27755cf6b2981470a655cbe2f485f10cc95c3e17d8ad6ad4f01a403382daaca714ccbaf8534ab07088c11585fea9a705ac6f9548d863e0ca29a8d19106614bee22a866aa4df14f4a98923ca493115429a51ab8a760d24c1c4c5586325e0a2a0c4fd291909ce2a082730eb11e8e36382c904da1e8a618c21b25f5305e36f84a897f302949754b61859246aa4a8c6c7096e4d72155c6a10a76218a148c6c705560c1c3508b6105220c745538b1512a25ed48a5912918aa2da429d82c904da03f493794c7249630c440e8c5b223e630c60b495192a22d841558291063a13d4553814f17f21aec7d981d32b152fe65b082ab05220c74b87495196c20aac148831d18ce13d4553814f162a1a8462a895118c22fe47d993df0b2e18ac1768885238a20dc5d3c2512f7e08ca4a8c2ab05220c745b08aa70d42319c62a86090d8e14ecb978b692f6a13d458a86e12ed24d4430982632f725f1c4a88665039e0e8c2a285c692a3184c386821b04c6623cbe342918522452cb7086a105560c1c3638b6124922ef4ac1981b17710a4615586a1060e1b1c5b092490522534c8948951176a594c59c853b263609b407e926f174d254613886c705560c1c350895130520b2407e82fb2e7a441ab29c6a10d8e534c1488bb5173214ec0a79617103a624c894c6b9298244a439254d394be2a7451a8271316e52fa4a6c14f1f650a4635082ab060e1b1ca69965305221a8415583070d8e534c4a69653adc2560e35082ab060e1b1c5b09249301a2ef2148c6e505222ef2a69d90114bd49265df8aa704e20544c0b98272c89450607c82a0a1431a84a694bf998ce31849ef8885106e60c43108bf898a70854170495185560c1c3508ae1159e09c4b29429181fa09b416486a106020a443cf88832491) (ReplayFast.packedGroup 6 0x420c602576b875a5fec0a5976ab31719dca4959898b8e19aacc3c34908f1661630a97470cd14e0635c86b5165e002c34d920704e21b3429d9380b30712cc23957ffaffe3012bb5c4eb0d9a5daacc0c6b90d6a660459755ad869256b4a5259818d6a1ae4366821517b25fec0a593dd060e2f0430a85df0bb2084c00586810cfe13acc55881f30323094b9f8c0490bb0d6c2c6885ca4bb12cc6234c418c060d2492e939297832f04a328c40b2ff4f7ccbec87d21d64822cb3c5812181616636593c8abb30c5cc854c418d721ad40058bc1188251d43408c8717b2189c3668b2f30b230148a3889310865e2caec8c80b0b363ac59755e58d9a4df2620cc41001618245e086b523c64f7c580938990fa46a6875920698832f0435a86b9184a31045ec91a930c5497e0a597faa35347bc44a948898831ad435c947730b22b025e0c6b524be31048d48bc10016182434d8b0132ce0c1c18e93891741310662091a91782002c35a86852bca4f7c43e9215227265f4273814b02a60bcc5dd597d863a2eec58e8b10b2f7190c39d8b11063a50545dd55e5978219f49884c41a4be002c8d4860917821ad43428c4127be21f490a95e532de2e84179814b09cd65be005983da7be1f2443e55e58d360c1c18e8ba116024e269918a8898832f04005853b0d6a1a6caf2983d188212cccb3831d27122f4acb3d967235160f635a8bc1001646a4304869b2dc60c1c18e8bd3307a2ca2af2d1a91782190c00586b50d0619f49ef8885110621f44218807242a139c0a99967063a2ba4bc5943514c657945d7596780164f7c43e921509ce054c0a594b50d6a1a141798a66b2af12cc9c455e58a065792c31d8632ff564ae30491e8b09f1634126525f8016497c8d45847842a09c4c2d87bb297d60f69918abaa3532f0435a86b92352321a9c4c271270b04443699388a2b304448ac51a98016180c35a86b90a7660f46128629075a2cbc9c2831d17b208548d453858c0614ec9c253638d9e4d8a9c2c629270960f635c86b50cfa57ce321873b165e0c74a0a8bd8979b2f348ff545181b2118a92ed1cd30792f0635a86b9191a2f04603945127192f0635a8bc117b62cc434d800b0d72323464486811586053c9ef925d10fa20fc90a978b2c2e320c61395d9876619048e15451829e2b0a92cc43724b12f0635a86b9191a2f0435a8c890d6a1a6c00586b9191a180c389887d2272501456153bd8a76616c9ddc88527bd4e161d6911f103e213c109918f17b2085459753618016497e304869b23d12f0617f8ac2963b054c41e400b80161aec35a8b1b0d6a1aec0058b1d282a2f1258ec00b0d761ad458e93dd063a519463b4ba98d9a4eea3e4d21521e51cbe34d86832779002e9c2872f1782002c9e843af8732082c2e5400b875e002c1488bc109fe1cbc31f8b1d0d761f249fb8ba88f931a6c33e9361277e17444418710875f002c1488bc109fe1cbc31f8b1d0d7619f40a984e7103a47bc9df888731122a42005c4bf163a09fc34d95fb0016220c43e87fb242a11d41d7816109cd002e58e84bf269220a428995fb04fe1a6c87d925f103a1fec23a816f02525b8400543afa692497c27391ff09ca20a444183af0a261fec2398475070e037c09487c906952f0658e86bb17820a4425f8ab10342491261dc6412bc92f0635d872f163a1a6ca28888310fa201c90a8bc1223e30642a0948518752f0635d8b1d1782052c9c68bfca8a34e4c5fe87110c021814639863904c664aa5e0c6bb2ff62f029c6d2f7233a4e4a9c3c81f0fd64baa445c635042a0c4417f888b31111f3e225866a88f700cc01b847a8e5f2c749e686bb0e5e1a6c58e8c6d2bb21f3c0ed8ab118e231cc4a897b51876079c35c86830cfa5fec10d861504c608cc11b829b00fe0cc40ab80ed208213d4294851f09514946c6795668f9f1cbc58e86bb2dc24f345e4472fabb21aec33e872f05224c443e7873b0e720c7427f96e1271a298c40487eb2be51f3e2f987cf0e6e463c397829109fe18ec58e86bb0d363e94302938727191f3e35d86b50c761704a288fa524a21644874472fadc21cbcafd8b1c8e830c748c785f30e811cbe25f8b1d04fe1a6c34293f3269220a498c80c32696068c005887d308e48547d684e70e5e052c18e82f280174fcc87d925f060620743e187fb0ed21f3c23a847301fe0e1c0055847910621f43fd921508e6447c2728387087e0ebcc2355f397522e6c1b08bf8abb31aec9c28b1f0d765b845719511863a502a9c6d6e1290a2ea29c2d3cd16394dc6361938d0e614946b70872ea1ef124c26c4fad8d8618142c895f29f4b5b845e14c718c0a613caec871097a310dc88f8bcda63e50ba58ec6bb0d6a1ae463a8bd105223e9463c867d179a4a546389241163a4e2c6354bcd863a2f327d2c6bb0d6a1ae463a8bd105222c7431a956f03422aba5e8c6bb0d6a1ae463a8bd118f22abc360814f09ce47bc44a9493163930e6bb584e697a31ae435d8aaf0d6a31d45e88bc728a213fc4a88c3897a31ae435d86b52dc231d25e6d6e1178d2f2e360951131f92f06b708bc8976f18a43158b04975716442c68c74973b01bc03685c50e092cee1cc937095cb1acc31d86d524a10a0614098fc94c71cbc5e89237314e298a397cae517561cbc5db84b316752e368ff95af29491cbe3978bcf15ca2eac5318159029e))))) (q (q (q (ReplayFast.packedGroup 6 0x1824ab38885110620dc3fd88352f7a1bc40e082c7228211d2371c2912f4e166e9a58ac4890b656c96540e391064e4a051c69b00160a6c3bc80a3090a038c9f981a481c7166c2c7859904fe30045048a05069218249c9938d110a220cc1188370fc61fec371973b291e661c23980e3017e04b49734667861e4c8a28cc5fd07d11216242800b01460a6c2c787790a3218f431c8c1f164e18249ef93bd10fa085490a986314c5146605184850cce002c14d858b27be221c3a48613271e198c14897a7085e1462242c00b0536165c3bc84851846447c005939d0145121614d800b0b2e1de433e858f18fe1904c9d835b0b16533462286c5096e028c34d93df3162220c4038835090a0abcbed46678016028c304829b0b1e165c2c587790a7619f43f086672aca31849ef8885110621f44039215223e265c611993b299a0d6ca878c448ccf1f8414d800b014618242c7858b0ef21a6c34097a72dc2559c441887d0ff64854239911f0686199c60f8ba50c722502333c6130d0219fc31e84452e7e5b0c11286668fc3162c3f094b30fc2143c14d800b0b36165c2cc87790cfe284450a8b2d0c425b845eb821b22f62afc611819d033e49b43f8941e932f19046118b2d2c2e26640a597fb17ad2506bfd95f323851f86051800b0536163c3bc939d0fc2447c60f47e180160a6c2c787790b2e63dc63f4583adc22f5a1fed6e117b9028e14d87790d72028cbd382910016165c645858f190a18e42c583fd1852447c9829215034a209c30999130cc50ff6a66977518964ea460440a38d720a6c00585970ef2322c2c78c85314a1de435c829b0016165c64584551812112c614860b085e19f42c5858f190a4a4c31c8a25145218543328201250e61ac08f86b90ef22ccc31b83a90cfa0a6c00585971916162c2c78c852526160c1ad8a23144e166c2cc827f0fc21f7c3e987e7294a0ff405187570f1207140d881de8b07163c2cb8c8b190a18e42c14359a6f25ada0d2c779034a0a6c4cb96e11729069614d81a5052257344cb800b0cfa4f7c43e9215223e43cc9888b84834b1a6cae6829b097e002c9ef88830ff611ec443874910fa485444288370a1e265c35d86b50d7209fc28a8513034206940d184f106b242ec2c585990b2e166cc3f894127ca0fd4283848f21bd25068798940a1774f7c44188350d8e4bf21acd0db274e0d6427190bb0276051c0a083471ed241ec78a804301ba605c97355cd932e0a6c35c96e11725265e35c89970cfa1de4604863f2b9a30224cbd7fb0296265c005596f8d0619f42818c3ab2b735749c958198c7a108ac0bc59b03ea5ef29e2d2152789119688f846531a95e9e25f8290978317545ea47798ef248dc44791e124be139a3bcc77917821ae491b888f23c2139c0a78a68a9f71aec35a97fb04361854c398263035a5de4bdc8237039e01fc04f845531ea19ac2f886390b8e5c041d293970a3e0fa2a59c639271d4eee44193de983718cc31a8adc8e5f13f43974bc18baa0a6a445c4fd15151efe36098fd29f6567a14dc7bf05361de600597a727bd0a6e3df800b0c12559c5e087790d6a222c60386130536143c35c887d242a306c1a1911f184e11141d9995aa09b12cc23a4c1b8d6a1de434d87bf110a20dc00586090aa2162c43e92151782222c6039775223e309a172c30f05c9222e9f987be85371ad43bc829b0016222c60383490f7e31945e086090d36185413194b31eee20e43e98c270fca220c56183a907921c4c17f809132de2f6a445c6b50ef20a6c6328bc100161efc304869b08aa63dc61391a323ca20c214dd3bb302e222c5e0845500161efc30486b50d36098cbe391a331ee661431c8831053648541948307223e2c049698c1a91174eecc0b8bc10d6a1a0433f888b2e7e5224609488b91161ad43df821b1776376e17f8aa291171ad45e087bf001618249dd82630c261a6c44582370426086c5dd8ddb1621222e35a8bc10f7e002c30493bb11161a6c340867f044e5cfc9a68c12a05b413473d82412059222e13197b917762a8c4458b10a777002c3df9819277566060ac951d32df086c11b58738d761ad434186810cfe19f430a8263301e0cc414b82cf05a26614ba3928708b61994c2a85c6b0b713e42975819b02e606441b8bc100161a6ca59583d861a2ba2a59c61504c652cac0cc6b5240e2bca8d1c26323466612c0bc88f242e002c9ef87beafff481c51e55f382960e9c27547798ef24d843df4999842a616a3bcc7bf001660f43bc87bf17821aec35a95f31742140c9f9987317211de63bc996f0f7d1de635a87791782002caf98bbb17422ebc25998f7260a2e424cbd39d09cd1de634d86b500162f043df867d26221de40cd863b325626644cb93818c2a4e02a0fd11f103e1fac1d680a50c6e4c3c061981908060e04220538184c6605a9a6d34d223d1de65e0867d252a0c1c98898fb0d6a507c3bc8b09147a447c0a793808ef32f0433e9295060e1ad405295f30ef206540a9814f14cd1de69b28778abe75ffc5e0541f981a2a240a7941ea703208c3be91128f7f1ae435a8b2f2702323433e998117b2054caf98c25107a1efcc2059818d721ad45e09381191a5ffe33e95e6aed71b4c9be53818d6a1ae459783170d721ad40059981165e18d49c08bd92ed61a046128bc10c7a663429d97fb2106052cbff598d8c16) (ReplayFast.packedGroup 6 0x9fc34d800b053609cc36284b7012e18249ef98b1110a220c43e88370ff6201c41a92150aa211cc23a86ed0dd20d14070812b0b1e447c24084e706ca053c4f34097853609cc25b86c50d36025c374886d0fe650e204bc00b0536163c2cb858b04e611f404b867d275206943f8863b2eea4e3c2838738887f04449ca41a58d7206945ff427380160a6c262829104e64f7c43e9215110609fc34d911f087d09ce14d96e104e510e61d9992884e70a6c21c8273012e1ae433e85770d6a20a440046b58d761ad435d8439012e1a1433e95e70e820c7400797c3062a029474146bb84e6025c18e96e28d6b025c35c867d2bce30822bbc29b0d8e1314bd382910872025c00586032716645c9fb8273012e1ae45d1996f179d13161398439012e0a6c00586bb0d6a1ae433e98fb09fe1d0439c93d10bc617cc2e084c51002165cb708a6303b641148c081e4898b002c14d843904e6025c33e84ff0e824f44b70990514c50d1e10d916284e70d1c33e80972bce09ca1a3c2730016270c21c809705361aec35a867d068e191c4cc4347adc21b1c31d82912f4e13649ef8a291106298c41a92fd0b1661fc89585810c2642e41a48b8684e70a6c26288750536002c4e1843904fe1a6c315859727be25048e28885110621f41a38253106e212c3fd88352f7a15dc2cb91c50c121b1cb70827312962eda4e1c6b90536131439749a19cea3d240c28fcc93335b849888bad172e18ecbe64829a63618ecaf396e12f9a2e8a3f8c09705361ae4a8888008873025c14d867d08724a543f896e1063a2b7a3f8c0970cfa487c14d800b0d721fc436398fb2f4e0a4431d931b27be28a44418887225620d43a4861325fa144c278858b085e437c335848f23e261fc8668e9907ee2bf221cc43910522c1a43ad6e1175920a604b931b0fe24d8457f4801adc22f5221cc4390fe3025c14d86b92dc25444575472fadc22ec221cc69b0016180c14d859727be221441b8553109614ec13f87f10c520eb48e2864f109e07cc21c915f0e5d1fc604b867d05361fc4148931100164f7c441869b10021ce427f8af8900320d4ac894c518e20ab49b547f180164f7c442884b11060a6c2cb860304fe1a6cc8a843e8fdf0114b4147db8d8664622a8c3470b32154221fc4bf0ff611cc1a38475260a4f7cafd934910fa04a441492152632139c061985701be03fc3b587db087e165c85d477985fe0b82378c58f10e11b8e31098808ae720dcbde44358ae613aa0d1c153075a166cbca81a3014a18dc18782150a761e4c3f58999289a093ca17860303da10d4b27459b82a6455a2b9c8230efa0662262d511012d0ec617f871285571b1495c41758c72582a07dc0a5270e447a051c39906e9025e05187790536002c29d86b904fe1a6c2cd82ab1916289c5118603012e130c26280fb0c520eb488f881f106e212c42785530ca2193c39781f3138503ee35c82ab0ef20a6c04b84b71896131426184b10dc6143c005859b1916180c5118a2701461a6c341867d185213f4ae984a5190a0d6c36186250ae620fc4208843105e216443a98310aa61944327936b03ea0314bf040978dc6143c3bc82ab0d72288c513859b1916028c14d800b04fe1a6c562814f266630243788c2901f6025c43a916b2b3e312c36185411909025e301853b106e15442a98347012d03ee2eb862509d6321440e8541106a45ac62540979096053c328864f03e6031421e87f10fde1e1c936875b0e5e067407d884f08ea0ec440080970eea05d2378c6031446289c29d827f0c520eb488f89a1103e207437888371096213c3fd85510aa61944327872f0aee0d1c0fa89c3887254024d0d36510dd1b8e3bc82ab0d721b8a155c00b27be0a6c36382aa8e5f07cc0dac1b5038915de262985f0de10aae2bb82ab00161824051869b110a20dc2a883472f7a00d414d8883106a45ac425887d090a1de437486eb25fa5e9c26298170e5e2c348e2864f018a479421e89a10fe2270c93649a1887a26843f88541141249b25dbc64f018a00d46cc49a1887a26849334b0d8e5e15dc441883516191cbe14d8883106a1a6c05186e92f4e15dc8b5887d242a166c3bc8c4518fe1cbcc874b0d85361a6c05186e92f4e45ac3bc862b176e2c9c3978b0c8aef0aac00580a30d36221414d8883106a45ac421859b0ef21b0c514936b052262c45f186230c4a18bc6228c23076613f4221857708452f8e34d800b0536220c41a80a3110a1b0cc58936b10860ab42ba42ab8016028c4428883106a210c242859b0ef20a6c60181a518021b0c8ea936b055a0aaa514c6c33211166e514859b01461de414d800b0d361a0c33e93df110a220c43e8837108620d490a92cb22d606945f88c01223e1b0c9b594c517c664243748291096213f4252857786b60ab42bb4a298b36028c3bc800b0d7230249658831242a4bdc0a78ac4932f053417349418c1254249ef467f89ea43922cdc59b31ee19fa371c6e30535166e35c859b0ef20a6c005869b32561b8c2f998928cff1de400586b918524f7c43e9215296a2a322cdc77900161a14340867f2e7e166c4a093df10fa4854273814b02a60bdc5d249418016166c3f0d1e727bd166e3f086b90ef21a6c005829b0146166ca7d81588fc31ae43bc869b00160a6c051859b0d0a0bdc5ee81531f6e3ecc28f98728b370a44bd3859b2f4e)) (q (ReplayFast.packedGroup 6 0x4e746dc523ba476363a8c2d1851a594e769b285430a8a2aecc9b8c7ea6d74dac1c8838f1b354daea818da8a4c7150c2a39630a47736842b88d52a30b348c2b88d349acb35946dc51378c121a94b9293de9b1315142a496129ad311fc4094ccd9a8611c46664d659ab615c46cb4a0b9416076c4894d618a8615149ce4d4f9b7236342a78d4698b735846b249c58422498c37d89c505a658949c3961b237a04243754b158bee17941194a07b2222d0a4e2d2630df617945038c5b138a0b641349560938b1a242f685f50d2615140258049009e282c21384ab134648ec4e24a07a4c616f458a86fb0a8a152410881e30bda17943348f7726d6281c2a2804b1416244cb2681db138a3554677847f1aa1281e93182d30b7a2c542f685e50cd211742a285490422078c8c29149140e24440ed926719a1316e2a185450746599258ad2630df615142a4821103c6150c9f782d305b22c549f283a326da316c6b48d4f1b1135a648891369a9f150c2a283a326da198411f8d6898b715142a4821103c6356a58ac6950a8a316c58a81db1a9e0c249f68bbea7df498c2fb85e505a60c84b218232a7cb498c16996430df617dc2f29633064e08ca89bc913226e4c4a931c5450a86170410892630bda5f1a957d2af02da058c66453e3841e21aa674c5f70bca098c11946ebac7a33a21acc3590dd533ae1208196996733ac65981851a154ef610281e2a55f4abc6654d2b8d121a0438044978a8a151c24b83769a4334ac690539dafaa31e29c6c5430a8a4e329cac03503ea355a9c7c62b0c4a2c9a9c6cb710b1a2dda6b0ccd308e235829c3c5430a8a4de603580690b894dae2a2854701454d962a293650b2e163464153658a861514be98c76a6c319346b4534f8a8a150c2e086890d020cc4991c701074a4c1a973c1a1157d474607691d0a5c7053455f52b9874a1712805c28b051a402a949c3a108cd499ec3488d4a4c70e8c4355257958603f45c0522b970603f456251f38bd617cc33251d580166314a4e51c789fe1cf28d7c6c108c946ae1d0928709c545ae1d09262a2c718148f1515f852206928accfed21be144486a4339873e0ce28abd4d50e254506306869d0b22575c997512b8b7a16fc03950db9fda05b40b18f192a4a3eca867c5e32db942ee34e8fac9d0b435c86783f71d39381691a8a629bb718f40278049076648aa6ccc63332c135762c68a62991318fc36d9854990f4b8c7f94c65872e0e842114c638b56618262ec03d2dad3166014837298a3080c0ef4c138096013c2574993932626440164c018d1a5f3a5fad23d14c52f8e3109594812f1acc2d3809697a70c6cb904bcf813e18540404bbb809e5c4a5dbc3db0bfd2de635591aa965309c48ac4abb976e2ca4a068bd3157605442738823249e0c2c5dd4b29976e2ca418e947a9653321c5948bd3296e47bc4438abb289e4f745bc4ba7863a2e9c2734b2995760544a0c8b2897772aecbe4978916f12ede5db8c891576629c88a4bb7863232225d3c14b22612d9613694569623053cb0b4b0d81e6055a3d5c793049d15e63d58578954752f42ca4a298c3e086ca73871c944f0c2ca214a09875a447c98f840293cf05b4702422181524dec110499983023a12398d1f923a61cc24a0c39506ed1616367829a85731b4415c41a59332319436681a517760c34138894118c616148f78aa322520544b228b6509d61ee43579824939f0bec0a893ee938714eca4149998b0a47bc0d28bbb1332610460949999282318c87e867d32f5252e29d860923e64ada4a0caa3034a2eec0a882ff0e1e056427a8f9690eb493c444871685cb0854172486b8a8a150c2e34863a7263574a524585834a2eec2c28c631bb62c443de81a516922eea2c2caa30b0a5f245b2458590c61ef40d28bbb0b0a5e1a431c1a504e22eea414c6050e25206e30591c68763182435283b08fe7084416d47f180164bbc0ef820305451d4e7a881851d011aee90a84e6853718bc8d741a5853631440d2914b18c50a5635780fd05291ae6083964729c506960d28585862a2c420d2caa3029e06945b2821b0b0a317435a85cd18c91ad631d886a8b0b18142bbcbf30b291316310917a8537131463286cd05362fd4c758b108aa347bca2a44c585362fd4305940d18c62fd40d28b6515464fc42ca429b9546152c0d28b650e1a273c4e680fd098a1a14135868d0d2a495cc1f91c305363194a0695e70c7e318c62e8c590b820c042c68ef4853718840d28b650d5a14ec10d870d0d9a2184431883f103a447c609863d22f60a6c62e44c5834a2d94356821b05e20bdc0a5831d18ca09b4a3541a586ca3144be481a486cb5fec13a94af2ffa4d3a0d2c1a518c60d945fa862118ba5fec0a5821b0e1a1a949ef888510fa20dc90a84eb0bae0eb4609917b18b216345d391c486cb5f240d28c5d0c0e4f74183821b18c60c745888c650c6a642c90386a511263144425959885372c44bc58c58834b0a6c30a81a517ea5fec10d959703a631440a581c1068b182cbf5429da7c613a214dc63b18ca18e462c86c90c7a304c9ee83072ff6052c139c3ad103506969ee81a5063a31920d2c6cd04e6318c64f81a484e74f7418381a50a8a150c62c875318a106969ee97fb060e052c10d870d2e7e470c60983a71035038600582a3053a0a9a04bc6db0c7e61fcbee85848017) (q (ReplayFast.packedGroup 6 0x32946518c9d008e1b9c28880c3034a13bc4899689192200cc464966b0b3d244e6508047194a1a2434984ab192611fc4dc88128c9717dc2f285450a92192c0fe81f12cda352a325c1e90a8a15246bc81ef03c635620f0c1e1269e52dc6c68daf24c64dac3258849269e02ec0188d8d0a861604b888d9490934d3c6c6816d02c6339c8ae8d1a8c974d3c6c6864b109205b40b18cd522ba3432424cd8d1b5e498c32581e1269e02ec01894b726d64f8cb888d708c9707849a780bb00621a243408703296e36346d7926326d6150c2a38d410c963384b1c83570b0201bc1df8d912a4a54e468b875d02c6244a325d34f017600c46c685430dce23240b181710b02069493185430a8e58e41ab806f077e13bc6ba859f008e33d4b448cdc8b3f150c2a280550fea2124220843d0c9648ec2cf8c810d5647a291dcbab1aef1a9c9a64d7599be549468948c98dce23249a74d4183c24d3c05d80310d121a0438194b71b1a36bc931936b02da4f8c6a086e7119323246ab4d419aee36420f0d34f296e36346d7926326d6150cb378d412cd207846ba8d770b0236426bbc1fd269e05b405d8d8d008e150c2a383571ae70efc6bb41e1a69e36346d792632cde3504b34816d017600c434486810e0652dc01f86930a8a14446b986e703fa5354a718d8f2a721d7425994392c7232ec02e807123a20784255923b187d538e9f18d8ca9ab4d3c0b68d8d1b5e498c05d96a529aa4f8c6c754d580f200c42a185472a721d74a5780949a834d3c05d8031296e36346d792630a86151cb1c83570b0201bc1df95252d4a01e40b180950eba3504a9c8d910a22363a6a0cd4103fa5a8a65ec2112379244e04a971b00f232f44898d1699333264b398c9c9a8307f40fb8d732ce635026c0cd1902ca3602a5ec131024633e26a8c047008a3542a5bc131025e35d26b7c0c32d41340e6d48d031b2933c66a58cf11add52ce2ea8a5ca92b150c2a48d45a81e07525b9c5451a8a5254593859716e552be1df8356a93b147c6da5361a6c236e211ad701046952562a296591a89349e69381a4a907198cb31547b8bca17dc11b479783da09043cb54558baa290a69ecd3d114d510e6b289b0a4ef149493b54398a86151c1ab8d9d077e0f8cb8d8ca2a60f150c2a29306a83f0e0cba953078cc24c1aa0cc5430a8e59ea9f8d64b15764f966dc93611b454f8e2a18580a78317b42a185e50a8a17049f18668a69f4d3c6da539d826e4f029c7c0d7271b05140d7534f9b1a34dcb1c806b00de5acc6d75323819e06ba93bc13d262d4576073963900de040a6bfc6890d2635ee025804f095535b602494949abb0f7427d4d4d94c62ebc1b08ba09a4f150c2a296549a470f7464f84f69227012448949418a8a151c4a04cb1af4e13220eec3f506c500360ee8571001a0d9a593c58f0b1a2aea4e2cb2702fe06046584135938a35ec09a82b124ed33c615d8cf09a1f082c1194cf38d12150c2a2868126461bfa66bc5450a9208040f14cb99a46349a593cced031632d2505c14f14d5244e01d85490a8e0214073802c8ef318143048c72892f054ca1341358ef22c9c48981350d2a17dc17b89c51ada125c16486890a8a152434081e716621c046a6953b1415125e4e28ad90d2a35b42a2868105460a948ae8cb8826b271434a8681092e33cc09a9689054904d609a8ad8892f27146b685450a920ad424b41358a8a152409a849783ce353209ac9c51ada0b2413f85430a920ad46798497022a01b409a81d519ad125e13f89c51ada1a242a185490d0203940768cd71a1e590c0ea8d8300e215c46bf84970e06054c5ed491392261de464f8d5c9abf357c18082fb17b9357e56282fd14d535765998ad906022902489c77912261a044e28695054607042fb8c9f039e3574b4582f716662bb417f8a409abb327c2a1854504a2098c58f8b33165a4f94304938f1ab9348eb168d229abb561cbde4b278a8a1de45934cb9ad124e72505c2b519e51de62a2854903ce356c6ae877903b6151450589c50bee1a542f28681220a0cc417b8c85236e2ae49a78d5f048232e29a7c9c50d2a1514340830116ee0a8c0e7968a9abb1de44e286890bee1a542a2868124ee282c0ed938d064a0bdc55c93f11aba4fbc37f8263269d4fc66b68d2702de5a64b0e8cd49abb151455c86950bee0bdc4e28681056a0b245bb94032d1258746798ced02e2324a3bcc7790a8a15240f38d5d1ab54e7667982b51a994e3634a93ec8ef3271416e8779291935863528d608ef31a0434489c50ef21bfc38083a50a8a150c13193068ef3151493b93ef0a86076c636869f042a09c42f28681220a32143048779157149de2a2854903ce356a6b0c6090ef1357653181db15d927164e28db9138a17b42fb85e51ac249dc6ae82c70bee1a542a2825106420bc41318c7f17ae4d96368863106121ea293bcd5d24ee051c4e285ed0d2a17943409365041a4e3416998c5273a198c13483a1122601ca9c6c20d24ee051c16d8b2d0bca49dc4e285ed0cc609a494783a1122645229b2c5e5138a17b42fb8d618a861524332939d05ae0b4cb554d5da6ca0b4c9c685490a860b5c0ea86810bca44146b085f70d2a151458a832105e2361417e8d5d17914f962a18545164e2cb42c68b1ea4ef271434486810dfa49dc9f253ef9906076c5985277938a17942f69276a7cb) (ReplayFast.packedGroup 6 0x29a43c08a650d6629840058a430d361a0c33e828730b24f7c52e8885099a150427e884332a22174252428794b20d244318485265e162c2c6888314c61feca668a5d0d9611e414398b08f03192c53386b314c214ec3588a690c121a6cc478a5b0c66447c1d6881f106e1f8c42782130c2a468c97a845514b11c0e34d86eb85922f2a325c64b14c21adc9e68a688c971b84005854b0d7a167eae481dd83ba1ac453386b714c25e9c52f84f3095f14ec0058a430d36110453584af14ba1b149f4881d1056139c28a817f03061e8a257d31b14b6447ca63881c88831b043df8465278a299452d886d31825dd20eec6b114ce1adc53084ef14b207749d491ff14ba47bc27e84ff112a296c6cc8a6a83bb1adc53084ef14b20d2438d86b114ce1a0c33e844103ba12bc3259967094912be5308a590692163c2cb8a6314ca18e4c5c90be83bb110438d86b114ce1adc530869b096212bc29381dd0b1e165c53195bd14c912be25884410d62299c35b8a610cfa297c26c84af14d61b04874858f14c653342328a5a895f4f44add922f14c629943ed8a5a88831ac453386b714c21a6c341867d0b16192c2208a6b0d82167c25883a503ba5d9c036813b0dd2171c257886d06e243acc6a8a5a8b3f1adc2c5864b00161a0c33e84a5095216042cf464b8d62299c35b8a610d36297425b933514b213bc26c90e08b3f44fc9cb4441a7a256ec2e041dd89de4cd452c40538c9607743c0864b01624e34375859f03ba192c02986890d2a1a0422089411b4a2324114805105461c0cb3088489193192c2cf80b10bca17dc11986950d020d8c15294948dd7327c0ee8d5d00a5167e32581dd0f0202c4b9c41dd80a6077400083430bea17941f496d91b3a02e465f41dd83ba192c00083430b3e14a437547f580020d0c375459f993e13d20eec64b0d2a1a042cf96610546014c325859f03ba02c40108c9f0bca17d40008343013e0fa434485ed0a861514340822909ea14a428f98f50e021704b258abb26c2367a0eec13d0d2a1a040ee81050fea08a4151459f8c96014c2cf81dd064e1fd6b468cb70172358a2cfd6730c96014c05885f700420c9c43c41dd807215242a38d6c80a732b40ee87f50b3e02f40298d2501620d8c05e80010686316a2cfc59f0fea11044a08cad0166014c05880010686150c2a280511192335c1938ced196a34c469a91851a5a11fc6198d2126f659cc9578a929193014c66b8cb91192341c15a8d5a9193335c1928cf088831a243498441095521260008543199a11c4bd38ce7198e153c61b459f8b3e32b23fac1dd01624e34325c0531a6d0776656805303ba167c29685271a65167e05f8da283bb32b405f86890d26167c25584a909fa07746d1459f995a014c2cf864b109223243fa8ced0a5633ea464cd310a563692424c001068617d42f283f10a5634da3fac0bd00a600042a185450f023494696805119ae11fc8c28be9069230ca3c0c52b1b5d192e65680bf00a634bc6ce851f1b3d167e65680b3017e15142a3894106f632ec20e8d9e88830e54b264363827a06ba1abc13d2d65014e02980bb016a323cb3f977d1951014e05a8053198507863668271225d07762a285472e55014e03e80b1015101461d1930680130cd41b140019b1a552c6c685430a8e5bdc0f08001001236a40f88d891aa9002600081e106ae000400481f103ba07846c68daf24c64d3c0298d530a220142029cd8903c1014602980511b12334464d8d3b2cae09fcb7e400983ba0004029805103c236346d79263269e59bc67380092cae09fc6c1816f08825bec655444183c200041abc009045236246a441dd80020784b3980099b1234ea000c1e1269e0004004813f2a4a345c0bf968919f1002600094e31b2200249a78d8d1b5e498c6cd80c31b52150c2a3969d19c200cca9c878106ae0f8c6488ca4801336346d79263269e066cb1940019b1a36bc931934f0c964d3c00081e11b1a36bc931936b29c621242cf81310a86151c22080330ea201543ad87dd06ae36346d7926329c64d3c2888d8f1b4e143c098803f0d121a4c1df83e3194605b4a6a80952e36002465d804923a212cc25581dd0a0d11069a780010a2207846c68daf24c64daca71884902620b1c2a185472cd259ec09f83571aea232465183bf0ea21d6c48940019b1a150c2a394af1b1a36bc931934f0c9636bc6c6926326d607842cf94e3000221249a78131058e324c64c88c9195a1d4402a875b0fea244c2208cdd2ffa3442220d263088204fca928d1c88830fd466f8cc908820fdc3268caf2466334a64cd4191b19324e6d78d8d24c64dac0f094e310924d3c09885430a8e00cc9368781192259ec6564c91a69e05b40d4400190924d3c09882c71b1a498c01f85430a8e58e41ab805d00de0f8cb3f88c90ea201543ad87f5087a363c65189131aea344c0b680952e36000465d847f23a233da489c1632dc9232601980350062326464848499b123542325c0b11ade59fc03e96ee8b3f36342a18581269e36346d792631b42030cb37813126d6150c2a38d95008e167c655803110921d4402a875b0fea58e41ab806b077e0254b8d843d00ea33041fa80aa8b3f3634a0c8dae83c336346d785430a8e192c0f0859f2cf632aa2cfcd8d1b5e192c0f086890d021c0c9a794b724c64dac2a1854706ae16041df83e31942)))) (q (q (ReplayFast.packedGroup 6 0x91442648558b2e163c4fa465180c601942e5834900c200ec01f84df10aa165c6648651136921561a492988fa7185c030806300ca1f4c2e5885909be215465d8917123e13bc86e485980c6019430b85cb00be00ec00886dd263613fc055873910b225d466989650b2e029471148598be2178c01c803f09de0fc242ac06300ca185c3e985cb007621544da88b312d2165c07e84ef1e2d2156032806109be018c30b87d30b9612dc8e5803b12ea334c2cb8f108fa70924c7d88ab122e25a4a0686c50dca24fa328c4b71e0912be31f86db27a213fc1b9960a8507084c1a4897e849313bc959421390aa445c25789371262187cb4b821b12b6084c17d88c684270a0c42a9117095e187cb4b821b12b60c4430b89e519e22aec30185f30426603c1288937126218d445091070d7e1b243dd824913f512be42a84af0c3e33d2257c9370ca2331c25746518d8233c41418957125a228417d88c2895f215430b86c1126e0a0ca3284af1526249445082fb116d12be0318cf100ca215430b86e10b961b04141863500761a7c30185972af61944ae3831110b224543e984af0aa524debe48855a8ca00ec01e885519ce25842ea92a314352156a32893728ca215450d86a319e2283c141803d007e34844f5861b1a4a15a242ac855007600f468d8d111dad346ea328cf1193627ac3568a0f0c06331c42a82830c6a00e401e86cd240e22844498961106e212c68685590caa37d41e1897c9a23346c42a8283007a0a2c6888321062e403a68dccc710aa00f47ff485590aa331e128980e90ab34b4a32803b007a4a94a328cf1141e34b464d89eb0c0600ec01f8d1b10aa331c2a78f09051e4222696d465143651946788a0f050634b44f583172af534b66789465141e0a0c01e803f0c364ecc2b68569126e1a6c692c58b2f21348635197929a3746a41414d1780c2018c689cd1305b63442689c03b007a0a241458ed69a2300ec01e9007051e3bb2450c26f24f10a0e14194652f92242a141d4651216237414188ff0c22344468988a09a23237401d8d111ded344e17d969704362382141c8dd28ca242c30b88f70c06189c32386ad007600e401e806300ca08c41289117120a172c14186c10b2e571c257c289095d0a0ea32890b0c2e23dc30186470d5a14ec01d803d00c6019448285cb0d82165cac285531daa0a0c4184d1181fa2282686c039007a086cb034cfb8d4e642a4eac0fd13a933e636691de99ef210c91e4c638c72318a67ac21b2d2d33c630a928e99cf00ec01e8ce18016449a66fc26d195d3376353941a8e8f1d1cab94cd58c4e0c649f048bd917a03f44954cd3915603f448b4cd180760a82666c6b3007a00fc30c856c999324b407e88c2998f189c3284cc38c061942660c6113295326e01e803f193532feb708954997724942cb892c997300e401f8e1921820f0c86c4c7ba20631ec6cc4cb790fa43acc7e4cb58b2227621acc69d051e0a341ac4caf8a764a0a655c6010c121814c3c89de99533b146f781671ef9329630697a09947062c7994ca18a361ce264ecf791c9e3caa64dc6b327f5326601d803d25451c1e3838fea9927372c75f81631d5d32460978ee8991f18149284c5b86c21202619d6e112c12a4e4aa861712c12506361859125f9244e34e95f4919324dc1648a1a90c71aac99a485d807a00fc30c98790ad21acc2e447dbaf4e3eb23d1c60523f5185e35b8616890b5c6c1fb927c8883153cb8b986c84af090412b4287a9da002cb6441dd8baa2b020ecc28714be121453587db14ce076453486b714c25e9c982844114b107663d18a5b03ba299431e869b03b2223c42e92170b164cbc9128a5883b3121453587db14ce1b040ec485d850e297c2428a6b0fb6299c381c6c10dd7224441a92fc83bb121453587db14ce002c521869b03ba298c2c886ea83bb077452e87a314b653342c5848514d61f6c533800b0e06290a3edc85d0fb6299242ec6b114d2077452e87a314b61214535924714c6212636493c88fb71ac4534848514d61acccbf8a6083bb0a1c52f84b3090a29ac36587a314b61a6c0ee8a6531f222444478835242e212453387bf0dd229842c88a630c821f6a424c6b10d6629a49ef8a6083bb121453586cb0f46296c31e81dd14ce1ac4359884914d2298453193df2446318a0eec2870dc211f442e8a6903ba136486f485d890a29ac34d93c28fb7121453586cb0cfa1adc53493bf1106224487a95668f471a6c3ed87a314cd1f6e3ed848514d6002c521869b0d823664427c891106a0b243764849890a29ac35886b314d2298491a874727bd1f6e2428a6b0c661f6c53386b10d6629a453091c927bd1f6e14397a6895f0a3477a4485850e297c2428a65095e296c21b911f242a209c3ed931914cd1f6e34d87a38d621acc534992b14c112be1438a5f095e299c3588a69263629743c0d34909662014a1844af850e1214532869b2f4e12bc53086b714d218147d6956714c6220c403996f290a2972257c2872f4e12145328a5f266612bc52c44858c7628b40058a4304da0a1c52f869b090a29a42cf8a670c2a098c6f4866514c6162c325c6d124dd167e1649366890b0774c734287850e167c53442878cfa0a1c535931114b628b405286370d364c3c217992329de2992143c69b0c96299c35886b314d22984143992b14b50a1e3258a670d62) (q (ReplayFast.packedGroup 6 0xdd444e899d13a225840d189ea86eb057c45b86a90c0a0dd44a29315129d0dd635487d2802f0a0c0308013022a0c7418383a702be12bc45983f902be019400b837507f633c403188eb11ce23ec4778ccd06c2044447b85c51ebd0fe60af8065002e0dd445b826d07f609141fc8a6312e228044d7942d199a1b4c3dc8caf13b10fe6008805f02be02ac12283f9133a27040528361022238c21fcc1db0da218ac45b826d02be1aa442c89452d8e25221d3c3f919e20e9c32a89df0506162c426885515760fec4ba815f07e3017c01c803f00ca525cbd685e30be20fcc1f8851d08cd0fe667888ff05060e9c2c5884d13ea076c3688245141e19544ef8609002a0044009815f002e264c45b8307063a255c10a83f928590e9e6788245141e19544ef8609002a0044009815f002e264c47f8283116e01840318065074e12bc0f183750b8a27d442e8abb118e26d427f82db03b60b2481248c7916e1aa401d803d10e20d8441f8f0b2022485c147871290bb33c4141815f074e12bc4fa80630caa01942e2801706ea00540088013132623fc02f80ab116626d41b080a51d1d0e9e678865513be0054008801302be005c4c988ff0c6e017c0328467074d1f4e17e8c528cab0fec67889750506018c0328ccd10ba490418e87d2874f00fc01c83fb19e225d41228a0f11fe22dc686862112ae0fb417e8215074e252a1fdc15f07f633c44c886550876261414184af118e057c6788283095e232601e803f00c6019464d861b0b9215a2463c15f07f62634678899100be01941df846300c617144c4858d1971195666383fb02be09144ce88b70caa215c90b88dc8cab0fec0af88eb19e226443158245133a183432a43fb99e2231c47f84330c520914485860d0752017c032815f077e118c14188b7002a00f4031891511ba22143f5884b07f6193c1ad858b119261fc0f188fb0ae23fd248ac03f21692376306956a919300f401f858b0a9e614a463c8b719e209144638a0f0d524ca2463c05f00ca33c40af83bf08c60044055803d0866231c0528e58918f00ec78788b7051e423245ec5fd07d922ae2c586528507084c45b8cf11426057c4cf8245144a1814030805f007600f40318065050622ac51088bd12fe333493288d524ce4ee42a78ed6917b09141098a251882326c4f748ab842600f401f858b0b2e61344f74283848a084c51286a9122218ac66391c482bf084c0af89110506258c10a8245144a22dc17e826f19e2284c30288d5115655c2141ccc70426057c1418d0d12fd0a0e1098cf102be284c488862b116e018402f806300ca0a0c510821b2d2e186c6b3926485070efc1228213144a018402f803f00c6019446a830119364994141908882bf331c0af48598c0a63320afc8b719e2057c42c8307117a0c744ab943b11870bf424b48bd82be22dc3548859117a1814183978d0d520c7498d894904da1b4cc4548bd860e0c7498d88e111de1b4cc8048598c8657dc01e803f117a19f436a806519e2018c36d85c90ad65b8c0af8cab10b222dc3548cf10e22220c43e921511862aec4da89df10aa57d2461c8b70d5233c446191c50c2e26ec4fd826d30e1230e2eb84e4917b190c008805f0152604cb7188b702be5eb445e89bb0b3e269245ec06100260464031801503be22dc35488bd19e2230c47f48bd802e01943029573110a21f4425921509ca0e9c2eb91c50caa162c2178083084d057e321824502be22f4bd688c8917b091448588b7060e0c74464896104da1b5410a931b13824404369811131ca568c3dc415f848a33c450782451216018400988bd0a06270408c815f11870c54c93415f848a004c008831d12c2057cad348bd848a242c31586430e7e0c1c18e89610f524f4450047a98da21ea245bc8bd116e2374109893b1186190c39d831d282a2452461c01100be02a44908cf1125a237403284672e3e246a45ec8b711ba084c49d805f0022005403193110156246c25781e3125602940ed8e66916f33c449688dd042624ec00a806300ca1b6c36a81e3125624c42e492e091671b549888065002e12bc1ba8061002613fc26691be895f005400b8065095d22ae43e9139132d228630498cc848b445c4508245007600f445582a112625034b70891491575f24030806305b52286030803d00c609fc88b88a11156403414682db20dd22ae88b827f1a2d228688b827f00c200ec0318d131ded216614889cc909b005403181df30391f4e4ab96e11575185e42a8cb4848b185c1099117144209144e980610076019427184bf24ce3c4a30bc213222e2884122861713de017c03180652bc2566c2e58469142625fc2cb8cb88ca35ccc8cf911e848b445c122424988662f32122c617048a2794109806300c2017c032861724ca503465f42458c2e018402f806300ca091448296350492172c32891cb11cd194612488ff0b2e180c01d803f2fca650c1a481671e0d092610989110d3e0924ae088e687831aacae04245848a231c01d803f2f9224c407e91cb32be25e2122c24519e2084c46a8617007600e401f806300ca172c509859707820a0c7838e0d02e6421a1e0c2130076566c27792671e2d0916be4869f0c2e1f4cae083490c160efc02f803b0072004400a803f00c601942e58651263613fc055846327a2078c42a92cb1e0e383474490b3206e20c466488bd0782) (ReplayFast.packedGroup 6 0x18f401b800111760bfc8418a62969344dc4eb487590ea2d244b748758c8e326443a8a62993323e464c8893076600dc00091c30c86481c5024c9999361a9464c89d6993720dc1d98605006e000401a855913ae186447c917d06ca190c4948a0511760c0418b976099331aa41b289289693191c43a8a630c0a00c401b83ab07921f7c3f19215110a4cbc35484eb24be24a243ac9f30c0a326443a8b4899330bfc45d4b49969223e238bc3ab0e2e47341e44011802245aa638c0112355314e008912a977700445dd4ae580222b92336c0110cd93106008938098770044a554c39802262f21b7c01106dd30ce008915a98030044bdd4b6380224a1a594c01124e52a4e0089740944b0044afc4a218022451250dc0112625284e008957c941f0044a434a0180224b724fdc01126dd27d600892d893df00448d649eb80224b3a478c01111e12236008888c93cb004493049df8022476a4ecc01122dd00b6008802c80e7004403949d38e1a05624e6c00b064a0c8c4e6911d12960a84346827929021bfc0a2820b0b7a18544e996cb02a9274e0088057019e600cabe49cd81ce27340ab49d18062096a4e6c32500fe1854073951b046d270618b983c937702341de49b5a5e223ec43649af8e16631a2c2c58523a65da20f2c1e52822081438249a58a761ab4beb499face244124ced3090322062479a499386162ca24c8c16f20a1263618a94ac87e305141f8444183ee11024c4c047283d261613a91d492ff1a5c60047ef806a1fba4bec6cb187125e635391e892eb1a9c9be46678d4e199a4b8c6d326b925b6348828692d304dc0d74965826e5aca4b1c6ab330d2586317936292b7182cad648e18d3a31c215cc309057115ae09088e081bf037c2b5400986fe00224abc27502bd255606580a8929f1b748e3494b8016500a4a4c00b27d50a9e00582a6854b002c15246bd80161af24a2c0431ee124fe00595289277098cbdc424b8306092a49bc00b26fd24c618798e4925b022c0ab492b8c2664ba492c6cb2761248635390ec923f00acbe8491b8da2492a48bc00b2f812456b1c917892231b7c61d490b8016562a482c31b241923fe354977291f71a8cad448f78d3e5612479c6c12f6523be22d953491d7002c8a648e780220e94107927a91c3037407f48d581ce48b2464cff12152062474e48c7a7124cba45bc2ff280922ce24392eb0fd62022172c14d05c922767b68e99030a3fb242ecf6d03163a6242ac1811c6921360bf8f6c8f37178c2f4842684af07b43cd82568fa719f434184aa8f5304441b08f5c8caf04c409786ec8cab3a7493a8f708c2f47fcad792ca8a8f5dd495f84450c260ecc31e85470a8a0004b7a8343084e5b0cae8969a8b8b0044bba92bf041e111431e83b32592108cb9b80cb073245bc34086930d1221ac26992cd0951106621084190bfd15ae0b4929a8ad3124ca1244c18272045408d84a32aad12be8f884212e690fee008914887f30044b6f43f1a42213821d3c03101661d3a1bac047098212cc5b1435980d601a42e442e180221a2c37e972d04224f6215fc629086e16444a095c50cad0a1e0a08286854720d43d386c705924bc415f858b19c50a0e1218241206509167358e65047e3a0a109c43b23fe485441392f283c73bdc0b68e0682bf002c151415b825a030c288816f2c2901960058279054d018e21d84331731018630f805f846208dc01fc1b903a900f6008807302b6083c37f403b802203648a2815b0dfd00e630785b32eb1005e008804b1a0100563539358802750bc98f961680230044009826b00166312009c013002e00543528609042600e44888309042a0b8417f88d4807300ec008800b318a1a3401c803d301e0c8439d802f8bc617cc11c40138026005c9ef8014802700bc009895b0d8e005c00a86a50a76511a01dc011007a334200ac02f002200fc00a93b312a90056008821300c2017c01d8039002a00f401f806300ca057c9d99265301e077c150885b04a20c2416382d32f5e277cc0e862b0f5227620d1cb49248643c20afc011007e4ecc47b402f99ce004200bd80f0022091401f93b3002e098c5074017998e09144f5864700c6019400985cb048a242c3158213144a004400a806319ce25840ef8215061260748d98a0080273264008c3fb050622dc122803b007a0e9c00992410346057c00b80111216239c47d8605005e24143618f1d06b2405a0afc03d007e15acbce85688023068c00a80630506004c92081e302be00420d1c28300264904678806300ca23242e2415fa156091c82240178506004c92083a707f633c430b8017005e27ec2c689e4805f004c141815f19e20fc200bc9710b1a25b2008c01100be057c05588b7007600f472d8e23051e39fa009c283048a0c7400b80131866286a009c01300c60184141801705b60c74008805f02be02ac45b802f128a4eac4ad402f874e181400998cd116d004e03180610506005c16d88b704da004c08a831d060e0e9c008805f02be02ac122890b120a5604470860505920bf49d78e7503163d2200bc8b704da0a0c0308013022a0c7418383a70022017c0af80ab19e20914032801708ce00bc48588eb11e623843548605086e0bf47b293af03163a4a017c283063a0e9c1fd88b7048a00bc4be8859127d00be0af8017116e09b4141831d060e0e9c122802f199a))) (q (ReplayFast.packedGroup 6 0x225488a43df8c22441433e821b0c22441400585450c1e18e48a582632f8e0f7c332912d07460f34154961f080a162241cd8372c2d200e2f187388f53184433147a1897e619a307c7090c7218442ff4559874611a21a0c3b5068115560188035006e00cc7698dc707c63b3a23bc31d25690f2618e947d2c010f1e36c84cd25ad0a6e36a870081c721c48e992ec80730f1c2aa83c901c600e44f486b308ee288cad886d51336242414d947f0dfa1c0449a858b058e0c543f2429b896213344df86cf06c212044048843053511de07183c70aaa0f2401c89e908ee26fc30785588eb318b4ad0460f896218b43648585822247b48a34559878e155401c80e3079227a423b89bf0c5a1b242c285590e0916162c5862d228e224c42188748ab30b1c169893504da0c640889285228d11de31686b3099a1b649e98701126a0b1c5a8826d006a00cc3cf86af052500e607183c90ab200e41e3860f0b0a27b43ac86d10a7a11da3acc26d124e24e223bc6a7006e00cc3ac879d0fee1ea499e84768b0b0f1c01b800100661c2cad886d50b0a1acc37e86ff0962135426682d328220de441d87a111da0c540ed8899063a3b623d0c6cf0a7a00dc01986a708ee1fdc3ac87a104da24623d0c03306c23c322c2d5b11006261c47a89a90d4e1b3c1b0858528fe1c1449182c704da47f2307c039078e162c30789ed2b62261c3d0880391ea4f4c4a78923063a21644a9460f8c1e162c1e38839121d1ea601a8033058e0b4c49c86a90525183e2dc86b30b1618141e38037000256c430783790f52200c47488398d4e612467b87fc90071b54359858b113e51fc38082c71072258418a8802913f162c37d8523113e0c74195489f8a7a20e44b09847128d20e64b088ec8f531b54ad8870b0d66162c3029497063a20e4a12889f11da1ea4474489f8c0a227c45883611286199c45648b1928e199c458489f806e00041438035006e00cc76885611e05226648e8859128d20ee07597d89073525c18e83070daa56c4a3f8701058e0c8c29b9321107620e43f28918907700cc46d88df0d5209b417e91569073029440183611d19200e48e87e584da519a307c6d52b621c2c41c4039878e00dc00080390e1656c436a860f0b161f9435985b90b66200c41cc4cd09fe6274966994c900756c44c783c712c226ca3f2c98713ba63ec3d0c9611351183e36a83c70c1e2774c7d95e71352254c36789748c1f1b54ad883c70d661bf437f84d709aa1334a1282d728220de43d08dad0c1e18ec47786628f43263c47e8f3b136500e64f6889f0072284238bc6b3099a1b6437e87010b7216ec16c8717009e1e844ec47178db2133497445578aae48822dac6b30b664bec2da89e509ae1c5a3d0c9fb26e5107e2d9841e8b0b00dc01984b1099a26a424094a108ed156642483c68aaf1a9c3a340e3878e038c4dc85590aae287a2acc555143214f498d98fb129e26544818abb063a1814c2389588aaf1b242aa93c91431038e2aa8a1901c626542ab91e50fed155e353984881c7155450c80e312ee110c35398490ff6220cc2c9573143e648c55d40e38d4e61243fd80e2879315541e4860b0aae286465588390fca15622abc3c9078e22642ab4559806200dca4745578aaa1aac3058035006e156441c87ff0aae182c01b80350ab220ec3d085851062200c382858b10eb48f44844585806a00cc16382d311f224d22abc037006612c423b43c9878e155443a889912f624242ab8a0d0c060f2441888032f150a6e0ed829a8aaf14143098455121216144948a230d9200dc00094930636224c2ab899b07664afcbba863d2e6a162c9404557906e00d401b83f50a1a4f4c49a82630d5a19ac2c58556925356c427f899b137e226e36781db20c11616484853d0b0a288cad894972ee2266c18e8a0d12be180cc2345859212226c01a8585137e13349e989350d5a5aa450684551449161648489291126210c18b81db247a5e2c2c2858b141a5dd44cd4929862e4b4a47cc26d052522ee17f82e4913300d401b913690eb25dc1e385551432182465588311006240c91e858b164e170e22a99628aab445c2aa91cb12ed155688b914b13c600c401a895a879300d401b858d0aa90f1e1e389ff2296275c29d97c9222e43f449489f90d36612447d87f6878f23e41e4898b014a170c4fc8875078e22645028d99111e4784a5a88ba913318ec44c97c6878f170c4fc88f90792262c4b783c7139227cea1e923922310f1e4b783c9131621d42e189f90d3a0f1c8f58a04878f25bc30683c91316648c1e391cd0e2122669908031006e3a2c1ec8dc28b8723e42e1887593e6181443a8a050792478c4c545c38792262c052889904c62d242e8860913ae16cc572866b140a10bc36683170b852d265a48c9910fa559a5a4c899006a00dc01c8b48993343ac1e4898b1392481c502863b2c02298cc9688ba90eb23e41e4898b014a21d445d8c9b1932298a64dc03100660534b2e82e499330c749f69131062a09f49168e7690eb22ec18082ff12524fdc53143c7806200dc2178455078e25ba01cc263007216cc0e8866b111a2d8c38bc2d90e090f260188037079221d44b7860d0e2d21d643a98f713e50f260188037193225bc30683ab07921f7c90a8c9b117532ae01a80370d4a156264dc30105fe24a453197fb029613a264cc87513e6) (q (ReplayFast.packedGroup 6 0x3f1c0bf8f429c4f26747438fdd030a3d5a6d1c1fd1b45324667a8c90989b31340d24e1b8e7a1cec2f184ae995701246554dfb8316386a6b6cd671ada06240c38e269bcf379c86c8385218d379e1c7838121a137066e080bb018637ea6e0cde7017e3f0a6dfcdbf1c9602cc6f34dbb9b82396c05f80b91b75396e6f680b31ca1370605d80c3016a3702006c385001939667c18e5703163cd2727ce93030a3d9271ec049018e01ca71bd5072a0a39a2626c591189936fe05d80b51b7d38c60928ea89c5f3ea47f2817f1ec93006385863f011630026e3c1291b8d38a605b8e509c470e048644393809e0e4c0394e0d85ba0c0a704c1851e4537d60208e309bdf02dc05e8dba9bd73dcc0c28e9e9b9b06147b74dcb830a3a9a6e3c12d02423cba6d3c12302623a8a6d1c3912d293686250811c9b3f186c35991209b3b11fc4d84d95828a5b9a43ac2cf10e936462f285f507d9363e6c78d9103f607b48134d919b1e40640f890489b1f07bc0fe81f92039363681481ed209536260db91909b070a2c14790009aeb0a2c18141dd83ba29a26b8c12f272935be09d8bba87b714741ed892299271f1c18145858d9616124bfccd314a11ed613e897e8e331ed40b887188f6b1ed46494d6d9e423de40c28e3c9acf359c0c78183031a38a26b3cc9d030205fc7174ca39ace328c0bf8e369acf3e046518e548787435470a83c321790fde73683f720b5358e71283f71e1935760fa81f91ffd354e2ea8abe9aa32a1491e8a309a93318c5314d4183b6398269ac1db11c134be2e08399232a5822696c39b08d134969af911e92f71404b6a488d92f6116c22e888d07f6099c1974d21899a46d268dc60710961f8c1e293470c9d345e357945c9a27277c8e141e182a60782688c14301ae0fe2686c5430c3617fa680d469240d33de07394da802301240084cf5825a04c40998ebc99e317bc2fc842699cf17d42f684268f1700ccb3e400d8f161f54006456187c654721a9c1b7232601341cf85612b06277c1a944db828a136a3d0c6a10f41338e97782051205334e1648aba994706046514cd18d5e5daa666c4b10b16218a664c6d328f1331e1b08861100a120265fc10b258605fc0c28e4299773e4475b828d1f0932e664c8fb6996b14447874cab819601ca64dc5090a0e190cbd64c9982a6053c52f4c839f9a41e4288907698df0324065832e98db209c28a471789fa1c5a601c04d040a01ca5fec1611fe12d460d094b5029e60b4411464b84da192a5a4d089310a4232503ca071f75183e0a882fb2ede183a57ec6cd31d529de355912525ed29c631386cb304d289e35894d90e49289631586290c4a2bf2511c0cb0659287e13e8156943711342238072941b1aac3578b70940f1b6425389c90dfa0dc49b649a99c123bfa47dc8fb1bd63f3c0b98ec091f726a40b788fa940b552486b4431887610c454349ff954229c42198a8093f71aac2a949f985a6563c1508287290127b618b8a2c93d30d2440f881d0fc61feca47817312c5279e28f909680c7018c6378bb880c7018c5c484371709278e7c68fa913bb19347dc49d786c228224e4c6d9313e1bf24dfc31915d926e61368b348b8b13941d584e7029e29622a3c5c50a8e62624d9d00920d60a3477749a993ce3bba4cdc1a12add265618985cd82a617324c7c4b12175262e9e5881c930f06b40d5898718a61354296866c930f06b40d58a1b18a6116caf5497b88ba116c1fd87050cc20cba4adc271144e054c4ad497783b618c418a821504e24a74880496f815e02b4011806903bd257e2b781db2822399c9aa80af015a3e2c0108067019204547df817f1e7d256e89a87a492a707e46ab4947ab4a207a1a2c02b004e11ba09ac9472f92472c8a58135281a2d345b8895b068a254c0e0893b16f9256e0a78a5692a7503409a97e5222e2e024a3d7c9222e04d4a068b81281a04d45b4893514ad250ebd39336826b452c09a4935af4e4d2a47dcec102e237323fec2c90d8e1bb209ad11702690f7e0ef8203040a1bfa09ac135281a0f7c5fe8c77059209b4351861f043653a4558814b2b2e03f497b81c1103a1e7c14943dfa81a04d463b86c704da1a8c30f821b0e12472cbd38ab12c7e03f460c847522f61fdcbfa8c6c826b187c10d827f281a1c24356813504da1ff48e5915f07be2aec5988bd1184e45ec6418b270c950f7ea06925704361ae48e598e712760f7cc7b82a90a164fbc76e47fda81a301ca0683ab0c3e086cbf787fd24ae258a09ac6ad0a7609fca068935038224ec09a94c911f61fdc4b184751806472cbd34135826a1a1487e4135a3ae094430f821b0472503409a870905ee565c39183e70c46359a49ac6c7059223dc36382c904da1ab429d827f281a4f2c47d881d10621e74a52829301fa532453e98f71253447c546492380de501a3cdc79b0cd1247635586af16dd246631686271df10cee1cf833b06a9243e503830d12130c5c563490382be09dc0ef48f981ba4a6a1a8c3d906a1089e069822711eb0204b8a47d981921f62477c2f72aa61a5413e8c3a8caf030c37686e90cae4f9a476c5430d661a62474c58107e510168a884049163185c53b9304913f186cbac4899806604a4060874e90eb0ca4103815e90e31b3420291ef09ca175c2ed872b32ba223a41dc6d70b4e1acc37f460f82a222543de910a880b) (ReplayFast.packedGroup 6 0x2b47dc8fd514da3cba7ead65330de14d27dcc3b70232136432393d11e065b4c6ee4e8f9d1e3fba7aec3a128a13a267448fee9cd70e847ae4e29817a02fc82f4c35986a1cf20f1c1e31fad37be840864d20ed29b61d085271eb90f0e1e18e851bda29b2146d07d20263c64820812b051930d639f868d186936560fa81ef1ff1118e7ea903882330edc92a8e29292e47c418e8647267e118c6f781191b2a05646514e29876e27fc99f4def8be2178c71483ed0a4e39aa6dfcdef1b7d39ae89e929282331b54385813b023200a407880ef1fc936562f885e31f7244f46ca8e6a9f7314a4296953c9e8b425c79dc17102de3752798c52708bd118e1db94970e86118a763c12902463aa2231c3b724aa191c23186b11e763cc476384d528a24b7a790c129025e3bb2763cf3b076e118c35892550c8e117c2788dd31d8e10c4a128f209e633cec23183b70dea1ac492a8f31284a13e429a932110a93cc6323845f1e613cee1db84630dea525c19283b724aa11847a28ddd8a523cb2231d11708c5328e6518fb688c713e46ee84d5076e4cfc2f985e324aa191c79d853508c6036411b4f3b876e4cfc6ee84d70bda495436a870b29be556442e4ded9f663c640b38e149bbb0edc99f85e324aa44f488284fb1e75373e6e78eb11bba3dea6e7cded1bba058c6e74ded9bda3b0a79dd42529d63cea7a6c3652b26255a73cce79030a3d323a9c7531fad24b6310892c9bd737ac7f943b79f7205641db4fb99f72148c18e8501076e5aec7f5d3551c4d3ee67dc84d89e5f3cbc6f58e5b0c9a393a7f2c8ed2fcd3ee61db96bb1f72148c2808fe526aa1cdc7134fe5876e58040ac4fe3816a02ec6e14fd5856a3d827e7c61b1da13f0e0b68dfe9f8309ec0164fb9876e1b543a198e09c9f393c7f24f079f9a3cd415a8fbe9967007c47843ebaefe0faa1f7c5ed050d0edea1283ef0a460edc28095171cb10edea1283ef1e0e148428d83eb073a140429183b7015e39621f7c3ef0742191c89e92930822136426d96bf222e13d442a43ef89b2445c36a83ef2dda32cc19098e09f3705840b78f9c87df53ac783941307de136438586471f7233cc31082251f360caa7dcd4eb0661392e090812b1e910fbe26c91171e0e141c27a83b307dd32ce27a8f2c8b633cbc4f185b102c2392a4e2c9c5196537be0608dee9f6b059c0b48e069f5b188411b4fa9824604bc7a44f659ee63d0c3268f649f4f19348554e298bc65e126b3cd671c51394615d82b520e538fe7ab8f3f05623d22719c2d302bd38267288e3303023822719ce3f02fe38ca7cac28b20e53d1626d9117074a3cc62788f2c9e0f3cc428d85011f2a3c1c78294251e7702b442a4f079e62146c29090d51f2a3cc4280851b1e0e47c47a24f078e163c1c4264f3189b23cc479d4f9b8e6e17fa79dcf3b1f2b148ca754f859d263ea40c58f649eff59dc4f7485d90ba3eca7bccfed212a05947d9403d81a200f27b7c02532e938be79789e302fe38bc65f864d1ee53bd60b281611de93d8e7af8f831e6a06347ee4e199bfe38643268e109ebf3d7c7d181871e513d7e0c193a289c3017402c84e09e1f3c3c7714f5d92461382787cf1d0c9a3c3a7adc1811d0d3cb686a90650c9a439a783d0650c9a36bcaaf90e69cb339647838f2c9e8b509442a4f3ba84a2132798d11709f53b1e7f18f7f1d8e37c40b384309e5b391c0c28f289e0f06040bf8e389df3032c01e484d909a3fb2728cf2d1ca2062c7bd4e4b9dc6193478e4cbf9c963e32426c84d1f65215677c8cbf10aa4b0a6e9cdd31fd916c64f18f2f02c23c3a141c5b100e5091614182451e0e414a797d16d1f8d3cae73d81651c853c8e8b280a90bd20094cbb4e539e6206447294f219f4e05fc7b148bd8bd622f278fd54b1e150ede1f58025076e4fd278bc16f1f353bbe7778ef09e23010c7ad4ddd82c205b46ee4f0b8bca17d41f44eaf9d5e3f52783c247203538de54982a49b9b2cd421d8b389adb38dc6ab8dcd1ad90dde3218c6506ed37d60218df49dff01c477f4f0580d6019c26f4f03874a172477fc06d09bd3be665f8f249cd74a4c1f64de19cd63f8a6e9cde11d6a058c6e94ef1828e0b6a38cc71923353bbe03895469dd3292c55282fd14bd3b765608a6705fa294a76ccc951a650a0e141824499cf58dc6734ed5825e465a768c02303a93b3e112822d0bfd3b06ab4809e9d7f3bc40b08f949d7b3fac849816f1e2d3abe7e0864d1fa13a9e2f4943693ff178cc6d43978c8e0e5a218c64713fe10c421b8a6c872f596cb144379872e0de2751c1a1189937b60b38dec851b0a343f743ef8c420fba74dc6030d3e55fcacf4c6b82a632925d5cf4520d60aec8104b6d845e5c625b5c64716da165c5b543e597560f9463548298d5220a2746c047008a01047314dc19b823a326fac0471be93a3e6e68e9a86ef0ddccbc4dc181823702746cdc1018a02f46f64e899f6a05fc7b74e3b884a0e5c71d4e7f828e082416d4e77891e16226b6c3811d1d32766b68c9c8a3317ac28c4e6b9f8a19347f54e2b808638aa71dc643085210941dc83769c6f030c1c78d569acf030471b4c9d993a359c71d81911e3d38a67148e369cd305fc0c38fa09c5303147144763811600b21d3c1f503fa3ff2053c3a70ec6029a715c045008238aa732ce6d1f1a062c7a14e5b9f8e39b40c28f429c97)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xe64b5a8c029b1f07ec6c74d9180020d0c6c84f9f897e4972792c4b31e493d4e037806708cd3c9625f8bec9c6b38d47418f5303163e7a71acf251c86063471a4f559296600c71b4a05940a3fc2799c6611e653c9e4ff96db007d39a68278e7d048240ba4ccce6903062662734cfa103123912330cf551cd23c9a2acc0d90cc2156207fc12d01fd3f667c18e57031e3f727aac18302fe3d526e5cdcb1c413e5e10d93269ca705447cb49378b2e24da0c3c1871ca63f62774c6a919a91d0e77487431dd20bfc1808b38a1871c1438086b32b5522b630d88aca18314248724f339f020634799403f84c6185442d82372e5200fa539ca79148a0a0453950bf80de0b6a85ad0951fd33fb40b88e149e2b3fa40b78f14a15b3fb40b78f18a1270c2c84945838b062aea849c3151459421e17d8ba29abf357c5a182ff170541e6a0e8a51157a0bf4532506b81a65472830cfa728bd41761c290c2a0a70c2c4df4da38266368a4f6c31313d940e6a40868d223940de6af8a56a067080cc7443fd87fa3232809ca6920262b02813c313204d085e34e8216a04f0c6c5755025947e5c3c5754c7b897e31ea229c45908a601ca810c21900594076222973f311a17cc11297c48397072c0704f6f8b7a3dba80dc615240140068008ac2a03317a42f886689fdf18f42228fef257d354e55d8d5314c9405e7db8e1702ce3c6a809c5d5158905d636f8174a023175452f4fa786263e9a7fbc1fb03e607b47fb50099c4a090476f50078c723fcccc45001adc229aa7fec5ed0bca4f043314ffb8c765f127facf6930ba3eba7e2cf611ee615c479f4f25831e06447924763a6ae600c0768762830f3f140c381851d053f167a981891c6937f61c08387215937c66fe8fc5017a37c26fec0c1017637f27f9c3a5074219aa427c6c10d46213c91b4fdf8c263f7a18bc3170d9262aa7f7d735084d3d1e9608c9c9073054441c41e197aa3d1c0f04fe58c5a1b24c1343cd879a19a27efc3f30cd1367e9e288268b4f169c6cf4fd5814a25da7e9c31524053f0e3048d7697531aa45d44aa384de05dc3b88775227222245514fa786362b9a7b7c5b32e92314a7aec6092f193d1e5ea831116553d166b289da9e5f3d147f84ef980923be2794c2b31dd93a5e7f48f69030a3a5a11fcfdf047e090c7334f239e02382c0b38fa29e2f3c5c791818d031e38e2791ce4703223ca278bce871eae062c7d14f11951a2a242ea8a5a9e073f0c7714ef59a3e05fc6844d8f83ee07f46c782a91ff53bae88b84f49da703b4a6d4ec7a14e3db40c88e98890b0e042424da79e8e3f4a648c1291921339e36790609007033c401442999ce10a21d3c1f9074d25b609e932286a304a46d341eb87360d420d9c1eb03650ed61da98d6887318f421c45bb8d1625b21dbc5bb076d095e022825680770e8401d4e6b8d3e542a3edc6a10fb5121605f84849c5f18948a04e1394c616345e34df59f7e3cfc0c28e669bbb3e9c84d4dd58182030c82e45ef808e3c42216c5ef0bf210b2659c0d708cd10a62fa85ed085127064e0830999660c245ed4cb393822cc244fd555113d31967d78f1502c23fa244fce131f5e058c7f443bb9de63bac1448ed2876f074444f4119804606f443c4039876e4f4401c8141023249543218f052ebe137c71d8c65077602a2536d30d1fe116769868fec86f33fb470a81631f6504661db80392c220de408c96af0b3904661bc811923e200e4bbc84d90a52584442e4803aca255421bcc11900720504baf8647076e4f4478183792d5e58447174379823200e40a08647076e4f44781975f06f11c9639287230cfa200a0aec07f01ce05721f7c2d3066104661db933f0e1600e436a83ee8073509408c83b7007255547ea459da3e2328a1f5cff31dea3c5c75c43e98d62441201cc039076e0c94a4b811907e20c94a4c852902b2555442e40398c8e00e41db93d11e065b4c1bccddd07e100e653683b7267e17c42f18647023249542ce80cf028a06bc29483e900725d1ca97820b003e08ea01cca6d028a046406781af076e191c92a859d267e17c429494970daa0c8c2f183e927a21b8401c83bf06f255541f54a6d82320edc99f864724aa167406781452cee06bc47897470a52082c79643eb9bea13542878f0f0dfe379c72590d70d660fac1aa81e9196522b60e6856c8e872ef417d8b668b3b0e84296954287d73a14bf083c3817203147364119a84a0f0c08c83b727a2136478283eb015a02a43218f6f26810fae1f5811909b214a41db8fd48b2719f439e43eb876e0f0c08c84d907d61d0c9e8853508860de46fa9653023e5cf428786471e06625c2ce8e8f13423fc42c981fd1fc6355a1f5c1452da60faa3a1c53508864c822cec033006237521e1d4250785164e2ce859315690f0e1db93d102320f0c45686471d8e29b4735844d0e864dec426474382320edc1e193d1115a1d0cb6a4ec7876e4f4408c83c31adb48bc34486430e1638ec7828f22915b190cb698e3b019202a401283bb32ed0f0e08c8f2f0786136428786471eba0edc8f893d106f23c0c6dd90d71d0a37d47138e8f1fe20c847638e731e8a07f44568d6c9fab389c3a1c74319450f0e797814501aa0f0c7dcc529035d0f0e1db8f2f064a4f44a4c81450c8e3d748f883790232137c1ce815907853cbe1db93d10232191c26c8f051e06) (ReplayFast.packedGroup 6 0x1e540ea4e4b863a4eb2711c61d071534a631e85ff080e19a266dd679192e34a40b98cca811b02340ab4bb7ac4634ca30ed69f00c2187489984f519b51876725921119b64764030870d063a0bb42858d6709ea452c1aa84f30c3a0ecc1f683eb176d359e7118d669c97591c75d4e2ba2960d52711c70d063a0bb46f2d73f0a15359ec1c84f699b73cec85a4c3b80460064010821d1875336630a863b2fda034c13249dda06a39447ab49c9a00a3b147558eca921f5f1c33586392d812426037807105b523a634286f903750f0e6af83c3204916c61ee845e8aab02bcca080ac885719ac2158668898f4fe49c643eb881e32ca1e1c311204e0c044844235846a5f1a09cc38f071a388a030c15900c20f0c193838b00c20f0c1068321064e0fac09c82da87d70564aaa8c9c8787131c03080d512d2243c1f583c30b624e342aa8ebf229643f430f867d0d06069c39d98e1095645c4474490f82b215542d889c907d6243c79145b1898e018406a896907d655540ac8f168aab018426380d506c5131e19583eb80c20c940ac838b00c20c9418f87371e7208b466d87228787098c03043a7864a1c6207bd6c3076646647f74061874e018407b815928121c621d3d62700c10e2e6f29118868318ec31e850a834f13cc391406181ee069c030940f0661069e0d380f702b213d46f641a7acc20cc207bd02b1fc61c2c0ac8ea12aaa43f464f95c90c3e452c341868509e60f8c1ee83d3013a026c7fd83a72e720cb47588d670e6e3b3472585ff071643b42d883eb043240cc55d838f052203dcaed813921ee128416d92db1d1a07a42aa825b034e131c76581691ef903de75883eb071e16c46b380f71c5600b41a0966706a24b6c66c8554874f3f8c75095c909e60f747fd809d07a60f8c8a5861f193e5554815870b06620ca4a0792112e0a25a40d787370b96047c2ff838b21da0e9cc748e2b06b205647c298a307863994b10825b201205a44ee5087819e5ce2750cea1205755540ac896d227e39627f1cfe3019e5ce4a464ea182b23a827fbc021020d3f8e18f832c9e73056479c4fcfad3e08c40548fcf22c933667fb825a989f04640ef49c999b2313a170c6d9094e15fc254804f13920b827efd72905b53f2636095b50dd93e6e64f861f2e8e02027bac38d24d645b2030d14b00c1392e10890bf0b9538c67258e309e1300cc01b8f089e970aec8144de59bca534c7c14de582ca05c46f24eed9dda41ba79dd94722293bb67e6816f1dd92eaeba58eba9073085441c4b6d96da2eac7a582b52055219643289d90e093ce627a8f789d8b3e6c0b48f829d773aec0f14ebf89ea445275dcf3b1be605cc7654eb389ea3c52756cfe3205e37ca755c1651d713a8627a8ca99e323ecc0b4909482c305846544ddf847e415480f82471cd9376636c972d0955374672890349b9363d422a82358c7208d46e3c5eb253d08d63358615046a3f7a67ac383071242ba66dc709193e270606889c099b333640b581731d5933666e481691bb12db65d582b305623ce24e0d1572fd923d606988f4932312a42bf8697141d243e4e082c9121d155675d899102ca3aaa1c5ccd90aaa336c5b6435186a20e2a601d101210e45aa2bfc67d0d0612a224ac495254d0e2e6e390c9024e3a821acccf52166434c1c590b082c7300c2bf835882c305846e881631d6505860b681611bbd3aee75d8f749d633ac475f4cf5871a42da648cc9119ea3f24095812f1d8942de1c3838f216d42ce1c48391216510f61c6843d24d245b27e8c4d309a201ca141c5af05053afe75f8fd09dcf32546944ecd80b6016416d4d839b063b341448ee69d7705a475d4f7b83760bda08cc1b702313b0e64f915a9d633b0c0b2816f1d613b0e7bd81691d8545e6b708aeaa2df5b845734b178b22165c58b41138212041ca768112a2db0e34264516ba2022d528aec38904af02dc12b515b8436187c4ff8ea70bfd455e11283e6a2a304f49a9405f8c42017a62dc6cf18b531b69e28c6ca29b01ac04f4913adc2298a155c2ab122621bc2e891b89317262c88f4d4986b60d846a451498a1e19fa8a2c21b31be44c4c7893268ffb1a8c3fe514189e65722812d02506020bfc5635137927644d6bda81d4a25f1acc2dc9382a25b13d484a512b8d3a1aa45ad51278da6337a892c69d2ae5217e33897968b9f221c35485950b9e217a74dc5971d35054617d8150a24312dca8641518d8a054288ccfd71c0e058c7ce472f8e5e311a88ace15212a05cc78c43e587ca5fda885c9ef07dd441e36086cb175d440e31c85ab1f4117760e997de82a305442ee911ea2030c0417f8b36a1eb19f487e4439ad86466421c42a384da0a8a878d845055a5312876c62116da0fb2874d11722bd437632097e2a1a31a3438050ad8686345a838c891111e41c49e545dd84de1a8c2ee47478d3a1d1cc7e50918b163402803d0070cd14126b408d28a00b3bdc7eb81611f393e3e17f958c9e67493c444958c9e2b42b484a40a79e2a4242020c041014d3b96443809127ad380600582a51b1f1a3437f4c4f9c023b940b38f8e874f0e9c6c7900503e64122626c1a5189a313a6eecddd20a934961b08d248cc33ccc3308fda98a331449a8479780ee1e5a864c3511b8e3b12863c03327fe037a827c1ef03f2407a817cfe30166395a0dcc1b9127d3e8613198649807)) (q (ReplayFast.packedGroup 6 0x271c68140518076000402d804f009a012c34486930a8a014460981650a4e33fca2141658002014434986891826016402e803b09be14da028c03b0002016c027804d00ba146c28e8ffd02ca4f944018db91b0a08a4028962a82cb35fc01d805b009e012c2a18545136e27844fb8b271a0504fe01d8695034e336c11482a68003327c0004053807617b42f286651a4e00ec2f685e50cca598a000c4f5000214746da4001938a327ca4e800080a334dc0b88cac800317d43fa96890fea0fa4287803b000200dc34485ed0d2a1a3c2a185e50a8a1a04029822f00a208a4068816502be335c09f85490cc6592c5db87510212041c0378021013e071c1df847d067e340c1f2962b16e611041808d3e8a9300ec9e0806f021105963fa961d007617b42f285490cc6598c69b8d8502ca34722a4c7f500a2589c13f85430a9208a411780530bee0fa401d85450b8221ec3f740518bee1794b3a805090d700ec2f685e5290517d66c884f880a300ec2f685430bca151433485c127e100ee2fa803b0036554402886950a862c5488e801d1a7900ee47385f510d6051458a80d7074201cc2f286890bee1a0401d8d0f0dfd239e6d7886b0bea1a243408aab1776239c37f4bbb90d617d42948aab028a1a242f685e50d021bfc3349387035d2aae2fa83270df617b42f2866300a200041a1854327ca2aac16996571a9d2c562fa832716292ede5db81fd03e2352a5dbcd7903de35622facc970bea1a545db815f045217dc9938cf2976f325c2fa8cf32d2233a2401c0010686150c2a28d4f1e8917d643588031b5e325c2a4869519960a9c11485452c261794340886b041a1bec0a3805100020d0c34485f5176e57441f6803b177633925dbc6810bca44145db84fa99cb15146b288be999721ac37d85e5192e5a44340910500a200041a186950a860c849f68d851a9e5af2653c3a10a4e438a64bc331162b0b4cb2b8b14976f21ac4e2c51b1b69071e00080371a761d4440987851a8635540e38da88fdf351c3f78d5a845f52f411743e980020e1c1c48d9a80a321ac1f4814500a2530c028886b07d251ec214c14526450fa643583e9138a0fa4214886b00a2348cb578bb6938b5abc64a480385a653b2214c3e90d121a0421486ff05a627121f4c0510bca0fa475944299b6a10a40288001068617d42f28c9707da0fa427d88031db1325e4358141074a1bec34485ed0d2a150c2f285450d022714762803d0cd2057c10592b8938b53b4435442999b621acb1b80510d261794214849307d2214c4e284f51e3d10a643580510a0e555421449c590d60e9434485ed0bca1a04b3b96d9007a19a49c3951d013e0084b5889c490d721ac6954bb79b0234ca435c7f50f9b0b4cb1344418f0a1f34220405180a236d2117cd31024e33b209fc045008633ba028c22f00a204fc28d886b1db104fe34486810e02325c09f8bb7290245da64bc051045e336a028c05110062eda028c0510a3636ba028c051176f17dc5db869505ed014634086890e022edc2fb869505e20c84117805100fe5a1434486810dfa1a54653911d2c852ede3408daf0d12146c3808bb7192d329e2f685f70bca19a49c38878992f056411790492d02342c0b48cca80a31a242f685430a8a1a0437e85390e020e8c028906b31ea4db264acc951dce325c0b58d0a976f5204b13486b976e200e34486812d5e0a36bfe8700845f00041a1851f0a461494785822f100636942388ce4845f148c34086890e020a3428f8159045e0b4cb30428d8bee1a5419182f0845f3464653816719c9019613180651ff63a8a032cea30e1618ec43580651d7e3de2032c1a70c760194146992280cb18ec385815d305e019411497c5045e089a751cea3034e002c38f84f49d8b006c02c81029d7f034c1ee8bce9d473de4435815919ee1c34aaa81a704ea002c78a974b0a12142c279849b07a6632a6b3c12704b5272e0ac951b231d21ae131838b10d60cb24e3c1a5138e163c4e5486ba16a359c0ac405b80ba016c4354d279a6e63440d08d269c8f18ec2154de58c7a1044b9a8668893b128c24e89489b1b0fcc2134b0da136144485146b58822117a1e7c125025e3cd21e6c613079a17fa197c4c1065d069e0d38c9f079e150c2a28d8531a22dcc18083e4879f17b467482632c8661920d3c061034e53a427a83ce8c3b413c6c6457d9cea0626120902883073f640c481831c8d0f3e0d3861d195225b47bc428d8e1a41ac10d83ce834f187403f80610e1a069ca0780cf31e2086c310828d22961c8ca6d83e72f4609f42be91b0851b13d4146457d83aa0c9443c428d80c2187403f828d063a2c349f6428d80c21c3430e81a7242263c410d86b51bca18849918145210e503cca395551d46158c1e8909521aa3a6483e8f1921be0e3405c80330516368c87385c92a4e15f41464de587d60f3a35ac0610c3a069c10d98f10e1a1ad46f24ea3a452142a626ccf71e29069e30e80612aaa3afc762914b281a04d487e95c90c3e19f434194db001e5e8c2858509034e03b490498c3210622542e0841b0e9237ac2558c4d1d4644ea762c61d19ee3aca75fd8df00c218746b3893b04c63c548b383309c47009c083461d8c3a0184898861d00c2388c758d40f064a3a82755ce9f13c6062c7b24c6fad4e31ba750d5531ca327fc7284e8da3ee1422728c2311d4e) (q (ReplayFast.packedGroup 6 0x2b0a172c4f90a6e1c3417286130b6a55dc1a58a1713790d2e00086130a1a03dc31e9157257d0b9627c80e10a6e003c29b856505ca13f430286a719aa0d164bc8a8c85cb14dc286835f0d4e1c3466a8a9b14ae1b4c1368621043645ec55c853d0cf626320f0c31505921f92070c0e10a6e0d1417281e10a02053c2738823249e1df440e8807103e1fac27f834b029e1fbc29f917883c3140427f831d24820d2c0a784e7103e1fac40e880706ce2fe41ad88230efa07841fe434b984a254460742e58a6e14040a784e71046493c3be881d100e207c3f584ff28fe0d2c172814f093614fea178b1d17620c54a72449b95d64094a0242e597462c0c60182e4869751fc0a784e710461df440e8807103e1fac18e924106960d9c5fc835b07fb029418a8199022244c45ae990726aa03f470e436796163324592434b89ce20743d38c0f16aa2c0c48b8c1c868b038429b834b07fa648c0ac84ff0a020d140058366868b053c1a294230936585c8f788872ae9126e18a8add2dc22c021a2c14f0aa2126cb0b881f0cce1fac5fc835b2eee0d144cc449b8936053c2738823249e22ec29f4551829e1544b0b881f10461fac421924f0cce2fe445d8d4d14c60d84c818bac8ccf208c92788b715d2254456f45518936154455d89511815154630286670a7f2e844a88b9689372b748a18af887fb14dc27f831d0a02053c0f087cd1f063e8c7af8117030507860f094608697038429b850128fe13fc1a5815906cf15544e4434b829e0c7437b81e10e323e8caaa818283c3482c7f540e181c206ce0a7855109cd0676366948929262c02070c4f90e2a06740f0853709fa0ff4000870d1852447c40f8843103a0eb464683bf0366002c24e827516665ed424d97c318a203840ba8c850527076c6fa40e1991a322c07087f5190906ce363879f0ff61a845c1922b302a345c164826d19be4c0c29f838905260d2c3e897b504361e2462886b90366333a070c0010dbe1c34005827512925ed461c87f101c2126c236960b29b6161ca9383f2833b1c540f086d908fa143c9e98d21170648ac61486af075a447c981881f103a208c3f587fb249e345c5c186af04da518c0ce8bdd1abe501219ac6132aed0676386838924561b840ce84c9101a1f5419a8bf916650cd619a8366833b000408f819d2d8a3b2a38ac1e10a6e13f44e286a7029e139c40f91ef1086221cab993df289e622438a800f13d22d5c5b88ad904c656fc052833112be2dda4f4c9e92b122f224f4c00100161c3424e82752f6a126cbe181751c9e396471389e905da3f84993816f19ee358a4f4cc27183e2c14bd59589183127160f093d3029e27141e384e723de221c9ef944f16e127160a786a709ce47bc4439573289e2df24dec263226e0b5c1984549ac2e46742ca41e189f207842a449b790da195a2a4c5370a9226dc0a789bd188e139c36091ef31da2c2a4dec14f0d96139c8f788952926254459749b78a1a1d3447098f7157515264db854912e2312a4dbc537136e1434c7b800e8d131a9c99294b483c3000427c85370a1a07843098505257e18f4abb915701ed078627c89c5137a27a434489f70c4e07824f4ce5f05a61c142c589e913ee189c3168c7c93ef053c18c897d28ea2ec24f4cc4b17ba321413881110616558c59949bd8a6e14341af800f0d12189c4de8b5d0d9a09b48389146937b189c0a791ce8d13312c5c1826d0da6053c35798ef09ce201440e912728ae31e49db8c8486bf26f481c8e5f29020b4c34483ef2b1e0e7c107835e93c30c2c8a149c7910e3e3a4e2c537136e003a4dec3b32072397c1f786892ff64764ba88cf72dea36323a6c6050c4e053c3a649b797e655d24d8d923001d26b619087049287000431e85eb0bfa250a4d3c0010e1633624ccc6db0c7e45a42c493a130fd0cbe000832e92873794213480190022aea17cc54305f1245e136898c91df2a5c4eb8ab491cf297417e8a4891c31b0434e90f929690cbe1978c9c82cb185410d8164911b482c713487b9276098c10d8f7b066121ae89c88b690071a74ab98883106a43c447047f5b2062cca3f7cbd9282a2cba2aad6890aaa39623e6d20b1c4e31bc9a146f7ac221bda2e2d62f0b891bde71388d51ec51a566e58ec88d271894c7f468fa3e23822344c7cd0e091a06a428a9a8cc747c472c45f794ce0c4451e45f5974210cc5c845ed974a10cc5ca45e58bca26647c0818f1ca917964cc8fda8a933f2c6464545861629aa2a1c68521a1138600086f70981060e183818289bf261c4464441b122245a1f5d39930c10fa629283ea86eb0b1c718433f812240ba174c27105d108be1c08374838f15fc50341658e1a23ba09fc6a72bd90176287894280b705bc6ba40538c1627a2028d011034900060008dae8077112c28640018002016402880571f7200ea028cc9f00020144029805c807700046bf803b00b6013c026804b0a8a36ac6838d651b3a365a02ec03b00b6013c02586890d26150c2a28c1309c233fc4de89ad1362163c6d9405380ba000400c80532d0a04fa02ec0010076150c2a288d1119622e445f805d0d3a4f7c361858f096257c209fc0012582325202ecd7f0076016c027804b0a86151445a88cb117222fc2c78d0280a7014401d800100b6017443581652d1e04fc02941658076016c027804b0a8615146bf9633134e) (ReplayFast.packedGroup 6 0x267c03482073301067604a84ef033a147414081590e5a0c244fa8a5886131714184472d82b20e2c4e496852f923fda140c19d0a3a13bcbe4914b310a0a049cb45ed97562722140d64729d106762778537033a0a0418485c528ea29622e2c5c523fe51dc53245c58c4e171436091dc8b8b189c88b8a6706261b34c134309a22e29f45618abf14d6054cbf2914b15610a0688b84ef2f9204d48a5800f14e647fc09a86271041067629b84ef033a14dc14083090d8217b439686350b8a3e9c57c45c5b1fa223c8f085c48e5b2b6c307c14d28e517b636085ed1f4e1cb22f6d8fd111e478497c430986122e5457b814f061e139c411924f2f125f245a6430985020c245968bd720c252d410a925b00a6452c63943098612053c1d584e9103e207441187fb249e18ac303860f10be2ecc27e85ed179a2e9242fd3a913aa2f24c868b428c1f0854a5f867922210c260a797e522962c7a140d11715760a041848af3172252d441191ef249e2254cc594be8613445c18491170c0e0eac0a784e923de2254a4986752f32441c27e85f5179a2e82184cae906260eac30797c915a90a066038b3117b6053c1d583090c0e18ac10a885f303d06768a584ef14e213f409a97c9222e067414086350d8230ba140c00f31fa223c8f092f915920a04578419d86322aec58a8b4b033a1b341369070962b1b34313982694e313bc09a911714e22c0631a86cd185d2be6c53872a94e31b34538800f0c4e2be462a982715dd2be6183913128920cb4ba8899c94e30c6455d8af314e22c22555d6e1145925de54480a5156a299c4bb8a3c87d70fac54b49bba3b226ea541c31d1869281e9bd865493f300849ba49f7ac22328a22bca9b151a258455c43dd81da4bfc9ba92d0812b06f4070851d0a1e13e41df844308ae0f747f890e11c2e04c405d81a90efe1d6c04a971b00ea02ac74e49f582a63eda000c001187523d600088f4879b00041e640f7800203da4f4c00130e901960008064938b00046944495800212524e0c001138126c60009150935f00049a94999800240720e5c001039526360008ece92bf000480d476380021d8a4a4c0012ab124b600097ec924b000449649178002386a477c001180123ae0008d1286a700041a948c3800227e2113c001044d130600084c0895f000425743d180020f4220cc0010831222e00095828feb00044d745bb800216ea143c001050d1f960008bce8fa30004ca647cd800260023c4c0012105022e000808a8e2b0004b9f46f78002252234cc0012d9d02060008080881300042044681800254b233bc0012d91105e0008416852f000414b45ad800216b2333c0012aad17fe00088ea8b6b0004aad45518002537229fc0012a810f9e00083e6893b0004a7f429f80020a7a24dc00122c903ae00080ea82030004080446f8002461a1fec00122f90b9600085fe846b000434c41bd81c213e428e83dd1fe2385c0b8909682eb0b3c1688b6281c303840ba81bd0a6e140427f8a8b1532447c40e8823100e493c11a8a6902a60b94a428ac085cb29a4a3f8a55147e0c2c10a9338846b14dc27f8a990a022a2c18e924119922ada0dfc35b17f106f60ba80e10a6e140427f82e5037a1a9c9a4878f037e08d21aec69d0d8a4df2172c53709fe140418e92410d4e4d2440282e506ba25e430289b086bb29fca428a8885cb51fc23b800f0c0a55cc8f4888314fe2a145b28a46837f0b9431b80fb014a0d6c1ae86db0c7e4904bbb8589060e00ac01381bf03ae11bc127849b22d10d761ae88ef07d75b8452e41bd82ea14dc27f850101c213e4a3f86a7046a447c40f88230f26493c00086a7046a1b540ac870b05ca18dc07d80a506b60ff41ae863f24825ddc1f58589060e00ac01381bd03ae25bc08e810708de0f9c12789f5093708540ec43fd94ba2924185942c86bb0d84bb58a6285cb28b4bb58a32846b296cbb58a7e82eb03840ba8235158a51d4534423582ea038427c82e50a6e08d49e6947514cd08d646988d714d60ff427e8a8d02b2054c1d6911f103e47bc3c987eb110e126c32397c704c629043118639046a08542cd8bf9014a0c3c7a780131572545c061835d086a093c72081ed1acd126eaba8abe87fb29ac5618a9b096e4cea172c17501c213e429b82e507fa184c2da95770936285c27e89ed093a62ac33b86c9149e230c531449d94b628c45418f5d148d126e282834a87fb0ff450b84fd0936299452890791751126e30291e328ea296a1fed85906cf51d452e42e585ca2afc28285b5156218241b3834a85cb18141728a9b06cf285c27e903706bf35dc54642e594d61a9cbb541758e1a038427c853702ea2b141728ac10d820d7c2b28ac506360d2cc55888a86bf2b045628abd31fa2244447880723c2447c2738a8b09fa2a6425b89251fcd0b9656285370e1a0b9430995770696159455b84fd06361b24c558a8a85cb2af431391470d9a0c6444798ab23c22a2c2728d2106be176ccae8a5482eb13e407085370e1a0b941b38565069613f41fe911f01f647bc1ad88950aca481c849853709fa15943538ac302ea295cbe382c904da18e4bf98ab882eb00042b28275093a5f0cbda8c5102ea0a4c55c434b8002184c286834b07665cfc31e92bf1fde56fc8ab858111790d9e007860512f20ff427e836687fb2a249e68a8c86cf4d2440294650d02)))) (q (q (ReplayFast.packedGroup 6 0x15d45758ae922962b8c2c7826315ce17046f5975123e24c6c9888adf00722b8425d98ae8aeb076c2b78005064a0944183829301425d448f8824d245e162c20e8fbf1f8a05fc7c542c5863a0c940258049009a32241628a6305262392162c321064a0c1c5378c8904a215d43b382c52dc2241a3b3d6e113f90b1610a82710da2076c318896b0f221e3c3d3910f058a4a8402680490ecd15d61388c89009a012488b85751406243436881db0c6208544b587910f1e1e9c88782c525421d9ec8e818b1c9115d617f8a2b05fe0bf436a86e104e2012410a8aab0da24d940ed863112d61e443c787a71082443c1628575254204942c581fd059a1bfc3d6800b0ece30acc25817f1bf52aae64488be94df012c19280490ea525269668948947f472c14041bd8a3e146c0de496b86560cc418392a890e7012c96a46e58db21422332c66702390ffe01c947e85730ffc15c828117dd0ffe53783f117e20ffc5f686c1170e0ae45f786e52f922d121ffc2b9222e2fba1f8c2b915562fba15cc665170e0ae417f8a6e857319945c3827106160fc45f6869d05723bf453742b9857218243028be72b122faa1f8c2b907fe2fc4a3f83f1147e18245f343f187e20ffc5f895b11aee2f7a15cc2b917d618143328b87168a633457742b9968a25ac5f6887307fe2fc43328b8705fa1b6c5f482c905722bba439cb4507fe2fc43328b8704de21cc94a496b87fe2fc431d8665170e09bcbd68873860e528c537466587fe2fc43328beb063a4512434c0a5062a3502332c66507fe2fc418e924117d221a45f68873058e0b245a294611296039c4e54873af962bba434c3f107fe2fc418e897b0072525c5ef8aef014a0ffc5f8924117d20fc44b581e5062a076c730977d29be00fc29c466587fe2fc434e86a917da0f245a243ff94de0ffc4348b8687ff0fc458c8beb04c6185449d8f7703822f7c5779489112620dc42183ff0b1648f4bde8be90b4a2f9a1ffc3f11eee2f7ca4488930fd60294319866b0cca10bc31c83ff17d2177c4394b198e9a29ba4cdc03f0a610fc653783f117de13dc4cd8b8715930564564499b87e2266c18e84f715de0c548534b17863a326caea499b87e213dc86043f195562fc488b8bed14de2f941f88beb0c4e266a1f8d11717ca29bcaf081a703423fc41f88f2521c12aae88b8bed281a5b845c34a41994200fa51fc96b15ca00e45f546eb8d821baca2d4a3d86263f9251cd40d146628e251dc8472ac61d2c0c5824e9473076487e4a378b163e8251ad6e1156928cea0a8a2c901747bc3a4880b09ce4ec428a4a31a3de43ca516ca2b148228b4ace95e4945728ac5558a3c945728cc98d8a310dde28d45158a3b2b3a445c98a8a3e945728cc516830b04e2228c31d8aab147a445c51f849705fa28acbe38a7301ae2c52519ca2d04e21bbc51a959d1466044451b8a3d097628e4a128d05270928e651b8a3d0dde28d451984bb145a09c42b2959d02b2054c68a9384946f28cc3778a35145a5674cab853b0a7a28dc04b8a388ddf1bbc5198a2d2b3a5daa377ca2d02a615940ac86ef148213fc7db46ef945a1bbc51695c305fa28ac9e985d51479216e131885b2e8e1f92481d2ef12052c56169927095f308fc82a4af3864e389a4fbc9f718c92bc65788b271642165c5914af196362c5c58c4ac985fe394a539c00b0db20b4ca4086ff09a6314a538c21d20410f5e7648e2103023ada1e5c3d707960b92505c1531415281e28d803e93eb1f2c01f851b1e0a5094461490faea20cc21bbc66b2dda0cc2012c0ad0152009404483769187281c536485f9fe6391a3e5c03f099a509442f87cb09ae135428d890f0c0a00e435384b1118627d452b8a9b04da044467e938493eb1a9c4b88b5f01fa63642ca48c38e1a0fbc4619727040e54946558ca2921f217c2abc6cd0aad217e3f4803f0a361f2caea84cd10bd175ea188585100a175c8dc485f8962217c6228971157d217e366885f152a6254583485f896225c42c286350ac920e65d68b9f1a4a298a2a2c9ed0a89208618a90528f9700fc26b84d513de1f2c01f84cd0a3650940ac88212b62328c99f85f32a2e3eb2410c03f0a3605642669425063e19823f4c03f09ae135429389e50cda1bec19847cb8e1e13e2396c3710f964ba421285e900ce126a390cb0b15d6334456b46afa5d20e54b959301313917d63638b608b8b397c531424982a61a9c13782fd0e26005443e85df185906fe2c6864a833b13043804095af922cfa01fc095007e1714bcd84ef033a06fc52c91172dc229e20dfc19d037e4934411924f02a620f439041bf94ca445c53386a1037e2984c868a4304da0b241248a5b08662f343904249ab6625ec53183072fe61c820dfc5970c2d0676be4819d09de445c0df824905f643d498896e115e62f84185883884935b845a541bf829e445c59a89b917221abc87e86c712a219f434198ef170e4c443f484ff30ee2e140df8ada833b13bcbe4819d029e4bdc411924f222e053c18596e1107a5e2456a419d829e4bdc40e911721fa19f435b9311033a2cf455d8bc30a7660520cec19d2fca2e6c1248ae2833b2e842fa8bcd15d100fe04a819d09de5f24308911721fa098c35b83312a2a00fc12f899f00465a148a6890e8b8b025427782808a3b47fc52c430984de03f4b2f4281af6a187c10d94e92b2e) (q (ReplayFast.packedGroup 6 0x47c4192865524160b14041831d197109de8f8850f0a0e0564651811b284a01bc502826322e509363dd87b90f261e9ca268c0f184a2d5408885f48473528c5154225808209c418394a3282a28aa10ccad3159a4c5498d8aca839b199c9454025804a38ea083c63b020d052698d85010072020a083c71f31ce19f452040818896140429a4065899a00e2020c06504c6010488b86d5058a0c8418e832504a20c1c130825d010256c4478803f01061c0438289eb09fe1a6c359858b085e28841d19619020e05245758bc716822ec4315853b0c0609b4369886110ae194a0a4c083043209dc0a48e232eed041e5d68b3d28762e7c5e186d30a76262a040c25d04c2445c36a80811fa24c6c380870528de1a6c359858b020e2f545dc8b3d1786320c96d82893279041e2c5931b04a2041c5de8b990c0a1d0c6bb4107a636041c575993f15b9041e31591c517a22e8a040d1170daa094404080390e021c1434d86b30b16041c56f8bb10c564712083c6d30222041c5de8b39176a1814136853b19be269442888830f4a20dc160978f13f5041ea1a8809100a212c90b957515d62f1c3158cc281032b9c5dc8bad167a50ec08386d30dfe1acc040410782221b4c2c5956314c620ec040cbc3286a2694402406584c6010488b86d5058a0c8418e8325001651fc37f83a50b16083c130910b1fa223c40a0803905422f545dc8bad0382074ca1a8bc30ae62022031d3d10c7e39da020c26300ca0c741288081000a298c0208062810700fc2994063a086076c5748ae70d3a164431291c480831cd439b831d0102298c002832506420b14032804100c613fc28089f50a7200e41124063864a0c7419082c500ca0c1c04080050e6e1cd4020826114c61c2c03180832ea247c405484af083a008430d811d0b823c1c7e2811102fe2b7c0ed8f8a8107298c0e685690236482c08e806f00524a240418107207907366fa81db15d2200c573406394c61c2c98d91f100c637d40ed8ae915c22b9c56e869d2629018e8f88a6304a215a425080630b824a2430d806f0ec60454972866703b61a6c5708ae7262a2b72031d03d020e1d8c310861b00c6243486c86e720ed041e9728c870ae2076c83a86e715d101061308a630e165d0cbbe81072d1215a4648821922e2010498d8f5325fe04544e481cc808315a481e811b2416248c7a992e5190e504c1fa81f10ae2076c1c8898d1d22010470742198e1613fc4fa920b023a3de40e6c1d90ccd041e531810709fe1404290975d039a0862112cae7173e226c5d6421994c62ba46a68ba103b6029473141cd934237ac373903c820f45c44d08df51bd615c42314081864a0c7419093d10c7e1b6c2ba808130fe60749a880271b42041a040c20f064a0c7436d863f27a215d413080810c3660ac4ec9777004e0454083d3571cb10206130820f064a0c7419082c500ca093436d863f27a215d43858293020e058c1cc89d92ec607341128219131a020420a833d0779086636d93d10e1608e410c821d053e5a246d0866701da1c640ec429fa7a20a7c15f850113ea0dccc018854857f1d4c4d08df51c9e0ad479b82890b1d0a7e9e8931b09fe123c1b780630292039c347422587321c2c445855f22fe10543e684ff0942018c70441cd841e09844ec83990db618fc9e88575058a0c8418e83250e16089415f888b039a460c4ef84a1091e0a7c0a442bf841e09844ec86db0c7e4f441628321063a0c94385981104720fb42ae83370f9a29c407586670f1e0524532848f00710896385898d044a0f9c8c1815909422152083c325058a0a4c13086db0c7e0c7438597770b12009c10c92ef0472041c03793a7125a0f9c492853922b204143c78a5e820f4bbc10c82390e16098418e9763125a0864013892507a2041c3c781d911590a4e31f870b07465d9413b9777039a086447a823884ef098431f93d10e16102c8b8945109fe27d48c185e7131a222c371424d8db618fc9e885750e16002c100981d0b120e64bb18293054217fc0af968904ee186c2b6833704990a4e100981d0db618fc2c4839903a65d8a126c8ef1cb10806100890280cb098c18e80650db6298c002873506420c9418382bf049a452c2e08293164e16345e142939d12243c747424d84a22f645758bd505261644050824c857f019439986dd0cfa0c74192870b2d12482c87e879080cb0b1418e832504a20c1c2b780650ece48bc9e88a63057e452c5ec8aeb17aa2e8c05297f8857f0c743b393d114c61ce42f1922f060e0c94162856f00ca5a2412883e50e4a530448392ff023623941d3890d057e457a1d3d1cb099628e47bf83a6921b2ba45e28abb17420294c2742bf857e2b749c58b9e857f1b4429e82bf167a50ec4c548e5807e1abc4724907827600fc7a988e5940a457a1f2ca6315d62e8c1f28c3c8ecf15bc47287668b1b16442c68bc491cb1cdcb44831d0e1628e40ac878f864a1e3a3b3c56f0e6e0c1c192831d058a0194b44870b0ece1e46534878f9ef20e9c116c22d13811d9e5ea8aeb0e160944905931b17461d8c3c780a50c36298c709824c80cb487c2b4876700ca63ec01f920b1ef229a2032c06514d11e3e905935709425dda3b3d21f0c76639c52080651471163e6e68b3c8adf0c9418e856f14c64f4431f857502b239622bad1f1019602a420e80232c1515be18e83250ade) (ReplayFast.packedGroup 6 0x2c47a187d91cda0644078940f2f46458482581df056a407a06fc1b72df102c607880b120be035c4b440b182523e34b448ee3026e066c0789051066a20cc825812b01be1d943ea811529c2009c23e90670942124c82d9063008e0e0ca0781af242202c4064815b218e0da4b7f861c866b0ca482881291f1a04dc6b5811501de0bcc19a84c120cd0cd682a82df2d123b8c0b481d882b70fd41fb90672e3a128462c412981da5002078c0f101323f1a078d0670a3e4192055c00b0ced02660cd80ab197e396c04c955511aa3c0a04cd065033602ac72d833d01563d0c0cd8cbf1cb6419c1a5975720be03c40428335008604a404c90690676355c2878d7309e502660558f43033632fc72d906711aa3b8c06e905101325d5c82f835120c665240ad827f051e3ffca97802b2ea90d460a3851b0df65d9a19dc1f703e23ffc977901e813302ac0cd8e5b06960cec825819b015632fc72d834b1e86419cbab905f01e2021419a8049008604a4288955520c637fcb578ee31eaa414447c876b0ebe54dc3aa8fff0c3a07f40db90692eaa026482c434b80620cf6aaa8dfe867702ac7a190670336396c65f8085066a04a4825975720be03c40218d711ffe355c977861c81e30e341c0838720c6416c82c80e5883a123c2f340aba0ce02ac0cd9375066102ae19d9063025200840768f8d030239b419a80ab0822417c28880e50236019c05440e5a0c60fd407280291ad611f425184fd0cce0a44ca481a5087a1acca5740ab81da3e340c08e6d0336039407880ef004200a419d9063009635ac055806b00ce033482f85110236128c8329949007e0d54476915e867715a483343358162030c055841120bd04a609181291e865a2477140018c2a0002197c15702b203cc9f64317996a3c4a16ac19b1c9e1444c4d42c5b2661c7a160c64123ee0b948fa98e8857f06b40d5807284cb1174132403da3fe20743fd8b8d051e258a01bc4cd0db200f494886831af61c1401b866b08b611741fd4037857e133401e8705041a1b6494886831af60b6401f8b63006d0afe266803d0e0a0c9c266803d0cd61494160403da22e0afc1e3803d130e4f4c4de42bf899a00f4c7d898700aa0c7c26f416188965ea201ec01f078e162c266887331f6058427e85ab007a259c4b986c908c900f600f98fb078e162c0b085ab007a0c1c8ff881f23de20dc44a91f92596276a01ec03d009601247a3403d899a21cc025804f1bb2147c01e41619302185c4f8403d8092012c19192c11c69007e13b801f0b861154282803d0db21bcc14f81610a1a14da0b0c161130d0a7e1d9863d131a4afa0b0c01f0b8600f437985b308aa5f1c13185f31d8a40e40678019057d00f600f85052aaa0a7c01e82770b8616cc22a9731058a14dc02a85390096013c96083d30fa6058443d831f065d0b1614f801f0b86115419a80cf058a147c27e82d52fd2624a16ac5b3232a3dbc19d813710a50b1614f803d058321cc4c3429f807a115414f82770a0a0d2c29b801f07a6170c0d580cf0a0a16f42df85b308265b2c0b094811b8e0afe00e8878853f14144cc8455007a14bc13b850c82c319644c6403d803e170c2df85bd09ae1bd4266845502c25c0c01e837682c309dc00f85c30b7e16f426b8e3d099a12c422a8ddb0a1a05844d185d7130505860278e8481c3012c72c401f88aa0cd4b9886e102c209dc070801f130d0a4e18a8b04803f170c2d98455003e5bdc1f997c681c3115402a85371bb63b1407088bf115e236418b8a2c81c311540248dbb00960d446ed83bf0c8e143c28692c108fa038213bc6d50c764a5404098f482c3170c2d9892b08aa0cd428284b1099a1bcc29482870a36487c21c8f2f0b86162c22a83350fd222d445f88af0eb22362070c1611eea373a02ac0e10a7100de38283270a710026246848b08d611b4244869109a21b642698ef9099a11f41fa84230bd217f41d99105122a13c486a9065219a42f47b685ef1bfa031400480370fae1f743ad827703d2015409081251e3241f416a97d884ef134c26880491c7a3f4470a80c921b6026211cc51f2422476471584f4844b13fc04141519cce0ad471c4081808209c404094bf14621ef2040c041060e0c9418e8321058a02040a89117044a2c4c130825d11e251fc01f82190e4108960208271060e08e210cc4cd09fe14ca0a8c263222e09440a9941502a2139c595881f103a098412e88811096201c2e985d9286a2c2c98d8fd116061c1421b88aa82a3054c36a8271284e0bf44ba86a709ce1b4c36891ef0432221c100947f2aea2c1c0318b208103009404082770dba0b1418e83250e1613fc04184cf02b20a1c1d34081844a0c1c18e8041004a02048bc8b2e8103094498d8271042a52fc3dd8793289a5b846124025804a05441128041058a0c74192872f0da60444040829322be3e7c241880523c243ca149c5012b6600fc2938d6c810300940a88225058a0c741928293010205244004293804a08948af84d91f3e437a012c325058a05440128277863a01040ac8a3922520534126c1a71f6d009628091cb020e56cc04187251e0a329c012415182a2509418e832502b2198a0a8c2c5064a09dc283803f2b920c740ac8325044a0104128830702a61fbc149824d16062c2c515815115ad09361388215049a4a82149c4410cc509de192831d04ee))) (q (ReplayFast.packedGroup 6 0x1a8425884230b161ba443690eb240e1bba008c55d0ad61b0435084b10ada2af42b784fd00122adc2c880110dd24dc443782b7304115be2b586c10d421574222870d09622a2cc6a8891106a1bb437482c70b222adc36f828712961ff452a456da79a15ae2ae84cd28ca2b022aeca3f088b1114adb84cd2002146c78885378d9a119228dc4fd0011111628d8445099e132cc7d84cd0a6e108c22590010d8e27b4c558f108aa3447c52d4537888a133c26580f70a6e0ca41968211057d14de22298fb063d146e22284cd156a1334c7d8ac30d92146c53c8a3d14cd146e26698fb1586133c26580f7257e17dcc558a88888b13342228ab50a6e472c2a884cd15821a9c55d851b1585154698d8977145514de266844514ce2aec55a8a790a6e1334258855114a609bc55a8a3915861b245bc914b15591546c868aad072e218a29bc4cd157629e43038a670a7a2b04353851b158613fc36e873d263628ac18385e11511146e2fb87a2888b1114b708a64888b1114b70849b83b243f453444458962111485d8a62888b13344c78a3480130dc400442ab871a0e4486240cd8be617ac066849a853f14a424c40f18d3a0aaa065c715088a0a7c07888bc80330064065437380320dca10ec01904390cee00c833a8247006409145158032281a041c0190105015600c8054857f006415f414980320522289c0191309137e00c899a837b00640de41078032041a112c0190449134e00c8a7282eb00640ba44d1803227d201fc019007d126600c87ca82cb00640b2448d80323442141c0190505122e00c8fd0890700644c8446b80321d8a231c01911d5116e00c84de88a700644c3443d803232f221cc0192e050fe600c83f8885b0064638442b8032314a211c0190cd9106600c8ae4882b00646204413803230ca1fdc01916c50fde00c8a9287db0064209423b803208ea1f3c01914250f9600c91bc87af006450743d3803228021e8c01913dd055600c88f081ef00644f2402d803200b2039c01900e5038600c83fa80b31a044e54057853e03da025c6250b221a4caee864e8093142c253401d8c861e2200dc5ed1e290066960805900ae00640d780e08033055400e851f00360064024804b02ae217200ec0190036055c00e43c7863a1cf21dec5250a5643921dbc5230a5243921d3cd9f0a250dde38198fc86731904a0b42059d1a142a00ec049009600747b8818b1f6d055696080e18092038209dc60d3236559a065c0f31f820552008c6c12b9626aa004c6df0c8247dca669855040a0e9400484cf0672286c03992ad0846032c80c400980125e0c09d94cd2ece1904a6691f7040a0024bc1813b0dea0ddc008842d02490dde21185f90fa10026a6683a523ee081436f864130aa0ddcbb380730012036400880d3219e5d3c11b4377891a1a0c32083a7084650842f48376874f4b1434194cd058228bc32e8377a6621372160c6910d065334c1589230766186416040098d0600242124339a99a47dc10286df0c8261542669341099e532c50d8423067217a448892ef0d0615b21a5c63106950d561d9835486e7002c549823486df0dc49da43558c420b921a8c6d3294d0cfe3108550843b002c10e833f14e10d2e36881db0af10cfe0758e36867b162cc21431b87ea02bc48240f18b02250a029c74506362dfc39180f1167e294c0a6833d16de0c6c5bf833f034a13bc5a592f700a6208c9279404867f03c40ac8b3f14a60534287824c867b0c6c8a58b7e86372b540788b3f061e03c459f82712946294a078cad514a60cf40d3949b14a606940d081a7125e24cc5c0831b0c6a4da47f890a929e6209c19183250a2a41fc04c813303f203143d980f0867b0cf456a831d12f62d4c052894f16b649045ba83610c5e282219eca531702053c56a882d240d0cee28f8a06866b207c2724313825e03044a9406b81920354227863d00d201ac21583710f350af65868fdc85773f747ad8fa284f3021c20c423f86260c3c57b41cd81920d8a0b8c89f13ed05b6651968907ad056e7c08f9902de05c475b8de32d125554651412ba802538436e8666824b073424c942482471b641db996525ae134c229404f84ea38ca026c1372d12045413c82a4803b0074740804d1cae05bc7628e24809b049473a804d1cce012c71c832302b500767408059024a39d40278e91009a399c0258e390036048c08288a71c4a0a3c1428e5d003a3b349da82bb117e15c4a338a2c8247048c0928e75009a399c0258e39003609fc15d8e8706463b14712856b0eda39643e38e0d305d048e0958e571b86049473a804d1cce012c71c80590036048c0828e2502da229c740828f1cba00748a588d105fa22a4618832102b70aec7434123824a39d4169827f009638e40958e570246370c19f804d1cce3a040b888cb05760af47438321013207b411881c103a60a6445c8e2511ee001c946412b9b86049473a801b025638949ad8299064e08c2095c1251cea013419383231d0202640b9823f11450496026804b02a103c61c681330ead02c6aaa838a813302647e380b11e8603c40958e651f1a063482a83232096049483380c900860d8c9c695552efa414477190631bfe417c714828b0066368c1c69069218e18746ae81b7273d04ae8339065025602647e380b101e2056427a84f3281a445c98e8509098e1f4a095c0991f8e) (q (ReplayFast.packedGroup 6 0x44e44e78b8d14f90d1630b823f836a29f41a28b9504de0bec11f8496868b092c10d8a7d01fa302427c83010d723bca19ec13514d506d60da8b4c83ef0d244b1812d08e506d63058349075624e449e853b23fe185c9828b8d103e20748f7858b03ee0e443f187fb110e0f14a478963085e02fc09687510f0a06d488886490c462df43d493df17050a0692485351df641ac632424ba22e092c51f915e84970a0409a97c922960cf428797a70d421b04313996128da0e9c63683770f7e224c448888f0cf219343c991e127d2139c1258ad0867b5f248a581350502189c88b891d067a1ca444791e128da139c1359578867b1b3409a4281a22e0a048e5915f067a0a0409a9117068a2aec0d086c1097e31b21a2d1cb222e1c24af0914b034e151c0d397b5068a5984b238554868b425c78d816f1fe2503c0ea893a8197032c285433d826a445c14083bf2396457c19e81350e3e28b431a869b2bc2445c8af83450d9a445caf08a5322962ab409a8a2d0c6a481466f8890868b1b04ab784bf32c21194a3693c5074e224433c87f710da4fa423d88a50cad0cf655d88c511821b0425f84650d420d146364269a9da598401f404184d256c4020426997aa09a45c9801f008301045de426980d60cf45ea9771083213fc134433d974602945ea8bb10da604446a488b280832f5420c8bc70daa4a5431d8041067a2e8c98d92bf17622e4c8ff881d100e449ca188b41096251fa19ec06b0a1e0fd4134911f329e637440f426997462ef43288bc6812b09fc04a406b855a2b840358adf145a09a425d897085831404b6a80411eed0ab61568a2d02b2053c4a681bd1f6d0ab60b0800b04d201ac56f86c52bc264349a28ae715c6448456d4161958e0ab40358adf04d2058456e850115da0b0440e93cf23fe2bac8e58ada8583201c0358adf290a09a20b0c06b15be09a41d68a2d029e13ac40e87fb13aa28b2035c06b15da058457084ff055b65b4516416182c20b04575806b15da143c13486e1067a0ab4573433d8dba487caf081a6855b09a40358aed2636206456e416180d628ac576406b85822bac03582ad04d21b8419e8add02c25e9c13486e105822bac156833d15ba01ac0b08ae10c22191c13486c111c6237c9c8871d15c61a6c6369305068b4f144db83a682c31844c069297041e4e440b0851b2c9101ae1608aeb00d62b842778adb055a0cf456e8611252e162c8ff861723de2b8c44a83c080d70b0457582ad145a09a4287833d15ba18f438486e12bc2069c2a3921300d61f941b18159202d0ab6156833da35e09a2156cae705822bac23e826915ba0cf41568a6330861b7c2a0837123ee146c56d83453012111497792bb30fa2b8a156cae704d21a842c8844511e61cc415698a8867b09a45738ae1067a16441bb433d95c209a4573847d3086162c1bb42c188fa09a422d8ae70c0a129457095670fb6220c43e883521d60b0457686c11b320cf497e42c184d2116c57384a515c21f6c53184bf0d3a1b84004887f15b9002631f870b0dbe140c1b8800912224ba4160872c894b09a4252845b15ce181434e871110fa43ac22289aa894b2bb436e931115ba116c573848f8c0a25e222dc45b15c263eca328aec88b75194576845b10fa485488f84a488b709a434e94d10e22174425f95fb260605bc51543c1b1763812134cae9222e2bac1e0848f15ce00dc00f845309a22b6c22d844b083e09a41338ccd15c5116e2478ae7006e2b7c0328aed222e2bac60d8585063e12c422d448fa22e2bac032855715d9116e01b845308b609a21e0cae9222e2bac0328aed091e2b9c1e08cfa899f4094516448f95d22b840328aed222e2bac91b888f242e224440393df272650d45718adb02462b7a1e0c9bf00cb019456e931b15be019456e95b115c21e0426740658daa123c5708065083209dc5718adb23fe22c41e091ef00162bac4438ac7007a4f52032d1e7091e2b8457380650daa445ca408aeb158e18142ca8a2a891f447c8f78887091e2b9caba84cfa22e2baa247d11f103a143c1fa92b52ee21064571865115b6184c28384cf1bd2318c2d5848f1359133e20c8ae30d56298c309863b256a0104a198669158e116426944a5a6362b72222c9bf0dc20c1c222915f2f4e206456e86432dc62b7c2528a630db64efc40e882b278e139a252c6e122be250443b8a2a888b0c1c4bd9241129e289456e8a6315be0d842c8910c8847536c47d43e781360f9a205c53d0d9e331a1d1cb6b00a50d1627e84a4856f15fc20587d2850b3e841d197c684d3134429c426788a619ac29c826904ce0552083c06528fd009688b863b31f60b14bd88611020e00948c440f785a609d488e83652ff65de4b5795251cbe2c545ce4011899a12c4222855d002203dc09f8ac3157e2b1430290bb1572146c1a2413f89fe12b207bc011099e132cc7d80f7027e620c546413f802263ec2668ac30d42133c26580f7088a04fc22a98f5084618e414285c7041624ea142d8fb1572162c377864b2b12295a09fc01131f6133c2658a7d027e108c2178bcd0ddd04fe00898fb0aba13e453e83a9158a133456186a1099e132c07b84450962162c15b8863156216942db8ab9057e0fec29e85350922122466e9303027e1bdc1428a56856f1b0c4318ab90b4a2ac2008c0110a4e148487240118ad6004426784cb0d82) (ReplayFast.packedGroup 6 0x173211eca4b043a0144550810721d21d0c414887d2272297ca1582359932041e10e80511542041c553823527ba3ba45254235820e2a9c36680511542189c10e83070e56223c90b82352ada292a11ac107154e014455086270d9a0c1c395888f242e08741b298ac820f0c7408386d52c0244c410f940b145a190c31f83df15024d544348a9e820f0694363821d00a22a84302810704ea4fdc9ee8365145a2a9c1838a9d0c5624dc3954107843a069434e80511542292c1648a2d2f962a7c0838aa70c7e0c749f6913104fa023418a879505464eec54e410780a22a840d2821d0d3a5762028ca2d00a22a9c0838a5f04e2087411a8a9f248202042d28a9d0d4a08f454786d3126108f610e8235153e014455392410102169454e86090a76041c52f931b308e2a0211ac10714be01445538235151e4c6c7ea8a80846b09c4185863b022228dcab1410780a2573c5534051a2be01440838a5e80a30b74028821d0d4e09c46de9103153d041e874821d09ea1a9ca388a4b05a6013cb9392ef2d1228b49558107153e408c79e82af1b79041e0eb81db25562a7a02ac235077e13e4083805521aa28b4990930a846b28e488b810700aa08d41d48629066a346c11e89c3155908d602a83bf0c8e08fcae482350676435a11fc107075218a402a823f1a36207c4498d99026a282c274423f8e1e0874083987b18f62ac211ec7eb109608f4516423588be3cc402e4107a7e62a2c13286e1020e3c449f9824b1515041e9f98a39151501561df842f086210cc11f870f046a2a3408384ff0072015428f842f086200e402a8a7f29c265ca083c433046a2a34083949b14b5041e2198235151a28b49e88a85047e0efc2188859148e34d40838a88846b08fc219823515121a749978433046a32dc5444235886608fc11a997d11ba291a11ac433046a29fc1df93d3086108fe2198a8b047e099688b8a88847f10cc545823f0e4e1b841258f10847f10cc51c8a8c846b189ccb5421da1d22a920fbc22d081e16c20dfcdd71b8606146f941b5802a2ac20d1c6ff0e02082c26b82bf07a20cc203dc3eb03460d9c54d81b5152a18ec03d8a99256a02040df88e707de51fc9c680d72f8d06fe52e8367153606d454a92b5060e09c424b41a3836a2a5403d8a9906ce2a6c52e81f7037e068c54b41f786ce2a6c0da8a950c7601ec54c870b11ce09941429925082a216c0e782be834728b40d1992507e1070e19d90a6837f106413b8a9105721a9463541b580f62a640da8a970d3a29743e4887d2ae506d603d8a990c0a0d9c54d803914ba28b4a3f98cd149101ee51c807a82fb0c3c1d68153308e19c433a86792f7d032e2fd821c814f029c88b8a97049652ca053c557153101ee54d94b3222e2a5a02ec52b007d00562a5807b002a01740be814f0196029c0d3949e814f01ec00a98f7239601ec00a845502f605f402e8d5f029e05640538eb506763ada065c159003e445c27a850501963eba0bec05d002a01ec0be9117158a40dc3048d7731ee2a320bed00100bb01741258ac50c1200542a58a0d00f6086c562870d0e2a47a454640a781fa48ac7e18b5680bb005403d854b026a029c49d82632f6a075410592fb09ea069c02e417ba9da598402a40a7826a1c3400a807b0a96007c06584f500bb086c49d86b92f6a351405340158a96283403d801500ba05ec310911702fa2f746458b33158a48ac386821b0d725ed40df9513190a55548bd8c29014a387c71081bd09e905f60bd911700f6188402e80150a96283430481b504361ae4bda95130122026c04e817d09ea5fc43868565157e55d40df887d157248548bd892882fb5ed410d870d0c1218840be83010aca2afc0df8ab90dae45ec546911f103e20743f59127153613341e981c305ee08d40ab80ed17f20d6c3e941c38d0a150c9d280e082fb086c38686210e26220c443877302fa09b4a318ab922f60d7a0bec0fd02fa3bcc0cd8498836b29ac50598cf0b2905ee0bd805d036a322c55f86090aed06d602e817b036a323456192570602053cc7941b58a76165c4da417b802a0cf402e801500f6152c07e813517ae2f6c50581590b2e05ec2778eb51f6260ac084417b97b624d45df405d802a2d0c5be8a57296a47bc443957504962e0a00ac2dd002a295c55f860300ba018688b900080bb0924562401585ba056402e801516fa322c3048248802b0b740ac805d036a01846af807b0c42054c2a58a0d0a76180c00a8b83245609bc0e187710fee05ec0bb84750122066c258803f1666601cc238c288387485489c98332211005630181530a962834389801510fa177c89c8271132d06d616e8d5f296a2d448f794c9138e48aa030cb6918c2319c301824880bb054c16e807b2396445c8af806103423e6417d805d170101ee11f834900f606d40e18a6b1a2e282cc1a87f6838708fc1a483ab036a1ab410d81f7103e20748f788370ff6221ca528d1708f20a3c40d81c3158907de8ff823e8387187cbf7407b868a06d414a854f06c61fdc03d8d1714f901ee1b187f70fbe0d1414a854f036a070c2a6803504de1ab41d5948f1a2e258c0fb8473078a02fc147839111ae1d443ad9693012601ecbb64363836a65a489c921514fa273c2ef9108852b0d8c2ef8295242a2e348848a7c86c70d8c14ac1b5106252943ce826f14fa0bec14a4363836a))))) (q (q (q (ReplayFast.packedGroup 6 0x2dc1bc40bf819a102205bcded01925544059c021015102ae0b3984a805300a402382951fad011e0148d87008e3a0405c80b3016e42347039051212e149484a822d0cb607da023d5550052381c05f908d2efa425a014c0ab0186628c06e80df212e425496d80291d02011c7a8818b04723e7206fc0dd0a1e10bc061908f01563bdcc518471212a0f5419a8b488053425c061908f00520e34bbe908c8053037406180e521165df484692db236e0324061908f008e3d4423f80ab1dee048401980431f3a537c1fa95551c0e037c07f8071073e4264054802300521d3c3ea81df047a0da2014c1ed005103fe06f80dd0186423c0558ef7008e3d440f1803302ce01e407f8333045d078e0f48029028601ca07fc0332eb65c1a072c0dd0186011c7a880e51fae4b6cbab831281cb1074a6f40df818602acc5140dd81ba011c06f81e30ea5037e84a90970a3e0d5a06ec0c3211e037484580ab1dee42540238f5101be3f5c0bf8f9d0ea65d4404c836304ca00fcbd340df83e6425206ec0c3211e02ac77b9095008e3d4406e80df01fe09fc07281f393ce0142072c0c30689037e061908f01560394c518ef7212a5ba41ea908d071a011c7a881210066010c3b5876f0eaa205c65884c901be00fa0f6c1fb064e414206fc2cb20de0c9c06f40e58186423c0238f5108fe422c23e80ab314612dc07282a3034903961b3909681bf02640f681fb03e640c484c80df2019030e19e80c31fae0a5428780471ea202ac77b81210066010c3a9817f03c63e74ba8809906c6355c0618fd7008e3d440bf8f9d066e423484b875307020e1c84580e521110d8e0f681f320624bbc80640c381860cf20f1c0ab2aaa078a19ec0471ea20d8c7eb817f1f3a1d4c19e9555212a13d41af914b09e6289c8ec871b27f25f9cc43934286c7131c88b912c86af0d7c27a800b0d62069a19ec33d271e3f5a19ec357067a3e721abd38f066f425cbab80470ea502ae0558f9d06ae0cdc0648e81008e062c7a84357a12a0cdc1ab90968157425419b80e7328e02ac84b970b13950c4629593168157425c19b83710622422c24f8337027a361c05581088623011c188835b0fa60d8a1b8c51f21290d9e19d909486a70efc2794337866e425c023835306ce145429c97570ea50d9e1a9964700160d8e84a835fa9b213d21a9cf9d1fae0cf6023817f1ea10cde7eb80471ea25abc189c17f1f390c4684b8d8709220a1a151c5e7233243bca8c960f21b90a5605d83111c0d08f62b89030808f011c84b40c38a524252023c5690186011c70380b3017e02f4740908d20a210448f840c38186381c023c047047a4252061c0c3211e0cdc189833d2116128414a9611006241bc847813331460a8cb5680292dd23a043a883bf2e990cf619b8f9d0062030c837908f06260cf44c4875d2d250cf606196890052628a19bc129008d0c4e02396891dee3e746548fb5047b033c4b240d98406578c9ba40c381863a040238323210a063c0948f9c8187011c06489652129011e023920b1fae030c2b492db1f3a0604bbe8e80818715a40239611008e0cf4aed80c2805341bc0fa802881874254c4882a50479011e7eb80c3067a124c25084a3211e422c02383832d123bdc019835320de0d8c70380d90626414484a833706be628a014c02920190cde6c383bf31460f541f0908d090a12bc74040d9a11e0e0c0238fd70262143c96d9095066e03641ea98a2866f4b6cbbe833681b341bc77b80330ab2036484c98c903fa1d5c41298a3310a34b42a586470b450d8e1a9968909263f5c251836325b658ec84a8e812e9606047ce4363a12a628c1f1835fa18600fc8af435389263f5c1a992db26ee3e740c093751d020084b844353867a124c6c384c100160d1684a823d807e08f2061c0c3017602d48468e072c763a0219ed68913923b4c75d4295871a0a54a8f908c866f3a047eb906f03021d4c84b8f9d01da5ac48478fd7013201dc01881f90182368484589892b710cd68a584fa8623030c05a9095211a5a1c7404029a0de361c0f781f903fa40c4828909906a600a4a9742a3808e158cb56908a852b0e0c1c4908b066e42220afc2cf3242057a148c3a10a5a136a0f5d53303d50836106839b01b2005a142c20f07c909de294938c84cb04840198043070635a210ec4f52149041ea079211026e5b34a004013a2be087436e81072ee2140caf3863b193250545cc97a50025087688b8051029e041c028821d09ea4c6c60a9617002620742178bf70ff665c41e4960116ce42b4bf4421d991e041c028821d292e57541838bb9046b085417f8798843b041c02885031822585c411924f11762ee418e800f2482087c62b81e71fa5041e08386dd161e487c0838b0f043a1b74028850315f6053cb0b8823249e579c45b8ae0820f087430281070dba0144035931b029e0c742898afb0a922b3a083c107043b457c88b8b12820f01440a6860505fe041c2818afb075a0c2c8aa410785fe053414881a5292e0c1ca14924f00c722247c74051820e297c5168215043a0144550823505d2493c4448063224a0692031c235020e297c516821504ca08f417487bb108609dc36e800b05a651fc37f8ce30b16018c91e8a9e84ef2a3c0288aa104ca00e411e810714be0874a3f81a50d3a1b14138893114590996516810714be0874553823f8622) (ReplayFast.packedGroup 6 0xcc408489cd08a6010418f894b04ea04f417b93171b8d017e0c48098808301041df80d300be114c95a832304c618547fd9515134e08dc06b81b9271a0a6a020c04100bf18ec1319939041d010623b91170c8e017c020806b0832162c2d580ef14c620fc42288470c62076c417921724a61d2c1168b8b2f7a0704a8a422d847a11dc88b864700be010403580d308a64ad436a83070c76106413192bf0c2619a421780d7271a52041238b9b045a4ada123c0a5234908f602f80d308a64ad4191863b08ee098c52c81d90c260a6c9c78668845b0c0460198f71669017e0698453256a066c36a83070c7611dc20c8263222e017c11692bf0c2664e43348de90b16035c9c69481045e08f40a6883d0f7a1dec8a78c0306122d3a117c271042a08ba11ecaa9156e2284527422d84e2017c10a92b5060e106488b820f0b1616ac1168a75045f18c40ed923d147649fa116c271042a053493f8bff1ac22fea107c0d308a64ad419182630cd61c147f984612636136a02fd2b5060e445c138805f15ea528c516405f84e2034c22992b503361b54183863b08ee106413191170c2664e433485bf01ae4e345169481029a409417187bd0ee605e4048805e81df162c2d58bf481a7098c19882d90c76098c7fd986501de034c1fc420184c618ec2c5986483ef1a146c741f386422bca0f6c01f1b9103be16980ee83c702dc79540df8102037a095c70b0255059e3868ec282ab0cec27a4151867613da09bc38305550176293805c82130ca4002832a81ff122c43240ef84c63c9a072c2fb1545037e385891681ab054473a404797aa166c6104005800a04f402394c2800b0c9c19280ef000a087c06a919113b9035609481ec800b03bc072804701aa0c9c19280052296445c0d7938d026e43f40058263305607dc07f80531f2a2db2002c0ef064e0c948398029021203bc0728327064a05540b3828b16820a2c06f8b4324820014a1f8a6281bf0a2c0cd86cd246e223c44a92170ef6078c81a80df056a076ca70819714c647dc0528b3683c709440eb8b590ba6559a0aad415021303bc193832500d604240aa8029099e059e100804d01bd0556014911701ca0a2c87e800b2dc2014a084c0ef064e0c9483940ef81aa0c9c192810902aa00a40b381292802008407780a905e640a47c98e7505be091c0354167864a0c9c08481551e963d220aad191000a087c920882082130394084828b0051042615882b3064e0c94081894b043e0c648c8831515b2533c0948f3e82070c2c18a806a81cb039402380d512d1039619280e51e0103fe8a59117055207ca072cea9064e3ca2023c32501aa011c0728221067644c40948ec681cb011c19d80ff064a00a4081909301ca0f0c4bd894f23e253840ac8e348207011c19d8325214d03960e58820808f03541938325008e525c12e81550a864fb40b34047a1ca0c94294820f045e0394023920f0459011e072822f041e14a419280472a9e164c116404781ca08bc10785290a5606ac07f8109064e0c9408186bd045a1c2c4bd894f248204ac8f8804720f2078c8498c031d0a0decc018f1683c7078c1d190aa845b06ac07f8109064e0c9441081e303ee014a081c529035604240e5882103c6468402940e58456081c15f822f0a5606ac07f810901aa0c94072894f045a50040138021133e02a41149953020628b4800831b1e2108b610382bf045e083c29480ff03560354253857f07260dacb7991f126ae08f2072d2ef040e08bc0d580ff02120354193832529c208b4aaa94df015225ec011899f02060394516422d845e08b49ab94e1047b0c9478b422d840e08bc0d580ff02120c944cf8263045208b433e869b0e7a040c6a9900119aa404a116c0ff0452098c10381d5057e08bc107852b0356042406a83252de64e0c1c98425045a00a211cc07f065d08be1929131064a083c10f822f04fa1a140d580ff05de092c27c815700fe0f449c19512845f0c949f6420f8a5206ac06a8325041e276411786970d164ba411c945305e508be10782bf01aa06ac4ec828501fe0c9411785a90472087c89893ed03be0754346827d0b1200bc48f807f005908e611783252482059a117c0d5041e06ac4ec8529064a08bc11c94e10252462c17981668473098c117800501aa083c0d589d90a560c942e082390e1a087c110913127da086c212827d0c8a118c4dd8d0c84730c9c192882113b9037e06f8f56845f001406a81ab050a14ac07f8109064e0c944bd894f293264c4907873d0e7e53842e0867d27f608a41f98b6d045b41e41169025062a26a2116c0551dba5b8452c41f7a0e6428c37390aa83e7078c02941ed85e609f4a0041e982b232a20f1cd831365072ec98833b2f3d040e01483c31c1605cc78040ff83560c9c0e58103064a518407f8167904242a2081c325064e01340b340ff864a078c193804d0356035407f8103004202a478b40ff83c603fc19d8ca883c703fc19d8327035654941508229222903fe193804d035603fc0e5d5251296056207fc00b0a460c9c19294610396078c380868701fe563a0f1d093145a066c80086cd29263c5c44a80a129be1dec27e8197022201ea0e5c32502cf25ec8f88f1681ff3c5c11584ae81cb38fc18a8dd081bf0ad481a40dd822a046c23680ef0fe903361918700816f555405b40c387ee0dcc0e583d2816f)) (q (ReplayFast.packedGroup 6 0x80c6274239846227fcb948a2d25de3f3c6ef42279bbe28b2058c0b11cb107fe215866a8307060c15d415b829e056a04dc1430135073e00280988373005463940d7860205da04dc323013608e406b41a386820f320b9c005003105a67878e1902e600a206bc0d701360c8c002811902b1047e29293168233087c728409b8136555404d80d707da0c8c00281a302325d1c0ff4119800a0c8c08c811f2262073a08cc09b019e05a406b83ed000a046416d85af2c25068e04d80cf02d210f419181a3055206dc0dc8f168347047c1919131000a068c0e7c02907862be481241a38646026c0678169087a123406b83ed210e068ca4b97ad0b720cec2f881d500463b020d1c0d705b505a608f809b0346035c8438005039e0c8c8988168823f035c8a5811e82d300a4b13816883ff5eb44844169a0f23c3c0b489e2839f033c1888413013e00840828ca88347026c8438005034619ac97d83fb041254520d1c09b210e114c3f9411f8136421c06791cb03463b4404f409b81ae0b6c04d8323000a589c01489ff22625eb41e18f2281af035c0348209281e047c0d1c0050e12026c8e58f9b013d035e0148203281e082403483232e520014c7896d12aaa472c10d80d6823f0b5c1018323000a3f7c89895550052035e6ef90248137445c7ef407d93fe619424697c680e3402c801828f20d9015e7708edb0482387a00cc167043601f400c8057019e5b44c788071043e4f740848d93225e0382038c167043601f400c8057019e5b44191870504160bac67b911d25de55548ec97b52a5e24fc0ea85b907da0afc08f835f0635015e17a82f70646150a00cc16700ae086c00c82f704fa5004125955509f2217202bc07d0436006417b868d04fa500424197fb0e1a1a144d8869705ea0c8caa981670c42026c23197b7005a4bbc03881d5069a0ed437c83990af6172402b953e80e301b4105955510ba0c44b7883248033059c067821b2da2068c189807100da082c0ff81cf2646651c0b3955531e201fc094807d019e086c8ec801905e20c740b3807f02ae03d48ec92fb0c42086cb68870d01320c9c221970d01aa3c241138645182e0cfc06b8256864f14bc2b0832586b20c92189c167019e086cb6881a331e21884aaa812925de33dc4a58313004e267c0ea914922be0afc1be834f064b026478480d504af41fc821837504ad0c6e04c8f09208242f486f915d1d310c4ea6d81668347050c191820927ba0b6a03ec167019e086c0d1807d064644c49ee8e7f2da101f60b380cf04360c4c43c96d100fa0bdcbbd827710b90c4e0a28167019e086c38683132ff60bdcaaa92ef04ee1a1434689af1952048c516802901324024145907e8627059c067827725de04a418941a382ce033c10d81a305e20bdc19181292da209dc97783139ed240fc15a907a8347059c067821b03461bec0708323073a44c447496d0834709f4346868502ce033c10d831306361354a9081a32aaa5b447fa431b8852059a122c24514590c4e88b852909e90c260348e5082cf086c7d6816709f24392179c7971ce90b8e171908085df0c0401442e380520a2c78e42df93fe0c74c5f93ec81d345d49ad80e905e50b2e0ad8bfd02d90acea2583028563252c145822c8557148c87242a38676572214ed0e5049609a40ac8f1b1f6e05a401442958a1e12fc26390e084cf114c01b82d905ae099c1fd96ed04c9099e16c83fb04cd0a1688b801f09f1099601f8538847b031405e8e10846f1b74af3422d8276295c1168537148d048e1168a470276295c1258a5522c629441d686332376292409191af00a5048e01b8122845b08dc116823d1486092c27a423d845a04ec52b82370baa3bac029422d845a09941428a51052a292401b823d00a50a5609d8a57279e4f0c02986a5083e2932142c24b050a2952132c24b14a908de09d8a570d9a04ec52b82371486092c9e48a54846f08dc1328a54846f08dc52882858d4e04ec66a8a5684cb04ec52b9117047d091e0088532847f175402942378c7a08fc52a82470f1208da123ca45075604ec52b823f14aa330402986c1048e0a740a58a2928a9091e09d89ed14ad08fe09d8a57047e29148e0866f0e5218d4516423f8276295c31e8789148608fc516423d82764f3452b417d84a609543aa413b82fa294451c8a550c0a04ec4bc8a46827704ec920831d045b28cc521413b945a293c321813b02fa29445248727062a076c11686d50e76256c18e8a42845b0c54029823d0b2208bc521417d82761c2c0be8a47045a015c5228a3900822954995805280af184c02b422d8db604ec5248a390082579c52a805306ba290a0bec13b149218ec1d6817d149e1b6c92095e7060e28b41168a4282fb339c0ed8a2c82771b74516813b14a2579ca0a8a42827728b498d8a4702762f44028413ba636291c36e98fb09fe29445168a39078e2954521860502f9048e88b8a550082295c0918a47248e2124527412380a229540918a4502760d0c1a48dad1499048e52b8a550c26098c6f48a4f246a223c90b93df0246293211eca57047a577c527423d94ae014c09a831d14aa1a742b297cb058e042211bc62132961c7487f80532dc20762116c17d0c0208540a9923f31c63d3a107c6151eee3fec28641b9aa9a169c9de418984962532077c525034d035e67a90b906fe432a069c2d304c6) (q (ReplayFast.packedGroup 6 0x544004047802a011a1a7c015202506f600a81bc83bb00540ee434b802a41e20aac01502a9054600a815086930054c2d4345802a5af21a0c01514310cfe00a8a1c867b00544664337802a2b0219ac01518e90cce00a8c04865f0054612432b802a311a194c01517b10c9e00a8c5e864b005454c431b802a2ada189c01515150c4600a8a7a85f7005455e42f5802a233a171c01516f50b6e00a8ac485a3005464042cf802a2cba162c01519190afe00a8c428577005461042b3802a2caa154c01519150a9e00a8bd48547005463e429d802a2e4a14cc015155d0a4600a84f6817b02f46d8428f84fa00b211fc38f0722417210ec5e5144600542f295550cc25a2438c9093015200849458083043907a609e896d2986634a075c01503d264d42f184ff27a24c6cc7d86dd0e16001418e81ab06464ba435780eb30b60a3c148857f29fa627469782a5270608fc014907905320e5c1714291802a13fc98d93d103d20c8c36e81ab25d20a3c8ca99350d5e616c1f9835b035a0c7400285f331f60c1c085940101ba013401086bd10f2157c1488029053300540ac9079029e278a148c23f09fe4f440ec8a2d146a09bc1a5428f9f761c1459d940083d314a429686dd0e160c7400880eb03d10a362259922847f08fc8af80532f4e4d2c116423f80a608fc14698fb09fe4f4448996e1002a2d040358d35167908fe00a8053047e4f345a0428dadc22d0a038c071077509a618382631622053c0d188231c861df40ac81951cf6066c0b78331009245d470f4257a642537c29c424d802a13f40de8239049a3b4cb449114849b092cb9197a302b23db476382ed049a63c4191862120fa0ad4820918103bd0936bbc9114849700a40bdcc4d1fd103ae00a817b2aa2002c0754239802a08e40de8243816e217211cc015037a5a24654412d8d3a1b1425d812d2ae5009603f8166802b005401240c38da610fa05fc0bf264100060008715257a027a015c02b0046030a11bc6a9265e513c53c420382a61f2443e95730ce652ec2734015849600540ac814f05463eda0e5c2ff29ed068e9aa80b683134d5472641619f1225bc722415f9782322a09ac1292a76020a081c0cf2229025657f8b21075a0d844a384ea80c35a2407694db312d00f627a8025802a092c0ac97c9222e057a00ac03d002a43f412585d503b100560128015026a0182012c025012a572409a97c904d205644e44025ab92025428f97c90539005604a97c9004a072c51c95c906764f4409a81590102005401e911700ba452c0a785c113c63e9200ac1cb002a040c87a9310802b005451c95c90676020490d8161007e12c40a78a7682c3178c00a95c906760efc29491050afe500401096eb13fd040e51c95c906764f4409a91170102152c01e8103007e026c01285c12341040e9e886c70962149c01c8eff10be5b8441c4095802a0d4cae44015826a005404a97c9020628e40b084ef0311058651c911702b2057e0a7824c820728e4081914b1715040ebe4914b168e0bec0144095812a005409a8bc9172a1adc9a2990d026a29ac0ac8a0b007a445c5df81a703423e0426397a71f55005609a809502062e5400a815f03462f5a00ad91f0029057e09a803d177e0054bd386c702bd040ebe48203020600f434f853b13721b1c0b0894f248225ec15c8a63170a54c43784161966a0b2436389b90d3e14ec18381611236298cadb82b9022219ec2fa41039472080c59a803d222e069c4dc93d102060b24531891b00d5080e2a5803d222e566c1018a392396069c9e8932d14c5087e0528b9e840728e4af091172396069c16241a3abc200520afc5970d3e4bf47358e9b10de09ac0e087f930760a9a04ad6e1007b445c01e959b0496472c04a81a7029e0564029815b02be3e6404d828b1f21057e0ad96611d6d025601e91170496566c0298a3914ce2b0c366826f20e2535c516403da22e00f404a824b14cd02561259141007a445c04a91172b92053c0ac833b00a609a40af403da29600f20afc0fd1d6d00f60149117007a2ab417d815e807b445c01e815faf92014a01ed11705f600f453c4143a14e090c74c412d9016221a08cc4cd0105012608c8b1500920994096915922bd04b6024811904c6371c58a82652bc21c348af8a05034613c2090cea5030a387a08cc26304ea01246e382f70cd64064005870d2d5e0a94b76846f092a60649bb93550ca903a62dd828c81570b441678072809302ac02480e900160d7c86040ab809203a401d80ab021f05cc041403b80761422074c04904ea0c74aff810910ea57f4168817500e611242834049846e012422e844f08b2578428584dc809309d410d82f700920b3c0af977912950126074827504360bdc97f80ab07f601cc1ca8449009103a6168894b027a49c2055c2750156447413a80ab054a051c1538209085902ae0a080ab085a09d4aae815e8157557458a407da12600a419181ad000a01f4055822d01d23c04147900f041208e408c40ab843e09d451682210fe2377a03ec143000a06b41918203059e0afc1be82d304fe00a404c850f047201f470582311aa602f414c8f010242001c407812d2146043c7ab92ff1f465a4ca4880aa821f044408784c92dc20aca096c4cb074a0a446ee4121825a04848518f570996509211cd555145a313c6ef42039b1608e4aaa8a2d1bbe) (ReplayFast.packedGroup 6 0x224440387a70d9a0cfc1a0825504a618ac1288189039609340488111112e121c2c281990706090476a82c283975fec0b39555032f04d432a417981720c5403182c52f0222543bd88910f4e00ac128805304da05e40c481970347059caaa82cb1da61952030c2cb00c23a5a0cbc315049a06f40488111246209040cc81970296078a0c4c019035609340de811b32e602420bcc1a5034e0064909406381720c54015825102e24fdc18e81a5034e00640d08fda805702e40158179029a085431582e910ce493c03182c482f30ca43a68bda805705e4015887d2ae900ae0d181a5034202e418a8777005602440a7911280571f9c0e58647017205e40c481a3034a1c2c31586dd0056073c12081db14c60024bbb8ba106b610dc20041cf8dba069418a81cf27362e820e7c7e70f1a18ac05291a68397070c0bc41a382f2068c0e1c2ef00a5068e04a80b902f206244ae895904aa094c323827f0346024401c844102223d9c0e183231e9204cc6d182cd1ee61eb43d88ce30f0a371479f94f91eb2549c79b41c389a225320d1c70b0dba03ac1128159050e27220c4c2ff005105e605c862b06520854187814d05d21ef43bd8189034a0684c96832f222605e20c4c21505d21ee43d38271061e062412080a5246205e41974189842a0ba43dd8793061e093c0ed82d12b6e264c0484179a636024205cc2cf04a205e405c817127ee0c740d281a700a644c416f81a1289e0c040a58ee482f30b3c03582ff1e6650120b8c31d0129049e1908098822f43acbff8ac281732cc42ab82ce8143002c0924091952e024455d802906560bfc1808baf00a64fdc09340918142069419580910602014c1319883022d02460488baf282a2c22048c32b0122066c05081a509a2098c3868049225602e40a78ca5057263d44cc863b0a1902e629981712c060a02048c0a1034a0cac04880b9058205e40c484d102e105e6a6f8e7c81730284c4781a4812302e405081a506560cec286814f0d761dc443e8179012262349ea82b8817302840d280950172140419d8c0d058209a205ccb090142069404a83070656487c9e88e4b187e2ebc11781cb04c6162c3e78c0c81432c2419580a110fa44e445d8baf110e1d2487592071892392c05c86f7063a514ca3040b99c96143c0d395cf15760c74b5c92591819028605c80a1175d02e619580b9289e014a05cc0b90655045e08b819b181a068c6248b09152e0cac0e58baf2ff6052c3668bd28347303408b8441152e0cac04a831d060e0c8ca6f8baf16120b0417f8215116e18dc7168e6f0f760ad43d541178a1e045c54b832b09a2073c19681c318920c745d782c103460bfc73d41cf8a1e045cc418abb039e052462441cf8a1e045cc418abb152e1d3419541c3981a18cc54b84410656451c447910f116e2ebc13a97c31139045e0d28a970656098c55d8117024f1d3462441178102025205cd3df06ca30da050d889065502564a7897b012a4a5412b811726aa537c7b14095847e49044a7897b012a392c39e833b038602840938a868143029405c80a11565070e5168127829e068c7638fb3273a0aaa05cc0a511362a54050c1a31d3102564bd823f012a2bfc5cf830f038502564bd894f248208fc1d68363055a2c8447e8b071202054c31789610d9e02541b08ce7247e0e3c0f8881f103a1fac40384030902121c05080b9024e042cb1081cf1c4d0d8e4bd894f248208fc31b80a506c60c3c0a98e8726aa3e8a1b1c06b14c6087c5cf89d717590d769ee809a847f253c01c836312f608fc1ae920b1d8d095e4a7825686c725ec11f894f06761cf412bc35d1c96056211fc25729be00fa09cd377328a4dd209bc139047e04dc869435f86be0afa112c0eb04490d7e15982bb11360a8a0c1c88d03050d760c194e11e2d0d4619691b71bbd0b0658480a518190aae1258182853b0c749f64277924e424403541c3838642a2100c201172a519414e420184ee0ae41008b8905560b045c2835114c64f44920833b00d602941348a5886a3226c03542c1855608045c4861505810aae5c782ab17220a741008b890d3a55cc401887d14c64854ad9835084030a741558b9104ee0ae4100812d171d08061558b9104ee0ae414e820101e10d4688f8b84855701041af4277853a09dc5c882ab06ba2e3c2818419170a1f845c5427786a22e3cc7d827686a31b7414e860506c64c441a84363853a1814323869d0dc22e2498a8711170a2214421806b0012640c531435f85562e3a1aec2ab2ee22e3a13bc29104ed0aae14e860505560ffc98d835192f22e12155c29d166a1aa4ab694ef170a4c6c15c89b906a109de4a68a58828f051c0d6913c83173edc7b8818b1d39075e1698108828f09dc155938c81b303ac4a740c1813601f2039c3a5028e01ca019d68910a9003638280d90db21bf4005913f21be11f438280450066456487284bd06ba12848738f19013243340f88899001a5df41208e988067011436c86fd001644fc35990df026211f437090e7316a3c641c881f10b0200cc26490cd1026205440680b5018220940eb40c1818237546f8905707b2621206cc0d920810d768ac820d31663c620ebc1f103ae1f5486f83910e0a1b6437e847d0dc20d6c2b887d30b0e16841b483210c8e0fd41ee91f103c6424c741415f84e20a9a00ac01502bd0d6600a867e86a7)))) (q (q (ReplayFast.packedGroup 6 0x3b4c002865481470014ba88cf700523fa4b4483570ca90246190800501223bb4b4480a281230c840488e03000a3f34aaa8e7503023e4c1908005014602447698e0281230c846be80051f9a0204048850f014641fc2b48c8320fa5df473a81811f26142c203840f01ba0bb497f85ad07b60b9206ec0050642320c83f80810a1e3f3483e8d7d2efa39d40c08f930a16103c051846b0cbe0f6c97f40a39e923f344d0817f2ea23e4a048c321000a3f3405d80a3012206a2051cf212d123ea2048c77f0eb65a4c0498f9300ee5d4473a40438122395a006c00d0daa0254c70400d83ae003436a873b0c864904084941100860cb406f8e2680870424a6f809b01b9009e5cf87e117850036a4b84930daa49040f2804302b21c2c04a803d00261cec321810929024dd426082d709c2009c01086b303aa02bc006800501360912006c10922b200a47bc832d001a0d1410687068087525c02184930daa1cec2f992b524820f7409c82f880871b5439d86430be6490404a940b299e0bc49aa91d90d2e028c01e81090086061a051c6fd014612aa0f1c03d1bd9073eb448a6c8397392cb5c41c3843a0696ba8832c832303240599400831b06347b8418985c625d459e417980d65dac5834057a05a015c1458e7120460904823414385163c3c669410d8f5a0b3206ec005044d02ae48c91468087010c0d68323012a030405584cb028d010e9c78043028d03165838b2108162bfa021c14305a6002c0a294c302f20c8c06e8315028a530c04c8d8b213642ac6ee8125018a0e3c0fd8f570086530c04c810d2646274470540dd8132002c33580dd0312362c84d90ab1bba0494062838f03f623f44808f57021a09620c4c00b10421c34a30918f04ea11bc24a91b72e9e3a1418c829281bb002c0a2870b248257a498d86dd0e76037424494df0bc60a5c2b38af121563dcc0c88e9e8287026c0a294c306464e340648a2d013200f40a14179874a051437d84e28293324c3b0412d9b825d5c6df411785a6026a039c21103da115404e80730a7103c608480c1065903ae8c89553063d038e11889ff18625832066c85d29be213205cc94b0459024674a85111d2501ee30286030531018e0048a2d04060b6a02ac62127b60f9c0164053821201f4196404b80a60cda020ca2d282a002201cc095099a089200fc01f0012034c116804105b60c34438401f80820024516854501a623fc1164009893607640048051003e00e424c804b022e29ac38586d502b22524426404b89360024028801f007212640258a5b006e0864532916314d500e601c801f09360024028829f0096296c0ec845314ca458c535809506460a6a01cc01f001201440ec845314ca015453580950daa03ac01c80cc80ab012c00f800900a2114c5328055040206b40d58a5b03b21c9c03e80b914c648d44488091100e148c03187050db2162c071807a8123007c004805101221354228852e81731b5c14186fe8123012c52d801f14c648d4448880700c61b6490c807a80c7012c52d801f001201440ec87010962133462d807a8097012c03d800900a2007cad88a6b30b2126a025c04b0012014400f95b103b2133436c84fd09be01f4380404b8012014400f95b114d6112c2218a6519f2296200fc49b003e2994025848f14b5012e533804b017229aa025c01f14ca002402881d90a024c6c0a4807b0256487200fc0630096126c533800900a229ac00f8a590c1a151410b4063893600240288a5b00c629ac8f5801f0401018e323849b14ce1a74004809126522962025c009051a0142004c11714d60024532804b0082299a025c49b0096018c2c580f080c7018c100800914ca5dd40bc406383124ca424d404b822e29ac0318178801306940e18a6702f2045c535849b0c0a06242879573110a0024096807a8013212c42186470c86140c0048a630d86012a0e1ca6702f2045c53586470a1e126c1d98a59042610ec03d8e2f0012298a0d2c1a514c2126c9ef887d0a76062408b8a6b02f2070c281807b007251fcaf7822c838705e408b925514d506960bc811714d60624321870b0a1e126cab9888310fa1fec90a851d007a0ecc30c82e5034a10bc28c980506865554cc192c70a0601ea0d2c189093655cc443874902f2045c535912300c50626353849a82f3045c535817914ce062424d86050c12299420c8a608313296c4bc849a82f3296c24d817914b227cc03541798d8e126c34e8a5b03b24c5453286130aa24d243f0881d10de29843fd87a0822f519424d401f803e299c05cc6c12792126a048ca65324a0142031d31b00f5014e18d85910dc21c9c1a78d010ac900ae8f8951704610076015806300a628b419b86a9003a0efc11b887d118e48545d38ac2803b00ac53c806300a600ac19b86a929de55b4544887d003a045a031c02b27ba0c1c9fb8ac32f02223c90b8365066e4f7c556402b8172070c0158063017205e41288189049a06f4048844132e506260b380192aaa0cc4bfd93770ca905e630281a503421d34014830100a60d9463b86a527be221444388370e92145c1b28c7704a2193421d8553180e07041a340b980c602e418a802b04361c3416297810d9a224c44a88430e9205e4bfd836502960cd4bc582d1031206940d08bd330520cbc2628332831300ac0bc97fb029609fc05c831500c60b14bc088950ef6) (q (ReplayFast.packedGroup 6 0x20455f814f296a207c41188370efa1104045827527ba5fec1b297b5060e000c4858c730ef21fc4088897103263d040e08f3d096a12e40cf825b03e227ea045cabf000e2b245eb4081800e2df403b8bd701022afa043c0070072004c19d805d09a214a41a4819b157e053ca5a882323de1dd4443808716fa532406b4087957e001400398a1003231cc1d88bd681032df407e8007060200e462280130d4e1b4c13685cf0ffe11d4258821b021e1ae419d8ef280ef054c12482fd04de174c2e884ed05cd011602283308073001c009803900ee0fd488f83ad104647bc3be924f112a522455f824d029e22dc5eb8b2d062a029407d8435032a0d6c085819b0f6a129c0ad97c32d5e369c0b7869480ef001c00980390d4e020427e8077010e046438b93d30db21334060943b03721c04a359475029e0762043c0071576354c4708582810300e40039465184501de01c80771576001c9e68abf029e139c40f881d10861e7cbda8b2d3186428463f8b7d2f560d946394077802613340874039802600e455d96e100722aec27f80d901064f4498d813f002245bc10f8a6302b2053c0ed81608027457c028814f00ee2ee4587808100262c5a040c31518c2139c366981a80ef0144a228b0e808f55945318015863a0032003c2fb008e01dc15480072dc60aec00a83150565005600a8b1110461df419381a1029e065405282b280ef06cc17d404785f60c1c0a78047054e0c7420282a8808f0bec00a83270342001c16e860f05521b74159939b008d00560038015049a0bea00ac007002a133450b82e300721b6404181ad03560b8406082fb022603fc97f8705029e082c65d4015800e2aec03b82a9002a021c27e8319021e001c28d82a323f2223c8f08080810f0aec03b82a92912223c8f08b1105f501de003813f06a5001e00382a900ee392c18e92410e76190c1af4081a96a0bea003c007057e2aec15986d32926224408888073015001e15f9475054e1c9c08886d328e20b8c02782d305664bbca498007112622442588843100e121c1ad8081054653c491e408186720aec1548319057e1b4c17d814f04e501de153830b02be054c8a992a1056501be15c8afd1535016e0888324808b000c084403592960c7a003c2a9000e0afa017ce7305161a52003c6350b09000e01a802f0102000cba8895523e20084043831f023a1c3417b822b04f2105c3da4003805e00d40408005000e016c001831f024a54ec11194e6800700140148091014600d4040832100065a2418f82b11d95000e0148091000603e414580a301020c8405c831e800700d402280032d123c4a022c091006a00bc6c481ef2d123b7a001c007030202d4048812f000a028c01a856300b6020419080451d723c6c07680df12964bfc9058da108fa3c341c1806f0352355c408878300060b2405288da80df019c03782ed0a1e0c5c78c87ed0a1616b420783db07f9016e69c818113a6347a003c091000a395c0978563006a00bc10380a3005209841148ead1b864bbc73381ef00b63a446b78e952d123894145878b000e130c086405b812200bc9778e6703de08a46e180051d5a098c72b812f014600a40228e250516001c3d685630f160b341c2837f0dc23a7ca938e8a808b5a2401ac02f06420014130822b006a230c022818500b63314ba88ef480b712bc97780d4808b00140178321008900d60028f35005e08a46eb80bb00623424111822b04c6098404883cf014600a404088c3095e158c71c807701261d743b0875b0f8e1dfc0d4850f006a06dc79f81ef24da0df41e8831f05ba016c754814105aa45cc20780ea806b00a404880a3000a00bc1158d0904c2230c2578e590452375c79a80bb1c7201dc049875d0ed2036c01a83cf0eb61dfc0d4850f0102022c016888b0772142a06dc0db01ce4a6c754408b800a02441e78f35014600bc1148dd7017608ac6848261118612bc71c807701261d6c3bf81a90a1e1d843e3875d0ac600c41318029010204dc936837d07a20c7c16e805b1d52050416a840f22e500d60028091079e3cd4051802f0452375c05d822b1a12098446184af1c7201dc049875b0efe06a4287875d1cb2158c018826301020c84011808b026e49b41be83d10a16106c2078de70a12464c1028034826f07f40f78f7323263cfa075c37d1a1245c42348f6107960dfc7ac40459b123c1a01ad2d1251100be051809100520c84002825d04c6037c16e8957005e158c02280eb025e02d401a81371dae0a2c0914137ad12061479b4035805200d414481f506061f0c3d7878724da0b340c381c929f20df437085990362152c2e59351208903ae0148e5d05120c0c3e18787030e53e40d893511ccd01160148fbd05120c0c3e18787030e53e40d893511f7d00be06f821b0642255c38682dd04c6098405180910052020400297510152555417b80eb005e008403a80892c0e1e5402281370512048a09bcfbd017637da022cd95032e07147de8f871bee3fe40188045025e1dfc3468685035205fc2878f37202a1d4435a9891251604540ce84a1305604da0e2c28906061f0c3e287870ebe53e40498df8832f1d6c3e0809306060a246fb4187851207d40e240df81020c7a051c005014603764e4838b2aaa5a2472c40a3814600a400280dd037a05ea06ed751000a065c051d751000a028c75d8f1506ae) (ReplayFast.packedGroup 6 0x5a9c007955526f60884b94955300063942007c0492d4e5ce4484821b2126005c0218003024e0074015806b0f123eb4207800f21c9010e09c8e2680570b1c028822d0d4600ac16d804b1796213c2c584bb299a0c92015c22d0d460b1c315805104da5f2c01584b11dde548c7e494cd157100ae36382c7057a010c09382412562449200bc051009200e4516801700565a9c4848067015a5c7c1898a8d0e8e2a22015c039145a01440848045000600ac908811d01325c7c00e83130e8e2a3200bca2d009208b410d80eb02264bbcaaa8017029a00a404c804502ea4024145857c802f086c089955501d600e402496a71212082484380170a16195202ac22d00ae28b2024c2752f6a1fc4bfd91d90436463c001803906ca09fc16e80491296255c022818f01ce33dc93b91b7011a055c02a811913fe01d40a88029013208f403d8187084e0384796407b945a0c0c3e2875f012637e41208dc280935fec8ec821b231e000c13f82dd06464ddc014804902ae015403a8025010a01fc0968151037e42d40a480928093086c8c783230092049c00e97fb26ee0b1c01c830706ca002c38680e70d02338435f81c111ee04bc558807b042e0a62097c02902f63aecaaa81550ca9043e55893c90531036e07580451cfe043a02fc05f1ce9035e040814d01b6011406b8153025e0992057ca2d014a0c8c74e9355015e27e4536418f803201120b7cebd031e3784090c16f0241063e8288eaf0c9a39e2061c9ff04623434b204087810202fc061808726a906060ac8180831342a40c78e9c830f142c126850c83030604020814f829e00f47d9418183020616caa8040830301040bfc1bd195244fc1214073826e142a015c0032a2e537cbe1802b186206ec02240158c8e0052003c073000d02ae32380aa8287191c0a14179850a001a069c0d3000d007e00f800682ef581400340018002001a024c049000d05d60f4800682e3099c003416583fe001a01dc03b000d058ec47800682c3083c003415f8b86001a01bc037000d056e58a800682a705d4003414d84c6001a0a5c165000d05063238f4c827f191c1f4413b8c8e60aa09bc9c5000d04be80380068247371c003411d8c8e32ca08dc64702c504667cb800682274c9c003410d92be001a085c6472e8903fe323937881fb191c0e340fb88a6001a009c013000d03b6b97800681d724ec00340e5939a001a070c647075d037eae7800681b7562400340d9b1f6001a06bc25f000d0316323960881875f1c00340bb8e2a001a05cc6472a4d003e323800e816b191c29f40b38c8e4b42051d2bd000d025e28280068123191c2e4408b8b66001a043c63d000d020630a800680ef16fc003406b8c8e11a2033c64708cd016632385ca8073573c00ac015063a05c401c8a2d00b251840d38a8280b300e45168015063a05c4725873d0e1a069c005805880cb09ec14740478236047403380b2807300540238039063a0a7492091310f6e0424905935503e60d4201cce4b008e0c7401c4047800e392c18e851302e21cf40d39241263608b4023831b066e16440f0404780a255b4a2c8885150a2a24421990280734c44c7040278022051a009c26323e5003e02e9544801b0db42c44007801a003c02392e3008e003400992e7008e003455f8027008e003c16e800d000e1a9c17f803901f2160ca0282d3249e2224150871303a61de201cc00f000e0bfc0bb886b0ee1009e023800f001a001c0098b7d157e53240d0814d01c9003e009850f001a001c353802715765e9c032800f17ae4184a7a884f0dd6182459e858b30a1003e009850f15765e9c01c9441001e439424484910dee3bc40d3897f20f9003e023800f0026003455d829524262afa032c0130a1e009c55d97a709b200e6870800f21bd009e013800d0026143c02380070d4e00f455f8039034252d40a7881d10461df4bda8b2d062a064c0ca80a51846630c63481e72866518c0ed8b7d055e0b4c8114047a8ca001a01cc013157e31140d080c2804f003400380130a1e1a9c5eb9061246e1b3444794a9242e182487d8bc3069609dc2ee9564801b00e455d800d063a001c353802702f2505400380130d4e2eb42599435100a47843fc84e5209a176c07c938504d64474a1d402780722aec006831d263601ac032821f000e003418e8b9f223e207c3c980650c6e0c1c009850f004e25e404b85d3244e011a035c06b000e01dca0a8ad280d700340018013000e51fc1f784b10336491201cd6e10072004c28797a72696299201cc0130a1e5e9c370803900d613642838e4b063a001c35393fd0e82427c18a80c504da2b4a035c4ad063a392c28980130a1e1b840d38013000e167c09d40398026143cbd386e1063a5b8c26c81cb001e427418a8b07000e1e04009c013012201ac0438080802701ac040831901221b2c00380a30026062402089e1029e25f42eb862d0115004e009809100d600e404085d7096202d413280830a1a113422380e1008902d60cd94b10296053cbfd8122814701aca388080812300e40358081152a2c04583408b89621712043cc55157501ae00981710116004c04a8307000e01040a794b5104647bc3be8887010e01ac088895103322aecad8821e810f1a9c17f80868117004c04a83070072001c54a8171175a08d45834087a9722482040c007007231145088a15010e))) (q (ReplayFast.packedGroup 6 0xcb400080af0625004ea3280410072004c00390008027002400f80d300422ae4009808b00ee44d40754021801202040bb401380121b4429e814d01da004c069822d04da025c086898b1519002601780210012029c0208015004d00be0048041002a008454d80278a120074905921c804300240208015004e28b401783070006026412a80212f6a00c416d8a9b0c0a00ec44195668077044436988d711a60b6c51687a7100e2104a18848706b600ec55c81db247a522c6d182c28077190436b960a80630024020802f000602640148a2d04aa094c183862b05ba1b343948891112a1e9c403877b00620bd419e8325060a016ca1887c30f8a121c1c1898902fa0b0c0988cea806328b4315802f060e6562017c041000e010400a802f000a014a017c00900821c3484981831fba42a40238f5f245a5df4ba880f301ea099424e8ddc804f01040038009008200540138031284a143401740318012010400a850d0105009e5168009008200540d58031004e06b4a7094df0e0a162c141845703ca02ac44988431aa2029406a40098082002402180250096005400480490075012eaba803a809308b4441887d242a06d488f948b151a0dbc55c4043807600240128ee90459009636c800b04ea1bdc1eb80e92e4d0026003802500c600244ca803a804b0094004403b80760054020403b8082010c16d803b063200f443890e5045a1a6450b4043800e0d3a01dc2db0076001c0ee403b899a0b6c01d8537062500ee38b84fd01fa04d400e4021800e010200dc03b0a4a010c00d800307de008201dc5250036149401d40438a4a006c29297572d12389a01fd6af0a7100ee19d90b5000e0572019c18100660bacbd1870d000e00ec01f80030302001c19d82311ca201b4104820b22ee625c1db8704807f0cec126906b31e233dca8e95551da60344a29816f093a14e201dc181000e00cc00a818706760bb4bd1870d06aa110c5f184212a7a33dc76980032e8e5d540b783b701361c12019c0030046093401d81608063045c03e401182b20042012d6e1004900be32a935514d900960128605002a1a24020402b82b20072012c0150652505416740238072036404a870b02b20604020801d00160cec39a8665048500760088005003a0c8c0c78184803b004400e8fb70322062200ecfb7031a42a4014818b00220c8c83f8011000a026400e8133002225147db81f9004600c403c816b017a0e341c194df081a435a011d5551c2d00760088359076e4382008cdb706b2020c00e816d01f2328c1ac94251392004200ec1cf2aaa0d64011805d1ba600741ac805d048d008e00e955506b2137c38c8010803b555400e81810046198400181668047008c1ac942509bd008e023835900ba167200ec359003a008c29895551ba6010413a80bf0bd60bda011c01d001604942ce401d94da0d64050803e802f0c8c026400f81925ce2003c007009200740d3800f0436000c1308221002d00760078003000a070c464400f8092001c00781a70032068a007c007001e00640b39555003a00fc030401d859654ec32a400f8072001c126800f02c61432007c007001e00e4024821b003a00868ba99470661007612681bd1e2a445407780cf31e25b44310801d01723cb200ed2290a19003e007824d037a012410d870d05ee1a1434698911cb226c4654400f837a012410d870d2aaa5df408c8ea7001e554c0618f2c801f02140074007803a000c0108007001f5ed40114007800e008400e80030092086c386800f02323a9c1188c312f6a055c0ea80c301ce364c03692ef000600aa007c00700420074001800f0092086c012806900da027c43c917725de0824105815f00570cc40018a2d009208b400c811f0052050c02f4025800e00e4007804919ee00940608ef104ca00fc0f598b4804b5ed40ef800719ee3b4c00e8003145a01241168025003200bc734402580920074001800f000e33dc19d8042800f008400e80030072003c024821b05ee554c1358065004600940158007013e5a9c019400784fa1a5c342804904361884231809d046654ac1da834d0df215ec62e8399018a06ac06d80450676001a015c22d00d2027c43c81d1041606d40af86cd2412043c6578890804b086c17b827d2aa601240b38e5104620cec036972925de041402a40238092555418480a8804300740018a2d0072003c024821b0e1a008c010802505ee1a340159555011204640b38fad1ca230c406180e3067601a40368397015a045427e806f02223daa015c0250042000c01c8049005600cc06093751cb100ce10d82f700921c34019833b031d00ce3468685008604040194043845a0154977807080573a9c04740258042008c0018a2d009208b4012808500fe0cec728823100da5ca4977810500ad00760078049043644c49f68a1f010a005e01c80f102120014021400f807228b400b8049045a086c386800f010202ec0a680eb0226052c1488cf733025b6497796a700ad003e10d9093002e01443868029001e0424022800300324844a078099003a00ac025896d019e25a4033813f0169019e04c8049045a086c38680670c4245ec04881431bdd019ec788f8508760c44c5b8a7c809701140848003281e00ac04c801d2422086c024822d04623eb461892ef02160164164903b05e63862015c0492aaa46dc750400f8092) (q (ReplayFast.packedGroup 5 0x5640054005800e0014040800b00120bb44e9800d008a0534043811326ee0b6400780731d2d003e00580052e96059404e8290801b003419d8011000a05e4003400d801a00140a6833102e2001a006c0050302056c00280d70301002e002814f0016003406b801d00165fec002814f004609340de94e1063e0082006c005029e03ec06e400b829e05fc00e4005800a003419d80131e2a00140058013001e003419d803e8027003c0018158801f001411c800d801e0034015801d23b25e8c073802d010a000c32a400fad12003601580050006007409a86551186031c75d400b800a0ef4002805d0016020c00d8f7880170014290801d00ba092a002c00f002a00640ac8005262e04f40134005801e0054005801902b2001404c8181002e004c7c2864d0019004e007800b0026006400a8181004a1cdc19180050e1603240e6955513d206bc15081690ab604ea006c019001e00540c0800b002e004c0ac801f00520ecc01287350e6e0014a07921106461c2c2138eab00b2024408d8619001a032c8bd40298032003c00a81810016005c0ac803d0199009600a802a8017003c00a81810016006409581590049009e01e8ca8801f0064001802b0032003c00181810016503c908804d1652538408384a1098233c40c3400f8032000c0ac831f0212003c78b4019807a004c00390b51ef2057478a401380260114009802705a644fc8ba80188027009c0098003063e04f48c6870b0daa16d2013c0270006503c08b818102b20a942a18e010476078a013c029004e00f4c4b8ed32aaa04847f640279dd63de2012c03d004302dc71a401f8522090a00cc0b10001000e00380090646006400181f72235000e00c801d003e00e428480250012007c00c8003028a06bc0678eb0800700e400f85090db2142c00c80090646000c2a1870105ee17ac0108123014625a415b40218e1a142436c85432e5a23b4aa9939f040a02cc07f81ae803f002400c8323076e150c88d4019803205cc00480f70066000200cc00900060c8cbda8021009e651c00c86d902520bb4013972d0952055400f4027a81e484421c8e5080330024001801900721422010d211281e5ed40048323000600e4010803503aa1acc00c8e5108721b94380402180124844191994701ca00940a38e5f02821c1200fc00102060004b6891148013001c00480010027045c0844009a7ba44c4004800127da09f40849175084500261839131060e00240d2830700264ddc0844013933a00260048001060e0d72004c30702110006020821b000e1c3400480810002037c0a6813700e600dc28640018026002410d870d01020534089818f0032) (ReplayFast.packedGroup 0 0x4003800300720012001c003000f)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37939 : (runProg 6 (evenMask 217) (s37939,get4 s37939 0) p37939).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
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
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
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
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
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
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z708 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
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
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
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
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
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
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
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
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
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
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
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
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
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
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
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
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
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
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z3967 := (m.poolC true [61] [1, 2] 1 0 (by decide))
  have Z3970 := (m.poolC true [62] [1, 2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4005 := (m.poolC true [13, 38] [1] 0 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4013 := (m.poolC true [13, 42] [1] 0 0 (by decide))
  have Z4014 := (m.poolC true [13, 42] [1] 1 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4029 := (m.poolC true [13, 50] [1] 0 0 (by decide))
  have Z4030 := (m.poolC true [13, 50] [1] 1 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4033 := (m.poolC true [13, 55] [1] 0 0 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4035 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4043 := (m.poolC true [13, 61] [2] 0 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4189 := (m.poolC true [22, 25] [1] 0 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4197 := (m.poolC true [22, 28] [1] 0 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4199 := (m.poolC true [22, 28] [2] 0 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4209 := (m.poolC true [22, 38] [1] 0 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4217 := (m.poolC true [22, 42] [1] 0 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4229 := (m.poolC true [22, 49] [1] 0 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4233 := (m.poolC true [22, 50] [1] 0 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4237 := (m.poolC true [22, 55] [1] 0 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4239 := (m.poolC true [22, 55] [2] 0 0 (by decide))
  have Z4241 := (m.poolC true [22, 59] [1] 0 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4249 := (m.poolC true [22, 62] [1] 0 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4269 := (m.poolC true [25, 38] [1] 0 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4277 := (m.poolC true [25, 42] [1] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [1] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4301 := (m.poolC true [25, 59] [1] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4377 := (m.poolC true [28, 38] [1] 0 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4385 := (m.poolC true [28, 42] [1] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [2] 0 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4397 := (m.poolC true [28, 49] [1] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4409 := (m.poolC true [28, 59] [1] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4501 := (m.poolC true [37, 59] [1] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4529 := (m.poolC true [38, 49] [1] 0 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4533 := (m.poolC true [38, 50] [1] 0 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4537 := (m.poolC true [38, 55] [1] 0 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4541 := (m.poolC true [38, 59] [1] 0 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4597 := (m.poolC true [42, 49] [1] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4605 := (m.poolC true [42, 55] [1] 0 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4677 := (m.poolC true [49, 55] [1] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [2] 0 0 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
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
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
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
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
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
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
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
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6117 := (m.poolC false [9, 18] [48] 0 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6153 := (m.poolC false [9, 45] [48] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6221 := (m.poolC false [10, 46] [48] 0 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6229 := (m.poolC false [10, 63] [48] 0 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6273 := (m.poolC false [12, 43] [48] 0 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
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
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h27 h42 h45 h46 h47 h64 h78 h79 h86 h87 h91 h94 h96 h106 h109 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u45 := posOk (f:=f) (i:=45) ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mpr h45)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u22 := (R u86 Z1076 86)
  have u32 := (R u96 Z1606 96)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u57 (R u53 (R u45 Z3122 45) 53) 57)
  have u41 := (R u57 (R u45 (R u42 Z2089 42) 45) 57)
  have good : Claims4 f s37939 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3715,Z7513,(R u1 Z4 1)⟩,⟨(R u68 Z1002 68),Z4702,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R Z2002 u47 47),Z5701,(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨Z2753,(R Z6829 u94 94),Z2753,Z2753⟩⟩,⟨⟨(R u65 Z207 65),Z3875,(R (R Z7732 u64 64) u128 128),(R u65 Z207 65)⟩,⟨Z1290,(R Z4852 u78 78),Z1290,Z1290⟩,⟨(R (R Z2210 u41 41) u47 47),Z5866,(R (R Z2210 u41 41) u47 47),(R (R Z2210 u41 41) u47 47)⟩,⟨(R u121 Z2932 121),(R (R (R Z7000 u64 64) u94 94) u128 128),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R Z487 u78 78),(R Z4239 u87 87),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1519,(R Z5265 u87 87),Z1519,Z1519⟩,⟨Z2435,(R Z6224 u47 47),Z2435,Z2435⟩,⟨(R Z3101 u128 128),(R (R Z7144 u64 64) u128 128),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨(R u15 Z707 15),Z4512,(R u15 Z707 15),(R u15 Z707 15)⟩,⟨(R u4 Z1825 4),Z5416,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2659,(R (R Z6554 u46 46) u94 94),Z2659,Z2659⟩,⟨Z3471,(R Z7304 u47 47),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3739,(R Z7578 u94 94),(R u65 Z28 65)⟩,⟨(R u117 Z1069 117),Z4726,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2023,Z5748,Z2023,Z2023⟩,⟨(R u117 (R u86 Z2789 86) 117),(R Z6898 u47 47),(R u117 (R u86 Z2789 86) 117),(R u117 (R u86 Z2789 86) 117)⟩⟩,⟨⟨Z281,(R (R Z3982 u78 78) u87 87),Z7789,Z281⟩,⟨(R Z1335 u94 94),(R Z4885 u78 78),(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨Z2233,Z6002,Z2233,Z2233⟩,⟨(R u57 (R u42 Z2949 42) 57),Z7038,(R u57 (R u42 Z2949 42) 57),(R u57 (R u42 Z2949 42) 57)⟩⟩,⟨⟨(R u4 Z548 4),Z4286,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u96 Z1637 96),(R Z5303 u87 87),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2485,Z6294,Z2485,Z2485⟩,⟨(R (R Z3207 u94 94) u128 128),Z7179,(R (R Z3207 u94 94) u128 128),(R (R Z3207 u94 94) u128 128)⟩⟩,⟨⟨(R u15 Z762 15),Z4551,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u68 Z1862 68),Z5539,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2691,Z6666,Z2691,Z2691⟩,⟨Z3570,(R Z7367 u47 47),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3787,(R (R (R Z7629 u46 46) u64 64) u128 128),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1135,(R (R Z4783 u78 78) u87 87),Z1135,Z1135⟩,⟨Z2056,Z5811,Z2056,Z2056⟩,⟨(R u117 Z2844 117),Z6927,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u4 Z351 4),(R Z4033 u78 78),(R (R Z7817 u64 64) u128 128),(R u4 Z351 4)⟩,⟨(R u27 Z1364 27),(R Z4901 u78 78),(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R u42 Z2255 42),Z6094,(R u42 Z2255 42),(R u42 Z2255 42)⟩,⟨(R u57 Z3000 57),Z7073,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u68 Z587 68),Z4375,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1706,Z5338,Z1706,Z1706⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6378,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3263,(R Z7234 u46 46),Z3263,Z3263⟩⟩,⟨⟨Z864,Z4614,Z864,Z864⟩,⟨Z1928,Z5572,Z1928,Z1928⟩,⟨Z2713,Z6725,Z2713,Z2713⟩,⟨Z3599,(R Z7424 u94 94),Z3599,Z3599⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3835,(R Z7678 u46 46),(R u68 Z165 68)⟩,⟨(R u96 (R u86 Z1222 86) 96),(R Z4820 u78 78),(R u96 (R u86 Z1222 86) 96),(R u96 (R u86 Z1222 86) 96)⟩,⟨Z2078,Z5849,Z2078,Z2078⟩,⟨Z2904,Z6962,Z2904,Z2904⟩⟩,⟨⟨(R u1 Z395 1),(R Z4198 u87 87),(R (R (R Z7847 u47 47) u64 64) u128 128),(R u1 Z395 1)⟩,⟨(R Z1469 u61 61),(R Z5228 u87 87),(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨Z2293,Z6150,Z2293,Z2293⟩,⟨Z3052,(R Z7114 u46 46),Z3052,Z3052⟩⟩,⟨⟨Z653,Z4414,Z653,Z653⟩,⟨Z1782,Z5397,Z1782,Z1782⟩,⟨Z2602,Z6462,Z2602,Z2602⟩,⟨Z3378,(R (R Z7277 u64 64) u128 128),Z3378,Z3378⟩⟩,⟨⟨(R Z966 u87 87),Z4680,(R Z966 u87 87),(R Z966 u87 87)⟩,⟨Z1967,Z5660,Z1967,Z1967⟩,⟨(R (R u53 Z2736 53) u61 61),(R Z6775 u46 46),(R (R u53 Z2736 53) u61 61),(R (R u53 Z2736 53) u61 61)⟩,⟨Z3674,(R (R Z7473 u64 64) u128 128),Z3674,Z3674⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3721,(R Z7522 u94 94),(R u1 Z14 1)⟩,⟨(R u68 Z1010 68),Z4707,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z2007,Z5707,Z2007,Z2007⟩,⟨(R u53 Z2758 53),(R Z6853 u47 47),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u65 Z214 65),Z3879,(R (R (R Z7747 u64 64) u94 94) u128 128),(R u65 Z214 65)⟩,⟨Z1299,(R Z4856 u78 78),Z1299,Z1299⟩,⟨Z2216,Z5870,Z2216,Z2216⟩,⟨(R u121 Z2936 121),Z7014,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),(R Z4245 u87 87),(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨(R u27 Z1564 27),(R Z5282 u87 87),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R (R Z2450 u79 79) u109 109),(R (R Z6232 u64 64) u128 128),(R (R Z2450 u79 79) u109 109),(R (R Z2450 u79 79) u109 109)⟩,⟨(R u121 (R u117 Z3136 117) 121),(R (R Z7151 u64 64) u128 128),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u15 Z713 15),Z4530,(R u15 Z713 15),(R u15 Z713 15)⟩,⟨(R u4 Z1833 4),Z5525,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2665,(R (R Z6598 u64 64) u128 128),Z2665,Z2665⟩,⟨Z3495,(R Z7329 u47 47),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3759,(R (R Z7587 u64 64) u128 128),(R u65 Z32 65)⟩,⟨(R u86 Z1114 86),Z4732,(R u86 Z1114 86),(R u86 Z1114 86)⟩,⟨Z2027,Z5752,Z2027,Z2027⟩,⟨(R u53 Z2809 53),Z6902,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R (R Z328 u79 79) u87 87),(R Z3996 u78 78),(R (R (R Z7795 u47 47) u64 64) u128 128),(R (R Z328 u79 79) u87 87)⟩,⟨(R Z1340 u94 94),(R Z4889 u78 78),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2238,(R Z6018 u47 47),Z2238,Z2238⟩,⟨(R u57 Z2953 57),(R (R Z7052 u64 64) u128 128),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u4 Z557 4),Z4293,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R (R u96 (R Z1654 u94 94) 96) u128 128),(R Z5307 u87 87),(R (R u96 (R Z1654 u94 94) 96) u128 128),(R (R u96 (R Z1654 u94 94) 96) u128 128)⟩,⟨Z2493,(R Z6310 u94 94),Z2493,Z2493⟩,⟨(R (R (R Z3232 u47 47) u61 61) u64 64),(R (R Z7187 u64 64) u128 128),(R (R (R Z3232 u47 47) u61 61) u64 64),(R (R (R Z3232 u47 47) u61 61) u64 64)⟩⟩,⟨⟨(R Z784 u32 32),Z4597,(R Z784 u32 32),(R Z784 u32 32)⟩,⟨(R u53 Z1874 53),Z5553,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2695,Z6682,Z2695,Z2695⟩,⟨Z3577,(R (R Z7387 u64 64) u128 128),Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3799,Z7641,(R u68 (R u65 Z115 65) 68)⟩,⟨Z1151,(R Z4790 u78 78),Z1151,Z1151⟩,⟨Z2062,Z5815,Z2062,Z2062⟩,⟨Z2865,Z6933,Z2865,Z2865⟩⟩,⟨⟨(R u68 Z365 68),(R Z4039 u78 78),Z7825,(R u68 Z365 68)⟩,⟨(R u27 Z1398 27),(R Z5196 u87 87),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2267,Z6106,Z2267,Z2267⟩,⟨(R u57 Z3010 57),(R Z7079 u47 47),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z595,Z4386,Z595,Z595⟩,⟨(R u42 Z1729 42),Z5359,(R u42 Z1729 42),(R u42 Z1729 42)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6402,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3337,(R (R Z7247 u64 64) u128 128),Z3337,Z3337⟩⟩,⟨⟨(R Z890 u22 22),Z4653,(R Z890 u22 22),(R Z890 u22 22)⟩,⟨(R Z1949 u46 46),Z5576,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨Z2717,Z6737,Z2717,Z2717⟩,⟨Z3613,Z7439,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3841,(R (R Z7687 u64 64) u128 128),(R u68 Z169 68)⟩,⟨(R u96 Z1228 96),(R Z4824 u78 78),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2082,Z5853,Z2082,Z2082⟩,⟨(R Z2909 u128 128),Z6976,(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4209 u87 87),(R (R (R Z7852 u47 47) u64 64) u128 128),(R u65 Z421 65)⟩,⟨(R Z1473 u61 61),(R Z5232 u87 87),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R (R (R (R u45 Z2319 45) u46 46) u47 47) u61 61),(R (R Z6166 u64 64) u128 128),(R (R (R (R u45 Z2319 45) u46 46) u47 47) u61 61),(R (R (R (R u45 Z2319 45) u46 46) u47 47) u61 61)⟩,⟨(R Z3073 u64 64),Z7123,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z658,Z4478,Z658,Z658⟩,⟨Z1790,Z5402,Z1790,Z1790⟩,⟨Z2609,(R (R Z6490 u64 64) u128 128),Z2609,Z2609⟩,⟨Z3415,(R (R Z7287 u46 46) u47 47),Z3415,Z3415⟩⟩,⟨⟨Z970,Z4685,Z970,Z970⟩,⟨Z1971,Z5675,Z1971,Z1971⟩,⟨(R u117 Z2740 117),(R Z6783 u94 94),(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3682,(R (R Z7483 u46 46) u47 47),Z3682,Z3682⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3727,Z7550,(R u65 Z20 65)⟩,⟨(R u68 Z1016 68),Z4717,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z2012,Z5734,Z2012,Z2012⟩,⟨(R u117 Z2781 117),(R (R Z6873 u64 64) u128 128),(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨Z228,Z3883,(R (R (R Z7763 u46 46) u47 47) u94 94),Z228⟩,⟨Z1311,(R Z4870 u78 78),Z1311,Z1311⟩,⟨Z2221,Z5958,Z2221,Z2221⟩,⟨(R u121 Z2940 121),(R (R Z7021 u64 64) u128 128),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u27 (R u15 Z512 15) 27),(R Z4250 u87 87),(R u27 (R u15 Z512 15) 27),(R u27 (R u15 Z512 15) 27)⟩,⟨Z1568,(R Z5295 u87 87),Z1568,Z1568⟩,⟨Z2472,Z6266,Z2472,Z2472⟩,⟨(R (R (R Z3179 u46 46) u61 61) u64 64),Z7165,(R (R (R Z3179 u46 46) u61 61) u64 64),(R (R (R Z3179 u46 46) u61 61) u64 64)⟩⟩,⟨⟨(R u15 Z722 15),Z4538,(R u15 Z722 15),(R u15 Z722 15)⟩,⟨(R u4 Z1838 4),Z5529,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2671,Z6634,Z2671,Z2671⟩,⟨Z3539,(R Z7350 u47 47),Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3775,(R (R (R Z7596 u64 64) u94 94) u128 128),(R u4 (R u1 Z36 1) 4)⟩,⟨(R (R u86 Z1123 86) u94 94),(R (R Z4773 u78 78) u87 87),(R (R u86 Z1123 86) u94 94),(R (R u86 Z1123 86) u94 94)⟩,⟨Z2032,Z5801,Z2032,Z2032⟩,⟨(R u53 Z2819 53),Z6910,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z334,(R Z4013 u78 78),Z7803,Z334⟩,⟨(R u27 Z1346 27),(R Z4893 u78 78),(R u27 Z1346 27),(R u27 Z1346 27)⟩,⟨Z2242,Z6034,Z2242,Z2242⟩,⟨(R u121 Z2973 121),Z7062,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u4 Z564 4),Z4302,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R (R u96 (R Z1658 u94 94) 96) u128 128),(R Z5311 u87 87),(R (R u96 (R Z1658 u94 94) 96) u128 128),(R (R u96 (R Z1658 u94 94) 96) u128 128)⟩,⟨Z2502,Z6330,Z2502,Z2502⟩,⟨(R (R Z3237 u47 47) u61 61),(R Z7198 u46 46),(R (R Z3237 u47 47) u61 61),(R (R Z3237 u47 47) u61 61)⟩⟩,⟨⟨Z811,Z4604,Z811,Z811⟩,⟨(R u53 (R u45 Z1891 45) 53),Z5557,(R u53 (R u45 Z1891 45) 53),(R u53 (R u45 Z1891 45) 53)⟩,⟨Z2701,(R (R (R Z6700 u46 46) u64 64) u128 128),Z2701,Z2701⟩,⟨Z3585,(R Z7393 u46 46),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3809,(R (R (R Z7651 u64 64) u94 94) u128 128),(R u4 Z153 4)⟩,⟨Z1182,(R Z4795 u78 78),Z1182,Z1182⟩,⟨Z2067,Z5840,Z2067,Z2067⟩,⟨(R Z2881 u64 64),Z6940,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4044 u78 78),(R (R Z7832 u64 64) u128 128),(R u68 Z372 68)⟩,⟨(R u96 Z1432 96),(R Z5202 u87 87),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2276,Z6118,Z2276,Z2276⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7088,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R u45 Z609 45),Z4395,(R u45 Z609 45),(R u45 Z609 45)⟩,⟨(R Z1760 u106 106),Z5369,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2581,Z6422,Z2581,Z2581⟩,⟨Z3352,(R (R (R Z7256 u64 64) u94 94) u128 128),Z3352,Z3352⟩⟩,⟨⟨(R u86 Z903 86),Z4666,(R u86 Z903 86),(R u86 Z903 86)⟩,⟨Z1957,Z5580,Z1957,Z1957⟩,⟨(R u53 Z2724 53),Z6743,(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3639,(R Z7447 u94 94),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3860,Z7700,(R u68 Z173 68)⟩,⟨(R u57 (R u27 Z1248 27) 57),(R Z4842 u78 78),(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩,⟨(R u42 Z2151 42),Z5858,(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨(R u57 Z2916 57),(R Z6988 u46 46),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4220 u87 87),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1495 u94 94),(R Z5252 u87 87),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R (R Z2395 u106 106) u109 109),Z6190,(R (R Z2395 u106 106) u109 109),(R (R Z2395 u106 106) u109 109)⟩,⟨(R Z3078 u64 64),(R Z7131 u94 94),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨Z666,Z4494,Z666,Z666⟩,⟨Z1808,Z5407,Z1808,Z1808⟩,⟨Z2623,Z6506,Z2623,Z2623⟩,⟨Z3451,(R (R (R Z7291 u47 47) u64 64) u128 128),Z3451,Z3451⟩⟩,⟨⟨(R u4 Z980 4),Z4692,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1975,Z5679,Z1975,Z1975⟩,⟨(R u117 Z2744 117),(R Z6789 u46 46),(R u117 Z2744 117),(R u117 Z2744 117)⟩,⟨Z3691,(R (R (R Z7487 u47 47) u64 64) u128 128),Z3691,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3733,Z7567,(R u65 Z24 65)⟩,⟨(R u117 (R u86 Z1056 86) 117),Z4721,(R u117 (R u86 Z1056 86) 117),(R u117 (R u86 Z1056 86) 117)⟩,⟨Z2018,Z5742,Z2018,Z2018⟩,⟨(R u117 Z2785 117),(R (R Z6883 u64 64) u128 128),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R Z254 u22 22),Z3954,(R (R (R Z7768 u64 64) u94 94) u128 128),(R Z254 u22 22)⟩,⟨Z1328,(R Z4874 u78 78),Z1328,Z1328⟩,⟨Z2225,Z5974,Z2225,Z2225⟩,⟨(R u121 Z2945 121),(R (R (R Z7033 u46 46) u64 64) u128 128),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R Z543 u91 91),Z4269,(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R u27 (R u15 Z1572 15) 27),(R Z5299 u87 87),(R u27 (R u15 Z1572 15) 27),(R u27 (R u15 Z1572 15) 27)⟩,⟨(R (R Z2480 u46 46) u64 64),(R Z6278 u46 46),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨(R (R Z3183 u46 46) u61 61),(R (R (R Z7169 u46 46) u64 64) u128 128),(R (R Z3183 u46 46) u61 61),(R (R Z3183 u46 46) u61 61)⟩⟩,⟨⟨(R (R u15 Z731 15) u47 47),Z4544,(R (R u15 Z731 15) u47 47),(R (R u15 Z731 15) u47 47)⟩,⟨(R u68 Z1854 68),Z5535,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2680,(R (R Z6652 u64 64) u128 128),Z2680,Z2680⟩,⟨Z3547,(R (R Z7359 u47 47) u94 94),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3782,(R (R Z7617 u64 64) u128 128),(R u68 (R u65 Z62 65) 68)⟩,⟨(R (R u86 Z1127 86) u94 94),(R (R Z4779 u78 78) u87 87),(R (R u86 Z1127 86) u94 94),(R (R u86 Z1127 86) u94 94)⟩,⟨Z2040,Z5805,Z2040,Z2040⟩,⟨(R u117 Z2833 117),(R (R Z6916 u64 64) u128 128),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u4 Z341 4),(R Z4028 u78 78),(R (R Z7811 u64 64) u128 128),(R u4 Z341 4)⟩,⟨(R u27 Z1353 27),(R Z4897 u78 78),(R u27 Z1353 27),(R u27 Z1353 27)⟩,⟨(R u42 Z2246 42),(R Z6062 u94 94),(R u42 Z2246 42),(R u42 Z2246 42)⟩,⟨(R u121 Z2979 121),(R (R Z7067 u64 64) u128 128),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u68 Z580 68),Z4309,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u65 Z1692 65),Z5333,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2506 u128 128),(R (R Z6348 u64 64) u128 128),(R Z2506 u128 128),(R Z2506 u128 128)⟩,⟨(R Z3258 u128 128),(R Z7217 u94 94),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R u65 Z843 65),Z4609,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u117 Z1909 117),Z5568,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2706,(R (R Z6710 u64 64) u128 128),Z2706,Z2706⟩,⟨Z3593,(R (R Z7397 u64 64) u128 128),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3828,(R (R Z7666 u64 64) u128 128),(R u68 Z161 68)⟩,⟨(R Z1207 u32 32),(R Z4814 u78 78),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2072,Z5844,Z2072,Z2072⟩,⟨Z2892,Z6953,Z2892,Z2892⟩⟩,⟨⟨(R u68 Z379 68),(R Z4048 u78 78),(R (R Z7842 u64 64) u128 128),(R u68 Z379 68)⟩,⟨(R u96 Z1439 96),(R Z5207 u87 87),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨(R Z2289 u106 106),Z6138,(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R u121 Z3028 121),Z7098,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R (R (R Z648 u78 78) u79 79) u109 109),Z4409,(R (R (R Z648 u78 78) u79 79) u109 109),(R (R (R Z648 u78 78) u79 79) u109 109)⟩,⟨(R Z1764 u106 106),Z5386,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2585,Z6442,Z2585,Z2585⟩,⟨Z3359,(R (R Z7271 u64 64) u128 128),Z3359,Z3359⟩⟩,⟨⟨(R u27 Z922 27),Z4674,(R u27 Z922 27),(R u27 Z922 27)⟩,⟨Z1963,Z5584,Z1963,Z1963⟩,⟨(R u53 Z2729 53),Z6768,(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3645,(R Z7457 u46 46),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u1 Z180 1),Z3866,(R (R Z7726 u64 64) u128 128),(R u1 Z180 1)⟩,⟨(R u121 Z1271 121),(R Z4846 u78 78),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R u42 (R Z2161 u41 41) 42) u46 46),Z5862,(R (R u42 (R Z2161 u41 41) 42) u46 46),(R (R u42 (R Z2161 u41 41) 42) u46 46)⟩,⟨(R u57 Z2927 57),(R Z6995 u94 94),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z440,(R Z4233 u87 87),Z440,Z440⟩,⟨Z1499,(R Z5259 u87 87),Z1499,Z1499⟩,⟨(R (R (R Z2399 u78 78) u106 106) u109 109),Z6214,(R (R (R Z2399 u78 78) u106 106) u109 109),(R (R (R Z2399 u78 78) u106 106) u109 109)⟩,⟨Z3094,Z7138,Z3094,Z3094⟩⟩,⟨⟨(R Z676 u46 46),Z4502,(R Z676 u46 46),(R Z676 u46 46)⟩,⟨Z1816,Z5412,Z1816,Z1816⟩,⟨Z2639,Z6526,Z2639,Z2639⟩,⟨Z3462,Z7298,Z3462,Z3462⟩⟩,⟨⟨(R u4 Z987 4),Z4697,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1990,Z5692,Z1990,Z1990⟩,⟨(R u117 Z2749 117),(R (R Z6817 u64 64) u128 128),(R u117 Z2749 117),(R u117 Z2749 117)⟩,⟨Z3708,(R (R Z7500 u64 64) u128 128),Z3708,Z3708⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3716,(R Z7518 u46 46),(R u1 Z7 1)⟩,⟨(R u68 Z1004 68),Z4704,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R Z2003 u47 47),Z5704,(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u53 Z2754 53),(R (R Z6838 u64 64) u128 128),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u65 Z208 65),Z3876,(R (R Z7738 u47 47) u94 94),(R u65 Z208 65)⟩,⟨Z1291,(R Z4853 u78 78),Z1291,Z1291⟩,⟨(R (R Z2212 u41 41) u47 47),Z5867,(R (R Z2212 u41 41) u47 47),(R (R Z2212 u41 41) u47 47)⟩,⟨(R u121 Z2933 121),(R Z7005 u46 46),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R Z4241 u87 87),(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨(R (R Z1521 u22 22) u32 32),(R Z5266 u87 87),(R (R Z1521 u22 22) u32 32),(R (R Z1521 u22 22) u32 32)⟩,⟨Z2444,Z6226,Z2444,Z2444⟩,⟨Z3102,Z7145,Z3102,Z3102⟩⟩,⟨⟨(R u15 Z708 15),Z4520,(R u15 Z708 15),(R u15 Z708 15)⟩,⟨(R u4 Z1827 4),Z5417,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2660,(R Z6562 u94 94),Z2660,Z2660⟩,⟨Z3472,(R (R Z7306 u64 64) u128 128),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3741,(R Z7584 u46 46),(R u65 Z29 65)⟩,⟨(R u86 Z1103 86),Z4729,(R u86 Z1103 86),(R u86 Z1103 86)⟩,⟨Z2024,Z5749,Z2024,Z2024⟩,⟨Z2806,Z6899,Z2806,Z2806⟩⟩,⟨⟨Z291,(R (R Z3984 u78 78) u87 87),(R (R Z7790 u64 64) u128 128),Z291⟩,⟨(R Z1336 u94 94),(R Z4886 u78 78),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2234,Z6006,Z2234,Z2234⟩,⟨(R u57 Z2950 57),Z7048,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u4 Z551 4),Z4289,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u96 Z1638 96),(R Z5304 u87 87),(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨Z2487,Z6298,Z2487,Z2487⟩,⟨(R (R Z3208 u94 94) u128 128),Z7182,(R (R Z3208 u94 94) u128 128),(R (R Z3208 u94 94) u128 128)⟩⟩,⟨⟨(R u15 Z765 15),Z4552,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u68 Z1863 68),Z5540,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2692,(R (R Z6670 u64 64) u128 128),Z2692,Z2692⟩,⟨Z3572,(R (R Z7369 u64 64) u128 128),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3789,(R (R (R Z7631 u47 47) u64 64) u128 128),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1137,(R Z4785 u78 78),Z1137,Z1137⟩,⟨Z2058,Z5812,Z2058,Z2058⟩,⟨(R u117 Z2846 117),(R Z6928 u46 46),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u4 Z352 4),(R Z4034 u78 78),Z7818,(R u4 Z352 4)⟩,⟨(R u27 Z1366 27),(R Z4902 u78 78),(R u27 Z1366 27),(R u27 Z1366 27)⟩,⟨(R u42 Z2256 42),(R (R Z6098 u64 64) u128 128),(R u42 Z2256 42),(R u42 Z2256 42)⟩,⟨(R u57 Z3001 57),Z7076,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u68 Z589 68),Z4377,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1712,Z5339,Z1712,Z1712⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6382,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3317,(R (R Z7237 u64 64) u128 128),Z3317,Z3317⟩⟩,⟨⟨Z879,Z4619,Z879,Z879⟩,⟨Z1937,Z5573,Z1937,Z1937⟩,⟨Z2714,(R (R Z6730 u64 64) u128 128),Z2714,Z2714⟩,⟨Z3601,Z7428,Z3601,Z3601⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3837,(R (R Z7681 u64 64) u128 128),(R u68 Z166 68)⟩,⟨(R u96 (R u86 Z1223 86) 96),(R Z4821 u78 78),(R u96 (R u86 Z1223 86) 96),(R u96 (R u86 Z1223 86) 96)⟩,⟨Z2079,Z5850,Z2079,Z2079⟩,⟨(R Z2906 u128 128),Z6964,(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨(R u1 Z404 1),(R Z4199 u87 87),(R (R Z7848 u64 64) u128 128),(R u1 Z404 1)⟩,⟨(R Z1470 u61 61),(R Z5229 u87 87),(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨(R Z2294 u106 106),(R Z6153 u46 46),(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨Z3060,(R (R Z7117 u64 64) u128 128),Z3060,Z3060⟩⟩,⟨⟨Z654,Z4418,Z654,Z654⟩,⟨Z1787,Z5399,Z1787,Z1787⟩,⟨Z2606,Z6470,Z2606,Z2606⟩,⟨Z3382,(R Z7279 u46 46),Z3382,Z3382⟩⟩,⟨⟨(R Z967 u91 91),Z4681,(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1968,Z5662,Z1968,Z1968⟩,⟨(R u117 Z2737 117),(R Z6776 u47 47),(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3675,(R Z7475 u46 46),Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3722,(R (R Z7527 u46 46) u94 94),(R u1 Z16 1)⟩,⟨(R u68 Z1012 68),Z4708,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z2008,Z5721,Z2008,Z2008⟩,⟨(R u53 Z2759 53),(R (R Z6855 u64 64) u128 128),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u65 Z218 65),Z3880,(R (R (R Z7753 u64 64) u94 94) u128 128),(R u65 Z218 65)⟩,⟨Z1300,(R Z4857 u78 78),Z1300,Z1300⟩,⟨Z2217,Z5871,Z2217,Z2217⟩,⟨(R u121 Z2937 121),(R (R Z7015 u64 64) u128 128),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z493,(R Z4246 u87 87),Z493,Z493⟩,⟨(R u27 (R u15 Z1565 15) 27),(R Z5283 u87 87),(R u27 (R u15 Z1565 15) 27),(R u27 (R u15 Z1565 15) 27)⟩,⟨(R (R Z2451 u79 79) u109 109),Z6234,(R (R Z2451 u79 79) u109 109),(R (R Z2451 u79 79) u109 109)⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7156,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u15 Z716 15),Z4533,(R u15 Z716 15),(R u15 Z716 15)⟩,⟨(R u4 Z1834 4),Z5526,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2666,(R (R Z6600 u64 64) u128 128),Z2666,Z2666⟩,⟨Z3498,(R (R Z7331 u64 64) u128 128),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3760,(R Z7588 u94 94),(R u65 Z33 65)⟩,⟨(R u86 Z1115 86),(R (R Z4768 u78 78) u87 87),(R u86 Z1115 86),(R u86 Z1115 86)⟩,⟨Z2028,Z5797,Z2028,Z2028⟩,⟨(R u53 Z2810 53),Z6904,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R Z329 u79 79),(R Z4002 u78 78),(R (R Z7796 u64 64) u128 128),(R Z329 u79 79)⟩,⟨(R u27 Z1342 27),(R Z4890 u78 78),(R u27 Z1342 27),(R u27 Z1342 27)⟩,⟨Z2239,Z6022,Z2239,Z2239⟩,⟨(R u57 (R u42 Z2954 42) 57),Z7056,(R u57 (R u42 Z2954 42) 57),(R u57 (R u42 Z2954 42) 57)⟩⟩,⟨⟨(R u4 Z560 4),Z4294,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R (R u96 (R Z1655 u94 94) 96) u128 128),(R Z5308 u87 87),(R (R u96 (R Z1655 u94 94) 96) u128 128),(R (R u96 (R Z1655 u94 94) 96) u128 128)⟩,⟨Z2495,Z6318,Z2495,Z2495⟩,⟨(R (R Z3233 u61 61) u64 64),Z7193,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u96 Z803 96),Z4599,(R u96 Z803 96),(R u96 Z803 96)⟩,⟨(R u53 (R u45 Z1879 45) 53),Z5554,(R u53 (R u45 Z1879 45) 53),(R u53 (R u45 Z1879 45) 53)⟩,⟨Z2697,(R (R Z6686 u64 64) u128 128),Z2697,Z2697⟩,⟨Z3579,(R Z7389 u47 47),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3800,(R (R Z7642 u64 64) u128 128),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1153,(R Z4792 u78 78),Z1153,Z1153⟩,⟨Z2064,Z5816,Z2064,Z2064⟩,⟨Z2871,Z6934,Z2871,Z2871⟩⟩,⟨⟨(R u68 Z366 68),(R Z4040 u78 78),(R (R Z7826 u64 64) u128 128),(R u68 Z366 68)⟩,⟨(R u27 Z1403 27),(R Z5197 u87 87),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2273,Z6110,Z2273,Z2273⟩,⟨(R u57 Z3011 57),(R (R Z7081 u64 64) u128 128),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z599,Z4387,Z599,Z599⟩,⟨Z1735,Z5360,Z1735,Z1735⟩,⟨Z2560,Z6406,Z2560,Z2560⟩,⟨Z3339,(R Z7248 u94 94),Z3339,Z3339⟩⟩,⟨⟨(R u86 Z895 86),Z4656,(R u86 Z895 86),(R u86 Z895 86)⟩,⟨Z1951,Z5577,Z1951,Z1951⟩,⟨Z2718,(R Z6738 u94 94),Z2718,Z2718⟩,⟨Z3620,(R Z7441 u47 47),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3854,(R Z7688 u94 94),(R u68 Z170 68)⟩,⟨Z1235,(R Z4825 u78 78),Z1235,Z1235⟩,⟨(R u121 Z2123 121),Z5855,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R Z2910 u128 128),(R Z6978 u46 46),(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4210 u87 87),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1485,(R Z5233 u87 87),Z1485,Z1485⟩,⟨(R (R (R u45 (R Z2320 u41 41) 45) u46 46) u61 61),Z6170,(R (R (R u45 (R Z2320 u41 41) 45) u46 46) u61 61),(R (R (R u45 (R Z2320 u41 41) 45) u46 46) u61 61)⟩,⟨(R Z3074 u64 64),(R Z7124 u46 46),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z660,Z4480,Z660,Z660⟩,⟨Z1796,Z5403,Z1796,Z1796⟩,⟨Z2610,(R (R Z6492 u64 64) u128 128),Z2610,Z2610⟩,⟨Z3417,(R Z7288 u46 46),Z3417,Z3417⟩⟩,⟨⟨(R u4 Z973 4),Z4686,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1972,Z5676,Z1972,Z1972⟩,⟨(R u117 Z2741 117),Z6784,(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3684,(R Z7484 u46 46),Z3684,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3729,(R (R (R Z7563 u46 46) u64 64) u128 128),(R u65 Z21 65)⟩,⟨Z1023,Z4718,Z1023,Z1023⟩,⟨Z2013,Z5735,Z2013,Z2013⟩,⟨(R u117 Z2782 117),(R (R Z6878 u46 46) u47 47),(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R Z249 u22 22),Z3884,(R (R Z7764 u46 46) u94 94),(R Z249 u22 22)⟩,⟨Z1312,(R Z4871 u78 78),Z1312,Z1312⟩,⟨Z2222,Z5962,Z2222,Z2222⟩,⟨(R u121 Z2942 121),(R (R Z7026 u64 64) u128 128),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z523,(R Z4252 u87 87),Z523,Z523⟩,⟨(R u15 Z1569 15),(R Z5296 u87 87),(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),Z6270,(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,⟨(R (R Z3180 u61 61) u64 64),(R (R Z7166 u64 64) u128 128),(R (R Z3180 u61 61) u64 64),(R (R Z3180 u61 61) u64 64)⟩⟩,⟨⟨(R (R u15 Z728 15) u47 47),Z4540,(R (R u15 Z728 15) u47 47),(R (R u15 Z728 15) u47 47)⟩,⟨(R u68 Z1848 68),Z5530,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2672,(R Z6642 u47 47),Z2672,Z2672⟩,⟨Z3540,(R (R Z7352 u64 64) u128 128),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3776,(R Z7601 u46 46),(R u4 (R u1 Z37 1) 4)⟩,⟨(R (R u86 Z1124 86) u94 94),(R (R Z4775 u78 78) u87 87),(R (R u86 Z1124 86) u94 94),(R (R u86 Z1124 86) u94 94)⟩,⟨Z2033,Z5802,Z2033,Z2033⟩,⟨(R u53 Z2820 53),Z6911,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4014 u78 78),Z7806,(R u4 Z335 4)⟩,⟨(R u27 Z1347 27),(R Z4894 u78 78),(R u27 Z1347 27),(R u27 Z1347 27)⟩,⟨(R u42 Z2243 42),Z6038,(R u42 Z2243 42),(R u42 Z2243 42)⟩,⟨(R u121 Z2974 121),Z7063,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u4 Z566 4),Z4303,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1659,(R Z5312 u87 87),Z1659,Z1659⟩,⟨(R Z2503 u128 128),(R Z6334 u46 46),(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3255,(R Z7199 u47 47),Z3255,Z3255⟩⟩,⟨⟨(R u1 Z814 1),Z4605,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u117 Z1900 117),Z5558,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2703,(R Z6702 u47 47),Z2703,Z2703⟩,⟨Z3586,(R (R (R Z7394 u46 46) u64 64) u128 128),Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3823,(R Z7656 u46 46),(R u4 Z155 4)⟩,⟨Z1189,(R Z4796 u78 78),Z1189,Z1189⟩,⟨Z2068,Z5841,Z2068,Z2068⟩,⟨Z2882,(R Z6942 u46 46),Z2882,Z2882⟩⟩,⟨⟨(R u68 Z373 68),(R Z4045 u78 78),Z7835,(R u68 Z373 68)⟩,⟨(R u96 Z1433 96),(R Z5204 u87 87),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z2278,Z6122,Z2278,Z2278⟩,⟨(R u57 (R u27 Z3015 27) 57),(R Z7091 u46 46),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R u45 (R u15 Z615 15) 45),Z4397,(R u45 (R u15 Z615 15) 45),(R u45 (R u15 Z615 15) 45)⟩,⟨Z1761,Z5370,Z1761,Z1761⟩,⟨Z2582,Z6426,Z2582,Z2582⟩,⟨Z3353,(R Z7261 u46 46),Z3353,Z3353⟩⟩,⟨⟨(R u86 Z908 86),Z4670,(R u86 Z908 86),(R u86 Z908 86)⟩,⟨Z1959,Z5581,Z1959,Z1959⟩,⟨(R u53 Z2725 53),(R Z6744 u46 46),(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3641,(R (R Z7450 u47 47) u94 94),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3861,(R (R Z7704 u64 64) u128 128),(R u68 Z174 68)⟩,⟨(R u57 (R u27 Z1250 27) 57),(R Z4843 u78 78),(R u57 (R u27 Z1250 27) 57),(R u57 (R u27 Z1250 27) 57)⟩,⟨(R (R u42 (R Z2157 u41 41) 42) u46 46),Z5859,(R (R u42 (R Z2157 u41 41) 42) u46 46),(R (R u42 (R Z2157 u41 41) 42) u46 46)⟩,⟨(R u57 Z2918 57),(R Z6989 u47 47),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4226 u87 87),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1496 u94 94),(R Z5255 u87 87),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R (R (R Z2396 u78 78) u106 106) u109 109),(R Z6194 u94 94),(R (R (R Z2396 u78 78) u106 106) u109 109),(R (R (R Z2396 u78 78) u106 106) u109 109)⟩,⟨Z3086,(R (R Z7133 u46 46) u94 94),Z3086,Z3086⟩⟩,⟨⟨Z669,Z4496,Z669,Z669⟩,⟨Z1813,Z5408,Z1813,Z1813⟩,⟨Z2634,Z6510,Z2634,Z2634⟩,⟨Z3456,(R (R Z7292 u64 64) u128 128),Z3456,Z3456⟩⟩,⟨⟨(R u4 Z982 4),Z4693,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1976,Z5687,Z1976,Z1976⟩,⟨(R u117 Z2745 117),(R (R Z6792 u64 64) u128 128),(R u117 Z2745 117),(R u117 Z2745 117)⟩,⟨Z3692,(R (R Z7488 u64 64) u128 128),Z3692,Z3692⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3735,(R Z7574 u46 46),(R u65 Z25 65)⟩,⟨(R u117 (R u86 Z1058 86) 117),Z4722,(R u117 (R u86 Z1058 86) 117),(R u117 (R u86 Z1058 86) 117)⟩,⟨Z2020,Z5744,Z2020,Z2020⟩,⟨(R u117 (R u86 Z2786 86) 117),Z6886,(R u117 (R u86 Z2786 86) 117),(R u117 (R u86 Z2786 86) 117)⟩⟩,⟨⟨(R u86 Z264 86),Z3966,(R (R Z7786 u64 64) u128 128),(R u86 Z264 86)⟩,⟨Z1329,(R Z4875 u78 78),Z1329,Z1329⟩,⟨Z2226,Z5978,Z2226,Z2226⟩,⟨Z2946,(R Z7034 u47 47),Z2946,Z2946⟩⟩,⟨⟨(R (R Z544 u79 79) u91 91),Z4270,(R (R Z544 u79 79) u91 91),(R (R Z544 u79 79) u91 91)⟩,⟨(R u15 Z1573 15),(R Z5300 u87 87),(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨Z2481,Z6286,Z2481,Z2481⟩,⟨Z3201,(R (R (R Z7171 u47 47) u64 64) u128 128),Z3201,Z3201⟩⟩,⟨⟨Z758,Z4545,Z758,Z758⟩,⟨(R u68 Z1857 68),Z5536,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2681,Z6654,Z2681,Z2681⟩,⟨Z3550,(R Z7360 u94 94),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3783,(R (R Z7622 u64 64) u128 128),(R u68 (R u65 Z63 65) 68)⟩,⟨(R (R u86 Z1128 86) u94 94),(R (R Z4780 u78 78) u87 87),(R (R u86 Z1128 86) u94 94),(R (R u86 Z1128 86) u94 94)⟩,⟨Z2044,Z5806,Z2044,Z2044⟩,⟨(R u117 Z2834 117),Z6917,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u4 Z345 4),(R Z4029 u78 78),(R (R Z7812 u46 46) u47 47),(R u4 Z345 4)⟩,⟨(R u27 Z1358 27),(R Z4898 u78 78),(R u27 Z1358 27),(R u27 Z1358 27)⟩,⟨Z2248,Z6078,Z2248,Z2248⟩,⟨(R u121 Z2981 121),Z7070,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u68 Z581 68),Z4310,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u65 Z1694 65),Z5335,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6350,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨(R Z3259 u128 128),Z7220,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨(R u65 Z845 65),Z4610,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u117 Z1913 117),Z5569,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨Z2707,Z6716,Z2707,Z2707⟩,⟨Z3594,(R Z7407 u46 46),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3829,(R (R Z7672 u64 64) u128 128),(R u68 Z162 68)⟩,⟨(R (R Z1208 u22 22) u32 32),(R Z4815 u78 78),(R (R Z1208 u22 22) u32 32),(R (R Z1208 u22 22) u32 32)⟩,⟨Z2073,Z5846,Z2073,Z2073⟩,⟨Z2895,Z6957,Z2895,Z2895⟩⟩,⟨⟨Z387,(R Z4189 u87 87),(R (R Z7843 u46 46) u47 47),Z387⟩,⟨(R Z1444 u91 91),(R Z5223 u87 87),(R Z1444 u91 91),(R Z1444 u91 91)⟩,⟨(R Z2290 u106 106),Z6140,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u121 Z3036 121),(R Z7103 u46 46),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R (R (R Z649 u78 78) u79 79) u109 109),Z4410,(R (R (R Z649 u78 78) u79 79) u109 109),(R (R (R Z649 u78 78) u79 79) u109 109)⟩,⟨Z1765,Z5387,Z1765,Z1765⟩,⟨Z2599,(R (R Z6446 u64 64) u128 128),Z2599,Z2599⟩,⟨Z3373,(R Z7274 u46 46),Z3373,Z3373⟩⟩,⟨⟨(R u27 Z935 27),Z4676,(R u27 Z935 27),(R u27 Z935 27)⟩,⟨Z1964,Z5585,Z1964,Z1964⟩,⟨(R u53 Z2731 53),(R Z6769 u94 94),(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3647,(R Z7458 u47 47),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u1 Z181 1),Z3868,(R (R Z7727 u46 46) u47 47),(R u1 Z181 1)⟩,⟨(R u121 Z1279 121),(R Z4847 u78 78),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R u42 Z2162 42) u46 46),Z5863,(R (R u42 Z2162 42) u46 46),(R (R u42 Z2162 42) u46 46)⟩,⟨(R (R u57 (R Z2929 u41 41) 57) u61 61),(R (R Z6997 u46 46) u94 94),(R (R u57 (R Z2929 u41 41) 57) u61 61),(R (R u57 (R Z2929 u41 41) 57) u61 61)⟩⟩,⟨⟨(R u42 Z453 42),(R Z4234 u87 87),(R u42 Z453 42),(R u42 Z453 42)⟩,⟨Z1506,(R Z5261 u87 87),Z1506,Z1506⟩,⟨(R (R Z2400 u78 78) u106 106),(R Z6218 u46 46),(R (R Z2400 u78 78) u106 106),(R (R Z2400 u78 78) u106 106)⟩,⟨Z3098,Z7139,Z3098,Z3098⟩⟩,⟨⟨(R Z677 u46 46),Z4505,(R Z677 u46 46),(R Z677 u46 46)⟩,⟨Z1817,Z5413,Z1817,Z1817⟩,⟨Z2645,(R (R Z6530 u64 64) u128 128),Z2645,Z2645⟩,⟨Z3465,Z7301,Z3465,Z3465⟩⟩,⟨⟨(R u4 Z989 4),Z4698,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R Z1998 u47 47),Z5693,(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u117 Z2750 117),Z6823,(R u117 Z2750 117),(R u117 Z2750 117)⟩,⟨Z3710,Z7501,Z3710,Z3710⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3718,Z7520,(R u1 Z8 1)⟩,⟨(R u68 Z1006 68),Z4705,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z2004,Z5705,Z2004,Z2004⟩,⟨(R u53 Z2755 53),(R Z6839 u94 94),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u65 Z212 65),Z3877,(R (R (R Z7740 u64 64) u94 94) u128 128),(R u65 Z212 65)⟩,⟨Z1294,(R Z4854 u78 78),Z1294,Z1294⟩,⟨(R Z2213 u41 41),Z5868,(R Z2213 u41 41),(R Z2213 u41 41)⟩,⟨(R u121 Z2934 121),(R Z7006 u47 47),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R Z490 u106 106),(R Z4242 u87 87),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R (R Z1524 u22 22) u32 32),(R Z5267 u87 87),(R (R Z1524 u22 22) u32 32),(R (R Z1524 u22 22) u32 32)⟩,⟨(R Z2448 u109 109),(R (R Z6229 u64 64) u128 128),(R Z2448 u109 109),(R Z2448 u109 109)⟩,⟨(R Z3103 u128 128),Z7147,(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨(R u15 Z710 15),Z4526,(R u15 Z710 15),(R u15 Z710 15)⟩,⟨(R u4 Z1828 4),Z5521,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2661,(R (R (R Z6566 u64 64) u94 94) u128 128),Z2661,Z2661⟩,⟨Z3489,(R Z7317 u47 47),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3756,(R Z7585 u47 47),(R u65 Z30 65)⟩,⟨(R u86 Z1105 86),Z4730,(R u86 Z1105 86),(R u86 Z1105 86)⟩,⟨Z2025,Z5750,Z2025,Z2025⟩,⟨(R u53 Z2807 53),(R (R Z6900 u64 64) u128 128),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u15 Z301 15),(R Z3987 u78 78),(R (R Z7791 u46 46) u47 47),(R u15 Z301 15)⟩,⟨(R Z1337 u94 94),(R Z4887 u78 78),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2236,Z6010,Z2236,Z2236⟩,⟨(R u57 Z2951 57),(R Z7049 u46 46),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u4 Z554 4),Z4290,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u96 Z1640 96),(R Z5305 u87 87),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2489,Z6302,Z2489,Z2489⟩,⟨(R Z3209 u94 94),(R Z7184 u46 46),(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩,⟨⟨(R u15 Z767 15),Z4594,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u68 Z1864 68),Z5541,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2693,(R Z6674 u46 46),Z2693,Z2693⟩,⟨Z3574,(R (R Z7376 u64 64) u128 128),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3791,(R (R Z7632 u64 64) u128 128),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1141,(R Z4787 u78 78),Z1141,Z1141⟩,⟨Z2059,Z5813,Z2059,Z2059⟩,⟨(R Z2857 u87 87),(R Z6929 u47 47),(R Z2857 u87 87),(R Z2857 u87 87)⟩⟩,⟨⟨(R u4 Z353 4),(R Z4035 u78 78),Z7821,(R u4 Z353 4)⟩,⟨(R u27 Z1367 27),(R Z4903 u78 78),(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨(R u42 Z2258 42),(R (R Z6100 u64 64) u128 128),(R u42 Z2258 42),(R u42 Z2258 42)⟩,⟨(R u57 Z3002 57),Z7077,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u68 Z590 68),Z4378,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u42 Z1720 42),Z5354,(R u42 Z1720 42),(R u42 Z1720 42)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6394,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3331,(R Z7238 u94 94),Z3331,Z3331⟩⟩,⟨⟨(R Z885 u22 22),Z4620,(R Z885 u22 22),(R Z885 u22 22)⟩,⟨(R Z1945 u46 46),Z5574,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨Z2715,Z6732,Z2715,Z2715⟩,⟨Z3602,(R Z7430 u46 46),Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3839,(R (R (R Z7684 u46 46) u64 64) u128 128),(R u68 Z167 68)⟩,⟨(R u86 Z1224 86),(R Z4822 u78 78),(R u86 Z1224 86),(R u86 Z1224 86)⟩,⟨Z2080,Z5851,Z2080,Z2080⟩,⟨(R Z2907 u128 128),(R Z6967 u46 46),(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4200 u87 87),(R (R (R (R Z7850 u46 46) u47 47) u64 64) u128 128),(R u65 Z415 65)⟩,⟨(R Z1471 u61 61),(R Z5230 u87 87),(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨(R (R (R (R u45 (R Z2316 u41 41) 45) u46 46) u47 47) u61 61),(R Z6154 u46 46),(R (R (R (R u45 (R Z2316 u41 41) 45) u46 46) u47 47) u61 61),(R (R (R (R u45 (R Z2316 u41 41) 45) u46 46) u47 47) u61 61)⟩,⟨Z3062,(R Z7118 u94 94),Z3062,Z3062⟩⟩,⟨⟨Z655,Z4470,Z655,Z655⟩,⟨Z1788,Z5400,Z1788,Z1788⟩,⟨Z2607,Z6474,Z2607,Z2607⟩,⟨Z3412,(R (R Z7282 u64 64) u128 128),Z3412,Z3412⟩⟩,⟨⟨(R (R Z968 u87 87) u91 91),Z4682,(R (R Z968 u87 87) u91 91),(R (R Z968 u87 87) u91 91)⟩,⟨Z1969,Z5673,Z1969,Z1969⟩,⟨(R u117 Z2738 117),(R (R Z6778 u64 64) u128 128),(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3677,(R (R Z7478 u64 64) u128 128),Z3677,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3725,(R (R (R Z7530 u64 64) u94 94) u128 128),(R u1 Z17 1)⟩,⟨(R u68 Z1013 68),Z4713,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z2010,Z5722,Z2010,Z2010⟩,⟨(R u53 Z2761 53),Z6861,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u65 Z219 65),Z3881,(R (R (R Z7758 u64 64) u94 94) u128 128),(R u65 Z219 65)⟩,⟨Z1302,(R Z4858 u78 78),Z1302,Z1302⟩,⟨Z2219,Z5872,Z2219,Z2219⟩,⟨(R u121 Z2938 121),(R Z7019 u47 47),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u27 (R u15 Z499 15) 27),(R Z4248 u87 87),(R u27 (R u15 Z499 15) 27),(R u27 (R u15 Z499 15) 27)⟩,⟨(R u27 Z1566 27),(R Z5284 u87 87),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R (R Z2453 u79 79) u109 109),Z6250,(R (R Z2453 u79 79) u109 109),(R (R Z2453 u79 79) u109 109)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R (R Z7157 u64 64) u128 128),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u15 Z717 15),Z4534,(R u15 Z717 15),(R u15 Z717 15)⟩,⟨(R u4 Z1836 4),Z5527,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2667,(R (R Z6626 u64 64) u128 128),Z2667,Z2667⟩,⟨Z3536,(R (R Z7342 u64 64) u128 128),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3762,(R (R Z7593 u46 46) u94 94),(R u65 Z34 65)⟩,⟨(R u86 Z1118 86),(R (R Z4770 u78 78) u87 87),(R u86 Z1118 86),(R u86 Z1118 86)⟩,⟨Z2029,Z5798,Z2029,Z2029⟩,⟨(R u53 Z2817 53),(R Z6907 u94 94),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R (R Z332 u79 79) u87 87),(R Z4005 u78 78),(R Z7799 u46 46),(R (R Z332 u79 79) u87 87)⟩,⟨(R u27 Z1343 27),(R Z4891 u78 78),(R u27 Z1343 27),(R u27 Z1343 27)⟩,⟨Z2240,(R (R Z6026 u64 64) u128 128),Z2240,Z2240⟩,⟨(R u57 Z2955 57),Z7057,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u4 Z561 4),Z4298,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R (R u96 (R Z1656 u94 94) 96) u128 128),(R Z5309 u87 87),(R (R u96 (R Z1656 u94 94) 96) u128 128),(R (R u96 (R Z1656 u94 94) 96) u128 128)⟩,⟨Z2498,Z6322,Z2498,Z2498⟩,⟨(R (R (R Z3234 u47 47) u61 61) u64 64),Z7196,(R (R (R Z3234 u47 47) u61 61) u64 64),(R (R (R Z3234 u47 47) u61 61) u64 64)⟩⟩,⟨⟨(R u96 Z804 96),Z4600,(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R u53 (R u45 Z1885 45) 53),Z5555,(R u53 (R u45 Z1885 45) 53),(R u53 (R u45 Z1885 45) 53)⟩,⟨Z2698,(R (R Z6688 u64 64) u128 128),Z2698,Z2698⟩,⟨Z3582,(R (R Z7391 u64 64) u128 128),Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3801,(R (R Z7648 u46 46) u94 94),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1154,(R Z4793 u78 78),Z1154,Z1154⟩,⟨Z2065,Z5838,Z2065,Z2065⟩,⟨Z2878,(R Z6936 u94 94),Z2878,Z2878⟩⟩,⟨⟨(R u68 Z367 68),(R Z4041 u78 78),(R (R (R Z7829 u46 46) u64 64) u128 128),(R u68 Z367 68)⟩,⟨(R Z1420 u32 32),(R Z5199 u87 87),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2274,Z6114,Z2274,Z2274⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7086,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R u15 Z602 15),Z4393,(R u15 Z602 15),(R u15 Z602 15)⟩,⟨Z1744,Z5362,Z1744,Z1744⟩,⟨Z2573,(R Z6410 u94 94),Z2573,Z2573⟩,⟨Z3341,(R Z7251 u94 94),Z3341,Z3341⟩⟩,⟨⟨(R u86 Z897 86),Z4662,(R u86 Z897 86),(R u86 Z897 86)⟩,⟨Z1952,Z5578,Z1952,Z1952⟩,⟨(R u53 Z2721 53),Z6739,(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3633,(R (R Z7443 u64 64) u128 128),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3858,(R (R Z7693 u46 46) u94 94),(R u68 Z171 68)⟩,⟨(R u57 (R u27 Z1239 27) 57),(R Z4838 u78 78),(R u57 (R u27 Z1239 27) 57),(R u57 (R u27 Z1239 27) 57)⟩,⟨(R u121 Z2125 121),Z5856,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R Z2911 u128 128),(R (R Z6981 u64 64) u128 128),(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4217 u87 87),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1487,(R Z5234 u87 87),Z1487,Z1487⟩,⟨(R (R (R u45 (R Z2321 u41 41) 45) u47 47) u61 61),Z6174,(R (R (R u45 (R Z2321 u41 41) 45) u47 47) u61 61),(R (R (R u45 (R Z2321 u41 41) 45) u47 47) u61 61)⟩,⟨(R Z3075 u64 64),(R (R Z7127 u64 64) u128 128),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z663,Z4490,Z663,Z663⟩,⟨Z1803,Z5404,Z1803,Z1803⟩,⟨Z2611,(R Z6494 u94 94),Z2611,Z2611⟩,⟨Z3418,(R (R (R Z7289 u46 46) u64 64) u128 128),Z3418,Z3418⟩⟩,⟨⟨(R u4 Z976 4),Z4689,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1973,Z5677,Z1973,Z1973⟩,⟨(R u117 Z2742 117),Z6787,(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3686,(R (R (R Z7485 u46 46) u64 64) u128 128),Z3686,Z3686⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3730,(R (R (R Z7565 u47 47) u64 64) u128 128),(R u65 Z22 65)⟩,⟨(R u53 Z1038 53),Z4719,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z2014,Z5736,Z2014,Z2014⟩,⟨(R u117 (R u86 Z2783 86) 117),(R (R (R Z6880 u46 46) u64 64) u128 128),(R u117 (R u86 Z2783 86) 117),(R u117 (R u86 Z2783 86) 117)⟩⟩,⟨⟨Z250,Z3885,(R (R (R (R Z7765 u46 46) u64 64) u94 94) u128 128),Z250⟩,⟨Z1313,(R Z4872 u78 78),Z1313,Z1313⟩,⟨Z2223,Z5966,Z2223,Z2223⟩,⟨(R u121 Z2943 121),(R (R Z7030 u64 64) u128 128),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R (R Z540 u79 79) u91 91),Z4258,(R (R Z540 u79 79) u91 91),(R (R Z540 u79 79) u91 91)⟩,⟨(R u27 (R u15 Z1570 15) 27),(R Z5297 u87 87),(R u27 (R u15 Z1570 15) 27),(R u27 (R u15 Z1570 15) 27)⟩,⟨(R (R (R Z2477 u46 46) u47 47) u64 64),Z6273,(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64)⟩,⟨(R (R (R Z3181 u46 46) u61 61) u64 64),(R (R Z7167 u46 46) u47 47),(R (R (R Z3181 u46 46) u61 61) u64 64),(R (R (R Z3181 u46 46) u61 61) u64 64)⟩⟩,⟨⟨(R (R u15 Z729 15) u47 47),Z4541,(R (R u15 Z729 15) u47 47),(R (R u15 Z729 15) u47 47)⟩,⟨(R u68 Z1851 68),Z5531,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2675,Z6646,Z2675,Z2675⟩,⟨Z3543,(R Z7356 u94 94),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3778,(R (R Z7604 u64 64) u128 128),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u86 Z1125 86),(R (R Z4777 u78 78) u87 87),(R u86 Z1125 86),(R u86 Z1125 86)⟩,⟨Z2035,Z5803,Z2035,Z2035⟩,⟨(R u53 Z2821 53),(R Z6913 u46 46),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u4 Z339 4),(R Z4016 u78 78),(R (R Z7807 u64 64) u128 128),(R u4 Z339 4)⟩,⟨(R u27 Z1349 27),(R Z4895 u78 78),(R u27 Z1349 27),(R u27 Z1349 27)⟩,⟨(R u42 Z2244 42),Z6042,(R u42 Z2244 42),(R u42 Z2244 42)⟩,⟨(R u121 Z2976 121),(R Z7064 u46 46),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u68 Z574 68),Z4305,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u1 Z1663 1),Z5328,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2504 u128 128),Z6342,(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨Z3256,(R (R Z7201 u64 64) u128 128),Z3256,Z3256⟩⟩,⟨⟨(R u1 Z817 1),Z4606,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u117 Z1903 117),Z5566,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2704,(R (R (R Z6706 u47 47) u64 64) u128 128),Z2704,Z2704⟩,⟨Z3589,(R Z7395 u47 47),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3826,(R (R Z7659 u64 64) u128 128),(R u4 Z158 4)⟩,⟨Z1192,(R Z4797 u78 78),Z1192,Z1192⟩,⟨Z2070,Z5842,Z2070,Z2070⟩,⟨(R Z2883 u64 64),(R Z6943 u47 47),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u68 Z377 68),(R Z4046 u78 78),(R (R (R Z7839 u46 46) u64 64) u128 128),(R u68 Z377 68)⟩,⟨Z1435,(R Z5205 u87 87),Z1435,Z1435⟩,⟨Z2285,Z6126,Z2285,Z2285⟩,⟨(R u121 Z3026 121),Z7093,(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),Z4398,(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨(R Z1762 u106 106),Z5371,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2583,Z6430,Z2583,Z2583⟩,⟨Z3355,(R Z7262 u47 47),Z3355,Z3355⟩⟩,⟨⟨Z914,Z4672,Z914,Z914⟩,⟨Z1961,Z5582,Z1961,Z1961⟩,⟨(R u53 Z2726 53),(R (R Z6747 u64 64) u128 128),(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3642,(R Z7451 u94 94),Z3642,Z3642⟩⟩⟩,⟨⟨⟨Z175,Z3862,(R (R Z7717 u64 64) u128 128),Z175⟩,⟨(R u121 Z1268 121),(R Z4844 u78 78),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R (R u42 (R Z2159 u41 41) 42) u46 46),Z5860,(R (R u42 (R Z2159 u41 41) 42) u46 46),(R (R u42 (R Z2159 u41 41) 42) u46 46)⟩,⟨(R u57 Z2920 57),(R (R Z6991 u64 64) u128 128),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4229 u87 87),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1497 u94 94),(R Z5256 u87 87),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R (R (R Z2397 u78 78) u106 106) u109 109),Z6206,(R (R (R Z2397 u78 78) u106 106) u109 109),(R (R (R Z2397 u78 78) u106 106) u109 109)⟩,⟨Z3092,(R Z7135 u94 94),Z3092,Z3092⟩⟩,⟨⟨(R Z674 u46 46),Z4498,(R Z674 u46 46),(R Z674 u46 46)⟩,⟨Z1814,Z5409,Z1814,Z1814⟩,⟨Z2635,Z6514,Z2635,Z2635⟩,⟨Z3458,Z7295,Z3458,Z3458⟩⟩,⟨⟨(R u4 Z984 4),Z4694,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1977,Z5690,Z1977,Z1977⟩,⟨(R u117 Z2747 117),(R Z6796 u94 94),(R u117 Z2747 117),(R u117 Z2747 117)⟩,⟨Z3696,Z7495,Z3696,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3737,Z7576,(R u65 Z26 65)⟩,⟨(R u117 (R u86 Z1059 86) 117),Z4723,(R u117 (R u86 Z1059 86) 117),(R u117 (R u86 Z1059 86) 117)⟩,⟨Z2021,Z5745,Z2021,Z2021⟩,⟨(R u117 Z2787 117),Z6892,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u86 Z270 86),Z3967,(R Z7787 u46 46),(R u86 Z270 86)⟩,⟨Z1330,(R Z4883 u78 78),Z1330,Z1330⟩,⟨Z2228,Z5986,Z2228,Z2228⟩,⟨(R u57 Z2947 57),(R (R (R Z7035 u47 47) u64 64) u128 128),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R (R Z545 u79 79) u91 91),Z4277,(R (R Z545 u79 79) u91 91),(R (R Z545 u79 79) u91 91)⟩,⟨(R u96 Z1583 96),(R Z5301 u87 87),(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨Z2482,(R (R Z6290 u64 64) u128 128),Z2482,Z2482⟩,⟨(R Z3205 u128 128),(R (R Z7172 u64 64) u128 128),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R u15 Z759 15),Z4546,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u68 Z1859 68),Z5537,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2683,(R Z6658 u46 46),Z2683,Z2683⟩,⟨Z3563,(R (R (R Z7361 u64 64) u94 94) u128 128),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3784,(R (R Z7626 u64 64) u128 128),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1132,(R (R Z4781 u78 78) u87 87),Z1132,Z1132⟩,⟨Z2052,Z5807,Z2052,Z2052⟩,⟨(R u117 Z2835 117),Z6923,(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4030 u78 78),(R (R (R Z7814 u46 46) u64 64) u128 128),(R u4 Z346 4)⟩,⟨(R u27 Z1361 27),(R Z4899 u78 78),(R u27 Z1361 27),(R u27 Z1361 27)⟩,⟨(R u42 Z2253 42),Z6082,(R u42 Z2253 42),(R u42 Z2253 42)⟩,⟨(R Z2998 u106 106),Z7071,(R Z2998 u106 106),(R Z2998 u106 106)⟩⟩,⟨⟨(R u68 Z583 68),Z4311,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u65 Z1698 65),Z5336,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6358,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨(R Z3260 u128 128),(R Z7223 u46 46),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R u65 Z849 65),Z4612,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1919 u109 109),Z5570,(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨Z2709,Z6718,Z2709,Z2709⟩,⟨Z3595,(R (R Z7410 u64 64) u128 128),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3830,(R Z7674 u46 46),(R u68 Z163 68)⟩,⟨(R u96 (R u86 Z1219 86) 96),(R Z4817 u78 78),(R u96 (R u86 Z1219 86) 96),(R u96 (R u86 Z1219 86) 96)⟩,⟨Z2076,Z5847,Z2076,Z2076⟩,⟨Z2897,(R (R Z6958 u64 64) u128 128),Z2897,Z2897⟩⟩,⟨⟨(R u1 Z389 1),(R Z4190 u87 87),(R Z7844 u46 46),(R u1 Z389 1)⟩,⟨Z1447,(R Z5224 u87 87),Z1447,Z1447⟩,⟨(R Z2291 u106 106),Z6142,(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨(R u121 Z3037 121),(R Z7104 u47 47),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),Z4411,(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨Z1771,Z5388,Z1771,Z1771⟩,⟨Z2600,(R (R Z6448 u64 64) u128 128),Z2600,Z2600⟩,⟨Z3375,(R Z7275 u47 47),Z3375,Z3375⟩⟩,⟨⟨Z940,Z4677,Z940,Z940⟩,⟨Z1965,Z5586,Z1965,Z1965⟩,⟨(R u53 Z2732 53),Z6773,(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3651,(R (R Z7460 u64 64) u128 128),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z202 65),Z3873,(R (R (R Z7729 u46 46) u64 64) u128 128),(R u65 Z202 65)⟩,⟨(R u121 Z1280 121),(R Z4848 u78 78),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2189,Z5864,Z2189,Z2189⟩,⟨(R u121 Z2930 121),(R (R Z6998 u47 47) u94 94),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u42 Z459 42),(R Z4237 u87 87),(R u42 Z459 42),(R u42 Z459 42)⟩,⟨Z1507,(R Z5263 u87 87),Z1507,Z1507⟩,⟨Z2432,(R Z6221 u47 47),Z2432,Z2432⟩,⟨(R Z3099 u128 128),Z7140,(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R Z678 u46 46),Z4506,(R Z678 u46 46),(R Z678 u46 46)⟩,⟨Z1818,Z5414,Z1818,Z1818⟩,⟨Z2646,(R (R Z6532 u64 64) u128 128),Z2646,Z2646⟩,⟨Z3467,Z7302,Z3467,Z3467⟩⟩,⟨⟨(R u4 Z990 4),Z4700,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z2000,Z5697,Z2000,Z2000⟩,⟨(R u117 Z2751 117),(R Z6825 u46 46),(R u117 Z2751 117),(R u117 Z2751 117)⟩,⟨Z3712,Z7510,Z3712,Z3712⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3719,(R (R Z7521 u64 64) u128 128),(R u1 Z12 1)⟩,⟨(R u68 Z1008 68),Z4706,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z2005,Z5706,Z2005,Z2005⟩,⟨(R u53 Z2756 53),(R (R (R Z6847 u64 64) u94 94) u128 128),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u65 Z213 65),Z3878,(R Z7746 u94 94),(R u65 Z213 65)⟩,⟨Z1296,(R Z4855 u78 78),Z1296,Z1296⟩,⟨(R (R Z2215 u41 41) u47 47),Z5869,(R (R Z2215 u41 41) u47 47),(R (R Z2215 u41 41) u47 47)⟩,⟨(R u121 Z2935 121),(R (R Z7008 u64 64) u128 128),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),(R Z4244 u87 87),(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨Z1553,(R Z5281 u87 87),Z1553,Z1553⟩,⟨(R (R Z2449 u79 79) u109 109),(R (R Z6230 u64 64) u128 128),(R (R Z2449 u79 79) u109 109),(R (R Z2449 u79 79) u109 109)⟩,⟨(R Z3104 u128 128),Z7150,(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨(R u15 Z711 15),Z4529,(R u15 Z711 15),(R u15 Z711 15)⟩,⟨(R u4 Z1831 4),Z5523,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2663,(R (R (R Z6568 u64 64) u94 94) u128 128),Z2663,Z2663⟩,⟨Z3491,(R (R Z7319 u64 64) u128 128),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3758,Z7586,(R u65 Z31 65)⟩,⟨(R u86 Z1108 86),Z4731,(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨Z2026,Z5751,Z2026,Z2026⟩,⟨(R u53 Z2808 53),Z6901,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨Z304,(R Z3988 u78 78),(R (R (R Z7793 u46 46) u64 64) u128 128),Z304⟩,⟨(R Z1339 u94 94),(R Z4888 u78 78),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2237,(R Z6014 u46 46),Z2237,Z2237⟩,⟨(R u57 (R u42 Z2952 42) 57),(R Z7050 u47 47),(R u57 (R u42 Z2952 42) 57),(R u57 (R u42 Z2952 42) 57)⟩⟩,⟨⟨(R u4 Z555 4),Z4291,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u96 Z1649 96),(R Z5306 u87 87),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2491,Z6306,Z2491,Z2491⟩,⟨Z3211,(R Z7185 u47 47),Z3211,Z3211⟩⟩,⟨⟨Z771,Z4596,Z771,Z771⟩,⟨Z1871,Z5552,Z1871,Z1871⟩,⟨Z2694,(R Z6678 u47 47),Z2694,Z2694⟩,⟨Z3575,(R Z7384 u46 46),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3792,(R Z7639 u46 46),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1146,(R Z4788 u78 78),Z1146,Z1146⟩,⟨Z2061,Z5814,Z2061,Z2061⟩,⟨Z2859,(R (R Z6931 u64 64) u128 128),Z2859,Z2859⟩⟩,⟨⟨(R u68 Z361 68),(R Z4038 u78 78),(R (R Z7822 u64 64) u128 128),(R u68 Z361 68)⟩,⟨Z1394,(R Z5194 u87 87),Z1394,Z1394⟩,⟨Z2261,Z6102,Z2261,Z2261⟩,⟨(R u57 (R u27 Z3003 27) 57),(R Z7078 u46 46),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R u68 Z592 68),Z4385,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u42 Z1726 42),Z5357,(R u42 Z1726 42),(R u42 Z1726 42)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R Z6398 u64 64) u128 128),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3335,(R Z7245 u47 47),Z3335,Z3335⟩⟩,⟨⟨(R Z887 u22 22),Z4652,(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z1947,Z5575,Z1947,Z1947⟩,⟨Z2716,Z6734,Z2716,Z2716⟩,⟨Z3603,(R (R Z7433 u64 64) u128 128),Z3603,Z3603⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3840,(R (R (R Z7686 u47 47) u64 64) u128 128),(R u68 Z168 68)⟩,⟨(R u96 Z1226 96),(R Z4823 u78 78),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2081,Z5852,Z2081,Z2081⟩,⟨Z2908,(R (R Z6970 u64 64) u128 128),Z2908,Z2908⟩⟩,⟨⟨(R u65 Z418 65),(R Z4206 u87 87),(R (R (R Z7851 u46 46) u64 64) u128 128),(R u65 Z418 65)⟩,⟨(R Z1472 u61 61),(R Z5231 u87 87),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R (R (R (R u45 (R Z2318 u41 41) 45) u46 46) u47 47) u61 61),Z6162,(R (R (R (R u45 (R Z2318 u41 41) 45) u46 46) u47 47) u61 61),(R (R (R (R u45 (R Z2318 u41 41) 45) u46 46) u47 47) u61 61)⟩,⟨Z3072,Z7119,Z3072,Z3072⟩⟩,⟨⟨Z657,Z4472,Z657,Z657⟩,⟨Z1789,Z5401,Z1789,Z1789⟩,⟨Z2608,Z6486,Z2608,Z2608⟩,⟨Z3413,(R (R Z7286 u64 64) u128 128),Z3413,Z3413⟩⟩,⟨⟨(R (R Z969 u87 87) u91 91),Z4683,(R (R Z969 u87 87) u91 91),(R (R Z969 u87 87) u91 91)⟩,⟨Z1970,Z5674,Z1970,Z1970⟩,⟨(R u117 Z2739 117),Z6781,(R u117 Z2739 117),(R u117 Z2739 117)⟩,⟨Z3680,(R (R Z7482 u64 64) u128 128),Z3680,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3726,(R (R Z7538 u64 64) u128 128),(R u1 Z18 1)⟩,⟨(R u68 Z1015 68),Z4714,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z2011,Z5723,Z2011,Z2011⟩,⟨(R u117 Z2780 117),(R (R Z6868 u64 64) u128 128),(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨Z225,Z3882,(R (R (R Z7762 u64 64) u94 94) u128 128),Z225⟩,⟨Z1305,(R Z4869 u78 78),Z1305,Z1305⟩,⟨Z2220,Z5954,Z2220,Z2220⟩,⟨(R u121 Z2939 121),Z7020,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u27 (R u15 Z505 15) 27),(R Z4249 u87 87),(R u27 (R u15 Z505 15) 27),(R u27 (R u15 Z505 15) 27)⟩,⟨(R u15 Z1567 15),(R Z5294 u87 87),(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨Z2454,(R Z6254 u94 94),Z2454,Z2454⟩,⟨Z3158,(R (R Z7162 u64 64) u128 128),Z3158,Z3158⟩⟩,⟨⟨(R u15 Z719 15),Z4537,(R u15 Z719 15),(R u15 Z719 15)⟩,⟨(R u4 Z1837 4),Z5528,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2668,Z6630,Z2668,Z2668⟩,⟨Z3538,(R Z7343 u94 94),Z3538,Z3538⟩⟩⟩,⟨⟨⟨Z35,Z3763,(R (R Z7594 u47 47) u94 94),Z35⟩,⟨(R u86 Z1121 86),(R (R Z4772 u78 78) u87 87),(R u86 Z1121 86),(R u86 Z1121 86)⟩,⟨Z2030,Z5800,Z2030,Z2030⟩,⟨(R u53 Z2818 53),Z6908,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R (R Z333 u79 79) u87 87),(R Z4008 u78 78),(R (R Z7802 u64 64) u128 128),(R (R Z333 u79 79) u87 87)⟩,⟨(R u27 Z1344 27),(R Z4892 u78 78),(R u27 Z1344 27),(R u27 Z1344 27)⟩,⟨Z2241,Z6030,Z2241,Z2241⟩,⟨(R u57 (R u42 Z2956 42) 57),(R Z7058 u94 94),(R u57 (R u42 Z2956 42) 57),(R u57 (R u42 Z2956 42) 57)⟩⟩,⟨⟨(R u4 Z563 4),Z4301,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R (R u96 Z1657 96) u128 128),(R Z5310 u87 87),(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,⟨(R Z2501 u128 128),Z6326,(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨(R (R (R Z3235 u47 47) u61 61) u64 64),Z7197,(R (R (R Z3235 u47 47) u61 61) u64 64),(R (R (R Z3235 u47 47) u61 61) u64 64)⟩⟩,⟨⟨(R (R Z806 u78 78) u79 79),Z4602,(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,⟨(R u53 (R u45 Z1888 45) 53),Z5556,(R u53 (R u45 Z1888 45) 53),(R u53 (R u45 Z1888 45) 53)⟩,⟨Z2700,(R (R (R Z6698 u46 46) u64 64) u128 128),Z2700,Z2700⟩,⟨Z3583,(R (R Z7392 u46 46) u47 47),Z3583,Z3583⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3806,(R (R Z7649 u47 47) u94 94),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1155,(R Z4794 u78 78),Z1155,Z1155⟩,⟨Z2066,Z5839,Z2066,Z2066⟩,⟨(R Z2880 u64 64),Z6937,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u68 Z371 68),(R Z4043 u78 78),(R (R (R Z7831 u47 47) u64 64) u128 128),(R u68 Z371 68)⟩,⟨(R u96 Z1431 96),(R Z5201 u87 87),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨Z2275,Z6117,Z2275,Z2275⟩,⟨(R u57 Z3013 57),Z7087,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u45 (R u15 Z603 15) 45),Z4394,(R u45 (R u15 Z603 15) 45),(R u45 (R u15 Z603 15) 45)⟩,⟨Z1750,Z5368,Z1750,Z1750⟩,⟨Z2576,Z6414,Z2576,Z2576⟩,⟨Z3351,(R (R Z7254 u47 47) u94 94),Z3351,Z3351⟩⟩,⟨⟨(R u86 Z901 86),Z4664,(R u86 Z901 86),(R u86 Z901 86)⟩,⟨Z1954,Z5579,Z1954,Z1954⟩,⟨(R u53 Z2722 53),Z6742,(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3635,(R Z7444 u94 94),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3859,(R (R (R Z7696 u64 64) u94 94) u128 128),(R u68 Z172 68)⟩,⟨(R u57 Z1242 57),(R Z4840 u78 78),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R Z2131 u106 106) u109 109),Z5857,(R (R Z2131 u106 106) u109 109),(R (R Z2131 u106 106) u109 109)⟩,⟨(R u57 Z2914 57),(R Z6982 u94 94),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4218 u87 87),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1490,(R Z5249 u87 87),Z1490,Z1490⟩,⟨Z2388,Z6182,Z2388,Z2388⟩,⟨Z3076,(R Z7128 u94 94),Z3076,Z3076⟩⟩,⟨⟨Z664,Z4493,Z664,Z664⟩,⟨Z1805,Z5405,Z1805,Z1805⟩,⟨Z2613,Z6498,Z2613,Z2613⟩,⟨Z3420,(R Z7290 u47 47),Z3420,Z3420⟩⟩,⟨⟨(R u4 Z978 4),Z4690,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1974,Z5678,Z1974,Z1974⟩,⟨(R u117 Z2743 117),Z6788,(R u117 Z2743 117),(R u117 Z2743 117)⟩,⟨Z3690,(R Z7486 u47 47),Z3690,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3732,(R (R Z7566 u64 64) u128 128),(R u65 Z23 65)⟩,⟨(R u53 Z1039 53),Z4720,(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨Z2016,Z5737,Z2016,Z2016⟩,⟨(R u117 Z2784 117),(R (R (R Z6882 u47 47) u64 64) u128 128),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R Z251 u22 22),Z3886,(R (R (R (R Z7767 u47 47) u64 64) u94 94) u128 128),(R Z251 u22 22)⟩,⟨Z1316,(R Z4873 u78 78),Z1316,Z1316⟩,⟨Z2224,Z5970,Z2224,Z2224⟩,⟨(R u121 Z2944 121),(R (R Z7031 u46 46) u47 47),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R Z541 u79 79),Z4266,(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R u27 Z1571 27),(R Z5298 u87 87),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R (R (R Z2478 u46 46) u47 47) u64 64),Z6274,(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R (R Z2478 u46 46) u47 47) u64 64)⟩,⟨(R (R (R Z3182 u46 46) u61 61) u64 64),(R Z7168 u46 46),(R (R (R Z3182 u46 46) u61 61) u64 64),(R (R (R Z3182 u46 46) u61 61) u64 64)⟩⟩,⟨⟨(R (R u15 Z730 15) u47 47),Z4542,(R (R u15 Z730 15) u47 47),(R (R u15 Z730 15) u47 47)⟩,⟨(R u68 Z1853 68),Z5533,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2677,(R (R Z6650 u64 64) u128 128),Z2677,Z2677⟩,⟨Z3546,(R (R Z7358 u46 46) u94 94),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3780,Z7610,(R u4 (R u1 Z39 1) 4)⟩,⟨(R (R u86 Z1126 86) u94 94),(R (R Z4778 u78 78) u87 87),(R (R u86 Z1126 86) u94 94),(R (R u86 Z1126 86) u94 94)⟩,⟨Z2038,Z5804,Z2038,Z2038⟩,⟨(R u53 Z2822 53),(R Z6914 u47 47),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u4 Z340 4),(R Z4026 u78 78),Z7810,(R u4 Z340 4)⟩,⟨(R u27 Z1352 27),(R Z4896 u78 78),(R u27 Z1352 27),(R u27 Z1352 27)⟩,⟨(R u42 Z2245 42),Z6054,(R u42 Z2245 42),(R u42 Z2245 42)⟩,⟨(R u121 Z2977 121),(R Z7065 u47 47),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u68 Z577 68),Z4306,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u65 Z1689 65),Z5329,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2505 u128 128),(R (R Z6346 u64 64) u128 128),(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨Z3257,(R (R Z7214 u64 64) u128 128),Z3257,Z3257⟩⟩,⟨⟨(R u65 Z840 65),Z4608,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u117 Z1907 117),Z5567,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2705,(R (R (R Z6708 u47 47) u64 64) u128 128),Z2705,Z2705⟩,⟨Z3591,(R (R (R Z7396 u47 47) u64 64) u128 128),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3827,(R Z7663 u46 46),(R u68 Z160 68)⟩,⟨(R (R Z1203 u22 22) u32 32),(R Z4798 u78 78),(R (R Z1203 u22 22) u32 32),(R (R Z1203 u22 22) u32 32)⟩,⟨Z2071,Z5843,Z2071,Z2071⟩,⟨(R Z2884 u64 64),(R (R Z6945 u64 64) u128 128),(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨(R u68 Z378 68),(R Z4047 u78 78),(R (R (R Z7841 u47 47) u64 64) u128 128),(R u68 Z378 68)⟩,⟨(R u96 Z1438 96),(R Z5206 u87 87),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2287,(R Z6130 u94 94),Z2287,Z2287⟩,⟨(R u121 Z3027 121),(R (R Z7094 u64 64) u128 128),(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R (R (R Z647 u78 78) u79 79) u109 109),Z4406,(R (R (R Z647 u78 78) u79 79) u109 109),(R (R (R Z647 u78 78) u79 79) u109 109)⟩,⟨(R Z1763 u106 106),Z5372,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2584,(R Z6440 u47 47),Z2584,Z2584⟩,⟨Z3357,(R (R Z7264 u64 64) u128 128),Z3357,Z3357⟩⟩,⟨⟨Z917,Z4673,Z917,Z917⟩,⟨Z1962,Z5583,Z1962,Z1962⟩,⟨(R u53 Z2728 53),(R (R Z6763 u64 64) u128 128),(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3644,(R (R (R Z7452 u64 64) u94 94) u128 128),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3863,(R (R Z7722 u64 64) u128 128),(R u1 Z176 1)⟩,⟨(R u121 Z1270 121),(R Z4845 u78 78),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u42 (R Z2160 u41 41) 42),Z5861,(R u42 (R Z2160 u41 41) 42),(R u42 (R Z2160 u41 41) 42)⟩,⟨(R u57 Z2922 57),(R Z6992 u94 94),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z436,(R Z4230 u87 87),Z436,Z436⟩,⟨(R Z1498 u94 94),(R Z5257 u87 87),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R (R Z2398 u78 78) u109 109),Z6210,(R (R Z2398 u78 78) u109 109),(R (R Z2398 u78 78) u109 109)⟩,⟨Z3093,(R (R (R Z7136 u64 64) u94 94) u128 128),Z3093,Z3093⟩⟩,⟨⟨(R Z675 u46 46),Z4501,(R Z675 u46 46),(R Z675 u46 46)⟩,⟨Z1815,Z5411,Z1815,Z1815⟩,⟨Z2637,(R Z6524 u47 47),Z2637,Z2637⟩,⟨Z3460,(R Z7297 u94 94),Z3460,Z3460⟩⟩,⟨⟨(R u4 Z986 4),Z4696,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1984,Z5691,Z1984,Z1984⟩,⟨(R u117 Z2748 117),(R (R Z6805 u64 64) u128 128),(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨Z3707,Z7499,Z3707,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3738,(R (R Z7577 u64 64) u128 128),(R u65 Z27 65)⟩,⟨(R u117 Z1067 117),Z4725,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2022,Z5746,Z2022,Z2022⟩,⟨(R u117 (R u86 Z2788 86) 117),(R Z6897 u46 46),(R u117 (R u86 Z2788 86) 117),(R u117 (R u86 Z2788 86) 117)⟩⟩,⟨⟨(R Z276 u78 78),Z3970,(R Z7788 u47 47),(R Z276 u78 78)⟩,⟨Z1334,(R Z4884 u78 78),Z1334,Z1334⟩,⟨Z2232,(R Z5990 u94 94),Z2232,Z2232⟩,⟨(R u57 Z2948 57),(R (R Z7036 u64 64) u128 128),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z546,Z4278,Z546,Z546⟩,⟨(R (R (R Z1605 u79 79) u87 87) u91 91),(R Z5302 u87 87),(R (R (R Z1605 u79 79) u87 87) u91 91),(R (R (R Z1605 u79 79) u87 87) u91 91)⟩,⟨Z2484,(R (R Z6292 u64 64) u128 128),Z2484,Z2484⟩,⟨(R (R Z3206 u94 94) u128 128),Z7173,(R (R Z3206 u94 94) u128 128),(R (R Z3206 u94 94) u128 128)⟩⟩,⟨⟨(R u15 Z760 15),Z4550,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u68 Z1860 68),Z5538,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2690,(R Z6662 u47 47),Z2690,Z2690⟩,⟨Z3566,(R Z7366 u46 46),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3786,(R (R Z7627 u46 46) u47 47),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1134,(R (R Z4782 u78 78) u87 87),Z1134,Z1134⟩,⟨Z2053,Z5808,Z2053,Z2053⟩,⟨(R u117 Z2843 117),Z6926,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4032 u78 78),(R (R (R Z7816 u47 47) u64 64) u128 128),(R u4 Z347 4)⟩,⟨(R u27 Z1363 27),(R Z4900 u78 78),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u42 Z2254 42),(R Z6086 u46 46),(R u42 Z2254 42),(R u42 Z2254 42)⟩,⟨Z2999,(R Z7072 u94 94),Z2999,Z2999⟩⟩,⟨⟨(R u68 Z586 68),Z4374,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u65 Z1700 65),Z5337,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z6362 u94 94),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨(R Z3261 u128 128),(R (R Z7226 u64 64) u128 128),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨(R u65 Z851 65),Z4613,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1924,Z5571,Z1924,Z1924⟩,⟨Z2710,Z6719,Z2710,Z2710⟩,⟨Z3596,(R (R Z7422 u64 64) u128 128),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3833,(R (R Z7677 u64 64) u128 128),(R u68 Z164 68)⟩,⟨(R u86 Z1221 86),(R Z4819 u78 78),(R u86 Z1221 86),(R u86 Z1221 86)⟩,⟨Z2077,Z5848,Z2077,Z2077⟩,⟨Z2901,(R Z6961 u94 94),Z2901,Z2901⟩⟩,⟨⟨(R u1 Z392 1),(R Z4197 u87 87),(R (R (R Z7845 u46 46) u64 64) u128 128),(R u1 Z392 1)⟩,⟨Z1450,(R Z5226 u87 87),Z1450,Z1450⟩,⟨(R Z2292 u106 106),Z6146,(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨(R u121 Z3039 121),(R (R Z7106 u64 64) u128 128),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R (R Z651 u79 79) u109 109),Z4413,(R (R Z651 u79 79) u109 109),(R (R Z651 u79 79) u109 109)⟩,⟨Z1777,Z5389,Z1777,Z1777⟩,⟨Z2601,(R Z6454 u94 94),Z2601,Z2601⟩,⟨Z3376,Z7276,Z3376,Z3376⟩⟩,⟨⟨(R (R Z964 u87 87) u91 91),Z4678,(R (R Z964 u87 87) u91 91),(R (R Z964 u87 87) u91 91)⟩,⟨Z1966,Z5654,Z1966,Z1966⟩,⟨(R u53 Z2735 53),Z6774,(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3671,(R Z7464 u46 46),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u65 Z206 65),Z3874,(R (R (R Z7731 u47 47) u64 64) u128 128),(R u65 Z206 65)⟩,⟨Z1288,(R Z4850 u78 78),Z1288,Z1288⟩,⟨Z2198,Z5865,Z2198,Z2198⟩,⟨(R u121 Z2931 121),(R Z6999 u94 94),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z461,(R Z4238 u87 87),Z461,Z461⟩,⟨Z1510,(R Z5264 u87 87),Z1510,Z1510⟩,⟨Z2433,(R Z6222 u47 47),Z2433,Z2433⟩,⟨(R Z3100 u128 128),(R Z7142 u47 47),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨(R u15 Z706 15),Z4510,(R u15 Z706 15),(R u15 Z706 15)⟩,⟨(R u4 Z1822 4),Z5415,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2649,(R Z6542 u94 94),Z2649,Z2649⟩,⟨Z3470,(R Z7303 u46 46),Z3470,Z3470⟩⟩,⟨⟨(R u68 Z999 68),Z4701,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R Z2001 u47 47),Z5700,(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u117 Z2752 117),(R (R Z6828 u64 64) u128 128),(R u117 Z2752 117),(R u117 Z2752 117)⟩,⟨Z3713,(R (R Z7511 u64 64) u128 128),Z3713,Z3713⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37939 ok37939)
