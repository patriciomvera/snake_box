import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s23821 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 9298086850338686091310) (lf 155653) (lf 155653)) (node (lf 103915996995733) (lf 112158239932492) (lf 103915996995733) (lf 103915996995733)) (node (lf 1876195) (lf 87970862596116) (lf 1876195) (lf 1876195)) (lf 3457357)) (node (node (lf 3422724115) (lf 8265069185507607035956) (lf 3422724115) (lf 3422724115)) (node (lf 4094107697) (lf 1026938370301657174) (lf 4094107697) (lf 4094107697)) (node (lf 7584211023) (lf 7674593220167616217120) (lf 7584211023) (lf 7584211023)) (lf 3449251)) (node (node (lf 12819112079) (lf 13825163342) (lf 12819112079) (lf 12819112079)) (node (lf 44535523139655) (lf 1022420479438716948) (lf 44535523139655) (lf 44535523139655)) (node (lf 8523800679) (lf 1044931877552980016) (lf 8523800679) (lf 8523800679)) (lf 918833285130780700)) (node (node (lf 12685025451) (lf 7896134307331279798330) (lf 12685025451) (lf 12685025451)) (node (lf 119311441748119) (lf 1153002877862707212) (lf 119311441748119) (lf 119311441748119)) (node (lf 3227913) (lf 140750239809598) (lf 3227913) (lf 3227913)) (lf 7516930076))) (node (node (node (lf 565253) (lf 1144009971320176686) (lf 565253) (lf 565253)) (node (lf 34638576115739) (lf 1008919572671840334) (lf 34638576115739) (lf 34638576115739)) (node (lf 1908841) (lf 103364025614356) (lf 1908841) (lf 1908841)) (lf 3227993)) (node (node (lf 83418980732527781374738436) (lf 963869283820683316) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 11953940565910645915652) (lf 7517028442) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 13577312605488510795824) (lf 7674692299359418548256) (lf 13577312605488510795824) (lf 13577312605488510795824)) (lf 3441023)) (node (node (lf 2617548835) (lf 139652204838996) (lf 2617548835) (lf 2617548835)) (node (lf 1712209) (lf 1022408385884373028) (lf 1712209) (lf 1712209)) (node (lf 2072827) (lf 1153035865627951152) (lf 2072827) (lf 2072827)) (lf 737308)) (node (node (lf 1062952877562298508) (lf 8412679170193105797178) (lf 1062952877562298508) (lf 1062952877562298508)) (node (lf 66526963769369) (lf 1044912086343680012) (lf 66526963769369) (lf 66526963769369)) (node (lf 3277079) (lf 140753058463838) (lf 3277079) (lf 3277079)) (lf 8053981212))) (node (node (node (lf 10403045515) (lf 102266661453876) (lf 10403045515) (lf 10403045515)) (node (lf 1548349) (lf 963886874530332756) (lf 1548349) (lf 1548349)) (node (lf 909387) (lf 87970996813846) (lf 909387) (lf 909387)) (lf 3490145)) (node (node (lf 2214797333) (lf 9371972909123995729972) (lf 2214797333) (lf 2214797333)) (node (lf 1777861) (lf 9372081019704308629600) (lf 1777861) (lf 1777861)) (node (lf 2007219) (lf 1153035864554209312) (lf 2007219) (lf 2007219)) (lf 1144009971319816197)) (node (node (lf 125356406513826) (lf 125359358771296) (lf 125356406513826) (lf 125356406513826)) (node (lf 6107586627) (lf 17181728824) (lf 6107586627) (lf 6107586627)) (node (lf 2089087) (lf 140750239547448) (lf 2089087) (lf 2089087)) (lf 927853678659469340)) (node (node (lf 8781442908838841073806) (lf 9371972912422530613306) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 53332690034775) (lf 6493974567954688507918) (lf 53332690034775) (lf 53332690034775)) (lf 3260711) (lf 116559910174766))) (node (node (node (lf 13892706443) (lf 837768492777685044) (lf 13892706443) (lf 13892706443)) (node (lf 1564735) (lf 116556286443604) (lf 1564735) (lf 1564735)) (node (lf 9224444023323630321834) (lf 936833390257569818) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 3375473)) (node (node (lf 33537319477275) (lf 12483166266) (lf 33537319477275) (lf 33537319477275)) (node (lf 927853687049044106) (lf 1022399588180606988) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 8389566549) (lf 792724797640802342) (lf 8389566549) (lf 8389566549)) (lf 102262634921989)) (node (node (lf 3825606697) (lf 16912449648) (lf 3825606697) (lf 3825606697)) (node (lf 134704738771093) (lf 1859678) (lf 134704738771093) (lf 134704738771093)) (node (lf 141304291885280) (lf 104466221613116) (lf 141304291885280) (lf 141304291885280)) (lf 113257214492700)) (node (node (lf 12550840499) (lf 9371900864724097204300) (lf 12550840499) (lf 12550840499)) (node (lf 1585320401457315920) (lf 103363622961166) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3522875) (lf 837765195719196718)))) (node (node (node (node (lf 286739) (lf 9371900848231422787630) (lf 286739) (lf 286739)) (node (lf 1098981675319574692) (lf 1144026463994773580) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 57731139018789) (lf 7231862348601457147924) (lf 57731139018789) (lf 57731139018789)) (lf 3178833)) (node (node (lf 10403094675) (lf 9371873829932193398836) (lf 10403094675) (lf 10403094675)) (node (lf 1441185969646010416) (lf 117655798153302) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 7449927727) (lf 96767761055776) (lf 7449927727) (lf 7449927727)) (lf 3187075)) (node (node (lf 12819030159) (lf 13825343566) (lf 12819030159) (lf 12819030159)) (node (lf 52232238784527) (lf 15234940950) (lf 52232238784527) (lf 52232238784527)) (node (lf 66528440295513) (lf 846773493277622320) (lf 66528440295513) (lf 66528440295513)) (lf 98962086723612)) (node (node (lf 12684976269) (lf 927843785336537146) (lf 12684976269) (lf 12684976269)) (node (lf 135804116066455) (lf 7674566187574735667212) (lf 135804116066455) (lf 135804116066455)) (node (lf 3178765) (lf 13288325190) (lf 3178765) (lf 3178765)) (lf 1026943867054456860))) (node (node (node (lf 581639) (lf 9371954891426951331886) (lf 581639) (lf 581639)) (node (lf 94905178124558541550600218) (lf 1135020364117262414) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 62129454243881) (lf 7969849205141493235732) (lf 62129454243881) (lf 62129454243881)) (lf 3391835)) (node (node (lf 14228299922) (lf 98962892341300) (lf 14228299922) (lf 14228299922)) (node (lf 1630279) (lf 138546787516506) (lf 1630279) (lf 1630279)) (node (lf 958515) (lf 1153024869437767712) (lf 958515) (lf 958515)) (lf 229381)) (node (node (lf 3422871587) (lf 14362132566) (lf 3422871587) (lf 3422871587)) (node (lf 62127843434513) (lf 1044959919126413348) (lf 62127843434513) (lf 62127843434513)) (node (lf 1711436586065756268) (lf 127555160834096) (lf 1711436586065756268) (lf 1711436586065756268)) (lf 917532)) (node (node (lf 26941189316623) (lf 9371909862027747311674) (lf 26941189316623) (lf 26941189316623)) (node (lf 12691900407449987481624) (lf 846753702068322316) (lf 12691900407449987481624) (lf 12691900407449987481624)) (lf 3522845) (lf 98967723868206))) (node (node (node (lf 13624369291) (lf 117659824472116) (lf 13624369291) (lf 13624369291)) (node (lf 33539064504349) (lf 9298122900026426048596) (lf 33539064504349) (lf 33539064504349)) (node (lf 614443) (lf 10066788374) (lf 614443) (lf 614443)) (lf 3424613)) (node (node (lf 5972959257) (lf 98964100481076) (lf 5972959257) (lf 5972959257)) (node (lf 1908953) (lf 1135032458745348196) (lf 1908953) (lf 1908953)) (node (lf 2056419) (lf 17181179936) (lf 2056419) (lf 2056419)) (lf 14227767301)) (node (node (lf 10847144904496058220550) (lf 138553498501216) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 14295916691) (lf 15235317828) (lf 14295916691) (lf 14295916691)) (node (lf 14093884496544902398014) (lf 108857959956536) (lf 14093884496544902398014) (lf 14093884496544902398014)) (lf 1008918473160097820)) (node (node (lf 1450033) (lf 1144016568390123578) (lf 1450033) (lf 1450033)) (node (lf 69825498701911) (lf 7305658328797149446158) (lf 69825498701911) (lf 69825498701911)) (lf 3309873) (lf 125356003328046))) (node (node (node (lf 2214731791) (lf 9297996781644673400884) (lf 2214731791) (lf 2214731791)) (node (lf 69823216705583) (lf 1135023662652391508) (lf 69823216705583) (lf 69823216705583)) (node (lf 8389501029) (lf 1153024869035114522) (lf 8389501029) (lf 8389501029)) (lf 3482023)) (node (node (lf 18143888187405) (lf 113263388508236) (lf 18143888187405) (lf 18143888187405)) (node (lf 100344827885064449117683724) (lf 1022420478901846028) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 7852433461) (lf 846767993437749286) (lf 7852433461) (lf 7852433461)) (lf 117655797940231)) (node (node (lf 3154468899) (lf 139654889193596) (lf 3154468899) (lf 3154468899)) (node (lf 1098997070630109332) (lf 2097403) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 17249059040) (lf 1153040264479834172) (lf 17249059040) (lf 17249059040)) (lf 1026937269984591900)) (node (node (lf 12550824083) (lf 963882478497087564) (lf 12550824083) (lf 12550824083)) (node (lf 141302345441489) (lf 114358739402766) (lf 141302345441489) (lf 141302345441489)) (lf 3522881) (lf 7822338317239982850094)))) (node (node (node (node (lf 1597579) (lf 963865984614711342) (lf 1597579) (lf 1597579)) (node (lf 3825639465) (lf 9371900865823608832078) (lf 3825639465) (lf 3825639465)) (node (lf 9003074085041039229124) (lf 96766955749396) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3375445)) (node (node (lf 12013723795) (lf 954862084565925940) (lf 12013723795) (lf 12013723795)) (node (lf 1441184869865881632) (lf 1144031961552978006) (lf 1441184869865881632) (lf 1441184869865881632)) (node (lf 17114718415) (lf 846764694902865952) (lf 17114718415) (lf 17114718415)) (lf 3416479)) (node (node (lf 104464343285902) (lf 117661971955796) (lf 104464343285902) (lf 104464343285902)) (node (lf 100949364644899552838074382) (lf 1022431474957811738) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 13872496543863466164312) (lf 104465416306736) (lf 13872496543863466164312) (lf 13872496543863466164312)) (lf 98963563118620)) (node (node (lf 15906349233) (lf 7896161328929044070458) (lf 15906349233) (lf 15906349233)) (node (lf 1108004270018969750) (lf 1153009474932572172) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 3244303) (lf 127557308317776) (lf 3244303) (lf 3244303)) (lf 1144037459110920220))) (node (node (node (lf 1006739467) (lf 9298185929530488422446) (lf 1006739467) (lf 1006739467)) (node (lf 103916399648939) (lf 1026933971584057422) (lf 103916399648939) (lf 103916399648939)) (node (lf 66527500738601) (lf 114359142055956) (lf 66527500738601) (lf 66527500738601)) (lf 3539291)) (node (node (lf 1252013892092182534) (lf 1144013269855060020) (lf 1252013892092182534) (lf 1252013892092182534)) (node (lf 12027736550504384708614) (lf 1026943867188707424) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 811091) (lf 1153025968949411872) (lf 811091) (lf 811091)) (lf 113254932381701)) (node (node (lf 8338730055520019054755) (lf 139652339056726) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 123709085573325) (lf 96763667480624) (lf 123709085573325) (lf 123709085573325)) (node (lf 14020088513050675347516) (lf 12616958008) (lf 14020088513050675347516) (lf 14020088513050675347516)) (lf 918836583665713180)) (node (node (lf 91277957880799342247591950) (lf 102262635184186) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 15101272277) (lf 114358605185036) (lf 15101272277) (lf 15101272277)) (lf 3277089) (lf 7822230230848925761582))) (node (node (node (lf 9887797105876965343236) (lf 12080513076) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 8389107765) (lf 116556286345300) (lf 8389107765) (lf 8389107765)) (node (lf 1941707) (lf 1153025968278323222) (lf 1941707) (lf 1941707)) (lf 3408231)) (node (node (lf 50031738724379) (lf 112162668904506) (lf 50031738724379) (lf 50031738724379)) (node (lf 6107553867) (lf 138546787516518) (lf 6107553867) (lf 6107553867)) (node (lf 1728691) (lf 8560081973902582349860) (lf 1728691) (lf 1728691)) (lf 15033171973)) (node (node (lf 11678310562) (lf 15301804132) (lf 11678310562) (lf 11678310562)) (node (lf 1744981) (lf 1044959921408114758) (lf 1744981) (lf 1744981)) (node (lf 141304358953151) (lf 14496235576) (lf 141304358953151) (lf 141304358953151)) (lf 112158239719452)) (node (node (lf 11216124826914795094032) (lf 927853680270098508) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 69825364451407) (lf 96766553096206) (lf 69825364451407) (lf 69825364451407)) (lf 3391797) (lf 138550143057966))) (node (node (node (lf 3288473613) (lf 8265060178308352278580) (lf 3288473613) (lf 3288473613)) (node (lf 17114325167) (lf 117655261102166) (lf 17114325167) (lf 17114325167)) (node (lf 15906676941) (lf 127553684439066) (lf 15906676941) (lf 15906676941)) (lf 3424627)) (node (node (lf 10478020867438799962132) (lf 125358016593996) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 114912724033677) (lf 15234859020) (lf 114912724033677) (lf 114912724033677)) (node (lf 16443547861) (lf 1153025969352065062) (lf 16443547861) (lf 16443547861)) (lf 1026943867054456837)) (node (node (lf 3959775243) (lf 918836584605384762) (lf 3959775243) (lf 3959775243)) (node (lf 1761367) (lf 6493893502061884063756) (lf 1761367) (lf 1761367)) (node (lf 3260675) (lf 107764890763326) (lf 3260675) (lf 3260675)) (lf 1144030862041055260)) (node (node (lf 33538930286629) (lf 112158239834188) (lf 33538930286629) (lf 33538930286629)) (node (lf 140752589619408) (lf 675621311724306452) (lf 140752589619408) (lf 140752589619408)) (lf 3227973) (lf 918829988340924462)))) (node (node (node (node (lf 106663500726410) (lf 1008901980485795886) (lf 106663500726410) (lf 106663500726410)) (node (lf 8120639513) (lf 963883577471844430) (lf 8120639513) (lf 8120639513)) (node (lf 57731273252903) (lf 9932570644) (lf 57731273252903) (lf 57731273252903)) (lf 3359063)) (node (node (lf 1220629) (lf 963869282344288308) (lf 1220629) (lf 1220629)) (node (lf 14161633475) (lf 1144037459110920282) (lf 14161633475) (lf 14161633475)) (node (lf 62129722695761) (lf 87967238914080) (lf 62129722695761) (lf 62129722695761)) (lf 3539325)) (node (node (lf 2214830097) (lf 14227914836) (lf 2214830097) (lf 2214830097)) (node (lf 936862535504150670) (lf 124805307629600) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 1024123) (lf 107763951239216) (lf 1024123) (lf 1024123)) (lf 13690830876)) (node (node (lf 15906349197) (lf 954865383637680186) (lf 15906349197) (lf 15906349197)) (node (lf 66526426882133) (lf 96766418878476) (lf 66526426882133) (lf 66526426882133)) (node (lf 3277077) (lf 17181638744) (lf 3277077) (lf 3277077)) (lf 1135032458745249820))) (node (node (node (lf 9597722763) (lf 1144009971320274990) (lf 9597722763) (lf 9597722763)) (node (lf 9224227824150620029082) (lf 1135020364117442638) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 893027) (lf 140747421237268) (lf 893027) (lf 893027)) (lf 3375457)) (node (node (lf 1677910037) (lf 9371954894725486215220) (lf 1677910037) (lf 1677910037)) (node (lf 1712327) (lf 123153356292192) (lf 1712327) (lf 1712327)) (node (lf 2023669) (lf 1153030366995988512) (lf 2023669) (lf 2023669)) (lf 8053293061)) (node (node (lf 10773348921001831055364) (lf 917594) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1728595) (lf 1044959919931719728) (lf 1728595) (lf 1728595)) (node (lf 9445872513900345131196) (lf 936853181466918968) (lf 9445872513900345131196) (lf 9445872513900345131196)) (lf 1008908577555300380)) (node (node (lf 131403519221927) (lf 9371954898024021098554) (lf 131403519221927) (lf 131403519221927)) (node (lf 12765696389844703002650) (lf 140746884366348) (lf 12765696389844703002650) (lf 12765696389844703002650)) (lf 3260709) (lf 9371756733043346669614))) (node (node (node (lf 1171471) (lf 7527109350565335220276) (lf 1171471) (lf 1171471)) (node (lf 139100906021045) (lf 1026937270118940756) (lf 139100906021045) (lf 139100906021045)) (node (lf 1958059) (lf 17181098006) (lf 1958059) (lf 1958059)) (lf 3359083)) (node (node (lf 12550627467) (lf 12482986042) (lf 12550627467) (lf 12550627467)) (node (lf 13758980291) (lf 138546787582064) (lf 13758980291) (lf 13758980291)) (node (lf 8121131109) (lf 8560136017098110894116) (lf 8121131109) (lf 8121131109)) (lf 983045)) (node (node (lf 7046766631) (lf 983142) (lf 7046766631) (lf 7046766631)) (node (lf 12544308436063486623812) (lf 14496325720) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 1153061709118619838) (lf 15570108472) (lf 1153061709118619838) (lf 1153061709118619838)) (lf 963883575726948380)) (node (node (lf 3557187619) (lf 8412670172889455689804) (lf 3557187619) (lf 3557187619)) (node (lf 53332690018385) (lf 936826793187803150) (lf 53332690018385) (lf 53332690018385)) (lf 3391803) (lf 7896044228741662457902))) (node (node (node (lf 5436219409) (lf 9371864822732938641460) (lf 5436219409) (lf 5436219409)) (node (lf 4228358177) (lf 1008923971792142422) (lf 4228358177) (lf 4228358177)) (node (lf 1941709) (lf 7010501426313609642016) (lf 1941709) (lf 1941709)) (lf 3252619)) (node (node (lf 10805797007) (lf 138552156323916) (lf 10805797007) (lf 10805797007)) (node (lf 1062963875027697804) (lf 15234875406) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 2023543) (lf 846773490995888176) (lf 2023543) (lf 2023543)) (lf 954858784151683100)) (node (node (lf 11745452195) (lf 918836586618650682) (lf 11745452195) (lf 11745452195)) (node (lf 52232641372183) (lf 7010429357724455305228) (lf 52232641372183) (lf 52232641372183)) (node (lf 3547567) (lf 1153040264614051902) (lf 3547567) (lf 3547567)) (lf 117655261069340)) (node (node (lf 93091568025198314593337380) (lf 1026932872743518284) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1153045214162190496) (lf 720657307998093332) (lf 1153045214162190496) (lf 1153045214162190496)) (lf 3227975) (lf 7896134300734210031662))))) (node (node (node (node (node (lf 155659) (lf 7896161322331974303790) (lf 155659) (lf 155659)) (node (lf 99517816152213) (lf 1135019264605732940) (lf 99517816152213) (lf 99517816152213)) (node (lf 1859779) (lf 720657310548230164) (lf 1859779) (lf 1859779)) (lf 3490125)) (node (node (lf 1812127763) (lf 927840486801653812) (lf 1812127763) (lf 1812127763)) (node (lf 4094107681) (lf 1026938370838528086) (lf 4094107681) (lf 4094107681)) (node (lf 7584210991) (lf 91270202834976) (lf 7584210991) (lf 7584210991)) (lf 3473785)) (node (node (lf 10403111055) (lf 123159127523406) (lf 10403111055) (lf 10403111055)) (node (lf 44535523139599) (lf 1022431474555158548) (lf 44535523139599) (lf 44535523139599)) (node (lf 8523800663) (lf 140749299974192) (lf 8523800663) (lf 8523800663)) (lf 927840484519739420)) (node (node (lf 11879669901) (lf 927843783860142138) (lf 11879669901) (lf 11879669901)) (node (lf 119311441649815) (lf 84671790792716) (lf 119311441649815) (lf 119311441649815)) (node (lf 3260681) (lf 127556503011396) (lf 3260681) (lf 3260681)) (lf 8053800988))) (node (node (node (lf 122887) (lf 1008901981559586862) (lf 122887) (lf 122887)) (node (lf 32439015923739) (lf 113256543502414) (lf 32439015923739) (lf 32439015923739)) (node (lf 62129454243941) (lf 846758100114833428) (lf 62129454243941) (lf 62129454243941)) (lf 3277145)) (node (node (lf 83418980840614172431630340) (lf 963869284357554228) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 15369674949) (lf 8053899354) (lf 15369674949) (lf 15369674949)) (node (lf 974965) (lf 103364830920736) (lf 974965) (lf 974965)) (lf 3473791)) (node (node (lf 2885984291) (lf 14362034262) (lf 2885984291) (lf 2885984291)) (node (lf 53331750412365) (lf 1022425978070679588) (lf 53331750412365) (lf 53331750412365)) (node (lf 2089211) (lf 118759067680816) (lf 2089211) (lf 2089211)) (lf 15033171996)) (node (node (lf 1433647) (lf 963872582355566650) (lf 1433647) (lf 1433647)) (node (lf 12691792317210438565912) (lf 140746884055052) (lf 12691792317210438565912) (lf 12691792317210438565912)) (lf 3326231) (lf 139646433361948))) (node (node (node (lf 11476787339) (lf 112162266251316) (lf 11476787339) (lf 11476787339)) (node (lf 4094124085) (lf 963886875335639124) (lf 4094124085) (lf 4094124085)) (node (lf 909355) (lf 8560009908611962896406) (lf 909355) (lf 909355)) (lf 3514795)) (node (node (lf 3825410069) (lf 98963563528244) (lf 3825410069) (lf 3825410069)) (node (lf 1908933) (lf 125352379465828) (lf 1908933) (lf 1908933)) (node (lf 2023651) (lf 1153040262600785952) (lf 2023651) (lf 2023651)) (lf 954862082686615557)) (node (node (lf 1368103) (lf 15033221216) (lf 1368103) (lf 1368103)) (node (lf 6107586579) (lf 1022431477239513148) (lf 6107586579) (lf 6107586579)) (node (lf 69826438225983) (lf 13153894456) (lf 69826438225983) (lf 69826438225983)) (lf 954875276826345500)) (node (node (lf 8781505959783715651726) (lf 102262635282490) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 53332690034767) (lf 720654009463209998) (lf 53332690034767) (lf 53332690034767)) (lf 3309863) (lf 117659421818926))) (node (node (node (lf 13892968591) (lf 8412553066105004310580) (lf 13892968591) (lf 13892968591)) (node (lf 4228341807) (lf 1135023662652244052) (lf 4228341807) (lf 4228341807)) (node (lf 7584194661) (lf 10335223834) (lf 7584194661) (lf 7584194661)) (lf 3408241)) (node (node (lf 15944730714125) (lf 12483231802) (lf 15944730714125) (lf 15944730714125)) (node (lf 1679437) (lf 1022401787203895308) (lf 1679437) (lf 1679437)) (node (lf 8389566517) (lf 96768163708966) (lf 8389566517) (lf 8389566517)) (lf 102262634921991)) (node (node (lf 7046832169) (lf 17046683760) (lf 7046832169) (lf 7046832169)) (node (lf 134704470204565) (lf 15571116136) (lf 134704470204565) (lf 134704470204565)) (node (lf 17249059068) (lf 107764756545596) (lf 17249059068) (lf 17249059068)) (lf 1144027563506122780)) (node (node (lf 12148170915) (lf 8265105227498765598796) (lf 12148170915) (lf 12148170915)) (node (lf 1585320401457315872) (lf 104463134605326) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3350935) (lf 837765196256067630)))) (node (node (node (node (lf 77978150488493595035746308) (lf 963865983809404974) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1098981675319574676) (lf 1135019264605880396) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 107598678076773038304280644) (lf 792714902036152340) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3211601)) (node (node (lf 12013707411) (lf 7896161325630509187124) (lf 12013707411) (lf 12013707411)) (node (lf 1441185969646010400) (lf 1135024762163953750) (lf 1441185969646010400) (lf 1441185969646010400)) (node (lf 8523735119) (lf 792721501656055840) (lf 8523735119) (lf 8523735119)) (lf 3219847)) (node (node (lf 87971266216078) (lf 13825409102) (lf 87971266216078) (lf 87971266216078)) (node (lf 52232104501263) (lf 1044959918186889238) (lf 52232104501263) (lf 52232104501263)) (node (lf 66528440295481) (lf 8560136023695180660784) (lf 66528440295481) (lf 66528440295481)) (lf 1008905279020367900)) (node (node (lf 12685025445) (lf 927843785873408058) (lf 12685025445) (lf 12685025445)) (node (lf 1108004270019068102) (lf 87970325725196) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 3195149) (lf 17181491270) (lf 3195149) (lf 3195149)) (lf 123152148201500))) (node (node (node (lf 204817) (lf 1026916379398012974) (lf 204817) (lf 204817)) (node (lf 94905178115550791936065562) (lf 1144027563506221134) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 66527500754985) (lf 104463537258516) (lf 66527500754985) (lf 66527500754985)) (lf 3440987)) (node (node (lf 116560313360530) (lf 98963563429940) (lf 116560313360530) (lf 116560313360530)) (node (lf 56630687948871) (lf 139646433362010) (lf 56630687948871) (lf 56630687948871)) (node (lf 974947) (lf 7674701306558673305632) (lf 974947) (lf 974947)) (lf 229383)) (node (node (lf 11208532131) (lf 14362214486) (lf 11208532131) (lf 11208532131)) (node (lf 62128917192781) (lf 1022431475763118118) (lf 62128917192781) (lf 62128917192781)) (node (lf 14020088513050675347516) (lf 17181311024) (lf 14020088513050675347516) (lf 14020088513050675347516)) (lf 983068)) (node (node (lf 34637904994319) (lf 1008908577555562554) (lf 34637904994319) (lf 34637904994319)) (node (lf 123709622509781) (lf 1153024868095590412) (lf 123709622509781) (lf 123709622509781)) (lf 3178785) (lf 6862999539014284247086))) (node (node (node (lf 7453250302387237781643) (lf 12080332852) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 68723570860085) (lf 9371909876321398472788) (lf 68723570860085) (lf 68723570860085)) (node (lf 109412288176133264657432618) (lf 82469680775190) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3457381)) (node (node (lf 5973155865) (lf 1144013269855240244) (lf 5973155865) (lf 5973155865)) (node (lf 1663051) (lf 1144039658134306916) (lf 1663051) (lf 1663051)) (node (lf 2056403) (lf 140748226543648) (lf 2056403) (lf 2056403)) (lf 14362001413)) (node (node (lf 11678310562) (lf 139653010145376) (lf 11678310562) (lf 11678310562)) (node (lf 14430134467) (lf 1022431477910601798) (lf 14430134467) (lf 14430134467)) (node (lf 14093884496544365527102) (lf 13959299128) (lf 14093884496544365527102) (lf 14093884496544365527102)) (lf 1026932871938015260)) (node (node (lf 7583703087) (lf 1144016568390189114) (lf 7583703087) (lf 7583703087)) (node (lf 69825498701903) (lf 91268994875406) (lf 69825498701903) (lf 69825498701903)) (lf 3162419) (lf 11677777966))) (node (node (node (lf 3288473615) (lf 9371783757939645825076) (lf 3288473615) (lf 3288473615)) (node (lf 12819325103) (lf 1144030862041350228) (lf 12819325103) (lf 12819325103)) (node (lf 7315693645) (lf 7969849208440028119066) (lf 7315693645) (lf 7315693645)) (lf 3506545)) (node (node (lf 33537319477269) (lf 117661435084876) (lf 33537319477269) (lf 33537319477269)) (node (lf 12249124497688531386380) (lf 1022421578413490188) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 16980549861) (lf 1044926379994841126) (lf 16980549861) (lf 16980549861)) (lf 7516930053)) (node (node (lf 3959808043) (lf 7600977394952135344186) (lf 3959808043) (lf 3959808043)) (node (lf 9002984002601856041108) (lf 127558583386206) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 17249042656) (lf 127555966140476) (lf 17249042656) (lf 17249042656)) (lf 116555749425180)) (node (node (lf 837768498751226002) (lf 1008918473160212556) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 123709622460577) (lf 9530228750) (lf 123709622460577) (lf 123709622460577)) (lf 3547567) (lf 7896125293534955274286)))) (node (node (node (node (lf 1335443) (lf 963865985285799982) (lf 1335443) (lf 1335443)) (node (lf 3825639449) (lf 963883575995449422) (lf 3825639449) (lf 3825639449)) (node (lf 9003074085041039229092) (lf 846758097833099284) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3424597)) (node (node (lf 14161207443) (lf 954862085102796852) (lf 14161207443) (lf 14161207443)) (node (lf 4765294659) (lf 123152819290202) (lf 4765294659) (lf 4765294659)) (node (lf 17114718383) (lf 855771894291824672) (lf 17114718383) (lf 17114718383)) (lf 3441021)) (node (node (lf 104463940632718) (lf 14227816532) (lf 104463940632718) (lf 104463940632718)) (node (lf 114912858267791) (lf 15234973722) (lf 114912858267791) (lf 114912858267791)) (node (lf 13872496543863466164280) (lf 855780692532379696) (lf 13872496543863466164280) (lf 13872496543863466164280)) (lf 98964099989532)) (node (node (lf 12684927117) (lf 954865381624414266) (lf 12684927117) (lf 12684927117)) (node (lf 1108003719927611542) (lf 90169349013516) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3326223) (lf 17181573200) (lf 3326223) (lf 3326223)) (lf 125351171489820))) (node (node (node (lf 1812045835) (lf 95665028644910) (lf 1812045835) (lf 1812045835)) (node (lf 103916399648923) (lf 1026933972255146062) (lf 103916399648923) (lf 103916399648923)) (node (lf 66528037642281) (lf 9932881940) (lf 66528037642281) (lf 66528037642281)) (lf 3162463)) (node (node (lf 10256777027746147745798) (lf 8412724202890844700724) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 14430101703) (lf 1026943867859796064) (lf 14430101703) (lf 14430101703)) (node (lf 811059) (lf 107762877497376) (lf 811059) (lf 811059)) (lf 123151744991237)) (node (node (lf 1351717) (lf 15033172058) (lf 1351717) (lf 1351717)) (node (lf 15101206735) (lf 124806381371440) (lf 15101206735) (lf 15101206735)) (node (lf 141304224719037) (lf 103360401735736) (lf 141304224719037) (lf 141304224719037)) (lf 927843783054671900)) (node (node (lf 91277957943850287122169870) (lf 1144016568389943354) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 123159866687700) (lf 9396011020) (lf 123159866687700) (lf 123159866687700)) (lf 3326241) (lf 7896017207143898185774))) (node (node (node (lf 9887797112474236461060) (lf 12080578612) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 8389107741) (lf 1144030862041104468) (lf 8389107741) (lf 8389107741)) (node (lf 1941675) (lf 8560181045397803286550) (lf 1941675) (lf 1941675)) (lf 3424615)) (node (node (lf 10404224881745549475850) (lf 113262180548666) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 6107521091) (lf 139646433362022) (lf 6107521091) (lf 6107521091)) (node (lf 9224480056518695862450) (lf 11006312484) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 15033171975)) (node (node (lf 2751782949) (lf 138553766936676) (lf 2751782949) (lf 2751782949)) (node (lf 48933972369477) (lf 15235416144) (lf 48933972369477) (lf 48933972369477)) (node (lf 141304358887615) (lf 118753564753976) (lf 141304358887615) (lf 141304358887615)) (lf 1135019264605519900)) (node (node (lf 1450158) (lf 927853680941187148) (lf 1450158) (lf 1450158)) (node (lf 69825364418639) (lf 1153018271159943182) (lf 69825364418639) (lf 69825364418639)) (lf 3424565) (lf 139649654702126))) (node (node (node (lf 5435957261) (lf 8412634130898297126964) (lf 5435957261) (lf 5435957261)) (node (lf 139650796044462) (lf 117655797973078) (lf 139650796044462) (lf 139650796044462)) (node (lf 1941733) (lf 17181130778) (lf 1941733) (lf 1941733)) (lf 3473779)) (node (node (lf 10478020867438799962124) (lf 13691043916) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 130305886822541) (lf 124803965763596) (lf 130305886822541) (lf 130305886822541)) (node (lf 16443547829) (lf 8560181054193896308774) (lf 16443547829) (lf 16443547829)) (lf 1135030259721961477)) (node (node (lf 1433771) (lf 8265060181606887161914) (lf 1433771) (lf 1433771)) (node (lf 52232775721031) (lf 7674485122781442850828) (lf 52232775721031) (lf 52232775721031)) (node (lf 3293443) (lf 1153030369009254462) (lf 3293443) (lf 3293443)) (lf 1008923970718318620)) (node (node (lf 33538930286613) (lf 9298167931624653324364) (lf 33538930286613) (lf 33538930286613)) (node (lf 123709555343520) (lf 84672327663636) (lf 123709555343520) (lf 123709555343520)) (lf 3260741) (lf 918829989012013102)))) (node (node (node (node (lf 106501) (lf 95664357457966) (lf 106501) (lf 106501)) (node (lf 1531963) (lf 963883578008715342) (lf 1531963) (lf 1531963)) (node (lf 108203214782563847118798918) (lf 1044916484390191124) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3424599)) (node (node (lf 29139004497941) (lf 8265105214304626065460) (lf 29139004497941) (lf 29139004497941)) (node (lf 1613893) (lf 125351171489882) (lf 1613893) (lf 1613893)) (node (lf 62129454063665) (lf 1044923081459957792) (lf 62129454063665) (lf 62129454063665)) (lf 3359103)) (node (node (lf 6509830173) (lf 14227996756) (lf 6509830173) (lf 6509830173)) (node (lf 1071971074416656526) (lf 1022420480244023328) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 1040507) (lf 108863462883376) (lf 1040507) (lf 1040507)) (lf 13825064988)) (node (node (lf 1062952877965000868) (lf 9371900854828492554298) (lf 1062952877965000868) (lf 1062952877965000868)) (node (lf 66526963769431) (lf 846753699786588172) (lf 66526963769431) (lf 66526963769431)) (node (lf 3162391) (lf 15570108510) (lf 3162391) (lf 3162391)) (lf 1144039658134208540))) (node (node (node (lf 10403029131) (lf 1135002771931398190) (lf 10403029131) (lf 10403029131)) (node (lf 9224227824150619963546) (lf 1144027563506401358) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 893003) (lf 6493974572352735019030) (lf 893003) (lf 893003)) (lf 3408225)) (node (node (lf 2214797335) (lf 1026919677932896308) (lf 2214797335) (lf 2214797335)) (node (lf 1777863) (lf 1135030259722092640) (lf 1777863) (lf 1777863)) (node (lf 2056437) (lf 114359947362336) (lf 2056437) (lf 2056437)) (lf 8053293063)) (node (node (lf 12148056227) (lf 983130) (lf 12148056227) (lf 12148056227)) (node (lf 5839167571) (lf 124807186710584) (lf 5839167571) (lf 5839167571)) (node (lf 1153060609606975676) (lf 12751192120) (lf 1153060609606975676) (lf 1153060609606975676)) (lf 1026922976333217820)) (node (node (lf 105015240155279) (lf 1026922976467779642) (lf 105015240155279) (lf 105015240155279)) (node (lf 12765696389844702937114) (lf 81373390077966) (lf 12765696389844702937114) (lf 12765696389844702937114)) (lf 3326245) (lf 102266258800686))) (node (node (node (lf 9961448974183116652550) (lf 7600896326860307644468) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 16980091067) (lf 1026937270790029396) (lf 16980091067) (lf 16980091067)) (node (lf 1859787) (lf 87971265249306) (lf 1859787) (lf 1859787)) (lf 3391851)) (node (node (lf 102264984453258) (lf 123157785346106) (lf 102264984453258) (lf 102264984453258)) (node (lf 13758980235) (lf 139646433427568) (lf 13758980235) (lf 13758980235)) (node (lf 8121131093) (lf 114360215797796) (lf 8121131093) (lf 8121131093)) (lf 983047)) (node (node (lf 3288670245) (lf 16912449638) (lf 3288670245) (lf 3288670245)) (node (lf 12544308436063486623764) (lf 15235481688) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 1153061709118554302) (lf 2097208) (lf 1153061709118554302) (lf 1153061709118554302)) (lf 113255738097692)) (node (node (lf 3959840803) (lf 954875278034370636) (lf 3959840803) (lf 3959840803)) (node (lf 53332690018337) (lf 9529917454) (lf 53332690018337) (lf 53332690018337)) (lf 3440955) (lf 837765194242801710))) (node (node (node (lf 1204243) (lf 7822347327737772490804) (lf 1204243) (lf 1204243)) (node (lf 4228325425) (lf 9298167937122211463254) (lf 4228325425) (lf 4228325425)) (node (lf 1957999) (lf 90170691190816) (lf 1957999) (lf 1957999)) (lf 3375481)) (node (node (lf 12819112091) (lf 139651667968076) (lf 12819112091) (lf 12819112091)) (node (lf 1062962225558880396) (lf 1044959917650018318) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 8523817079) (lf 936845484885475376) (lf 8523817079) (lf 8523817079)) (lf 95663551791132)) (node (node (lf 12550791339) (lf 9298077849736501100602) (lf 12550791339) (lf 12550791339)) (node (lf 103367511432038939215151174) (lf 7231790286609372577804) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3383707) (lf 12751454270) (lf 3383707) (lf 3383707)) (lf 117655797940252)) (node (node (lf 93091568025198314593337364) (lf 1026932873280389196) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1859683) (lf 6936696429023057936404) (lf 1859683) (lf 1859683)) (lf 3342663) (lf 927837186790375470))))) (node (node (node (node (node (lf 286731) (lf 8265096203806836424750) (lf 286731) (lf 286731)) (node (lf 103915996881045) (lf 112158240014412) (lf 103915996881045) (lf 103915996881045)) (node (lf 1859747) (lf 8560009907512451268628) (lf 1859747) (lf 1859747)) (lf 3457359)) (node (node (lf 3422773267) (lf 927840487338524724) (lf 3422773267) (lf 3422773267)) (node (lf 4094042145) (lf 117655261200470) (lf 4094042145) (lf 4094042145)) (node (lf 8523735143) (lf 792721499105919008) (lf 8523735143) (lf 8523735143)) (lf 3506553)) (node (node (lf 12819062935) (lf 125358150811726) (lf 12819062935) (lf 12819062935)) (node (lf 52232238784583) (lf 15234924564) (lf 52232238784583) (lf 52232238784583)) (node (lf 7986798679) (lf 7674692308155511570480) (lf 7986798679) (lf 7986798679)) (lf 954862082686615580)) (node (node (lf 12684976293) (lf 8265069188806141919290) (lf 12684976293) (lf 12684976293)) (node (lf 135804250415255) (lf 6493974566855176880140) (lf 135804250415255) (lf 135804250415255)) (node (lf 3293449) (lf 17181474884) (lf 3293449) (lf 3293449)) (lf 138546787336220))) (node (node (node (lf 188423) (lf 1008901982096457774) (lf 188423) (lf 188423)) (node (lf 94905178124558541550665770) (lf 113257214591054) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 66527500755045) (lf 8560136008302017871892) (lf 66527500755045) (lf 66527500755045)) (lf 3342681)) (node (node (lf 117110136283283) (lf 9371909858729212428340) (lf 117110136283283) (lf 117110136283283)) (node (lf 125908377247941) (lf 138546787434586) (lf 125908377247941) (lf 125908377247941)) (node (lf 958563) (lf 846764697184600096) (lf 958563) (lf 958563)) (lf 3506559)) (node (node (lf 3422855203) (lf 123159664394326) (lf 3422855203) (lf 3422855203)) (node (lf 62127843434573) (lf 1022431475628900388) (lf 62127843434573) (lf 62127843434573)) (node (lf 2056379) (lf 1153040263674527792) (lf 2056379) (lf 2056379)) (lf 15301640220)) (node (node (lf 26941189349415) (lf 963872582892437562) (lf 26941189349415) (lf 26941189349415)) (node (lf 12691900403601495457816) (lf 7010609501709550452748) (lf 12691900403601495457816) (lf 12691900403601495457816)) (lf 3277083) (lf 138546787581980))) (node (node (node (lf 13624270987) (lf 113261777895476) (lf 13624270987) (lf 13624270987)) (node (lf 4094124061) (lf 963886876006727764) (lf 4094124061) (lf 4094124061)) (node (lf 811083) (lf 891795194289520662) (lf 811083) (lf 811083)) (lf 3375461)) (node (node (lf 5972893717) (lf 98964100399156) (lf 5972893717) (lf 5972893717)) (node (lf 1777873) (lf 1135032458745266276) (lf 1777873) (lf 1777873)) (node (lf 2023635) (lf 10738188320) (lf 2023635) (lf 2023635)) (lf 954862082686615559)) (node (node (lf 56628003282983) (lf 15033303136) (lf 56628003282983) (lf 56628003282983)) (node (lf 14430150867) (lf 15235252284) (lf 14430150867) (lf 14430150867)) (node (lf 14093884496544902529118) (lf 936857579513495608) (lf 14093884496544902529118) (lf 14093884496544902529118)) (lf 963882476215304220)) (node (node (lf 8781505959783715618958) (lf 102262635364410) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 69825498701915) (lf 7674566188674247294990) (lf 69825498701915) (lf 69825498701915)) (lf 3408175) (lf 11677679662))) (node (node (node (lf 113261375774858) (lf 837768494254080052) (lf 113261375774858) (lf 113261375774858)) (node (lf 8523341883) (lf 116556286525524) (lf 8523341883) (lf 8523341883)) (node (lf 8389533805) (lf 140747823579162) (lf 8389533805) (lf 8389533805)) (lf 3441009)) (node (node (lf 33537051025429) (lf 138550948364346) (lf 33537051025429) (lf 33537051025429)) (node (lf 44535388872717) (lf 1022407284762116108) (lf 44535388872717) (lf 44535388872717)) (node (lf 7852564565) (lf 8560081975002093977638) (lf 7852564565) (lf 7852564565)) (lf 117654589980679)) (node (node (lf 7046897705) (lf 16912449656) (lf 7046897705) (lf 7046897705)) (node (lf 1098997070630109380) (lf 2097251) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 141304291885280) (lf 936852082894962748) (lf 141304291885280) (lf 141304291885280)) (lf 963886874261880860)) (node (node (lf 12148170899) (lf 963882477289128012) (lf 12148170899) (lf 12148170899)) (node (lf 1585320401457250336) (lf 1153025967741452302) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3375425) (lf 9297996778346138517550)))) (node (node (node (node (lf 1204363) (lf 8265105211006091182126) (lf 1204363) (lf 1204363)) (node (lf 1098977826827436180) (lf 1144026463994839116) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 107598678076773038304280612) (lf 6936768486617095995412) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3244369)) (node (node (lf 14161191059) (lf 954862083089530932) (lf 14161191059) (lf 14161191059)) (node (lf 1441185969645944864) (lf 1144031961552912470) (lf 1441185969645944864) (lf 1441185969645944864)) (node (lf 8523735087) (lf 8560081971703559094304) (lf 8523735087) (lf 8523735087)) (lf 3375485)) (node (node (lf 104464343318678) (lf 138552290541646) (lf 104464343318678) (lf 104464343318678)) (node (lf 100949364644900102929465414) (lf 1022413882771505178) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 66528440164409) (lf 1153024870511509552) (lf 66528440164409) (lf 66528440164409)) (lf 1026919677798285340)) (node (node (lf 11879620749) (lf 9298086856935755857978) (lf 11879620749) (lf 11879620749)) (node (lf 972895731106496662) (lf 720652912501719052) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 3162383) (lf 118761215164496) (lf 3162383) (lf 3162383)) (lf 123152819290140))) (node (node (node (lf 335889) (lf 1026916380069101614) (lf 335889) (lf 335889)) (node (lf 94905178124557991190806554) (lf 1008919573745631310) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 66528037642341) (lf 1153025968144105492) (lf 66528037642341) (lf 66528037642341)) (lf 3473755)) (node (node (lf 14228553877) (lf 98964100300852) (lf 14228553877) (lf 14228553877)) (node (lf 12027664488512300269574) (lf 138546787582042) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 974931) (lf 104464342564896) (lf 974931) (lf 974931)) (lf 112155286536197)) (node (node (lf 12013838499) (lf 14362280022) (lf 12013838499) (lf 12013838499)) (node (lf 12396644407632502292496) (lf 15235072038) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 1711436586065756220) (lf 140749300285488) (lf 1711436586065756220) (lf 1711436586065756220)) (lf 16912449564)) (node (node (lf 34637770711055) (lf 1026922976333479994) (lf 34637770711055) (lf 34637770711055)) (node (lf 14564384981) (lf 104463000387596) (lf 14564384981) (lf 14564384981)) (lf 3211553) (lf 7527082325669036064814))) (node (node (node (lf 1155085) (lf 123157382692916) (lf 1155085) (lf 1155085)) (node (lf 68723570860061) (lf 116555078385748) (lf 68723570860061) (lf 68723570860061)) (node (lf 1958125) (lf 103364159832086) (lf 1958125) (lf 1958125)) (lf 3506533)) (node (node (lf 1269787) (lf 1135006070466347060) (lf 1269787) (lf 1269787)) (node (lf 5302231115) (lf 1135032458745413732) (lf 5302231115) (lf 5302231115)) (node (lf 1859795) (lf 1153049058693939232) (lf 1859795) (lf 1859795)) (lf 737285)) (node (node (lf 1368226) (lf 15301656676) (lf 1368226) (lf 1368226)) (node (lf 14430134419) (lf 15235334214) (lf 14430134419) (lf 14430134419)) (node (lf 115457101795695841518534718) (lf 114355518177336) (lf 115457101795695841518534718) (lf 115457101795695841518534718)) (lf 112157031759900)) (node (node (lf 7583703081) (lf 7896134317226884448332) (lf 7583703081) (lf 7583703081)) (node (lf 52232909938767) (lf 1153012773601722382) (lf 52232909938767) (lf 52232909938767)) (lf 3277107) (lf 11677859886))) (node (node (node (lf 5435957263) (lf 7822338320538517733428) (lf 5435957263) (lf 5435957263)) (node (lf 140200551866543) (lf 1008923970718351446) (lf 140200551866543) (lf 140200551866543)) (node (lf 8389501005) (lf 114359544709146) (lf 8389501005) (lf 8389501005)) (lf 3359091)) (node (node (lf 33537319477261) (lf 13690945612) (lf 33537319477261) (lf 33537319477261)) (node (lf 12249124496039062568972) (lf 1022425976460066828) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 16980549845) (lf 103365233573926) (lf 16980549845) (lf 16980549845)) (lf 7516930055)) (node (node (lf 3154468875) (lf 7822338323837052616762) (lf 3154468875) (lf 3154468875)) (node (lf 1098995421161226388) (lf 140753059471464) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3162371) (lf 17181409340) (lf 3162371) (lf 3162371)) (lf 116556286296092)) (node (node (lf 1482805) (lf 112157031874636) (lf 1482805) (lf 1482805)) (node (lf 141302345441441) (lf 17181032462) (lf 141302345441441) (lf 141302345441441)) (lf 3178821) (lf 8265060175009817395246)))) (node (node (node (node (lf 1597587) (lf 963865985822670894) (lf 1597587) (lf 1597587)) (node (lf 8120639541) (lf 8265105228598277226574) (lf 8120639541) (lf 8120639541)) (node (lf 8707908163813707907236) (lf 855765297222058004) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3490133)) (node (node (lf 12013756563) (lf 9298113875234985246772) (lf 12013756563) (lf 12013756563)) (node (lf 5033730115) (lf 123153356161114) (lf 5033730115) (lf 5033730115)) (node (lf 16040714415) (lf 936836688792453152) (lf 16040714415) (lf 16040714415)) (lf 3473789)) (node (node (lf 1318945) (lf 123159530176596) (lf 1318945) (lf 1318945)) (node (lf 113813078204559) (lf 1044959918455324698) (lf 113813078204559) (lf 113813078204559)) (node (lf 13872496543863466033208) (lf 8560145030894435418160) (lf 13872496543863466033208) (lf 13872496543863466033208)) (lf 1135006070465789980)) (node (node (lf 15906349221) (lf 8265096210403906191418) (lf 15906349221) (lf 15906349221)) (node (lf 1777753) (lf 1153011673955860492) (lf 1777753) (lf 1777753)) (node (lf 3195157) (lf 140751447769168) (lf 3195157) (lf 3195157)) (lf 125351842578460))) (node (node (node (lf 1812062219) (lf 95665565515822) (lf 1812062219) (lf 1812062219)) (node (lf 105015911276699) (lf 1026933972792016974) (lf 105015911276699) (lf 105015911276699)) (node (lf 1908964) (lf 127553281785876) (lf 1908964) (lf 1908964)) (lf 3244383)) (node (node (lf 14429642899) (lf 1008905280094470196) (lf 14429642899) (lf 14429642899)) (node (lf 118211393151171) (lf 123152819339360) (lf 118211393151171) (lf 118211393151171)) (node (lf 679987) (lf 1153029267484344352) (lf 679987) (lf 679987)) (lf 125351036682245)) (node (node (lf 55528894308389) (lf 15301640282) (lf 55528894308389) (lf 55528894308389)) (node (lf 15101206733) (lf 1022420481317765168) (lf 15101206733) (lf 15101206733)) (node (lf 141304224653501) (lf 1044938474622779448) (lf 141304224653501) (lf 141304224653501)) (lf 954865381221548060)) (node (node (lf 91277957943850287122137102) (lf 1008908578629353530) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 52232909840411) (lf 127552744914956) (lf 52232909840411) (lf 52232909840411)) (lf 3178789) (lf 810743596478529582))) (node (node (node (lf 13758472331) (lf 138550545711156) (lf 13758472331) (lf 13758472331)) (node (lf 68723570810909) (lf 8412724220483030745172) (lf 68723570810909) (lf 68723570810909)) (node (lf 1958115) (lf 114359276273686) (lf 1958115) (lf 1958115)) (lf 3457383)) (node (node (lf 10404368996933625331722) (lf 116560715481146) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 6107521035) (lf 138546787582054) (lf 6107521035) (lf 6107521035)) (node (lf 2007157) (lf 1044925280483213348) (lf 2007157) (lf 2007157)) (lf 835589)) (node (node (lf 3288670247) (lf 139653278580836) (lf 3288670247) (lf 3288670247)) (node (lf 48933972369429) (lf 114355853836368) (lf 48933972369429) (lf 48933972369429)) (node (lf 1153061709118619886) (lf 140751984590904) (lf 1153061709118619886) (lf 1153061709118619886)) (lf 1144026463994478620)) (node (node (lf 1466419) (lf 927853681478058060) (lf 1466419) (lf 1466419)) (node (lf 12913288357932668993614) (lf 846754799298215950) (lf 12913288357932668993614) (lf 12913288357932668993614)) (lf 3522869) (lf 7527109347266800336942))) (node (node (node (lf 3288604689) (lf 918833288083767348) (lf 3288604689) (lf 3288604689)) (node (lf 4228358201) (lf 1135024762163773526) (lf 4228358201) (lf 4228358201)) (node (lf 16980484301) (lf 140747823890458) (lf 16980484301) (lf 16980484301)) (lf 3506547)) (node (node (lf 10478020865789331144716) (lf 13691125836) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 1062963875027697860) (lf 1044959917515800588) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 16443416757) (lf 114360350015526) (lf 16443416757) (lf 16443416757)) (lf 138546787581957)) (node (node (lf 1400995) (lf 8412634134196832010298) (lf 1400995) (lf 1400995)) (node (lf 52232775720983) (lf 78074720927756) (lf 52232775720983) (lf 52232775720983)) (node (lf 3416479) (lf 114361960628286) (lf 3416479) (lf 3416479)) (lf 1026938369496236060)) (node (node (lf 31339638464533) (lf 9371954907919625748556) (lf 31339638464533) (lf 31339638464533)) (node (lf 140752589619360) (lf 1153006176934510612) (lf 140752589619360) (lf 140752589619360)) (lf 3342661) (lf 918829989548884014)))) (node (node (node (node (lf 172037) (lf 95665028546606) (lf 172037) (lf 172037)) (node (lf 34638710399003) (lf 9298122896727891165262) (lf 34638710399003) (lf 34638710399003)) (node (lf 108203214782563847118798886) (lf 140747420925972) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3490135)) (node (node (lf 46732801187861) (lf 8412679166894570913844) (lf 46732801187861) (lf 46732801187861)) (node (lf 55531042086981) (lf 125351842578522) (lf 55531042086981) (lf 55531042086981)) (node (lf 13577312605488510992464) (lf 140748226232352) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 3383707)) (node (node (lf 10625756950164750401552) (lf 14228062292) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 1071971074416623758) (lf 15235022880) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 1007707) (lf 114361021104176) (lf 1007707) (lf 1007707)) (lf 14227767324)) (node (node (lf 1062946280492531852) (lf 963872580879171642) (lf 1062946280492531852) (lf 1062946280492531852)) (node (lf 66526963769429) (lf 936825693676175372) (lf 66526963769429) (lf 66526963769429)) (node (lf 3211543) (lf 2097246) (lf 3211543) (lf 3211543)) (lf 7517028380))) (node (node (node (lf 11476770955) (lf 1144009971320356910) (lf 11476770955) (lf 11476770955)) (node (lf 9224218816401005428890) (lf 1135020364117508174) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 892971) (lf 720658407509721110) (lf 892971) (lf 892971)) (lf 3440993)) (node (node (lf 3825410071) (lf 1026919678603984948) (lf 3825410071) (lf 3825410071)) (node (lf 1908935) (lf 1144037459111051360) (lf 1908935) (lf 1908935)) (node (lf 2007267) (lf 936836689732173856) (lf 2007267) (lf 2007267)) (lf 139646432673797)) (node (node (lf 15369281699) (lf 16912449626) (lf 15369281699) (lf 15369281699)) (node (lf 6107603027) (lf 124809065988152) (lf 6107603027) (lf 6107603027)) (node (lf 1153060609606910140) (lf 104459913379896) (lf 1153060609606910140) (lf 1153060609606910140)) (lf 102262098051100)) (node (node (lf 7010555477762724118670) (lf 1026922977138868282) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 12765696388194831515674) (lf 6124994650483552600078) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3162407) (lf 112161863598126))) (node (node (node (lf 9961593089371192508422) (lf 7822257255745224917044) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 16980091061) (lf 1026937271326900308) (lf 16980091061) (lf 16980091061)) (node (lf 1859755) (lf 8560009910810986151962) (lf 1859755) (lf 1859755)) (lf 3457387)) (node (node (lf 18143888236565) (lf 125356808634426) (lf 18143888236565) (lf 18143888236565)) (node (lf 13893198019) (lf 1022395190134030348) (lf 13893198019) (lf 13893198019)) (node (lf 8121131061) (lf 127554355527716) (lf 8121131061) (lf 8121131061)) (lf 17046683653)) (node (node (lf 3825541157) (lf 17046683750) (lf 3825541157) (lf 3825541157)) (node (lf 12544308434414017740820) (lf 1044959922616074328) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 1148555360443678910) (lf 17180639288) (lf 1148555360443678910) (lf 1148555360443678910)) (lf 1008919572671741980)) (node (node (lf 3959840787) (lf 954875278705459276) (lf 3959840787) (lf 3959840787)) (node (lf 53332689952801) (lf 78071634264078) (lf 53332689952801) (lf 53332689952801)) (lf 3473723) (lf 8264979110216524578862))) (node (node (node (lf 1543675923) (lf 7896134304032744914996) (lf 1543675923) (lf 1543675923)) (node (lf 4228325409) (lf 9371954913417183887446) (lf 4228325409) (lf 4228325409)) (node (lf 7584211047) (lf 6494001599448057430048) (lf 7584211047) (lf 7584211047)) (lf 3408249)) (node (node (lf 10805764239) (lf 116562057658446) (lf 10805764239) (lf 10805764239)) (node (lf 1062963875027648652) (lf 1022401787740766228) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 8121147495) (lf 11811618864) (lf 8121147495) (lf 8121147495)) (lf 12080021532)) (node (node (lf 12550758563) (lf 9371864826031473524794) (lf 12550758563) (lf 12550758563)) (node (lf 103367511432038939215151126) (lf 81373255860236) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3178761) (lf 127556100358206) (lf 3178761) (lf 3178761)) (lf 123151745499164)) (node (node (lf 93091568025198314593222676) (lf 9298185946023162839116) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 827491) (lf 7010483405318030360596) (lf 827491) (lf 827491)) (lf 3375437) (lf 927837187595681838))))) (node (node (node (node (node (lf 548875) (lf 954858786031042606) (lf 548875) (lf 548875)) (node (lf 846776247694688404) (lf 1135019264605814860) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 1876069) (lf 1153009475469443092) (lf 1876069) (lf 1876069)) (lf 3490127)) (node (node (lf 10134659219) (lf 9298086853637220974644) (lf 10134659219) (lf 10134659219)) (node (lf 3825606689) (lf 117655798071382) (lf 3825606689) (lf 3825606689)) (node (lf 7449927759) (lf 7674638256163890004000) (lf 7449927759) (lf 7449927759)) (lf 3539321)) (node (node (lf 12819062927) (lf 13825261646) (lf 12819062927) (lf 12819062927)) (node (lf 44535523106831) (lf 1022431474689376278) (lf 44535523106831) (lf 44535523106831)) (node (lf 17114783959) (lf 103365904662576) (lf 17114783959) (lf 17114783959)) (lf 963869282075574300)) (node (node (lf 11476967565) (lf 8412643141396086767674) (lf 11476967565) (lf 11476967565)) (node (lf 118211661586583) (lf 7010483400919983849484) (lf 118211661586583) (lf 118211661586583)) (node (lf 3326217) (lf 1153049061109858372) (lf 3326217) (lf 3326217)) (lf 139646433181724))) (node (node (node (lf 319495) (lf 9298167915131978907694) (lf 319495) (lf 319495)) (node (lf 94905178124558541550665754) (lf 113257751461966) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 66528037642343) (lf 1153024868632461332) (lf 66528037642343) (lf 66528037642343)) (lf 3359067)) (node (node (lf 12080816274) (lf 1008905279020679220) (lf 12080816274) (lf 12080816274)) (node (lf 1026937276964839618) (lf 8053981274) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 958547) (lf 8560136014899087638560) (lf 958547) (lf 958547)) (lf 3539327)) (node (node (lf 2886000675) (lf 125358687682646) (lf 2886000675) (lf 2886000675)) (node (lf 62128917192783) (lf 15235055652) (lf 62128917192783) (lf 62128917192783)) (node (lf 2072701) (lf 11811930160) (lf 2072701) (lf 2072701)) (lf 835612)) (node (node (lf 34637904994343) (lf 9298122885732774887482) (lf 34637904994343) (lf 34637904994343)) (node (lf 12691900407449987498008) (lf 103363488743436) (lf 12691900407449987498008) (lf 12691900407449987498008)) (lf 3490077) (lf 139646433427484))) (node (node (node (lf 11476885643) (lf 116560312827956) (lf 11476885643) (lf 11476885643)) (node (lf 8389107771) (lf 963886876543598676) (lf 8389107771) (lf 8389107771)) (node (lf 811051) (lf 972859988790149142) (lf 811051) (lf 811051)) (lf 3391845)) (node (node (lf 3825475609) (lf 1135006070466199604) (lf 3825475609) (lf 3825475609)) (node (lf 1908945) (lf 1144039658134224996) (lf 1908945) (lf 1908945)) (node (lf 2023603) (lf 127554087092256) (lf 2023603) (lf 2023603)) (lf 1008905279020367877)) (node (node (lf 10846892702916925472774) (lf 15033368672) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 14295916739) (lf 1022431477373730878) (lf 14295916739) (lf 14295916739)) (node (lf 14093884496544902529086) (lf 972886377069330488) (lf 14093884496544902529086) (lf 14093884496544902529086)) (lf 112156226453532)) (node (node (lf 8781505959233624260750) (lf 1135009369001164858) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 53332690001999) (lf 87970459942926) (lf 53332690001999) (lf 53332690001999)) (lf 3457327) (lf 123156980039726))) (node (node (node (lf 1140973581) (lf 837768494790950964) (lf 1140973581) (lf 1140973581)) (node (lf 8523341871) (lf 1144030862041284692) (lf 8523341871) (lf 8523341871)) (node (lf 7584194637) (lf 103364428267546) (lf 7584194637) (lf 7584194637)) (lf 3457393)) (node (node (lf 33537051025421) (lf 139650460008506) (lf 33537051025421) (lf 33537051025421)) (node (lf 12249124497688531386436) (lf 1022408384273760268) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 7852564533) (lf 1153018272770555942) (lf 7852564533) (lf 7852564533)) (lf 117655797940229)) (node (node (lf 1400875) (lf 17046683768) (lf 1400875) (lf 1400875)) (node (lf 972894631594852500) (lf 2097379) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 141304291885280) (lf 118759872987196) (lf 141304291885280) (lf 141304291885280)) (lf 116554273030172)) (node (node (lf 12550824099) (lf 963882477960216652) (lf 12550824099) (lf 12550824099)) (node (lf 1585320401054597152) (lf 108861181181966) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3408193) (lf 9371783754641110941742)))) (node (node (node (node (lf 1335435) (lf 8412679163596036030510) (lf 1335435) (lf 1335435)) (node (lf 1098981675319459988) (lf 7896161339924160348238) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 107598678076771388835266596) (lf 7010555462912068419604) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3342673)) (node (node (lf 10403111059) (lf 8265096207105371308084) (lf 10403111059) (lf 10403111059)) (node (lf 1441185969377509408) (lf 1135024762164019286) (lf 1441185969377509408) (lf 1441185969377509408)) (node (lf 7449731119) (lf 1153018272367902752) (lf 7449731119) (lf 7449731119)) (lf 3391869)) (node (node (lf 104464343318670) (lf 139651802185806) (lf 104464343318670) (lf 104464343318670)) (node (lf 100949364644900102929465358) (lf 1022420479841370138) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 66527500640313) (lf 7674701315354766327856) (lf 66527500640313) (lf 66527500640313)) (lf 98962892029980)) (node (node (lf 12685025421) (lf 9371873833230728282170) (lf 12685025421) (lf 12685025421)) (node (lf 1108004270019068054) (lf 8560009903114404757516) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 3211535) (lf 13959413840) (lf 3211535) (lf 3211535)) (lf 1135030259721961500))) (node (node (node (lf 9740061028098951397380) (lf 1026916380605972526) (lf 9740061028098951397380) (lf 9740061028098951397380)) (node (lf 105016045559963) (lf 9371954909019137376334) (lf 105016045559963) (lf 105016045559963)) (node (lf 62129454227497) (lf 107762072190996) (lf 62129454227497) (lf 62129454227497)) (lf 3490139)) (node (node (lf 1237015) (lf 1135006070466101300) (lf 1237015) (lf 1237015)) (node (lf 12027736546106338197510) (lf 139646433427546) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 974899) (lf 855771896439357472) (lf 974899) (lf 974899)) (lf 112155286536199)) (node (node (lf 12013854883) (lf 138552827412566) (lf 12013854883) (lf 12013854883)) (node (lf 12396716473473078771728) (lf 1044959919260631078) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 1711436586065690684) (lf 936852081955274808) (lf 1711436586065690684) (lf 1711436586065690684)) (lf 17046683676)) (node (node (lf 91277957943850287122169894) (lf 102262098313274) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 15101272279) (lf 1153025967607234572) (lf 15101272279) (lf 15101272279)) (lf 3244321) (lf 7600869301964008489006))) (node (node (node (lf 9887580933094851559428) (lf 12080431156) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 4094074909) (lf 116555749474388) (lf 4094074909) (lf 4094074909)) (node (lf 1941731) (lf 1153024868766679062) (lf 1941731) (lf 1941731)) (lf 3359079)) (node (node (lf 50029725442067) (lf 1144013269855305780) (lf 50029725442067) (lf 50029725442067)) (node (lf 6107537483) (lf 1144039658134372452) (lf 6107537483) (lf 6107537483)) (node (lf 1859763) (lf 792723698129174564) (lf 1859763) (lf 1859763)) (lf 737287)) (node (node (lf 1425575) (lf 15301738596) (lf 1425575) (lf 1425575)) (node (lf 963886882651390098) (lf 124807858077766) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 141304358953199) (lf 140751447654456) (lf 141304358953199) (lf 141304358953199)) (lf 112157702848540)) (node (node (lf 7583703057) (lf 8412643151291691417676) (lf 7583703057) (lf 7583703057)) (node (lf 69825364451415) (lf 7674638246268285353998) (lf 69825364451415) (lf 69825364451415)) (lf 3375413) (lf 11677925422))) (node (node (node (lf 2214731789) (lf 918833286070501428) (lf 2214731789) (lf 2214731789)) (node (lf 17114325179) (lf 1026938369496268886) (lf 17114325179) (lf 17114325179)) (node (lf 16980484325) (lf 10335535130) (lf 16980484325) (lf 16980484325)) (lf 3391859)) (node (node (lf 33537050976269) (lf 123158993305676) (lf 33537050976269) (lf 33537050976269)) (node (lf 112713566560397) (lf 1022431474018287628) (lf 112713566560397) (lf 112713566560397)) (node (lf 16980549813) (lf 104464745218086) (lf 16980549813) (lf 16980549813)) (lf 139646433181703)) (node (node (lf 3959775267) (lf 7896125300132025040954) (lf 3959775267) (lf 3959775267)) (node (lf 1098997070629994644) (lf 5903597691702104670220) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 3227907) (lf 140750105591868) (lf 3227907) (lf 3227907)) (lf 1135023662652096540)) (node (node (lf 31339638579237) (lf 112157702963276) (lf 31339638579237) (lf 31339638579237)) (node (lf 141302345375905) (lf 5903633724897170210836) (lf 141302345375905) (lf 141302345375905)) (lf 3195205) (lf 8412634127599762243630)))) (node (node (node (node (lf 1597603) (lf 9298122879135705120814) (lf 1597603) (lf 1597603)) (node (lf 8120639529) (lf 963883576800755790) (lf 8120639529) (lf 8120639529)) (node (lf 9003074083391570215076) (lf 936830091722686484) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3539285)) (node (node (lf 14161240211) (lf 9371900851529957670964) (lf 14161240211) (lf 14161240211)) (node (lf 13624713411) (lf 1135030259721961562) (lf 13624713411) (lf 13624713411)) (node (lf 62129856913489) (lf 10737877024) (lf 62129856913489) (lf 62129856913489)) (lf 3506557)) (node (node (lf 2214830105) (lf 125358553464916) (lf 2214830105) (lf 2214830105)) (node (lf 1071971074416656582) (lf 1022413883174158368) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 13872496542763149099064) (lf 1153025970023153712) (lf 13872496542763149099064) (lf 13872496542763149099064)) (lf 12482723868)) (node (node (lf 15906152589) (lf 954865383100809274) (lf 15906152589) (lf 15906152589)) (node (lf 53332287348821) (lf 7674638245168773726220) (lf 53332287348821) (lf 53332287348821)) (node (lf 3227925) (lf 14496284760) (lf 3227925) (lf 3227925)) (lf 125352379449372))) (node (node (node (lf 5033385995) (lf 1135002771931316270) (lf 5033385995) (lf 5033385995)) (node (lf 9224227824150620029098) (lf 113257751642190) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 909421) (lf 17181081620) (lf 909421) (lf 909421)) (lf 3318163)) (node (node (lf 14362534034) (lf 9298167918430513791028) (lf 14362534034) (lf 14362534034)) (node (lf 1630405) (lf 123153356210272) (lf 1630405) (lf 1630405)) (node (lf 111830139851395718072385586) (lf 7674737335355692335136) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 125351036682247)) (node (node (lf 10773132748219717271556) (lf 835674) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 123159329751244) (lf 15235153968) (lf 123159329751244) (lf 123159329751244)) (node (lf 1153060609606975724) (lf 140750105313336) (lf 1153060609606975724) (lf 1153060609606975724)) (lf 102260621656092)) (node (node (lf 97318524477583) (lf 9298167921729048674362) (lf 97318524477583) (lf 97318524477583)) (node (lf 12765696389844703002698) (lf 17181016076) (lf 12765696389844703002698) (lf 12765696389844703002698)) (lf 3195173) (lf 8264952088618760306734))) (node (node (node (lf 13691363466) (lf 139650057355316) (lf 13691363466) (lf 13691363466)) (node (lf 12685107381) (lf 1008922871609426004) (lf 12685107381) (lf 12685107381)) (node (lf 1958091) (lf 10067099670) (lf 1958091) (lf 1958091)) (lf 3506535)) (node (node (lf 12550627475) (lf 117660227125306) (lf 12550627475) (lf 12550627475)) (node (lf 13893214411) (lf 139646433427558) (lf 13893214411) (lf 13893214411)) (node (lf 8389599349) (lf 103365099356196) (lf 8389599349) (lf 8389599349)) (lf 835591)) (node (node (lf 3825541159) (lf 917606) (lf 3825541159) (lf 3825541159)) (node (lf 48933972254741) (lf 1044959922079203408) (lf 48933972254741) (lf 48933972254741)) (node (lf 9445881521099734106302) (lf 770104) (lf 9445881521099734106302) (lf 9445881521099734106302)) (lf 954876376337989660)) (node (node (lf 3959857203) (lf 9298086866831360507980) (lf 3959857203) (lf 3959857203)) (node (lf 1843297) (lf 891790796243009550) (lf 1843297) (lf 1843297)) (lf 3359035) (lf 7822257252446690033710))) (node (node (node (lf 5436088337) (lf 9298077846437966217268) (lf 5436088337) (lf 5436088337)) (node (lf 4228358193) (lf 1144031961552732246) (lf 4228358193) (lf 4228358193)) (node (lf 2072813) (lf 6493992592248802672672) (lf 2072813) (lf 2072813)) (lf 3539315)) (node (node (lf 10805797015) (lf 13691191372) (lf 10805797015) (lf 10805797015)) (node (lf 936861435992506508) (lf 1022431474152505358) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 1135041811574325428) (lf 17181229094) (lf 1135041811574325428) (lf 1135041811574325428)) (lf 11677319196)) (node (node (lf 1532075) (lf 918836586081779770) (lf 1532075) (lf 1532075)) (node (lf 48934106488855) (lf 666609714423037964) (lf 48934106488855) (lf 48934106488855)) (node (lf 3514795) (lf 8560262132181328658494) (lf 3514795) (lf 3514795)) (lf 117654589980700)) (node (node (lf 33538661720085) (lf 1026932872072429644) (lf 33538661720085) (lf 33538661720085)) (node (lf 140752589553824) (lf 6493974571253223391252) (lf 140752589553824) (lf 140752589553824)) (lf 3162439) (lf 7822347324439237607470)))) (node (node (node (node (lf 303109) (lf 95665565417518) (lf 303109) (lf 303109)) (node (lf 33539064487963) (lf 9371909873022863589454) (lf 33539064487963) (lf 33539064487963)) (node (lf 108203214782563297027211302) (lf 7010609506107596963860) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3178841)) (node (node (lf 83417800140907063963435012) (lf 963869283149594676) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 11953940561512599404548) (lf 125352379449434) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 13577312605488510992432) (lf 7010609512704666730528) (lf 13577312605488510992432) (lf 13577312605488510992432)) (lf 3408255)) (node (node (lf 1835169) (lf 138552693194836) (lf 1835169) (lf 1835169)) (node (lf 1071970524325265550) (lf 140752723378208) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 1007675) (lf 8560226095687728234544) (lf 1007675) (lf 1007675)) (lf 14362001436)) (node (node (lf 1062952877965000844) (lf 8265105217603160948794) (lf 1062952877965000844) (lf 1062952877965000844)) (node (lf 66526426865689) (lf 9395699724) (lf 66526426865689) (lf 66526426865689)) (node (lf 3227927) (lf 17181769832) (lf 3227927) (lf 3227927)) (lf 8053899292))) (node (node (node (lf 13624254603) (lf 1135002771931463726) (lf 13624254603) (lf 13624254603)) (node (lf 9224227823600260169882) (lf 1144027563506466894) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 909411) (lf 7674566193072293806102) (lf 909411) (lf 909411)) (lf 3473761)) (node (node (lf 5972893719) (lf 1026919679140855860) (lf 5972893719) (lf 5972893719)) (node (lf 1712325) (lf 1135030259722158176) (lf 1712325) (lf 1712325)) (node (lf 2007251) (lf 8560226086891635212320) (lf 2007251) (lf 2007251)) (lf 139646432673799)) (node (node (lf 15369412773) (lf 17046683738) (lf 15369412773) (lf 15369412773)) (node (lf 6107619411) (lf 1859640) (lf 6107619411) (lf 6107619411)) (node (lf 1139548161054703804) (lf 1044939574134423608) (lf 1139548161054703804) (lf 1139548161054703804)) (lf 102262634922012)) (node (node (lf 8781505959783715651750) (lf 1026922977675739194) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 104576584825607806998102042) (lf 84671925010446) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 3227943) (lf 113261375242286))) (node (node (node (lf 81605370723237347941498886) (lf 7896044232040197341236) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 138551150198964) (lf 116555749572692) (lf 138551150198964) (lf 138551150198964)) (node (lf 1663147) (lf 96767358402586) (lf 1663147) (lf 1663147)) (lf 3285391)) (node (node (lf 18143888236557) (lf 12483084346) (lf 18143888236557) (lf 18143888236557)) (node (lf 13893197963) (lf 1022398488668962828) (lf 13893197963) (lf 13893197963)) (node (lf 8389566565) (lf 17181212708) (lf 8389566565) (lf 8389566565)) (lf 17046683655)) (node (node (lf 7046766629) (lf 983152) (lf 7046766629) (lf 7046766629)) (node (lf 119311307415701) (lf 140752723837016) (lf 119311307415701) (lf 119311307415701)) (node (lf 141304359002337) (lf 7674701321951836094524) (lf 141304359002337) (lf 141304359002337)) (lf 1026933971449659420)) (node (node (lf 11289668610479358230546) (lf 954875279242330188) (lf 11289668610479358230546) (lf 11289668610479358230546)) (node (lf 53332287299617) (lf 1044913185855307790) (lf 53332287299617) (lf 53332287299617)) (lf 3506491) (lf 837765195048108078))) (node (node (node (lf 1812111379) (lf 927840485325258804) (lf 1812111379) (lf 1812111379)) (node (lf 4228259873) (lf 1026938369630568534) (lf 4228259873) (lf 4228259873)) (node (lf 8523751535) (lf 747685502832132128) (lf 8523751535) (lf 8523751535)) (lf 3424633)) (node (node (lf 12819112087) (lf 117661569302606) (lf 12819112087) (lf 12819112087)) (node (lf 1695823) (lf 81370504691732) (lf 1695823) (lf 1695823)) (node (lf 8121147479) (lf 96763331936304) (lf 8121147479) (lf 8121147479)) (lf 837768490630152220)) (node (node (lf 12550758539) (lf 7822347331036307374138) (lf 12550758539) (lf 12550758539)) (node (lf 103367511432038389123694614) (lf 666609716973174796) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 3211529) (lf 17181425726) (lf 3211529) (lf 3211529)) (lf 125351037190172)) (node (node (lf 103915996995749) (lf 112157703061580) (lf 103915996995749) (lf 103915996995749)) (node (lf 843875) (lf 7674566191972782178324) (lf 843875) (lf 843875)) (lf 3440973) (lf 927837188803641390))))))
set_option maxRecDepth 524288 in
private def p23821 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x15ce2b9800a8adf15bc0054eb9853a11ac27282ed009a0684099840e9c3311f41ff8e18844b147c112422d8a3e08b2113c51f044d08ae28f822a8a531464294452f8a3214ba2a6c51b0a990eee28e83ba877f14741df43b78a3a0eda1dcc51d07710ef628e83bc881b0ff4206440f87fa103a6fac4931be91a3e291868e9b4714846d14e1b82ee386a6ffc4951bfd383e2908e0e9c23122c7084deb8a4a37aa2acc5230ab1155e29185568ab7148c2ad45558a4615522aec5230ab908fe292823e8a77148429d4131880a04c2209c401082508de29282368473149411c423b8a4a08ea11ec525047910562008414882f100420b453f8a4214fa29ec5210a7914e629085388a6f148429b456d8ada002a75bc043008a118275ac67b0a213ace22e817f02fa134c1a5c34b069a0062025c45d08b6012c7094d0d995234dc1438d0c9d630a64170800d069d3abe242841c99e335741438cca97cb2f940d48cf09d5b307406e8c649d572eb461580e919593aa616f806100953a9e06e80e917053a9661980e9176514c628c85309d4736943224ea189be11a4295c5190a553a7e1688da89b4f369c145452d8a3214b26dcc16b1b713a760c084609d370cfc1e783b88c0b19a430245d7879e1512298c5310bad3a6634c8e978af20a22717c5191c5e14aa74ac1d703f13a4e2e385dc9ba7374c25b4e9182a62cba747cdcd0bc9189e313869d0c720f82325c6690c950176011805c9d1b121420d45818cf2160401745b38c1e04742f185b29ce30cbc738802e9d17192434086929d130e0c088461f8c3e166e344859a8cdf1a4433784b69cfb047473e859e8b2b1a2c2ca4a2f80fa02ca50aca1507820f0c1e28a1e942b285451783cd14f928561e783d11429288651083d314d93a1e53b83c714553a161e483cb1425162e5608a97079e29ea046c08d0b153a0e0eb88549d03139c338c6810ce212da2e8c6910ba1188633c86209cff16ac2c6c6890b1939f633c85ae9cf709944724e798c1639de345858a9ceb0a6c1ac4e738c220d6a2bfc02f027216dc2bf4583805e160c3114e718b0219e43064e6f9b4e0a22317c503079e0cfc1dc862f0c86177c352822908861532736c0bd01960df21b7cda909c210ec294436786ce12fc1b74e6b83d2079c16c45e18bc217ac3184e6987ca372e6e586269ccf05bc09b4df18a4237c22a5c51d078a09942a5461b8d02186a303c6430c0d39962f585e09cc70b141c646558cd219522a3c51b0a8e12bc1124e619b9a1a3272fc1431cbb127c0e481be9cb70cfc1e083b69cb318e41f24e578a4a14e426082369bf30ffc6fc4e558a0212142a24e538556106a70ac6411c293946211849e9c9f0b5c17a4e4d8b0600ba725c33f06f9390e1d58e429beb1494136855a8af715ec2a2469b88fe151232ec2531add112e32e844a8d1f141c2aa45758aea1a3a314c325094115ee28e869b0d3e15ec2ba868d0c5237d421d852e9c9314940bd826d09261574263823e9c8f018c18d4e45854a0bd2721c345071d390626084d106d138fe292817b04da124c11b84c70ab938f62f2828c9c771a743134e158a3a0eec1dc84411c2938e628d854a9c6f18ec1f246418a321a6c34f857b0aea1a343148e368aef15dc3204e3787760ee421d84a70a5138d62b08d9c9c6713b41b44347868e0d2400c43918a4a09bc2ae438d872213141c642dd85be0b7400c4e318a3614a4717cded1c5b146c28084850a8d107e1ff841e9c570b5c7024e29880a052a32cc57b0cb2112a713c44b0d1a1a7432c4e258aee18ba711c46d1c430f4428d8e1f0a521a342bd86270d36370270fc3d105a2122c28d84a3094e15146e483b685b71a4431442d985b60b6400c4e1d8a8a37266e486289c37096c23b819a9c33108c20e4e178ca61a8270ac4ad0a89384e20184050031384628183d30a89180633486009c1f11d429e4e0d86420c6a705c49f1c131a3c34886629c0f36943304e0588f2378a701c47f1963146c2a34c2d880213ac2378412975f32c461680e9175d380609781509bff018c0bd826b038537f60bd81c29bf710042398de29bdb37b434d46538d02194a32dc65b089537e6155841e9bef112c31686690cb937d628e83b7094e14b22a2c51b0a8937ce190849c9be313b429b4def8c4e37b634e868c8b8f19a42e345838cbe160a107c12b0281081e10384c1041d023634585ac8117023404584d29bd7078411b4de9898e13441c54de782e605d40a54de5856e0ae417a4de38a4a05dc2304de185ae11826efc089014d3776666849b198116de34585b69bb704ac0a64dd9805e0ab42be85f78d1217da298c57b0d1a14c26ebc52108de13ac29c4dd59baa14c4346857b0bae19b41128447096d375621c843d096e08946e9c6710d02176a6e8c11b07c5373e24a831e9b9b1a742eb4dcb8d3a18e26e4c5750d3d371e15a80189b8b0c8c1f24411880210426e1c59f0cf216426e0c51b09160b442a284ad076d17a6353828d0af315e42f44dbf9b4a18e26dec401054a105a6dac227095236d26ddc69f0bb31a442ec4db983ae08926dbc32307c136d6114843d0a5536ce28d86270c5215ec2ba868d0d3e14a421b85449b63163434486089b5f112c34f865b8d22196a6d6c39b09fe36ae26e82150a2936a628e833d076d369e2f28da58d3a1a6a6d1c4ed0a7d) (q (ReplayFast.packedGroup 6 0x3b1c7298fc71b2a1efc1e187c49f8f3f040e58ec71ca60c9c3df4fc59b9a37762f2828a8aff007c211857e99e316f40a347ff8ffe3f046788cc11996353e6ee83d90592330a678c7ff1f8233361438d4f07ba33c23ffcfc103963b1c7298fc50ffd162601880510b12163402d47ff99960b1c1628ccd19863274287881f07861ffa7e2cfc1050e0b146788fc387b635527e0cec703a634aa705c4651c153efe15c838c9f7b119427182510a553eee228845f03353ee623b84ef0a7d025604a803b0466036a7dbc5970b213ed604a84d2825b04b40a0435f86be02a27d9c08901513ec601d80568b1f39dc2c74faf88e611840c384128a8f36946e685469f5b147c7d5844b0bba1a8c2a34fab895612cc7c6ccb11b7608921a5c34b1f1a0e2c05a8dc69c17382c2944e7187be01dc7384fa980c609ca7d3c6370a253c361e78f0c9f4b0d3c269489389ca139c26c88929f4713fc1cd83c106f53e8627a834706d53e7e21b8cb09f3b147428d8aae9f373a2c2054f99895e08927cbc06b00d2321a7cac03500b93e4e03b806d1781302600e8021003e30227c8c4fd09ae144c341867d0caa15d420d84370a553e3e7c788cf09d229aa7c7c4db09ba225a7c6c34b071d3c062718f009c2f14047168e170ccd3e2e0b581b29f1318dc3504f87824204da7c0cdbf07c93d7e0bb8f811ebd3e160bb823a9f07093c6544f81898208f27bfcded0a5d3df60f4823c9ef7094c12887109ef337b42964f77872e027419d835a8b3b16542ce4f75891a15327b9c09d03f527be7ae89ee93cf0c8c4f34f7189ae14b27a0c46b1e813dbe0eb8243044d0bb616782ec9edb02741ae43a59c9a0e92411c48d10453dae12788909ed313ec2a44f67819a08f21d2c62307493d9631e83e29ec73d8c522839d15113d8e1cd839714c93d860ea823c9ebf11dc12d85389ebb11b42974f5b84a63d327acc4ad08820eda7abc989064625da7aac459047d3d4e27a84d29ea304cc2064f4f889208b27a6c4e10a593d2e27785389e9313f43384f4782e611827a2c33d07713d0e249826d0ab93d0614e840e9e7f07847598dea9da713cc7694f3d8a5237b42a44f3b9d6608f2795c5590ab6131c7954f39888a0eda79bc48d106518be068862e9deb138c77a4f3587320d62799c13f08251906320854882ff05fc11d4f3184aa138c2964f2f8b021642796c45f033d3cae22c82369e53094c2974195832a1182779c33b1de53c9e09f8473082d3c9621d85289e4712542304f218a060e5c2a48dbf07c53c7e0bb82369e3b07842694f0d89f63c3278dc5750a513c6623484df0a513c5e0bb8dea9e2b05f40bf83469e2704ec0cd4f11867a0dba785cf0b07c53c3e066823e9e1b135c783cdb3076e10ec22085291bda15121b7c4e106de36cc1db869f1e0d18361cd83e28bd717ac3064f0b8c7618e42ba8da50a5210dc2a24f099b4a0edc783c4410a893c1600781ea9e0737b42954f01813a09541ae852b0c2a1a5a77fc2151aa93bf631583b69df70d141b24ef9848208da77bc2db076d3bd612a852a8bc7178c0174ef387320dea778c46f09d614da777c6770a223bb630c867a9dd705ec0e34ecd88de3b32517c29d145d3ba62ba867c9dcf136421285129dcb18dc3154179838607140bc814c9dc70dec30d862a9dc305ec11b4edf889a104276ec24104753b6e04580a69db333c46964ed7884a1a462358690945f28bc3404ed586620fda769c13f04113b466f7852a86df0b6c2ba836e9d9f13c42084ecd89d61042722c33105ae11c47224ecb86620b5c18b4ec9859e191a763c4930d1d3b16249855a9d87372c1f14ec188163afe1ac86150c993af623685289d7711c427882a508213abe6f7852c9d1b05ac7464e9b88da36e46f785289d1b09342958e679cc208a272dc6050c59394e248868e9bab11d429b4dc1873a0f826dcc33f1b6b0b3c1db4da985a20eda517c3590c2618aa34ec4db073a1442348c29d08151a2e24885548633115c18c468987321442340c2cf1b5119fe28c8dd48c5f147c317436f8a320dba33cc5191b6919de2828e528ceb0f446e0467387fe3aba336c51f1b7119a60128a2e8ccf0ffc746465f8a363a6a327c01f1ccd191e28e8e5a8453147c114440b87fa102a04fc01d013d106e1ff841a8273007c09c4137803e04da14fc021053d0a8601082a080a3006c028404f8036013a029c01b00a502ce01280b28163009405840a3803a028a02dc02300b5017e011805e8293009c0a44147804e051a050c01d01410abe01482ae856300a415842ad80520ab22a4c51b0a9110761ff841c8c871a4432345878d3a161a30cc69d0c9d17e634e86188017197c00545f38cbe17ca2e0c65f0b8116e632f85b88adf19e42b745f18cf217c22dfc6790b7d167e33c859e8b2f19e42cb45eb8cf217e22eac5eb0ba916a62f585a88c3b190c30e46158c861852301c6430c05169e32185a6889719a422546498cd2199a31bc6810cfd174e34085d28c271a0430945f58d0219222f1c5e30be918962f186248c1f178c30745fb8bc617ea2e4c6370b91170e31b85c28bdf1a2c2f745858d1216122b6c6890ad918ce34486328b7b1a242de44b78cee12da2e6c675096d172e33984b68b0f19b425b41df8b9a077a2c2c5cb03bd00be2c3802e8afb161401745718afa00ba005c5710015) (ReplayFast.packedGroup 6 0xac2817cdc301613f0680d81409cfb141c5af4b17817639f4059459d8172167458b405d8062019c02e4fb9811e02da3a2c03900ad16ce17280e90e8e16cc1e687449f3b12442ad4f87812e036a01ec03d007e1182748c30900b92c26183805c8e770074584424b8e761c34125879886bf02241af4ccd89da14ea5b5c34507252d7e248855c969f090c131866c9677135c2954b3584ba3ee22cec59d01412cce01a805a965313bc275814096032c0407680e115c52c8602b81a096370ddc5854b198082384a57bc06915ed29662138a5880a70b940398052962f01f405848bf8c9218b245ec423140122ee20088bb117e109c45e4a5d94ba3a445944b0f83ee3e1a584ce4d0b320282580cb0f01be2ba2577c45d099e100420284bd033e066c8168aee95fb2bf459d828516652bf6141828716692bbe1058140951310045448fc115052b6e04380a89587108c4af4ab584e21572542cab51189298658c8b1b05022c5a52ec15f02b22c824efc9df01d6038457e49df96020374587408d88ee12f4046853e8e9b01bc03b8aee8e971d34212874a938b06ec0e949c380720192464c1a915f51e2e5a9870f89362cda2d1c40114fe2a1c2168a8487f7118c66643a9880240c2046c78b097a11dc387808d07da14da046cb3f0e1e096c12e8477075237c45af84550986155408a8241209e02345b643a9967e1c3c3c583d704b609742668401097a157c21a83fb06a20da41b29019014e01ec15b8b5b01962c2446485a30c4a0e8c1d483750a1e2daa464c0b306ea0ddc5a743fb96b6100421a811504822d8c046c3fb011a143c4ef8a5d112623244e188c515ae2a8c0eb80d1013a099411380f10b4e177a464cf9d08462a9c46489c515b60cf40eb82650a0219c48174a5d9f3a0fec20089bf158622fc54f8acf03ae0344274833d04ca14046e9822693bf100453289db94ba108c53049d993be276c21289d8a06f02cc30f83a287b30dcc1ec470f8e1e2cfa81ac089015540c68219053161b109c21687928e1f2c74387903f04ba023481b903a956b108c464470f963a097481f808d0e1e0a1c819818f1bbe2c32387c0df206e2bc2046c70f208500ce06f806f0066013c046811c8f171e2c08f8b1c8f174114828903f0f162ad412e90308f1710043c584250f112ad60c7903495672acc558842d15692ace21284271565416600680568e1f08543875057817602ca81bc18f206d414608f9050a0ab2d6c2878b3ea0a3411458e904f16c6414408d905388021e763ce84250f2941462008427085a046c3c9504f880210d2439c21510e50f7e5a983df16b54136115904b88920ef2760c46b053a3b02824c33f0771411e5a48b2708122d8a822c947023e40fc821811b1639410e20090418f2e1e84211879ea07f100421a8b628e1f1004388870f08461c3281ec69f0bb2089a81dcaf101d22c1281cc26511b540de58e9035967e0a1c59b5033963a40c657880e901be2c146ef8b12a05f1a847164a218a822854510502d811240ae01d8e12a0530b441dd502781a23dba812c4eb0a7d408e23f84fb196134962798d24a0430f3c1e2899ea03f26741e489aa8b07160c1d143d987b20c1415685eb065940762268453038507ae09781ea841f083c80dc4730821406604380a687130d2405b4387870e0e242695017810e02da80ac4ed1ba93e8e19f8fa2a027079c0be82369f9f13647e75011867e0efa301c29d0c050dbe19e83d106dd403e12c8f4a9ea70d147a9500d85061452805c33f2009402613e85149e0f140c783467787fe19da803cdef077940162948def1b51400e24883909b83372c6e050018ad6394a7ffc5291dd21442655cc87195609ec64a4ffd85520c8418b4eef89020ffc2138eee9ff718643464ff98d2a192424e45d78a06175a7fbc42d0a2136f62788dbc9feb194432985750d4214ac13a8cb09f873f0c2064ff38a223bb420d4ff189220c5a7f7ccb1088608921aac5d30c6e19c40fd83550a293fb62898feb8c6e199274ac2151d293fa628783588b97112c2e54fe7842a075c337867d0a251936325862c8c07102c17386030c993f9614d82e69fc7389434b852e9fc337bc1dc4fdf9d1e0a227eec47f08ce0cac24e4fdb88423aea7ecc55f1be1333623f84fb085a33346584e4f8662393a7ebcf330d453f5610283669fa711947944fd1898e08f2321c6430cc53e9e7d386a09f9f10b42054fc38c8619f27a8c64b1ea13cfe6d28cb09e67192424f4dd99c0e15126a7c2470a5d34962398f329a43149479f4ccd9c0e1272661c4e10a51330604580a8812702dc048c0930122134a65cc2d7092a3f1a17ec5fb0b250bde17e845105ed16ce03b85b3065932d623984128b37166c05845c98026003c06d431d8bf6168a18cc319063907462be85c903a11ffe6ce8d211cc61ffc6668d4f19811ffe69081cf039a398c16282b9057e1ffc7e18287198632e465a8d25019600a414980211bb13f0e7e18c9c9a4b330c1b98cb88fff34840e587ff078e3f2c3e14d219cc63f3c1ee83db1f96349416281d31a4134960e98d249f9f323c7e581d2801302c400481469f9b12e426283689f97124c138855a9f93113422b82f89f8f11e47a34fc188462a1a731c3d7023d36566ca83c1078e1fea6cac80b07861fe23ffc5070ab21ffc6ca80ff0572398a6cacfc10396))) (q (ReplayFast.packedGroup 6 0x124c0b982710aba13e4283895b09b60ffc21390ad2146050c33e9081215243d238ac55f110e35dc42a88e521fa1f44741907b1fbe091438a4d778abe43ec4b2855f211a124c0b982710aba141c878896109b635dc4ad90a112a611f472e890d04f6018c86e90ed11f135de21a8953085a24bc8508399121a35dc03183e921ef0aec18c4e5d88fa10b42318ee7215a1a0c0a186491cb942362af908d0e5a034449e4fdf82d6072c7ef8224a11b157c87b896121fa136c87487d102d608a42ee85df0b8e389482d8059127a0cf484683bd11f20b4487c890c82eb078c0ba50fd84c61f4287bc55f048a1cb2846c33d090605ac28f846721ae423425584b321ed43ee2af88e4a1f3124486e50f78a3e18ac31886711cca111c116435589b60d5287aca2914ea3bbc5524dbd818a36f2873c33d05a20ef2846c2cf21cd05d60ba908ca1bb0b5c86e50f386360b2c22550f19e4e0b0c69250ef88ce118c4fe50ed853a1932875c48f1d3e0c240d950e79bee435a865cc21174e03a46514887910e432c13790e685c303bc6514297852e0b82874c96103961f42873c55f21c6215469d50e582ee078412b823ca1c7095c78b50e185a20efa314c4810c51437e213849e90ab21544b250dd86620c6a86dc4c70ab92b2656c8ac9084a2b4286cc42d15a90bce17782f308c1432e8658562881f139414e840f21af0cf48684c6198c22e7406f8c94a1ab037c5cf50d383d202ac60950cb84b6432c277817703c208f41a88fb30415434616783bca197096c72f90cb1a61433e12d817708ee08f4260853ea19b00f402b4b7781d603b45bb50cb8e5e093c42b41a1964200ec0d0464d88c610b47e78643093d103e326840ea1930b5c72350c7889a115c17a50c588ea393a205c4e508c610b419e829d059e102c32683bc88a7114c11e50c38906127a860c67d0ba207ea7f2cfe50821425e1359096a17f13fc1cc8514a17b322460880dd18bd42ee6318c9701ba306285ccc1918c6038c5cf4e5fa15e259a443c261110e397c85c855f1e2e38fc85d50b99cbe221c1308177047608dc78b80d912d2130423b906b025a2c8272fc88704b642e412b817704c242ec2498f4309f225844b284db12a6118c21690a30d061954324895b08fa397c70c50bb92b625944b084fd084e11f426d90a30d0619244a987d108c6394285cc25b0ac5351e30c8660988f354c62383791a8d42de2138ac69a87354460c83571a85221e44390b584b64092859c33d077942c615b82bd082142be10a8856869f0274608429985320d3a852caaf147e0f34548488784c242940bb8f17046e08ec26380cd0ac6400c71f895b110e2582856c4fd08fa109c20e8eed0a2542ae16c82f8a14b05dc12b856304c2429c4ad896107fe11f44b284db084e13f485186830cfa192416d893d067a42a40ea823f0fa203340e590a4a153147419e866ea147144c42ac21510a9221e23e888710aa259449e84e9042a109c27e833d05a2428a853c17708e6124c7a184b9147a06fc6ed8412947b11cc0c5841388260b0c20b4887910e28a44008a3d09d20cf40e58215084e13f428986830cfa192416d90a5893e10ec1de50a3877a3b9428950a192c225944ad892f1ddf136c777509f80c6043a84ecd2318220d5c68c4e47892a391a84dc17b04d608fa77bc5d7067e0f3c77b869e9ea31964330419b885a13642318fd7204607243518f5103353c4e0ba8f12a13323541328920a12f05ec6f5509583963f5a849c42d2041424627d891ca11f11a426f840ca043120c810508d827604c2845cfd709f60a042168fa79f4e408a7ebc47f08c6408c2168fd6a113265c3b580d1149d41e6346844320f139460e58e508bd312340e585e91c71417628d848d02d609a422585dd0c5a08b425a83bc9fdb3fb424f4e5788ee05dc72b4f039e0632c252cc42d14b115fe214857e9e77149479d4daf8a3636ba577c44f15dd3ebe2008fae9ce303247384f2187923c82759c5251d654086232905c962f020c58b501fa042407a7d5c43f1f5528be2728a2e961301b45844e9180da3a42587c153161d3b9e27e8ee69f4302947d050878a0e3d0a7e7c4631f9d19de24386769ebf096c7af4f9780da3e5a7c9c0791f2519ce28086728cd302e433446678a02199a842c02317d93c9e2798f26a10711d46d15081892a018c0e34daf87fe36bc716507b8486072c83d4e9984a2072c74c8fbca0ff03a46094e9589ba3a5283ec5410ad141ee1318fdf169d41e66e68224a0ef03441dd4f4b84ba3d2a83ac3d1077541ce21d83baa0e337242a6506f8caa1072836c437087a3e322b8c0790ae141ae23a853e80bf009405f8580800f001c02f506988a20c6a6d8c06700620c241ee8e911b620cb218fc45908be0c7a023c049008e1182833c04905c104ae095814aa0cb11b416782e69e3b149478e5063892609c42ab506184a208547508ee91dcd07960f181e505b9417e16682e6a0bb072c24f502f85720e2a0e2cf95010640ba0dec1c508b206f282dc4830365414e24884930ff941461ff847d0cb14096237902488a7114c29f504588f20bd27dac6950c96103a777c50507323bba2cec07d0b3936f67268623074d025e04b8fb488e311c46de4187830e1182821c121028d2c2601a8b0885e30bc402b503b9c9a16c408e4fa1801a004c7d05031863a) (q (ReplayFast.packedGroup 6 0x40841468289004601a47ca843304323cba028c05112be014407a88e0836722ac5388215217d03d6028871504de03d208bc2a9083d03d687184e11ef614b4349868d0ba618dc71d808121c605dc85f885112721ca4495809d1cfa07ec48481d51e1e439a040c21510a1014638a808100a2238a078d1111a21014608b826f07b21a5434686970c9238ec2d381b312760f5c2f7825108ca1cac04e8051019a0762028c33d21ae0ef487380f101ea110416a8287023201442508e79065906ce1ec868d1c761a5c2d386950c92171c49d81770bde094419e9021090611940e584a1084206cc066823f0e56256426084c71e0239441c8829b1dbe25420d9c33d21ae0ef41dc84490e56027407880f504fa36c40d94117822e24ea0ecce490f9d045e13785ef04a2438c27084650a521a4c2e9833d06a2256408b87cf1c7e392439590a7206a02747808951086a07f42048c1a822f11f436d82510d3215e434985d30d2a192423284e10396408414884a100ee1cac04e811703fa07ec0ec857e8bdf438c42945ed84de438a040c715010217bc46c82150bd9107623e842709fa10722f6c5f10d2a17b22f8c6490be2438c42545f184da1f14425909303c2095c76989348bdf020438a84e10bda1a4c31b8633126d17b62328b3b04a61c82285c4730829142678d867c87b31194661429f9cfe04720efc27b050e32b2040c9f70bda02020d8c01d00420d72040c71509c2119429486930c6e0cf434686950caa19241eb80811376237a040c4e108ca14a43468e3b067a0ef41dc84490596110422282d305a2142419e82e309c21194294868d1c760ef42248441088a0b4c168808107720f6416586930c6e1a5432485f10d121822040c21509c2119429486930c261a5432485c70d1a146484990210396143c28584a106b20d6c2c3829f010217bc2f981df0c1604a4196806d0361142627082e307b2119429486930c6e1a5432490bf0a1217c4304ce0b093a073c30445f1885a1f7a284c4e108ca14a43498637217e0f6430986950c92171c3468519212640840e5843309420f5457f86350b0e17c4284829f06b12bfe30483d500da18d40d885bf025205222f6c71509c21194294868d0d2618dc34a86490caa0cf42f680cd21ca26ec88c80cd067a392457f87cb019a05dc27084650a521a642bc86930c261a54324902103961424702835b01ba1c9a57fc0cd1c9243940bb84e108ca14a434c85790d2618dc346833d0a320d44289842d16621bdc74c81d503d2161c05587a9013a2bfa74cc26f047d2cc687281770a32072c74c8261047e08ec26081d50b0e253451e8b309d33072c1448e991dbb094c37e4e05851e0a441308edc937714641ff847d084e13f420e86332042161c0948215042e02140a385c103bd17b64fb847905c61c5427084650a521a3471d86930c261a54324833d07ae0ef41dc82cb0882111416982d10bda0f644dd90210396143c250835906420a6c17a49bba0a61f2c8788de287b3119429486930c6e1a543248655084e13f420d8e0b093a14440e783d88bdb0b8c27084650a521a642bc86930c6e184c34a86490d1a146485f8633137613e47a187cb212640842848359053e44342f649bb8c6642fc0bb82e30a26161c21681d50fbe072c25089bb00ee18224ddc28f0522098477c4633884e13f42894609865a0f5431986088fbf414c2918e050fbe3f1c20089ba9c0b414c86a8e0521e3130c7a150d5a0a637ec41549f78e2a27dc878911702ee033427084650a521a642bc86930ba61a543248e4921aa1bdc3d48253042a02740fd826f03aa08fa86ad0210396109c393825321aa446610a884ea1ab33f46988291031e4352878c0cd09c2119429486950c96439446890fb21e223724fbc4e108ca14a43468e3b21ae27dc1a887191086085404e90a293ef138423285290d1a38ec86b88d104ae38fc4fb511789c2119429486930c6e446488b511b884e408288cc4931082085485f88d70a0e2ad288bc4e108ca14a434a86490f764084748c42711bd27de4fb80cd21ca1eec06690e509c2119429486950c92424c8108421084e34944dd49f789c21194294868d1c76435c34a90f10f7a192484990210bcf109c4fb45c581a20914131816b0906443c88285df0b8a179c3318e25035e3e2c144828d077a0ee40ab8069022e10ec16a84a11e5e3a426bbc3ff1aed221e13e80f08117022c05545738b8615ca38ac715110e259a82fc32520bd125e14e84e507fa0b3c233864b0c02112c348849705cd4456068910ea2270374145511184fa3222887c26302d608a287fc21521fd443631983d4a2170914131816b22113a560998e94a213034487a85e10451441e24386588d13136c344510585b61764881c3bd089208a285fc4db217d3cd619d8f34a2031204854504da09a173a87fc1d71ee543ee14e8fcea1f300ec06d50f581a2435a826ce3b1b9a4132653c281050e329a344c4ff0d1143b625781fa962f01dc58b50dd812e036a857c463085a1272854c3250939190e240842d08c60a741928fcf0c861272850c06321b9221e38a8351110e428485788570e5e027449f80d12147318c81a8c18a1431c5459a8562910f1c5444388e6a11b40d4741cadb02193976071835c8e2b157c38a89649aef141433847158abe2584443855f1aee239442a8e830e2a) (ReplayFast.packedGroup 6 0x185c30a85d50d0a1bfa0d9c703023615ac26d826d07ce22ac10a824f1d7e26bc67e90ff036620721f3c84b073a136c10a809d049e0f9c25684b521821452136c56b04da214410a824f10a63afc470426d873a046c37d833d0ad6023429183e70da232e46d8826d10fa216c1e0863d81a23a321f3c11b073a136c10a809d049e0d6c30b86130c2a15e431e86850cd60f9a368c11b1e5e0e7408d86fb0ad6023423a85230da21c1c3ef884502ee12446f046d18da21ea2381c7210e5215ac04685231b8227dc2498cb91cea1c0c16582151b621d643238ee5217d09b629184931cea096c13649f79b8215ac37e8cad0e2e096c4fb4cad842a41ec37b49f78e2e05dc1378237098e400c38d47119d3200d42b587110efa229c53682151df11c4674c80351dbe1c42429c24501a20cf426d81d7209a43fa420c4db067a091442685c521fe32e42e789031c7604fa388ce99006a15ac391871111b62ad41a88177109a027412790d3182640d411e426d9cd609b2388c25b11b51bee1e18ec3145d1b46122826303960cb471e466b8522126c28b462784e22d7a2e2c6d10da61f1c0e585c48bff15442a9846f808e4372205c26f1e2d020601a856b1d32102c040866b0c4e11bc08d8711023609141ce84db06560f9c31e85d321fe212a237c39d0a461d1c384832b0d06119c10a907b04861dfc37d84eb08de124c4298e750bfe0b2c4fb82e70cfa0a6c2e88e95082d19ae4558781042a046c38346278cd6189a388cf2f10dd19ae08d866a8dff43b428a466b9e5e212a313c7370e8e1a0c85a877e8103189c040866b0c4e15ac420874e8cd7189c1ce83510cd6020608d80810e0d19ae38882151e36355c1ee87068c4f1bfc656839d09b60cac16784670c4e19ac1e08dcb0e3e36c437b46ff8dfe32b638c811b19593cbe10a8706995b1c1c10a88428e0f047c64b46ff9b820cf41ce84db06560b3c233862707821bfc08d83e70c7e18f431d86010c260b6c175835b01c6435a37fc3511e361bfc3838cad0e053c6e10a8d511a960ecc19b8cad0e2d102e2058f0f9dbe29b626d877d1526229c122821520f643fc40c85d50d0e42fc6d88a6c9dbf2ad4391835101a2428c04e884c881725142b5840b0e9221c44b982151dbd102e205856a9e03096c78f440b956a102c3be88a71df326ac76fc24f1d7f096c698440b91b611dc55a825b02ee14fc75f84c11ece102a75fd0251a6222cc127878890832104394910b0f993a6601a8e7e9d1b3b0c7a24e7f966a15aa6e5c11b065643d46e583e6836717546d886870365370619383c31b8228ba73ccfeb1cb909b61368ee09ceb11dc0468f469cbb072c8614cfd84c6090c10a8fc5169d21061ce8cfd108213ac23789091b62018c49583c12162189c702c321063121061ce894f108236c41e0892a9b63141c4dd4cf18c9218fa335caff1fd619aa57fc1cb19e11a0e1ce84db21f610b457f864b095a1a0c288466b8a3e098c0b581cb09061284331866b0bb2196c2bb84ab0b4240341f34d77842a41ea67ec3230786189e313868099e3120c25049f789b6214c28b85ff13ed32b61378e7c9663141c1c54aff89b60a7475f90fa956b08544264a2f87863a7a4fbc4211fc926ee2498ab490a7136c30986370a2e145421084ad1cea1042420c33d145d1f7e10a88408e2b0ffc24382d10895182e348829d1fd118261ff8f4887b30e6434483d906b117ce0e4819e8be31a3471d90d7067a1a4c30986950c02397417645ef9b9a16822e0c33107e5168622384b3044915fe0788cfc8a1f038c5c543d988420a6c208435386624322110c17b04d608ea0dac1e1213500d638a8527006a158a028c027004606d201ac71500a200d41a9895f04c6091c27085190a5a1a4c3468e3b12720cf43e6895709260ffc27e86710442435c87388f5214224221a9c93909c2091c296868d065a1ca2094c48f089500d638a8051048e00d4094826309c21194295868d0d26098471d84e10a321f3c4ac84930aba141c496833b1aee088449d90e721ae242c85088f683b30c1420d41499f2a031c797412989c2091c232852b0d1a1cac196893a806b1c540288129006904fe06890e68253138423282470a561a5432486930c6e0354131826109c2091c232852b0d2618dc2e986130f961c9c24990ff0aba213c25c84c70a0e24a419d83990d120d6c2168099041a04fc4a640d588fa035207ac51106a63f3a01ac71500a2138412384650a561a4c31b868d01ea00d40a4832d0f8a124c2ae850703b100d6270824708ca14ac34a86490caa1a4c35586a9006a1c9c390833d025103d613884e1048e1194295868d01ea05243e2832d9b9a38ec19e82d581a2440a0a4c4e1048e119429586990af21a346e686930c261a543248e8d02d6072c8108225051a0a2428784b501ba0d6a07ac0350ded0356213863304f6127a01ac4e1048e1194295868d1b9a1a5432485c701ea091c0b581cb0906443c7c59021035e089401a8433084e076c0ee80d5029217042d2419d88be067210cc1470b821682094c63708ca14641ff847d084e13f4319841d0ce2382c24e8217043204a4678857083fb11f486f41d9926e248c213868881eb138412384650a561a4c309833d03621a3471d8dcd0d3215e434a86490b8e03d4240816b039643ac25040f5848e072c241910f1f16)))) (q (q (ReplayFast.packedGroup 6 0x403605f90369fef0ca41864f4f9e9e0efa312c51f091a05ac22545bb8c4a16ea7f7c4d91fed3d9e31b8e989dbf148476f436d85820db274acf6707a23a527f4c2df06353f9614d836c9e9711dc7a54fc587360f827d6c2a90ccd110673286a70bbe389419f83cf0a9a11041df4fab868a0eac1c6838f09720adc1b54f9f884e19da7c6c0d121a13dee1ce80809b6f0f2c6db4f798916220a7b3c48b07a215327a4c48b07a615325facc27180e03840768bf51f622e027a3c3f5058a0fda79fc49f0ae212721ecc4db07b1087e2ba8711043e14b207ac63709b60ff407a4f25a0da3c0a21cc33d08713b7e24a8e7481eb03d433848b39bda3c6221fc09d049207ea21cc8b3087210fc76f85289e3711942944f0f813a30ca2fbc5f70559123e0b5848e837f376c0df4ef9a09608b207ac4db085a03d276bc4db1dad22ce28c866f0ce21a7c34988b29dcb109c20d4eb989f61a6a739c48d1ccf197c6e485d69a4313bc12c8d209c3b11fc2eb4dd3808e036a67ec51d0a8a1a8477c869e96cb10d45b643d986760f6232cc4ff0cb12d06134848d02d63e3232cc4db06760e642c38e7283df10340f785128b9b01640e3448f891e0b3432c412985a204a2222c33d013a136c0eb80d1049217341de8449088a374c1154ab180c6044245ac459033d22ce7cf852890a736946e68fee8f6f121420f471185b615d479290b28e171a5c79847039cce14b237fc42d156117360eb84db0c5618c471286130ba639941ad81fb0456143422385cc8d03093429645cb88c6112a1f3c50709a507fe0ff84d2836715ac2ac4081810215040d985690dfd0b5613387c683bb099c77341b3836602042a081dd04b213bc34041b3810215040ee85650366095c37f41b385aa1c0c04085410aca2d9427d81dd09b606cc0bb85cb1d7a2d020d9c2d50e0606cc04085410aca2d9427d81dd09b605dc87190e50b9609840668ebd07ce1a7c658848d212e209a16ac0810a8215940ee8a9705aa33f453688a685ab094c3be40819296020416a870a8c2b436c11f42d584ae0772040c615010222e410a82d51a610206040870303ba1c446eb8933059e05dc23b8f5f019a435c316864b0c023ae44a04615810213bc30a86818ad214ea30ac08109de1852040c0810d021c2e55a87111ab51a062b28ac1117209446b645cb867a1474349868d0ce238ec0ea8f6721ad020604081dd0b8b098487140818e06077426d893301022b0423685290d1a439471d80cd21ad02060ee81b3010209bc6bf456d9c3a1a020eec8db0b8a13ec132835510a63c6c0ee82410b96229c19e856d0e15172e0ee825d10a515b60689109220a110c77241dd8b8a214c78d835504ca13ec26d81dd067a0b3c2b68dd708ee14e427788b307fa11ac2e587b702e6066c45a45cb8a3605ac246905d1f5a087c2e5456da0fa17120eec3551e1e229a0edc1dd03b615b42da81369e370d540d9887104ba06cc1aa88711e1f13bc83e853a90a7171413284db0e0624cc4298241129211b4717894290a7136c0d984fb0a8215941328b650a3635b4123885320462aea429c33d0d421a7c338821f07cd1c0e0d988ee8b8b17143818a9913723c3c12e88529e1f15a423b853909de22e410a82431a6d1c0e46d87031e1d1fb66bb87ec8e071c0c12e85c48e07171478d88db09de1c443818d6c9e37171430ac7110a7517160d984db0c2a09042e289f5153226e4560852d0d1a38ec87a87908b8b171446d46158c2a3c6a79cc253048a26da797cc371b320d5c6c24f1b8ad635b20d9cf1b0366213445bc24f0e450b56127879083670b54797825b1e362ad40d985691a6d1bee37d88b7049e1e3a797cf1b156a06cc2b28d5a9d3f0f4474f4f1b85aa06cc79784751e353cbe39182d5036615946e589489e3715a48074ef98ce20b6c79c42d591b63c6c77c82d5128912de28d84b69df3236c0d9856516ce2da427d82651df209cc65c893312920dbc4814f1b8366252a335c51f0bb219aa78bc3cf1e213be62b28d7e9dcf12346584ee58d3e32c20e2c06b03891ce623f84651e051c2e39c83550e153b7e79f868c9d87094c29642d584ca0d54811869f05b6176476188a7067a1c2c38182d49d8706cc2b48ebf88ea3d2a74acdc91b510d5613284fb0a3608540eb82431d2a0d5474cc5db1d3112de74a84b70ce2399474cc6a11fdd3a562238faa8ce710947738eed0ce51f7613387dc90a722e442987909d1b0444086804100c939ae246826704a63de46584e3d9992356c1438d2a9bc3098c4144cad87fe0b448834841884e086e0e58e0a836715040d9821b195a21045a08723156a236c12d8d37049e21325a0c8b714db08546ad4841995a15040d985231bc229b455a8b4110821c8a6f0c8b51526214c3c64cad843615040d985c5129211d480788da8a4f332461b80e9176d086e6f08cad0a4e15040d9821b0e06097c6b64de18a8206cc2e288db0e46372e1298cfd84ae35b22e2c541036625143918933067a3f2c2e24cad956a15040d984db128a119429486930c6e42fc46d892513ef141c42dc26f0ab11c0e12182450e151bfe55a8d5a8df7094c128870a8da305dc11f426d86760e64136466b8b4219ba30bc507072118564a4824711b50f9e19e82db0aea435c1de8f2513e506ce01a80811d3206cc388426d89b6085404e824f06b6) (q (ReplayFast.packedGroup 6 0xdbc56c846909ea135471882471c5e2462718c36f15b211a426a8e211c62237a710c26b21c5330e53484f519853686122910e9987244c1e888fc94d3048c6d0836f14d222cc75c4a6994d213d448d4ab7886205748474a69824636841b7846909f613547108549156e020466186930c6e29a255bc12309f636847108545091a122c7888ab712020d4c3e24e2186de22cc6d0c4ef12b62b6409184fb06de13bc26a84bf0972109472a86a30d42195431b86670a221a241548395071624ba6c3c12309de0dbc84a896095b313bc27a891e958f38ec7844abf9b9241c255ccea31dad2ade55b84ef09ea247c0918ab709f613bc47c893d0ada12144ad4ab7956e048c27d84d506de11a42e28f3c956f0dbc0918ab708d213ec27a84d515723c4446c4ab789f6091c55b4ab989f6150484c8f3c956f3a843468da504ca1522553c4fb1d723e247f74a95848e1cd2534c4fb073a40247854a658d263c6252dc4691985281671688de930f38e42a484431f31245e22f8315038d1e860e481c28d3705ac094435d867a0a741ae4625897e12e41c94123824624ea2fbc4351b41048e4af85f7024618941e289468c4b18942fb898706de13d478c868d1b4a424434d46258bee261c78884bb8a022562091c5f709de13d448b812314d22b6423f8625151e140c1e785d70ada1a8c505864915aa0dbc23184ef097a12ec7288cb9107d18961b784ef02462b6423185f709ea29a42a08563122e18943d08a0b15aa14041a9883f1cba381c0ee47a1867a0dbc27984d5097e12e414e8ec1072a0e2c21a82b71b0d18962118ad4824717dc1eb836f03da135423486251e3228dc52d87a1024623da3d0ca05053a17c43d04a5b922e17dc25e84bb14b6099c65c87ce94b70dbc23484d51c62256251bc5031e2d189627a891c895f09a43128cb11c7212bc1da8ef8922f17dc1b78917130f13bc4b2491788d2388448545bb88fe38e2217c5570d1504de88c8ebc82471a4c30986950c960cf428c829d092e3d04348835d06b2048c21780c5026e16ec1d348258d223a2c29545f792ce13d42fb8825006a2472420c51907fa04a434a8f18904b0dbc27784b920c6216c2aa847b12be259441287ce83b3076424e482592b2118c72886630aea3a8412388e28bef0dbc27784f509aa12e42b585f70d16209451b8a6515b22ae41e1833d08d24012412c4b920c60dbc27784d50ffe2afc41284830396382c2118ab68bef15ac55387ff15290dbe279836f12a114266f78ec286df13d4279836f122d10e6277856a85a7435c6f790d2828b122427e83ff067a1464232842722523ffc2948e0b0a12009c0a2839f0d2a1a4c0d286550c9204a4225861308360b4c0d885f71e7d087e27e84391c5a087c34f468188b215722abc0350ad50dbe1b784f314b6253424484d51082253a1b7c4f30f921a041b784f312aa0dbc56380810972124c01a85568d0313cc1b7827112a90dbe876836f04c2296c27984d504d61c944c388df0d0209343468da5065a44aa4c3d1211c590dbe8768a5b158e020427984d509820dbc4c3912d135a3b84120852d0d1a3694895512d94b613cc4c3912b0d3e15d4340877ea25738b454d498789f6296c27984d50872261c10f869f1c5a25324c3c4fb14b63c441e884f309aa13048958e2d1c621a7c2368711019a426c4ba8353130d44ae279894c86df13ec52d84f322560dbc49a512ba25613cc482512ba1da2b1c04084f32256438c13289aca257296c27984d5098244ac0bd8ee1047e0904066852d0d1a38ec86b835311e144ae279826511b943b627987c8958f44ac56384fd09e6255452d90ed09e624d2563ca5b09e62b1c27d90ed153544ae27984ef09721f241eb827103653ffe27e8465084e3ffa894c465083a3fec29447b78552050c3db512783ba36ec887507189160f442a24a5f879e41c432f4a5b89de13cc4a94a5994b629942128a5e93b729644ed51258d2a192481051238a8200d2566c42708462b32785c4e1073a13ec78551219bda3b0a88fc1cb0c5144761658fc6a233382457f5117859e3bda889c21509ba144a702c3e105523812888c39b1b5544361e485030d35442613385e8a20f0cfc1e690049d370f3474d50ff8aea3c62878c2d109163bda877c4fb0a8943b61e28f10a1d715d42974f7385660c622dfc34d01b5167e2af8dd48a13136c23285090d1100262cf85bf00111a1e018805a8bab096c6d145a58baa1a1c85f40d3849e3dca005c00b0b4a034a791c17b1e4540a619f83cd1b513f5606883c3205111c623882a51fa9437e88981fa800340340008582a1bb01f439d50db859e112a738ce7105152d962008b64995b1474656468189c21a02170c0e905c1425613390949e93140c7a44f4189ca3d023dbc5010f6d43562838558a1a7138475e4e758a4239d2348c4e50d21432623290ee9caf096c72b50c387da047a2d9c3dd0b65368e23b8da29d4b109456546719d4a3312223c62b0c6219c473284470455430619e833b14ed1a7678c84250d39373e0318dce9fd710b47f78feb215f1204193849c8d3b3ba434e50a78536108476650a39c7628ba850c16b044918a62338628a0fb120419390aea0f715a46eb505d848607e27a7c5d905b63d3a829c4f1203541362588db4a0970c9c25050378656119c250500f864e281a6e2c3cb1b89) (ReplayFast.packedGroup 6 0x7cc0fa8cd69acf0d141d58e329ac7135c7354cc38102251a656c3571ae12fae6648d9307ba36725d2cd2b1afe09fc6644ad9889a41a228acf7b0a292b461a28e3295730cfc7864ab788da135c2138ff91d7929a66c78beb060e3622532c3310631296e26b8ffe934f395446f4987891643ba48bc2bb058a0c5a13bc4d708ca11fc27d8917130e09d413b8fec930f245c26b846508fe13ec8118fa70d460a04799491788ca135c48b8b3a8bd3093c08d85e892f70954305495d9d9226bc88689b2916722cc1e483cf152522ce53c83c514e1210623c8e4e904b3b7c13945fb88ee14fa2e6c1430b9900be6b18c2106ae359a003c02f0b0217ec2c88007055d1106281844081a713a406948178aea3cc2400c2d12052396c18847e581d22e92116c3cf067e11047a7822d0d3e110c2a646df8d1a38ec86846d7867e36a234ec33f21c11a2e2e98e988b0b14142c2467f8676140c25b45cb87fa172a339c0731b7917be28f852b0d2a1a342f7869a8a630ff42348e271d4112ce298822a895712c425284ab096619fa322cdcf0f6e4202305c4650a55079e71286a50c623994132898682fb079c0be823e8417021410545f7892217da304c569202917de2b5855a8b0b121c6fc44f3867e0f3c78344ef85a241d2055c0ab206a3df2247c46d1de910be2b4853c881b095c0f08ed286df12d425684a7048e09948368f2520f214aa111c10d0082044210dca151d0d06c673090a08247093419640f586f6392c157831d016102161b78123081a03d4042860b0435021625c84ef024606c4042840d0446020421780f506de13cc01a8961085a17dc49e847b879a243221cc3c1078e28a2111c3d7024603d427f840d073202141b784ef09aa12e42b5868b20c6088c231842d1fd63fbc73c880084472b442478a38843713fc1cc86891fde10944ab40f586de048c2068223043618240408a5b0d2a192407a909312ad0e7e13781b28437021410d8223081a06c4091836f09de135425c839f0b0a18242348557076a394c23d8439085a382a304c585043602141cf8223081a06c4091836f09de2584231842d0906127c2ab86631ca6239448682db127a04fc3964585844613bc2c281cb12c116161cf821b010a088c20681b106de13bc23485570396394c21cc8e11212161449c421b92560dbc09187e50446120c10d42238872088c49580851d8e1f3221cc40d036200d421c42238446103404281b109de155c4978ec70fa1088e042840d044613bc0d8855712463b1c3e24223881a06c4277855706de103478c868d1c761a4c19e85190246118c04284d509721a2c4dd885b0f7e1f2c3dd90e7195a088c304458582d6210227ac56b0ffd10361cf84f511aa2b64042812306de13d425c89bb08d2091c59d840d1235150e25a83be891f13fc15584870c89103621686950c9240843e0439f8bda021210dc42d09aa086a042c08509ea06c44904145890219ca092c51f091d03d627e869c810b06c44b186d706de182c1b786d714ca0dbc36b8f1909aa0dbc2a186d708d217d420681231f9e008428c81b10d2a1a3471d882501ea144c0928ab7102e0dbc09186d7116611a428c854303620ff40f684d50dbe23ec49f8085121e0d4c4ae81450fa50216288839f0c92120416890e71e7e112c04282230b09209627e895c902f1b5c0d8812309aa3dec7ff895c8daf13bc0d889688c1743fc33e454382460dbc21681b112c512be27f8ef2886300d434543b5806a1552169cab91c59087e6f98e46836306c46c383b483630ed41b782d30a8629a41e88f190d1a06c41238265065a1c6a0d8c1230a860dbc25784d514d20f1404083d106a6099419e8f190d26184c0d886990af21a346d286950c02192c2349023043e1b5c4798247053a2094832860b06b210c473844af86de0ff42348543067a3c6434a868d1c7636946e684af09aa1f2c12382651c5d12be24684ae8ccf091c1328f02876b29a42778817079e0ed44974645884a3fca1dac1230a8629a440b83c501020f4419e82d309f60dbc27784d5121a191447c83530fa212340b5826912c2256c6588463211636bc34f83b5220919162778543067a19144ad42d38cce0b4c40bc4ef1279199e33382d309de256a3f2c4ef125d199e33382d30fca29a41e784ef12f6388440b497b94d20f442a1833d09de243432281230a8629a41e2808109de23e41a987d08c8b0dbc09184250a86135425f84b90c891f96091854314d20f1404083cf07a20cf41b784ef09aa12fc25c87e5131a269c1a9897b11be1094322ced71d8219141ca86191f5a0e2a405c80b07a61fea169c1230cce150c534836f09aa13046618d87078a0f440408e311d16426c06682d311ea0d4c4844ea391fe0d4c4754e8b82460dbc26a8cc30f9938c6091836f09aa330c4704d8789aa0dbc0918939198711a42168f19122f11fc27d86950d261a3432486371b4a127c289827b204522ce87d8e8b21a5199e09184fb06de199c6c34673885a42a22a1c12309f60dbc27a8ad90a8619cc12986670df119ce2a1836f15b2048c27d84f51d421a346d281dd0f81199e45981dc8a872b640918a6906de13d426a8cc31c62150c130846909f6199c190891b085a127433286630c6e15d428982751d41199e24a806308d213ec72383190552245c0a18919084a199c7fa86729c63))) (q (q (ReplayFast.packedGroup 6 0x3da44af4227896a089a53fc55f1fb211342aa49e58842279475d8a7e8ae7098c2b942fb81a20bea581c2cf200e3af22f7c0d1060515ce12385ee8957098c12381488607091c8878e650bbe1a64253852c80bb370c02e41af851a3a3c3364153804e15cc0a94149895605ac28c84650906072c29786950d1a1a642e38649089637342bc905b035e2bfc72e910f051a0a24036830302b2052257dc51d21b52bd62368af4826f0c9409b4af784c63f7a57ac01b00420bb2579c4b504552bb62978def20512bae73286990a5d297e2468a5e95d32e6468e82e51a312b9e2668fe5010d0f9e29183e68bd3099c2f44ae58782402a1cfc507073d04de236813683b7007c0ed4801879a2002298c5190a6108b6281822c828b118c0a2421b87ae086a1dac54107692b8e040891494bf140c52f469b8a3a1a6a553c463154d2b862928f2292f7138c4bd4adf89b63cd21aec4e506b91c4626b9128887f13a421f446b89c21c42207c46b081d054e0a9904295bb021478e4209810a082227bc08509ed16ce06085b283b7075c0ed4aa788fa3942381c4811fed125e0eb905c887f075c21f44458a3a1112094c51d0251077e28e849681e3077c078434989f63e9a1a3c46720bd0bee126870280ab0a941a4834705b2015417d4a8989d23dda542c241221129765c58cbb05ca32ca106c085041916260e981a30b11295e231846512a50a8614982a093bf018c24a826b1dd5270e1e98aa6930b06ac0d48cee91932f445e581a717c5230e1958ec9078238ec31c8fc48e9b309c0748baa802b004400a80da816702fc059474b86560c944c245df8bbe39947128699077a1cee21d852e8e1f0a145ea81a919d11a1e5e18c7f03523212311cd75175a0b946b8460389c23b4485945b9a1d6198a2dad1251f7916c60fa8c768b570cfc1de41f788ee14da09cc1391a6a07dc60d459b88c6099c2468e511c0e38b20f8c1d7168104e60f881388b330cac6c9458f9cde38e22c6c47f093d145e0128e308a1f3694201445d9b6e36fc4c34409842a3272201c3cb130d0f7e1fe8e80875339a476443a3823639a4814437988ca14ba18ecc010a1e316a17cc063063e4202158c2cb1dbd00c601880670b1e1a1a156cee90a2d0a9e06b81e9213508760568085198106de290852504bd04e60fa8c24824311ac301402d846e036a015c08700de01a4153802b0e9a2b7416381b715ea2b9c15c8aed052610640168ae102422b8c041813905620c7482b413985722bb41bc8af28243021c15c8aed05262db456f8af306f240c4334402d80de00ac0348add163201bc01582a700d22b740db8ae70e9a0b1c57a82b915da10640438401005a062c5728409129900b6571845d099e2ba411e81b715ce0b1c57a810915d6087446f841905722bb2015c2a700ee0ab452b818f036e2d0c595802b005a0634592902d161e2c0a016c077055a0a9c043818d164a00b42048b5714ae063c5a1845d099e2c4411e80e1024237cc5a3412183760af44e1402b80ee0ab4153818d164a295c01c8e1300f6063c01585b50b721664090859b160d048609c8b42805b01dc153818d055a2c9452b81b7165600e4709807b031e2d0c015802d0b6a16e42cc8121160e04e67138df913be2c0c0fb809e824300ac2cd402d824200b409c42ad80d22be415c82c7054e06dc1568b2d16c610645a642ad854e0634043829b208e10044a6421985260ab2058c21901610a9e03a8b36810f2d2416080868297037403f873a810f021c15f8b48810f2d6c4618b5316921004201844f010e116c17c82b7054e0d441ef80c902960e8c31183a900ee2bc400d8b4d005239340b28b3e87532d241618b6282972d2415b814a853f1d2c3a8414b969a0dcc5b0408791862d2415f808700ee2d4a043c5b116c60ea45a480870b620afc4618b6316a62c14075870e810f40b45a482bf0b62230c1ef8405080616ac5428a5d0752021c58a801900722bec14f858d0346063459c814b11912a164618b49057e16c458980e116a62d8c387cb45031e1c3a52ec3a911862d2415b8a848b630b0c5a445ab8192031c59e458d8046230c5a4829f023a068c2d585b10b1a0adc52e8e4d003e2c945848b2294bb38a452e429f853e2cca52bc07715ed295652b842514a9223e040888e9387115422d831713852a1658a8b5716162c5c5ae8b1b16a11c3e82a870f12bd230e5b38b1d1696130c22a81010aba36f22d1ca890b46109c2128a80917722ec5428ac3085a230a5a5cb4b15f12a1654288ba95672acc4a34e4788aa116c18d4e3181724372717c3eb023d28867428a209c4f023c8154b4b96c22d2458e8b4b023e38261f78b669697116c02c845506360adc5a582c1099a130c15b838b080a2d6c5a68373142e0b0c5b18419029a2cb25a5c30906162d2a2c7c58f009d2ace2008ab29bf3021c709474b88021d2a6f9c21d0e2d06de0db8e28958710945614dcf893e38243054acf959e36f60468562959f100421a8ace9b13133c6c44b6d880a100c020808900312b4e117825e959f2db4567840112be3a945694daf88d2137c7da8f189b132cbc84d4d8787ae15a2597c0d701b2384a57ec5751d412b5e27e90608e1f1c3c5b14acf959e10b42118ad6959f100485b8ace94c32bf4530478b8f162d8a593cb2708122d2258cc08f163123264648b2e99af) (ReplayFast.packedGroup 6 0x31768228056981b154c0874c05998e35ac0758c34979f2f3c6ac4b8f88a23cb245ac44d11690b8617090cb01da03ac5be42e198020b845c54b3f9ad603b45da45e7885a179a586c08d0ad502ee6638c7101ba30d205cc0bb01711e363c68b3f064e1d021c4cc0d180a2e3c0718c5c832b2c348204185830a0652111cc95166a023427685231936154476d8c9b044632542af811f08ee023427683891943154c291810b04e23adc0324c9b844632542af811f166a326c80c810c993732542af8223023e13b4086838987120db2111cc95166a17fc6ef82228bff11dc04685d509da148c2ff4223992a157c7dc811f044506fe24981be8447175427682231f0e0db264ac3b10ad5321601c810e800f055c65080069903326c0854bf1995a2fc260dc26f0da1305e143827f1a7130367538c348b7316e42504bff893642f25f7c18b17832f045f78ca119552fbe13f857e978b2f1413d8287195d2f16689827d19152e1e23184d91f863fba0e0c4f11969065e24981c0830f065c0c345db87be176a0cec451033906be0e581ae84f309e4655430b81820c2a20cccf1094109e65f78d3904f234ba185c0c71835030e06080c7182d001e5e48bff197e2e1c64a8cb7178a0c2c28b8c81003a030c20c800697ef07d46a54b09981a2c222d8cbf70b623212185ccbd178a0c2c65b413982723362668c4651ff232ca566cacd21b22b120a5c0c1029532ce271860a979300a4013802317912fe66508cba97130b247664b7b803a008400d8b7a880b3f04096840480df01bc5c44bef84fa0a0c6af40b981722fbc05e8bf8995b09fc1438d3e994f053c0ab415d82b60572037c07500dd2e26037807900e22e22574c423085a2562438cca71b211fb617b8ae919c221c44b987ed128d329e1ee8d9a978334446be849b1ae92ad655a8946972f2e5c5e04ae7897a2b9a01cc03916213286644849b198d326e01c806519d626ea5dec025177930f624d8ca7187930ee61d8d2f050a33ea643cc87192a0a046504c7d8616351263cc07500ee347a61fc07519653056249817897ff31f45ff4c0f82b2145e63c8cb282b3145c0ac4c0d850e09fc60a4c0b98160a0c60640bb818202ea584cc0f04fa302a28bcb09187e145c5ff4b0989362c2263cc07918f1056e0b1815b02c2083c66a415d841e0572629c029004a314a202c40509a5083e107815682bb05740b28cd098fb2fdc24d8c049837302c24d8c1a987b321424d8c9a98770a0c1438d04979f329c1418d0a977b009c0118bbc9783334c0af8d58972f05740b28cdc82b32fdc63e8c8d02b230ea37fc6ff128d02e606180c1017230f25c2c06700e62f3a037cb8500de01dc5cb4b85970a01cc6434b73995a2f040338b8496df2dcc687807300da2dba687cb8900ce2f125b9c06f00ee01a45b94cef99f609f46874ceb8ac633a62a8810c9877145c61d4bf19a0209f468a40bb818e02ec5f84ce584e20442670cd2707ba3472659cf971f262f3a37fc4270dfd32b6037806916e1327e23284d71b9d324e75084df1f3531fe0e48d0d050a0a0464e4c7980d62f12048c523016e15440484c4380d601c45b74b1193760192584cc050a2e310a45ccb1111710bf629185210ac908661838b0905fa08620abc15718f2058c0aa8cea98f3055c67081591a01055e0ab816502c233920bfc17f00310ab615e8ecc8353135c1288215055a2cea001c1a9000531de6c98bb705ca3612615c51f02d6120c7a88afe9847078438b4c1f83c21c5c2638c23183d309613186f69847098c4dd86f6983f09943974c03867e3b8c8144b2b9656100a5fecd8915c10b9e23386490c020b9c853849c97ab13a47b64bcba00612442618e2a9787096c7074bb3880211cc23041ff810a07fa5d6c51d06560b3c250866305b6413432d4bab898213441b2409984a62b1c3468098835f098c12181ae845b034411645e181a208ac2f0865e825f04bc0a64ba9995a30aa5c3cbc5190206a46434b79889e14da5b6c0a706d9206640683cf10312d76280850312512d5e4d483c113652d0e04b8b4296a311fc7bc4b4b976631bc0718c3287c718e41f14b49987203746654b47812e134c5a1cf0501b51ff6241848108fa1ff25a0c0ef01da300a588cb11078a0f2444c4b11914e0f3c44d48b9917222c41e088a48fcb1f945c38c9f01de2ff23f2c7e501d62c4259fc32b06461d823c6c78d0e920c943ae4b3d9752308c0748ca492d7131c11b474b8e963d5c4da474b8e9625cc193896a9673018c80e47dd8fba37844dc47dd8fba09a43e34b3781a2399a510c0d109dd285650a8a2095e7324c63c81f517f92886510821b1531114e2ec82db01a241dc1dc844915e5096604281e104b2114a596c43b094e0eda595c6a50aee3712592c32b1f012c8e12481f08fcb1f9460f4b1b884e16d258cc2b716612c5e26983650536021a1d1c3cd064e0e8a58ac0eb172108e60f480d70471145626d851496232ff40768b78961f184c7b2467f89d2075c33f488788da3f8c764436d86da0da230fc265196236ec7b745bb890a11fc79b40b3817e0e9c30f80b2894713ec1e2854488bb0f2c22e40b181a6027444340998a5e14b421b84a30af500261e285bb0a9238e47128f58800b02641b4400382aa00242c8805b000600140584b0b84de3caa583c2691ee916ee1e286a50b76)) (q (ReplayFast.packedGroup 6 0x5020acc2c10175055e588810a828332ac60b8cee827317fc09c8ba701be319a09cc0e10eed04b661a80e9176903066448b9901d2304205dc44f08b60bd204fd0bd093602ea048d013047205fa03dcd3104f6341a027c1ad19c5001e11180c1009e0ecc1f6855f000e3ecc56d82c110823202003c2230766013c003803d89223b2c15b8840800f0b2400340179f764112003c03d0182088c02783b3013e01ec2a981870aa2157c00384f708f2148c5778097002e3eec5c14007809e01ec2a980c10a461004003818d03060bcc285400784460ecc29180c1013e01ec2a9803d0aa200e41f48fb907da150415d80071766379c0ab8035187624747c98091180a2f3c0ac40078aa200e41eb85411f7604f40a680351876064460280070936092c0758d0680f7088c1d9804f018200f42af83ed0a4615041ca812d031a074c10384931c7e157425c814100f6301409c412d87da0fa42918541025a12e42a7814100f60662096c55d08ae04b204fc2c9030a027c0c3c27103a5027e11183b3030a15441f4804f030e04b411183b3009e11e4060845f08b6027a0c3c22307660fa4027812d0a460304111804f030a154c0a084c11a4a0ecc2a8803907da0fa401e854108be3eec11e813d029a065c01a8c3b17fe1c5c38286f91aee1db20c2c22307660fb41f480c1009e00f41ca81850a9e32120c2cf850abe148c2a0855d0972131c105814100f60664602818d027304e401a84630ede067448e4141a0360bbc7d7401788f2061c00b8f1305b104b61609044823b039462d4017828204b400b80131f49013e06082c50576013c3a283188123109c48c404f8446013c16480c11f660ecc2af83ed007a047427b81850aa200e42a88fb307660fb40484185a02e043208ecd250159013e06082c5030a0b242a0822307660fb401e811d00f63014111804f076506760d48846833309e45f88c3d1919047608e80c10802148c2398553219906465e4815718763e4c05c8c0f20760074125411d84460ecc1f682c5023a124c0e98bc0830b1d142488788830313fc27e8928823b157425c82c12035024608589bb0122074c53040c1807a088c3cc855f0a8203047d982c907da02b469290e500f62cfc01a8d6b152a1dba060c03d04461e641f6854105c201be01a871c809f157c2a080350eae1d943b6876f0e86135c74d8766807b088c2a0803d08020b240278b0d0079013e03d8b62808f03a43c6403d84461e642af803d1f66011c0cc806f1f720b24027406f8aa6154456980850f09013e3cc83ed044600f47d980471f6206240c9818f07d2148c2a080c105e6142c03d8bf117f1011e3cc83e900a60b241118799007a0fb41f4852300de062c0c8818103a6124c02384611f7215044dd8ce500c612e414b8cb500f6013c663406f8f3200f41f68b8b04461e641f483ed007a0b040378523030a2fe402782230a820474239807a823b150420a807a8183124c2a984911d1901be2af854117f2013c03d845708a234942088ad309721572027cbb51b22366c6c185b3186900f616487990abe0fb41118523007a087456d8cea807b1e642af804f007a03040cc8189032601bc04f84c70419027e2af822309ee0fb4291809f0aa6024417988411941027e1f68b5f190901be3cc855f009e00f40608193031e088c2af84f707da0fa41eb85410582056c03d80bb00de024404f40c1833206240c985231a4a32d420a825f09820bcc2a986d0807b013c0cc803d0f3101be60482bb00de02dc009814d17f231e408e903b01822c2208ec029004e33ca037cc0900dd027e60483ed07d20f5c15d807b02b601be05c8bf918f204742d78c530b0100f61f685230e8a015c606803c809f1e642af804f010a130460d825e809f0b241118799009e15442af83ed07d201ba03dc03513b501be2638e8317de3252027c79907d2013c029c2c105ed013e3cc83ed07d2013c249855303a60b245e0404f8aba0e4404882c90f32157c12f855d0446148c10e83ed07d20f5c160804f00a60e240ce405383da062c0c281ff00de2fe405c82991816047403d85ad1cee165404f8c2f1862014c5be404f8f32157c12f82230a4608741208c13137615741f683e903a601bc5fc8c0b1a4a09842af83ed044607b41eb80b9041a2e5c08e81d5184616b40ef8e770b6e05c4327804f1725304e29181850f32157c111825f1d6207fa3ccc22307651e162918b870ab9089613f8d3a83bf432411285dd1cca1a6429787850ea61e640ef876e82bb064474e415b82ba056c667815f1a0110160ff840498173a9c5f980df16f92e2e249855309223ee47464b839bc611ba48bc46515d90ec6124825511c9088e1d882228497302c14382851825088e111849104960b1415d891706320b5c3a247899fd2015a125c2230922092c48b845b202e0d8486185231cfe377c6748eda8eef03b45c145ff99462e2c0738c5a8497092c25c84c506d9092e164822316be15ac2ff82c521861ddc125838983a606ec87b424b89220e54125819d833a245a125c133071206546638871128e092c3c44389a17a0e2424d8cbb050e3182580cb01163926164c288c8987730ec6434bff97fe301264ac20d1929326e3c690bd09360e2264ac6d104bd2e1e04b822f1ba51dde16482c120a5092e5c384ff09fa1dda09cc70d049604e259fcb3f198d) (ReplayFast.packedGroup 6 0x7560ea81ba8f33389434b8ea08cdb097c07040dd984e32a406e8c68808f09a4023866c8f17096c7c24789933e25cc6dc89aa8f0f11fc4114785996615ec45340b183ae02c47b7477784b617ea3b3c265207a38e23b2c50308fe399c2a28743152d1d761e68a2c8937099474a435f8ace36741628fb10936149c1af8c768b5b2d2463a4285850a16b23a9c75316791d5e6ce8d2b0eae1cc237fc6ff1ad91d5e0e587148ea72d045c680eb16fd1d363598e028e77134439d47499af6349c13d8d5680f701ec6b0453989da14e23a1c4651efd0a161428d33050e342239dcf15047d07d664b8c0103ea31ea267c4bd099e133458b4285850a0a0c67f473191662af238ac81910510e9e1b983a688e7445c4f9413d88e604f2105cc1f04151c3e262836481db33240768bb68dff33240758c368b13225c1cb88a4885f10bc2c446b38a062492335c1dd0fad179e0ee87da885f11dc21745b983ae090c33545b791320d54539439d873a11722d6c5e7191516262b38cc90ace35b41418d5a8aff33246cc83db1b39153e2b28d6c89a7267c4dc84f3135510c626e81d704ca12da20ad01f13710ed661c8bb901d2332a1c8cc751772038c61c422584ce369c0ee40f181e2089464b438590e627ea1c0c4fb04ca075c7b38daa844b03c4112857e84730854422421d8a5e2cb4296420d822208bc085400986de09941e2800903ce1a7c1db85750e7506ee13190a08353387c296868d1c7606766d2867480a7114c132869f0011011e6dd8b06801f003c08f8047011a11542b5868e808f10042b48b65163e1bfc08d820c808b06a460e400f875a0114162800f023e074c0c7825d015a36c42b48053058231dc5f585270e91011602282c5001e047c023819d00c6074a023c00f138a1054022c3ad070236c42b38045023e08e2022c3811b62159c1c2800f031e0b140dd811f043a011c7d98044843b011c5b4821c870b003c1c2811f03a606ec6d8856704710e162b5800f058a0b8c0c7811f176e2fb45b785888703074c007427f88ca16e2107c4d711590836200819516c9081e5f281a703562f320d4c0e9174506767448318830f0f0c6c7418389ae382a0bfc51d0e2905662348c9282af150421841418092036a07ac465215d030e28383b4817f12d407a4001817e0002060c2870e1d02e623e8ab6813f04440478018808b0e14085400f823e38f42b583ad008a0b14290800f0ad2141c04f8745007205642a7409f8ad2141c4dd80c1023e0b1408583830592027c1608b89194e053c5e480c3198e02e443886b28187027c0ca40b9813e081c0618cc6808b0974056400f875a0b140d4856b058a06a400782c9058a083c3c58044809712f45bc40458a420872007c19d023e003a019c183061216b2007c0c1001e043416483850e620644162814104fe3f242ae400f8ad6012c08480c10a6a003c03185690a0e154c1c882c502fe39fc16480b903220b042088bf90fda06540c38871006631c2007c5210212064416285690a0e154c0ab800f001a010c02290ab08c21e345a9414199360502025c0c1032208340bf856b0a4214d4085838507020e0c05a804b09a615a44dd82c9058a0b040978b7b082216dc6538bc9032a030e0618871207519a626b860a85fb2b8c4a340c18182067202ecbb7186e2fb462c805d0cd103060608041020e15a42838b5f1621030608f80c11cfe377a060c0c1041f141c2b440c182fe030417e81050ad215ac2a98535170e133415d839282b7083c0ad40c1858a3a243a1831901811d0e1c28110818303040bfc5330ad503061628111011e0e0438082c901b60b0401d82f7018205fa398ce7d0ad11c062928233165e134a13fc27f0e021cc43b183c50eb51cc61e183cb0f0d1c063c8875d07a21df237cc2d7218e0c5a04bc08d0a42025c01d825b01b504c622f813105b90c2e6c08d5d04f634b2061c30b0185193e13387bc8bff1cc46bb87008bcf32641408ca484ff2f1467f8d3d04fe32622dbc2f714ba331c2cac5e70b2916ce85285b307a20f3c50d45b3944e0f4c539458d9c06381c2c6449b93ea27ac1e789e2830f2ec424d8bb4823b35946a68283197903860c3811d180203845f9411d830e03ac08e41879842328c06e8c66825b31bc61980dd19890306060812d09362fe461880e91761027e04f81868b5f376425045ad97762dd40718bbe81bf33245db80df18e5165645e89fa81534164054454f89220b5c0c4413d827a105a28bc4771fb104b60968cc68a17072c69544f780e22e120cec2c9058a0672228c74d1951105616290f6800f0b2416280071f96074c0ce4389871213b412f438983ee097a18ec26f05eb216c2ad84c71ea90bce23284670ea508361068b7285df0b3c301429981da03ac5c0429798e630dc0718bb684f33a4c7c54235846a148c5a142399ab635fc13e8cc880e701cc03c806d16e1088e2718ae4808f33245db8d93008e30da0c4c47903121182106c0751885081e61f8516817b347405e806b17d1000e035800283ff31fc6868c8f0506340a0efccc91ada038463940bd817a34720d4c2c9033b364c695849b1b3d06660e5905a832f336c5fb8c308323302c18e418798da30c406e8cba830b30dc66480dd18e5013e4c288c9009e34420c1cc311762038c63640bd98aa352c67a8be9000702f4001417f8f1a))))) (q (q (q (ReplayFast.packedGroup 6 0x5364b4893d1cf60914317892e8283099411640b7a02e024c262836a80a3042c0448140802715ec02f8463007a01440cc8271137613e446f82530026238417c8ffb06f1004e46f80630a32257c4d28979136211941bc833f059e1a348288e3b02ce434484080cd029a044c00980b68333014447188e102ff1eec24181cb1d22060a0b8c16b04c60662028c24d05fe00f40288271137613e40b8892d1d463d7434a865512520be44954171937613e4138824d02e205fc7ae86950d1a195471d871512720be449b417f89ae23cc47a841b0c1505c6126895f06f21a3471d88f70e2a24ea028c24d045205fc0b887c309ae182c34a85c704c6120c365805082ff05fc4af4229849a08a47ae868d1c761c5449c86cd0d9e05243e242298f7a05ac131822911d9118e231896308c6239c231805f0af624c4232848706a624fc47d80d1067e1b7c79444878fa61b74288446388c6238412684871271023e04780da8b17099c3dd44638b16235c231847f0bae23622c5c24d0b16140c13286b28b17093424389228afb13ec28189a48a87138426b89988133140c1e7833f0131107620e81dd0fb1107628185d70bcd106e34a865505f311f4213841d0836050c15482f8822f018c0b9833321020c640a181168a2309340b5826304522aac37781488453093419f80d10bbe08a2239c2ab07fe0cfc6d4880108e618b402c81670caa1be40e34499848a079e0f385430ecd121e068836f86de09942ef86791bde089a214c25303510dfe0eb865881ab17740dd405f80be0354472437b85563e7c328865705b6181c30e83bf06220dfc0668059015e044a194c65105b640a206ac0d512c10c06122911481ab24bc48680d512b63e7c32882db08f224f206ac6f5155a016c56a405f81aa235c4958465049a24b459d86950caa23fc2408929083a009c02f417f849a1ba43738149102905c653885ef1025017e365805e82df1ff450d87f90b16285a028c1cb00a2052206ac0d502de26bc4af89892052094c3a6416f88ca094c4698aed11b1035606a895f121224e412686fa81ab09340b784d70c161a5434686551c7603547cf817081ab093426b860b0d1a373471d86930c6e1a5432484651202034411380d502e105be126816f0ba905c649b9029120d05be71d8155927640a4485405f87fe146423284d7084e13f43058c9f0d2a1a4c32a86490c6e107420d849d0c6614440aa83290602032c2be844b0b8605ac0b7814680b70aac243850507fe0cfc1e682d108f218b431586050caa186c188830d0e0619dc1bd837f093210a402f869b02fe16440b8805a8eaf40a43a6ce250d2e3dc23a1c2bf07e11c2e6e48eb88df70f3426b835e8d671d0c7014479879a1a72231c69f0aea3f4a1efc33f01a20f34398869c808f0924023405588f201520f7c63709ba118c21681ef07bd196604e86588bc324fc48789550f3240a22eac68d06f116e6232837915da1a344878da51c3915ee39181a7928e020448a81a70baa249446d8945034e251c4a18181084e0ffc28f8933067e15ec59a884c82a7109c27e83ff0a3e137410a81d7222615ec856867d06820d0c2ec85d1045607e40b8816f02a515ee26e8fe686bf14241af44b381a2089e113910286bf03448398448834f069c4a24339867e0f342bd8da8834f25244a3835f034e09bc2fb846509ae0ce487185b8867317844bd4005867200140fd41a792920d7c0d382711e7225142fb86b3128d1126295868d1c7603441dd83b9089212d425946b388ca135c29585e18d2a195435941a79e72236c4a2894709ae119429586950d1a192471d8dcd0bc224cc25a80d10f8e440c4a181a70e211ace49286b31205069e0d381fc8d673e7c4a145e1926603442f084b3101a11242d545e182d612cc06889328b73226c453910711010526131814886bf0d7c391457b9c4a1c2a1afc35f129511ce1688df720510d7e492835f1289105616b8bfc86bf0bf41af860908fe23bc88b893286bf10541af847321c6439412b826104d6033408285670f0e1acc658869f0aea15ec53c8fd314f515ee2bd8253104e297c54b457b9ad2313c1ba8d6e88e7249437d89450d661054292857b1b121acc37d847f08e632e450a85450d3e15d43c2894888e711cc499457b8f0e24cc1e7857b129111ce1e7857b08e5105620a85e119862652285c33b0b7110562f0850b137210544cf8503136a11fc2a2869f05b618243c445e1929609144998925207218ba223c33f088e197a221c0d10bc2110c733473183ae1374223444181a2110481344478a3e111a34ec0d10d391c5619f8f8c899f130c267450b8a16252a37cc1430b09142e28589468b17072c2b0c427193d0d7e1af8007128903b60768d6c8a1725243f6893286bf0ecc1af84ed09a715a40fb435f928e0d7c3c887730f1e2ae43be435f86be09042b084d30df6425c0e9875686bf047c2b0835f1c6a285406f82c505820aec37c831886bf251c066874d023e134c1af8b2f0e62285429285611972074c285871489a7134c2c5474d8e9a206453d87651575206627d84d71ee236cc3468e151b4a3ae4549474d94fa2b0454c8f71067e3f82269c9471292135c12684d28b17251c71a87310b16105426b860b0d1a36944a582650e991fb655c89248df31be43a2409f80c6012404f47db81de2c522dcc4e90b71) (q (ReplayFast.packedGroup 6 0x1f5c4cc866b10ba099c0e586a7049e085474b408f9562023c84f40a58af6016c00980a50922157c2aa8fcb097213e4058859f0abe145c7a58923029a2442058c55f0922155425c859f09f23f2c28b8f4b0a7609040588145029b053422287a92216210a0a6c8f722161f3a0a2c33f01a224740a287150e62211a0a2c86d13ba35dc3f440b1829a244a052c145126205142bd801300b606040a98245014a3d2c05881750662431416083f08163034405890f482eb21e40ba8a0c830315ec0a2803502a705142bd805b002602944b38b3509fe091419f80d103020d4c862829b02a6232c44b87b91c8a120c0e5864d1181054e28f81d702a6299c41e8e45169e176c56541539aee1b040a988388303215c0bac4ff048a0cfc06887310e2a23ea0a2c013028a02940c0892b04ca09140ba418188c602920bac0d120461a7c16d85d9044d051600980a501a2257c23f8b35166e228c30f8501150d02960528938819f021412e906a814b2cd406780a50b6e29da052c0cf0676029209fd0351f6208b2067c13f148204fc53b8b35113229cc0eb84fb019d04fe09f8912828329ac44b8d771011037e6ef80de827f2cd405284ad096a24ec49f80cf9b46090459a847f04ca214c2e785e50ba9029649d84ff127e212c124843080b7004c2bd805b014a238446f8007019e04fc0a088d311ae141415583cd18060e644714141932225fc4cc83291f3d04fe46f8983133a26c47778992819f157c2768a7f098a034a05fce250d4a261a052c05b11c2029402d8013017e263c4e589a913360cec4d983cd1b5218ac309863715be0a6c1cc84ff0d123fbc2108ecd138102fe02d80a5027e02fc4c08991134a0f443858e9e817f0cfc1e7857d08fe175c34f82db1b5211fc2eb869f05b61a8431b861b0c260cfc1e7897f1316136c1cc90bf095e1a2432f8adf19fa39b41498427019e02fa09fc05b0026029409f899d130611d470886a10c2618dc4c989b10732270c19689ac827f004c02d80a51306235c23f8e110d46192c46882cd132626c487d84871359029602d80a5131227244d1848b0a060f4c2a2869f05b61b5c4d740a58026016c46988d9014a04fc4e582d1210626a427f83cd067e09740a0886a827f004c841848100b60f442be85450d4218dc09f89a5028a444c12e885e828b10842168ebb1341050628e8efd0bea18dc0f791131fb6270209fc2d109023bda052c2d1090202944e5897d13520c94814862d0c920b9c0a289c0814b0b4424083d10afa15143518ef70c920b44240896f134a0c940a282e71341016e009857b014a157c7e5851700b6050448d893901a204fc3188e65048a443c3e641419212016e2af8fcb0282016c0ba813f0c623994316865501a20dac0c084451e960d6c7cf884886d736843e7435b8f96213c124910e82eb24ec49b8eef1245016e48986c91222016c48c414d8a3e212c49d893706fe248a0a0c55f1f9623f448081411d7e1efc88588e882831efc4228d771215034e3a18364814b004c0528b3502823e3c0698a1f14962a4453b88a52182111409f809d0c56184c2e9835b0a1a10fa069c14d0836091406980d1027e02c631586310ba616a473280b110ad034e4588aaf03ae034a0a0c14106d605d42db80d1027e0f4471286a507be261c45143df8c6239942d4862b0ba609240584175891611020a0c503028205d419d884b09360f7a0bac87b111a122c0f3414182ea09240eb814109d2111c23c850304ca142c7a4447986aa289a223c50301a2111a0a0c1d70282293a1efc46310fd05d60ba8931048a0f7a069c2150b4a034a1bfc3ff06fd053644b8a6b14a62844124814c82eb11fc28881750882079c2db444183ce29020bac47f02ea2cdc22083551095110622088ac82eb0f4c281847f02ea11e471286a50a9905d623f8a51111a091413281d710a6173c2f281748a2314441b5ca0f10fa286c1b58a128a9b09942a6450b8a161a7a220c24904ca19fa052c013014a258c59a895f09f60914220848b04ca32c4350869f0d4e174c16d857902ea22ac23c88a08883289450c888304ca1102052c013014a2cd46d1824112620f7e487893f12ce13fc1ef885689333bb431940a580262cd405241e781a20b441e88498814b004c23f8da30482170c05281e7124502965098a1b10fa034405245c39b46090423f851107a63844350869f0d4e174c16d85790d3a170c2eac1751095170e1e98e110d3e0b6c34e893a8a2311fc59b8900890f0c941734463848a0994317441b943e28ac51f888909fe11121b5c4fb08890cce01a8a66865b13ac1ec41e785a20f4406881e682eb099427d81d709ba085486f861e829b13fc1ef40a589f6187a02fc61f0f5d004e00988e50026017c2bd814d0a8202947e58175006a247a0bac3331376131425c8063063243dc0abc2b706c902962bd814d00be004c052892f048a43f448f815709f225944ad893d12c2136c1cc8427065a3ad2052c01300be05342bd90fd048a2584003836b066600f4248817502022d7c25c84c7098a3f341b282b7062e358412f8205014a053c09841758922148c18d8ad90632391c22f90cd056e074c0a78175033d0dae02f857b06660534009836b0af505d612f8fa102ea0b721b5c961000e0fca116cbf50fb61142114cbb71ada03bc61b414d802605320cccacd1591) (ReplayFast.packedGroup 6 0x2a0209bc2530a4a257c1bc86950d1a195471d8137067e16ac86882cb0fea05746ff413792be20546ff89df147a050c70c8a8280e3094c292813709ae3dc4349868d0d2e1a642e986371c76169c2bc807105960b3c0ae8dff0fe104de4628a01026e2a1a014c25301e6051434a86930caa18dc49b815312be207c6ff89df147a050c70c8a9e804f094c0b7802711e623dc7b886950c92446c47a402784a611b41678f5d0d2a1a4c34686970d32180432a85d30c6e38ec2d3857915ea43441dd85ab094e12c41a0834307aa18d4038848915f605b40b4856f0052009c20f40718b5601c4543416f84a603cc0a286930c6e24dc49d815389ae18cc49c4137867e054a08bc57b0026026c04c81170ac6438c20690e504c209ac07d83f706420cc44b48b5d026e20ec41f83fb106104de24681dd0d46192409b8a8b1552445c5034137a1922bfa08bc5630132372c00940998132045c2b1892f10aa35741e7893c822f25a404cc1370af6026c08b8099109215ec04d811709c63cc427986930c6e24ac49682150c6624a2079c0f31095045e42589231272140c27182530e72098408b814c826f258c2bd80130136158c0ba8e5f026e05bc42b413784a634dc56785251bfe277c24a812f02ba426c16580cd026d05be49884650d2a19244b387d3039606a457f41538dbe123a0a6c2670f89045e5ae847f06a6051434a8655022e24da09bc93f06f21a3471d85ab1261046601a88088137004c04d826f21c6046404d801304de054c09b892f12c20cfc72480cd02f6124c4ad847d121a0b441e6814d0c5a0efa0a9c11902a624f4497885508f635720a9c119013615ec0098137125e25944b084ff067e09bc2a087fd006a243416883cd06f60b4428e8837118e298c0e58efd0bea18dc0f79113158a108475d8a030c5222fc6da4137955a2a945148a75115e2aa427f84271f3e3bb488941198136004c13790e3002615ec04d81191c92033471f82411f9626ec27c84b902f609bc09b8153125611941bc86950d261a3434b86990caa19242e986371c76169c2bc892d09ae23fc168848121ce0eec038842703b101c644f86d50dca01c20a9ce49019a38fc1208d8909261494116833f08ca0de40fc8aed0d261a3426b82390c6e38ec58186330b5644744e84137924609042a0813711562894550895f042a2b5c01a82ab153a293c7c88a3d084206fc0e04137841e240208cc09b002609bc871857b0026026c08c826f02a62c2c17a885b0482033427c82271256119449684d71e3605bc34a869305a2192431b8603044a04da113c227045b257c3ab8908844f11940fc8aed0472356a0fcc46515da242a0a9c57b0026026c08c854102a624ac0fc84d71e361a5434986490c6e05bc01a813709fa0896213902122261eca09bc4d7113e204452185b5212604dc4f2416f84a605ba0fcc8151146286c54384e30b6a00d409b84210846291c4f48ebb1505054e0a9895f09ae2424284902882a711940a984d70a52441c3498637047218cc483415388ca054c4854119924609bc871811903f22c2c1208939041f24ec26b860b0d2a19547cf893683f3150412981f9041e22ac550895f006a085456b82ab149e2a747ed8f90841f119411286950a5625ec10742258caa19241128f9f103622a401a85b5212629342108ebb15350896456881f154600d42da8aa714a2108475d8a9e83f3094c0a286950caa192449c81f9044a3e7c88f881a844b447c40f41f993e23e7c4f6411990fe1fec5138a231636289204dc09b12d2026c4978119013643c448641759e62232c46784d71e35054e1298aec813704642b181750136004c0a9825712620f3432e415382a6287a0c0cabf09dd05d608c81751262060444488cb04a6245a0c0c339030228ea0d4cfbd0d3215e434986370642095427f82151b560a441ca811507f1060612a85b882eb026c08cc93d023224fa0a9c253081a17820a6c2ab0c0a195418885cd0b0904660098563023224041298257081a35bc0a683d30d3e2bf45374119823224fa0a6ce111245046649189011096053470840f3842a24ea04dc2530352026447f4071842a0ef425684b5222636ac0fc81fb02be026c2c1811901e601c4148414d902e1a7a0a2c37913dd033e01a89e0814b00d450840138af6004c05280b10abe145c7a588d711c2001c46a88e307321f7c6aa40b1814a016c009857b11ae11dc0678f4b1be2053405889cb10d609b44cd40b1828a02c20a6c861132609b44d840cf91b2033c47381459dbe0b2c77b847f11c1033e23b80b1139627243f3803509fe120c0e5899b166a21ac26e8215019e25f42338fed084210b44e082a31d9d033e8628e45053619344e040b1867e15f41e7814d028a1f844cb848d03ba15b405880cf12ed051623b833f079e05342be847f083a1a8434f86130c6e0b6c6da80b1010a033c4b689790faa0f6484a897481630f3c19f869f05b636d4350861301620514862829b15be2f54433414d8afa368c59a8241029a257c3f0886503ba0854350869f044a18dc16d81151b5636d41ca85c112ed05366d18241166a15f423f841d0d461a8434f864b0c6e0b6c6da814d218a391414d88df02a63f3c213911310c5054e3f1859b137d053623f897910b21f5432782150396163a0a2c97910b21f541cc864f1dce3e246d540b1932e))) (q (ReplayFast.packedGroup 6 0x156c25c844d0a6d054e10a8d52828b085448e4137823604dc04d83d70e0d04de08d81368233329408c8c90826f0f5c08f80e9998a046464b4079804e046c074815307ae0cdc03c8a75028a061c50e4079887204dc5148a3900f2275a0a9c02707ae03a419b8153028a15ac6c94153804e3cc43468e3b0d2618dc0748dad02a903a601383d7008e17dc138826f04be03a412781d321d2341a074c047004e0f5c2fb826f04be098417f811b049e3cc434c8579051a0a2c1098ca301f6040407f8c6717c20714626409b842a24b204cc24504a621a2023c0470132046c1eb8567023e3322023c047034e026c05840c184ce1ea2038c4fb042a075c13288531bb9011e0238857008e258c0238931008e046c038893f11f601e61e0832b075101c6023811b07ae01c41e0816f0c122482038c047127d014e12d8070808f014c424807907ae014c45c847f008e030488b8843221a1a942bb8dd1072e046c42387a9150a420a060d10d0d46192423f811b0f6a099c88481cb048240dc43790830341011e88686a50aee11fc1eb80531172011c08d884b0746445c306887508ea1054442405380a624ac02980c1078a248a060c04700a617a407487c308fe046c49188eb0182119c19588ff1bfe07240df40e988ea014c023811b0bd2248c06087c3082a23fa029c05300f30f24281811b12720cfc56386390c1a257a029c503221a1a8431b911100a6046c0a988f680a711d488686a50aee0f242f4811b02de011c1eb83e5064e182423f89131dee0b2c3e08d8915c223f2023c0471262011c03c83d71142268c53888b3049e014a03cc04707ae11fc03c885f1172226412284530d3e152a03cc04700f2235a060c32707ca18ec31c82db033901e6127847f008e075c49183c501a21d9a023c11b07ae011c03c80c1119621ac43c88b91162091419584531c6d03060238079023603040238963008e01e407483c1127d03a608d824f11f60cac1f2863b08a624fa03cc0471b0e046c1eb8521202a01e443588970b1222e431e88b080f32b3c08d81af02e9011e6c380e9033e0f24127811b0a060f5c0238079067e2b1c31c83e503821d2a023cd8701d2011c0cf40e9879240540d48521011a03a20ecc389199903065ab89c912fa03041958e58838323841e4847f2212054c77b82b10fa901e64d7815312e1011e1e4824f0236140c0eb846304ca011c42985e50c720a34145821304220f940e080790dd61bb40e841c182a623b20dfc41907c906be08d81bf197207640d78aab0382299a0ecc809104207061e0816e837f046c10d816f14a6299c1d18a1081d30f24127811b037e070465c80e9221205bc3eb41c183823844886898883831a8434f861305b62a244c9902912fd06fe127846304ca19fc48941a98236140c0d4886110ba0cfc1cb8ac707c506a608d846304ca0686790888c833f046c0cf846310ca054c42c419f9156054c437417596ae266c0b7ca89072e2c3a0a9c3c9164a44320a2c145139a0cac50c4145864e279a09fc3c7064e3f1209bc3d7026e0c8c8074137866e363a08cc3c101e500a62bd8013005209bc2af8f9c81d30f242818119067e2b1c07486111512265a08cc9af16462072074c5030492075c5918443103903066d28e3b12ba25f204dc119013501ce27b8073173902ae60c8c9701d22e7a04dc25b02ee11dc6d180ab0182375c72b8f5f178609ac07d80cd0342026c0998145031a07fa060c25b018209ac77084c10bf50306867814d04b605dc09f8da3015611dc060906b09823c0404d81d31c3503060d0809b1f621d4c3f28267026d026e0958261020e026c0c682850b66054c060813790160f3c1e887f881372d740cf8753039216cc0a9809b026e17941278da516a232c20a9c23907a203ca0a6c25b01f617ec2608f00827f096c6d18142823300a459a857b0052004c08c825b1cae3d7c5e18ccd01f604fa0a2ce5f127e04dc1278879112e103c4604137973641fc648412f821a40640c8411984b6046413589df025e3b8208cc14504b6368c0bb8477029a054c85a8137023205bc1308fb10f1505be2dd816f222e1fd43f7819b0fe505be40888150fd6200c169880e826f14740bb825b1b4602ac23b814316ba16ec13381dd0d3e1a9c2bc813702de0cfc88b838507fa224c7d88f610cdd05be4958267125a066c10a889c82a711dc0e9819e829b05dc12d8da3015603cc49f8b5d0b76053465886a70af204da0a2c25b218a41ac86782b7098229940838f00826f096c0bb8477026e3ec48674143806a2482060c6870182092c0758cf8826f067c0e4809b851e2ddc14440719dbe404c16e40298026045c13790e3004f045c04d801304de400c26386d1019a009c42a893d00e2400c27c84c7097209bc5e58f1f12c2256c09b842708fa1f446ff89df039228f40a1802913fa42b42738876826f2a3c4af8a0b107e0cfc23e8dff13be434451e81430c5a0664837407184de24f480184c70da2033442a900309f22f2c4ad896512c2122421381cb11f200a6233849f1fda198c25382db21a1009e2bd81170136004c80184c704de1b44066826f1f3a150401a82532006130c27c84c70972124417f852517963c7c013802900e204dc7b886950d1a195471d8145067e16ac86882cb02ba37ec6ff87ef15ae1eb20a2c7c31bfe0be451e88a115ae) (q (ReplayFast.packedGroup 6 0xacc1c68fab1f6202540c782a9019a09042b185331e02025c27c82b7055a431c0bc8079028616ec65886a70af2036c145912700be079c079403f80c205241f48027007e40647df403f82920fa40248017032204b4095803f0e8a0cc485d808f828203ca01fc12d0322043c85d80f31cbe0f4409785c100ae00fc86788248093005c2b48ddf009205240ba82e08093377c013814907d201240828fbe80930524013801702aa097c6b381751d5619c4055807901e6397c1e8812f011e012476f4175866a3ec20aac01704663c042b1402d89a20d34016414980c2009c1d783f2828304bc1e88e5e825f08e4485412b802e158a08cc30506122f9a080c0b521f103a672180ac81c330a40728c6a81b7237c70b8ac311b902960528333064a033a05ec90915d2241204ed02312a102664e989cf1fae275203cc5690076258c01a81411335018600b8568808f023408c403b84ca162a01cc24f013100ce01383450a0e148c070901902160e3c01c836116023b6a00bc0271b62141c01980171cfa400c030803b0abe011c05680db0236325c0798079020a041c2e48c41178e0544641800303a6322203cc0e10322316c0c780d1217a21940e587aa808f00ec01385070a4613b403c808d1db500ee013801700c2141c8018db10a8200ec0234061804e141c00b84911cfa00cc29180bd0abe018405680e9013a14cc29a808d170d0276056824f013a34c2074c0e1032242ec0c78193217a0a1c0fa4061817a157c0138507002e400c0198523068a13b40308b4715ce40b4819406189da009c1a285070a4603a480c8b6b071e042c76d82c100c20c541898c5d206503a61a28e3301c242ec007821512bd02f60138507002e400c2a0825f049e15ac01d81748137251c040880480f7109c216882a802f005c03d80bd0066157c06d811b192e331404d83c301e5036e4478946817b01ec00b85410aae211a03dc017004e141c291803b09da01ec80c8b6b1db622ec15e8b6280f700ec03cc4ed004e0d141b6403b804e141c03d816e802f00cc0138db10a0e148c03c8101015a02f406d826f0aa6041400b85330a6a0234237401785c200ec09582c503a63ec42fd85c916520b0400b40db817a009c2838101015a01e42af80330aba036c2268459016a04bc0748148825f14fc17084c1005b00ec01640bd820202b403c855f006602f204ec24f028a085404e894702362fea080c0790066009c283852309da040480c8ddf1db6042c01c9032820301e42768027068a157c019850715ce0f9c05e82350a0e148c2ae844d168e1c0429f40bd825a055485d4079806615040809019025e041403c80bd0aae05140a4c0ab031e03c205ec027020201ee80c856b075601ea03cc0270a0e040409781050aba116480c856b0a8202f411b8139049e01e209cc3ab1c8102f6080812f2032009c05a8033017904be0809019006604bc137866c825f00cc0138507021e00e40c841018ad6009c283854102de0404137825f049e05d2095c5070b7e0e3a080c033004e036e6d88e8c817b097c06d803b05c1013e0138507009e4064070819104be00e4137810e809f009c283810d021609bc01c825f027100ce09780bd004e00cc73e80ff0a0e400c6d8804e817b009c0198e7d01fe04042839003025500ce097803301fe09bc05e80271b62141c027c54102de011e0a48196806704bc01385070aba116405e8db10a820624056856b07de0fb40cb804701ee03f40a4823f04763804027818f169642e4019809a829302642ab889510ba1b1436181491121011e01385070aba11646d8838f008e074c0a784d1047e03e402741978aae1ec2023c0271b62097c04c80468313141c0b790190ad60fb403d40e981e605140748f0e817b02f4137810101fe04ae09780271b62141c12f824f02de02b409541759a6200d40a2412b83a631346108d0717c234c466b8003025633b20b7ce430ad502f609780bc82ab03cc074c215128e0f0c48540bd81d2009c283855d08aa11642268db10a4615040d983ef07da02f407b901901fa05f411f823b00f6054426084d11bd20adc15e8411218e00d40e98405009e05540cb40bd8a0e06cc1f683ef0aba115c2268db10a82390c1c6838f03a6053c6f284d10da203e405e804f006a05563f48807064a1fda074c0e9025f157c08f40e9804e36c41d8825f008d01e603c8d3080f70d1458c836680f3155c0a2404783a601ea013c02701d2011c03c81550025009e013807980f203a402387ff10a104660bb8477116a2e3c23040e982de05d403c811b01d2212204dc239110901e602380790136046480a812f0026375425c885a825f0f5c3ff812e8233011c04d8119004e046c3ff81890812257a0c4c7ff1f9603ec07c8f9d029e257c0e982150616340c1038d94813705bc0ba811b192e046c074809a82df398c0ba411980f2011c08c813707ae1ffc0b7831d04be4054097c3b3025d05be0238119026e398c0b74137863a004a097c95f1ec63bfa08cc079049e011c291817507ae046c73181190ad614cc09785510aa6023476d808d032242ec0c482d7026d04be086812f2032064c0c790bb15e609ec2d841199922046404d4175808e069c2af802682df046c7c14137842a257c04d80f30746242a071cc1d18ca038c5d14079808e01e409b81a70026157c0aac26f10b6) (ReplayFast.packedGroup 6 0xb61ab80a2804f251c0408a54804b13ec6b14017855e17ac1974015801e001a001ceb3047d00060128001004e11dc00a8017000603dc29b83af0091000e01280010006395c01684771be202b401390d5011a14846ad80331dbe32e414b82df00ad00ce04c8d7e805b0004013800321aa022a00bc0270002009423b8df10006395c86a808d0a4242340c28017005a02d487c8dd3175e1254027402d802a009400080171daa000c23b8df1211a009c72b90d502222ac43a2804f175d005e00080250006395c23b8df1211a061401390d5005a04040888745002e3752016c3b5011e011200ac11f0002009c00190d5004a00b484680391cae00cc00a85c9007e013c04f8ede807f360401f8d40809f02640418ba480730004070803f0b5900b601280010006395c0ec4003804a11dc0008003004e03fc29b80178c4a0aec0244003804a11dc00080031786096c7af8fb10059000e0128477000200e46f88261011a148401380031ca63b547d48273002e125402790cd0089013e0128477000237c476f82cb004e394c0798e5f00be030419e80cd077a18c47128e650d4a38b446f8f6f109d000e000802508ee37c4013804f1b62030408285c9020e05440e98002809f0004039802508ee00046f88d5d19963b6414180ad1ade063c1da4039804a11dc000803904b614f201cc025011a148400080270072394c7d482731dbe32e400080271ca60174027803f01c23ec4022404fa032014201cc001007201740278c9d02360bf2027c04f01e501766ae8ccb02362ad2027cab5078604ba01cc00103b20092019c2fd0236332c04a8c9c805b02fc29c9034804b009c000803913ee013c0169019016a009401980f701fa03fc368817d098e01740c7823100ce038c047839080cf3aa403e83eb0695017601c802d006603fc07b8f8480730004016803901ee097c80c80bc8073009c000802d016a406412f803901ba43e4228404f809e00940c780270002097c4fb802d023e4064041803f0769013e08f8066805b0094000802706e200cc027802d04be063c4fb805c805b013c01980eb005a047a027c033004e013c08f4033804a00040198067031e149a033c03300021bfa019c001004e02cc0128033031e000406f4033804e00040198e5300ce377c06d40338002022c0568ddf0065036e0bb823d03d2029a045c08b1ab500b6000802d0451020e0728045031e34da033c25f0072153a02ecd5b01160bfc14b80f900b9013e05680e9075612e4041402580ce097c013800113ee036c02780ef203203dc07f86d10272356c72f805f011637fc0128d7e81df009c02783af004e000404bcfbf07e1022e0478d9c80e7023c6ad406781b60004033901901ee02f2033c0db009e0004075802d00ce377c1144067804e000405e80ad075605dc04b402d804e0004045817700e638bc05e80fb01ae3ec48098237005a131c033839280e705dc04b80fb12d601ca075c001007235b2045c0ad011603a405383ab097200341f882f106c901160228c9c81b7036c0758ad300022e92075c0270002013c059818481cb32740758c1c8167406405980ac809f047c027800101ca036a027c001004e03bc729804e81df00040778e5f156a03cc1e28ed881df00046ad40e595a62e92070cead1939036e00081fe819f0b4430140c1800202b40c240bf88a20a645c880ef180d02f661b8c7301ca35b2059c3ab071a0ae41fc408b897e132c26284cd068a022a052c2071a2e339c0d68bd28007316467b8d5b1a56000c5f640979fa2025a04cc03b1cbd020e1a2808280cf0adc0334097871e01242688f3a812b397c1e5812e807f03cc72f83c51569005e80c90350215000600b8569004e00fc00080ad068a40641f680490107055c1c6407d9b8e0c62000c017000215a203cc4b9097e0e2a039c0fb01ee00b41c74049897212fc1c7402f80da0c247ca4001800200fc00b802707da0fbc01782b7071a03dc07e8319009234c460c80e518c500be000803f002e158c81280271ace0fb421a9025005e017c6988d5913b63daa017c027005e350c13a85fb097212fc1c780f701fe2ea4070406785b24112012c27b069e0302000c03f07da009c012838d0566009c1eb803f07da000400b85631ace0094033802706e20f5c1c68c4918c63544041900d056e350a033c017004e0dc40798e5f025e023c02f8c331b2e315c74f807d017e02ca012c027007e0fbc07e8f730049017e0a28846804b000400b80251696023c85c4025802e00fc01385631ace03fc01280fd016a14d429981b707de064c0c7808d04b601e40de841303d60e1c21a80491a9635646ab811901790126097808f14d100966bd808f1a75000601f83ed004e03dc1c682b3007e03dc01383ed071a0adc01f80170ac6053400a808d0a6a14cc07b80271f5601241f6838d01f203ec06681b707de0dc417b9067004a07240c5815d082e017c03c81b9057a2ef417b83d7172e00040338d431a96424405240679cbe018627d84ba80bf0bdc3118d7517c635ec06783090131009601f801707de03dc01383ed071a03e407d83d706e20af40ad8024800301845cf8d43189235445ed80670001009601280f300be397a012cd43189201cc6a88025000101860798e5f030204ba02fc12f07a21d22024c027007e0fb407b838d002e04541f780fb01f2)))) (q (q (ReplayFast.packedGroup 6 0x31c283868f07560d140b78b3101fe0fcc15b83211df6135430586950c9201ea063c49100b2039a03dc07b093a11f43e5409b9cfa039a027c0c308ca01cc28f8fcb04e2013c2b5405d892201cc0618059013609c402e409b892201cc06180e900b3072c02c407780ee072c04d81c9018e03a62a080e90ffe394c07340e98aae1f02063c49104e2189c0318b39038612e4858831e813701dc0e4809b04e2018c60a409b80ee072c04d856b0ffe1f1a04dc07703960f5c07480e680ef030c039824708ca147c248805900ee09847ce856b009e1f3c08c87ca809f39f41eb802916be13e4248872b009e1c9a02ec5411f3a155c5af84f901861194039851f0922017448c804f0f8101de248807301860164123854101e21a642bc828d022a01dc1a885570ffe3f2c097809a80ef01cc061824701e21a642bc828d022a0a2434a864909220164232807703fa246427887cb0c4e36c40318ce5098a001c80b836880ef124402c84650256127c25081510842247403b80c71d761b6436d87cf11ee36c41958029207504ae23e895881e311946a74059848e119428f848302d6098c078852b094a12a409581bb00b21774324844b15fe0b2c70640f182d6120c28f86950d1a171c3248dcd20b62bfc2d08059064243ca061c0c302621ffc07841318ad6030c1eb80f180521cb2061c073092236c480080c301e204c40f681d70486247c42a895b068a2bdc598883f0552137403841318922400406180f1123e0d1459882a9056e0d9426a8085119a215403888c681e30eac48f40e99cfa1244347850707560d140b78b3101fe0ae41f940bf86560b3c615407380e602061eb84f480e700f405f84650a32124446f807304e2189c6d884f90052013c39f4073807a150403988d50aae394c014871680e701cc2b58e530af501ce040803d11be11f405f852302fe1cfc3f180e904a6072c2838e43013e09fc190807281b711f406d40bf807a2392040c03d00bf000438b404f85f2194c3328063009e07f40b387a0809f0ffc23e842705f21944329865b0cca0b2c10f403d807a013c0ae403d84de00f42fb404f8922185c0ad804f0af617b40009003098a12e41378f9d0a820fb4040815e809f013c248826f2006131c29186d101ae03c40a78f1f017e062c098404f82b617b4000826f1f3a400c26284c70972124430b85411c7e37fc84d8241039215ec02786990af2058408a83ed0102155c02f829082c33ee4558415f8aae1c720adc26f02b502067ce83ef06ca020415b80f906310576396826f0922185c074815b87ae17da0abc0010e2501261c6804902ab0adc77d415182c2059424f400589f600120a6c1b10a55052623682ee828b12e4387414380021bda0a0c0010f4504e60f68000826f04dc5ee8d4d060e352209bc13717ae0c145ec4137861231f2071c0e3188d02c609b80b0825f394c00383f4825b1a4c30986950c02192c19e846d09c20a747a0869106ba4194176835902be19ca05dc34509da02ea095c26304f206ea094c26f000204ac0d340d5848e05ac2b984a5095204a406a412b8a0e348208cc47d0ac1043e2af8fca816302c408b400580660e540eb82431d32174c26e8215000a12da085c4d709f61ce2083c0fb21c904061238eaf076d03ce2138cd081df0394075c55f0e5d02c60008259016103a6014811681cf00a437b407b80f62b0c419842d1069039659a800080f720bc03d882c81c70ddc1ba8d4881c31e8c3bc876b146e1e02013c2ab004d037e13288d881bb12ac011817081b7072c213818281830d1459840b7881a1dfa047c69f0aea023a00bc017016d02fe00b815c8127005c04940bb802e0f9a059c017197102b600b8adc8153005c1c3409f802e3d4a04cc0171981025600b8fc6811f094c7b88fd312bd000e04281e10005023612684488117099c37b408788ca11b43a7408389f61caa027cf5d009d02062488615056e117c7f8407d89fa085c215851280e712445af81e502120c6a038c49909fa019a01cc0d10071019e23e8ee480bb155c48e4057806a1dba028c2650e2d013e1bc874e809738b4393404588fe122c3b0403f848601c201cc24706dd002612380088067090c1c0402b88ce2eb2013c3cd1805005e00b8b0d16cd005e22d844f209e2d8c00b80271bca011200bc01707da2d9a013c087002e009c5788033005613242678fb3162602b4043829b08020a7c0738b45040a415459389fa80672d6c26484cf002e021c582835700a200ae1728e0916a5009e26484cf015200fa00bc027058a009c164801700662acc5b14027802e13242678401207e009c58e8b5b07b62d8200bc017009600ac1f4804e8057005c043829b0176100425e8435089e14fc5a98b6116c600ac1728af10e8a2be472383090072064c5934039880228c451a84271465005e01c801707d22d9a015c4010b2a27e456189fe802f00e458e802b05920fdc15d8b6108b611545a6831716a60c145b18087053602ec1ca83d70802066400b859500ae276c14e8a3514b628c202bc3ab000e158a00bc087052610044af8017084a28ca028c40113b1013e15c804596c2100421a8b6316b6130c266838b169a0dcc2d1403996ce100421a8b630992133c01c91230ac500fe20084350992133c0438b5b16c62c141ab80398802276c2008a5880672d845a983dd1639) (q (ReplayFast.packedGroup 6 0x1c8c000803f008e03a428388db025202b41378949068a000c4998465122a0334067404793ee236a01fc723008e01342ee864902d6147c241800105fa0174481911f126623bc168803f0b962502026c3011265011e4a4803d0e4611941268aeb0e46093400085070a46075404f891509c2240c2b98932807f420c00a8470805700ac397803f0842109c2168d250f2500fe24084d708ca127433185750c1617b402c402b89021194015849d0cc615d47de86fc8057109c393400b8e36002c01f872d0e5e12042338e230f06135c27d82770056199c2168709016e1cda01fc14d0e36002c393803f0dee1cb423383ff223e198409286630aea3ef405c873f0bda055a01fc71b00161c9c2338493137636c413884f90e3e0aac023803f0f49011e233842700ce351c880403f890214640388783079a11ca005c71b029a0b8c01f8047009a01dc19b872300161a0c38e803f1b45002e03b8723018e230c39183c308ce01d435a86b70eea2d546d886f7017e002a03ac723090204ac31f80750e45031e812877e80ef157c6eb87250abe05bc29d404d808e00fc38d82cd029a01342af8dd7199a1e5c3b684e5026a1e7a026c047007e1c6c1668481029a0b8c19b8723009a1e5c173863f0f0601d61e183e5022a0472026c40700ea192402640758e4618b420383fd0d761ae4233804d0cc201d46d886f70f0604941e1800a80eb1dec7648782809b120423381950939011e01f871b029a011c0268da30ed90136812879707fa1e9c28d82cd0902119c14e807505d2013402586a308ee192422584a102ce17ca03ac1590bf9011e01f871b029a01d406380770a420b34233871700961a8c300864905d618a402681c9008d01de81285fb010a13b403b40c781d6375c666814a80eb00fc83d87230e3601d40638769073a1e6a063c68320fa1dc4287866080eb053438d872306a201d438d872320fa19846d284030e5d01d6166848108ce1e6c35a86b709f6100c1e5845d16561a8c06383a100ea18043028649068e0c347ee82a10866178a01fc03f09da13ac26a871b059a05340b687970eda0654090416d807e14cc27580850e3605b40b7c4ed0c861c720b6ca6d0e19052e3cd86430ee101de13283fb0ed20d54386403f807e1c8c0a584d3002a2cd43bb82e3066e05346c6839b1ef61c7c6d880770dee1cd46bb8704829700fc39182e3066e1c6c0a681870f0500fe39582410e3612040b6816f00961a8c35086490ba618a40e681cf0d562cd437e84fb09ba08540eb803f06aa187c0a581fa82df03ac0fb416d8eee1c5a0b4c0cd00e505961e0875a82b33694025402b80563ef20a6c3250e3500ae34685751b4a00aa029c3c50e41012e029871704ca012a029c02b05b6014c38d86750e41014e0a686f7005615d4025826121c60a9c37e80531f7a1cb2015c02b0dee053604181dc805700ac0a686630106149423f8cb10a8a0984153872107a21c6c0598dff00a6072417984a0829b0534015c0510055053619087210ca2020c0ee90710dee1c6c03189df0e4e1edc18c407d89ba099410a834880ef0d14024901900ed00de750868d1b9a443c34986370d2a192c26f826308d205340b58489084a01f42988159211e00dc14a81da82c3161c33d851482bf0194089415d8e56085437e407380e6057412c800082bb1e2c137872e82b70004397407384b6096400087290442096400086f704ce088412c800102a2420c03987190106409423381950b1905460a8891a82a7093c698415182a2096c2fd84c104de3c020a8c151166a096c2fd84c11e02000413586f70ee242543b64151966a096c81280010ed1051e7a580008057408c716879e8017119c1958aff0cc60b6c0e58483059e00ac6da83bb02d205b41a08343001504d6211812082630f5c4598aab07822a32097c3271faa0f0c734403389b213ec132824303ae085401f803303e2214c09380c90bca04d4144807503a104ae167832b05cd01c623284d71f3e0aac328865300e215d4332860b050207f2093c1d704ca090c3458496821f11f4123856082030eac38e40f181920e92065c4d708ca14a434986370d2a192432a83ff08fa109c3888a5b09fa07f431980f102a2127406582cb0ae2112c2de81a5024e051a078c47d084e019c7fe849c81d30394074856b07ae00046d8801304e2438a074c0e701ca00f448680e5007a03a43fe87bf0396241c2b0890a81d3094c122898c81cf17b4000405b84de016a063c47f0b5d009e282839b004d030e240904a81370b4425484b50786040203dc3c31b5101de7e68367056e0e2a039c1cb0ded0176248852300ba36c41388073000e00f4087806302e602cc23b8e75038e0b7c6ed807704ba2c82039c05d00e600f4087894480e701740318db10a46257c495893900e602cc47a407387360f04764862b1c76186c31c8e051f45017603980010e5200f404d855f00e60004248805d0c2e01ea04dc4910ab609bc039800100b90206000872880f7001c03bc0010af61c8437e871f0e560f041cd815280e72cd401e405d8dee1c5c3958d770df9016612382530e2d00f6027803d1f9636c42b583d700521ca201ec04f12c200f402788e1009e0164131816b1272257c26b82fb0e5101663e6804f8102013c2488073018601643e3804f00ba124403980c300b201dc12384650136) (ReplayFast.packedGroup 6 0x159c16282b9071a0afc08f809915b63cbc2bf8914805b0f1449c4005966a031c002802c8043011c2b2401f803e06d4010403384c243540178d5b1cbe021408f83ab07e20afc77d402f999209f46ad402d80021caa011c03b14090016017805d03da000438d802f000a00fc011821503da000402680331b5a0f1c33e82db005a00bc002803f03da000410a804d006636b43428577027e1e02026c005007e36c402683c30e41013637b87290396074c67f403383da00c6000871e805b0b4451781692021008e01681ed000200c439e80230e3e36b43428577006604fc399403380ba00ba011c02d03da000439e8031005e008c02e8732804736c43dd800105fe008c01987371b821cd2016c1ed00020014016872280670d1405d8507000a1484841801501820e3c568804d175500b60168033005e00147bd821503ae147c0f6800109ba35dc37b8db1000e1c7c27f833b16b20582016c02d006707b4040402d805e017412184dd03ae08540f68001005e35dc37b8db10e3e36b433e85d103f619ec2fc839b09fe022c019833f005900ce2ce837c805f07b400080050e4600cc02981ed000200cc27d802f222619ec6d28e550e4d00be0f6800102ba00cc27d84dd0842017c09386a90d5604cc0178c2d0e49017e0f680010066017c242872680bf07b400080050e4600cc033805f07361c7a02fc00503da0004019872300ce3dec02f88df084e1cf2033c4fb1b5619ec3908da50945017e0a8834509da01cc06b81ed16d900ce0f6815a806307b400080050e4500be019842d00f9008e011800b0bfd00160028b35005e3bc421a80bf00223562017c005028d00b60008720800b0014077402380161d42002c00501ca1caa002c0230e5200c410a800502a5008e0118005204a2cd423b826500a24254216819b00fa05cc3d44023800a2cd402f85fb098211dc81281771e0209840cd8050800b2cd42998001004609940188355000a1c72011c5330eee017a00ecc5f01fa349c5e880231a560fbc1f68d1d1a4601b4184802f0b22164c3078d2707ae0e5419786210b2e348c608801d018a01fc2c080671a32427401681390141019e16182b71a52346c21983a680af158c001856a808728bc07140358a5a14bc25384a9087a177c1154031966a031a001c003006200d41eb80670e5100d62af80030062015c0378043006a1c8401e872d0e36119406a86f71b621c7c038872680df00c40218003006a1caa02bc03100060f5c02b873d00cf004c1d5803480af010c38b803587ae0004009808502aa0302018c541006a247400183d7006236c4009855f007a150401a891b00ae23f448c8071122100c62a080350006157c46a891b1232247c01887c080cb078c09d820880870eac003404188d21e52018c1cb021d0046000815c800709bc001801121c60572008d0e300010036340823e800700c4001800d01ee03e42f6800107da0fbc032855f007a019c1b382b70081003613790e30062000c13783ed00021b4472080648007157c01e826f00de3924001811302be004400680430122029c100823e8007405c80c8507000501be13790e31bbd010603a8137143203a43ac403184de17b4020803120320442018c26f008201bc0d184931bfa3d0c71f80db0972063c51e80ab017e2e840188bde80df17b42af8001018e1cb437b872b04a2020439381cb023101962a0806e808309bc0208523021a019436884c1098e024a032c5ed0002010413785070c2e116411f84d100ca40bc1f940658a8200d408040418abe03ac020803d00c903ae72481031c7e09047a190870bda157c89180eb07e60c8415c80f100ea290c5228a49148e222c23e80f280eb01d46238c4b06e63112078c2bf028903ae84380070101036e16482c707e502763a3800b0f01022e1e3816480a3253c04e8725128224d4000808500a203ac3468e3b12a6022c4aa805d120a40a44938db10f92254406d894c80a3022c4aa859f00a10276045895500ba2414392811b000217b446e812f1269022e045809d0d1a1c9459a80eb92a6295c794405180a224d204ec9351b4a027413288dd04ce1f2471d80eb120a0b4483883d1095a0efc06681b5011503ae6d2809d04ca237413387c902f6098430c894d1caa19141e282d712820144392408b80021c92028c951129e022c4aa805112a609dc213894c811723c44a7808b00ba00046d889050f92447c33185d9060217b446e408b87ae0004009802921c50146072872480430144397401f81161cba00dc01d186e007c00d80f1172a03ac102820300423b4c7a586f11b5e1bca075c01f003603c45ca80eb0d8e062c45b8d6c81e303ac00f818d19bd03ae075801f19be081408f81fe81d7000439140e388ca0b4424083c301ea0c9c0619029061e0f841f2816300d603c2067c20b0df9031e00086fc817f06543ce895e817302e451283c1143102e61e383c314e102de1608742815f140c19f8ac70d1a14bc21b843b1ded012e0258ded1a9d01d605780e280b712fc03a40298052016a016c0c5005900fe01f857a8153094c1af409f986e07cc6ad4099875a0d147b982bf06c901de1d5804880eb13141a2809880cf141c721404d95b640641b182010152405a023c507036500fe01f8db10f8d00fe4a28723007e011c129804d0252236a026c2410e46000420589b6808f))) (q (q (ReplayFast.packedGroup 6 0x11c00483d70032005c01080230012011c00c80210a8224e40018057001a265c8448302803324e4001805700321dac2148a6680330bfc1eb893900ae009403787a3008a1de471185d700321d3c34f80550aea3a843ca4025875600bc03b4023807a010a010c03110b5003600188071f96299a004c009001a36c43e68009001a0084120805d1272015c03588e1128a242404d83c3037639940204021808e00dc02b400d92ae015c00c895f1272015c7b8868d1b4a258c24284a31289002602b857b001a0024137803112720174019801901ce0084011852f0d1a38ec03080cd0e7602b449c80570dfa1de4111876080470024137805d00ae438c0158055010d0086001876a801b24e4004805d0066015c2bd8003003e094c08d80270c760f940118021132e00343a540238152034425380350771003602a89bc801315ec49c813100ae00343d18a8d0002019c00c88871ada002423484df011a095c4e4400d8af624e409880571256006405740098006299c50480551595000e006805709c2008c0018aab00320994296868d1b4a38b44ab40038006008c00680570012258a011c05d00ae000c00c8f4d0d1a38ec031400d80ae006401280570006138400689af00ba14b44c490a30d1900360128023019a09bc018802d03c20032016c00100ae000c270852d0d1a38ec02e8781067a01ec3b04025804603340128003005a0f5c027402d805a43940a0406392720cf403d8908804b000c02b89af004a2722011c939067a015c00184e10a5a1a3471d8f4500f60f144b1800b80ba2422001ccc300ae0d44011800300de0382001c01700063f2c13780290015008e02b80191986257c0238f710d1a008c00b8fcb13ee0984005893902462382011c96306a2015c01187288057015c01586fd0ef21c8c3b084e30f022b9402b4061877641241688a1880ab3aec164805480bf15fc02cc2c517d50136026801680a30f5c1d7806e806f00646b6402580320f1401380090d3e269a011c023006e0064012805102161f34710800080a31714000404b808e356a01bc023006e00e402588e0806f008c06f89131eb61a346d280191c5a042c550402380b224ec02f8f5b0d1a369427080010a8210a401c805113160bf401188d108da00dc2f8829b1e4d008e1a9802280bf244c01c899880b324ec214800100a20bf4047801921ca0334485891d029223dc1a9806103ba1f3a028c54107ae0f14027c0671b39012e7488276808700a400f40418c621a6410e403d802e000c1d580628077011c1fa401984a6094402c86fd0482425c37b90e521c610340668261007a020c0ee869f0aea3c643bf804104a6094402c86fd0482425c37b803d0106077434f85751e32439406c806501ae00648718105019a103401d83d11ce611ac3b487750ebe0eac15a838c807b094c01e872e80831524320869f21fe1dfa01ec05900e200ee02c82410076102c87190e501f610ba01dc2511db900de2a18ebd1362272c37186e1133226fc51b812c806b37bc01a401f803e017a015c4650081007e005801f008e3f2c397401f8e2e091c395826502161ca2005c03700161c8c01580030e2e091c6b6801f010a1bdc1238d6d147a34ac0e58728806f1bdc38b82470e56014435580370e4d00ae39787170dee091c034868d1ee21caa005c729001600f438b83d700ce091c232804b06f21af435f893f0d2a1a3434b84ab0c0a192471d857700761d8c193802a80771bdc5b480b2801700f438b83d700ce1194123804b0d7a1afc49f87550956002c2cc88870dee00ec38f403d807a013c2328717048e0de434a868d0d2e171c3248e3b0aee010c37b81cb01ba030c3584043809e148c2498db1012a1c7c16586470eb604fc3c1403d8a820f5c38b824706f21a5434686970c0a192471d8577009e00f4005809d0f1a1ab4357802b8056010a02ac4f1054a04f402a836480e309bc00b406982d609a42468546804f0b6c2ba821c802f000c762800321aa1564013801707ae004c39440178006435400383d70a46156425c802700261c7c38b872b184a36046bc837306ea0e646b98c510e3a0adc00b4063809a0fd2018c26f004f009c0018df5004e000c0e9831d174a03e4018814f014900c607386f6804f141c2bd803100ba039c390871b0e4e009c39540318a0e00c428380630e3e094c87182570aa235b2029c10721c500ce05c8a930eba29e2017c05306e236640178d7f01fe04241fa8cc9210a2fb44a3801b00d23dec66480c90b06085c6ad402f80a609840388001003a0bf4019802f05aa099407b81b511b5007686a83f501ee0074639407184c24354029802f01ee31cc00e872280a70f5c08f857e8043014c4c489a3135e137c2348ae4800b0014010404f800a013a037c005022d01b6002894880d700141cf4067800a159a031c005125d017e002872c80b700143e84057800a2582029c005138d007e002825e803b02d45b4801d15b6029c02d83ab010a034a00ec0fd17da0dc400e805307e20e0c6c58219016e361200ecd7f019a007400f80111ab5007602b83eb07de03f4066800103da36645f68c37052e01fc062818f057e0074797806b0356028c7db8b3280af0fbc06680bd1ada027c0674053808e364a026c3af000603fc04b4047800a015a01ec74100161d8201dc2c5057201e40028063007a) (ReplayFast.packedGroup 3 0xba012c01f002b0034007801500b215ea011c00b0031008600d8103003e0bf402481a6803f011c2bf401b8036011c0ef401b8002095c023805f0031005600a8568803300fc46d8003128e01b42b4801b00321f74499894b049a19a43468e3b0a32288448186d3092a032c4a14019849a19a43468dcd1c7612cc0858a988023002c00f400d808e03b2005c00b0022012a005c04700a6095c0f0800b04120634076805f1e8e1c8a005c257000605dc6f58d2b04d6072c0a1825700b6011c01b4009805201ba001c0090006246c006800b07ae1ca4000806f00a60eac01d400d91c2002c49c805712c600e4394400b8016)) (q (ReplayFast.packedGroup 2 0x141eb8013009a0142003c005000e0b141fa4007800e00141eb80f701620fac07f801c800f00141f583d7000e3efc0044007800a0fac1eb80171f7e01ba002c11f001a008c02380050036001c00786ff0112002c87c4007800e15a402c400d803e008a002c01b001a005401080250032069c117820d000a) (ReplayFast.packedGroup 0 0x22000c0238005000e0fdc1f8800100a6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23821 : (runProg 6 (evenMask 217) (s23821,get4 s23821 0) p23821).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z141 := (m.pinC 3 0 (by decide))
  have Z142 := (m.pinC 3 1 (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z163 := (m.upC 3 1 [2, 35] (by decide))
  have Z167 := (m.upC 3 1 [1, 35] (by decide))
  have Z170 := (m.upC 3 1 [7, 35] (by decide))
  have Z172 := (m.upC 3 1 [11, 35] (by decide))
  have Z173 := (m.upC 3 1 [19, 35] (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z193 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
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
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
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
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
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
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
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
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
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
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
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
  have Z3753 := (m.bitC 46 2 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3989 := (m.poolC true [13, 26] [1] 0 0 (by decide))
  have Z3991 := (m.poolC true [13, 26] [2] 0 0 (by decide))
  have Z4001 := (m.poolC true [13, 37] [1] 0 0 (by decide))
  have Z4003 := (m.poolC true [13, 37] [2] 0 0 (by decide))
  have Z4005 := (m.poolC true [13, 38] [1] 0 0 (by decide))
  have Z4021 := (m.poolC true [13, 47] [1] 0 0 (by decide))
  have Z4025 := (m.poolC true [13, 49] [1] 0 0 (by decide))
  have Z4027 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4037 := (m.poolC true [13, 59] [1] 0 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4249 := (m.poolC true [22, 62] [1] 0 0 (by decide))
  have Z4273 := (m.poolC true [25, 41] [1] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [1] 0 0 (by decide))
  have Z4329 := (m.poolC true [26, 41] [1] 0 0 (by decide))
  have Z4333 := (m.poolC true [26, 42] [1] 0 0 (by decide))
  have Z4337 := (m.poolC true [26, 44] [1] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [2] 0 0 (by decide))
  have Z4341 := (m.poolC true [26, 47] [1] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [2] 0 0 (by decide))
  have Z4349 := (m.poolC true [26, 50] [1] 0 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [2] 0 0 (by decide))
  have Z4357 := (m.poolC true [26, 59] [1] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4365 := (m.poolC true [26, 62] [1] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4409 := (m.poolC true [28, 59] [1] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [2] 0 0 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4611 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4633 := (m.poolC true [44, 55] [1] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [1] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [22, 37, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [22, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 38, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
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
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6125 := (m.poolC false [9, 27] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6449 := (m.poolC false [23, 27] [48] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6661 := (m.poolC false [39, 46] [48] 0 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h27 h32 h46 h64 h78 h79 h86 h91 h96 h100 h109 h110 h111 h115 h120 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u67 := (R u100 (R u68 Z163 68) 100)
  have u66 := (R u100 (R u68 Z167 68) 100)
  have u72 := (R u100 (R u68 Z170 68) 100)
  have u76 := (R u100 (R u68 Z172 68) 100)
  have u84 := (R u100 (R u68 Z173 68) 100)
  have u22 := (R u86 Z1076 86)
  have u92 := (R (R (R (R (R Z1445 u76 76) u84 84) u91 91) u96 96) u124 124)
  have u36 := (R u100 Z1818 100)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s23821 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z5266,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1320,(R (R Z5699 u115 115) u124 124),Z1320,Z1320⟩,⟨(R u121 (R u117 Z2538 117) 121),(R (R Z7078 u46 46) u110 110),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3675⟩,⟨⟨(R u1 Z395 1),Z5366,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u32 Z1617 32),(R Z5803 u120 120),(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨(R u53 Z2809 53),Z7417,(R u53 Z2809 53),(R u53 Z2809 53)⟩,Z3861⟩,⟨⟨(R u79 Z739 79),(R (R (R Z5456 u27 27) u91 91) u109 109),(R u79 Z739 79),(R u79 Z739 79)⟩,⟨Z1978,Z6130,Z1978,Z1978⟩,⟨(R u57 Z3010 57),(R Z7641 u92 92),(R u57 Z3010 57),(R u57 Z3010 57)⟩,(R Z4787 u78 78)⟩,⟨⟨(R u86 Z1104 86),Z5533,(R u86 Z1104 86),(R u86 Z1104 86)⟩,⟨Z2219,(R Z6747 u64 64),Z2219,Z2219⟩,⟨Z3353,(R (R Z7795 u64 64) u111 111),Z3353,Z3353⟩,(R (R (R Z4879 u78 78) u109 109) u120 120)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z5291 u109 109),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1459,(R Z5725 u109 109),Z1459,Z1459⟩,⟨Z2666,(R (R Z7133 u46 46) u110 110),Z2666,Z2666⟩,Z3727⟩,⟨⟨Z462,(R Z5386 u120 120),Z462,Z462⟩,⟨(R Z1736 u36 36),(R (R (R Z5828 u109 109) u115 115) u120 120),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R Z2883 u64 64),Z7447,(R Z2883 u64 64),(R Z2883 u64 64)⟩,Z3883⟩,⟨⟨(R u1 Z814 1),(R (R Z5472 u27 27) u91 91),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z2030,Z6350,Z2030,Z2030⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7677 u64 64),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩,(R (R (R (R Z4805 u27 27) u78 78) u91 91) u109 109)⟩,⟨⟨(R u86 Z1127 86),Z5553,(R u86 Z1127 86),(R u86 Z1127 86)⟩,⟨Z2261,(R Z6837 u92 92),Z2261,Z2261⟩,⟨Z3427,(R (R Z7852 u64 64) u111 111),Z3427,Z3427⟩,(R (R (R Z4898 u78 78) u120 120) u124 124)⟩⟩,⟨⟨⟨(R u65 Z212 65),(R (R Z5313 u27 27) u91 91),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1500,(R Z5753 u109 109),Z1500,Z1500⟩,⟨(R u53 Z2728 53),(R (R Z7198 u46 46) u110 110),(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3762⟩,⟨⟨(R u4 Z557 4),Z5407,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u100 (R u68 Z1859 68) 100),Z5852,(R u100 (R u68 Z1859 68) 100),(R u100 (R u68 Z1859 68) 100)⟩,⟨(R u121 Z2934 121),(R Z7478 u64 64),(R u121 Z2934 121),(R u121 Z2934 121)⟩,Z4249⟩,⟨⟨(R (R Z914 u66 66) u84 84),(R (R Z5488 u27 27) u91 91),(R (R Z914 u66 66) u84 84),(R (R Z914 u66 66) u84 84)⟩,⟨(R u57 Z2100 57),(R (R Z6530 u64 64) u92 92),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3211,(R (R Z7704 u64 64) u92 92),Z3211,Z3211⟩,(R Z4838 u78 78)⟩,⟨⟨Z1178,Z5576,Z1178,Z1178⟩,⟨Z2402,Z6934,Z2402,Z2402⟩,Z3503,(R (R Z5212 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u79 Z322 79),(R Z5332 u109 109),(R u79 Z322 79),(R u79 Z322 79)⟩,⟨Z1553,(R (R Z5780 u115 115) u124 124),Z1553,Z1553⟩,⟨(R u117 Z2752 117),(R Z7347 u92 92),(R u117 Z2752 117),(R u117 Z2752 117)⟩,Z3826⟩,⟨⟨Z655,(R (R (R Z5427 u27 27) u91 91) u120 120),Z655,Z655⟩,⟨(R Z1919 u109 109),Z5962,(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u57 Z2952 57),(R Z7567 u92 92),(R u57 Z2952 57),(R u57 Z2952 57)⟩,(R Z4409 u124 124)⟩,⟨⟨(R u4 Z987 4),(R (R (R Z5504 u27 27) u91 91) u120 120),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z2178,(R (R (R Z6690 u46 46) u110 110) u111 111),Z2178,Z2178⟩,⟨(R (R Z3311 u120 120) u124 124),(R (R Z7737 u46 46) u110 110),(R (R Z3311 u120 120) u124 124),(R (R Z3311 u120 120) u124 124)⟩,(R (R Z4855 u78 78) u120 120)⟩,⟨⟨(R u121 Z1268 121),Z5671,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R (R Z2475 u46 46) u64 64),(R (R Z6997 u46 46) u110 110),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3596,(R Z5231 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z5276,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z1336 u92 92),(R Z5704 u120 120),(R Z1336 u92 92),(R Z1336 u92 92)⟩,⟨Z2576,Z7087,Z2576,Z2576⟩,Z3689⟩,⟨⟨(R u65 Z418 65),Z5372,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R u32 Z1628 32) u64 64),(R (R Z5811 u120 120) u124 124),(R (R u32 Z1628 32) u64 64),(R (R u32 Z1628 32) u64 64)⟩,⟨(R u53 Z2819 53),(R (R Z7430 u46 46) u110 110),(R u53 Z2819 53),(R u53 Z2819 53)⟩,Z3866⟩,⟨⟨(R u79 Z748 79),(R (R (R Z5460 u27 27) u91 91) u120 120),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1986,(R (R Z6218 u46 46) u110 110),Z1986,Z1986⟩,⟨Z3060,(R Z7649 u111 111),Z3060,Z3060⟩,(R (R Z4791 u78 78) u109 109)⟩,⟨⟨(R u86 Z1110 86),(R Z5538 u120 120),(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨Z2235,Z6787,Z2235,Z2235⟩,⟨Z3372,(R (R (R Z7827 u46 46) u110 110) u111 111),Z3372,Z3372⟩,(R Z4883 u78 78)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z5297,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1471,(R Z5730 u109 109),Z1471,Z1471⟩,⟨Z2673,Z7140,Z2673,Z2673⟩,Z3735⟩,⟨⟨(R (R (R Z488 u66 66) u76 76) u78 78),(R (R Z5392 u109 109) u115 115),(R (R (R Z488 u66 66) u76 76) u78 78),(R (R (R Z488 u66 66) u76 76) u78 78)⟩,⟨Z1765,(R (R Z5833 u109 109) u120 120),Z1765,Z1765⟩,⟨(R u57 Z2918 57),(R Z7452 u64 64),(R u57 Z2918 57),(R u57 Z2918 57)⟩,(R (R (R Z3989 u27 27) u78 78) u91 91)⟩,⟨⟨(R u1 Z825 1),(R (R (R Z5476 u27 27) u91 91) u115 115),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z2040,Z6394,Z2040,Z2040⟩,⟨(R (R Z3179 u46 46) u64 64),(R (R Z7683 u46 46) u110 110),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩,(R (R (R (R Z4809 u27 27) u78 78) u91 91) u120 120)⟩,⟨⟨Z1135,Z5558,Z1135,Z1135⟩,⟨(R Z2268 u36 36),(R Z6845 u111 111),(R Z2268 u36 36),(R Z2268 u36 36)⟩,Z3458,(R (R Z5193 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u65 Z219 65),(R (R Z5318 u27 27) u91 91),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1506,Z5759,Z1506,Z1506⟩,⟨(R u53 Z2735 53),(R (R (R Z7244 u46 46) u92 92) u110 110),(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3778⟩,⟨⟨(R u4 Z564 4),(R (R Z5412 u120 120) u124 124),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u100 (R u68 Z1864 68) 100),(R Z5858 u120 120),(R u100 (R u68 Z1864 68) 100),(R u100 (R u68 Z1864 68) 100)⟩,⟨(R u121 Z2939 121),(R (R (R Z7485 u46 46) u64 64) u110 110),(R u121 Z2939 121),(R u121 Z2939 121)⟩,(R (R Z4329 u27 27) u91 91)⟩,⟨⟨(R Z941 u27 27),(R (R Z5492 u27 27) u91 91),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R u121 Z2119 121),(R (R Z6614 u46 46) u110 110),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R Z3234 u64 64),(R (R Z7715 u92 92) u111 111),(R Z3234 u64 64),(R Z3234 u64 64)⟩,(R Z4842 u78 78)⟩,⟨⟨Z1182,(R Z5583 u120 120),Z1182,Z1182⟩,⟨Z2407,Z6964,Z2407,Z2407⟩,Z3550,(R (R Z5216 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u4 Z339 4),Z5338,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1568,(R Z5786 u124 124),Z1568,Z1568⟩,⟨(R u53 Z2758 53),(R Z7361 u64 64),(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z3830⟩,⟨⟨Z663,(R (R Z5443 u27 27) u91 91),Z663,Z663⟩,⟨Z1947,Z5990,Z1947,Z1947⟩,⟨(R u57 Z2956 57),(R Z7578 u92 92),(R u57 Z2956 57),(R u57 Z2956 57)⟩,(R Z4611 u124 124)⟩,⟨⟨(R u53 Z1036 53),(R (R Z5508 u27 27) u91 91),(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨(R Z2185 u110 110),(R (R (R Z6700 u46 46) u64 64) u110 110),(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨(R (R (R Z3315 u96 96) u120 120) u124 124),(R Z7762 u64 64),(R (R (R Z3315 u96 96) u120 120) u124 124),(R (R (R Z3315 u96 96) u120 120) u124 124)⟩,(R Z4862 u78 78)⟩,⟨⟨(R u121 Z1280 121),(R Z5677 u124 124),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2497,(R (R Z7023 u46 46) u110 110),Z2497,Z2497⟩,Z3619,Z5248⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z5280 u115 115),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u32 Z1405 32),Z5716,(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨Z2607,(R (R Z7114 u46 46) u110 110),Z2607,Z2607⟩,Z3707⟩,⟨⟨(R u65 Z427 65),(R Z5378 u120 120),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R u32 Z1632 32) u64 64),(R Z5815 u124 124),(R (R u32 Z1632 32) u64 64),(R (R u32 Z1632 32) u64 64)⟩,⟨(R u117 Z2846 117),(R Z7434 u92 92),(R u117 Z2846 117),(R u117 Z2846 117)⟩,Z3875⟩,⟨⟨(R (R u79 Z756 79) u111 111),(R (R Z5464 u27 27) u91 91),(R (R u79 Z756 79) u111 111),(R (R u79 Z756 79) u111 111)⟩,⟨Z2003,Z6270,Z2003,Z2003⟩,⟨(R Z3073 u64 64),(R (R Z7656 u46 46) u110 110),(R Z3073 u64 64),(R Z3073 u64 64)⟩,(R (R Z4795 u78 78) u120 120)⟩,⟨⟨(R u86 Z1117 86),Z5542,(R u86 Z1117 86),(R u86 Z1117 86)⟩,⟨(R Z2240 u111 111),(R Z6792 u64 64),(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨Z3385,(R (R Z7838 u46 46) u110 110),Z3385,Z3385⟩,(R Z4888 u78 78)⟩⟩,⟨⟨⟨(R u1 Z176 1),Z5301,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1478,(R Z5738 u115 115),Z1478,Z1478⟩,⟨Z2681,(R (R Z7159 u46 46) u110 110),Z2681,Z2681⟩,Z3741⟩,⟨⟨(R (R Z514 u15 15) u27 27),(R Z5396 u109 109),(R (R Z514 u15 15) u27 27),(R (R Z514 u15 15) u27 27)⟩,⟨(R Z1789 u36 36),(R Z5838 u115 115),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u57 Z2926 57),(R Z7460 u64 64),(R u57 Z2926 57),(R u57 Z2926 57)⟩,(R Z4005 u78 78)⟩,⟨⟨Z859,(R (R Z5480 u27 27) u91 91),Z859,Z859⟩,⟨Z2058,(R Z6449 u92 92),Z2058,Z2058⟩,⟨(R Z3183 u46 46),(R (R (R Z7693 u46 46) u92 92) u110 110),(R Z3183 u46 46),(R Z3183 u46 46)⟩,(R Z4814 u78 78)⟩,⟨⟨Z1152,(R (R Z5563 u109 109) u124 124),Z1152,Z1152⟩,⟨(R u100 Z2279 100),(R (R Z6870 u46 46) u110 110),(R u100 Z2279 100),(R u100 Z2279 100)⟩,Z3472,Z5198⟩⟩,⟨⟨⟨(R Z251 u22 22),(R (R (R Z5323 u27 27) u91 91) u120 120),(R Z251 u22 22),(R Z251 u22 22)⟩,⟨(R u32 Z1513 32),(R (R Z5765 u109 109) u124 124),(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨(R u117 Z2740 117),(R Z7264 u64 64),(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3786⟩,⟨⟨Z609,(R (R Z5419 u27 27) u91 91),Z609,Z609⟩,⟨(R u53 Z1885 53),(R (R Z5864 u115 115) u120 120),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u121 Z2944 121),Z7510,(R u121 Z2944 121),(R u121 Z2944 121)⟩,(R (R Z4341 u27 27) u91 91)⟩,⟨⟨(R (R (R Z969 u67 67) u91 91) u115 115),(R (R (R Z5496 u27 27) u91 91) u124 124),(R (R (R Z969 u67 67) u91 91) u115 115),(R (R (R Z969 u67 67) u91 91) u115 115)⟩,⟨Z2136,Z6646,Z2136,Z2136⟩,⟨Z3244,(R (R (R Z7723 u46 46) u92 92) u110 110),Z3244,Z3244⟩,(R (R Z4846 u78 78) u124 124)⟩,⟨⟨(R Z1205 u22 22),(R Z5658 u115 115),(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨Z2415,(R (R Z6978 u46 46) u110 110),Z2415,Z2415⟩,Z3564,(R (R Z5220 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u4 Z346 4),Z5356,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u79 Z1599 79),(R (R Z5792 u109 109) u120 120),(R u79 Z1599 79),(R u79 Z1599 79)⟩,⟨(R u117 Z2785 117),(R (R Z7393 u46 46) u110 110),(R u117 Z2785 117),(R u117 Z2785 117)⟩,Z3837⟩,⟨⟨(R Z675 u46 46),(R (R Z5448 u27 27) u91 91),(R Z675 u46 46),(R Z675 u46 46)⟩,⟨Z1963,(R (R Z6014 u46 46) u110 110),Z1963,Z1963⟩,⟨(R u121 Z2980 121),(R Z7604 u64 64),(R u121 Z2980 121),(R u121 Z2980 121)⟩,Z4649⟩,⟨⟨(R u53 Z1043 53),(R Z5524 u109 109),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z2189,Z6719,Z2189,Z2189⟩,⟨Z3323,(R (R Z7772 u46 46) u110 110),Z3323,Z3323⟩,(R Z4867 u78 78)⟩,⟨⟨Z1299,(R (R Z5684 u109 109) u124 124),Z1299,Z1299⟩,⟨(R (R Z2501 u110 110) u111 111),(R Z7042 u92 92),(R (R Z2501 u110 110) u111 111),(R (R Z2501 u110 110) u111 111)⟩,Z3635,(R Z5253 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u67 67),(R Z5285 u109 109),(R (R (R u65 Z34 65) u66 66) u67 67),(R (R (R u65 Z34 65) u66 66) u67 67)⟩,⟨(R u32 Z1413 32),(R Z5721 u120 120),(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨Z2623,(R (R (R Z7124 u46 46) u92 92) u110 110),Z2623,Z2623⟩,Z3716⟩,⟨⟨Z440,(R Z5382 u109 109),Z440,Z440⟩,⟨(R u65 Z1703 65),(R Z5822 u109 109),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2871,(R (R Z7441 u92 92) u111 111),Z2871,Z2871⟩,Z3879⟩,⟨⟨(R u32 Z772 32),(R (R (R Z5468 u27 27) u91 91) u115 115),(R u32 Z772 32),(R u32 Z772 32)⟩,⟨(R Z2025 u111 111),(R Z6306 u92 92),(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨(R u57 (R u53 Z3110 53) 57),(R (R Z7663 u46 46) u110 110),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩,(R (R (R Z4801 u27 27) u78 78) u91 91)⟩,⟨⟨(R u86 Z1122 86),(R Z5548 u124 124),(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨Z2245,(R (R Z6825 u46 46) u110 110),Z2245,Z2245⟩,⟨Z3417,(R (R (R Z7845 u46 46) u64 64) u110 110),Z3417,Z3417⟩,(R Z4892 u78 78)⟩⟩,⟨⟨⟨(R u65 Z202 65),(R Z5306 u115 115),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1496,(R Z5748 u120 120),Z1496,Z1496⟩,⟨(R u53 Z2722 53),(R (R Z7171 u64 64) u111 111),(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3758⟩,⟨⟨(R u4 Z548 4),Z5402,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u100 (R u68 Z1851 68) 100),(R (R Z5847 u120 120) u124 124),(R u100 (R u68 Z1851 68) 100),(R u100 (R u68 Z1851 68) 100)⟩,⟨(R u121 Z2930 121),(R Z7473 u64 64),(R u121 Z2930 121),(R u121 Z2930 121)⟩,(R (R Z4037 u78 78) u124 124)⟩,⟨⟨(R Z887 u22 22),(R (R (R (R Z5484 u27 27) u91 91) u109 109) u120 120),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z2083,Z6486,Z2083,Z2083⟩,⟨Z3206,(R Z7699 u92 92),Z3206,Z3206⟩,(R Z4819 u78 78)⟩,⟨⟨Z1162,Z5571,Z1162,Z1162⟩,⟨(R Z2318 u46 46),(R (R Z6882 u64 64) u111 111),(R Z2318 u46 46),(R Z2318 u46 46)⟩,Z3493,Z5207⟩⟩,⟨⟨⟨Z281,Z5328,Z281,Z281⟩,⟨Z1533,(R Z5774 u115 115),Z1533,Z1533⟩,⟨(R u117 Z2745 117),(R (R (R Z7289 u46 46) u64 64) u110 110),(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3801⟩,⟨⟨(R u79 Z639 79),(R (R (R Z5423 u27 27) u91 91) u109 109),(R u79 Z639 79),(R u79 Z639 79)⟩,⟨(R u117 Z1903 117),(R (R Z5869 u120 120) u124 124),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u57 Z2948 57),Z7529,(R u57 Z2948 57),(R u57 Z2948 57)⟩,(R (R (R Z4357 u27 27) u91 91) u124 124)⟩,⟨⟨(R u4 Z980 4),(R (R (R (R Z5500 u27 27) u91 91) u115 115) u124 124),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R Z2157 u46 46),(R (R Z6673 u46 46) u110 110),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R Z3260 u111 111),(R (R (R Z7728 u46 46) u92 92) u110 110),(R Z3260 u111 111),(R Z3260 u111 111)⟩,(R Z4850 u78 78)⟩,⟨⟨(R u57 Z1244 57),Z5666,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2459,(R Z6986 u92 92),Z2459,Z2459⟩,Z3591,Z5226⟩⟩,⟨⟨⟨(R u4 Z353 4),Z5362,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u32 Z1609 32),(R Z5798 u120 120),(R u32 Z1609 32),(R u32 Z1609 32)⟩,⟨(R u117 (R u86 Z2789 86) 117),Z7402,(R u117 (R u86 Z2789 86) 117),(R u117 (R u86 Z2789 86) 117)⟩,Z3854⟩,⟨⟨(R u79 Z733 79),(R (R Z5452 u27 27) u91 91),(R u79 Z733 79),(R u79 Z733 79)⟩,⟨(R Z1974 u110 110),(R (R Z6086 u46 46) u110 110),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨Z2999,(R Z7633 u92 92),Z2999,Z2999⟩,(R Z4774 u78 78)⟩,⟨⟨(R u117 Z1062 117),(R Z5529 u124 124),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z2207,Z6739,Z2207,Z2207⟩,⟨Z3339,(R Z7790 u64 64),Z3339,Z3339⟩,(R (R Z4872 u78 78) u120 120)⟩,⟨⟨Z1310,(R Z5694 u120 120),Z1310,Z1310⟩,⟨(R Z2505 u111 111),(R Z7071 u92 92),(R Z2505 u111 111),(R Z2505 u111 111)⟩,Z3645,Z5259⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z5268,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1322,(R Z5700 u115 115),Z1322,Z1322⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z7079 u111 111),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3677⟩,⟨⟨(R u1 Z398 1),(R Z5369 u120 120),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u32 Z1618 32),(R Z5804 u124 124),(R u32 Z1618 32),(R u32 Z1618 32)⟩,⟨(R u53 Z2810 53),(R (R Z7419 u46 46) u110 110),(R u53 Z2810 53),(R u53 Z2810 53)⟩,Z3862⟩,⟨⟨(R u79 Z742 79),(R (R Z5457 u27 27) u91 91),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1981,Z6146,Z1981,Z1981⟩,⟨(R u57 Z3011 57),(R (R Z7642 u64 64) u92 92),(R u57 Z3011 57),(R u57 Z3011 57)⟩,(R Z4788 u78 78)⟩,⟨⟨(R u86 Z1105 86),(R Z5534 u109 109),(R u86 Z1105 86),(R u86 Z1105 86)⟩,⟨Z2224,(R (R Z6775 u46 46) u110 110),Z2224,Z2224⟩,⟨Z3355,(R (R Z7813 u46 46) u110 110),Z3355,Z3355⟩,(R (R (R Z4880 u78 78) u109 109) u124 124)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z5294 u120 120),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1464,(R (R Z5727 u109 109) u115 115),Z1464,Z1464⟩,⟨Z2667,(R Z7134 u111 111),Z2667,Z2667⟩,Z3729⟩,⟨⟨Z464,(R Z5387 u124 124),Z464,Z464⟩,⟨(R u100 Z1752 100),(R (R (R Z5829 u109 109) u115 115) u124 124),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u57 Z2914 57),(R (R Z7449 u46 46) u110 110),(R u57 Z2914 57),(R u57 Z2914 57)⟩,Z3884⟩,⟨⟨(R u1 Z817 1),(R (R (R Z5473 u27 27) u91 91) u109 109),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z2032,Z6374,Z2032,Z2032⟩,⟨(R u121 (R u117 Z3142 117) 121),(R (R Z7678 u46 46) u110 110),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩,(R (R (R Z4806 u27 27) u78 78) u91 91)⟩,⟨⟨Z1129,(R Z5555 u120 120),Z1129,Z1129⟩,⟨(R Z2264 u36 36),(R (R Z6838 u64 64) u92 92),(R Z2264 u36 36),(R Z2264 u36 36)⟩,Z3430,(R (R Z4900 u78 78) u120 120)⟩⟩,⟨⟨⟨(R u65 Z213 65),(R (R Z5315 u27 27) u91 91),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u32 Z1501 32),(R Z5756 u115 115),(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨(R u53 Z2729 53),Z7200,(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3763⟩,⟨⟨(R u4 Z560 4),(R (R Z5408 u115 115) u120 120),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u100 (R u68 Z1860 68) 100),(R (R Z5854 u115 115) u124 124),(R u100 (R u68 Z1860 68) 100),(R u100 (R u68 Z1860 68) 100)⟩,⟨(R u121 Z2936 121),(R Z7482 u64 64),(R u121 Z2936 121),(R u121 Z2936 121)⟩,Z4273⟩,⟨⟨Z917,(R (R (R Z5489 u27 27) u91 91) u115 115),Z917,Z917⟩,⟨(R u57 Z2102 57),Z6546,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3231,(R (R (R Z7708 u46 46) u92 92) u110 110),Z3231,Z3231⟩,(R Z4839 u78 78)⟩,⟨⟨Z1179,(R (R Z5578 u115 115) u124 124),Z1179,Z1179⟩,⟨Z2403,(R Z6935 u92 92),Z2403,Z2403⟩,Z3505,(R (R Z5213 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u79 Z327 79),Z5334,(R u79 Z327 79),(R u79 Z327 79)⟩,⟨(R u32 Z1555 32),(R Z5781 u115 115),(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨(R u53 Z2754 53),(R (R (R Z7349 u46 46) u92 92) u110 110),(R u53 Z2754 53),(R u53 Z2754 53)⟩,Z3827⟩,⟨⟨Z657,(R (R (R Z5428 u27 27) u91 91) u124 124),Z657,Z657⟩,⟨Z1924,Z5966,Z1924,Z1924⟩,⟨(R u57 Z2953 57),(R (R Z7574 u46 46) u110 110),(R u57 Z2953 57),(R u57 Z2953 57)⟩,(R Z4411 u124 124)⟩,⟨⟨(R u4 Z989 4),(R (R (R Z5505 u27 27) u91 91) u120 120),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z2182,(R (R Z6694 u46 46) u110 110),Z2182,Z2182⟩,⟨(R (R (R Z3312 u96 96) u120 120) u124 124),(R (R Z7744 u46 46) u110 110),(R (R (R Z3312 u96 96) u120 120) u124 124),(R (R (R Z3312 u96 96) u120 120) u124 124)⟩,(R Z4858 u78 78)⟩,⟨⟨(R u121 Z1270 121),Z5673,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R Z2477 u46 46) u64 64),(R (R Z7005 u46 46) u110 110),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3613,(R Z5232 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z5277 u109 109),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1337 u92 92),(R Z5705 u124 124),(R Z1337 u92 92),(R Z1337 u92 92)⟩,⟨Z2581,(R Z7107 u92 92),Z2581,Z2581⟩,Z3690⟩,⟨⟨(R u65 Z421 65),Z5373,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R u32 Z1629 32) u64 64),(R Z5812 u120 120),(R (R u32 Z1629 32) u64 64),(R (R u32 Z1629 32) u64 64)⟩,⟨(R u53 Z2820 53),(R Z7431 u111 111),(R u53 Z2820 53),(R u53 Z2820 53)⟩,Z3868⟩,⟨⟨(R (R u79 Z753 79) u111 111),(R (R (R Z5461 u27 27) u91 91) u124 124),(R (R u79 Z753 79) u111 111),(R (R u79 Z753 79) u111 111)⟩,⟨Z1995,Z6226,Z1995,Z1995⟩,⟨Z3061,Z7650,Z3061,Z3061⟩,(R Z4792 u78 78)⟩,⟨⟨(R u86 Z1113 86),(R Z5539 u124 124),(R u86 Z1113 86),(R u86 Z1113 86)⟩,⟨(R Z2236 u111 111),(R (R Z6789 u46 46) u110 110),(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨Z3373,(R (R (R Z7829 u46 46) u64 64) u110 110),Z3373,Z3373⟩,(R (R Z4884 u78 78) u115 115)⟩⟩,⟨⟨⟨(R u4 Z152 4),(R Z5298 u115 115),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1472,(R Z5731 u109 109),Z1472,Z1472⟩,⟨Z2675,(R (R Z7141 u46 46) u110 110),Z2675,Z2675⟩,Z3737⟩,⟨⟨(R (R Z491 u66 66) u78 78),(R (R Z5393 u109 109) u120 120),(R (R Z491 u66 66) u78 78),(R (R Z491 u66 66) u78 78)⟩,⟨Z1782,(R (R Z5834 u109 109) u120 120),Z1782,Z1782⟩,⟨(R u57 Z2920 57),Z7455,(R u57 Z2920 57),(R u57 Z2920 57)⟩,(R (R (R Z3991 u27 27) u78 78) u91 91)⟩,⟨⟨(R u65 Z840 65),(R (R (R Z5477 u27 27) u91 91) u120 120),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z2044,Z6426,Z2044,Z2044⟩,⟨(R Z3180 u64 64),(R (R (R Z7684 u46 46) u64 64) u110 110),(R Z3180 u64 64),(R Z3180 u64 64)⟩,(R (R (R (R Z4810 u27 27) u78 78) u91 91) u124 124)⟩,⟨⟨Z1137,(R Z5559 u109 109),Z1137,Z1137⟩,⟨Z2269,(R Z6847 u64 64),Z2269,Z2269⟩,Z3469,Z5194⟩⟩,⟨⟨⟨Z225,(R (R (R Z5319 u27 27) u91 91) u109 109),Z225,Z225⟩,⟨Z1507,Z5760,Z1507,Z1507⟩,⟨(R u53 Z2736 53),(R (R Z7245 u92 92) u111 111),(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3780⟩,⟨⟨(R u4 Z566 4),(R Z5414 u120 120),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1871,(R Z5859 u120 120),Z1871,Z1871⟩,⟨(R u121 Z2940 121),(R (R Z7487 u64 64) u111 111),(R u121 Z2940 121),(R u121 Z2940 121)⟩,(R (R Z4333 u27 27) u91 91)⟩,⟨⟨(R (R (R Z966 u67 67) u84 84) u115 115),(R (R Z5493 u27 27) u91 91),(R (R (R Z966 u67 67) u84 84) u115 115),(R (R (R Z966 u67 67) u84 84) u115 115)⟩,⟨(R u121 Z2123 121),Z6630,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R Z3235 u64 64),(R (R (R Z7719 u46 46) u92 92) u110 110),(R Z3235 u64 64),(R Z3235 u64 64)⟩,(R Z4843 u78 78)⟩,⟨⟨(R u32 Z1191 32),(R Z5585 u124 124),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z2409,(R (R Z6967 u46 46) u110 110),Z2409,Z2409⟩,Z3553,(R (R (R Z5217 u27 27) u91 91) u115 115)⟩⟩,⟨⟨⟨(R u4 Z340 4),Z5339,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u79 Z1593 79),(R Z5787 u124 124),(R u79 Z1593 79),(R u79 Z1593 79)⟩,⟨(R u53 Z2759 53),Z7365,(R u53 Z2759 53),(R u53 Z2759 53)⟩,Z3831⟩,⟨⟨Z664,(R (R Z5445 u27 27) u91 91),Z664,Z664⟩,⟨(R Z1948 u46 46),Z5994,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u121 Z2977 121),(R Z7586 u92 92),(R u121 Z2977 121),(R u121 Z2977 121)⟩,(R (R Z4633 u109 109) u120 120)⟩,⟨⟨(R u53 Z1038 53),Z5521,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z2186,(R Z6702 u111 111),Z2186,Z2186⟩,⟨(R (R (R Z3316 u96 96) u120 120) u124 124),(R (R Z7764 u46 46) u110 110),(R (R (R Z3316 u96 96) u120 120) u124 124),(R (R (R Z3316 u96 96) u120 120) u124 124)⟩,(R (R Z4864 u78 78) u120 120)⟩,⟨⟨(R Z1282 u91 91),(R Z5680 u109 109),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2498,(R (R (R Z7031 u46 46) u110 110) u111 111),Z2498,Z2498⟩,Z3620,Z5249⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z5281 u120 120),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u32 Z1406 32),(R Z5717 u109 109),(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨Z2608,(R Z7118 u92 92),Z2608,Z2608⟩,Z3710⟩,⟨⟨(R u65 Z428 65),(R Z5379 u124 124),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u1 Z1663 1),(R (R Z5819 u109 109) u120 120),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u117 Z2847 117),(R Z7435 u92 92),(R u117 Z2847 117),(R u117 Z2847 117)⟩,Z3876⟩,⟨⟨(R (R u79 Z757 79) u111 111),(R (R (R Z5465 u27 27) u91 91) u109 109),(R (R u79 Z757 79) u111 111),(R (R u79 Z757 79) u111 111)⟩,⟨Z2010,(R (R Z6278 u46 46) u110 110),Z2010,Z2010⟩,⟨(R Z3074 u64 64),(R Z7657 u111 111),(R Z3074 u64 64),(R Z3074 u64 64)⟩,(R (R Z4796 u78 78) u124 124)⟩,⟨⟨(R u86 Z1119 86),(R Z5543 u109 109),(R u86 Z1119 86),(R u86 Z1119 86)⟩,⟨(R Z2241 u111 111),(R (R Z6802 u46 46) u110 110),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3390,(R (R (R Z7839 u46 46) u64 64) u110 110),Z3390,Z3390⟩,(R (R Z4889 u78 78) u115 115)⟩⟩,⟨⟨⟨(R u1 Z180 1),(R (R Z5303 u115 115) u120 120),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1479,(R Z5739 u120 120),Z1479,Z1479⟩,⟨Z2684,(R (R (R Z7167 u46 46) u110 110) u111 111),Z2684,Z2684⟩,Z3750⟩,⟨⟨(R Z515 u15 15),Z5397,(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R u100 Z1796 100),(R Z5839 u120 120),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u57 Z2927 57),(R (R Z7464 u46 46) u110 110),(R u57 Z2927 57),(R u57 Z2927 57)⟩,(R Z4021 u78 78)⟩,⟨⟨Z864,(R (R (R Z5481 u27 27) u91 91) u109 109),Z864,Z864⟩,⟨(R u100 Z2061 100),(R Z6450 u92 92),(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨Z3197,(R (R Z7694 u92 92) u111 111),Z3197,Z3197⟩,(R Z4815 u78 78)⟩,⟨⟨Z1153,(R Z5565 u109 109),Z1153,Z1153⟩,⟨(R (R Z2291 u76 76) u124 124),(R (R (R Z6878 u46 46) u110 110) u111 111),(R (R Z2291 u76 76) u124 124),(R (R Z2291 u76 76) u124 124)⟩,Z3475,Z5199⟩⟩,⟨⟨⟨(R Z254 u22 22),(R (R (R Z5324 u27 27) u91 91) u124 124),(R Z254 u22 22),(R Z254 u22 22)⟩,⟨(R u32 Z1516 32),(R Z5767 u109 109),(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨(R u117 Z2741 117),Z7276,(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3787⟩,⟨⟨(R Z620 u15 15),(R (R Z5420 u27 27) u91 91),(R Z620 u15 15),(R Z620 u15 15)⟩,⟨(R u53 Z1888 53),(R (R Z5865 u115 115) u120 120),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u121 Z2945 121),(R (R (R Z7518 u46 46) u92 92) u110 110),(R u121 Z2945 121),(R u121 Z2945 121)⟩,(R (R Z4343 u27 27) u91 91)⟩,⟨⟨(R u4 Z973 4),(R (R Z5497 u27 27) u91 91),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z2138,(R (R Z6658 u46 46) u110 110),Z2138,Z2138⟩,⟨Z3246,(R (R Z7724 u92 92) u111 111),Z3246,Z3246⟩,(R Z4847 u78 78)⟩,⟨⟨(R (R (R (R Z1233 u72 72) u84 84) u96 96) u120 120),(R Z5659 u120 120),(R (R (R (R Z1233 u72 72) u84 84) u96 96) u120 120),(R (R (R (R Z1233 u72 72) u84 84) u96 96) u120 120)⟩,⟨Z2418,(R Z6981 u64 64),Z2418,Z2418⟩,Z3566,(R (R Z5221 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u4 Z347 4),Z5357,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R (R Z1601 u91 91) u96 96),(R (R Z5793 u109 109) u124 124),(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨(R u117 (R u86 Z2786 86) 117),(R (R (R Z7394 u46 46) u64 64) u110 110),(R u117 (R u86 Z2786 86) 117),(R u117 (R u86 Z2786 86) 117)⟩,Z3839⟩,⟨⟨(R Z676 u46 46),(R (R (R Z5449 u27 27) u91 91) u115 115),(R Z676 u46 46),(R Z676 u46 46)⟩,⟨Z1969,(R Z6018 u111 111),Z1969,Z1969⟩,⟨(R u121 Z2981 121),Z7616,(R u121 Z2981 121),(R u121 Z2981 121)⟩,Z4665⟩,⟨⟨(R u117 (R u86 Z1053 86) 117),Z5525,(R u117 (R u86 Z1053 86) 117),(R u117 (R u86 Z1053 86) 117)⟩,⟨Z2194,Z6725,Z2194,Z2194⟩,⟨Z3325,(R Z7781 u64 64),Z3325,Z3325⟩,(R Z4869 u78 78)⟩,⟨⟨Z1300,Z5691,Z1300,Z1300⟩,⟨(R (R Z2502 u110 110) u111 111),(R (R Z7064 u46 46) u110 110),(R (R Z2502 u110 110) u111 111),(R (R Z2502 u110 110) u111 111)⟩,Z3637,(R Z5254 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R Z5287 u109 109) u115 115),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1447,(R Z5722 u124 124),Z1447,Z1447⟩,⟨Z2634,(R Z7126 u92 92),Z2634,Z2634⟩,Z3719⟩,⟨⟨Z452,Z5383,Z452,Z452⟩,⟨Z1712,(R (R Z5823 u109 109) u115 115),Z1712,Z1712⟩,⟨Z2878,(R Z7442 u92 92),Z2878,Z2878⟩,Z3880⟩,⟨⟨(R u32 Z774 32),(R (R (R Z5469 u27 27) u91 91) u120 120),(R u32 Z774 32),(R u32 Z774 32)⟩,⟨(R Z2027 u111 111),Z6310,(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R (R Z7669 u46 46) u110 110),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩,(R (R (R Z4802 u27 27) u78 78) u91 91)⟩,⟨⟨(R u86 Z1124 86),Z5550,(R u86 Z1124 86),(R u86 Z1124 86)⟩,⟨Z2248,(R Z6829 u92 92),Z2248,Z2248⟩,⟨Z3422,(R (R (R Z7849 u46 46) u110 110) u111 111),Z3422,Z3422⟩,(R Z4893 u78 78)⟩⟩,⟨⟨⟨(R u65 Z206 65),(R Z5308 u120 120),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1497,(R Z5749 u120 120),Z1497,Z1497⟩,⟨(R u53 Z2724 53),Z7190,(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3759⟩,⟨⟨(R u4 Z551 4),(R Z5403 u115 115),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u100 (R u68 Z1853 68) 100),(R Z5848 u120 120),(R u100 (R u68 Z1853 68) 100),(R u100 (R u68 Z1853 68) 100)⟩,⟨(R u121 Z2931 121),(R (R Z7475 u46 46) u110 110),(R u121 Z2931 121),(R u121 Z2931 121)⟩,(R (R Z4039 u78 78) u124 124)⟩,⟨⟨(R u86 Z895 86),(R (R (R (R Z5485 u27 27) u91 91) u109 109) u124 124),(R u86 Z895 86),(R u86 Z895 86)⟩,⟨(R u57 Z2086 57),(R Z6494 u92 92),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R Z3207 u110 110),(R (R (R Z7701 u46 46) u92 92) u110 110),(R Z3207 u110 110),(R Z3207 u110 110)⟩,(R Z4820 u78 78)⟩,⟨⟨Z1163,(R Z5572 u115 115),Z1163,Z1163⟩,⟨(R Z2319 u46 46),(R (R Z6897 u46 46) u110 110),(R Z2319 u46 46),(R Z2319 u46 46)⟩,Z3496,(R (R Z5208 u27 27) u91 91)⟩⟩,⟨⟨⟨(R Z302 u15 15),Z5329,(R Z302 u15 15),(R Z302 u15 15)⟩,⟨(R u86 Z1535 86),(R Z5775 u120 120),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u117 Z2747 117),(R (R Z7303 u46 46) u110 110),(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3803⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R (R Z5424 u27 27) u91 91),(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨(R u117 Z1907 117),(R (R Z5870 u120 120) u124 124),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u57 Z2949 57),(R (R Z7553 u46 46) u110 110),(R u57 Z2949 57),(R u57 Z2949 57)⟩,(R (R (R Z4359 u27 27) u91 91) u124 124)⟩,⟨⟨(R u4 Z982 4),(R (R (R Z5501 u27 27) u91 91) u115 115),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R Z2159 u46 46),(R (R Z6674 u46 46) u110 110),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R Z3261 u111 111),(R (R (R (R Z7729 u46 46) u64 64) u92 92) u110 110),(R Z3261 u111 111),(R Z3261 u111 111)⟩,(R (R Z4851 u78 78) u109 109)⟩,⟨⟨(R u57 Z1253 57),(R Z5667 u115 115),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2461,(R (R (R Z6988 u46 46) u92 92) u110 110),Z2461,Z2461⟩,Z3593,(R Z5227 u109 109)⟩⟩,⟨⟨⟨Z387,Z5363,Z387,Z387⟩,⟨(R u32 Z1611 32),Z5800,(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2806,(R (R Z7407 u46 46) u110 110),Z2806,Z2806⟩,Z3858⟩,⟨⟨(R u79 Z734 79),(R (R Z5453 u27 27) u91 91),(R u79 Z734 79),(R u79 Z734 79)⟩,⟨(R Z1975 u110 110),Z6094,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u57 Z3000 57),(R Z7637 u92 92),(R u57 Z3000 57),(R u57 Z3000 57)⟩,(R (R Z4776 u78 78) u109 109)⟩,⟨⟨(R u117 Z1064 117),Z5530,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z2210,Z6740,Z2210,Z2210⟩,⟨Z3341,(R (R (R Z7791 u46 46) u110 110) u111 111),Z3341,Z3341⟩,(R (R Z4873 u78 78) u124 124)⟩,⟨⟨Z1311,(R Z5695 u124 124),Z1311,Z1311⟩,⟨Z2507,Z7072,Z2507,Z2507⟩,Z3651,(R Z5260 u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z5270,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1331,(R (R Z5702 u120 120) u124 124),Z1331,Z1331⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7080,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3684⟩,⟨⟨(R u1 Z404 1),(R Z5370 u124 124),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u32 Z1620 32),(R (R Z5807 u115 115) u120 120),(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨(R u53 Z2817 53),(R Z7423 u92 92),(R u53 Z2817 53),(R u53 Z2817 53)⟩,Z3863⟩,⟨⟨(R u79 Z743 79),(R (R Z5458 u27 27) u91 91),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1982,(R (R Z6154 u46 46) u110 110),Z1982,Z1982⟩,⟨(R u57 Z3013 57),Z7646,(R u57 Z3013 57),(R u57 Z3013 57)⟩,(R Z4789 u78 78)⟩,⟨⟨(R u86 Z1107 86),Z5535,(R u86 Z1107 86),(R u86 Z1107 86)⟩,⟨Z2225,Z6781,Z2225,Z2225⟩,⟨Z3357,(R (R (R Z7814 u46 46) u64 64) u110 110),Z3357,Z3357⟩,(R (R Z4881 u78 78) u109 109)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z5295 u124 124),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1469,(R (R Z5728 u109 109) u120 120),Z1469,Z1469⟩,⟨Z2668,Z7135,Z2668,Z2668⟩,Z3732⟩,⟨⟨Z476,Z5389,Z476,Z476⟩,⟨Z1755,(R (R Z5830 u109 109) u115 115),Z1755,Z1755⟩,⟨(R u57 Z2916 57),(R Z7450 u111 111),(R u57 Z2916 57),(R u57 Z2916 57)⟩,Z3885⟩,⟨⟨(R u1 Z819 1),(R (R Z5474 u27 27) u91 91),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z2033,Z6378,Z2033,Z2033⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7681 u64 64),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩,(R (R (R Z4807 u27 27) u78 78) u91 91)⟩,⟨⟨Z1130,(R Z5556 u124 124),Z1130,Z1130⟩,⟨(R Z2266 u36 36),Z6839,(R Z2266 u36 36),(R Z2266 u36 36)⟩,Z3446,(R (R Z4901 u78 78) u124 124)⟩⟩,⟨⟨⟨(R u65 Z214 65),(R (R Z5316 u27 27) u91 91),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u32 Z1503 32),(R Z5757 u120 120),(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨(R u53 Z2731 53),(R Z7241 u92 92),(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3775⟩,⟨⟨(R u4 Z561 4),(R (R Z5409 u115 115) u124 124),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u100 (R u68 Z1862 68) 100),(R Z5855 u115 115),(R u100 (R u68 Z1862 68) 100),(R u100 (R u68 Z1862 68) 100)⟩,⟨(R u121 Z2937 121),(R (R (R Z7483 u46 46) u110 110) u111 111),(R u121 Z2937 121),(R u121 Z2937 121)⟩,Z4275⟩,⟨⟨Z924,(R (R (R Z5490 u27 27) u91 91) u120 120),Z924,Z924⟩,⟨(R u121 Z2112 121),(R (R Z6554 u46 46) u110 110),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R Z3232 u64 64),(R Z7712 u92 92),(R Z3232 u64 64),(R Z3232 u64 64)⟩,(R Z4840 u78 78)⟩,⟨⟨Z1180,(R (R Z5581 u120 120) u124 124),Z1180,Z1180⟩,⟨Z2404,Z6940,Z2404,Z2404⟩,Z3538,(R (R (R Z5214 u27 27) u91 91) u109 109)⟩⟩,⟨⟨⟨(R (R Z330 u67 67) u72 72),(R Z5336 u120 120),(R (R Z330 u67 67) u72 72),(R (R Z330 u67 67) u72 72)⟩,⟨(R u32 Z1557 32),(R (R Z5783 u120 120) u124 124),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R u53 Z2755 53),(R (R Z7352 u64 64) u92 92),(R u53 Z2755 53),(R u53 Z2755 53)⟩,Z3828⟩,⟨⟨Z658,(R (R Z5429 u27 27) u91 91),Z658,Z658⟩,⟨Z1937,Z5974,Z1937,Z1937⟩,⟨(R u57 Z2954 57),Z7576,(R u57 Z2954 57),(R u57 Z2954 57)⟩,(R Z4603 u115 115)⟩,⟨⟨(R u4 Z990 4),(R (R (R Z5506 u27 27) u91 91) u124 124),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R Z2183 u110 110),(R (R (R Z6697 u46 46) u64 64) u110 110),(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨(R (R Z3313 u96 96) u124 124),(R Z7756 u111 111),(R (R Z3313 u96 96) u124 124),(R (R Z3313 u96 96) u124 124)⟩,(R Z4859 u78 78)⟩,⟨⟨(R u121 Z1271 121),(R Z5675 u115 115),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R Z2478 u46 46) u64 64),(R Z7008 u64 64),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z3614,Z5233⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z5278,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1338 u92 92),(R Z5706 u124 124),(R Z1338 u92 92),(R Z1338 u92 92)⟩,⟨Z2582,Z7108,Z2582,Z2582⟩,Z3691⟩,⟨⟨(R u65 Z422 65),(R Z5374 u109 109),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R u32 Z1630 32) u64 64),(R Z5813 u120 120),(R (R u32 Z1630 32) u64 64),(R (R u32 Z1630 32) u64 64)⟩,⟨(R u53 Z2821 53),Z7432,(R u53 Z2821 53),(R u53 Z2821 53)⟩,Z3873⟩,⟨⟨(R (R u79 Z754 79) u111 111),(R (R Z5462 u27 27) u91 91),(R (R u79 Z754 79) u111 111),(R (R u79 Z754 79) u111 111)⟩,⟨Z1998,Z6246,Z1998,Z1998⟩,⟨Z3062,(R Z7651 u64 64),Z3062,Z3062⟩,(R Z4793 u78 78)⟩,⟨⟨(R u86 Z1114 86),Z5540,(R u86 Z1114 86),(R u86 Z1114 86)⟩,⟨(R Z2237 u111 111),(R Z6790 u111 111),(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨Z3382,(R (R Z7833 u46 46) u110 110),Z3382,Z3382⟩,(R (R Z4885 u78 78) u120 120)⟩⟩,⟨⟨⟨(R u4 Z153 4),(R Z5299 u120 120),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1473,(R Z5734 u120 120),Z1473,Z1473⟩,⟨Z2677,(R Z7144 u64 64),Z2677,Z2677⟩,Z3738⟩,⟨⟨(R (R (R Z492 u66 66) u76 76) u78 78),(R (R Z5394 u109 109) u124 124),(R (R (R Z492 u66 66) u76 76) u78 78),(R (R (R Z492 u66 66) u76 76) u78 78)⟩,⟨(R Z1787 u36 36),(R (R Z5835 u109 109) u124 124),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u57 Z2921 57),(R (R Z7457 u46 46) u110 110),(R u57 Z2921 57),(R u57 Z2921 57)⟩,(R Z4001 u78 78)⟩,⟨⟨(R u65 Z845 65),(R (R (R Z5478 u27 27) u91 91) u124 124),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z2052 u36 36),(R (R Z6434 u46 46) u110 110),(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R (R Z3181 u46 46) u64 64),(R (R Z7686 u64 64) u111 111),(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩,(R (R (R Z4811 u27 27) u78 78) u91 91)⟩,⟨⟨Z1146,(R Z5560 u109 109),Z1146,Z1146⟩,⟨(R u100 Z2270 100),(R (R Z6852 u46 46) u110 110),(R u100 Z2270 100),(R u100 Z2270 100)⟩,Z3470,Z5196⟩⟩,⟨⟨⟨Z228,(R (R Z5320 u27 27) u91 91),Z228,Z228⟩,⟨Z1510,(R (R Z5763 u109 109) u115 115),Z1510,Z1510⟩,⟨(R u117 Z2737 117),(R (R Z7253 u46 46) u110 110),(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3782⟩,⟨⟨Z599,(R Z5415 u124 124),Z599,Z599⟩,⟨(R u53 Z1874 53),(R Z5860 u124 124),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u121 Z2942 121),(R Z7488 u64 64),(R u121 Z2942 121),(R u121 Z2942 121)⟩,(R (R (R Z4337 u27 27) u91 91) u109 109)⟩,⟨⟨(R (R (R (R Z967 u67 67) u84 84) u91 91) u115 115),(R (R (R Z5494 u27 27) u91 91) u115 115),(R (R (R (R Z967 u67 67) u84 84) u91 91) u115 115),(R (R (R (R Z967 u67 67) u84 84) u91 91) u115 115)⟩,⟨(R u121 Z2125 121),(R (R Z6638 u46 46) u110 110),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3237,(R (R Z7720 u92 92) u111 111),Z3237,Z3237⟩,(R (R Z4844 u78 78) u115 115)⟩,⟨⟨(R u32 Z1200 32),Z5654,(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2412,(R Z6970 u64 64),Z2412,Z2412⟩,Z3559,(R (R (R Z5218 u27 27) u91 91) u120 120)⟩⟩,⟨⟨⟨(R u4 Z341 4),Z5353,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1594,(R Z5789 u109 109),Z1594,Z1594⟩,⟨(R u53 Z2761 53),(R (R Z7384 u46 46) u110 110),(R u53 Z2761 53),(R u53 Z2761 53)⟩,Z3833⟩,⟨⟨Z666,(R (R (R Z5446 u27 27) u91 91) u109 109),Z666,Z666⟩,⟨(R Z1949 u46 46),Z6002,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u121 Z2978 121),(R (R Z7593 u46 46) u110 110),(R u121 Z2978 121),(R u121 Z2978 121)⟩,(R (R Z4635 u109 109) u120 120)⟩,⟨⟨(R u53 Z1039 53),Z5522,(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨(R Z2187 u110 110),(R Z6710 u64 64),(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨Z3317,(R (R (R Z7765 u46 46) u64 64) u110 110),Z3317,Z3317⟩,(R (R Z4865 u78 78) u124 124)⟩,⟨⟨Z1288,(R (R Z5682 u109 109) u115 115),Z1288,Z1288⟩,⟨Z2499,(R (R (R Z7033 u46 46) u64 64) u110 110),Z2499,Z2499⟩,Z3632,Z5251⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z5282 u124 124),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u32 Z1407 32),Z5718,(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨Z2609,(R Z7119 u92 92),Z2609,Z2609⟩,Z3713⟩,⟨⟨(R u65 Z430 65),Z5380,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u1 Z1666 1),(R (R Z5820 u109 109) u124 124),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u117 Z2848 117),(R Z7438 u92 92),(R u117 Z2848 117),(R u117 Z2848 117)⟩,Z3877⟩,⟨⟨Z758,(R (R Z5466 u27 27) u91 91),Z758,Z758⟩,⟨Z2016,Z6286,Z2016,Z2016⟩,⟨(R Z3075 u64 64),Z7658,(R Z3075 u64 64),(R Z3075 u64 64)⟩,(R Z4797 u78 78)⟩,⟨⟨(R u86 Z1120 86),Z5544,(R u86 Z1120 86),(R u86 Z1120 86)⟩,⟨Z2242,(R Z6805 u64 64),Z2242,Z2242⟩,⟨Z3413,(R (R Z7841 u64 64) u111 111),Z3413,Z3413⟩,(R (R Z4890 u78 78) u120 120)⟩⟩,⟨⟨⟨(R u1 Z186 1),(R (R Z5304 u115 115) u124 124),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1485,(R Z5740 u124 124),Z1485,Z1485⟩,⟨(R (R (R (R Z2714 u84 84) u115 115) u120 120) u124 124),(R (R Z7168 u46 46) u110 110),(R (R (R (R Z2714 u84 84) u115 115) u120 120) u124 124),(R (R (R (R Z2714 u84 84) u115 115) u120 120) u124 124)⟩,Z3753⟩,⟨⟨(R u79 Z532 79),(R Z5399 u120 120),(R u79 Z532 79),(R u79 Z532 79)⟩,⟨Z1802,(R (R Z5843 u115 115) u120 120),Z1802,Z1802⟩,⟨(R u57 Z2928 57),(R Z7467 u64 64),(R u57 Z2928 57),(R u57 Z2928 57)⟩,(R Z4025 u78 78)⟩,⟨⟨Z879,(R (R (R Z5482 u27 27) u91 91) u109 109),Z879,Z879⟩,⟨(R u100 Z2067 100),Z6454,(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨Z3199,(R Z7695 u92 92),Z3199,Z3199⟩,(R Z4816 u78 78)⟩,⟨⟨Z1154,(R Z5568 u120 120),Z1154,Z1154⟩,⟨Z2310,(R (R Z6879 u46 46) u110 110),Z2310,Z2310⟩,Z3488,(R Z5200 u109 109)⟩⟩,⟨⟨⟨(R u86 Z264 86),(R (R Z5325 u27 27) u91 91),(R u86 Z264 86),(R u86 Z264 86)⟩,⟨Z1519,Z5768,Z1519,Z1519⟩,⟨(R u117 Z2742 117),(R (R Z7279 u46 46) u110 110),(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3789⟩,⟨⟨(R Z621 u15 15),(R (R Z5421 u27 27) u91 91),(R Z621 u15 15),(R Z621 u15 15)⟩,⟨(R u53 Z1891 53),(R (R Z5866 u115 115) u124 124),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨Z2946,(R Z7520 u92 92),Z2946,Z2946⟩,(R (R (R Z4349 u27 27) u91 91) u115 115)⟩,⟨⟨(R u4 Z976 4),(R (R Z5498 u27 27) u91 91),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z2140,(R Z6661 u111 111),Z2140,Z2140⟩,⟨(R Z3258 u111 111),(R (R Z7726 u64 64) u92 92),(R Z3258 u111 111),(R Z3258 u111 111)⟩,(R Z4848 u78 78)⟩,⟨⟨Z1235,(R Z5660 u124 124),Z1235,Z1235⟩,⟨(R Z2426 u15 15),(R Z6982 u92 92),(R Z2426 u15 15),(R Z2426 u15 15)⟩,Z3570,Z5223⟩⟩,⟨⟨⟨(R u4 Z351 4),(R Z5360 u124 124),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u32 Z1607 32),(R Z5794 u109 109),(R u32 Z1607 32),(R u32 Z1607 32)⟩,⟨(R u117 Z2787 117),(R (R Z7396 u64 64) u111 111),(R u117 Z2787 117),(R u117 Z2787 117)⟩,Z3840⟩,⟨⟨(R Z677 u46 46),(R (R (R Z5450 u27 27) u91 91) u120 120),(R Z677 u46 46),(R Z677 u46 46)⟩,⟨(R Z1971 u110 110),Z6022,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u121 Z2982 121),(R (R Z7619 u46 46) u110 110),(R u121 Z2982 121),(R u121 Z2982 121)⟩,(R Z4721 u124 124)⟩,⟨⟨(R u117 (R u86 Z1056 86) 117),Z5526,(R u117 (R u86 Z1056 86) 117),(R u117 (R u86 Z1056 86) 117)⟩,⟨Z2196,(R (R Z6727 u46 46) u110 110),Z2196,Z2196⟩,⟨Z3331,(R (R Z7783 u46 46) u110 110),Z3331,Z3331⟩,(R Z4870 u78 78)⟩,⟨⟨Z1302,Z5692,Z1302,Z1302⟩,⟨(R (R Z2503 u110 110) u111 111),(R Z7067 u64 64),(R (R Z2503 u110 110) u111 111),(R (R Z2503 u110 110) u111 111)⟩,Z3641,(R Z5255 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R Z5288 u109 109) u120 120),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1450,Z5723,Z1450,Z1450⟩,⟨Z2635,(R (R Z7127 u64 64) u92 92),Z2635,Z2635⟩,Z3722⟩,⟨⟨Z459,Z5384,Z459,Z459⟩,⟨Z1729,(R (R Z5824 u109 109) u120 120),Z1729,Z1729⟩,⟨(R Z2880 u64 64),(R (R Z7443 u64 64) u92 92),(R Z2880 u64 64),(R Z2880 u64 64)⟩,Z3881⟩,⟨⟨(R Z780 u15 15),(R (R (R Z5470 u27 27) u91 91) u124 124),(R Z780 u15 15),(R Z780 u15 15)⟩,⟨(R Z2028 u111 111),(R (R Z6334 u46 46) u110 110),(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨(R u57 (R u53 Z3122 53) 57),(R (R Z7674 u46 46) u110 110),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩,(R (R (R Z4803 u27 27) u78 78) u91 91)⟩,⟨⟨(R u86 Z1125 86),(R Z5551 u109 109),(R u86 Z1125 86),(R u86 Z1125 86)⟩,⟨Z2254,(R Z6833 u92 92),Z2254,Z2254⟩,⟨Z3424,(R (R (R (R Z7850 u46 46) u64 64) u110 110) u111 111),Z3424,Z3424⟩,(R (R (R Z4894 u78 78) u115 115) u120 120)⟩⟩,⟨⟨⟨(R u65 Z207 65),(R Z5309 u120 120),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1498,(R Z5750 u124 124),Z1498,Z1498⟩,⟨(R u53 Z2725 53),(R Z7191 u92 92),(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3760⟩,⟨⟨(R u4 Z554 4),(R Z5404 u120 120),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u100 (R u68 Z1854 68) 100),(R Z5849 u120 120),(R u100 (R u68 Z1854 68) 100),(R u100 (R u68 Z1854 68) 100)⟩,⟨(R u121 Z2932 121),(R Z7476 u111 111),(R u121 Z2932 121),(R u121 Z2932 121)⟩,(R Z4045 u78 78)⟩,⟨⟨(R u86 Z897 86),(R (R (R Z5486 u27 27) u91 91) u109 109),(R u86 Z897 86),(R u86 Z897 86)⟩,⟨(R u57 Z2089 57),(R Z6514 u92 92),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R Z3208 u110 110),(R (R Z7702 u92 92) u111 111),(R Z3208 u110 110),(R Z3208 u110 110)⟩,(R (R Z4822 u78 78) u120 120)⟩,⟨⟨Z1176,(R Z5573 u120 120),Z1176,Z1176⟩,⟨(R Z2320 u46 46),Z6904,(R Z2320 u46 46),(R Z2320 u46 46)⟩,Z3498,(R (R Z5210 u27 27) u91 91)⟩⟩,⟨⟨⟨(R Z303 u15 15),Z5330,(R Z303 u15 15),(R Z303 u15 15)⟩,⟨(R u86 Z1544 86),(R Z5776 u124 124),(R u86 Z1544 86),(R u86 Z1544 86)⟩,⟨(R u117 Z2748 117),Z7305,(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3806⟩,⟨⟨Z653,(R (R Z5425 u27 27) u91 91),Z653,Z653⟩,⟨(R u117 Z1909 117),Z5954,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u57 Z2950 57),(R (R Z7562 u46 46) u110 110),(R u57 Z2950 57),(R u57 Z2950 57)⟩,(R (R Z4365 u27 27) u91 91)⟩,⟨⟨(R u4 Z984 4),(R (R (R Z5502 u27 27) u91 91) u115 115),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R Z2161 u46 46),Z6682,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R Z3263 u111 111),(R (R (R Z7731 u64 64) u92 92) u111 111),(R Z3263 u111 111),(R Z3263 u111 111)⟩,(R Z4852 u78 78)⟩,⟨⟨(R u57 Z1254 57),(R Z5668 u120 120),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2463,(R (R Z6989 u92 92) u111 111),Z2463,Z2463⟩,Z3594,Z5228⟩⟩,⟨⟨⟨(R u1 Z389 1),Z5364,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u32 Z1612 32),Z5801,(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨(R u53 Z2807 53),Z7411,(R u53 Z2807 53),(R u53 Z2807 53)⟩,Z3859⟩,⟨⟨(R u79 Z736 79),(R (R Z5454 u27 27) u91 91),(R u79 Z736 79),(R u79 Z736 79)⟩,⟨(R Z1976 u110 110),Z6106,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u57 Z3001 57),(R (R (R Z7639 u46 46) u92 92) u110 110),(R u57 Z3001 57),(R u57 Z3001 57)⟩,(R (R (R Z4784 u27 27) u78 78) u91 91)⟩,⟨⟨(R u117 Z1067 117),Z5531,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2212,(R (R Z6744 u46 46) u110 110),Z2212,Z2212⟩,⟨Z3351,(R (R Z7792 u46 46) u110 110),Z3351,Z3351⟩,(R (R Z4876 u78 78) u109 109)⟩,⟨⟨Z1314,Z5696,Z1314,Z1314⟩,⟨(R u57 (R u53 Z2512 53) 57),Z7073,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3671,(R Z5263 u115 115)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),(R Z5273 u120 120),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z1335 u92 92),(R Z5703 u120 120),(R Z1335 u92 92),(R Z1335 u92 92)⟩,⟨Z2560,(R Z7081 u64 64),Z2560,Z2560⟩,Z3686⟩,⟨⟨(R u65 Z415 65),Z5371,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u32 Z1623 32),(R (R Z5808 u115 115) u124 124),(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨(R u53 Z2818 53),Z7428,(R u53 Z2818 53),(R u53 Z2818 53)⟩,Z3864⟩,⟨⟨(R u79 Z745 79),(R (R (R Z5459 u27 27) u91 91) u115 115),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1984,Z6210,Z1984,Z1984⟩,⟨(R u121 Z3037 121),(R (R Z7648 u46 46) u110 110),(R u121 Z3037 121),(R u121 Z3037 121)⟩,(R Z4790 u78 78)⟩,⟨⟨(R u86 Z1108 86),Z5536,(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨Z2230,Z6784,Z2230,Z2230⟩,⟨Z3359,(R Z7817 u64 64),Z3359,Z3359⟩,(R (R Z4882 u78 78) u109 109)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z5296,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1470,(R (R Z5729 u109 109) u124 124),Z1470,Z1470⟩,⟨Z2671,(R Z7136 u64 64),Z2671,Z2671⟩,Z3733⟩,⟨⟨(R (R (R Z487 u66 66) u76 76) u78 78),(R Z5390 u109 109),(R (R (R Z487 u66 66) u76 76) u78 78),(R (R (R Z487 u66 66) u76 76) u78 78)⟩,⟨(R Z1763 u66 66),(R (R (R Z5832 u109 109) u120 120) u124 124),(R Z1763 u66 66),(R Z1763 u66 66)⟩,⟨(R u57 Z2917 57),Z7451,(R u57 Z2917 57),(R u57 Z2917 57)⟩,Z3886⟩,⟨⟨(R u1 Z823 1),(R (R Z5475 u27 27) u91 91),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z2038,(R (R Z6386 u46 46) u110 110),Z2038,Z2038⟩,⟨Z3158,(R (R (R Z7682 u46 46) u110 110) u111 111),Z3158,Z3158⟩,(R (R (R (R Z4808 u27 27) u78 78) u91 91) u115 115)⟩,⟨⟨Z1134,Z5557,Z1134,Z1134⟩,⟨(R Z2267 u36 36),(R (R Z6844 u46 46) u110 110),(R Z2267 u36 36),(R Z2267 u36 36)⟩,Z3456,(R (R Z4902 u78 78) u124 124)⟩⟩,⟨⟨⟨(R u65 Z218 65),(R (R Z5317 u27 27) u91 91),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u32 Z1504 32),(R Z5758 u124 124),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R u53 Z2732 53),(R Z7243 u92 92),(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3776⟩,⟨⟨(R u4 Z563 4),(R Z5410 u115 115),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u100 (R u68 Z1863 68) 100),(R Z5856 u115 115),(R u100 (R u68 Z1863 68) 100),(R u100 (R u68 Z1863 68) 100)⟩,⟨(R u121 Z2938 121),(R (R Z7484 u46 46) u110 110),(R u121 Z2938 121),(R u121 Z2938 121)⟩,Z4285⟩,⟨⟨(R Z938 u27 27),(R (R (R Z5491 u27 27) u91 91) u124 124),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u121 Z2117 121),Z6578,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R Z3233 u64 64),(R Z7713 u92 92),(R Z3233 u64 64),(R Z3233 u64 64)⟩,(R (R Z4841 u78 78) u109 109)⟩,⟨⟨Z1181,(R Z5582 u120 120),Z1181,Z1181⟩,⟨Z2406,(R (R Z6942 u46 46) u110 110),Z2406,Z2406⟩,Z3540,(R (R Z5215 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u4 Z335 4),(R Z5337 u124 124),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u32 Z1562 32),(R Z5785 u120 120),(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨(R u53 Z2756 53),(R (R Z7358 u46 46) u110 110),(R u53 Z2756 53),(R u53 Z2756 53)⟩,Z3829⟩,⟨⟨Z660,(R (R Z5430 u27 27) u91 91),Z660,Z660⟩,⟨(R Z1945 u46 46),Z5978,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u57 Z2955 57),(R Z7577 u64 64),(R u57 Z2955 57),(R u57 Z2955 57)⟩,(R Z4609 u124 124)⟩,⟨⟨Z1023,(R (R (R Z5507 u27 27) u91 91) u124 124),Z1023,Z1023⟩,⟨(R Z2184 u110 110),(R (R (R Z6698 u46 46) u64 64) u110 110),(R Z2184 u110 110),(R Z2184 u110 110)⟩,⟨(R (R Z3314 u96 96) u120 120),(R (R Z7759 u46 46) u110 110),(R (R Z3314 u96 96) u120 120),(R (R Z3314 u96 96) u120 120)⟩,(R (R Z4860 u78 78) u109 109)⟩,⟨⟨(R u121 Z1279 121),(R Z5676 u120 120),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R Z2480 u46 46) u64 64),(R (R Z7018 u46 46) u110 110),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3615,Z5234⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z5279,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1340 u92 92),Z5708,(R Z1340 u92 92),(R Z1340 u92 92)⟩,⟨Z2585,Z7109,Z2585,Z2585⟩,Z3696⟩,⟨⟨(R u65 Z424 65),Z5375,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R u32 Z1631 32) u64 64),(R Z5814 u124 124),(R (R u32 Z1631 32) u64 64),(R (R u32 Z1631 32) u64 64)⟩,⟨(R u53 Z2822 53),(R Z7433 u64 64),(R u53 Z2822 53),(R u53 Z2822 53)⟩,Z3874⟩,⟨⟨(R (R u79 Z755 79) u111 111),(R (R Z5463 u27 27) u91 91),(R (R u79 Z755 79) u111 111),(R (R u79 Z755 79) u111 111)⟩,⟨Z2001,Z6254,Z2001,Z2001⟩,⟨Z3072,Z7654,Z3072,Z3072⟩,(R (R Z4794 u78 78) u115 115)⟩,⟨⟨(R u86 Z1116 86),Z5541,(R u86 Z1116 86),(R u86 Z1116 86)⟩,⟨(R Z2238 u111 111),Z6791,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨Z3384,(R (R (R Z7837 u46 46) u110 110) u111 111),Z3384,Z3384⟩,(R Z4887 u78 78)⟩⟩,⟨⟨⟨(R (R u4 Z158 4) u36 36),(R Z5300 u124 124),(R (R u4 Z158 4) u36 36),(R (R u4 Z158 4) u36 36)⟩,⟨Z1476,Z5737,Z1476,Z1476⟩,⟨Z2679,(R (R Z7148 u46 46) u110 110),Z2679,Z2679⟩,Z3739⟩,⟨⟨Z493,(R Z5395 u109 109),Z493,Z493⟩,⟨(R Z1788 u36 36),(R (R Z5836 u109 109) u124 124),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u57 Z2922 57),(R Z7458 u111 111),(R u57 Z2922 57),(R u57 Z2922 57)⟩,(R Z4003 u78 78)⟩,⟨⟨(R u65 Z851 65),(R (R Z5479 u27 27) u91 91),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z2055 u36 36),Z6442,(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R (R Z3182 u46 46) u64 64),(R Z7691 u92 92),(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩,(R (R (R Z4812 u27 27) u78 78) u91 91)⟩,⟨⟨Z1151,(R (R Z5562 u109 109) u120 120),Z1151,Z1151⟩,⟨(R u100 Z2273 100),(R Z6855 u64 64),(R u100 Z2273 100),(R u100 Z2273 100)⟩,Z3471,Z5197⟩⟩,⟨⟨⟨(R Z249 u22 22),(R (R (R Z5322 u27 27) u91 91) u115 115),(R Z249 u22 22),(R Z249 u22 22)⟩,⟨(R u32 Z1512 32),(R (R Z5764 u109 109) u120 120),(R u32 Z1512 32),(R u32 Z1512 32)⟩,⟨(R u117 Z2738 117),(R Z7256 u64 64),(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3784⟩,⟨⟨Z606,(R Z5416 u124 124),Z606,Z606⟩,⟨(R u53 Z1879 53),(R Z5861 u124 124),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u121 Z2943 121),(R Z7501 u92 92),(R u121 Z2943 121),(R u121 Z2943 121)⟩,(R (R (R Z4339 u27 27) u91 91) u109 109)⟩,⟨⟨(R (R (R (R Z968 u67 67) u84 84) u91 91) u115 115),(R (R (R Z5495 u27 27) u91 91) u120 120),(R (R (R (R Z968 u67 67) u84 84) u91 91) u115 115),(R (R (R (R Z968 u67 67) u84 84) u91 91) u115 115)⟩,⟨(R Z2131 u109 109),(R Z6642 u111 111),(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨Z3242,(R (R Z7722 u64 64) u92 92),Z3242,Z3242⟩,(R (R Z4845 u78 78) u120 120)⟩,⟨⟨(R u32 Z1202 32),Z5657,(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2413,Z6976,Z2413,Z2413⟩,Z3563,(R (R (R Z5219 u27 27) u91 91) u124 124)⟩⟩,⟨⟨⟨(R u4 Z345 4),(R Z5355 u109 109),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u79 Z1595 79),(R Z5790 u109 109),(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨(R u117 Z2784 117),(R (R (R Z7392 u46 46) u110 110) u111 111),(R u117 Z2784 117),(R u117 Z2784 117)⟩,Z3835⟩,⟨⟨Z669,(R (R Z5447 u27 27) u91 91),Z669,Z669⟩,⟨Z1957,Z6006,Z1957,Z1957⟩,⟨(R u121 Z2979 121),(R (R Z7601 u46 46) u110 110),(R u121 Z2979 121),(R u121 Z2979 121)⟩,(R Z4647 u109 109)⟩,⟨⟨(R u53 Z1041 53),Z5523,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R Z2188 u110 110),Z6716,(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨Z3321,(R (R Z7767 u64 64) u111 111),Z3321,Z3321⟩,(R Z4866 u78 78)⟩,⟨⟨Z1290,(R (R Z5683 u109 109) u120 120),Z1290,Z1290⟩,⟨Z2500,Z7038,Z2500,Z2500⟩,Z3633,Z5252⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z5283,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u32 Z1412 32),(R Z5720 u115 115),(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨Z2611,(R Z7122 u92 92),Z2611,Z2611⟩,Z3715⟩,⟨⟨(R u65 Z431 65),Z5381,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u65 Z1692 65),(R Z5821 u109 109),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2865,(R (R (R Z7440 u46 46) u92 92) u110 110),Z2865,Z2865⟩,Z3878⟩,⟨⟨(R u32 Z770 32),(R (R Z5467 u27 27) u91 91),(R u32 Z770 32),(R u32 Z770 32)⟩,⟨(R Z2024 u111 111),Z6302,(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨(R Z3078 u64 64),(R Z7659 u64 64),(R Z3078 u64 64),(R Z3078 u64 64)⟩,(R (R (R Z4799 u27 27) u78 78) u91 91)⟩,⟨⟨(R u86 Z1121 86),(R Z5547 u120 120),(R u86 Z1121 86),(R u86 Z1121 86)⟩,⟨Z2243,Z6823,Z2243,Z2243⟩,⟨Z3415,(R (R (R Z7843 u46 46) u110 110) u111 111),Z3415,Z3415⟩,(R (R Z4891 u78 78) u124 124)⟩⟩,⟨⟨⟨(R u1 Z193 1),(R Z5305 u115 115),(R u1 Z193 1),(R u1 Z193 1)⟩,⟨Z1495,(R (R Z5747 u120 120) u124 124),Z1495,Z1495⟩,⟨(R u53 Z2721 53),(R (R (R Z7169 u46 46) u64 64) u110 110),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3756⟩,⟨⟨(R (R (R Z543 u67 67) u76 76) u91 91),Z5401,(R (R (R Z543 u67 67) u76 76) u91 91),(R (R (R Z543 u67 67) u76 76) u91 91)⟩,⟨(R u100 (R u68 Z1848 68) 100),(R (R Z5844 u115 115) u124 124),(R u100 (R u68 Z1848 68) 100),(R u100 (R u68 Z1848 68) 100)⟩,⟨(R u57 Z2929 57),Z7468,(R u57 Z2929 57),(R u57 Z2929 57)⟩,(R Z4027 u78 78)⟩,⟨⟨(R Z885 u22 22),(R (R (R (R Z5483 u27 27) u91 91) u109 109) u115 115),(R Z885 u22 22),(R Z885 u22 22)⟩,⟨(R (R Z2080 u72 72) u120 120),(R (R Z6478 u46 46) u110 110),(R (R Z2080 u72 72) u120 120),(R (R Z2080 u72 72) u120 120)⟩,⟨(R Z3205 u110 110),(R (R Z7696 u64 64) u92 92),(R Z3205 u110 110),(R Z3205 u110 110)⟩,(R (R Z4818 u78 78) u109 109)⟩,⟨⟨Z1161,Z5570,Z1161,Z1161⟩,⟨(R Z2316 u46 46),(R (R (R Z6880 u46 46) u64 64) u110 110),(R Z2316 u46 46),(R Z2316 u46 46)⟩,Z3489,Z5201⟩⟩,⟨⟨⟨(R (R (R Z276 u66 66) u72 72) u78 78),(R (R Z5326 u27 27) u91 91),(R (R (R Z276 u66 66) u72 72) u78 78),(R (R (R Z276 u66 66) u72 72) u78 78)⟩,⟨(R u86 Z1531 86),(R Z5769 u115 115),(R u86 Z1531 86),(R u86 Z1531 86)⟩,⟨(R u117 Z2744 117),(R (R (R Z7287 u46 46) u110 110) u111 111),(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3791⟩,⟨⟨(R u79 Z637 79),(R (R Z5422 u27 27) u91 91),(R u79 Z637 79),(R u79 Z637 79)⟩,⟨(R u117 Z1900 117),(R (R Z5867 u115 115) u124 124),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u57 Z2947 57),(R (R Z7527 u46 46) u110 110),(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R (R (R Z4351 u27 27) u91 91) u115 115)⟩,⟨⟨(R u4 Z978 4),(R (R (R (R Z5499 u27 27) u91 91) u115 115) u120 120),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z2151,Z6666,Z2151,Z2151⟩,⟨Z3259,(R (R (R (R Z7727 u46 46) u92 92) u110 110) u111 111),Z3259,Z3259⟩,(R Z4849 u78 78)⟩,⟨⟨(R u57 Z1242 57),Z5661,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2454,(R Z6985 u92 92),Z2454,Z2454⟩,Z3589,Z5225⟩⟩,⟨⟨⟨(R u4 Z352 4),Z5361,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u32 Z1608 32),(R Z5795 u109 109),(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨(R u117 (R u86 Z2788 86) 117),Z7399,(R u117 (R u86 Z2788 86) 117),(R u117 (R u86 Z2788 86) 117)⟩,Z3841⟩,⟨⟨(R u79 Z732 79),(R (R (R Z5451 u27 27) u91 91) u124 124),(R u79 Z732 79),(R u79 Z732 79)⟩,⟨(R Z1972 u110 110),Z6078,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R Z2998 u124 124),(R (R (R Z7629 u46 46) u64 64) u110 110),(R Z2998 u124 124),(R Z2998 u124 124)⟩,(R (R (R Z4769 u27 27) u78 78) u91 91)⟩,⟨⟨(R u117 (R u86 Z1058 86) 117),(R Z5528 u120 120),(R u117 (R u86 Z1058 86) 117),(R u117 (R u86 Z1058 86) 117)⟩,⟨Z2198,(R Z6737 u92 92),Z2198,Z2198⟩,⟨Z3337,Z7789,Z3337,Z3337⟩,(R (R Z4871 u78 78) u115 115)⟩,⟨⟨Z1305,(R Z5693 u115 115),Z1305,Z1305⟩,⟨(R (R Z2504 u110 110) u111 111),Z7070,(R (R Z2504 u110 110) u111 111),(R (R Z2504 u110 110) u111 111)⟩,Z3642,Z5258⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R Z5289 u109 109) u124 124),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1453,Z5724,Z1453,Z1453⟩,⟨Z2639,Z7128,Z2639,Z2639⟩,Z3725⟩,⟨⟨Z461,(R Z5385 u115 115),Z461,Z461⟩,⟨(R Z1735 u36 36),(R (R Z5825 u109 109) u124 124),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R Z2881 u64 64),Z7444,(R Z2881 u64 64),(R Z2881 u64 64)⟩,Z3882⟩,⟨⟨(R (R (R (R Z810 u72 72) u76 76) u78 78) u96 96),(R (R Z5471 u27 27) u91 91),(R (R (R (R Z810 u72 72) u76 76) u78 78) u96 96),(R (R (R (R Z810 u72 72) u76 76) u78 78) u96 96)⟩,⟨(R Z2029 u111 111),(R Z6346 u64 64),(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7676,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩,(R (R (R Z4804 u27 27) u78 78) u91 91)⟩,⟨⟨(R u86 Z1126 86),Z5552,(R u86 Z1126 86),(R u86 Z1126 86)⟩,⟨Z2258,(R (R (R Z6835 u46 46) u92 92) u110 110),Z2258,Z2258⟩,⟨Z3425,(R (R (R Z7851 u46 46) u64 64) u110 110),Z3425,Z3425⟩,(R (R (R Z4895 u78 78) u115 115) u124 124)⟩⟩,⟨⟨⟨(R u65 Z208 65),(R Z5310 u124 124),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1499,(R Z5751 u124 124),Z1499,Z1499⟩,⟨(R u53 Z2726 53),Z7196,(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3761⟩,⟨⟨(R u4 Z555 4),(R Z5405 u124 124),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u100 (R u68 Z1857 68) 100),(R Z5850 u124 124),(R u100 (R u68 Z1857 68) 100),(R u100 (R u68 Z1857 68) 100)⟩,⟨(R u121 Z2933 121),Z7477,(R u121 Z2933 121),(R u121 Z2933 121)⟩,(R Z4047 u78 78)⟩,⟨⟨(R u86 Z908 86),(R (R (R Z5487 u27 27) u91 91) u109 109),(R u86 Z908 86),(R u86 Z908 86)⟩,⟨(R u57 Z2095 57),(R (R (R Z6518 u46 46) u92 92) u110 110),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R Z3209 u110 110),(R Z7703 u92 92),(R Z3209 u110 110),(R Z3209 u110 110)⟩,(R (R Z4823 u78 78) u124 124)⟩,⟨⟨Z1177,(R Z5574 u124 124),Z1177,Z1177⟩,⟨Z2321,(R (R Z6928 u46 46) u110 110),Z2321,Z2321⟩,Z3501,(R (R Z5211 u27 27) u91 91)⟩⟩,⟨⟨⟨Z304,Z5331,Z304,Z304⟩,⟨(R (R Z1549 u78 78) u96 96),(R (R Z5779 u115 115) u120 120),(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨(R u117 Z2751 117),(R (R Z7339 u46 46) u110 110),(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3823⟩,⟨⟨Z654,(R (R (R Z5426 u27 27) u91 91) u115 115),Z654,Z654⟩,⟨(R u117 Z1913 117),Z5958,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u57 Z2951 57),(R (R (R Z7563 u46 46) u64 64) u110 110),(R u57 Z2951 57),(R u57 Z2951 57)⟩,(R (R Z4367 u27 27) u91 91)⟩,⟨⟨(R u4 Z986 4),(R (R (R (R Z5503 u27 27) u91 91) u120 120) u124 124),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z2177,(R Z6686 u64 64),Z2177,Z2177⟩,⟨Z3293,Z7735,Z3293,Z3293⟩,(R Z4853 u78 78)⟩,⟨⟨(R Z1256 u27 27),(R Z5669 u124 124),(R Z1256 u27 27),(R Z1256 u27 27)⟩,⟨Z2472,(R Z6990 u92 92),Z2472,Z2472⟩,Z3595,(R Z5230 u115 115)⟩⟩,⟨⟨⟨(R u1 Z392 1),(R Z5365 u109 109),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u32 Z1614 32),(R Z5802 u115 115),(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨(R u53 Z2808 53),(R Z7412 u92 92),(R u53 Z2808 53),(R u53 Z2808 53)⟩,Z3860⟩,⟨⟨(R u79 Z737 79),(R (R Z5455 u27 27) u91 91),(R u79 Z737 79),(R u79 Z737 79)⟩,⟨Z1977,(R Z6125 u92 92),Z1977,Z1977⟩,⟨(R u57 Z3002 57),(R (R Z7640 u92 92) u111 111),(R u57 Z3002 57),(R u57 Z3002 57)⟩,(R Z4785 u78 78)⟩,⟨⟨(R u117 Z1069 117),Z5532,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2215,(R Z6745 u111 111),Z2215,Z2215⟩,⟨Z3352,(R (R (R Z7793 u46 46) u64 64) u110 110),Z3352,Z3352⟩,(R (R Z4877 u78 78) u109 109)⟩,⟨⟨Z1319,(R (R Z5698 u115 115) u120 120),Z1319,Z1319⟩,⟨(R u57 (R u53 Z2518 53) 57),Z7076,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3674,(R Z5265 u124 124)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23821 ok23821)
