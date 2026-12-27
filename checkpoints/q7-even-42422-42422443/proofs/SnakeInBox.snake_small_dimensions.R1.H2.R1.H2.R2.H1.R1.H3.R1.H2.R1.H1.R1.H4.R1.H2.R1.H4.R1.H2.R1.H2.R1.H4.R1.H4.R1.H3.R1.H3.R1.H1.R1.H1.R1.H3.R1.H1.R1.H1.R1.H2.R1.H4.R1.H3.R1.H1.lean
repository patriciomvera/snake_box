import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1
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
private def s29308 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 10604290138) (lf 1044956072446328892) (lf 90117)) (node (lf 15637749927) (lf 113260301844558) (lf 15637749927) (lf 15637749927)) (node (lf 131405666967751) (lf 1144039658134224996) (lf 131405666967751) (lf 131405666967751)) (node (lf 8121147479) (lf 7231979438893234110478) (lf 8121147479) (lf 8121147479))) (node (node (lf 1646761) (lf 1144026464464650316) (lf 1646761) (lf 1646761)) (node (lf 8781505959783715651750) (lf 9298122879135705120814) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 103367511432038939215151174) (lf 1022425977131155478) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3227913) (lf 1044916484390502420) (lf 3227913) (lf 3227913))) (node (node (lf 1204243) (lf 102265185058844) (lf 1204243) (lf 1204243)) (node (lf 68723570810909) (lf 1144052852273938484) (lf 68723570810909) (lf 68723570810909)) (node (lf 134705812644005) (lf 124807858815046) (lf 134705812644005) (lf 134705812644005)) (node (lf 3522881) (lf 6936768493214165762080) (lf 3522881) (lf 3522881))) (node (node (lf 33537051025429) (lf 1135024762163740700) (lf 33537051025429) (lf 33537051025429)) (node (lf 5436416071) (lf 1135019264605880396) (lf 5436416071) (lf 5436416071)) (node (lf 15906676941) (lf 828747003226963980) (lf 15906676941) (lf 15906676941)) (node (lf 3473779) (lf 972878686393663536) (lf 3473779) (lf 3473779)))) (node (node (node (lf 1204359) (lf 837765197128482862) (lf 1153049060707205182) (lf 1204359)) (node (lf 1532075) (lf 125354929602660) (lf 1532075) (lf 1532075)) (node (lf 12396576851988690042896) (lf 1022395190134030348) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 1040507) (lf 1153049057485979662) (lf 1040507) (lf 1040507))) (node (node (lf 7453250302387237781643) (lf 1026938371845161046) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 3959857203) (lf 1135002771931398190) (lf 3959857203) (lf 3959857203)) (node (lf 1549304248486395928) (lf 124809334964250) (lf 1549304248486395928) (lf 1549304248486395928)) (node (lf 3277077) (lf 972878684648833046) (lf 3277077) (lf 3277077))) (node (node (lf 83417800140907063963435012) (lf 95663551791132) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 140200551866527) (lf 9371873833230728282170) (lf 140200551866527) (lf 140200551866527)) (node (lf 62129454243913) (lf 140750105632828) (lf 62129454243913) (lf 62129454243913)) (node (lf 3490127) (lf 8560136014899087638560) (lf 3490127) (lf 3490127))) (node (node (lf 105014032031887) (lf 8053981212) (lf 105014032031887) (lf 105014032031887)) (node (lf 15638077641) (lf 1026933972255146062) (lf 15638077641) (lf 15638077641)) (node (lf 17114718415) (lf 1153018271025725452) (lf 17114718415) (lf 17114718415)) (node (lf 3473789) (lf 936845485825196080) (lf 3473789) (lf 3473789)))) (node (node (node (lf 1351813) (lf 117656670355508) (lf 120959567380550) (lf 1351813)) (node (lf 15906349233) (lf 918829986595897390) (lf 15906349233) (lf 15906349233)) (node (lf 1728659) (lf 1044959917515800588) (lf 1728659) (lf 1728659)) (node (lf 9445872513900345131196) (lf 8560009907512451268628) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 96217938927759) (lf 8053800965) (lf 96217938927759) (lf 96217938927759)) (node (lf 1515688) (lf 112158239719476) (lf 1515688) (lf 1515688)) (node (lf 16980353229) (lf 1044959918857977888) (lf 16980353229) (lf 16980353229)) (node (lf 3244321) (lf 990879889286758426) (lf 3244321) (lf 3244321))) (node (node (lf 2214797335) (lf 138546787024924) (lf 2214797335) (lf 2214797335)) (node (lf 1597507) (lf 9298185936127558189114) (lf 1597507) (lf 1597507)) (node (lf 909421) (lf 124809335406672) (lf 909421) (lf 909421)) (node (lf 3440987) (lf 140748226543648) (lf 3440987) (lf 3440987))) (node (node (lf 11208532131) (lf 1144009973467955246) (lf 11208532131) (lf 11208532131)) (node (lf 100344827885064449117683724) (lf 1144031961552732246) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 974899) (lf 8560172032700990390284) (lf 974899) (lf 974899)) (node (lf 8925904924) (lf 120959031246910) (lf 8925904924) (lf 8925904924)))) (node (node (node (lf 598041) (lf 102263507779642) (lf 140753058463838) (lf 598041)) (node (lf 34637904994319) (lf 837765196256067630) (lf 34637904994319) (lf 34637904994319)) (node (lf 1098999269854691524) (lf 1022405086275698708) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 1153061709118554302) (lf 7010609506107596963860) (lf 1153061709118554302) (lf 1153061709118554302))) (node (node (lf 3288473613) (lf 8926396518) (lf 3288473613) (lf 3288473613)) (node (lf 105015911276699) (lf 6845841460) (lf 105015911276699) (lf 105015911276699)) (node (lf 17248690337) (lf 1022435873809694758) (lf 17248690337) (lf 17248690337)) (node (lf 3522869) (lf 8560136011600552755226) (lf 3522869) (lf 3522869))) (node (node (lf 50031738724379) (lf 112158239719452) (lf 50031738724379) (lf 50031738724379)) (node (lf 1630279) (lf 963882478497087564) (lf 1630279) (lf 1630279)) (node (lf 1958091) (lf 7010402336126691033100) (lf 1958091) (lf 1958091)) (node (lf 3457383) (lf 855785095410728998) (lf 3457383) (lf 3457383))) (node (node (lf 6912598055) (lf 102265185566778) (lf 6912598055) (lf 6912598055)) (node (lf 8117504253868195217548) (lf 125351171489882) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1859763) (lf 7305658328797149446158) (lf 1859763) (lf 1859763)) (node (lf 9060679708) (lf 120960776077400) (lf 9060679708) (lf 9060679708))))) (node (node (node (node (lf 90119) (lf 10604290150) (lf 882809986878046270) (lf 90119)) (node (lf 12416589993) (lf 1026938373388664918) (lf 12416589993) (lf 12416589993)) (node (lf 131405532684431) (lf 1135032458745413732) (lf 131405532684431) (lf 131405532684431)) (node (lf 1040503) (lf 7674728318260832927758) (lf 1040503) (lf 1040503))) (node (node (lf 1812045835) (lf 1026933971449659397) (lf 1812045835) (lf 1812045835)) (node (lf 8781505959233624260750) (lf 95665565417518) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 135804250415255) (lf 124804636852246) (lf 135804250415255) (lf 135804250415255)) (node (lf 3195149) (lf 828750302432985110) (lf 3195149) (lf 3195149))) (node (node (lf 10134659219) (lf 10603937820) (lf 10134659219) (lf 10134659219)) (node (lf 516155) (lf 918836585410691130) (lf 516155) (lf 516155)) (node (lf 8707908163813707907236) (lf 15235514552) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3293509) (lf 8560081971703559094304) (lf 3293509) (lf 3293509))) (node (node (lf 33537319477261) (lf 8053800988) (lf 33537319477261) (lf 33537319477261)) (node (lf 7047028805) (lf 8412679181188222074958) (lf 7047028805) (lf 7047028805)) (node (lf 1941709) (lf 6493974566855176880140) (lf 1941709) (lf 1941709)) (node (lf 3375481) (lf 990895283926171696) (lf 3375481) (lf 3375481)))) (node (node (node (lf 1597579) (lf 963865986695086126) (lf 1153030369411907652) (lf 1597579)) (node (lf 12550758563) (lf 1144039660281905252) (lf 12550758563) (lf 12550758563)) (node (lf 14027448525) (lf 1022405085738827788) (lf 14027448525) (lf 14027448525)) (node (lf 2089211) (lf 828747003763834900) (lf 2089211) (lf 2089211))) (node (node (lf 9887797105876965343236) (lf 117655261069317) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 102266595197074) (lf 927843783054671924) (lf 102266595197074) (lf 102266595197074)) (node (lf 14564384921) (lf 1022407286104293408) (lf 14564384921) (lf 14564384921)) (node (lf 3227927) (lf 140749837615126) (lf 3227927) (lf 3227927))) (node (node (lf 1237015) (lf 95665565057052) (lf 1237015) (lf 1237015)) (node (lf 139650796044446) (lf 963872582355566650) (lf 139650796044446) (lf 139650796044446)) (node (lf 66528037642341) (lf 124809335259198) (lf 66528037642341) (lf 66528037642341)) (node (lf 3260753) (lf 7674728328156437577760) (lf 3260753) (lf 3260753))) (node (node (lf 855771900802187406) (lf 139646433427484) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 6107537483) (lf 113257751560270) (lf 6107537483) (lf 6107537483)) (node (lf 62129722695761) (lf 972878683977744396) (lf 62129722695761) (lf 62129722695761)) (node (lf 3383707) (lf 1044956071641022512) (lf 3383707) (lf 3383707)))) (node (node (node (lf 188423) (lf 7516618757) (lf 8560262142076933308496) (lf 188423)) (node (lf 15906349197) (lf 95664357146670) (lf 15906349197) (lf 15906349197)) (node (lf 14564352149) (lf 1022401787338113038) (lf 14564352149) (lf 14564352149)) (node (lf 2089087) (lf 8560027921910960783380) (lf 2089087) (lf 2089087))) (node (node (lf 113811198828687) (lf 139646903238746) (lf 113811198828687) (lf 113811198828687)) (node (lf 12416516248) (lf 113256543404084) (lf 12416516248) (lf 12416516248)) (node (lf 69825364418639) (lf 1022421580024102948) (lf 69825364418639) (lf 69825364418639)) (node (lf 3195173) (lf 990888685379911706) (lf 3195173) (lf 3195173))) (node (node (lf 5972959257) (lf 963872580610506780) (lf 5972959257) (lf 5972959257)) (node (lf 13624729795) (lf 1135009369001082938) (lf 13624729795) (lf 13624729795)) (node (lf 909411) (lf 124809335472216) (lf 909411) (lf 909411)) (node (lf 3244383) (lf 936849888569327652) (lf 3244383) (lf 3244383))) (node (node (lf 8338730055520019054755) (lf 10603937844) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 114912724082829) (lf 9298185951520720978006) (lf 114912724082829) (lf 114912724082829)) (node (lf 111830139851395718072385586) (lf 140752253452300) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (node (lf 112159112134684) (lf 936856486981271620) (lf 112159112134684) (lf 112159112134684)))) (node (node (node (lf 1253511) (lf 1135009369605242938) (lf 1253511) (lf 1253511)) (node (lf 91277957943850287122169894) (lf 918829988340924462) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1098999269451923604) (lf 1022425976996937748) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 3162371) (lf 1153024868632461332) (lf 3162371) (lf 3162371))) (node (node (lf 5436219409) (lf 139646433280005) (lf 5436219409) (lf 5436219409)) (node (lf 9224218816401005428890) (lf 139646433181748) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 140752254009504) (lf 140752723427366) (lf 140752254009504) (lf 140752254009504)) (node (lf 3473719) (lf 1153035864151556122) (lf 3473719) (lf 3473719))) (node (node (lf 10404368996933625331722) (lf 113255738097692) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 98531217785703672605851654) (lf 112158239834188) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 2056395) (lf 5682263784414951669772) (lf 2056395) (lf 2056395)) (node (lf 3391851) (lf 140749837746214) (lf 3391851) (lf 3391851))) (node (node (lf 95668787273862) (lf 963882481047224396) (lf 95668787273862) (lf 95668787273862)) (node (lf 8707854109071898083468) (lf 7517028442) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 8389599349) (lf 7674638246268285353998) (lf 8389599349) (lf 8389599349)) (node (lf 139647037456412) (lf 127558114279528) (lf 139647037456412) (lf 139647037456412))))) (node (node (node (node (lf 548875) (lf 10604290168) (lf 8560226103384309628990) (lf 548875)) (node (lf 1400875) (lf 1135024764445753430) (lf 1400875) (lf 1400875)) (node (lf 1071971074416656526) (lf 138546787516518) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 17114783959) (lf 1153030365788028942) (lf 17114783959) (lf 17114783959))) (node (node (lf 10403029131) (lf 113258624057422) (lf 10403029131) (lf 10403029131)) (node (lf 7583703081) (lf 1026916380069101614) (lf 7583703081) (lf 7583703081)) (node (lf 9076770979996205891734) (lf 1022407285701640218) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3162383) (lf 7231871356900223533078) (lf 3162383) (lf 3162383))) (node (node (lf 10403111059) (lf 10604183580) (lf 10403111059) (lf 10403111059)) (node (lf 1040447) (lf 9371864826031473524794) (lf 1040447) (lf 1040447)) (node (lf 108203214782563847118798918) (lf 17181376611) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3227975) (lf 936849888300892192) (lf 3227975) (lf 3227975))) (node (node (lf 88521357615255) (lf 125351842578460) (lf 88521357615255) (lf 88521357615255)) (node (lf 13490512069) (lf 9298122896727891165262) (lf 13490512069) (lf 13490512069)) (node (lf 7584211023) (lf 7674566187574735667212) (lf 7584211023) (lf 7584211023)) (node (lf 3473785) (lf 1153025970023153712) (lf 3473785) (lf 3473785)))) (node (node (node (lf 7158066364012550996100) (lf 95666437931054) (lf 8560262135479863541828) (lf 7158066364012550996100)) (node (lf 11879669901) (lf 139648580960358) (lf 11879669901) (lf 11879669901)) (node (lf 14027432081) (lf 124806918930444) (lf 14027432081) (lf 14027432081)) (node (lf 14020088513050675347516) (lf 1153006176934510612) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 13758505101) (lf 117656670634070) (lf 13758505101) (lf 13758505101)) (node (lf 93091568025196665124454420) (lf 102261426962484) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 12765696389844703002698) (lf 846764697520144416) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3195163) (lf 1153025968278323222) (lf 3195163) (lf 3195163))) (node (node (lf 118208171532435) (lf 112155286732828) (lf 118208171532435) (lf 118208171532435)) (node (lf 4228358177) (lf 1026922976333479994) (lf 4228358177) (lf 4228358177)) (node (lf 66528037642313) (lf 1044959921273897028) (lf 66528037642313) (lf 66528037642313)) (node (lf 3490135) (lf 8560181050895361425440) (lf 3490135) (lf 3490135))) (node (node (lf 2214830105) (lf 918829992099020846) (lf 2214830105) (lf 2214830105)) (node (lf 13758980235) (lf 1144027563506401358) (lf 13758980235) (lf 13758980235)) (node (lf 13577312605488510992432) (lf 7010609501709550452748) (lf 13577312605488510992432) (lf 13577312605488510992432)) (node (lf 3506559) (lf 855787295641944124) (lf 3506559) (lf 3506559)))) (node (node (node (lf 1237127) (lf 138547391594548) (lf 1044949469739335760) (lf 1237127)) (node (lf 1062952877965000844) (lf 1144009971319865390) (lf 1062952877965000844) (lf 1062952877965000844)) (node (lf 16443482329) (lf 124806918946830) (lf 16443482329) (lf 16443482329)) (node (lf 14093884496544365527102) (lf 1153018271562596372) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 7600842271574581174406) (lf 125353386098788) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 94905178124558541550665754) (lf 1144027563506122804) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 17248788697) (lf 124805576376356) (lf 17248788697) (lf 17248788697)) (node (lf 3211559) (lf 855785094605422618) (lf 3211559) (lf 3211559))) (node (node (lf 14563877015) (lf 102262098051100) (lf 14563877015) (lf 14563877015)) (node (lf 11953940559313576148996) (lf 1144016568390123578) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 811051) (lf 15235514462) (lf 811051) (lf 811051)) (node (lf 3514795) (lf 7305757420083579682852) (lf 3514795) (lf 3514795))) (node (node (lf 10773132748219717271556) (lf 138549069316148) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 130306155323589) (lf 1135024762163871830) (lf 130306155323589) (lf 130306155323589)) (node (lf 2007251) (lf 8559955861018387841038) (lf 2007251) (lf 2007251)) (node (lf 9060433948) (lf 972886383511928902) (lf 9060433948) (lf 9060433948)))) (node (node (node (lf 1253509) (lf 1026932874152804428) (lf 1253509) (lf 1253509)) (node (lf 105015240155303) (lf 927837187595681838) (lf 105015240155303) (lf 105015240155303)) (node (lf 48934106587207) (lf 124804502634516) (lf 48934106587207) (lf 48934106587207)) (node (lf 3293443) (lf 8560172037099036901396) (lf 3293443) (lf 3293443))) (node (node (lf 14026940559) (lf 138547391594616) (lf 14026940559) (lf 14026940559)) (node (lf 4094124061) (lf 7517028404) (lf 4094124061) (lf 4094124061)) (node (lf 1876195) (lf 1022431476434206768) (lf 1876195) (lf 1876195)) (node (lf 3440955) (lf 1153049058291286042) (lf 3440955) (lf 3440955))) (node (node (lf 102265185853586) (lf 113257751363612) (lf 102265185853586) (lf 102265185853586)) (node (lf 118211393151171) (lf 1026932873280389196) (lf 118211393151171) (lf 118211393151171)) (node (lf 1941613) (lf 6936642381429482881036) (lf 1941613) (lf 1941613)) (node (lf 3375473) (lf 1153025969352065062) (lf 3375473) (lf 3375473))) (node (node (lf 3288670247) (lf 112160790216780) (lf 3288670247) (lf 3288670247)) (node (lf 52232238784527) (lf 8053981274) (lf 52232238784527) (lf 52232238784527)) (node (lf 8389566517) (lf 891813890819145742) (lf 8389566517) (lf 8389566517)) (node (lf 10604306484) (lf 990896384243122236) (lf 10604306484) (lf 10604306484))))) (node (node (node (node (lf 1204357) (lf 138549069406332) (lf 120959030509630) (lf 1204357)) (node (lf 3959775267) (lf 10604118106) (lf 3959775267) (lf 3959775267)) (node (lf 62127843434573) (lf 138546787582064) (lf 62127843434573) (lf 62127843434573)) (node (lf 1693419988264583256) (lf 120955809284110) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 11476787339) (lf 1135020364721520718) (lf 11476787339) (lf 11476787339)) (node (lf 11879702673) (lf 95665028644910) (lf 11879702673) (lf 11879702673)) (node (lf 66526426882073) (lf 1022421579353014298) (lf 66526426882073) (lf 66526426882073)) (node (lf 3326223) (lf 1153018271696814102) (lf 3326223) (lf 3326223))) (node (node (lf 14161240211) (lf 837765192095219740) (lf 14161240211) (lf 14161240211)) (node (lf 69823216705583) (lf 927843784665448506) (lf 69823216705583) (lf 69823216705583)) (node (lf 62129454243941) (lf 120958896332860) (lf 62129454243941) (lf 62129454243941)) (node (lf 3375437) (lf 140749837697056) (lf 3375437) (lf 3375437))) (node (node (lf 105014166282391) (lf 7517028380) (lf 105014166282391) (lf 105014166282391)) (node (lf 14027399365) (lf 113257751461966) (lf 14027399365) (lf 14027399365)) (node (lf 7449927727) (lf 828752500785184780) (lf 7449927727) (lf 7449927727)) (node (lf 3375485) (lf 1153029268558086192) (lf 3375485) (lf 3375485)))) (node (node (node (lf 303109) (lf 1135002771930857477) (lf 990906280519008326) (lf 303109)) (node (lf 12685025445) (lf 138549069316216) (lf 12685025445) (lf 12685025445)) (node (lf 6107586627) (lf 1022431474018287628) (lf 6107586627) (lf 6107586627)) (node (lf 141304224719037) (lf 7010483405318030360596) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 9961448974183116652550) (lf 1144031961552699399) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 1396180759832051734) (lf 1144016568389681204) (lf 1396180759832051734) (lf 1396180759832051734)) (node (lf 104576584825607806998102042) (lf 1022431475360464928) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3473693) (lf 140752253534230) (lf 3473693) (lf 3473693))) (node (node (lf 963857191877664902) (lf 125351036878876) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 175926021685296) (lf 1135009369000984634) (lf 175926021685296) (lf 175926021685296)) (node (lf 128108407095464) (lf 124807858077766) (lf 128108407095464) (lf 128108407095464)) (node (lf 3277145) (lf 1153035864554209312) (lf 3277145) (lf 3277145))) (node (node (lf 10805829777) (lf 95668115652654) (lf 10805829777) (lf 10805829777)) (node (lf 1679437) (lf 117654590013526) (lf 1679437) (lf 1679437)) (node (lf 958547) (lf 7674701295563557027852) (lf 958547) (lf 958547)) (node (lf 10604290076) (lf 1044938479991849020) (lf 10604290076) (lf 10604290076)))) (node (node (node (lf 204817) (lf 1026922978548154426) (lf 140751984640088) (lf 204817)) (node (lf 26941189349415) (lf 837765194242801710) (lf 26941189349415) (lf 26941189349415)) (node (lf 16443449493) (lf 124809334865934) (lf 16443449493) (lf 16443449493)) (node (lf 141304358887615) (lf 972878684514615316) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 2214731791) (lf 1135032459349426276) (lf 2214731791) (lf 2214731791)) (node (lf 105016045559987) (lf 117655797940276) (lf 105016045559987) (lf 105016045559987)) (node (lf 17248788641) (lf 1022420480646676518) (lf 17248788641) (lf 17248788641)) (node (lf 3260721) (lf 140749837647898) (lf 3260721) (lf 3260721))) (node (node (lf 12416458905) (lf 963882476215304220) (lf 12416458905) (lf 12416458905)) (node (lf 13758963909) (lf 927853680270098508) (lf 13758963909) (lf 13758963909)) (node (lf 1941731) (lf 17181728862) (lf 1941731) (lf 1941731)) (node (lf 3457381) (lf 140748494979108) (lf 3457381) (lf 3457381))) (node (node (lf 15369281699) (lf 963872585442574394) (lf 15369281699) (lf 15369281699)) (node (lf 121509793800333) (lf 1144031961552912470) (lf 121509793800333) (lf 121509793800333)) (node (lf 2023635) (lf 6493974567954688507918) (lf 2023635) (lf 2023635)) (node (lf 8926396444) (lf 120960239206480) (lf 8926396444) (lf 8926396444)))) (node (node (node (lf 1384593) (lf 112158239719429) (lf 1384593) (lf 1384593)) (node (lf 131403519221903) (lf 963865983809404974) (lf 131403519221903) (lf 131403519221903)) (node (lf 65426915254343) (lf 1022405086409916438) (lf 65426915254343) (lf 65426915254343)) (node (lf 3547567) (lf 1153035863748902932) (lf 3547567) (lf 3547567))) (node (node (lf 11879587985) (lf 1144052852743716988) (lf 11879587985) (lf 11879587985)) (node (lf 68723570860061) (lf 138546787516468) (lf 68723570860061) (lf 68723570860061)) (node (lf 57731139018789) (lf 140752723509296) (lf 57731139018789) (lf 57731139018789)) (node (lf 3350935) (lf 6494001599448057430048) (lf 3350935) (lf 3350935))) (node (node (lf 18143888236565) (lf 1026938369496236060) (lf 18143888236565) (lf 18143888236565)) (node (lf 963883583378350214) (lf 1135019264605732940) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 8389501029) (lf 8559955859918876213260) (lf 8389501029) (lf 8389501029)) (node (lf 3482023) (lf 846777896827060272) (lf 3482023) (lf 3482023))) (node (node (lf 7046832169) (lf 113260301598798) (lf 7046832169) (lf 7046832169)) (node (lf 100949364644900102929432590) (lf 139646433427546) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 2007269) (lf 1044936278150021134) (lf 2007269) (lf 2007269)) (node (lf 113260301951054) (lf 1153030368875036732) (lf 113260301951054) (lf 113260301951054)))))) (node (node (node (node (node (lf 155653) (lf 10604306522) (lf 140752253845564) (lf 155653)) (node (lf 11879653541) (lf 1135020366399242318) (lf 11879653541) (lf 11879653541)) (node (lf 114912858267791) (lf 125352379547748) (lf 114912858267791) (lf 114912858267791)) (node (lf 991351) (lf 990896381156114446) (lf 991351) (lf 991351))) (node (node (lf 7379454317793767374980) (lf 963883578881130574) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 8781442908838841073806) (lf 9371909855430677545006) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 103367511432038939215151126) (lf 1022431474689376278) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3260681) (lf 140747421237268) (lf 3260681) (lf 3260681))) (node (node (lf 1543675923) (lf 112160789856284) (lf 1543675923) (lf 1543675923)) (node (lf 16980091067) (lf 7600977394952135344186) (lf 16980091067) (lf 16980091067)) (node (lf 128108474179749) (lf 124808529903696) (lf 128108474179749) (lf 128108474179749)) (node (lf 3547567) (lf 7231916398394055458848) (lf 3547567) (lf 3547567))) (node (node (lf 33537051025421) (lf 1144031961552699420) (lf 33537051025421) (lf 33537051025421)) (node (lf 7047028807) (lf 1144026463994839116) (lf 7047028807) (lf 7047028807)) (node (lf 1941733) (lf 6936669403027247153164) (lf 1941733) (lf 1941733)) (node (lf 3506547) (lf 120958628528176) (lf 3506547) (lf 3506547)))) (node (node (node (lf 1335431) (lf 918829990421299246) (lf 7674737355146901635140) (lf 1335431)) (node (lf 1400971) (lf 125354929684580) (lf 1400971) (lf 1400971)) (node (lf 101553901283135817486237712) (lf 1022398488668962828) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 1007707) (lf 828744804740546580) (lf 1007707) (lf 1007707))) (node (node (lf 1155085) (lf 117654589980677) (lf 1155085) (lf 1155085)) (node (lf 483379) (lf 1135002771931463726) (lf 483379) (lf 483379)) (node (lf 1777879) (lf 124804905287706) (lf 1777879) (lf 1777879)) (node (lf 3326229) (lf 120958628315158) (lf 3326229) (lf 3326229))) (node (node (lf 10182728842672787832836) (lf 1026916379263352860) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 140200551768223) (lf 963872580879171642) (lf 140200551768223) (lf 140200551768223)) (node (lf 62129454243881) (lf 140752723607612) (lf 62129454243881) (lf 62129454243881)) (node (lf 3178833) (lf 1153024869437767712) (lf 3178833) (lf 3178833))) (node (node (lf 105014031999119) (lf 138546787516444) (lf 105014031999119) (lf 105014031999119)) (node (lf 15638143177) (lf 1026933972792016974) (lf 15638143177) (lf 15638143177)) (node (lf 17114718383) (lf 846777894411141132) (lf 17114718383) (lf 17114718383)) (node (lf 3506557) (lf 8560226095687728234544) (lf 3506557) (lf 3506557)))) (node (node (node (lf 1613957) (lf 125353251864628) (lf 140752253927494) (lf 1613957)) (node (lf 15906250893) (lf 927837185984856110) (lf 15906250893) (lf 15906250893)) (node (lf 14430134467) (lf 140752723214348) (lf 14430134467) (lf 14430134467)) (node (lf 9445872513900345000124) (lf 1153009475469443092) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 113810124972175) (lf 8926462042) (lf 113810124972175) (lf 113810124972175)) (node (lf 1515672) (lf 1135019264605519924) (lf 1515672) (lf 1515672)) (node (lf 52232909938767) (lf 140752723378208) (lf 52232909938767) (lf 52232909938767)) (node (lf 3277089) (lf 8560009910810986151962) (lf 3277089) (lf 3277089))) (node (node (lf 5972893719) (lf 139646432870428) (lf 5972893719) (lf 5972893719)) (node (lf 4765294659) (lf 9371972912422530613306) (lf 4765294659) (lf 4765294659)) (node (lf 893027) (lf 124808529166416) (lf 893027) (lf 893027)) (node (lf 3473755) (lf 1153049058693939232) (lf 3473755) (lf 3473755))) (node (node (lf 11476967587) (lf 112160789856308) (lf 11476967587) (lf 11476967587)) (node (lf 12249124497688531386380) (lf 1026938369630568534) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 811091) (lf 8560226075896518934540) (lf 811091) (lf 811091)) (node (lf 9060122652) (lf 104465953439806) (lf 9060122652) (lf 9060122652)))) (node (node (node (lf 598057) (lf 102262098051079) (lf 598057) (lf 598057)) (node (lf 34637770743823) (lf 9297996778346138517550) (lf 34637770743823) (lf 34637770743823)) (node (lf 990910679371776148) (lf 1022408384810631188) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 1148555360443678910) (lf 7674692292762348781588) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 5435957261) (lf 8053899269) (lf 5435957261) (lf 5435957261)) (node (lf 9224227824150620029098) (lf 7516930100) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 140752254075088) (lf 124809335062566) (lf 140752254075088) (lf 140752254075088)) (node (lf 3359031) (lf 1153024869035114522) (lf 3359031) (lf 3359031))) (node (node (lf 50031738707987) (lf 1135019264605519900) (lf 50031738707987) (lf 50031738707987)) (node (lf 47834057990211) (lf 9371909871923351961676) (lf 47834057990211) (lf 47834057990211)) (node (lf 1958059) (lf 7305550241306580729868) (lf 1958059) (lf 1958059)) (node (lf 3506535) (lf 936849888703545382) (lf 3506535) (lf 3506535))) (node (node (lf 88859811084653856798556166) (lf 1135009371282964538) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8707800064226900869260) (lf 125351842578522) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1728691) (lf 7969741115451901263886) (lf 1728691) (lf 1728691)) (node (lf 138547525812252) (lf 118759604600920) (lf 138547525812252) (lf 138547525812252))))) (node (node (node (node (lf 548871) (lf 10604306534) (lf 891817186132803646) (lf 548871)) (node (lf 15637815465) (lf 117658348208214) (lf 15637815465) (lf 15637815465)) (node (lf 1071971074416656582) (lf 1144039658134372452) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 7986798679) (lf 882783598598979598) (lf 7986798679) (lf 7986798679))) (node (node (lf 1812062219) (lf 1026933973664432206) (lf 1812062219) (lf 1812062219)) (node (lf 1450033) (lf 1135002771931217966) (lf 1450033) (lf 1450033)) (node (lf 1108004270019068102) (lf 1044959918186889238) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 3244301) (lf 7674566193072293806102) (lf 3244301) (lf 3244301))) (node (node (lf 10403094675) (lf 125354929586204) (lf 10403094675) (lf 10403094675)) (node (lf 4228341807) (lf 918836586081779770) (lf 4228341807) (lf 4228341807)) (node (lf 9003056068993060733092) (lf 14765457531) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3342661) (lf 1153018272367902752) (lf 3342661) (lf 3342661))) (node (node (lf 33537050976269) (lf 138546787336220) (lf 33537050976269) (lf 33537050976269)) (node (lf 5973352521) (lf 963883576800755790) (lf 5973352521) (lf 5973352521)) (node (lf 1957999) (lf 828750301761896460) (lf 1957999) (lf 1957999)) (node (lf 3408249) (lf 1153024870511509552) (lf 3408249) (lf 3408249)))) (node (node (node (lf 1335443) (lf 95666437832750) (lf 7969930296323065118788) (lf 1335443)) (node (lf 12550758539) (lf 10604118118) (lf 12550758539) (lf 12550758539)) (node (lf 14027448521) (lf 1022407284762116108) (lf 14027448521) (lf 14027448521)) (node (lf 2056379) (lf 6936669407425293664276) (lf 2056379) (lf 2056379))) (node (node (lf 9887797112474236461060) (lf 117656670568534) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 33538661720085) (lf 963872580610506804) (lf 33538661720085) (lf 33538661720085)) (node (lf 1777865) (lf 1022408385615937568) (lf 1777865) (lf 1777865)) (node (lf 3277079) (lf 8560136009401529499670) (lf 3277079) (lf 3277079))) (node (node (lf 10256777027746147745798) (lf 1135002771930857500) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 1144019321196232862) (lf 963872582892437562) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 62129454227529) (lf 1022425980218163268) (lf 62129454227529) (lf 62129454227529)) (node (lf 3342673) (lf 8560172043696106668064) (lf 3342673) (lf 3342673))) (node (node (lf 855771900802154638) (lf 1144052852273938460) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 6107553867) (lf 1135020364117360718) (lf 6107553867) (lf 6107553867)) (node (lf 62129722499121) (lf 120958628233228) (lf 62129722499121) (lf 62129722499121)) (node (lf 3408255) (lf 140752253747248) (lf 3408255) (lf 3408255)))) (node (node (node (lf 319495) (lf 8926396468) (lf 120960238469200) (lf 319495)) (node (lf 846773498378748044) (lf 95665028235310) (lf 846773498378748044) (lf 846773498378748044)) (node (lf 14832787653) (lf 1022405085873045518) (lf 14832787653) (lf 14832787653)) (node (lf 14093884496544902529118) (lf 828759098391920660) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 6420178585566483398790) (lf 139646433181703) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 1531963) (lf 113257214492724) (lf 1531963) (lf 1531963)) (node (lf 1576329145188302926) (lf 1022425978070679588) (lf 1576329145188302926) (lf 1576329145188302926)) (node (lf 3260709) (lf 8560081968405024210970) (lf 3260709) (lf 3260709))) (node (node (lf 10268893333) (lf 102260621656092) (lf 10268893333) (lf 10268893333)) (node (lf 14161600707) (lf 1144016568390041658) (lf 14161600707) (lf 14161600707)) (node (lf 909387) (lf 124809066037336) (lf 909387) (lf 909387)) (node (lf 3277151) (lf 120958628429860) (lf 3277151) (lf 3277151))) (node (node (lf 1351717) (lf 10604036148) (lf 1351717) (lf 1351717)) (node (lf 112713566560397) (lf 9371972927815693402198) (lf 112713566560397) (lf 112713566560397)) (node (lf 2023669) (lf 140746884366348) (lf 2023669) (lf 2023669)) (node (lf 113258757996572) (lf 1044942878038360132) (lf 113258757996572) (lf 113258757996572)))) (node (node (node (lf 1384583) (lf 963882479369502796) (lf 1384583) (lf 1384583)) (node (lf 91277957943850287122169870) (lf 918829989548884014) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1098999269854576788) (lf 1022431474555158548) (lf 1098999269854576788) (lf 1098999269854576788)) (node (lf 3195139) (lf 7674701299961603538964) (lf 3195139) (lf 3195139))) (node (node (lf 9731956877) (lf 138547391594608) (lf 9731956877) (lf 9731956877)) (node (lf 9224227823600260169882) (lf 125351171489844) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 140751985574048) (lf 124806919225392) (lf 140751985574048) (lf 140751985574048)) (node (lf 3522871) (lf 120956614590490) (lf 3522871) (lf 3522871))) (node (node (lf 102815008776339) (lf 1026933971449659420) (lf 102815008776339) (lf 102815008776339)) (node (lf 98531217821732469624815622) (lf 1144026463994593356) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 2056363) (lf 5903624713299868942348) (lf 2056363) (lf 2056363)) (node (lf 3457387) (lf 990895283255083046) (lf 3457387) (lf 3457387))) (node (node (lf 95668720124038) (lf 1026932875830526028) (lf 95668720124038) (lf 95668720124038)) (node (lf 1695823) (lf 8053899354) (lf 1695823) (lf 1695823)) (node (lf 8121131109) (lf 990888684574605326) (lf 8121131109) (lf 8121131109)) (node (lf 95668115193861) (lf 17181671608) (lf 95668115193861) (lf 95668115193861))))) (node (node (node (node (lf 548883) (lf 10604306552) (lf 1153035866567475262) (lf 548883)) (node (lf 3154468899) (lf 1144031963700510806) (lf 3154468899) (lf 3154468899)) (node (lf 1071971074416623758) (lf 139646433362022) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 66528306077785) (lf 990906276760911886) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 11476770955) (lf 113258758275150) (lf 11476770955) (lf 11476770955)) (node (lf 7583703057) (lf 1026916380605972526) (lf 7583703057) (lf 7583703057)) (node (lf 1108004270018969750) (lf 1022408385213284378) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 3211535) (lf 7305658333195195957270) (lf 3211535) (lf 3211535))) (node (node (lf 12013723795) (lf 138549069316124) (lf 12013723795) (lf 12013723795)) (node (lf 8523341871) (lf 7896134307331279798330) (lf 8523341871) (lf 8523341871)) (node (lf 108203214782563847118798886) (lf 17181728952) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3260743) (lf 972878685319921696) (lf 3260743) (lf 3260743))) (node (node (lf 88521357615247) (lf 125352379449372) (lf 88521357615247) (lf 88521357615247)) (node (lf 14027399367) (lf 9371909873022863589454) (lf 14027399367) (lf 14027399367)) (node (lf 7584210991) (lf 990879888347234316) (lf 7584210991) (lf 7584210991)) (node (lf 3539321) (lf 7674728336952530599984) (lf 3539321) (lf 3539321)))) (node (node (node (lf 1089541) (lf 95666438012974) (lf 140750642462788) (lf 1089541)) (node (lf 12684976293) (lf 10604183664) (lf 12684976293) (lf 12684976293)) (node (lf 941365585509941392) (lf 1022420478901846028) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 1711436586065756220) (lf 6493974571253223391252) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 918813498284261508) (lf 117656804851798) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 4228276247) (lf 102262098051124) (lf 4228276247) (lf 4228276247)) (node (lf 12765696389844703002650) (lf 1022420480244023328) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3244315) (lf 7674737329858134196246) (lf 3244315) (lf 3244315))) (node (node (lf 711652314142883974) (lf 113254932578332) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 4228259873) (lf 102261427224634) (lf 4228259873) (lf 4228259873)) (node (lf 66528037642281) (lf 1022431477910601798) (lf 66528037642281) (lf 66528037642281)) (node (lf 3178841) (lf 990906277968871456) (lf 3178841) (lf 3178841))) (node (node (lf 2214830097) (lf 927837191353778222) (lf 2214830097) (lf 2214830097)) (node (lf 13893198019) (lf 1135020364117508174) (lf 13893198019) (lf 13893198019)) (node (lf 13577312605488510795824) (lf 990895281510252556) (lf 13577312605488510795824) (lf 13577312605488510795824)) (node (lf 3539327) (lf 882808893406216252) (lf 3539327) (lf 3539327)))) (node (node (node (lf 1368199) (lf 139646903238708) (lf 140751447769168) (lf 1368199)) (node (lf 1062952877562298508) (lf 7527109347266800336942) (lf 1062952877562298508) (lf 1062952877562298508)) (node (lf 14832836757) (lf 1022425976594284558) (lf 14832836757) (lf 14832836757)) (node (lf 115457101795695841518534718) (lf 846777894948012052) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 7600842271574514024582) (lf 125353251962980) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 94905178124558541550600218) (lf 117653784674356) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 14832836769) (lf 1044959919126413348) (lf 14832836769) (lf 14832836769)) (node (lf 3309863) (lf 891813891624452122) (lf 3309863) (lf 3309863))) (node (node (lf 10805780629) (lf 102262634922012) (lf 10805780629) (lf 10805780629)) (node (lf 11953940561512800755716) (lf 1135009369001230394) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 614443) (lf 127558584336488) (lf 614443) (lf 614443)) (node (lf 3375461) (lf 8560136017098110894116) (lf 3375461) (lf 3375461))) (node (node (lf 10773348921001831055364) (lf 139648580960308) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 114912724033677) (lf 1144031961552830550) (lf 114912724033677) (lf 114912724033677)) (node (lf 2007219) (lf 7305586271203111387150) (lf 2007219) (lf 2007219)) (node (lf 125353386082332) (lf 108863999950918) (lf 125353386082332) (lf 125353386082332)))) (node (node (node (lf 1384581) (lf 112157031759877) (lf 1384581) (lf 1384581)) (node (lf 97318524477583) (lf 927837188266770478) (lf 97318524477583) (lf 97318524477583)) (node (lf 48934106587159) (lf 1044959918052671508) (lf 48934106587159) (lf 48934106587159)) (node (lf 3326211) (lf 8560181044298291658772) (lf 3326211) (lf 3326211))) (node (node (lf 10805715085) (lf 138546787581959) (lf 10805715085) (lf 10805715085)) (node (lf 8389107771) (lf 8053899316) (lf 8389107771) (lf 8389107771)) (node (lf 1859779) (lf 124809335144496) (lf 1859779) (lf 1859779)) (node (lf 3473723) (lf 6125057710773940551712) (lf 3473723) (lf 3473723))) (node (node (lf 102265185853578) (lf 1135020364117164060) (lf 102265185853578) (lf 102265185853578)) (node (lf 7896134315035445444742) (lf 9298185946023162839116) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 7584194661) (lf 7010429357724455305228) (lf 7584194661) (lf 7584194661)) (node (lf 3408241) (lf 7674737338654227218470) (lf 3408241) (lf 3408241))) (node (node (lf 7046766631) (lf 1135019266887614540) (lf 7046766631) (lf 7046766631)) (node (lf 52232104501263) (lf 138546787516506) (lf 52232104501263) (lf 52232104501263)) (node (lf 7852564533) (lf 936849887092932622) (lf 7852564533) (lf 7852564533)) (node (lf 102265185673274) (lf 990899682778054716) (lf 102265185673274) (lf 102265185673274))))) (node (node (node (node (lf 1335429) (lf 139648581017726) (lf 1044956072580546622) (lf 1335429)) (node (lf 3959775243) (lf 10604183642) (lf 3959775243) (lf 3959775243)) (node (lf 62127843434569) (lf 139646433427568) (lf 62127843434569) (lf 62127843434569)) (node (lf 1693419988264484952) (lf 1044956069359321102) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 13624270987) (lf 1144027563976278094) (lf 13624270987) (lf 13624270987)) (node (lf 97318457376912) (lf 95665565515822) (lf 97318457376912) (lf 97318457376912)) (node (lf 1549304248486510664) (lf 1022425977399590938) (lf 1549304248486510664) (lf 1549304248486510664)) (node (lf 3178773) (lf 846777895082229782) (lf 3178773) (lf 3178773))) (node (node (lf 7748434236364146507923) (lf 918829986595848220) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 8523341871) (lf 927843785336537146) (lf 8523341871) (lf 8523341871)) (node (lf 66527500755045) (lf 124809335242812) (lf 66527500755045) (lf 66527500755045)) (node (lf 3457357) (lf 7010609512704666730528) (lf 3457357) (lf 3457357))) (node (node (lf 105014166282383) (lf 8053899292) (lf 105014166282383) (lf 105014166282383)) (node (lf 14564270277) (lf 1135020364117262414) (lf 14564270277) (lf 14564270277)) (node (lf 8523735119) (lf 828759097855049740) (lf 8523735119) (lf 8523735119)) (node (lf 3391869) (lf 7674737344151785357360) (lf 3391869) (lf 3391869)))) (node (node (node (lf 565253) (lf 1135002772535476270) (lf 936857580453101638) (lf 565253)) (node (lf 11879620749) (lf 139648580960376) (lf 11879620749) (lf 11879620749)) (node (lf 6107586579) (lf 1022435872064864268) (lf 6107586579) (lf 6107586579)) (node (lf 141304224653501) (lf 7674566191972782178324) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 9961593089371192508422) (lf 125353251864666) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 1396180759026647062) (lf 112156226453556) (lf 1396180759026647062) (lf 1396180759026647062)) (node (lf 1810637) (lf 1022435873407041568) (lf 1810637) (lf 1810637)) (node (lf 3490077) (lf 1153049058022850582) (lf 3490077) (lf 3490077))) (node (node (lf 963857191810515078) (lf 6845530140) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 175926021685280) (lf 1144016568389943354) (lf 175926021685280) (lf 175926021685280)) (node (lf 128108407095464) (lf 1044959921408114758) (lf 128108407095464) (lf 128108407095464)) (node (lf 3293529) (lf 120957017243680) (lf 3293529) (lf 3293529))) (node (node (lf 88521290481808) (lf 95668115734574) (lf 88521290481808) (lf 88521290481808)) (node (lf 44535388921925) (lf 117655261102166) (lf 44535388921925) (lf 44535388921925)) (node (lf 958515) (lf 990896381021896716) (lf 958515) (lf 958515)) (node (lf 10604306460) (lf 140750106329148) (lf 10604306460) (lf 10604306460)))) (node (node (node (lf 335889) (lf 102261426962437) (lf 127558113624158) (lf 335889)) (node (lf 34637904994347) (lf 8412553062806469427246) (lf 34637904994347) (lf 34637904994347)) (node (lf 16443482309) (lf 1044959917650018318) (lf 16443482309) (lf 16443482309)) (node (lf 1153061709118619886) (lf 120958628298772) (lf 1153061709118619886) (lf 1153061709118619886))) (node (node (lf 3288473615) (lf 1144039658604183652) (lf 3288473615) (lf 3288473615)) (node (lf 105016045559963) (lf 1135024762163740724) (lf 105016045559963) (lf 105016045559963)) (node (lf 17248755921) (lf 1022424878693253158) (lf 17248755921) (lf 17248755921)) (node (lf 3375413) (lf 7010609509406131847194) (lf 3375413) (lf 3375413))) (node (node (lf 14563942553) (lf 112156226453532) (lf 14563942553) (lf 14563942553)) (node (lf 125907840344261) (lf 9298086866831360507980) (lf 125907840344261) (lf 125907840344261)) (node (lf 1941707) (lf 140753059471464) (lf 1941707) (lf 1941707)) (node (lf 3359079) (lf 828759099599880230) (lf 3359079) (lf 3359079))) (node (node (lf 15369314469) (lf 102265185321018) (lf 15369314469) (lf 15369314469)) (node (lf 130305886822541) (lf 1135024762164019286) (lf 130305886822541) (lf 130305886822541)) (node (lf 2023603) (lf 6936696425724523053070) (lf 2023603) (lf 2023603)) (node (lf 9060614172) (lf 114361558089808) (lf 9060614172) (lf 9060614172)))) (node (node (node (lf 1646737) (lf 112159112495180) (lf 1646737) (lf 1646737)) (node (lf 105015105904783) (lf 963865984614711342) (lf 105015105904783) (lf 105015105904783)) (node (lf 48934106488855) (lf 1022407285433204758) (lf 48934106488855) (lf 48934106488855)) (node (lf 3383707) (lf 120956211937300) (lf 3383707) (lf 3383707))) (node (node (lf 14027071633) (lf 1144052852877934716) (lf 14027071633) (lf 14027071633)) (node (lf 4094074909) (lf 139646433361972) (lf 4094074909) (lf 4094074909)) (node (lf 107598678076773038304280644) (lf 140754334122032) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3375425) (lf 828753601639006240) (lf 3375425) (lf 3375425))) (node (node (lf 18143888236557) (lf 117654589980700) (lf 18143888236557) (lf 18143888236557)) (node (lf 963883583311200390) (lf 112158240014412) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 7315693645) (lf 1153002877862707212) (lf 7315693645) (lf 7315693645)) (node (lf 3359091) (lf 855785096081817648) (lf 3359091) (lf 3359091))) (node (node (lf 11342766245) (lf 1026933975342153806) (lf 11342766245) (lf 11342766245)) (node (lf 100949364644899552838074382) (lf 1144052852273938522) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 2023543) (lf 140749837549582) (lf 2023543) (lf 2023543)) (node (lf 113260301967438) (lf 8560226102284798001212) (lf 113260301967438) (lf 113260301967438)))))) (node (node (node (node (node (lf 286725) (lf 125354929872996) (lf 140750105591868) (lf 286725)) (node (lf 12416524453) (lf 1144027565653999694) (lf 12416524453) (lf 12416524453)) (node (lf 131405666967695) (lf 1135032458745348196) (lf 131405666967695) (lf 131405666967695)) (node (lf 8523800679) (lf 1153025967741452302) (lf 8523800679) (lf 8523800679))) (node (node (lf 1138699) (lf 963883579015348302) (lf 1138699) (lf 1138699)) (node (lf 8781505959783715651726) (lf 95664357457966) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 103367511432038389123694614) (lf 1022435872735952918) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 3326217) (lf 1153049057888632852) (lf 3326217) (lf 3326217))) (node (node (lf 1812111379) (lf 113260301500444) (lf 1812111379) (lf 1812111379)) (node (lf 16912982202) (lf 7896125300132025040954) (lf 16912982202) (lf 16912982202)) (node (lf 9003074085041039229124) (lf 124809066774616) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3227973) (lf 7674638256163890004000) (lf 3227973) (lf 3227973))) (node (node (lf 18143888187405) (lf 6845841436) (lf 18143888187405) (lf 18143888187405)) (node (lf 5436416069) (lf 9372081008709192351820) (lf 5436416069) (lf 5436416069)) (node (lf 16980484301) (lf 990876589812301836) (lf 16980484301) (lf 16980484301)) (node (lf 3539315) (lf 1044936280431722544) (lf 3539315) (lf 3539315)))) (node (node (node (lf 1204363) (lf 927837189676056622) (lf 891820484667686980) (lf 1204363)) (node (lf 11745452195) (lf 125354929750116) (lf 11745452195) (lf 11745452195)) (node (lf 12396716465226540187664) (lf 1022399588180606988) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 1007675) (lf 8559964871516177481748) (lf 1007675) (lf 1007675))) (node (node (lf 9887580933094851559428) (lf 117654589980679) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 12550824099) (lf 1144009971320422446) (lf 12550824099) (lf 12550824099)) (node (lf 14564384969) (lf 1044959918455324698) (lf 14564384969) (lf 14564384969)) (node (lf 3162391) (lf 101165136855062) (lf 3162391) (lf 3162391))) (node (node (lf 10182836931263069331460) (lf 95664357097500) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 105015844126878) (lf 8412679170193105797178) (lf 105015844126878) (lf 105015844126878)) (node (lf 66527500755017) (lf 140754334220348) (lf 66527500755017) (lf 66527500755017)) (node (lf 3211601) (lf 7674701306558673305632) (lf 3211601) (lf 3211601))) (node (node (lf 720663361889681550) (lf 139646433361948) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 1663051) (lf 9371972923417646891086) (lf 1663051) (lf 1663051)) (node (lf 16040714415) (lf 855785093665898508) (lf 16040714415) (lf 16040714415)) (node (lf 3539325) (lf 1153035865627951152) (lf 3539325) (lf 3539325)))) (node (node (node (lf 1105927) (lf 6845530117) (lf 140750776680518) (lf 1105927)) (node (lf 12684927117) (lf 963865983540690990) (lf 12684927117) (lf 12684927117)) (node (lf 14430134419) (lf 1022398488803180558) (lf 14430134419) (lf 14430134419)) (node (lf 9445872513899808129212) (lf 828752501322055700) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 96217938911371) (lf 9060679770) (lf 96217938911371) (lf 96217938911371)) (node (lf 12416516248) (lf 963883575726948404) (lf 12416516248) (lf 12416516248)) (node (lf 69825364451415) (lf 1022408385884373028) (lf 69825364451415) (lf 69825364451415)) (node (lf 3326241) (lf 1153009475872096282) (lf 3326241) (lf 3326241))) (node (node (lf 2214797333) (lf 918836583665713180) (lf 2214797333) (lf 2214797333)) (node (lf 13356277955) (lf 102262098411578) (lf 13356277955) (lf 13356277955)) (node (lf 893003) (lf 1044959922079203408) (lf 893003) (lf 893003)) (node (lf 3490139) (lf 7674593222366639472676) (lf 3490139) (lf 3490139))) (node (node (lf 12013838499) (lf 113260301500468) (lf 12013838499) (lf 12013838499)) (node (lf 12249124496039062568972) (lf 1026938370301657174) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 811059) (lf 1153035863212032012) (lf 811059) (lf 811059)) (node (lf 102263507337244) (lf 1044939579503476798) (lf 102263507337244) (lf 102263507337244)))) (node (node (node (lf 79791760605869320014184452) (lf 102262634921989) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 34637770711055) (lf 9371783754641110941742) (lf 34637770711055) (lf 34637770711055)) (node (lf 1098999269854691476) (lf 124806918995988) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 17249067261) (lf 990895282047123476) (lf 17249067261) (lf 17249067261))) (node (node (lf 3288604689) (lf 8926462054) (lf 3288604689) (lf 3288604689)) (node (lf 9224227824150620029082) (lf 8053801012) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 120960776274080) (lf 124805710594086) (lf 120960776274080) (lf 120960776274080)) (node (lf 3408183) (lf 990896381961420826) (lf 3408183) (lf 3408183))) (node (node (lf 50031738707979) (lf 1144026463994478620) (lf 50031738707979) (lf 50031738707979)) (node (lf 56630687948871) (lf 112157031874636) (lf 56630687948871) (lf 56630687948871)) (node (lf 1859787) (lf 7674485122781442850828) (lf 1859787) (lf 1859787)) (node (lf 3539303) (lf 120958628446246) (lf 3539303) (lf 3539303))) (node (node (lf 783718705347707014) (lf 1144016570537721914) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 8707854109071898132620) (lf 125352379449434) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 9224480056518695862450) (lf 990883187016384526) (lf 9224480056518695862450) (lf 9224480056518695862450)) (node (lf 139646432673797) (lf 140751985377368) (lf 139646432673797) (lf 139646432673797))))) (node (node (node (node (lf 155659) (lf 10604290160) (lf 1153030369009254462) (lf 155659)) (node (lf 15637881001) (lf 117658348290134) (lf 15637881001) (lf 15637881001)) (node (lf 936862535504150670) (lf 9372081021903331885156) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 974951) (lf 7969885230639977381902) (lf 974951) (lf 974951))) (node (node (lf 2885902347) (lf 113256543404037) (lf 2885902347) (lf 2885902347)) (node (lf 3288719401) (lf 1144009971320176686) (lf 3288719401) (lf 3288719401)) (node (lf 972895731106496662) (lf 140752723296278) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 3260685) (lf 8560009908611962896406) (lf 3260685) (lf 3260685))) (node (node (lf 12013707411) (lf 10604036124) (lf 12013707411) (lf 12013707411)) (node (lf 8523341883) (lf 918836586618650682) (lf 8523341883) (lf 8523341883)) (node (lf 9003074083391570215076) (lf 12348842078) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3162439) (lf 846777895753318432) (lf 3162439) (lf 3162439))) (node (node (lf 10478020867438799962124) (lf 139646433181724) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 7047094345) (lf 963883577471844430) (lf 7047094345) (lf 7047094345)) (node (lf 7584211047) (lf 6936696424625011425292) (lf 7584211047) (lf 7584211047)) (node (lf 3424633) (lf 990896383437815856) (lf 3424633) (lf 3424633)))) (node (node (node (lf 1597587) (lf 1026916381478387758) (lf 936856480941473860) (lf 1597587)) (node (lf 11879669925) (lf 10604183654) (lf 11879669925) (lf 11879669925)) (node (lf 14027448465) (lf 1022408384273760268) (lf 14027448465) (lf 14027448465)) (node (lf 2072701) (lf 990876590349172756) (lf 2072701) (lf 2072701))) (node (node (lf 9731940491) (lf 117655261069319) (lf 9731940491) (lf 9731940491)) (node (lf 11363716799950764785700) (lf 102260621656116) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 1777817) (lf 1022413883174158368) (lf 1777817) (lf 1777817)) (node (lf 3326231) (lf 1153024868766679062) (lf 3326231) (lf 3326231))) (node (node (lf 118207768879251) (lf 1144009971319816220) (lf 118207768879251) (lf 118207768879251)) (node (lf 139650795946142) (lf 9298122885732774887482) (lf 139650795946142) (lf 139650795946142)) (node (lf 62129454227497) (lf 1022431477776384068) (lf 62129454227497) (lf 62129454227497)) (node (lf 3359063) (lf 7674737335355692335136) (lf 3359063) (lf 3359063))) (node (node (lf 855771350710796430) (lf 95668115243054) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 13893214411) (lf 113257751642190) (lf 13893214411) (lf 13893214411)) (node (lf 62129454063665) (lf 1044936278015803404) (lf 62129454063665) (lf 62129454063665)) (node (lf 3441023) (lf 140749300285488) (lf 3441023) (lf 3441023)))) (node (node (node (lf 581639) (lf 8053489669) (lf 1044956073788506192) (lf 581639)) (node (lf 1062952877965000868) (lf 95665565106222) (lf 1062952877965000868) (lf 1062952877965000868)) (node (lf 14832787605) (lf 1022408384407977998) (lf 14832787605) (lf 14832787605)) (node (lf 14093884496544902529086) (lf 990888684977258516) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 7600770206283894702214) (lf 125351171489797) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 34638710399003) (lf 113257751363636) (lf 34638710399003) (lf 34638710399003)) (node (lf 1576329145188270158) (lf 1022431475628900388) (lf 1576329145188270158) (lf 1576329145188270158)) (node (lf 3309861) (lf 1153018271965249562) (lf 3309861) (lf 3309861))) (node (node (lf 10805780631) (lf 1026922976333217820) (lf 10805780631) (lf 10805780631)) (node (lf 1613893) (lf 102262635364410) (lf 1613893) (lf 1613893)) (node (lf 909355) (lf 1044959922616074328) (lf 909355) (lf 909355)) (node (lf 3318163) (lf 1044936279626416164) (lf 3318163) (lf 3318163))) (node (node (lf 55528894275619) (lf 10604118068) (lf 55528894275619) (lf 55528894275619)) (node (lf 121509793849485) (lf 117655261200470) (lf 121509793849485) (lf 121509793849485)) (node (lf 2056437) (lf 1153049057351761932) (lf 2056437) (lf 2056437)) (node (lf 117656670355484) (lf 140750643200068) (lf 117656670355484) (lf 117656670355484)))) (node (node (node (lf 1646727) (lf 112159112249420) (lf 1646727) (lf 1646727)) (node (lf 91277957943850287122137102) (lf 7896134300734210031662) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1761367) (lf 1022435872601735188) (lf 1761367) (lf 1761367)) (node (lf 3227907) (lf 990896381558767636) (lf 3227907) (lf 3227907))) (node (node (lf 10805715087) (lf 139646903238768) (lf 10805715087) (lf 10805715087)) (node (lf 1548349) (lf 125351842578484) (lf 1548349) (lf 1548349)) (node (lf 827491) (lf 1022425978875985968) (lf 827491) (lf 827491)) (node (lf 3359035) (lf 1044956070164627482) (lf 3359035) (lf 3359035))) (node (node (lf 102815008776331) (lf 113256543404060) (lf 102815008776331) (lf 102815008776331)) (node (lf 98531217821735768226848774) (lf 1026932872072429644) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1663147) (lf 6051198665889813790732) (lf 1663147) (lf 1663147)) (node (lf 3539307) (lf 1153024869840420902) (lf 3539307) (lf 3539307))) (node (node (lf 1384489) (lf 112160790069324) (lf 1384489) (lf 1384489)) (node (lf 52232238784583) (lf 138546787434586) (lf 52232238784583) (lf 52232238784583)) (node (lf 8121131061) (lf 8560081961807954444302) (lf 8121131061) (lf 8121131061)) (node (lf 95668115922990) (lf 17181376606) (lf 95668115922990) (lf 95668115922990))))) (node (node (node (node (lf 77978150488493595035746308) (lf 138549069316101) (lf 990910678028714046) (lf 77978150488493595035746308)) (node (lf 3959808043) (lf 125354929586266) (lf 3959808043) (lf 3959808043)) (node (lf 1071970524325265550) (lf 138546787582054) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 13872496543863466164312) (lf 8560226076996030562318) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 13624254603) (lf 113258624122958) (lf 13624254603) (lf 13624254603)) (node (lf 11216124826914795094032) (lf 9298185929530488422446) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 1108003719927611542) (lf 124806919045146) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3244303) (lf 828759098526138390) (lf 3244303) (lf 3244303))) (node (node (lf 14161207443) (lf 139648580960284) (lf 14161207443) (lf 14161207443)) (node (lf 4228341807) (lf 927843783860142138) (lf 4228341807) (lf 4228341807)) (node (lf 108203214782563297027211302) (lf 1022425979681292348) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3293511) (lf 120958628397088) (lf 3293511) (lf 3293511))) (node (node (lf 105014166282395) (lf 1135032458745249820) (lf 105014166282395) (lf 105014166282395)) (node (lf 14564270279) (lf 113256543502414) (lf 14564270279) (lf 14564270279)) (node (lf 8523735143) (lf 8560009903114404757516) (lf 8523735143) (lf 8523735143)) (node (lf 3187075) (lf 990899681972748336) (lf 3187075) (lf 3187075)))) (node (node (node (lf 106501) (lf 95666572230702) (lf 1153049061109858372) (lf 106501)) (node (lf 11476967565) (lf 138549069316208) (lf 11476967565) (lf 11476967565)) (node (lf 1728595) (lf 1022421578413490188) (lf 1728595) (lf 1728595)) (node (lf 1711436586065690684) (lf 828750302298767380) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 1171471) (lf 1144031961552699397) (lf 1171471) (lf 1171471)) (node (lf 4228177943) (lf 102262634922036) (lf 4228177943) (lf 4228177943)) (node (lf 12765696389844702937114) (lf 1022421579755667488) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3277083) (lf 1153035863883120662) (lf 3277083) (lf 3277083))) (node (node (lf 7895918115861830975622) (lf 117653515960348) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 4094042145) (lf 102262098313274) (lf 4094042145) (lf 4094042145)) (node (lf 15638233288) (lf 1022435875957178438) (lf 15638233288) (lf 15638233288)) (node (lf 3211609) (lf 936836689732173856) (lf 3211609) (lf 3211609))) (node (node (lf 1297054836503805968) (lf 963865988372807726) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 13893197963) (lf 1144027563506466894) (lf 13893197963) (lf 13893197963)) (node (lf 974965) (lf 8560136003903971360780) (lf 974965) (lf 974965)) (node (lf 125353386082309) (lf 936852088934760508) (lf 125353386082309) (lf 125353386082309)))) (node (node (node (lf 1630343) (lf 102263507599418) (lf 1153049061915164752) (lf 1630343)) (node (lf 1062952877964951692) (lf 7600896323561772761134) (lf 1062952877964951692) (lf 1062952877964951692)) (node (lf 16443449541) (lf 1022431474152505358) (lf 16443449541) (lf 16443449541)) (node (lf 141304358953199) (lf 855785094202769428) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 1187857) (lf 125352379449349) (lf 1187857) (lf 1187857)) (node (lf 94905178115550791936065562) (lf 117654589980724) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 17248788689) (lf 1022413883576811558) (lf 17248788689) (lf 17248788689)) (node (lf 3440943) (lf 936849887898239002) (lf 3440943) (lf 3440943))) (node (node (lf 12416393365) (lf 1135009369000722460) (lf 12416393365) (lf 12416393365)) (node (lf 13758931139) (lf 1144016568390189114) (lf 13758931139) (lf 13758931139)) (node (lf 109412288176133264657432618) (lf 17181728988) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3391845) (lf 1153024869706203172) (lf 3391845) (lf 3391845))) (node (node (lf 88255274414891845003001860) (lf 918836589168787514) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 121510062301325) (lf 117655798153302) (lf 121510062301325) (lf 121510062301325)) (node (lf 2056439) (lf 1153003977508569102) (lf 2056439) (lf 2056439)) (node (lf 6845333509) (lf 1044943977549987910) (lf 6845333509) (lf 6845333509)))) (node (node (node (lf 1646725) (lf 112159112347724) (lf 1646725) (lf 1646725)) (node (lf 105015240155279) (lf 9298086850338686091310) (lf 105015240155279) (lf 105015240155279)) (node (lf 52232775721031) (lf 140752723279892) (lf 52232775721031) (lf 52232775721031)) (node (lf 3416479) (lf 990906277163565076) (lf 3416479) (lf 3416479))) (node (node (lf 11879456909) (lf 139646433427461) (lf 11879456909) (lf 11879456909)) (node (lf 33539064504349) (lf 138546787434548) (lf 33539064504349) (lf 33539064504349)) (node (lf 1859747) (lf 124806381682736) (lf 1859747) (lf 1859747)) (node (lf 3506491) (lf 6493992592248802672672) (lf 3506491) (lf 3506491))) (node (node (lf 102264984453258) (lf 1144027563506122780) (lf 102264984453258) (lf 102264984453258)) (node (lf 927851487757353094) (lf 112157703061580) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 8389533805) (lf 7231790286609372577804) (lf 8389533805) (lf 8389533805)) (node (lf 3441009) (lf 891803991993270310) (lf 3441009) (lf 3441009))) (node (node (lf 3288670245) (lf 1144026466142371916) (lf 3288670245) (lf 3288670245)) (node (lf 100949364644900102929465414) (lf 139646433362010) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16980549861) (lf 120958628249614) (lf 16980549861) (lf 16980549861)) (node (lf 112160790323276) (lf 1153029269363392572) (lf 112160790323276) (lf 112160790323276))))) (node (node (node (node (lf 1597573) (lf 139648581034110) (lf 140752253861950) (lf 1597573)) (node (lf 1433771) (lf 138549069316186) (lf 1433771) (lf 1433771)) (node (lf 62127843434513) (lf 1144052852273938544) (lf 62127843434513) (lf 62127843434513)) (node (lf 1693419988130267224) (lf 140752253468686) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 11476885643) (lf 117656670388310) (lf 11476885643) (lf 11476885643)) (node (lf 1466419) (lf 1135002771931316270) (lf 1466419) (lf 1466419)) (node (lf 1549287205854838808) (lf 1022431474957811738) (lf 1549287205854838808) (lf 1549287205854838808)) (node (lf 3195157) (lf 891813891356016662) (lf 3195157) (lf 3195157))) (node (node (lf 1220629) (lf 927837185984806940) (lf 1220629) (lf 1220629)) (node (lf 105015911243935) (lf 927843785873408058) (lf 105015911243935) (lf 105015911243935)) (node (lf 57731273498665) (lf 124807186989116) (lf 57731273498665) (lf 57731273498665)) (node (lf 3440975) (lf 7674692299359418548256) (lf 3440975) (lf 3440975))) (node (node (lf 87421577519247) (lf 138546787434524) (lf 87421577519247) (lf 87421577519247)) (node (lf 15638012101) (lf 1144027563506221134) (lf 15638012101) (lf 15638012101)) (node (lf 8523735087) (lf 7674638245168773726220) (lf 8523735087) (lf 8523735087)) (node (lf 3416479) (lf 1153030368069730352) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1155205) (lf 1144009971790233646) (lf 8560226107782356140102) (lf 1155205)) (node (lf 15906250917) (lf 1144052854421438588) (lf 15906250917) (lf 15906250917)) (node (lf 1761491) (lf 124809334849548) (lf 1761491) (lf 1761491)) (node (lf 141304224522429) (lf 990879888884105236) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 81605370723237347941498886) (lf 6845841413) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 11437512784544167936022) (lf 112157031759924) (lf 11437512784544167936022) (lf 11437512784544167936022)) (node (lf 2072797) (lf 124809335013408) (lf 2072797) (lf 2072797)) (node (lf 3178785) (lf 828750302701420570) (lf 3178785) (lf 3178785))) (node (node (lf 1253401) (lf 7516618780) (lf 1253401) (lf 1253401)) (node (lf 1441185969645944864) (lf 1026922976467779642) (lf 1441185969645944864) (lf 1441185969645944864)) (node (lf 15638003880) (lf 140752723689542) (lf 15638003880) (lf 15638003880)) (node (lf 3359067) (lf 1044956070567280672) (lf 3359067) (lf 3359067))) (node (node (lf 1335331) (lf 95668115800110) (lf 1335331) (lf 1335331)) (node (lf 44535388872717) (lf 117655797973078) (lf 44535388872717) (lf 44535388872717)) (node (lf 974947) (lf 855760901323079692) (lf 974947) (lf 974947)) (node (lf 95666437472284) (lf 936853188446388286) (lf 95666437472284) (lf 95666437472284)))) (node (node (node (lf 598033) (lf 102261426962439) (lf 17181671518) (lf 598033)) (node (lf 34637904994343) (lf 837765195048108078) (lf 34637904994343) (lf 34637904994343)) (node (lf 14832672917) (lf 140752723230734) (lf 14832672917) (lf 14832672917)) (node (lf 9445881521099734106302) (lf 1044936278552674324) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 5435957263) (lf 1144039658738401380) (lf 5435957263) (lf 5435957263)) (node (lf 103916399648923) (lf 1144031961552699444) (lf 103916399648923) (lf 103916399648923)) (node (lf 14564335777) (lf 1022425978204897318) (lf 14564335777) (lf 14564335777)) (node (lf 3391797) (lf 7674692296060883664922) (lf 3391797) (lf 3391797))) (node (node (lf 14564139161) (lf 112157031759900) (lf 14564139161) (lf 14564139161)) (node (lf 15369609413) (lf 963882476483821644) (lf 15369609413) (lf 15369609413)) (node (lf 1941675) (lf 5903597691702104670220) (lf 1941675) (lf 1941675)) (node (lf 3408231) (lf 990888686185218086) (lf 3408231) (lf 3408231))) (node (node (lf 1026913085091496068) (lf 102265185419322) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 130306960629901) (lf 1144031961552978006) (lf 130306960629901) (lf 130306960629901)) (node (lf 2056403) (lf 7674566188674247294990) (lf 2056403) (lf 2056403)) (node (lf 8053293061) (lf 1044949475108126800) (lf 8053293061) (lf 8053293061)))) (node (node (node (lf 1384601) (lf 112158239719431) (lf 1384601) (lf 1384601)) (node (lf 131404458745999) (lf 963865985285799982) (lf 131404458745999) (lf 131404458745999)) (node (lf 52232641470487) (lf 1022408384944848918) (lf 52232641470487) (lf 52232641470487)) (node (lf 3178761) (lf 1044956069761974292) (lf 3178761) (lf 3178761))) (node (node (lf 14027202705) (lf 95668115193884) (lf 14027202705) (lf 14027202705)) (node (lf 8389107765) (lf 138546787582004) (lf 8389107765) (lf 8389107765)) (node (lf 107598678076773038304280612) (lf 124807187726396) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3408193) (lf 8560036935707285307424) (lf 3408193) (lf 3408193))) (node (node (lf 33537319477275) (lf 117655261069340) (lf 33537319477275) (lf 33537319477275)) (node (lf 1646665) (lf 1135019264605814860) (lf 1646665) (lf 1646665)) (node (lf 8389501005) (lf 6124994649384040972300) (lf 8389501005) (lf 8389501005)) (node (lf 3391859) (lf 882806693846089776) (lf 3391859) (lf 3391859))) (node (node (lf 11879653543) (lf 113260301697102) (lf 11879653543) (lf 11879653543)) (node (lf 114912858300615) (lf 125352379465828) (lf 114912858300615) (lf 114912858300615)) (node (lf 8523817079) (lf 990895281644470286) (lf 8523817079) (lf 8523817079)) (node (lf 117658348462166) (lf 1153035866433257532) (lf 117658348462166) (lf 117658348462166)))))) (node (node (node (node (node (lf 548869) (lf 10604036101) (lf 1153049060572987452) (lf 548869)) (node (lf 15637749925) (lf 117658348109910) (lf 15637749925) (lf 15637749925)) (node (lf 113813078204559) (lf 1144039658134306916) (lf 113813078204559) (lf 113813078204559)) (node (lf 8523800663) (lf 7305793436785970806798) (lf 8523800663) (lf 8523800663))) (node (node (lf 1006739467) (lf 113258623877198) (lf 1006739467) (lf 1006739467)) (node (lf 8781505959783715618958) (lf 95665028546606) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 119311441649815) (lf 124809334931478) (lf 119311441649815) (lf 119311441649815)) (node (lf 3178765) (lf 6493974572352735019030) (lf 3178765) (lf 3178765))) (node (node (lf 1812127763) (lf 117658348077084) (lf 1812127763) (lf 1812127763)) (node (lf 1564735) (lf 918836584605384762) (lf 1564735) (lf 1564735)) (node (lf 9003074085041039229092) (lf 14765457507) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3260741) (lf 990888685782564896) (lf 3260741) (lf 3260741))) (node (node (lf 33537319477269) (lf 7516930076) (lf 33537319477269) (lf 33537319477269)) (node (lf 5973286981) (lf 963883575995449422) (lf 5973286981) (lf 5973286981)) (node (lf 2072813) (lf 1153006176397639692) (lf 2072813) (lf 2072813)) (node (lf 3252619) (lf 140749837828144) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1335435) (lf 927837189810274350) (lf 8560181070686570725444) (lf 1335435)) (node (lf 12550791339) (lf 1135032461027147876) (lf 12550791339) (lf 12550791339)) (node (lf 12396716465226405969936) (lf 1022401787203895308) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 2072827) (lf 5903651739295679725588) (lf 2072827) (lf 2072827))) (node (node (lf 81000833945388945089052676) (lf 117656804704342) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 12550824083) (lf 9372080992216517935150) (lf 12550824083) (lf 12550824083)) (node (lf 14564384969) (lf 140752723329050) (lf 14564384969) (lf 14564384969)) (node (lf 3211543) (lf 1044936278686892054) (lf 3211543) (lf 3211543))) (node (node (lf 83572884127876) (lf 95665028186140) (lf 83572884127876) (lf 83572884127876)) (node (lf 139650796044462) (lf 963872581684478010) (lf 139650796044462) (lf 139650796044462)) (node (lf 66527500754985) (lf 1022431477373730878) (lf 66527500754985) (lf 66527500754985)) (node (lf 3244369) (lf 990896382364074016) (lf 3244369) (lf 3244369))) (node (node (lf 855771900802187414) (lf 138546787581980) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 5302231115) (lf 113257214689358) (lf 5302231115) (lf 5302231115)) (node (lf 139654017433774) (lf 936849886958714892) (lf 139654017433774) (lf 139654017433774)) (node (lf 3359103) (lf 1153040263674527792) (lf 3359103) (lf 3359103)))) (node (node (node (lf 122887) (lf 9060532276) (lf 1153049061244076102) (lf 122887)) (node (lf 15906349221) (lf 1026916379263402030) (lf 15906349221) (lf 15906349221)) (node (lf 14564352197) (lf 1022399588314824718) (lf 14564352197) (lf 14564352197)) (node (lf 9335178535360133824700) (lf 7231862348601457147924) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 113810124955787) (lf 138547391594586) (lf 113810124955787) (lf 113810124955787)) (node (lf 12416516248) (lf 113255738097716) (lf 12416516248) (lf 12416516248)) (node (lf 69825364451407) (lf 124806919127076) (lf 69825364451407) (lf 69825364451407)) (node (lf 3178789) (lf 828759098794573850) (lf 3178789) (lf 3178789))) (node (node (lf 5972893717) (lf 927843783054671900) (lf 5972893717) (lf 5972893717)) (node (lf 13624713411) (lf 102262635282490) (lf 13624713411) (lf 13624713411)) (node (lf 892971) (lf 140752723771472) (lf 892971) (lf 892971)) (node (lf 3539291) (lf 882806693040783396) (lf 3539291) (lf 3539291))) (node (node (lf 12013854883) (lf 117658348077108) (lf 12013854883) (lf 12013854883)) (node (lf 114912724082885) (lf 1026938370838528086) (lf 114912724082885) (lf 114912724082885)) (node (lf 679987) (lf 1044956069225103372) (lf 679987) (lf 679987)) (node (lf 102263641554972) (lf 140750240546878) (lf 102263641554972) (lf 102263641554972)))) (node (node (node (lf 1187975) (lf 102263507845178) (lf 1187975) (lf 1187975)) (node (lf 91276186993368266130636814) (lf 8412634127599762243630) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 1098997070428668052) (lf 1022420479438716948) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 17249059068) (lf 8560136008302017871892) (lf 17249059068) (lf 17249059068))) (node (node (lf 5436088337) (lf 138546787434501) (lf 5436088337) (lf 5436088337)) (node (lf 9224227824150619963546) (lf 138546787336244) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 140752254075040) (lf 1044959919260631078) (lf 140752254075040) (lf 140752254075040)) (node (lf 3424567) (lf 8560181047596826542106) (lf 3424567) (lf 3424567))) (node (node (lf 10404224881745549475850) (lf 963883575726948380) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 98530627489893313900199942) (lf 112157702963276) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1859755) (lf 639588119208902668) (lf 1859755) (lf 1859755)) (node (lf 3359083) (lf 1044936279760633894) (lf 3359083) (lf 3359083))) (node (node (lf 92370185240710) (lf 927853684028194892) (lf 92370185240710) (lf 92370185240710)) (node (lf 8707854107422429315212) (lf 1144039658134208602) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2007157) (lf 1153012773601722382) (lf 2007157) (lf 2007157)) (node (lf 139646432673799) (lf 14765457502) (lf 139646432673799) (lf 139646432673799))))) (node (node (node (node (lf 286731) (lf 10604306544) (lf 990906279982137406) (lf 286731)) (node (lf 8560118009301034123428) (lf 117658348355670) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 8781587041621250719886) (lf 8053981286) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 974935) (lf 990900779202691086) (lf 974935) (lf 974935))) (node (node (lf 9597722763) (lf 113258758193230) (lf 9597722763) (lf 9597722763)) (node (lf 7583703087) (lf 1026916379398012974) (lf 7583703087) (lf 7583703087)) (node (lf 1108004270019068054) (lf 1022405086678351898) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 3326221) (lf 828752501456273430) (lf 3326221) (lf 3326221))) (node (node (lf 14161191059) (lf 10604118044) (lf 14161191059) (lf 14161191059)) (node (lf 516143) (lf 9298077849736501100602) (lf 516143) (lf 516143)) (node (lf 57731273252903) (lf 127558584041576) (lf 57731273252903) (lf 57731273252903)) (node (lf 3211591) (lf 855785095008075808) (lf 3211591) (lf 3211591))) (node (node (lf 10478020865789331144716) (lf 125351171489820) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 7047159881) (lf 963883578008715342) (lf 7047159881) (lf 7047159881)) (node (lf 8523751535) (lf 7010483400919983849484) (lf 8523751535) (lf 8523751535)) (node (lf 3449251) (lf 855780692532379696) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1597603) (lf 95664357097477) (lf 8560226106682844512324) (lf 1597603)) (node (lf 12685025451) (lf 138549069316198) (lf 12685025451) (lf 12685025451)) (node (lf 14027432137) (lf 1022413881831981068) (lf 14027432137) (lf 14027432137)) (node (lf 1711436586065756268) (lf 8559982885914686996500) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 13758472331) (lf 117656804786262) (lf 13758472331) (lf 13758472331)) (node (lf 11363716799950764785684) (lf 1026922976333217844) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 52232909905947) (lf 124806919094304) (lf 52232909905947) (lf 52232909905947)) (node (lf 3162395) (lf 990896381692985366) (lf 3162395) (lf 3162395))) (node (node (lf 118208171548823) (lf 102258474123292) (lf 118208171548823) (lf 118208171548823)) (node (lf 4228358193) (lf 9371909862027747311674) (lf 4228358193) (lf 4228358193)) (node (lf 66527500738601) (lf 124809335308356) (lf 66527500738601) (lf 66527500738601)) (node (lf 3424599) (lf 990900780410650656) (lf 3424599) (lf 3424599))) (node (node (lf 1318945) (lf 837765198806204462) (lf 1318945) (lf 1318945)) (node (lf 13758980291) (lf 1135020364117442638) (lf 13758980291) (lf 13758980291)) (node (lf 13577312605488510992464) (lf 140749837533196) (lf 13577312605488510992464) (lf 13577312605488510992464)) (node (lf 3473791) (lf 1153049059767681072) (lf 3473791) (lf 3473791)))) (node (node (node (lf 1171591) (lf 8926462004) (lf 140752254009424) (lf 1171591)) (node (lf 1062946280492531852) (lf 1135002771930906670) (lf 1062946280492531852) (lf 1062946280492531852)) (node (lf 14832836805) (lf 1022413881966198798) (lf 14832836805) (lf 14832836805)) (node (lf 14093884496544902398014) (lf 8560081965106489327636) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 7600842263877932630150) (lf 125353251881060) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 94905178124558541550665770) (lf 1135020364117164084) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 14832836817) (lf 124809335046180) (lf 14832836817) (lf 14832836817)) (node (lf 3162407) (lf 846777895350665242) (lf 3162407) (lf 3162407))) (node (node (lf 12416393367) (lf 102261426962460) (lf 12416393367) (lf 12416393367)) (node (lf 11953832472922519257092) (lf 1135009369001164858) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 811083) (lf 140752723837016) (lf 811083) (lf 811083)) (node (lf 3342687) (lf 140749837729828) (lf 3342687) (lf 3342687))) (node (node (lf 55528894308389) (lf 10604183604) (lf 55528894308389) (lf 55528894308389)) (node (lf 121510062301381) (lf 117655798071382) (lf 121510062301381) (lf 121510062301381)) (node (lf 2007267) (lf 6936642382528994508814) (lf 2007267) (lf 2007267)) (node (lf 117656804573212) (lf 936857586492899398) (lf 117656804573212) (lf 117656804573212)))) (node (node (node (lf 1187973) (lf 1026932871938015237) (lf 1187973) (lf 1187973)) (node (lf 97318524510351) (lf 927837186790375470) (lf 97318524510351) (lf 97318524510351)) (node (lf 52232775721043) (lf 124809334915092) (lf 52232775721043) (lf 52232775721043)) (node (lf 3260675) (lf 8560145015501272629268) (lf 3260675) (lf 3260675))) (node (node (lf 11879456911) (lf 138546787581957) (lf 11879456911) (lf 11879456911)) (node (lf 4094124085) (lf 125352379449396) (lf 4094124085) (lf 4094124085)) (node (lf 843875) (lf 936845486160740400) (lf 843875) (lf 843875)) (node (lf 3391803) (lf 140752253567002) (lf 3391803) (lf 3391803))) (node (node (lf 86871821664394) (lf 113257214492700) (lf 86871821664394) (lf 86871821664394)) (node (lf 118211393167559) (lf 1026932872743518284) (lf 118211393167559) (lf 118211393167559)) (node (lf 9224444023323630321834) (lf 828743704692031500) (lf 9224444023323630321834) (lf 9224444023323630321834)) (node (lf 3285391) (lf 990896382766727206) (lf 3285391) (lf 3285391))) (node (node (lf 2751782949) (lf 112160790151244) (lf 2751782949) (lf 2751782949)) (node (lf 44535523106831) (lf 139646433280090) (lf 44535523106831) (lf 44535523106831)) (node (lf 8389566565) (lf 1153018271159943182) (lf 8389566565) (lf 8389566565)) (node (lf 10604290100) (lf 140753059119208) (lf 10604290100) (lf 10604290100))))) (node (node (node (node (lf 1138821) (lf 138549069389948) (lf 1153040264614051902) (lf 1138821)) (node (lf 3154468875) (lf 10604036186) (lf 3154468875) (lf 3154468875)) (node (lf 1712209) (lf 139646433427558) (lf 1712209) (lf 1712209)) (node (lf 1693419988264583272) (lf 1153035863346249742) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 10403045515) (lf 113258758340686) (lf 10403045515) (lf 10403045515)) (node (lf 11879702697) (lf 9371972905825460846638) (lf 11879702697) (lf 11879702697)) (node (lf 1777753) (lf 1022420479841370138) (lf 1777753) (lf 1777753)) (node (lf 3260687) (lf 8560081966206000955414) (lf 3260687) (lf 3260687))) (node (node (lf 12013756563) (lf 95661001654300) (lf 12013756563) (lf 12013756563)) (node (lf 8523341883) (lf 8412643141396086767674) (lf 8523341883) (lf 8523341883)) (node (lf 1908841) (lf 1022431477239513148) (lf 1908841) (lf 1908841)) (node (lf 3342663) (lf 1044936279357980704) (lf 3342663) (lf 3342663))) (node (node (lf 88521357582479) (lf 1144039658134208540) (lf 88521357582479) (lf 88521357582479)) (node (lf 15638012103) (lf 113257214591054) (lf 15638012103) (lf 15638012103)) (node (lf 7449927759) (lf 1153009474932572172) (lf 7449927759) (lf 7449927759)) (node (lf 3219847) (lf 8560172052492199690288) (lf 3219847) (lf 3219847)))) (node (node (node (lf 172037) (lf 95666438078510) (lf 7969930297422576746566) (lf 172037)) (node (lf 12684976269) (lf 139648580960368) (lf 12684976269) (lf 12684976269)) (node (lf 6107619411) (lf 1022425976460066828) (lf 6107619411) (lf 6107619411)) (node (lf 14020088513050675347516) (lf 6936696429023057936404) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 43433863553039) (lf 1144031962022789206) (lf 43433863553039) (lf 43433863553039)) (node (lf 1396180759832051750) (lf 1135009369000722484) (lf 1396180759832051750) (lf 1396180759832051750)) (node (lf 12765696388194831515674) (lf 1022425977802244128) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3375389) (lf 1044956069896192022) (lf 3375389) (lf 3375389))) (node (node (lf 963853893275631750) (lf 6040223772) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 1441185969645944864) (lf 102262635184186) (lf 1441185969645944864) (lf 1441185969645944864)) (node (lf 15638233256) (lf 124809335324742) (lf 15638233256) (lf 15638233256)) (node (lf 3227993) (lf 8560226086891635212320) (lf 3227993) (lf 3227993))) (node (node (lf 10805829785) (lf 95668115554350) (lf 10805829785) (lf 10805829785)) (node (lf 927853687049044106) (lf 9372081009808703979598) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 958563) (lf 1153024868095590412) (lf 958563) (lf 958563)) (node (lf 9060532229) (lf 120958897029180) (lf 9060532229) (lf 9060532229)))) (node (node (node (lf 139271) (lf 102263641817146) (lf 140752254074968) (lf 139271)) (node (lf 1433647) (lf 7896044228741662457902) (lf 1433647) (lf 1433647)) (node (lf 14564237461) (lf 1022435872199081998) (lf 14564237461) (lf 14564237461)) (node (lf 141304358953151) (lf 936849887495585812) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 1140973581) (lf 125353252028516) (lf 1140973581) (lf 1140973581)) (node (lf 94905178124557991190806554) (lf 117655261069364) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 14832771233) (lf 124806919143462) (lf 14832771233) (lf 14832771233)) (node (lf 3457327) (lf 120958628347930) (lf 3457327) (lf 3457327))) (node (node (lf 14563877013) (lf 1144016568389681180) (lf 14563877013) (lf 14563877013)) (node (lf 15369543875) (lf 9372080998813587701818) (lf 15369543875) (lf 15369543875)) (node (lf 1958125) (lf 127558583386206) (lf 1958125) (lf 1958125)) (node (lf 3424613) (lf 7674737337554715590692) (lf 3424613) (lf 3424613))) (node (node (lf 11342749859) (lf 927843788423544890) (lf 11342749859) (lf 11342749859)) (node (lf 130306155323533) (lf 1135024762163953750) (lf 130306155323533) (lf 130306155323533)) (node (lf 2023651) (lf 6936669404126758780942) (lf 2023651) (lf 2023651)) (node (lf 9060532252) (lf 140750777417798) (lf 9060532252) (lf 9060532252)))) (node (node (node (lf 1253521) (lf 112159112429644) (lf 1253521) (lf 1253521)) (node (lf 131404458762415) (lf 9371873826633658515502) (lf 131404458762415) (lf 131404458762415)) (node (lf 52232775720983) (lf 1022401787874983958) (lf 52232775720983) (lf 52232775720983)) (node (lf 3514795) (lf 8560226080294565445652) (lf 3514795) (lf 3514795))) (node (node (lf 14026940557) (lf 139646903238776) (lf 14026940557) (lf 14026940557)) (node (lf 68723570860085) (lf 8053981236) (lf 68723570860085) (lf 68723570860085)) (node (lf 1876069) (lf 1044959919931719728) (lf 1876069) (lf 1876069)) (node (lf 3522875) (lf 8560027928508030550048) (lf 3522875) (lf 3522875))) (node (node (lf 837756402512576650) (lf 117653784674332) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 963880284776317062) (lf 112158239932492) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 7584194637) (lf 990873291277369356) (lf 7584194637) (lf 7584194637)) (node (lf 3457393) (lf 1153049059096592422) (lf 3457393) (lf 3457393))) (node (node (lf 7046766629) (lf 963883580558852174) (lf 7046766629) (lf 7046766629)) (node (lf 100949364644900102929465358) (lf 138546787582042) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 2072821) (lf 101164599984142) (lf 2072821) (lf 2072821)) (node (lf 112160790339660) (lf 990900782289698876) (lf 112160790339660) (lf 112160790339660))))) (node (node (node (node (lf 1138823) (lf 95666437521454) (lf 140750239809598) (lf 1138823)) (node (lf 1400995) (lf 139648580960346) (lf 1400995) (lf 1400995)) (node (lf 62127843418185) (lf 1144052852273938552) (lf 62127843418185) (lf 62127843418185)) (node (lf 1024123) (lf 140747018584078) (lf 1024123) (lf 1024123))) (node (node (lf 13624369291) (lf 1026938371710943318) (lf 13624369291) (lf 13624369291)) (node (lf 434227) (lf 95665565597742) (lf 434227) (lf 434227)) (node (lf 1549304248486510616) (lf 1022435873004388378) (lf 1549304248486510616) (lf 1549304248486510616)) (node (lf 3227925) (lf 936849887629803542) (lf 3227925) (lf 3227925))) (node (node (lf 29139004497941) (lf 963865983540641820) (lf 29139004497941) (lf 29139004497941)) (node (lf 140200551866543) (lf 9298086856935755857978) (lf 140200551866543) (lf 140200551866543)) (node (lf 66528037642343) (lf 1044959920737026108) (lf 66528037642343) (lf 66528037642343)) (node (lf 3457359) (lf 990895282852429856) (lf 3457359) (lf 3457359))) (node (node (lf 105014032031895) (lf 139646433280028) (lf 105014032031895) (lf 105014032031895)) (node (lf 14564335817) (lf 1026933971584057422) (lf 14564335817) (lf 14564335817)) (node (lf 7449731119) (lf 990888684440387596) (lf 7449731119) (lf 7449731119)) (node (lf 3441021) (lf 990906279042613296) (lf 3441021) (lf 3441021)))) (node (node (node (lf 1220741) (lf 113258757996596) (lf 1153035867104346182) (lf 1220741)) (node (lf 12685025421) (lf 837765192095268910) (lf 12685025421) (lf 12685025421)) (node (lf 1728707) (lf 124803965763596) (lf 1728707) (lf 1728707)) (node (lf 9445872513900345131228) (lf 720657310548230164) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 9961593105863934074886) (lf 8926396506) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 12416516248) (lf 112157702848564) (lf 12416516248) (lf 12416516248)) (node (lf 16980353229) (lf 124805307940896) (lf 16980353229) (lf 16980353229)) (node (lf 3211553) (lf 6936696432321592819738) (lf 3211553) (lf 3211553))) (node (node (lf 1677910037) (lf 8053489692) (lf 1677910037) (lf 1677910037)) (node (lf 175925887369248) (lf 1026922977138868282) (lf 175925887369248) (lf 175925887369248)) (node (lf 128108407095464) (lf 1022435876628267088) (lf 128108407095464) (lf 128108407095464)) (node (lf 3391835) (lf 140752253616160) (lf 3391835) (lf 3391835))) (node (node (lf 2617548835) (lf 1135002774213197870) (lf 2617548835) (lf 2617548835)) (node (lf 12249124497688531386436) (lf 1135024762163773526) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 974931) (lf 990899679556829196) (lf 974931) (lf 974931)) (node (lf 95666571690012) (lf 972881985465417790) (lf 95666571690012) (lf 95666571690012)))) (node (node (node (lf 335897) (lf 102262098051077) (lf 140753059414120) (lf 335897)) (node (lf 26941189316623) (lf 837765195719196718) (lf 26941189316623) (lf 26941189316623)) (node (lf 16443482261) (lf 1022401787740766228) (lf 16443482261) (lf 16443482261)) (node (lf 1153061709118619838) (lf 140749837598740) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 2214731789) (lf 7517028357) (lf 2214731789) (lf 2214731789)) (node (lf 103916399583387) (lf 125351037190196) (lf 103916399583387) (lf 103916399583387)) (node (lf 17248755873) (lf 1022431475763118118) (lf 17248755873) (lf 17248755873)) (node (lf 3424565) (lf 990895282449776666) (lf 3424565) (lf 3424565))) (node (node (lf 1269787) (lf 112157702848540) (lf 1269787) (lf 1269787)) (node (lf 8412634141899923931268) (lf 963882477289128012) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1958115) (lf 6493893502061884063756) (lf 1958115) (lf 1958115)) (node (lf 3424615) (lf 1153018272770555942) (lf 3424615) (lf 3424615))) (node (node (lf 1368103) (lf 102265185501242) (lf 1368103) (lf 1368103)) (node (lf 8707854109071898132676) (lf 9372081014206750490710) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1859795) (lf 828753600431046670) (lf 1859795) (lf 1859795)) (node (lf 8053293063) (lf 140751448506448) (lf 8053293063) (lf 8053293063)))) (node (node (node (lf 1646745) (lf 1135019265209892940) (lf 1646745) (lf 1646745)) (node (lf 7010555477762724118670) (lf 963865985822670894) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 52232641372183) (lf 124806919012374) (lf 52232641372183) (lf 52232641372183)) (node (lf 3211529) (lf 140752253517844) (lf 3211529) (lf 3211529))) (node (node (lf 7674638256168252850316) (lf 10603626524) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 8389107741) (lf 139646433427508) (lf 8389107741) (lf 8389107741)) (node (lf 107598678076771388835266596) (lf 124807724597316) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3440961) (lf 828759099197227040) (lf 3440961) (lf 3440961))) (node (node (lf 15944730714125) (lf 117655797940252) (lf 15944730714125) (lf 15944730714125)) (node (lf 4899528773) (lf 1144026463994773580) (lf 4899528773) (lf 4899528773)) (node (lf 16980484325) (lf 5903651734897633214476) (lf 16980484325) (lf 16980484325)) (node (lf 3424627) (lf 936849889374634032) (lf 3424627) (lf 3424627))) (node (node (lf 12416524455) (lf 113260301779022) (lf 12416524455) (lf 12416524455)) (node (lf 114912858300559) (lf 1135032458745266276) (lf 114912858300559) (lf 114912858300559)) (node (lf 8121147495) (lf 1153024868229808142) (lf 8121147495) (lf 8121147495)) (node (lf 117658348478550) (lf 1153040264479834172) (lf 117658348478550) (lf 117658348478550)))))))
set_option maxRecDepth 524288 in
private def p29308 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x36ec73681851e4d46a60bc81851b0905760ae82be804701ac01181dca31f007c010816e8def1bdc381918e8c6f187c31b4753a0c61d4a8d3c4ef0b3218340f08512a34b17bc2bc86318c3e18c28d1c17f191d4196832833aa3430c44886519f83c23d828cec215227918ce30f8632a33707848c55071842a41c28ccc22f0add465e7218d9702fe3b1275fc437098a12ca38fc7790e3d3636262864a9b071bb46c6817f1d7d1bb60bc81851b0518de31b86eca32b1e948c9c6790671443630f910d0c61464615082aca31f1ecc885518da28a462e14f82b6a3131b5c379518783de339a8c2c26f04ea0baa3afd0810df51d663af878f0e391a463bc87588177011c3ca86910175460e314862b04ea0caa8c0c047017545fe2ca85108d031e1c34080648d8b1cac0da86f90d894556212915500c91d5e3ab878f0f3d45f639986a58f2a1a928bdc7610e8545960ac91648efb1e743be85c8a2d306d48b486a88e6b1cd434ec7970d3945e6081812aa15705440994689a1561a228bbc377082945d618b8315154d45ce15c87ad0dcf1e3c37351718be61dfe3c7877f0b911b763ce86dc8e6f1e1c39b516f8d7a45b63ca8690a2d71cdc8b4c7870d8111ae8b4846b177d45a626284c917351c9639291678f2e1a228b2c0f90105458e17e82f3155d458626284c71711457e03281d30d9219fa8aec6ef0dc9456e250868380ca1a0c39c515980ca109c8aad1550d01455e39b91558f0e1c9a8a9c04f0511237646d88dd010545460788082a29f419419c474582ba020a0b9c607098a10dc25987450ea21bd43d882d30a9a194a0b8c173004a05c2235c4c71721118e23185d108d545361a5834508c1197631485a30cb9452e37b87030e8d42f631390bc8e5f1e3c39747218ea21c828a4d03309f23d62843c62502c2421a8a3c7030ded451637487618ef21d82861c625062e430a8a1c31121d51936310864d0b820b3a8a0d0810f3144fe1458280a27b189418490c2a27718ac32085d305c5432627790c8a27303bc066513786ca144289ac5190b6144ce10482c8a2630eb41ef46af8f2a1aba897c68300c944b6103853ca25710dc241511b8946446a894c62b063e1982893c67b0c9543162c7864a8ed71dac2aa47a78c22196a3cdc61f0c0e193a33ac6750f351cfe20c85b28cf7188c3d387ab0cf619d43cc873f218a151431a51258c56191c2e9822105d1437e31183a90afa437a891c2270add44863158227063e168c33185db05d5447e0648410a23b0d741ef511b887a123a88cc5d30bc6119288bc62b044e0c7c2d182e30bb6198a39ec7a90e7919463108650a22b1e6c3ce86fc887f10fc2208030892718ac1908662891b124c2ec848ca2271674310860906361932888c3b5076600c2887c6210c5e443685a910b8c4218142ca864ca213082c29d451589de1452883c3ad21c1197618f865ca20b08040fd8506a1b3159410081fb21b1440e27a81e48ecf19ec3b385548cef19dc3a251018afa43fe263862121fa18bc3cc867b0e7a1e9c38050fd898e0eac2cd86210b6a16e4325907f09610ec63ce873e875f0ec41d78030a0ff41fc39f50fb805a05ba87cc3030b0e093287bc5190a2543d686587aca1e713cc27a8030a1e3181c264864aa1df1e8438dc7790e35191625f85850c8943b620b8410a1d7163c874c6210c121932873c5b121cb1e6c3ce8772a1c7418c3b850e18b123bda86fc7ab0cea1cfc3d3867b0f3218bc2dc84b0a1bb163c86dc6210c9943662ad85f90a0d435e27885f50afe141a86ac62106221932869c1c703d543460648227063a0a12867c2270509433627885831ded42d685a87a68dab1b54865c78f0ebd0b0e1618554a1930d9428a50c78aaa1d0c3bc876aa18b188c25885b90c65430e15182cea183085415182d68c97188432550bf882e16ba85ec4bd0bee18fa85dc4b1078642e639e87a90e3142de39e90b58f521e6236bc7790dad42ce01e810f024d1a0e3b78682a1630d141ba50af808207ec0e081dca15b1a74855c7970d7d043e087810d0bc942a61c984010865429e2ed85e30915429677f81f91e2d428e01f815501054286103853aa13f014c10e821f03c942760fe81fb04993ca67948f2b070a3cda84dccb7070232e2794c38d07123ca277ec39107260f7a77bc62b044215ba779cef31dfa07bc77b4ef383e607dc7794ef583f207dc77a50998216049a84bc3250b460ca284ac1590375424e02a839701053ce67a185ad1e71424605985890499423e163807f0a791b263cb86c8a11b07ec8464001801e00040e8508d80a607040f3427184e2422e02981fd03d11c363ca870ca11310bc04146378cf61e6431b508785aa171c25b50858c4e15fc2fa86408a87150c31b87990cf61bb43bd82cf0aa217222a1c5430a8e1724167877f0f1e1bc2841c5a5082942063d486eca0ff19d43d5507d8c560c0c2c386408a0b13c4282507b8d521e1c34a47018c42166c1d5864b0b7e12c233cc6790e0141e631a8547059d41de278835d0a1941d631086090c9d41ce3d586ef8f3a1bba838c2a1059d41be1ce853ca0db188439e873f0cf619d43cc87ab0c5e1504325506b8d221e5439147698c56088417142c38f3a1da2160c2c300fa0b02834c5e90afa18c2833c5ed0c31419637d90638f521e9a29bc5f70c8d14d629a80810a6d) (q (ReplayFast.packedGroup 6 0x1dc14d5283844e0baa940c3a9078949fe2fe864e8e4b1c94054527d8afa18d293dc111026949e614f82b8a4ef158c1755275839613f2939c29f0efd49c62a982d6a4df0bdc3c0526d8bfe1dfa935c5470c6149a610e8284a4cf08742b752658b460c7c33152638cea18c2930c2fd0675497e101829aa4bb0eac2cf83faa4b70b742f251b9a3720ba292cc1e1057548d632f86610bb648d292bc08f006149563068603181d494e17c925182c205ca900c5f1240147862be91e0a49f052c099524d8c1a07848d39145a28a0ada925c3010be218ca924c74d0c31491e33f8798a48b1a0434a52438bd2472a920c56d04a148fe15182d0a47b054409c523ba4762be417a8b4ea4770c0417c8ab2a4731b842e4523783fe07a291ac56305c548ce03d835ea4631194231922f8bf20d7a916c43d08c948ae0ac82c6a4530b047f3522785fe18d2912c2db02e1091e123856ea447053409952218b06143290fc5a50add48763a686f0a42f17f490b521b8f5619d431752198af217bc31740d38132034a115c229045610fa90bc5e920db41b425885450a9618bc85a864aa42b1c0c3935213a0c612c42a5864aa42342d4318520f868a0dca906c631241745041685209a4061e2a903c7410961481621e8460a4070ec42585201860218c28ffc34f0e1601928fec57f0bea18fa8fdc7870c2a47e63968788a3ef089c144476d8cee1db28edc57f23b547d604b80caa3e719d43c551f1829e04ca8f7c42d09d542ee85d802d06e914e61068538a3db17ac28d8616a3d7083429e51e9897a1192112c285050e08940f351e782aa049a8f2c09701a5478e0878126a3c342dc31851df86ba11828eec5f90a09476e2fa8504a3b312ec1ae843d094617e4230511d88520eb42c084bb2239475e2c0911ca3ab025c06651d388520eb420551d184020a028e7c5a30f4d47362d18660a39715f431751c98b0217e41ae8504a38f15fc85e51c58bd2470e2be9179238342dc31751bf81e203428dec71f0e8546162d087a6a2ff1614260863ea2f310dc8b2c3a9096144de1d584b0a183044409950bb891a122c2228132a167082c29e50918b42196a38ec71d0e5e1202847c0ef01a110362b0840ca10f0d141bb5079809a4702838c04d237d3c9e31190ba9d7f187c2a147a98c3e41e23cec04f23791e5e00f8f268f2b0ea484341738c4a05ca3c7c15321651e3601e90908f0f182c89b47858412423a380c4c70e011e0e31591848ddb061c37647818c4a41c23bdc04922f11de6277917e8eef08248b2476f8c423afa3adc31521811d560fa800085a7189416944fb89da13ea090c03702411446277851083a700e40e941d5807207520e8c03903a10d3e01d834e86a300ec1a840a9806a02a2052c0350149029e01a80a6815700d4055412b809204aa05cc047017102f602380bc817f011c05f41e38096078a092c03702490d4e01d8352824700dc0914369809a0da21b5c04d06d50d9e026836686db01341b6464f8c42193a289c4ef0a251d463ce87548cff1ea433f472d8f521d6a394c7a90e591b8e3d486e28cdf1dbc33747078ede1c1a365c76f0d951a363b7868c8db31dbc36c46978ede1a5a389c76f0e511c463b787128cdb1e1c33647058f0e1c12354c7870d511a7e3c3869e8e071e1c38846eb8e061baa370c7030dc11cc63a887308d771d4435d476b8ef21daa3a7c7790eed1d363c7878c8dbf1e3c36f46f98df21d3a385c6f90e151cae37c872a8e2f1be438b46d38e9a1b4a366c74d0d9919ae3cb866a8d631e5c35846698f2a19a2367c7950d9d17263c285c88edb1e0c2e446858f02172233fc77b0b9115563b6855480cb1a14032467d8cfe0192339c67d00c9005633980148cdf19bc00a46718ce20052336c66d002919ae3358014a1ef163427790f6859f189416742d78c4a0b5a168c62505a10b5631282d48c5f187c31746358c3e18d2834c61f20d1194e3108652896b188c25a44b98c4612e2258c623096112ce31184b2896f188c25b44fd89da13f227fc4ed09fd46c602a91b0a15701448555139809e44e2894c5a322511e9e31487a6a1a7014c86945378c4e14da882c4f1220942c602a90b0a1f3088487c50d18b4a4342322c6270c8943c62cd90f0a13300fc84c41e580a607920f3c05303cd07ae02981ea86ef01541bb437b80aa0dea1bac05506e90dce02a837286f301541bc465f8c52197a330c6290cc1196e314865a8cc718a433141e980a607a2175c62b05d5190e3138642816700f405941c989ea0722093c03f024d033e02780ce81a7013c069413580a204d209bc051026d04ee028813a8273014409c40d1809e0342065c04f0195033602780cc82670144099450789e2141a285c4f10a15077602081dc86bf010c1af42e38c560b8a172c62b05c90b9e31582e685d318ac174450989e21422286c4f10a19191e31386468c83189c320463f8c4e18fa8d7c61f235d46b630f91ac80470104011510380a6440a334c6690029470607491bf870245528dec0cb0132026c2b751bb86ee13cc1a585e4a373159c11582290bca46de2218445006146d62b38565014243ca8d9c02d004a0eda8d8c3fd06920dd28d7c6230c4a2ce28d6c6230c422fea8d5c05509193dc627684ef17fd3816702825f1ee145de72f81791db13c9e01483b522ed39b621e84669b77) (ReplayFast.packedGroup 6 0xb049d353b789c2135c31f53b5829a4ec60cc81baa2fb04ac8be849ca74f4ec4689539da73a4e9c4c7c51f0a52263a9d9c17b27654e060a59380a767037c04480a50d131a240da53b18c7a34229c8c4f109ea4e429d7c02501654eb60a0812aa75701340248c80a753175c2ef848ea74f13c49d2c9990a3626429d1c4f10a694e8627884f5040e07728c6c207049d1f06306830f234e07848c647bf8f821f0c04147bd8f7a1efc04143cf879e0e641af538b807e4e2a9cfcd2f199e13e46a9539d89e24e6e4c989a10a32266a385c0650e160d4a9ccc7ab272f1bbc1685395987a06146375393997a30f40c2817b18de4dbc6505391840a07729c7c14503e64c129c6cd391a9611ec644507987de41e29c5c10b012243ca9c4c5f50c8d4c1e2c785fd21b5375602493071ba91a0e341849ca70f155c2ae8284a70b1c4439c53838b061412983c04b1bce4c1c6fd52db82a24b6a9c0c109024d1c1e24e83510e0e1ce29bfc02d06ed4df60ff81e6a6f704240a58136a6f317dc8bf5377854a08a4171537582a6049a9b9c50d040e14129b8c58904a54dbe0ab9098a64317ac990536d81da47d29b5c051009e06b2924c31120ea49243d65317a62e1e223a8c751124d4d9e23383d908c947868f09178a6b7484432551fb886e4d8a836c60720d91e1e27787868ea324848fd87510bc610d49ad892d2666158c2d0891d075623f4190933b05d624ac0af85750c5e4d9685b84b6a6c718bc85b9136a6ab168424951fb8ea217649ad936312591d463a88924924719d49754751a67624ac4949365123e24849ad892d26d64d9c28f858d09de18042ba933309861e1c8fd91c30eba125c48d875109764d54491536ba6b624b49b2891f1252147c99d892b0aea24a4300936b064223f29b5c5db2666185c110878b05c619d41768630a6d318bc8f98614a6cf24742d093629247248c23053659252249428f858d26b624b430886032666185c3c887610a220d84251848aa6c7124c47e52fd83ee4bf28fdc59109de147c8fd53618e5a1e629afc7a10e9e16ba9aec07702654d6e99d892b0aea4ccc9ad862e92474ccc491535b8f32418c492931b8622442a491c34d06ba4c6c4914d8d8c0e36329acc58304a14d563b0879126a94d5e2948614a6ab4ccc2fc892912464d4e2948616a6a3130429b534fa28e1ecc86d50778bf241da9a6d33b12554d2e98f8614a69318548fc8510a68f1684205533b8bee4cea9a2d0db0a9a0b3a9a1c61726831d343ba533ba676246499fc58706064cf299dc5872672199449689290bfa249c2c7830d21b61eb43a693332676145c30b533d897a191a99dd3390cca24b449485fd124e163c18690db0f5a1d3436f9333097a191c176891705420ab430b81cb0a52141c49153398b0e42f299bd2a121b547be0dc91eea4734b2414f9238a66b0a7c33f500b86ca402a326c58f061a1932999c9290bda245a3afc75f06714cc628b91c8a65f199485e532d8c06185a898c42922614c6698c87aea65715d491353298bb60ba2993c7510ee54c9696287aca64714a427e931f0c2d4c8629484faa63f1d443c552758d2249d298ed06321b54c6e28c84faa6331d3c2d85317a0c6192a17bc5f105ee18c298ac35d08d14c4e1798634a62304dc08ac115022617921f4c08f01d602cc96780cb07c30eb42d292f48027004c00683ef23020d9c38b869887bb0fa42ad83e0879b0f741e6856e8d8b039c36284208e130a9411482e88d470dfc1a181230d460d3a366c6cd0e114c3e28781e2a61b160c283530b81ce4c2636081b4a60f053c0ff82c4a60b037c01a8049020619f434e9300a60715742b683e4a603061409152ff820a05e409144138e2e1ab2206c40d08254bf60258039037e457c0f186cf0d8e19cc29581d28d1f0d3c385868ea50b01f494252fb8b96176423252f98b460c8c33052f78aae15841f252f58b12499a351c70b0d454bce37d833aa2bf00e4290851922bd4bc61d1853c8177022c05d52ef8406094a855c1112155439e2ba90e6a5db0e0c340526181020a6a88ad261222a4bae2ba85f105fa18c2974c55b0ada0932973c3c907ae15ba972c44708aa179208bc1170bc94b8e0818122a5c307140ee45018a02077296fc1fb03c94b76281853ea5b7121c09b52d9820a05fc09152d7812202ca96ac0872302029c969d1670d254b4609086a7025502f604380bca59f023c07580cc8c9b18942de876b0de61ebc32645bd8b7a1714966d0db20e60b3a965c20303b9439e873862ea5930a7c15652c78716039c8aa52c58e9a185a961c4c5242d4b061788942a57f150486d52bd8cfe1e2295dc2a31d7d4ae63ab84faa56f170416752b581b6036478252b3811646026ecc0e701ba3762723c037007600e472352b1871635128c1c0ef04ea460c3ce52a980f24aa2957c5ff0bd2185c3c8878b0ec219d428885410c614ab60a782c6a36f46dc24752ab8bb6178c24752a980ee0b1a953c21504d54a961c89086a5431d343d641d1837e074283ec221254241f2951c22105cd4a862e982e8a53f42d431a529d85160a0a94dd0b50c654a660a68138a52f03b406846a78d3a1a9a94ac09102dd4a4e04b816ea5231674329528f8dbe0aba946c55d05d14a2e93e8b668cbb0c7c113865d0bb60baa944c5e90c651a3634686a0a50f0a8417782d0a50b))) (q (q (ReplayFast.packedGroup 6 0x4c1a98cc58f0ae64c1c2949318a97f0bcc10a91a5228244f2a5ec51b234d52ee17986310f3242041868609227a15349085135851e44d2a5cc5990a3251baa5bc5f3296b14a499654b3804e00ac0b75343a68616c2a58c027043e4fba89dc587044244eaa57c31b295b4cb4937d2a1260d484690890da85ef0bdc8a0926ea92f0bc4a4b515f8a46457a8dcc62b2371486e2ba921aa94315d4a5053f5828a4fd2a0cc37f28314fa603593e8a7ef01349fb52498bfa49229f3c31127cd4b1e0a492c6a37701548dd4f2787523c9a861c60921850d3e1c5834ea8df15d4a375169820e45a29adc5fd26b54f862ac93e080270374009530582824c12927c109249d16f610692f08a9315242de545581ba5152a08c0dd2821504e06e9412a81b0e24a0653ff82864ffaa55c14127654fce07793f2a603051498052d581ae4b52987c1f3261d47b62ff91ec891305442444503840e140aa54c3a1216514061038500a84f03aca135429829650a296ec20725b9529e10081e6a94b184493241d183de0742990c57326411e1e2cb8786a0fb0c0c83e40bd81ae02f295ac0dd256937660748dd88ef704fc3bd47798c0a1de23adc6250eb524663a88918a92703aca49409981de02626eac0471ba94efe07593bea6a316149a8520f8722483a8d8c393236142c61c890b0a69f16940648288a1870c5c9a790c2a93b0bbc147949ca9470bf4147919525d5486e90d90e8a9434844874549f830a394a8c8c5ed23211cd60a38734a93b0c2c3af9402a937131c25a54998a8a12d2a4bc30d02c24d3c16947458ec2144a366c5410a8e4b3224fc2090e891226244813689371df437282b680c3126c030849e8a1717e42854353871213e405983b906a61b34a4654958b0a191aa49c08f259e16940655385a70a1272a48c02b026d523e02481430d0152360f984f9037e074aa45c3f1017d52262ad8410a90f082494282c68a07140c0ee434f87e21082005c03b0e0a1a04005834ea90b158c2b68414a90703dc1ea92d684f709ec2b754818aae158c126547f81e2033aa3ec09f013a15baa27c0f7289d51ee88281e6a8f303f421952df83824b7aa3bc57d07520efa8aec2a3057a4574167547585fa46948f991eca8e70e9c1df5471a1ca16caa37c28f0b6151b6900829f248d51ae27985df0bae122ca34c39306e9519e5098a050986287a143c153037509fe143856304fd09ae2c9826aa8cb13bc2c68766a71315fc9c454638f561bbc91f54618b120f7aa20c0ed23a94d6e2f4935aa5c704fc97141198d02510208bc119022d5176043945ca8bf14d483bc58120ed517606b80a6a8b701f403c81baa8b34b9c059545780760e148975455811650429e8c17b006a039c0a080490cfa459c9e85309a5da4c22344c689014d514607b9450a8a70ee42105451804a513e1e980b2a89b44bc36181b4a79303dc9e454418d2a4602347c3bd0d1e51027bcc3a10b0614fa12ac2c11ef1092e125855d04a9512e209836a8e0f064c1f4405f80c6017c3835449872e0ddaa23d38303b951161ec80b2a88703cc059544181c60ef4053543f8112029aa1ec611280945a60a09169025550ee1068082a873035c1de83f125a950de0c8927aa86b021ca19c0d7230150c60888136a85b023ca16542f870a0ef40c2895b0d8a130c4ac542d81d602caa15c19d280d50a608481a30269509e967831d277d509621087270e461c148b6834f0022460240ec109026d206e40e881b0105508e2d086608f1b02443c652ed809a4bb2a10c0190042020a0e2c1c50551507e00b801f010550761c083ed0841506e1a3835ea83301341a191fea5ff051497f5417823205d2a0ac093012a15baa09c3f1230150461f79180a7b700dc9ed540f832e0fa2a06c3430a1e0da2a05c1a123e9502625e86438bee190aa03c15124f51c9601e80f30105108e1c280dd077a021c3928422880b0ffc202856ea80b168433153d7881a0eb420592f70b4a4f5aa01c2ef06161e02a00c5e90c6110263048311229e436a13cc407081215ba137c26f04f215ba9ffc47b02554b761ce92dca2d706d48b5849c8e6b048c39a849ca7fb00a406753fb83de06fc0ea53f9841a081428353f78e2244bc00383668133026413780cea7eb06d48568122a7e709cc0f28027019d35a604580b88ddb1bb46b4817d1ae14fc62fa81dc9b4b368c1988da4992f325c0c4817d184d4fbe126825301ea02ca9f0c56709e213d49f080b300f203d40ee824ca7db11ec64553eb812e43ca9f0c56727c14fa6027806705120a6a9f3c30913c94f966638cfd055631929f1c0d918a94f8612992cb04a14f7e2d68cb8a78f1d3c3a14d318a322dda696cd2d1a620e146a25187a78e461c66953dd8292051463653dba25e1a8409153d981d64f5e04780ca992f325c0bd8c32a7ab33f40c48c30a7a7010401e8252a7a3037c9e7c08901494f3667e833519d54b2e27884f525954e9e260835ea67b161c2e793a726794f2e1918662a7930f5405953c783ee07cc6624d2d871a0e246964c6798ce061c0be8c5e98cf319c0bc8c96a78b037c0738c38a787173c23353c1803e019c059415582aa44ca626c04b008e31329dfc08f019d427684e81e699ef4d042d84cd599aa33dc0f88ce699ab07e40f98cd4a77b1aac09553bba73a356a9dcc5ad19e54e76278939ca74f) (ReplayFast.packedGroup 6 0xc5c1518603268a1d3486586e70d9a4b3416094c505720adc37d871906720cec0a080e50d9e15342a9821921b61eac3778295247d1b3e861858f0b2a2bc214ad4ab020e0a540da84bd15750a560f886bd0d861a9436786d903c60a5428f877927fe186a55dc1af02be058456f95090b0e09142869077069a0f1455d484982c248fa39dc0c905050016afd831705460bb4a6286fb06720cec0728603268a1b9c15b874d2b0e0ae40a1854908e6012499681f3071e4b3424e86830e76001442486d32ac2078aafdc2ed0c060c5c1518549268a1d3437386df265a0abc30c82b9020604fc1c7847322f957e60b09504abef0ef404455f58b36131c32955ef8b3a57baa5dc2a3062e52eaaf9ce691c8605f40c48e3125ae35eaaf8c21d050508b6116823d0add57be2cd8a74abdb0bd44d1535984424d62af5c51f0ef157a62d29266a64f14a499354a18b1e5282af3c5750c5d57961ef83a129b9491e27692472431578e3cf924aabc3010c01e83e6abbf4a3c3cf55dd83c21bc437382b6abb7147ca6c55d9822a04ea90dc58f2435575e8468280a69714a49a59320abab08040f455d38a3e1442ae8c5fd21891dbe3b7907fa0fe3632ae7c58f1b195736a3e8174ab970244a2152cd8632167410a92ccab9302d414455c783be536aa9ed53d09711d9e2cf83a70ecd55d61d59574ab8b03240d555c38ac60942ae0d3bf035156fe2ca8514ab7b1e8c92555bb8ae61daa9f9c1fd27e556e60d781a6ab6f18442f24fbfa0f646027c0cf811f7d04d60a58134ab5b0c4cad655b5aa1e0baaad9c0c904fd56c67e3863d1f8156be1b081e10a2915263108548a9771b34a5d559f8c4a1bbcacf55ad8b3a436aad5c58f0aea484298ed31d0f3156a617f8632a68b1bc49a245498a9217243bf9147268b1eb49a245498aa21522ad3c1ab034e025c067529b8b3a0c4c17f929b21b502a604380d70151110e247848d08860dd2891c6290b46448a930c07b24c1569679f8e7f030a3722ad1c3210cbd568611082eaab3f17143be559d8c22124aacdc3232809487690e9550aa8751f4aa14d7f831635faaccc6e30df5565e1819388ab2b0c0c3b4521da43a561aac9c37509195646ac38789266b180c99a52678b0e4cf493354f9851e53e2ac7c6112795563614785930b65562e02180410a195626308848aa797168c9e555878c061862ac2c4ef0b2e0eac3b5526d89de49b2ac1c66f0d414aee17983092575150e179861f06120a8c3078542ab0342042e2557f885213922e2c5510b8a0b3aabec17f1b25141628b834d0a0953fe21494feaaf7089c18e82e6aaf30c74a685577874e1daaabac59f0ed555ce1f68510aae315b412755158b1a545295dc603257555be18789baaadb0d8428a556b87520f0aab4c15f096d559e2c6851f0bfe144aab2d1f325d5558eab184d909aa3cd2ab1d04b09c23cea344d16f0369022604480df02f61a22856d0ad0369558628f85ff0c2d557e28f946eaabb0584aadc2f12aa144fe277913e8ce31b4c3385559883251caaabc1612aa555560bc833aaaa70c2c10a82d2aaa30c2491f554f87621bbcaa6c4b72a97154c16955498b2255028c8c2ef2321551e0488174aa8b06540dd5543822e05d2aa0c4190b5d4c9e99093270b5d07fe0ff827eaa7f1cf425b553d8a9e1dfa960c2ef258154ee0b08a1ea27f182c3bf46d583be44fc19c426984d21b5428955398ae614a467b94b68ebf0854147875f059d54de2d09512aa6b0eac25b55338ab615b41295513875a544a13dc3ad04f6544aa98c041007a092aa97d4b5263e4c82a96c66513c554ae20883a50ed554a62bb857316e5549e21483ad07c91b6e68586daa4e7180c9395525874e0f12a91ce651b66061478f552183163c7a1a3c347076d547e17d89d0aa3b060475e551b8a3e1f02a8cc3ab09711cfe2c8873eaa2f0784a6d55158a3e16c2a89c4290821544618f822705cd543e2ed8662980b3064602851b182154362948c1487b70f2c1ed856ea5070c7c941550b89de18340f0849a9dab3b546d3817b1e21542676b8f1502f636aaa83d2851fa14c8e2b993229af3061c0c48d78aa0b0ea425b5503a5a602f2a80d41501654fbe9f7809104a553fe1d6911ea9fb155c2b083dea9f7161489854f98b2616c287dc02921f553de1d886fca9eb01943958420a9e701ec03f81baa9e3145c0e58506a9df3c1c72681791d9153b676b8f1502f2396aa75ce5b1dae05fc6d54fe383be44fa396c72d0ee13f4607c81ba9a17342c683867e9d433f8c750847f1fa1300628f8c00a9d3027c04883e49f033e041998f12a9cf014402781aaa9cb0c3c55254e397f22ed42618bdca9c30a94a5982eaa9bf014c8a954dda6e614f428254db8bfe163428f851323f2185aa6cc74d2659535e9a0932ca9ab4414837c50720de1432a69c5830472141c286839d2165534606481a8a23f169488f4795844e0c741754555875215543b591470e861e52901cd8d086e131490187aaa99f17aca5a921d247d525625f9494a4eb14a42f5857326324c1c14587af24ea0932a66c2b704d21b5c37454cb851e4c6209ac109026953262f794c7268252d2a63c52928dd531630490632102436ca61c54d22794afe2fe85e90dfa1bec33a9063257e18c2a37c59328dd42262189088a64b17f499254c1a9661c22992c529264a)) (q (ReplayFast.packedGroup 6 0x442c24c52b78ca2193c2a692b6aae70a2c1425569842a55d2ab1c519145952ee29a9060a4370c4490d543b8f32418c8a153698a321e1a584cb0923954afeab985aea42f1824a5d50a1a16e56a21cbc3972141477e2b18662a3834afc19d50898bfe15d428f93689813166c263864a96971e843a7946e9693147c28c8c08968f102c5a2c39506ed2cce147873e964f15f42df85b52382459258cc3a525e92c26872958c93bb17e41ae83dd26e64222265c3a1287512664ee8b4523be2c9c59984991696181c2c78d8d0f5a1d342658b0915630ea49014499893229762c3932e89972d1c2658ab1129f17b430b44cb968e2d1428b8529099521762c7920290b70ddc20a44cba3922cf224ccb492ad2253c17f81af242e2d2c8ef8b2710ba216c58c8b090afa18d43d0879f0f4a1c6c3a686792c56136426f959f168a2d1c52e85e92c12168c33185cb0bb24cb4ac384610a6214cc19f8499069a0a4c2d695590d02558ca3b874909952c664a782ff2bfe585c58c91df164e1e6439e82bd166558ae97c8a5d061e0ceab0bd4ff2b3e2972ab4d1df164e2d145a385750bd2567c52e9569161253fc5999363163155a6599959f14ba485c5a58b45168e58242f491df164e10dc1d4953523962c643cc94d10e7a55a2acfd59f16894d8e21b84c326c55826191959f14b954d626191c2a42f477c5938b33086e131490b8b46aa5f0eac2cd9202a3bf54d4b048b4b2a5e2cf459985f92c2e2d248808b090976477ab0bd52f167a17e4251843d168e54d4b048b4b1666131c25e91df08c22d14584834d2ba215dc20c96170f5d58a62fe864aaa5f2ccca978b490af258245a590ff2a6954be251843d097a17dc2308b45069a2d1c2f5952eaa6b54d4b14560b8bf2141aaffc6330bd22d1aa9acb451632582c1d68b090aee58245a586090bee10f4a9a84bd168e0c4486d87af0f5a1a443a695ff2c55582e5a28b192c122d2c2c395e914ba444c18d87b30cf20a3c19c82ed2c1558a65a28b490aea58a286ac60921a958ae5a38b3d2c524e2417685f50afe58ac3d692c1156158aeb048b4b0bfa54d486a562996922d14b048b4b129e589e8a1962585fe4a7ab11c6750c6958265a286112b1e2974b04865f0cca2d24acfc30f2b3d45fe332917eac130c1cac78a5d168a55545a4959fa9462ac2aaac6112a7b199432d8557265d54d65a2858f0b262d2cac78a5ca9e34a846c654cf810e02e297ec39b0086013c077849ea58317b436f874d259253c4b00521f860614da90ec15321311f9e1998fc68fcb18f47f44793a1ae2d0a257c227243d0af621b84c3226d073608e8468811b001416582c1258202341829608811b001496083090546180c04685b90bda250c57d875f14a2087457482a306122bec3af8a5113a621240b086f10dea420437386770df60adc19c81df05161ceca9a8ad0811b12f400292c105820c2415186250c0602340e686f121021b9c3a686fb057a0ae415b9587265a0cec0a181f3071e06cc00184731a0e1dfa0e6c00525820234002921d2aa22fd418482a315d212bc0e6932c895f1e2c3c986dd0cf2555415741cd8a3e2fba046c587097a17dc00292c105820c241518943134a5274257898d000a1f9c3f2808d039a265a257c6030de2420436f86e70e9a1bec15682af056e4cb419d8339028a0a4c97e41cd86120a8c31286032aa217140e684af1fcd023618482a30c0652d4a67878b02c6567c21c808ca43b0c2415186250c0621240b086f10dea420490e86e70e9a19dc37d82bd05720adc996833b02820e3c0f981b3000610dc23b953c800714140018682a3c3130c8f0513d82064f6a55dc2f322791df623982b88dc30ea43b545c9886e150a0e6c5ed0b921df4370878b2c450236a5b87890dc61e2c36e86ef0c0617ac99181cd05460c2417794cf059e0abc15c808d1575588e15694f10c2d49ae2f495870f1644f6377867524d644f2a90c1852a41538611494e0a9970c4ca65434f81ba0d3aa45c0dd2915004e1c08012ab7f1814adf56218c22197a933c62724cd54a62ba9528a2770c0c89d546d8be251b227ec51b09fa47b28efc43d0946477ab0fc51b180d5876ad380ef0355577615195dd233915463a087470efe451c2a882d4ac37196c84b865eac2701fcb0956198a3e146c57656178e3651cab0ac57f2b15584e03b8432a97b48649b094bca3b70d3428b91daac2328bc28f8a34a5a3040c968560f842a0b3a39fc5770e7d482e179920b0c65583617882f313554c7e25e85378b0e14da367c6e7268913f698f84fc800b1b3c2c380052c1712f429b46cfac160bcc367484985e22122b05c0050c920b04b0396098cce3eeab03c2f105de2502b02c34506bd49c637783b124e14e0e2fc9382a2fb163c2d74505828645f220ec41d07e90af6025804905790f062d785050781580e232846909560d7a938d2710971140e0e08502aaef15f4abb56018bda4cb2affd32126ae0d3424b8460a6af17ac9ab55fd8e9a4d12af4c6272bd157ee1cd84688af70d3423444fd8bd615ec27e55838946138a39dc5a50e754a762d280c903be4a729ffc5a524d1001600282cb06092b7e8a387b30dea19dc21b84c50ca6152e2a584b89577560c9714719887a128c246848f0b961b6685884668d9f180c2f494ba852b147c3c34005800a17b42f585e705da) (ReplayFast.packedGroup 6 0x115c2ef85d72162122c085804309e2156427a84f31a9234dc23a8b8b110a43cca74835f01020e746a9850f03ce338ab38c3f107e634ca969d2d3014959be1c58504acdb175c2ef966b80a201542485257809e495ab34ca2d141e0d945005657821243cab23c04f2cad58d6279964699ff0b0467f510389ea13cc01e963484e707f41399102accf159c2ac824eaccb159c2ac9391049d598e0fc92ecacc309d4a05554581e60564aa2565f809607cc33e565d89b21182627c0d901ca313ab2dc51b0a3209b2600d33d0cce3002872c5b121ca58f2600c4f10a6a3002af2c4f503fa079a8a9d5e500a6157c2b3831d22a657962f095e4acb305ec6125657807e13d42798097021600c2b2ac2db060954eea9d8914aca705e48ae53d598fa322c2878c8099fb33f4657818727aa4e2c632564d8ab242f2b0fc08d12ad304eb268cb69803356c60084f104da587c60952b1a5620e3c1c68d3ea5634ac46a643cf89e213cc1e756519a8a143c66f564d9956143c6605629ac52356a9bec4f526f934ae69584f9199558a6674850f1a7957963ca95e182d605b487955dfa3ce12ec9d751a3a34657260c2817b18bd56be1059640841b13c410695aeab634d9c1af55af873a14eaa3ac5ff28e9468e8d18c60aa9f0f4c1af4cdb998a13e466d54b1829a06eaa56c4bb06bd52263058512a7734ee46a94c01980214a428c8c16980313c46008c0aa7d716b467c53cda79a32ba9efc0ed03754c7666093df195934be66784f91a5d4c062ef85cf258b0e6c232400d801a4c02961c11127d547a621e84a30bee47a28a8c39f22a14a0e2ba90fea4ab155ca44517b988631d40c28cc2a2bb577c318504b886e4b0a820c57d0bd2147c9af91ca9c33412c70c83ef2081451670b83f3207d42262f490889c3f414c82283ef1c3d44c62d083ad082942a62cd96289837146424c4c198756480a197c5e90aea163c2fe8c1918360cbc9a14c1b8bd252b260cc5750bd24b14a004c0f860258f2601c39525b6121c016837297e31824188918a97ab160c0ec94b0975b014402a849496f710a41ee4b4d8b1244c257bd5e9064d2b7e1c990a908660ff42b74a9f85460c2430781e11467451486449a18ada1574af047b38b0e191a3adc1df2b9117068bd90c88a9b10a4271426d8b8228ca133c26d0a9a099a2e0c9a115ee2d345f8816105e21d6c18685c1228e1ecc8858c0e8b830c3416982d10a9a171c2e090db2a9e1eaa3adcaf7169a0bc45f8816118361d6c60185cb0c2255445ea86f5228e10dc33b87a52a0a2dec8bf8bac8eb72bdc5a68bf1060e0c8c54f915d16f61d6c60c866526f11d6e1918a9f02c21d6c8a387a505e22b7a8aecbf102c21d6c37a8677042a0bc4afc85bf086e2f54308911b025245740f08c0e975b2b7c60c4af797e2495418e8af71836168c9e594a525f24a0c5ea91170cca2eb421b84c305da306489b90b715bd2bde92a831d15ee192418886671f630b047e34af7a4aa0c744d0831115ee0b0417d95b11f6119161818644a4ab495498e8c192aef12f490f51258b0e0c0c8925255953e306c1908c0f24aa0784ad787472aee579430886552c9a2f5298ec9a1153e0c6c2ce8609263a5942af2cc1b2bca55dab28c2ff15bd592e33a924a95bf2b7c31951bd87560af48de83faa4e306146d84adf8be22bda16bc4c5086e2b7c93882d70f56153432952838bb64a0c0af861117aa175c2ea8bf1086e0f84b258b7b2c9f1e6439e9504ac9b303c2fd8a9f03c256bc3d2876521922eb4b25c5d70bb608848838af713420b8c5bd830324023062ad7c30f2b5d57963088bd50bf6303c33091cd0b422a7c5d6830f03c243243b295af8dd6462c57b5577ab5e2d34601c625183650145d6865f0cc6199460785570ac2162c2d18c1909de2a7c17982150616592c3d087992aee42045bd960f2bca16ec5f88c030af25602b25c215181e13bc31291a5180657945bd857d2aee18c437985bb2c1d57962fc84bb06ba57948e455af983650145d6964b153e167cb26815f0cbe19946078c1917e226841d582ff096e0af421a85b90b7e2f5431984a30f4256243b095aeac9b08a4b258a9f181e07ac0f0830f05823d82b25d3cb1465592621b9136aa3310dca8c564787260ddab22c657022d432630590c8abbb1834aee46f782c21bdc943554b861a1314303843705e2058425c8adf2a9556ee27695baac8717dc31f55818c4a18c43d087992b0255a231bc63705a95906278853aaad715f4ab5563f862e43aab1ec5750c614ade33b87b10e8e451c18692b684530a9411482eaa9ef53dc19c563b858256c2b1cc35708d1152e831873d086e13142a58d8ca193165c864506d886e1314836549b8756526a900c57d240158de18794a2ac6b024401856338b3a0c4c329560dac1a255c17f8b56ac6314a4b18526b85e649aab18c28f0b264d0ab17c5c709714d2630083650b2e4d22909c591242558b62bc92b924315366a6c879eac5717442e584a9025e123aa20c193288149be2fe926e8ef30d8428d8778a17f42fc88f5541800a2c52937d26f26ad4d2628d9348a58b17f4962879ea42714a4aa04f359e6a136c26e8f409e6b414c26f8f34a0eb1cf49094f898bfa574495093569ed70c4483a4dfd9f1237f412f8f6aac2f05c496b822104a1582618b8a60abff03d496b559f8622)))) (q (q (q (ReplayFast.packedGroup 6 0xb0468452d980a2595a8abc38b0842455c24e52c580d659028dac0e501be30ba89ec14902823212838c04d009633726b4c1491a0931863448d689713039c9f1491d8abe159420593be869f35349f68d3a841b13c45ba8b770a522db2030ccff123a08340308b89069e03b42eb855f0376066c3318c609a9f00144a44c61a67a199a5c4c20d09b22472030c061123a083426c8c5886fb041c282420d80c233fc625837d041a32ba1bed67706f91476186849886fb0df46608cb9071a318428e8c2901c6353c5c48147195e4bf465d4b89971232a41398cab009633040fb8039008619f434e907125b2323a838c273195603bc02792c318f20ad4b308cb49a9f14745c496669a7b32d41398cab056a31e228ec51d28592e269c88cae923b01846618cff092241c489e891d0abe33fc2eb85650bbe13c427984bb06be0e44245840b1a7a351c6a78d5907da2e2289ec91d09c541c667f83cf1aa9247626e891c9deb100c858491d889e115c63a80430abe15942ac84f509e60f9425192a508163174027808f259e00c42ef85e1032e064c08d44fb872252b2248d3a32775018667f806109f6247467f849107d642c42788535273a356e6a283ef1a7533b63e380050fc1124667f84910bbe0f3c2e784dd08c925e618b8c00892333fca2783eb216202d4021849100a2042483891b4892333fc22b83eb2162177c2eb849109e2105c2af85590b9e486427093b70cb630042cd8978994f58a4453497992f226044be897f0af24c9a48ec3eb216232dc1f98cbe89f701846ad84fa8a77157c2b284108a3b0f6465e44fb99fe3bd405a8cff0abe159427d85650abe02d420784f119fe14741ce853b016a157c2b3820b040233b466e828304be247228ec0b50abe1594653840f1a7613c428e4d5b80c202d467f855f0aca13c41b08d5b27463bd42078d450a3b25b428e896a9deb13c4279839906be0ee496a8ef4a0f303ec0dd5071a136175c2ef8457091541ae09f913c9deb513c1e78c3c9ab70d8403080b50abe159420b840f1ab633fc65e84f109e625ac77a8517073a4e9ca1b89729deb25b4278896b0a3a33026adc56506c2157c05a8417081e018467f8d5b06c23bd483584a312cd41ae4b48d510bae157cb3c84c5180224140cc86629deb35441b085d70bbe3524245847512cd356e2eb855f0bbe113c99e897309b2122c32d896912ce3004825897098eb177c27884f30b9e4b141af451d8a3625c2143c0f3050d018667f851d00c2323c63a8d5b197902ee21080bb0e45356ea278cb901ba13c4279844f08ba0f6465d95b118c20d7c0a38cc1006e06041c88cb3196e091411f83ef1dea4c748384c759852468c1bec45d1979018628e8cff00c20df422e8c7499eb356c9f58d4698eb33fc05a837d19ea31d483c8565079e157c207906b19fe0f3c227938d02fe30ec61c9301187d4e3667f83cf089e31ac6388c6d26030fbc5c4507999ea113c2eb85df091541ae61b817f18d133d61e78ca78abe159427d4c7599fe0df41e78c9d016a326c1f78c9b0aca33fc1e7855f081e113c64f85d70bbe122c6518b8988ea4e321bec0b500862e248588c7500da0df41cd9301236a040408492191a9214146434c758ab2159427884f306be59cc1f2434f89e213cc03f807d00ee056c1a7835e971315942af80b5082a1594278855909e60e441af842907c9018605a8cff0abe1594a27806109f7104485840618a3a01821a7c5df0b9e0d6423281532842049a030c56519fe513c2af80b5081e53a42eb85df19ea13ec22b845d091632841a783b91a6e350467f84f109e60d7c1ce94550d2a1cdc6a484f108ea2e245c580610a36354a1a7cc751a6634d4af0906b069d31d66a094550d321cac1a78d4889f733fc67a8565289e157c05a840f29d213c427984fb18ea0e6c1af83b9194234dc6a080dd28aa1a64395941c98eb173c2ef846489f7175c2ef8cff089e122c99e84d91a7a353c6538c7508ea060427d4cf5a89e328c69c8d432a9e3474b3a8c71006e354422795b11a96355c0a38245047e334467a81f50b5a41e2af0c0dd2565553e0c0967518e153a6a2783eb21625932a27c4f109e60e64aa7451d816a33fc2af856529d21474b168091289e1044858964d0bae58b488185df19fe157c2b280b50122513c20890b1092a48cc02195e12cf3354469b847f190d57862af8565016a10442eb888518de35446a08c870ef627dc35581952bc21a5c3318d291626522cb38c319180158b667f85650bbe13c42ac84f30b9e58b4980835f08ca13741f2562d816a33fc2af8565079e1044858962d2c9b59c46a183ef1a7158b667f844f2162177c2eb848b213648649c654378bde58b29c6c4d92c9a50da90cd219271950de5c882ff09f5486690c847508ee320290ccd3508fe321284dc14d286d13ee2788b8917162e442bc85ef0c621e84348965b09f51476a748047016a33fc2eb855f0aca177c2788cbf18c200dcb3b8411197242c406e83f1196e426c65e844f1976122c0a3847517122e2c27592331852062c659863d172215e42f792190f421a4427d85190a3a4552919c4f109e602441ec92332889440e0288111220559de1e78cbcab63177c27884f30b9e0e74ad854e999fe53a4b3ac45d1aa153a667f845d197a53a4b39c4e11aa953a62b2845d016a157c20890b12ce2) (ReplayFast.packedGroup 6 0x1a6c35086690d960002106cc730476334c155823f1a3d04b6006823b011e01841f5840301aa04b413980070bae157c2b385e11926324463b8c9b281a06fc207850f0e2a198c1758c9909321b4c6008319261d04b6006823b03de023c027803d21e6040403083eb080608342f085d704e60354003834d0abe159c1e7840f0cc60bac1b68c01019604b466d84f91a56332423cc50f0a3904b6201804f007a023c87985d70bbe13c450a84c51412122c096829722a1103e0d1827501950f3e9e48c8686db003411d81ef011e013c01e90f3020201841f58403041a17842eb8273035e01642af85670cc6069c1758c0125b20db46348cdd199605e41e786cb0d420484155823f1a290f3ea46800686db013c01e808f21e6040400682730476015c02c805d000e0d0c1b68c6302f233a41e7869b0e1a0d9c23a84db19c10f3e139823b198a013c01e808f21e6040409082ab047e33621b6c0070686143ca0684990e1e0d3c18b8cc8869f001c01d84f1037e13e4335816517c108362f0800d04e6015c003803b0ace13c46728cd11946322469c8d57037e0d0c27c850f281a28845f0870f034619ac1758165167907be1d095ae80c3023c027803d21e604049e4800d04e603546718045019e09d415a8d28808b04a402c805d000e0fac20196791a6e04ac1a186ab0e220d9a006c0e501ce313c8da8cf1011e4f24679400780c20d3c0a28037008a33fc003844f08ae31d41dc81ef289e46d49ca820d09f60db435f86c1001a30bcb318c3686db018467f800708ae113c0f7944f272a01148da834f028a06d2106c4f10a6a0f3a006d1670d3a00320f7c1ef19fe001c2278d0883df01149d1820d19fe001c227845718ea01841a78145006e0ee40f7840f079e0e3425192a527720db48ac440f808a13d40f681e719a90f3e67f8007089e354a106c04500c2039c0728cf0808b011467f8007089e115c63a83b900c20d3c61e80df041a34dc20783cf1941083667f8007089e011461e855908ae31d42b283e5041a0ee48588ef507d64b5462c440f80c233fc003844f008a30f406f839b08ae31d4ad78d53069e051401b820d07720e0c2078c5928ba459cb2f8ce326fa3422207ccff000e113c1cd80452b5e354c61e834f00c2010c02782732586338c9c78c86879f4bfc346852e808b08fc022439d820a4fd2022c0f5047633fca27820d000e0e6c021834f073a4bf4022849e83df33fc1e78006808b15942af8055081e014c022805100c22e240a28cff000e113c69b81ef199a345c64182ab25a2211c1b2883e83df33fc003844f0702333c6438ce303de41aa213c381225d0f3e2278d40873b33fc003834f041a01840a2823b08ae4f94092869f289e340c9858060869f33fc0038457089e31ba106ccff000e113c22b8061272a08fc6378cff000e113c03081871a35001e67f8007073a56bc67f9301000e0e7427884f306be0f642b38559231a5902032c0ef2cc1001e00387b527224df48c3400799fe4c0422e800718da01849ee87b509f60db467f9301079e34fc07392b10f6e327c032923318750196003806119fe4c041e793dd18da34fc07384fb006e353469a92ed0d8206140da40078f6a33fc98083cf256213ec1b6834f00c2052400383b908ba019410685270d06109c634847518e1109e1b681490a4e1a0c9ce8185186e11d461f420da60233fc1e792b10f6a13ec27984f1000e0ee422e8065041a0d7c03d836d069e01840a4855f0aca48cca1680b3081e021421380370f6e1a0464d8c490d2a5042213c14909e231a462f8c4507de515434a86990e6e1a04395849d094200e4444842508f2184c991420d86da01840a48cff079e234463580370d05019667f83cf00c22e24a1693c4800f33fc98083cf00c21ccc9808cff079e4ac41a784fb000e0194106845d18d108361e7845d18d60fb46384065a60233fc1e792b10f6a0d3c27d836d00c2052401b867d00ca459c34e872b0e061ce41ec868322b62344213851f04191ce667f83cf187230dca0e8c3e8e0701840c2800d801a029a297c17b287d149e01c80350a5d0db69be9070800f01840a48cff079e010c278836d0e72234421087270e561a7c39b84a10a4e001c22e8c69006e4bfc0328c9b008e4eac9618c52800f1c0c976800706d2146c25d886e91a333fc1e78d3308ea350a3dbc17926111ce667f83cf00c21cce06a8b89278a023ca22436d82921274399870d0e72039c0728b891a6633c41b682732ca11ce624e873922ae4fdc69944fb99fe13ec980434f80c2052467f9301079e13c42798d4501ce0d3c8588391254a0fac1af846d0772455a1a7c06119fe4c041e78d4501ce05249588d3b009a0d3c62080350f6e51321a7cd3b009a018467f9301079e351407381492562117463980370d0619f41a7869d22064bfc65247b599fe4c0446887b500c235a41e792b109e213cc22e8d051a0630c463280e707b200dc1af83911a020134341867d08f61a7463f92ff22063252984c10527b523462b3855909ea343c0fc81f703e633ac6638cd7047242723dac7b51a1d1ede0308cff030a117463947b5a602018467f87b5030a117463247b599fe4c0403080df006a35a427d93091a0113ee27884f309f514be61593911861149e02284f10a5e146c29387b500c914be02284f111a21edc2978064a603)) (q (ReplayFast.packedGroup 6 0x581a287c50f24ca149e01f80430a3b172c2ec84688a1f00fc021912924ca172c2ec84fb89a2119a250c1f707124c1224ad55b0fe511e60b087f2882738f4abe8ec0881f35c471b817b1c550f3e0649485269d0db642c81d310d10dae04380d725a6533a1a9c89f098a22ea1a7c86b098a21b216bd1f30c390b3646e84c91115083644e84c9110d07be0f784c50986226a0f7c8b7098e220a0eac03f0086128c23141d38bea58520e8c053009e15b42b08288837f0e44b02416982d60a9c3ca412d81e20e4c20193fd06e904868488378818b0374a2b40b78c4e18ac1824061889211642f2405d92a601742fc894c80bb254449785290ae617dc4aa82fd28021e7c3a69600808b011481683ef204901161f983f12045005604392d32865003e000801518f2003c003834d0aca15640968c8301ba311ca1683df09b2323200ac0150242011202dc007069a177c2e78460808b003c0228007069a15942ac83df285a350406e8c58808b011400a8007069a177c2e784d308cd011600a800f0ab21594003834d01aa01149ba405785c605d2022c025016612ec1ef4015801e000406a80070bbe1784062804500020314647810700c20004647800f007a035402e8c4b01b6022c656823b03de32a4af2801500aa58d41c993a9093e32ba00ac007000232dc1a18cc100ae016c01d8cab182606fc00a866b0e2e1b44a0680b703c50316000800f02d2031465c41698002035406e80e9189632b4b308d3c818b520c65e40618002003c01293c91979011665c80dd01d2312c656808f04e6017411d8cab023632a41a98cc1008a0ad465a405d807a13d4279925680b3177c003834d2785003e007800100b2017426e84cf1979017607180011972137c6a340598bae177c247800f00020314030805d00b231e4096c4d7190d017665d84d71a91016607080d70002016402e80070242312c6568cb703de09cc1a1847b18264e141b5412189c2135c6aa4061818a003c07080d701c600042af85651972320c62a8cf11a7e09cc0308d4308160482030ccdf03360182090c05d01aa00348ea8c9c818b003c06b80e300ba001c1a685df0b9e58d46418c551a7e350c0068c9d2c8e119a007c0011852310c26c8c3c801b11dc1be400180ba001c06f80d9001a00049e28c2103de09cc6208c2d001e30dc1a1850f018a30940908c27020e04b41b58413275904b60078c3708fe30fa090c007001e30dc1a19647184630fc23f944b0ef5031606f8001001a4f140f78c4101b230841398c2d001e30dc2878121009e4b0c0624121800e13c4020812d119d031600080df001a03646108273185a4f140f78c41001e30dc287804f000e175c2ef85670bc213c46138121007e052c0628c3305d212641668c35034650a4245915104062884096c4f918550316090803f25b2000406f800d01b230841398c2d278a07bc620800f186e143c00384f1047230ac27c80c503462882062c5d70abe159c2f084f1186a0bac24c8a21018a198cb388a8e8243037c0008c27001a03646108273185a4f140f78c41001e30dc28780d50bae157c2b385e1024208e4096840f186a0bac24c866312f104b600080df001a03646108273185a30ac0df8007278a07bc6208c23020a05e40078c370a1e0d0c02b805d0076021400a866f0e2e1ad4a06836b02d2130c61f4121984e308c0bc8273185a07bc62085670bc230cc1748121004a04b461a81a323e24b2c9f288fe825b0b3424c89010a1e031c0e88c36824309cc61681ef1882013c2078c35059a1f1424c890121e6143c0989635186d018615a8d26808b082c01e85d70bbe13cc13a891d2892424c0ab848e8003039c0008007001a08ec666804509f235143c28d02808b039c006823b000233345c4827319be013c01e808f21e6040411f8d1700b2011469380610d961a8415a8c8322064b646338c6b05560482030c1bf00b6074a022c00d008a0824073823b000233345c4827319be06fc027803d011e43cc080805900b603542ef85e104ea103ca05891d1906046c85181d31a860e543638d3f0d4a11dc09540458002039c681400181b200041608c5080030004007c40303a1000600680012906013c881803d011e43cc08081ef001e0114643400f8bae177c8818495001a013c0af803d011e43cc13980d52272033c0b593cb1802003c6718d530a1e34da007c00d0476001c1a68499273e13c45e18be1062e182415182d68003013c01e808f21e6003413981ef0476015c06a85d70bc201840009139019e095c13a8783025a07440ea800f279633146658cc908f230020eac101000e31dc63d8c7d19024f540df8343261e12641a786d083a313cca34400f800e04b427c808f01aa0004067800d2272013c01e90f304e6175c27892d902624f2cb1a8c0103a2003c6388c6303aa31a2007c08f2272175c06a80cf2796300400384f9009e00f4879810104e613c400782ab047e347466c8d1503ab45842878be083a308fc633400f80b2016c27881210d361a8435786cb27f607546498ce5001e45840b4412d801a023c030804f007a43cc080827303de08ec02c8c8b19ce329466992d918e605e410681210d421b2c0e8400180c2013c01e808f21e60404006827303de08ec02b805900b6001c01d8403025a34ec6458ce7194a334c1a192d9037e31cc0bc820d0242) (ReplayFast.packedGroup 6 0x53249a188430a2e142a284c3052a6113ee21b84b689ef0c24aee43e38b0e18fa1b6cfb9055639721a9c1e1219101160228e091c160fb4703425b8c4615520e9d33903a600cc00c806f00e601d4332883d11b623dc476829b0a7e0a3c29484bd1f5100ce27b803307c60064037807305360d4c02090f8806713dc00c806f00e60a6c1a9825b00660104a6584fb21f20db227dc25b09ee532c1a981d3293a210a27bc25b22260d4c00c806f00e60a6c02084f721f2219a27bc25b0f561bbca01884e89db15cc189859d226a438c88543e38bfa096c430884b059a0bd43ec4353806623ac12d828f06a50eee0bf8ecc86a700cc478803311d6096c1a988d906364c621a9c03311d6096c02080430b06143428485e70a2e52ba166c2a12599096e00c8833003201bc039829b003200cc41d882b09f6163c038806f007a010403980750b0e43e43de824f10420844a4b420d8b1215d401e80410086092ca99828b07c6105ca3895e683df0064037803d008201cc2c482210536093a0ead5e70f32418c8894033807e00f4019801d0082010c039807504b6075410682cd08c607bc1a9907707ba14fc20b842909b63cd41b990611eb2372c7419033028a41140fb80df28310d4e01f8043059a118c24b825b03aa08340f784ed0b1e010443d85e909ee3e2428b834f8a1621c2166c1d5041a096c276858f09761f24436886b069e181c17f912683ab096c2fc81d50976114443d850f10e107562fc85e704b613b401f803d0082010c23181d5092e0d4cb1e82ed03de0b3443d89a126e10b362fc8f89059a21c20f7c03d00860d3c5bd81ee86a713b43cf87990e9a418c1dd85fd26ae0d4cae843bb89da163c4588d8d1185096e276825b0776179caf343bb84b613b42c783bb1562579c2f488c2877708348e585e91161096e3cc906304b617e41dd425b8a4e096a1ddc20d222613b42c7801910522ac4415425b8f32418c3d0874f0d2213b42ba858f0c42006440f8843109e14a499093070b6216bc1dd825b2b75149e29385f90f32418c3cf874d09da0064889882d296e20da293c79920c600641068527222620aa293c79920c613b42c780191562444c41444ed909617c427691cb0f32418c00c9113106513ee00c85fd106d13b60208877109641dc2c488d30af213ec27685fd04d913ee00c831b106513b62f880191066167417b921110c20bb411093d2892b17a42f8884e82ef0a7c0bb447987e64b52197c04920d50b1618892108567079c13f420d807e010c21e84a308cd006627682b3041a0064324807300ea0cbc23c86670a7e0b14327803f007a010c27d8dcd1d0a417c26784d720c2119c7a184c5087a06143e642c580e601d400c82b309da11e4106853f0c92199c24a8527058912562f380190bfa472c3cf874d092a193e327851b0a522382327c8d30a3e233a24ac5e70c2d11e6020804309290cbe0208043092a13b4159801908f222fc19788c68a4f236429488ea89db00fc02184bd08c6125c0e982b3003213b445d88bf243e49bc186885489db00fc02184bd08c6125c2fb8469086a074c8f482b3041a00641d484ed11a6217444f44ed803217ac27688ab098a4922276c5eb09da00642fe86211f124d5c2628789266a2102159c20d0032188401f8043056612f446188f1075244042be88950a4e22c421e84a308ce23942e585e709de1654887848b23960c1c1b087a10ec21dacadf821103be4d3c40845279562163c13642b383aa22c4106801904da163c55888c2841b006401f803d0082010c0398075056621ec83b84bb041a235a159c0190082010c039807505660b34438853d0a1513de2fe803f0086118c0ea849710d61854a78886c859b1924038806f007e00f4019801d0082010c039807520ee12ec23183dd03aa105c26d84290a7e234c44f8373059a372c79a90611d0640cc822814501be14cca0c42b3803200fc01e8041008601cc03a84f7056612ec106c46307ba075426d84290a7e07bc8a4906083df19240f7820c856717ac27680190bfa143c24b84a305661e249ab8876856721ac00c862120c61ca4436834f086e44ac32782b30cfd143e2f5803f0086118c25e886d10fe412c2bc862f10d61e8421e876108ce172c43a8779091513ee01e80431b9a40d41de9054892b17e49104479917e14a445d42c580e201cc1628fee8033006424a888111da23dc020907700e601d429f8479007e00f402184bb03aa118c1ee84db085223240f79060892b0064476807300ea12540e9853f11ee11e427d8071007e010403982c51e9a39747f782ab0fca3ee227dc01910a5125600c88ed11ee23e42f4847929b2472a23cc07100de0104021807300ea145c294850b11b905de2769170803311e4038803f007a006400b804300e613ec408850f02ee04cc16387f3092a172c2ec852708ce12f43f7830509a61ee440b82fd1b06394a24ac8012122446c33287fd102e17a42e4447989f620443fc850f0cfa1a340ea87fd10020eac26184370f7211e425c8747228e1252346c071003212ec25e87b910021fd440b82ff0bd247843fe8133223519f60388019002e007403980750c2220241bb87fd058e0d943dc816f100211e476944fb807e010c97c93cb0b96176427d85268cdf15c42bc85752b16234a335c5750c6919a6268865a8c27178c234452f85e6))) (q (q (ReplayFast.packedGroup 6 0x4d4426082e586ba41dc1228dbe85630c6c473815f02c2201c24c82e7111a1974474935506420ac42ed882f0db60b9232ec0390cba450c46f42e785ce23a43048039062257d432ec7ad0dbe4b2442242e782c21264403815f0636239c19082b1105e197415e88a32b3a158c17386db861e58ea32ec31b11ce00d401c803b0e861a4438d84ff2502233443985f522fd0ac618d88e7007200dc3ca95110cba563c14e88450c7a228c30782b1058210dc36d47578c6a42dc15e431b8fea0f1446688450eae21cc3ea88bd0636223492587990e7a0af48ec88a28eaf21142f8831b111a15f431887a10e361fba1e2c579234a1d5c1e247ef806a00eca92431b8636237a1e2c039007617bc27f431b863621cc1e288bc86370c6c24c87ef11790c6e01d80070c560c6c1f0882e86370c6c3d783ad0076001c87085a1222623a23fac2ff0fa90c6e3fa8691075a15d401d8007007213fc4668581095e20bc77b85a1108a23a43ea8301063652821e2c575006a00ec1d483c50e361e848e587f58be221123f7c8df0aea1fd43f791470f4a18d23fac2f90fa91fbe8ce882f11be15d401a803b0fde21cc3f9c3a90c6a43bc1e247efa9fe201a3f3c1e903d6020401783748e3b182c1b2859709860eac21b871d07e9005e00b92d88fcb005c96147d9802e454a3e6c01713b9127e00b849e8457005c11547c9802e46e23e2c017236d1dde00b87768f7b005c88843af802e0eba21fc017087d00c600b80308107005c04147b99b3e3e7c1de8f948f6f0c6cb04457b8bbe15ec00346c7ac021b1c3c447b58c5256da3c2c5df0bb217742e895d88f07168c0f24779a7e219023b3c57d1611109e02684268eb3130c8de47538ae6484a39cc5eb26911cce30182b88e57188cab446f58bde1bd2369c5730da518860bc862085ef106417b44af8c5612ba062c04701891ca62f88c0e80830e540204717897e53ea38ac0d7299d1c460c9936c8e1f0514a17470d8bda564213dc5a504f51c0e30f946c8deb187c92346d38b1a44d220ec59108391b462f5934a8d97188caba46c78bda4cd2362c5e925751abe2f692728d4317ac99246998bd652d2346c31129891a2e01d94188d13014c9f440a78aee556201fc689282500460c8924e80170ef4005868b014e0024008803e884f039c2134367827e040c23f8367277907362c185f906ba41dc0e581d90562073433fc01706ba110421f83af015e0f9a33ed5d10ea64c82338c42923a61034a4992f68cdf04449ae91f48997005c265464f88fe45a20f1c04b0ce2078a310c0d90739155606c8c6086cf1a5c388918100220d9a293c03501ae19ca287c0b304865052284c07b00f214f224ac6010b220d9428f85110eb20fd2243c0c90b4a0c748fb434f8992281a1a4c385071a409a17bc3a70b220fd2131c26104be3dba106cdeb1bca097470141ef9cd206146db41d3805200b40ba41c38fce3c6203ac143025501ce37a91470cee1e9425b85450c6901c62c3824b04a2070c0ee406f9092452ca82404386925122020c48726fe4b6a01fc03b077a0e148ff403d8aae158c129401dac461dca00cc5e904d9005e00e8517002e01040218019069e005c00c8877003a14a443d401d802e007400c8876803b007400b849503a600cc43f8019803201bc039829b03a607bc284403396964baa00ec019002e143c24a81d3107620cc41288230be216440f783050419006e81082651eed005e2878019002e2094448859303a622642be84950082010c975828f0f421d3c2d88517112a531c285888a802f006400b88330832164441881d3003220ec8208836802f00fc019801b00de01d428783b90866005c00c80cf007a00740218375008a0ef46b383ed1ac5006e287801900360074039807507e20fbc13281e506ea3dd2019c527007e074c475857d0066125401e804305ee218403883f1101a0c846de83bd201101c600b806f0032143c067807100660c844064071807a010c70083bd1ac100fe03780750a1e0ee421980170032033c0388073007e0afc6f9403f8a4e074c475857d092a17c430f806f00ea143c1dc8433101a00fc13082630aaa1d9c3cc91ca8aab00640378073053633ba01fc1d311d615f403780750a1e0ee42198033092a00fc01e82f710c20c843ec8db9202639ac0c2900f09b23c92293c06f00ea143c1dc84330832006403780730a4e0a6c1478f7e8a4f01c403982c88a1f143c019c03311da074c47c8019107a125497587a10e9e51bc28b80410086149c28588da8a4f00cc00c883d03a623e497587a10e9e51bc29488f68a1f00642878527106d143e287828f0aa9149e24a85ed0aaa143c0e98019051e20ec975879f0e9a149a2aac80d03a623ac24a807300e20b243108019106615541908861297e0bdc46985f90cdd155603980190036079441985551ec1188600c830f1065143e24a81d3003201c403780730536143c41d88eb0c420afc1878f7b06425274434462183a6205c287c01900de01cc14d807100360b24287883303ca3d6c2aac1e111c1143e24a85f100324bac3cf874d0a1e20dc293d5611061143e24a92eb0f4a19e43d0874f0aea01cc03882c905fa0064037829b07d600fc01e804328de56341c68e4b1efa366c19f8185077a0514362449583a60064020804310a2207c42585750b260a3c42784950c06) (ReplayFast.packedGroup 6 0x2ff604b8410944b3e3480d85ad201d23768528b3d1e0a23746c448b181b60dcc4584a219866289428f8a2086633fec198901086930e041a4452b8a5614c42908bfc8af7173c2bd4c399f7a3a7c15a8f62986f0ad47b24c35856a3bea619c5292ac5184e2e98612986314d42968f169177050474f40eb81d6023c45d92ce96972d2c7be4c2f9e0e16b479e4c2d81d6023c96780cf11be4f2a062c5ad018a3742092d2e30249303e14789b3083226c2584c9fb0832303a197cb09065d0ece2d08411081a0ecc1bb4c2b9c8e281c61281b5209a1afc36092ed0d92408c7b9948d1ead309607381b50d821b0c34084270691281e0248a06984327ec60784191fb637cc609c3f31f9d303e4f889ed13d61ce44f449fb940627f450089c528ea27ea402c80b0ffe204c3fd87391009235e07288d6844b168c1124b3d967a38ea5e1c8f101b7036c46b48f186e623c234dd2e302061a6c9fa86a501ce1dec7cd847f1f4125e61998e54824b25e409248db828a236a5c4ce4d073a3b225bdc34d000e091412482370a0e506c2b748ab8c52195c16c85e486e722ac7968e8b1c760dcc79b48ab8b5a22aa06dc0e901b52d7e147836a969716b47e548e9969623a2458ce331e063a1c4588f08915722ac1c08f3091bb105c07188dc96970e141c68f96967b38cc2d68e409613105c45585ad11b91c2e77f85ad1e2d128674f8e571fba3f247a484a11b4d13e601c84f907121c2a50ac2970646074404145278a4e45b405e432f9e520cbc7454a099f9607dc7a34a07809a012c74949dd9e9607dc7f449a180a607f404149799d1e0aac74d491d9cba07dc72248f9844e0c7c14448f783ee07cc7a248f5828e3f92478ce331df23c240f988dc91db051409f8e888a5b14cc296852317f9213e027884e91d70354470804f010523a67d183891f25239e4739055070640fa473c38d0702411a472c0d701c637a2471c8e301be039c6ce48e39b12038c78248e191c2238c07180dd1ab9238e6c880d71bb9238606f80e701b2359246fc6670cae069a46ecf051e123a1c1c6832e91b7050471148d9864606aa46bd2b51bb237a246ac1a5118e06a2310cf091c9e37b43108eca91a715d42f490e491a337bc7858e510c423b32467d1a50bde4ae2466cfbb066a3c6206dc0db1bb9232602a83910105231e31481370cae0452461c5ad1ce9230607280e91e6d22fe72083331cdd22f60238dd288d30514856812486e70e0c197434ba41e0dcc1a5846891774f2c067464f9d0238bc712864f1ce522de23b873491630e2419748ab9c820cbc74646a78ef61a9c97148a3967602345fc489f913e07e40f88f66913f3d6c0f98f84913b3da40f88f868ddb103c0c486ec85af17a417e82d72801226e0c081831ad5103e6c1840e913305ec0bc8d7a86cf0fcc1b3489583364a5a448c38107da0d9a437c3f310dd223670f83f107da3842445c38500150eee1dd8da0911307d49224887811a09b2441c00504d9220619a8fb490ff02344d4487b8dce1cca43cc0b1010521de3a68698877f15dc3a7871b077e476c2d74875a6aa16842eb91068997056407d84ca90e713c42c1856e894b10f4252846690e3042c94a486f81ae0d9a436c38b06f921ae2e985e308c121a60a381491c6909e6117824104f1219e04b809d050921961c781490d0521860a4916a8ff30bfc83a87990ff1216695b954a89070cec0a081490905071e0e381e6855346ec154837690ab156431f485382c2277a428d53b13c9213e077808290670a84419484d8b2616442c68a709097062c0c48e3e90930b8c153816e908f10b42158082908b156c2ab804f00aa1052416c4c5098e259a408c8111b1e3c6c0c58e38902320b40c388109087176c17148419d9a3ba42d68ef0907f03249c3483d8aba155ca6f483ba11607223b7c1610edd0ade30482b6855300b401782a8906f507ca10817490670a7c5564831853e2ae2417c2fb08110bd617a82cc905b49c4730482b8e825412414c631104b47ccab042cf85420bbc16748238a3e00ca410d0b12b11207e2f28461069a001a30ad4632c7d11c630090cb0e9a49b428884710c29205e0c38d96902338e40c48d728d9b0c4430482f305461a34366879926252036afd846490130c3486d9073250d201e104820504952006a0a94588ffb0c448328f6a8ff318d431985410b6a449a3fac11d08c907fe24f81fe8fe70c8491a47ef86324a42168c5c705a11f5628b8b5f23922f0a37bc30b0ded1ea61d4936523951d7e0b086da8def0bccac046e186160bcc35c46db85e6554c8a380730f4a16e431946b98aea0a3c8ca86348d6f188c37046919e5e05f47fb42b18afa0ac232ec4c3224d151607b843289ff0e6421943c585e60c3486d87ab0dde19d431985bb0f510c6e20c876685cf0c2c3af42e585ce1f7418d887905fe12ec17283c511a90b9601d835d05ca3fca18dc57d05fe00d401d87f311810b9e0c788ef118212f42c3921f265e1f74432884d11ea0c3437b42d58f0e43d487842b1806a00ec940418f917a1f540c782fb1089063e01a80370562151c2a282e7093205840c786b70e7a420425b85c705a90b9e18d88e7060600ec01b82c11ca63ecc22e8fb685630ac442285ed11c50b9601a803b05c90ac618d88e7006a00e401d80370562063c35c86910e3613fc94088cd10e6)) (q (ReplayFast.packedGroup 6 0x12b4631943109be14ac1258c3902be19942bd86291896091c10790cd10e617e42c181db043a427cae682c90db6040408b889f18e2195c471869b27ea22fa107c4930c3a30e44c7820e8927156c920420f98c6092c25584ad18e6083c34781d321f60884190884309251a3e1af851d0cc607740d0807923a9083e2958c39209a092c07f820f0052507c1af868e841f318c295824b01fe413463b835f21f606ac190941b041d31de61c851d18ea1a3e0f6820511b61a3a63ac0832842463c249817498e700bc013802b29660d7c0ba851d0925318e2ab95c286af10fc631423d813a12ac2bd8629216608f42fc858329ba4724283835717aa080c639822d28fa0d1a639c4db09be12ac25688eb109e44cc85986650af618a432a85a30cb2045c14d80670062021461c8f1518e6501c46d81b50d7e459c0528da498e7057c0b686db18e2386c6e3905b209a0fc400a46db934e24a44c486db12a531c628f8499124a527449d4c399872548c0c481871aed30e671e95211b2508f626d84ad0af630e411e83dd2862080c26f84ab095a18a4970802303ba4b9404194b30cae0a64b0e423d895612b461c8203109e08f42bd862918e208b4a0d851d0c5251f48d995cd092605ba638c4df095a1964a1881ab2966077261cc247095642cc33284df09b612b404e803d2a661874a188c39131e31c41af820f21f6445c190961c98e31474331913300ca3c54470827098df0c840d54c399872311c636cf211c82062c6ca4c47a00206246e34c3996920bfca914b6d8a52147c5b648ed9e7a3bb40bc8e7c91b7236c476461b8c3639046ca817f1d85263e4c7939a96f716b461c4247872a0de2119c233048d0276332809c90f3054446345ab82ae478a224c51d2795111e2d195d6841f18740e9835e813b125c25684db0956137c04e84590892115c1078249048a48840939099060a4e040868c2d2b42069445585350aca0f7c623420f841e0272069c21d01a50ede29a88e905af2cf47c2420f89b6115c1ee844908b2137c256812721320c140168025021a56841db8659115643349c98535273a354a04ec2c1041e02741228237049208fc182857b09be12ac26d84ad0a6a142429e85f920ee4dcca6a92d7285a111c14188d5115631ac46b8b89181e31a2107c4ab013a0924122823f0af6137c26d84ad0c52125c18282d7088e115428388ab0b5619542d192e501d60b7486981a9041e201443c8c668b5708dc1ed8b7a85af027428e80eb060a49949c18613047e137c26d849718da56841908a2511ae2e24510904d0b560b5a636c4df09b659543854c6986663ef204ec2c1013918762c483e48c3746a473e45b5895a44ca00ec01d0b650b7e30d85b50c3902762bd809d0cb20b7c50aca1518d12e26a778b8898d7137c26d8f33181e3c1a634c5351896160c5758ef70609285625590b291e314ac79988f11e7a16b4a7742df813a195c2bd84db0c52125c182832105b24b941ee938318cd027604e84ab05be312c8598a1485bf0b7c11c84df09b61c2a16fc09d05be285618282212b6a155c12742df85be1154a69822f013a137c26d84ad092e0c14ad082a72b6a04dc97b81a718cd0b7e04e86130a3a198c2b182eb0609027626f84db013a160c12096550a6a1c2a04ec4df095612b4b2a82df1896027216fc2df2706147426d84df092e198c2d1870b142a0f74633ca211612413250aca492c390b7e26f84ab095a285496e9655013b1424859824f013a087416f80cf02e23196a1881aa942b1154223857b0c52285432c86571156550a50ac4550af6137c25584db095a18a4182822105ba4b9432a856f28621c2ca698a1514423fa2617ca211e7928560d5961d01de2852512cc2f1e211c2e512870b06663e0a385c70b1e21318e2fc963900612bbe2fc930c8507168c1414aeb8ab655c254ad6190a522baa521c2550b5a2bba16bc621051e26f454a82d7148531861c483832045317ea2385f903b92abe6ec8aaf0b5a3cf49fa8e7c955f376472693f51e0d2a565518a75152a2a0439c8a9c94930544a184a4798362aba521c9bd148e290c5248739148925e64bc8e4a98372d248b182f318350db662f836d1e99317e17e8b48955f2abc5a44aef86da3d4a557cc5f15de1e843cc874f2102554c24c94b9155d2bbe8d2940115dd2d265a4950d17fd317e52385291499315624c8b2d163e1c7459c4c539e92395c1558fb498a3013402580471bc1313e26d852b113e069c627800b1176288482648bb917616b43474c4f985e3cca625c3a32259311e5848c46806b00dc01d80351ae930ae2fc94dc8d37393c34d8e9691c723c4295c8e318550d262958349169740f41bf902e917b013445e48ed91da38d2474c1a51441002e474800b1efd2cf61998fc4865f30ac794832f16791a3e5a5888b1b59002e45d88e30015107e9718eb6815707b40f4889e8013039c29a81b50d7e1b048b380090a560e1420f80ab1b810026340804b009200246be868f1d21026e077884f052e032c0688029013631261bb93469177312445d400b9efa002c6cd4c4982823a542d68ea6988f06941d98a2106f23854828903d07e627ea471c0e511c530ae47180e901c2364246ec8dd1e2e16b4788427191b606d435f869d04e23adc61592e31239311601b8039006a35b2621c2e10bc930ce20683950765) (ReplayFast.packedGroup 6 0x3fcb34820f01060114057952905ae07fc16f884d181e33da022c1ed0089083e95483b6840b14d412583dd018a072c481890d121613f448841e5864205ba077c10b02e902b633284df0046055c40e80ef213230b4011815709be426440e8497034a033426f802302ae20742559109013a03bc07a9099034a30bc12386650516125c510880501060a5c42680ff2cd207940579529015907962558157010607b433284db08ae011605983b90089075e32b91e2808b27ec0d981b10d16011207fc6911dcd03be255802302ae03fc077884f052e033c092c025024d03fe255910909be008c0ab881d013a125c9b781a5019a03165108098815b16c43ba874d05bd02666238f3c804703fc25580230bf20d2c2c180c509be136c256857b013a53741ae8bd50132013ca168c3904a2092c2958223043a088462581db06ae07941648101113e02b4463812511e231c49fa8929051e3932056c52b015a31c479e93f512f102b6494828f1f05026601185f90956160ca6e835d01fe027404c80ad0a12312c0598093049902b601185f90956160ca6e835d01324f042bd84ad018a137c46a923d013a2f5407f84db0c52141c11a81db01060b2406a80ad068e21cc2d186590f0631ac16b8b7b171102662bd84ad004617e406284df11aa48f425580ff0696136c04e8c390496312c04c812481ff12ac01185f9018a137c26d84ad0af6027402e85f90b0615ec8598507226608ec10188db1872213c47588d51e2a06d435f869d0132107c73e4099921a147c488405d8b0621e48598507040604e442781a88047008c102805d018a199426f84db095a027424b809903ae03fa102c57b0c5250b407593bf0caa14741e592f483af02644c78535026e040431088c11e7a2abc9fa8e76813314d4a7788ed0b5a2d2417f86131cc605e476e405d8046031433284df092e026402e8c2d01ff0694066c90d1216241c48287391221017601182310956442404c898f048e12b407a89a1018a199426f84db0af60274028808303da0a5c9df8c511e7a04dc102811310f20ba402e86db131e03340a281d6819b14bc7334099804612ac884823b018a199426f84ad0af602742b08b490a5a026461688e881330bfc2ba824701ea26841218231051618a40288083052e4efc4268c51013250542b7820501660f2c18388790772179cb1e87a10f4a1d3c33c85b3067a039c7f981b109f21a2c7a840998cb206a491e402389be027461c80c50956136c25682470a6a263c04c824b09261874011812501fe01e409b802d004a0d7c0678449019904962958c391e7a193c34d93f5066a040c75540ffa9220772011c4db013a0264249861d09be14ac1258c39131e14d412380c50cca12ac256857b092e03fc79e8e7d028a008c04181ed100e07ec628820e8133137c04e8c39131e14d412384ab09b612b4092804f013603bc9f9884f0132127c0f6829704064dc40678c45005200941af81372c3a3cf446d8a0704e2309406f8dc2824b137c04e8c39131e14d412380c50cca136c256857b092e238479e812503da08240fe820318a254cc30e8e7d028a083e0eb81a51841075e29a820510f204dc22a810106924f6a092c4df09b6031429a809d1872263c79e88e1048e1994256857b024a0f7422a88d5247a193c485891312222434a3a8468824b137c26d80c50a6a199424b8125034a319a092c4df09b6031429a809d1872263c79e88e1024a091c25584ad0af618a40288083053252440f28c51040a04dc0eb91b3045908160d4813883af263c29a857b10f24ab409b845502020d2473e814513ba4f6a092c4df013a14d406286650956136c25684970cb200f497b8203109e06a463340c5895612b404e820f047a50c406285f90696160c2fc809109be12ac26d857b0c5253741ae93c125ae50b45ea835700f2035495485090202045c46d865703ce227c0928bc3036a1afc34e81231c962dec45f41258ac2289409281871186392a092c2550b5a3ed2062c4ad013a137c107843f286208f404886650956136c2bd8629024a02c41b992e9079614740758c7500d607b410281fb03ae0ebc08081170bce236c12385350692314429f898f1162235c0da904d27b61b0c72780c51ce114fe29a853f0ac33cf480081871cf914fe5a4856105fe16b4440861286e7137c26d862921c24bd4a30817102ea1154b2295a6824b027425684df041e10fc11e84ab25ae50b4639807903ba4aa425580790a7e035425694310cca137c26d82470d1e263c46d8373036a413435e86bf22da1a7436481251cce3a047248dd11c9e0db43aa941286e73c2461883728d1f31cc34780790a7e4aa47f4468f80f214fca94815f16920bfc51088d903564aa419081d306be317c5238a4318a5184e78085ad1e3910fe04885630caa19640759431035621240b8423d841e024433284df0956136c256857b0c520a2c07a823b0462090c4d090b325ae0ee483b8247047a50c42b783db140e184c28e8349039203ac63a913300d607b446d843f075e179408085e711c6263c3478e411e621a8c79548e391b60d242b08f3d0d1f1a3c36dc0e701b23852347ce470d0241343938421008a1a2c7ea45618cc60c1c5a482ff232a58f211ec0f525ae024426f84db095a18a42b086550b461964a308455022e05bc09b95a6841f136c04e823d0926))))) (q (q (q (q (ReplayFast.packedGroup 6 0x65432f86610b96176428e880d0372074c1af836d2166312ca40436d8aae10fc92f8506807b01ec01e823d874642cc625824a807b01ec00487f325f200f4a118691187203e632182c109d210b4250829b04062bbc11e836d1f7500f603d8009007a13a4255843328f24aa407888cd11a100f626e800925f2091c03d849710f222540cc843f01f20a6c1018aef007a196c28e834d0d4521e626e815b00f6002432f866126d6172c2ec85570ac620340dc808325de10fa368c4cf186501ee36884bd00f51c2e22484411082103c0a293b280f7002403d870b28451b46004807b28460c84427469189ba066c61944558d22103a03dc89910f2133c22880091492115436884bd25f25954ad386612c3a01ec2848557081e5374348870e90f3002422a88789133226c25e88b08e1f14d44c7903520aa3d0c6e68e850e1e4182296d197113214b471848b180122124182489b80122124427c84f0bee0c12440c00909d111560048455089e220431f85570cc20c8442748818da2002444d8455089e292497c884f2caa31bc44095a69137115422780091092213a440c0f109d11b4600486d109a621e628e865f0cb60c842ab964306091b46227886e8d47201444686a312e225ac30186d090df00241608fea909f0f8c18248498642568c40ec6610bb649da402c8e71d6a371473c903f20a621bc70b4783830a36ba3aac5750aee258a39ccbab07562fb238ec57528e258f2385c32106091bb626984dd25ed1b6e0c481871af50e0e1c4838320511b260a28e5e8d870fcc709420f841e05ec0bc8d6e8d473bbc73f817f1b911a768c492a68d3715ec2fc811706af2bbc0ec83568d2311240c284408d1f0e8c29e8535189601ac10081c906ad1a2ead283728cab038c07480dd1abd193e0c28da085933094a2682c9169518868e480cc8c3705e40c38ee28c27162411b856e882704fc754420d881e21041068179082516ce2c68593137115860bf81811b6d14fe2c482508a5b06146c3452b9d763a642d68eb481b7235c06d450b8476142a27ecffd1836415227cc275211d12864668f86821b05f40bc8e6681a3049c08680d088d311642d544499b4237342d68dc48883394474285ad1cf10dce48283731212241c38e890c887f413c7d585ad20bd104e72885ad1d09098e1318412867b39fc79f81791ddd0836420840f02f239e20ffc1ff041a0cf47c6441f9ca205e4766440f9e723c2a203c16f0f7a2ff21f2c5a10c524aa4619879d0196156c0148b4687bb0eb42c283e4876f067ca0343b59e2231a47bf4045944201121d7cc4b28bd09562c6859112d9094e12982551b6605ec76f425582fa095202ec05d18d90e5e489891124d624021b9c9050832240a1a5c5590aca0f7a1a4c6131e410cf61328f5c83cb18a408b81e52a850cce0c08ec086634ba4208432f809222f2164cc2518c2513215fc3331f8109e60e0878284e309048cc4263a35238b40bd8d768013134400442359ab6316a119c5750ead08b6376840f113635fc713420f9b02061471440c385e20bfc4f1405d9af236d40c28e668047468c61495c9184605e461340098046136c255800908ae01745a680c280bb002401184db095612b410783b300ba4d1c1bb802d024d083e256800908b2008c33284ab09b618a410785ab0bb6195c068420f89e61594624420b8b065372004c02309b616840048205875a474c952946083b7392c19a8e528013002401184ab09b6030ea1683b28013008c004800b8b12549a004c6650956136c256802309be098c005805d268e0024017d2a50a39002625684ab00ba4d1c0179405040a0022017c02f04960e5c96e8583185500be105884e801301749a3857b018601749a381bf006a30e42d08629005e08b44278275226607b40fe88db06ee263c04d83411e7a4d540048c53047900be1258377131e00bc0ee81ed100e02b419740c3a54a4e0a02ec407046a124a005c263009e15ec25584db095a008c26f800b286204dc0168441041e172c91e960306ee030c02e93470106076c575420fa80a08160d1923c8017008c25584db095a137c00585cb0cae147495293472836534c5758c4b03b60afc385400b8af6199401185a1142a008ca0282630af6199425584db09be16843148205268e08cc13c92a506ee14ac9c1802f2caa0c14160935524ca07ac44f820f11ba002c45d84a0841f288430d420584c6013c33284ab09b612b401184df080e0814575809b26aa0c12102c3b50cca12ac314820528360c1426d82390a56501416d90af0582227c10788f10016263c45d904c84c7008c25584db076509560c48d8484a73c7c6c981831d8108f649c8917125e52fc4a04235a68e1034a998203109d083ea77861b0b5a3b52102c57b270607641ab8305054e4b920ffc2630419075e2978c5501ff0bfc17e892e81a707f40e340d1a132568418240c58ab2159c12940458ac20332011c02308b2115c022858327064dcc97840ad9f720cd47c2409d89864712022c4df015a027401184590f66055c40e84570c5214d40229099185a092c05785ab0cae237c84680d3088e034495480c5189d02be2ac856704a1011629a84df0046055c40e84590c52125c84c81a5144203346a981d709be136c0118157103a14d404e8459015a12ac84c81a5185e28841988457040a125c40282470f66) (ReplayFast.packedGroup 6 0x1ec01e93bf048e05440178137005607ac62880930036133c06d844f08820114207409380820544004803d005e026c09b8025076e006c267832f0419011644f8037028a0b22017c4d300370024020807b008a006c84885a1005e474a03dd2f92479006e01e807b0012010400d809b047e054409b83b7022608c4174804526f2125ca4384e9082e024a04dd1cd247a2924ae0401b80f6010401e80090136508c00d409b81ea05449d8401b8012091c26e8041213601141d783b900f6014401e865f0cc2473411e85cb2116155ca7e93bf0c7e0e6c3bb91c9047e006a03dc041247a002403d803d008a0f4c28e865f08524de420b849706420b04427809383ae3eea03dc04500120ebc21f4045808200f40048045073e1514848848928a21472022c00909d2010401e80f302a24ebc09b4041808a024c020800900f6508c267809a80f700f40208093008a133c0048373048e125c22880d5048608fc3204045807a024c07a8041001201148488121007a024c07a86290012011484885d70b42143a022c03d012601ec0208009092e0a0c1d784e907a608fc285804485070024049807b05050cbe1d785090165048609083d30a39048601793d68127010401e80090c52024c09090910bae0fa43684121807a024c2678041259e00241238497097a035602e86a281270024197839f012600bc0904093801200f403d8093008218a4197839f01aa42442d085d707d244c43cb80b281ab0cbc1cf8009007a01ec0498041259e10cc1d780d4865f01ec4404209883e3c2a03dc03d01e6056c02081ba80bb22348a28e1e808300f4004849725f2010403d83af00ba0b04104823f14ba12ec274841708520f4c12393bf03ae0cba104c00900f60824250432fa00e37fc7918e691d5a40147fc838301b20d9a104c03d0082002403d805d26f20c1206ac3d301a9017697c832100ba31ba06ace7f20be3cfc7d58e1d1d724174821838301ca0d9a066c1d90a1901ee2698009007a01ec079815b00820ee497c9379019a065432f94230b96176428e84dd075e091c406835d065e08fc14d89a104121fcc00dc4fd01aa239c44680dd08421c8c8b680bf0036306c7dd432f801201041d784dd087d09d606e80e91bdd0336004804126f200f403d83b925f206b419084dd075e1a448e4824701e610fc14d9487047e07b447380d5209e223406e8e5f006e033206ace21183637fa066c32f1cbe108439384130d01010601e942d019a113c267804100124be401e8c6f034a30cc96b824700f2035407a85092552297419781e90882103c46d889f006e0b240c3811b860a3eea066c03d285a002401e804101264b5c0d2409381ee13a2020c4d3008101ee97c819b00bb508c9df4041807a03cc0048041095642cc625853525ae02cc8e385831092024c182824c8083002426e803d09564f0421f87771fd500f602e923d00ba05440048137004a010497c803d075e0ee48e4807b097613a42148431019e0cf203dc1990dda198202ec03d0976046c03d803d001201741b994230852026a02ec03d00120ebc8e4805d00f6125cad295370199046e01e84bb092e002401e83af00f6017408d84e90852188202ec07b02b63f4401e8009075e137402e4089897613a203dc07b00124be401e83af077209d494291330b12472425d88db2a4e091cb0e95a5067a263c0328f431b9a0224778433dab4a263c71094bb1b9a11e48234275867a09d403d8009007a0ebc25d92f909d210a421880cf012e47244c78f431d763734a558ef0867b01ec004803d075e046a13ac07b001200f41d7811b2392263c7d78e2116be373208dc455099e569203dc4dd00124be401e83af09a64bdc981865b0cc2172c190917f037210fc14d8203060a4dc201ec03d247a002401e811b067a01eca1185a12122176c2eb827501360e7c267851d095a4a941cb427580ca09d48c1832504824a321cbd0912952172c2d084150ab6506c2838203108e534c61c87ba813730cc13a9261250a026a19ec009007a046c19e837389f24734847433d8c86133c004811b095642cc25e844f048e00f424b938316122012141c4e9095651e208dc03d247a0dcc267807b007a0024345811b07fe10b424b828307ca47d2141c5a128460cf4141832524ce0e5a141d1290e15046e1b9839f0d1616840048797212217642ed9423099e01ec01e851d095a4a9420a94852836207429e85bd04021a3c141811b064a0b6c250481d8b4210542ad94852122172ca118507211a0a0c192870b231e0b6c42393f909411c2e19e8751051e3eaa345c373099e190e03d803d0012125c34543e5a25205c21b9c64300120dcc84885cb07ca312c29a844f24410f96004807b06e642442eb803d28461c2c0b8922522520f9425043738c861c3c004803d00f60dcc3858171225247921b9c64306e61c3e1d18535089e114410546a39406280484489fc86e7002403d8455186600f424b83728c87002403d84e886db03840718fa480f7134c03d423d903a197a0f7c0e111c901ee26e815b007a00240dd8fd10a1210fa02ec4d3087d00f601e84bd00f608f401e84cf00f6134c227800927061c3c02e8b4905fe03e60f78f22807b01ec004803d187203e41d190b30b7a128207cc0090fe64be407c800911020e7c21994792552128201ec009007a01ec3f992f909ba)) (q (ReplayFast.packedGroup 6 0x23ae5d98b9b175610dc277851f11d31b1c56748c191de2fdc2098c14907320e44608a80907323045458a751072104c54e48e5a47e1ccc19d815f025256e2239c47311ca2ca459585e92bce239e3cf874d2ac21262472c8e5177609b40b085e906120a8c90548e58aea0be446f85e928021e7c3cc874d21025584471d55d1771237e4408bbc911b0be435c8a7e8ebf2eec3af8a7c910355748a0922690f355845c5481f909a2e3c5368879171511ce239881f166a09b458d82bd05fe220240fc57505fe126440f83650eae2cdc28f92ae90530c3c14791948b830af40f085c0903f15d458e85e9105111ce239826d0efb18042f48abb24d6150c15183090dca1df2239c2f9103e17a4b1e879f0dce11ca40fc57505f222343ab881f15c9223617c8b990e5710dc0b080732ab916a62f488252c79104e1b285970c1613bc21b84c3075622343a187410e3e1d8439783fb07ea10743c38481090a16a420d8523291e1cac2098695043602e2468c2bd110319dc3d192888967138c0dc84fe878b0f142594653811a2f72259c4b3165e2f045ef82f917b22344840955c896712cc5df846b1722166c59683170c12220432944b389662eec5948b8d05f21512259c57509662c8c87f8b1289670be42598545000a2ef2259c2f9170e0c5c304816111bd0f161e284b3176e2d5c5fd884f909e2232259d60d09662c845a885750eae2cea259d60d0cba238c5fa826d098617a425948e38aea1d5c451465d811a2ed21e2c3c50cba2c7c5a78b53099257443d583b1057a2ce232ec2f108d64adcaa5800517ed0f161e2865d0aea163cb1287ef9b1a43c458a465d96362cd417f865c878b0c3417c860724a61fbc5cb859b07891fbe3f790dc91bf15d42c790dd24221eac2dd9396911b130c44648dda1ba1eac33a932a91b3145c29491c917cd235e2c885750832029c3a985af069a2f9c46ac517270519fe2c4867e91a71d342f6935291a31e64335465d8c0e166c32e44c18982487a467d24d119b16eca8b48c78eea53e2461c28f0671230617888bf85460b9a259d0a109650b46168954c88e70c242a182a324d611cc39944b382c2526425948bd8d5e578a3fac437098622f489b46378c1e07841878a32886b10d43fa82ae896718c43cc873d02c212d425985530b8e18da15dc1df05751ae618586b8903f0c2440f48bd8cee56f22a7c5f1060218c438187990a9e54fa45dc2fb116317b4964489f8756431c15e40bb81ba02ea44dc4370d8d2266a1d866a912b3ffc75684772009154615085ed0c4a1542446c1612a31222e21b95f8910341ccaae45e18bae1782367c1df219111c6238879e856f0a8c36782b690f30a3c437c51f11a5207e151857505f217c488a83d32419083e107881e90ab10dc037484f8e8e451caae48478bd210dc3d446f5886e1bd2418c83102fa060472048319c5e061c761410d9dc2043479048178316205a3dbc29f061e542a3c0c62b0b5514367348f2302f23b8a18cc3190a1a1e020edc1db02f21eda417c28f105d20b6064882c8f670c0c3d94651861a4e64328482d8b4a075c93443dd89820f7240fce351b1605fc75e470f8e1e400a40ecf230c3639a4406c4532005201663281a88457178c115468d8d1a4bca293c0470a4d1fbe2ba929e88a311042288448845708ac17545e18b9e17842ef881e8fcb118c1cc92308f6f3b1c19a8ece8a97152c3c44783820614123bbd16f256503362c180cc8e4f415c75c847b20851c8e2ec84608e1f3cfc0c38e7e8e17353c4bf470181ee4b5a376c51f09311a2e4aa868b134d1b462fe93170c2d1b0e2c7907f09711a8ead68a58843f087c0184691811a2cea347c26d011a2d42345c005135519be18990652b590afe15f8f148c9f17f418682a12bfa419a15fc2bf1f05190e60f808d16ad008e010801f02de008c3dd4641809e0154206463f8f7a1042319c3212c4118861868313135d16f60d582db0349156e185960e8a8b43f431987990e7a418c380450fa2262a1a286d0730fdd142e003834d1a5a33046a28c41194a4f44645425b842a096a283c7831cbd13f61b88030803b15d400e44f98bd22b9212ece0504ba09846f343bb87763942244d225227605c223cc08b007d11563278e5088a305fc420443fac2228e2218c1072759108606c81b4883f17a487340e381c6222a01fc0e7007d104e3119584881f15e446743ff854620c204fc09f02e90d3e263834e84f3067433741fb83f609e21f2c04f0fc90f062bb83c08007050c00143d38be2594a1dbc5f122b90ebe2c690408737173c42a439783a60dd20e1c1c31f0d0e0e315925a839315b40e487bc86e717e498a43158f6e0dcc18a8b5486e71edc5524367a83606fc841433d99da1fa2199c333105a25a426489768667260c4c684c312e901165b68044865f538c19784c7098a2e3a197cb9909922ef2164c4f30aca157c5a34283969a50b2106d37b0349075e14c82970105048602881a50f75035606a81211c7a05f4716412181aa061c19940d59cca3c7c0bc8ede81373bac73d81791e75024e07891f480130024229886e80f7263c7f740459a622dc2020c0ef034900f68fe8535087d00be361903880370f4c27f40098012010400d802f284648f40d186d0805f006c0208151007a04dc012802f01ea12ec059402f80361c3c16080090082) (ReplayFast.packedGroup 6 0x2d44594859b0c0e132432587ab0762592459a4173808202040b98205041a0a145aa83ab165e1804261843705522ae2142c5910102131c3b1864b0f5a1d341428b2b05be253c55542df8a2e14a48e48b248553481c3a688d3129e4cc45a1428587561644901420d875616441068b5516222cbc20c82bd0e861d3c1df8753168508361d58591098e1d8c32587af24061d3c1d58591160a2cac20c8753077e2c92102c1730b2212f42fb8b3b16462cdc3f787630f5e1eb436f874d040a2c1c9a882ed10ae2ab42f68833129e07342948b30840b1d3c3a98b310afe07169c482ed25822ab20b9cb211626181c2c78b1d162a1fbc26284370f5a1eac1d8916516062aa43a688d3129e4cc458b408180822974040410f88c212cc27340818102220c34740ef886e154444540818102194c32e884f1145031e8fc95608103010425e858f0a6e0bb406380ef000a2ef41978161010103be5c38b8f158a058402140c78a6e0bb406384c92451031e2c780c70ede5502063c32f10b22e62056c2f1061a4942040c3ab0ca1010e2fe880880830f1414280410102010c5a98603165a081459c8b0f169e298c376809f8aee0a3c2c98437061e53e49a187750ee616ec373874d07620ae416f847722c902061428041078a2d5c04094ff161e2cb459c8437098a459433b87b1165a2ce4262831124fe2d4a040c28500820f145318b57165a181c59c8437098a1264b1987ab07624594587911d168213b45a74041878a05cc021804080df05840374043a5f253fc0648043085a10ac26d84e109aa02b2021d3cb0bb2172c06492f9081a30cc952965d013d01061e2817306120bc4020804309c2135c1829002808706e410280430336508c26c83051fe1010e2d08629082249541d9853b0ada5404930830504a1010614283c502e6081418483d300120bc402184eb09ce47bca11842b008250b40d083051e4636dc0bd8ee2808316843cb830527921d7c9bd8040808705cc14283c5040a0c241e9800905e2010c216842b09aa02b4063942d060a02040d08252815b16843cb80b3041a074ca0b817502161f92021c173050a0f1410285a106120f4c00482f10c52010c063942d09ca0c140408657034208b422f844d015a102c2b29533021e07142f240ada85a08b415493e100fe478a040cf1b1b6220440bd80ef1db5010e17885a10822495420683b300864a9403f808124c2477440282c7051a0c1c1e98305015a0d221e9cbd717e60f4c5be420d841a098a3afd5f3102e03e2321cdc92006062c73f4173850a05ca146cb49180905ce321828d05e2058400281728ad34dec98885d908cd0b4e9bd8466813f032488f853b081a0b4c95285d908ce4dec0d2810b013d01be184806e85a71694064911f24aa15a4aa185690b4a53fc06481a526f64c4403b83052a0208b20b9c17317b50a365fb800517f50a161e282d3040a1d7c2d0828d06464f2c97c80c90bf6126417f82850bd220e45948b0b166a472c21b879f0f521d340af958729a206b424b84d926f64bea41cc51126c219aa142c4990192187c1368b2b161a2cdc2ba866b086e0ea43cc94650e7a0844a828285269e057c0fe81e729a206b401581b7026d0a363af83eb05fe20e42f4885514be218c42f8b0b166a0c3c83483a90f421e7c3cc87a50e361d3439e86792b0e0ce419d828d258e55ac594817b09f521562f488e72c7920e617f826d161a2984414927c8ebf0be4102875f06464f2c2fd883910aa17a4440927d0f421e643b0908111c61444aae8bba91032d74151830902c2482a42ac26d0aea237a41cd3cb0bf60c8c3be82f904da19ac3d087990ec21cf48408839111623145f595510b1a057c39881b729a120e6aae8b68840b168421484bb04091d7e17c883910aa17a43af963d0f32420445f955d14f12156446826c90731df417c826d0cd61e64840955d233a2a223fccbf9170619ee18483d382c221520b9c31702e50b4e1e2867b05a62f645a882f90546183c1848bf502c210dc75f806f0bde2dfc88e8c0685a719ec1698b2f0c1e58342ba83c50cd62cec3cc87a5086e1cf433c87f929fe2c44a82960d15720ffc18287031a320f4c69084d919611fe6532872b861e230a169c67b2c1a0f142ba82d311022f02169c2d329fe1cac93e879921020234aae8bf88e571cac5b542d385a61cac546467b8f361b345948311166a0bfc262867a8f3715d4b1347658c0e0c4486e47638bfa181c59547598c0e131421b87f88d471a8cad68a568d47181c6c686a284b713bc12d408988520222288c58d0a3e559c28881df06c20f3a398c0c9105a0874215934f081a077cab642d385f2085418582d30d722fd2169c2f9086e058403982d28d9f0d942778437226e1d6444f8743016a08443b086cf0511194695b962f0ca11c86a008ae48df74324132925c8dd7555c552454585fe151233dc67b0f351b5685a928888e71bcc2ad43c5878a11cc36a8b2d163e2d3c59c8591086e130c1d586eb14c60c8c9e585fb09322d4c242c365052a1d743b183b10e421cc425c83fb090a057c05a812903591bae5a78b530932233431b46d58daa2ebc5eb884f17e51b568d788390646168c3758bdb177e2f44184955d05e21bcc84087610df6087436a95668dd723ac46082f111da0a543ae87650dde1bac33c82a306122392476c84f17d9))) (q (q (ReplayFast.packedGroup 6 0x2bd414792070e9a234c4a78bff0a2e47245bc873f278e4592119cacf14ea546c5d541c5886e2bf41368bb3154623bc4798c1505f621341d584c3038a073625c815f2b420a7431b41c586ca182c26183ab086e1d0c3a087470e3e1d84397867905aa0fd420e90c90f0e1204241841b03e6456a08ecbf717da2e6c5df8ae717e6180428f829523f2253a019c04102ee00cc890815f222e0bb49e585fb0bb2172c1138321039a071408e8ad704da2f34a3a924b178a1e7c0c7c5832581047600485750cd61e843cf87990f461e943b0874f0dbe1d3439e86bb0cf204742f488790756164425a80e10a3e4afa070cad5031e2294070411d8cd61e8438d857515b22e3c14f83b7023a119423384bb069a029c5b041c5a242057c88b82ed279617ec3ec85a30c5610dc0e2826d11a208ca0e2c4370aea19ac0e287570f3e1e642f4874d0e7a1ea4ab084fb16322d620e6c1cd177a2ee45698bbb0bd2147ca6c8728839b0bb40e68ae3172e2fa4136947506ca2f8c95794d30a2e111c57741cd839a0bd42f4963d0f421e7c3b086df0e9a0a5457088bb129e52dc0e5851715de2f8217acae517d64bac2f887a10f3e1d8436f878726d24b2428b8be503962bba0e6c61f158e2e645ca85f10e52163428f829f08e107162ba84370eae153c5664033808205dc0e28321039a00cc53e8b8d15ae09b445488ad179a0eac18085f1249617fc3cf87990f461e9436f86e70e9a1cf435d86790c2e0384833852502be0df4ad0829d24b100ce17a85e92bce1e843cf874f0e9a0bdc01985ff0a3e51bc4a78a44806717a456a8a7b0066531c18d87d485ef0bfc40f42f594fe2b645c78bcf0be200cc18d85170a322d848e48bc6839b10dc0e6826d0bd208cc85082bc846709b430f8ba7159613bc45e41cd8aea07342f4862f26c61e7c3a6956114e258dc56441cd8aea10dc2268575159a2ea4277860b0e0507160e28a79177a2ee42f49517177507160e282ff039a08cc5718be904da51d41b28be326624aba119c57504661e84318872909f108ce3b0874f04660a545428ae10066531c28b91c917c108ce5728a8917d600cc369851723922f920e6c2ff050a1e843b0874f039a2a1c1a98be8839b0734119829516662a12119cb33151107365b4829516c907165638a6f17322e544118b9682ef0714119832f05ea30745ef8bb716020bdc5c282fb086e23ec311860f053e0d243a086df02ee303425d8c1f0bda07321a4c34917bd0bde2c884c3075610dc12b862322ca10642bb87430e823c9c38d871f014e0bdc1fb837f06c61c5434a87050c1e05dc1a842f58466071423583f917220bd456d43f9838a08cc020832f0cce54bc18e8baf0b1e480c1d48b5b062212ec80e432f8466071433383f9176e2a9c5ef82bd0e861d3c1978b8509762a9c60e828f1fd6521c7d543f9846607141fc8b9115b611ac17ac2fb05e90fe60e282332bde3064af78acf14ea20bc5d742338082071411983f907fe2b745c988b9116a0bfc2f883ab17ba4a243cf87990f461e9436f874d0e7a1aec33c80e102be1e5414e82ad055e5804ac3811f02f20e3c0fb833f0d060a4c5ec43ff87fe0af433b87a308bf492c57d8aff0bd2579a226c2ff0ead0ffe5688301176a1804944879f0e9a253c5d88529174a160c2fc92c087f307142a28759158a492c3cc9063062243ac5c643d385fe4a221e2c30f233508ce0e283c504662b745c98a8317b24bac3d0874f0be20c6c5b180330a2e47245ee94c7179508ce1e98ad115f60bfc11943d38fea29dcb1b8bb0878b07143ac8545158a29b42f8860925350b561b286fa838b01040e28bfb08d62efc5cd83c5063a2b9c17d8bfb06220b545f943c595ce2fec5cd859b077f2a2c5fd882f17e50b7e1b2871f0ec20fec3ad90c88553418c86a41c5838a2ba45e082df0c1e2fe45fa872911b20aa216fcae9173a2dac90087a10e9e1c6c5fc88d717e9071633383bf078a0c1c1e987ab0cea07149258ad2838b0bfc1e987ab0cea132416f81c515c50b7e16f83d38b3643a21e2c3111f610efe5cb8ac70be250ecad44349857a2eda197cb3318390bd61d5829f1ed61ff43d687ab0dbe0ec425885b9055e05e4a4d40e1896e16fc2e3894f20ce0ab4157838f03ee047c34181b3031a038419f42dfac961eaa16ad0f10f5a1b9c3d7871f0c0e166c204918b0516077c13f8bed016a0b541b285ad07f10aa68f9894e850b19ac94541c58b1e15d4394935b15c905ce26184948083010452e810f82e6020402081c5165e1d8c087420d85f60ce2087cb290b1e12f429b82ed1556083410e914306221eb4373810e841b163c52b86a306260a3c8a741c5838a188c21b820d16aa2d4430084bd0a6e0bb455c85ed07fe0b046858d070f1248e436394b70396145c3c9420d898a12f491441c58b0e2cec59b8b350eca1eb418886a1166217d425e81c4840b4a84833417380822974102865301020814046817305e210dc3128aff05421fe4a7f911d0dd6302c37885f3227e305a102c08d010205cc0b0826d0b1e1dbc56c88090c0a2f3a0b9c88702e602345de4173811a2fe457282f1061a163c30390db05ea1eb454486e7043a043e204929d23150206020808102e6199497c8499021e081458d8b290b82297a102cb35021f002433285f7097a54f49bc85d9021d05ce04081731636) (ReplayFast.packedGroup 6 0x4e0426886d9214d038617d803305020abc9c0813104260b040ba809101c10abe14093810582084c0758321060a0bec156cecf1ca605e478642959b9e05e46eb41db83b63c32075c2130066184433181a90ac603ac1168263060a134417590a70ba6178c36c42858332099a109c033042650f40cc828184ce00ca109c03309b2137c10982678c22446a109d38103ef10f441084628067084c087803303ee0102123c2210b0e318c249856e84670a3c00e4217861e292a109c10f0cca00ca106ce5f1db205fc6d741fd87b6118a0fbc3030fe5043e087803883df0bc417f8ab6821f55dc08740ad96d202b4586411d848e04720e6d23b1566071452541b184da29340d88ab4838b46748a09288837b17b4ac341b3808200cc1908665284506c617c86b8831f10dc361417782ee131c2628b8c82ef2e5c2648bba823f07bc32a8da68233396c78a81851b5503866d1949f1e19034e13182db1b75013628f830f119d00ce01c803300820c849aa85db2b42057c02680e101a6188c9aa85fb0bb6172c19088750ed204640bb811f15f22f5c5be829f0bda10dc89f882a823f04640bb84ef0a3e16340c790d1090e0a2ca6981df023e2dcca6d85f31585063e3118a4f11362a020bbcbdb04da2e0455184370b1a4344243950529a6077c3a1828d0e8904663118bd115ea305454e8b79086e4344a8294d30e823dc435740d3864203849aa85db2b42057c31193550bf6176c19088750ed20bb408c80d302ee2be45eb85ed086e04f20bbc5990a3e0a3c08f87c11585047e2bb85b126861dcc2dc83b12a09034e57e80d304d904665e88c1116f210dc147830f29ee5412070cbf317ee2b9c0e68bed0bda571c243404d807200cc02093550bb60c84ad0815f0642192417f93550bae17ec2ed85cb0b420fac31588750ed2013408c80e1023e4a243d0879f0f321d843a6873d02ee10dc27d9505074a09c486690d114ce51d452041778bd205dc868851129a62b5ca3a8bc482ef558453e411f85fe18ac136866b0f421e643b0873d023e10dc27d9505074a29ac13890d0823f09b453f90d1090e534c0ef90f7178d038617f862b023e17a4944879f0f321e8c3d286df0e9a1cf435d867901c20e941d4827121a229a208fcaf316ee047c5e7411985fe0a143d0879f0ec21d3408c81770bd247b4ab08ae3031e2f8a0bbc26d1512434424394d303be43dc5f2411997d62a145f490d10d32534c5f0404d85fe05dc02681b102324a243d0879f0e9e1b9caaf83c5157d0466560826d05ca21f408c41b196ea58dc55e404d85fe15f41d4927d0f421e7c3cc87a30f4a1c6c3b086df0e9a1cf435d86790562541425a84fb0b72170c21c843b099a1d2407085990d6e085c109866d009a012c28a40e189f603845e7417785fe0a143cf86e70e9a05dc0d885e92ac20f1457141b184da034c572417797d258dc570411f886e07da01cc0390082047c16086090cce05dc5ed8adb0bda0bec14f83111f763f1c16d831d1db22a04ad6866f0f5a05e4947417785823fb42628bf315ce163c0bb83be823f00e45ef8b0105f6307c30082c1235a2fec21b8c1d183e2c042f686671a2248e436381cb0a2e14a45778c0c8233163414f82fb051e0c3c3e081e10a4614848c594cd0dd21b9c10b86d70dfe099c19b81b303620462069c28f061e078419c9599231500e6333803905fe18240198041023e1d640e281bd01a62b5a0dec60905820104019811f0be2492c836879920c64a6c8a18a7d02ef0c4418e8fc6823f0bfc08f8ae30aea450c3d586750e41047e17f85f1023e182418895ab1775047e17f811f04da083436a850e823f181c2f882ff01a70c44ad54039808200cc33382810c3e117c3cf803917b210dc57d826d058234443574039808200cc333845f0f4a19e417f82c11fda00e40bb872b14a100e611082ff1f763004315831d21a2121c2d2828b0d1207f4069823904e2077c0f387951e9e0e940de815f0072047a0bbc2c11a2205dc2f8879f0c3e08ca140cbf515d21ca43cf82c11a223fb45e086e70be2187c307829f04661dfc243847d057508ce3a686e70c1e0a7c3bf846f08fa419ca729278841b0bfc24394ff03be0a143cf86e717e107deb279200827b13bc14f81e1061e126a08fd4ff07d6047c33587a10f3e1e643d287610dbe1cf433c84fb096e12d456e8bd30b7216fc26692c90b1a1cc428985150e3a1d2c19f81f7027a109a08fcbef11962ba4142858d0be21e7c3d2829f21ce1c7436f8679055a0abc19f80e7023e457a0e2c5e90be22b620bbcadd2c6e2a0a08ed14d06f500ce019817700820c840e293cb0b46089c88b91210b9617ec0af811d046608345c88bd117ae2b6c2c885ed29b6077c140828b29a654e45e4420d8c46089c2d18437041a2ebc57c8c110756130c2cb85ed09de0a7c16f8684841b10dc311912102be0b0411385a3052a13bc2c6851f11d20eac261820c852b10dc3118bab0e722bd426185ed053e12e4686876c84672f6c1368bb3182a10dc1d584c30b22083616f8743097107365fb8bed15162b9ca8d8bf2838b00cc0bb8041023a07145408bdb17a22f5ca8d8ada838b0c8421b81c504662ebc57c8aa118220eac26181cd06ca167c26183ab0e861d1c38f87610cf20fec16a90c904be0832119c601086e0c8442682330756130c24283ab153a)) (q (ReplayFast.packedGroup 6 0x47c01a8033094613ac273848d072612eca3c8403034a06ac84c9655250a0c741a44281844255ec1749285054e049a02bc03500ae190a132cea90a0a3f920edc33105ee08fc7dd40d1860a18cc0db843d2236034425185cb063a138c2468461052e46c41328429219a06fa08fc11f006a3faa08fc033006a0aec23684d70502076c0c8921d032636bc08f8e5f1d523fb47ef8dfb0ef6021c1f88fbe83b70a0401a81db270208320edc281006a0834019803503b60aec0db84d708da0c9c068428185760a0425d95ca85030aec0db833703b6091426b84d3006a0a040cb8dd51fda3b647c38e5f1fca3f7c6fd8f4f006e23d41c5827501160fc4444918085030aec26981db060a00cc01a8351035a5684114808f05010d4626b846d064f066c7ef8fed04ea3b6475483271bf5076e15d81db033206449518340869304347dd41db857600d41a0834900ae076c90e864283b700cc25181da80af00cc251805686930d0415d803309ae0d240ca921d032605b40b59377055e1c621a4c03305760d0426981db8442076a02bc22103b606544218056868f00d48014341821a00d47dd433f89ae134c236921d1d5a3b8c7ff886d1ff90cde09384bb004a510a18ac1db032a05b49bb82e30503176c14041db891a01540ed42f78a0e3c6215dc2f70576595401a81c2857700cc01a82f7060a0aec18a432f894613aa15dd3810b7a0cbc9b79099057613ac273807f00ee434425d8432865f4e0488d85db0f2a0cba198cf19030e397a197d38105760692193c10707e24acc34a86a900ea1dec7f28e5f08a63faa18ad1771e310bde01a84a085eb520c17a41818c36060476242f581f21b6c6cb818b1c850b9621e83930732122c2e584a482fb05f471842df86ba17e423342d5887a09f49b342bb8946123409684ea84cb10042d3425d84ba3e447af82651bdd076e99481da852f10f423090b1091909ee1e58346842730dc75140f781ee20020edc48f04fa178c3e4419d877a455a098c311062a0c3c0468a64816f06740c3951c815708dc124856e806b00d401982130156076c9c080b7087a137c13e8131091902de05b80330156076c21e81532702084c01a84df037209f424684610bc2199c1c888c9216218ec15d819b243e0c9c13d95e9043a0a5c39d90d906cd0aee05581db0426137c01a93810066199c246843d04fa1184858921d035a0324270921f05760b0418a8311061e1a4453281611dad0aee80c900f1dca3abc80a82b187160032157c64109fa1032140c48d00aa1f1202bc1950322015c247427d8b961744247427781ba0fc495942539f6e396c0c08ed68007012400141db806600d48f48666815702ac0ed82130066136c13b825301aa4e0488d93a9034e069424685d5285a46c4096827d25e909de0ed84db006602ac109803504ee4e0488d93a9034e069424685d501e20e4c20186671dea46c409684330c760f9c13e861284ef02ac10981d3858253b2055c1db042600d401984db03a602ac9c09099091a10f4b1581318cce11849c49495037d02ae0e981db09b6084c0198c39026200cc0ed84db03a6084c61c8701085251ac1e4803521c202ac18e85a68157076c0e98213187208840b5870107ae00d4055866683a7076c26d8033042600d405b81d32702426408593a9091a10f403f962b229a199c2308ef506ea18ec2de84012b99074e0ed84db006600d40e99655033e0b6c246827707fa2bda13bc03303b6136c0e982db033e12341c9839683a700cc13b91e9060904c60e987012a8e10a4217813084ef00d416e95950ccd04c6098959280af178c222805683b7084c01984a309c900be01783ed07e2383a0e6c1db039a41241c4902a808f1cdc340849d0096011c6f141db8716076a127d08d04fd009e0f581e9004e01e40674247a9020cc210bc0f504ee5402109c03503ef12f433341ef9076093a0edc385071a40c20e7c3f11c1907361c3838f205d06c6188860922e643520d1cc9719650676714817d1c69061699e8246821b0bec0f740358cca00cc01a861126aa0c140d885a1287a084cac78629087a446c5d681312702067c0d180d5045a134426a951300b2104492a9501030a06743de850917aa2a54418810c8363199401980350c224d5417d82c1060a1684a1e82130c52446c2519381033e068c02c80d5045a544c26a92552a0203d40ed419d83622bf20c2caf9039a09b2075c51f0a522a3a070d4bd167d036e21e86d92b1100d633280330c22446c9c084a303ee00cc21e84a32b12184488d9381006a084cac784bb01b6067c33190b10fce162c23385e70bf214d416080e101d654a454a8185167a3c5a0c2c603268503ae5258217233e2bc2070cacd04da293457e831b1581036e01a821301d60c8418282c103de0ab2055c6471872174c02bc09100ad00d6332803480bf08fc15f403581c20c14019861105020abc0cf86630abe06749c082132b1e11b421e84a3070607dc24585f908b6135429a82c10fce0ac401a823f048a036c72380aa806b1f9c15888e1006a02ac930823906ea0d040c2886900be3c447ee88f710c906167898e59030a36a202fc03507161a0c504891d1de6017c0c281cf1b3102ae0558f81076a21a41c586828563012c0238dde81c3038416082fb1f6d0386157828101c200cc308819f0cc6158c17185e30ba6) (ReplayFast.packedGroup 6 0x31e06381a28307164c3a787610aee13bc28f94892a2a096435b417b82f6286c2f495e70f3e1d34ab08a1682f7060c2f495e70f421e7c3cc87a50e361d843a6873d0cf213ac3338217087a1844ac4911b06c2493c0d18e6d0bf205ec4e194b713d505ee0bd85e92a0a16fc5108616842f17a4af387a50cf21e6439e87a10ec2085c4f482ff045e057c0b089d522421cac4d8422f857a279c27d83a5268e0d840d189ec842f17a4af387a50cf21e7c3a687a10e36085c0c7817b82c2057c0bd830f1372448424c417b85fe17a49968339067616b40bd4217875217a4af387990e7a13ec0f9c18f1415068e2ff80fc831f17a441295e682f705ecab541838aea13ac33389f105fe489c3d087990f4a1d3c39e90810cf2060c50786112236493c73685f9031e26f4a52955d13c1063e51094f883070ea444584fb13c2057c890872b13790606af387290bd22b020bbc9f113d2279c2f491fa82ab1b344a2414b9316258c5588980829326ac4b28983131a470c2f889428243199c27540fd8b1a574a074d5db121902ae00080aa81c74a244f840c5862e2782057c5fd0c0e283a055c243042d02863708924810b0c34480405b8cd6257a02cc58f0b3625ba025c2ff2a3d011e00080aa808b13140c7400f8976003a01fc39f05c9005606b801480770bbc3274025812a09ea011d0df164e4312007c5810f99001e02781208003009400084df0045000600780010736001c26d8024800f00040078007069a0d2c27885cf0a6a15643238d411aa2354c01d83bd187a50b462c853b07e200fc1228d2e807f13c45cf8ba30a3e2e82000c0250002136c011403b89e201145b7965b16e90006007802509e632f4000803b09d200fc2518b44807f003c6a885650abe34dc205800f1a820fb46a9803f09460024333403f800e0d0c278826d0302146c5d0403b801e13c41d185391a110096007805a80473554007c02309a6008c00784d92cda0a0402a805300a20092011d33d001e0a0402a805300a2175c2ef8bad0046133c26a8025a432329a011c55f001e013c2b28055082a177c2eb8bad05020144278802309a2486445988a1114e221428d82348047157c007804f0aca015420a85df0bae2eb432d84eb08a612ec62e93c12c9a008c01c87ca802f03f41cf849e801f003c01284d50076005a012c00f002e135418a93c9004a479c6894017801e133c02c400f801e114c00b800f09a2134c8bd8490802f003c2688d13001e16d400b800f09a2134c15d4017801e08fc26884f10abe14d467a85d70cd230042518d59059205da007d33d001e136400b8059062a00ee0aa8d12802f003c02c84d905ed003e02380e9001e016400b808509e2031429a9391029200fc1f28cfd273a00ea01fc0c5272213c40578535002e15942b38183014209cc0f9939d000e35140718c40807733046a28d57007e316a007c0e9008e068c00782af000e00ec2b384f10ab213d406285352722427402581f30d021b040a58caf19fa06d20a5c4f10a6a159c2ac84f5213a07cc0c1939d0a1503a602c938101d1023e061808e81d301649c580470ace13c42ac84f5001e03a429a8155213a07cc19840e9808e159c2ac82ad0499023e48982f31201011e02c938109d60164023808f0bae157c33396550cc5023e176808f0472055427885352bca07cc285828b0bae157c1938667051a4a2433187a5060e464a047c1a3055e001cb32808f01d233046a28ca52bee3102074d39d045e0a5c64a800d2cb231e2047c5df0bae123c0d1800f000e00ec27993a128920ad49d592190ce61a0c3528cbb190a10c464f404789d601649c5823f05ba052412282b5066a005c0478017010a04240a580e9055e001c01d85d709ea493c3338137279611b40f58c4d008e1a0c65d4335848a0b7415a80e9066312ec2ef85d7091e068c1578007007613cca16853b034a0dec9d592190d0627dcb268c56864f13c429a8149055e001c01d800f2bca012c8c3915b0a1608bc9ce4315acca344a17bcd1305bb4aa4aef41f39a1e07cc66b42bb99f2330c19a8d2281d3000465c80e919590ad667581f5198d068e89e81a28293052468242af800e0e141c38d3e855b4e449e64149829232ba14bccbf194605ec61f4047989a001c01d8001008e1a0c34a8d4b1a7e504c62b41a39976050c63c404b8096012463e4183992e068c6148183191d0a5601981ba84cb0994500428180da4b1202bc0571d5109964eb80051409083e160820e83030e041b49215084905f6286818102fa390a120c2951bb507f60fe89e0845f32ec64f817b187507f60b08a1a83df15ec0fe41db8bfa4cdc30c411f88b21e02038d08500e100ce1608032823712fc2c29526816f131c7e14035816e0ab2019c033006a4ce2068cfc700af0ad47b44033806a00cc9c0811f01a2064402b823f0419015e02b803301a206640c892a281a300cc01a938103b5015e01a810d023500ce01a8feb0066034408f805704720c1414b81b7048208bc11f84d309ae123402a8265032a064c16e816b02da0a041b7882d03de0aba140c0d10e3200ca132c0350419015e068829700660d0402b84d304420c52068c11f052e00d4019846d2236054c2e581270946040414094d301a214d426b845d039a0992140d21d006600d4140810d067e0d1a14bc035052e076e0ed811e852f)))) (q (q (q (ReplayFast.packedGroup 6 0x448a157c00107c10ab6000840484df000413742a98002503a08ac00102290a9600083e8853b00041e6429780024b9a140c0010f39083e000878e830300042b7405b8066083c0c08031082e016c4f98a35087e15dc2d782a90ee1083e0198a3d030312ec0198031082e083c140857d05fe06044e6826d145617b48d0428193de27c44f6857504e717a418882ff221909062f4921a830309040c089c313da27c43cf85ed2bb509062ba82410f421c6c3a7947722fa0d3428b9383144109068e592eb0bd2273a107ca3b146e063c5184031897600c20bdc17b265628320bdd32b13760d4c5154121866227fa06dc6770f460bfc944932b04d9029e13690a913fd02761e9826c80b7163c2ca8c1080630004090803102f61174225845b00b618443da80db2b12446c14e830706c204a404e89a713461ccc37487610346267204ec611014e02749e58910814f07cc2f4862f10f61e7a04ec2ad04d9016e0bd812100620d3402d809d014e258c4c589811346083c4d189a7254a2674206804d019224aa053c0a712fe090c4be40a7814e10dc12082730d8a2512139c5e923961e8421b91c504e61b144a842738ec20a02120c27304d902764898907013a029e18a8988813b10dc48889010bd2150a02dc17b024200c401a805b131626044d382af1345016e1a6805b014e25bc136897d12be02744c340a7848217a4af387a10f321c6c39e8243052e029c15e895a852f063c4b6424184e6262202dc321254a4d540bb93470bb6057c1d2856d05c60bb402d87990e7a09044be84fb130d090612084fb052d0906121897e841f25cc05390b905790286050899883e715d42be895e82ab0c9c0aa85e90686472a0e3c2bb12bd02ae304811701561eac8624183930626ac4b2898d108e26a208bc98704da268c825897c815719d41d882dd2486096202dd27d00b502561728914806b03a44874031806605ec22d844b08ba048401a861109d6446c06d8001022e19643da81132b1206fc1a2813300fa00c400083250cb21ed431481f3038e50b405595f080630a9416c8031045a02548664117830605c206dd43d01b5038e2d0863e806b00d4090817b08ba0d3408b80c3041e028c0718217943a28d44f18815068d038e07183490f421e7c3cc871b0dce1d3439e834b067e283410b89ee841f05c40f9411782e2117406192a5022d07ce182822c822f103405a8305048100d60bd812108ba112c22d84eb006a28745088a39145e10fc311843709de1b1c4e84035869a045c89081f3006a0d2410780a30582012c19b80e30f421e6438d873d2ade0d2e2ba833125020af44f44035800222ac160803483e7000431485a102ee195c45585e5298208b4153942d0c7d05de2d095b5254a15b49a34117869a057c08b834902ee09b44ff8a0d013a27ba0bbc57502ee0cc426181f3141d0cc64fe818f140105de19881768307000431486571885045e000815f0c5216840c182a7022e195c9529347074a15b417182ed01c61e6439e834909f6283c0f98a0c8693285c50c818f14350d1e5088a03082628ba1a1c79920c60b4a1a0c08d13c90cfe4f889e11436222c50740e3a4fa038a19bcf0f1caa05e47684335a1f60d7a198c3a90afa12d43a186770e361e8c940884b24f90906116942d04810c9e3668952863725842be83111336443c2f8893e862b1df44a542f78efa255a11ac23513110b9648384c51211096612c895a85bb25844c4917912fd0b4e366959e85934c6c51642b58e660df4ac3422f85fe28e2115c9db011a286a0c1d4b3080d05ee0bd818304da0484019898712be268c2f491cb0f3e1b9c11586112b1e446c493860302520c3c93c893c845717a48e587990e7a0ea44be953509f625bc0af877d12a20c849aa822b034e172c169418382f6060c090822f1316269c15a89812b1e24ac026899c856b269c157c4370c462674277851f0d8e25020c1c17b045e04840c1843d0c22563cac48361055a17a4af387a10ec2068c15782b485772514370891a856b56241b085e92bce1e843b081a32b1e02860508498855f4d543a8896d06362572156c929061e528c49f418383060a5e4c4818f1309060e1398183052e25643be8944852f090c2f495e70f421d8421b91c5050309ec362849884f7422423a81a2830717a4af3879f0e9a060cab0895c83070c842f495e70f321cf43d083a9048654d427d815f224208ac0d3875126f6060c233896d0b965012139c57512c225fc139895305e64c4c370879912521cf4840955106460af40af94d112e109ce21b861f0642266c49f92eb0be21e7c3d4913f02be0a74ad0425992ca412c4ac4243831e25ea011c9a9004608d6262897e845f00cc0bdc17b146a05ec487817b143205ec13685e9024227bc2be82ff0c621e7c3cc86e70e9a1cf410b8a0d0c22446c9278e6d0bf2273451194751455085e1d485e9238a180427d888b02be277c89089bb061e561c23b9279139905ee0bd80e9922624442f495e701d21e7a011c961004626a20bdc17b143a05ec51c89f30242085c508843d0c22562488d8361249e119c2f380c7145d085e51c84370c02085ca82888b02be278c890809f937e10fc04f42178e821d343a1874f0c0210dc2bb806f0d32278c51385f9042e26fc46a809e842f168c932831f224217642338a2f021654540b7828b10cd) (ReplayFast.packedGroup 6 0x192c21b830d02c605949a687ad0f561b9c39786ef2256120416781290432069406480c112e2020c8c5836506c607b40f140ef897a487c25180890c12199424b80ef126a00ec4a440efab9e1eb43a69067011a24ba075c089015f199425e89a9243e587a056c497094612f426d86650112057c0538045135202340448665097a487c4ab40458c12011449f826d0b1e202490f8952808b011449e897d0a96419a022c31124de4c1c3d6874d20ce24d449c8045074a0ea48eb8930814f261c4c689890b1e02b449b4089806602243328a1f0946029c0a480891436125c2c789c9015b17b418881da814f022450d84a3015e022450c84972ba21eb43a690671391022633284df09b612f4251817b01de00cc0568089014e28ea044c4a3097a136c26f866502f603bc01980ad0b0a0224090809b08ae0f7c1d2885d014e09b2056c49701d6487c0c189c3015a00ec4ea4183898a2ac42c788531dd503ae51d8601030602ac07582c12a1103ae2fb8627054a495432382ed243e214407541839dd6487c42840a7894612f426f866502f603bc0198601086e136c24b85850112048404d845707be0e9405389d32412419a053c601092e21740538205139905ee33284bd0946125c0198a0f1426487c4ec803b138d03be01984bd243e05c2075ca1313ca274c51d80ef13e9022631384a308520f7415280ea801712ec0bd93790852560c0058919030210a425d958309c6022425693df01d506060d9803882f705ec21484bb094655fc00583ad0c3a02c448c8033050e06ec0a682d482f7002c25d817b0016447425d86670e2e0d340c1818d243e296452b84c50301063690f8a648307487c52f418194b619f4530417baa6e10a41d6861d123206cc9ec40eb897610a41d686710822495477e908729f9028e2e685dd08c9010e075965b153214a454d400b8016010c019933a8087010c17882f31255010e051800b08520eb49a3953709762d341ac83550085028e0bd80a315422a9c8ba934d02c21852051c17b223a028c54b8a91242e182418b88dd2665028e2f7800b059612ec21483ad234a485c3d186bb0c3a24b4051804102c2063425181af2afd05ee0058033124103ae54980eb1521010e021819b09ca128c0d98009124d010ea1e8376801712ec00593d92a6e27044db817b1376163c4de8043135905ee0b088fc82db088c10f415587a20f1c0c0414b88f611dc7e94149941a131450c412f8612255a055d46701560486a33834f098a27da08bc95112a6013424c40c3811a24fa011c4bd0045028618194c10b0e088483e93ef0ef201e603c82032c2d00d617a817c8063266c4a98971153e25fa011c031004600d409084d525f205240a5812f02aa1e9c2c580c30266028408b895105e613da0aac12f018604cc0aa884d022e02820aac97d133225bc54f8950829f24ac48f891926661724490414b806600d20a4d2f9082e10a48c281b3025e030c09985e9038e1d9c09ec97d0efa2542099c99d009a268a097c9a704da254c37089288243135497c83210c662124a11816d28fe31bc402814f250a070a01ac0350062105c489890d121e24441d784bb1205045e147851f083d030e4958927031e249204fc499031e278201ac09f004600c401a84bb09aa045c06191cf042d030e50e8a3513e626fc4f18a2f018621342bb825a822f44a451a89bf145e013451c403f975e0a3c53a40358062008c01a84bb09aa00fa07bc43d2b1100fe07b961a806b12ec018809f0046135489484172c2603dc01f911b0692048401a8117057900fe9278139026600fc85d41178e8619dc3b087a302f500d64f48a0f006a283207bc5cb0bf6184407b409f804600c426a90910bf6172c8c2842901ee2874a1191851472027c18f89f3142219ec4f1409f946a27cc04f8a1081ef0d2420b80f7022e04bc5068a0b075e27a2097c437025e063c4f7806f13bd04be24c806f13d9045e507843713e201bc4f040f7882e44a407b812f022e2832097c0f70bd2187c20b8437022e26ec515813d1399045e2f485750b66579c3d0879f0e9e16bc510851f0b06272c02592c081ef105c136822f137a16cc1194035875e282a011c023006a262c0198023006a2872055c34f13f100d625d80350046261c4c6805b8482262201ac03500461e6c5b3826d17d215f41394035804600c420b8b6b17ea2fe41d78bee8047016c01189ab097600c44d1858f015611b426a841712c61d541d480f712e6131c4d395d10f5e1c6ca398035078503de4d1858f082e26744d386050a3e16bc3ba87712196418caf5956721ba56b41b081df12260c1c1e7892a815726040a5952f085225ca01acf4120b2037c1c38860804712ec011805b006207cc05590ff006a25bc1208970806b07cc215842d02aa00d418d85e90c5e1e6483180f72636266207bc5e9059643ac0ea8307025e2462055c41701ed008e02d8031082e12ec0a480ab022e008c2628259075e25ea0a4c41712ca260c4d2891502920ccc01181830bd2057c3b3892d2af20bda097c48721a2571409789a081ef25944d289a9075e267a02dc4bb00b5000600080f6823f000408f4343800215a219fc00123c50cde000846886630004a804271800209c218ac0012621079600081e485cb00042d542e380021c1a16ec001095d0186000806085b3000456f42bb8002)) (q (ReplayFast.packedGroup 6 0x42040e2414f8b4202d40a741c58086530c2d7417fa87a053a0bbc12102da0704acd958f0bf606cc151830902ee26244bf86f5132502d614780b4829f06cc022412182420a2c2fc814f0646032441f8225220a56ca0a7c121051e053a0bbc2a305e615d42f4877d15764834372878b265a14c415a414f822a06cc0a7412183820c240e0816d05e646542ba9312816b0bcc2ba86250b26085418581770c6216dc2dd81210ab602d4379874f0ed656341d290ec82ef08542c986250f421e6436b874f210209acac685c5016a105ca95416d82da07140e3817f0382180c0d986250b4244740228755064605dc4ce41c78366269a0e2c16d0366061e09989a682ff05b40d989a702da06cc0e281c10c4a1684301817f030e0c8c0bb8f71051a2f445f6932d086e0a8c95e41c58ae626520c3c17f0c060114b18899482ff17ac4ca416d8382563c251814902da0a8417781c5087a0b9cac48aa306c217b4063416d822a128ca1e861102fe10f488d958903320d840df802308c2179c57e80c715e904562c1943d0c2218a4251843d223617e488e966b2b12066408a8371014e05b40c341c5917e2a720bfc5a12a26066c0bf41658c1a0a3c8d381652196151c46341c1811200cc4aa8089093202240e0803312a50706019851f125e5594b0041778a22432c3ba80c902ee5454108957282ef13bc2c6851f0a221d7486582c30eea0e9485f408981124d542ec85cb0b420c84a11959d02ed02260e085a106420b049aa85db284618a4a7395a102d6022415f908b0ed209c411c81c883830c84a1193550bb2176c2e585a12b3a121c3ca8053038205de26f8176838357145249381004611920dcc25703fe1c4415f4177a846138426c846108ca05dc95281d5081906d62bb894f268255220c6d5ed15f106262ba80ee830f10b416c417f8852029a0bcc9cf006624fa039d20b0b7201ca0a2c48d04fa42c490241118b961c8a083c033008900560e094a6802703643bb842080233eac0088fa70946004c74c80111f4e134c2678fa508a6394400a8def2856082478580e7073a3b3200acf0b1f5a004c74c8151002a50c47664015828a05e423c401180263a6402884970046135c7d6801108da11d47ce937b00263a6484d8ecd1f4a0e2c7d68cfb1ca2051c08280151b420aa46f7827507e24acc34a869f020e048a00ac03700263a6484d8ecd1f5a3e940a6836d02fe00540dc81971baa37bc1f892b328721a547cc868103da232200ac01325323a62008c0131d32014424b8023029a00440c890c0802300440098e9900a2125c01184d7022236847d28fad00263a640a680151bde03b40cb81ba802b0fc400a41119d9a004c74c8051092e008c26b8fa507163eb467d82a91bde09d41f8808b23021a5439b81111ca2051c24e411180264e0474c401180263a64028849700460044083c1c51f0d00460098e9900a2125c011814d0022065c92790c1077500460098e9900a2125c0118da11bde00441dd80bb82220644911401180263a64028849700463eb426b8fa507e20e2c008845d1d9a3e641de80ba802704a40838f0b1f56004c7d284cf1f5a3e9c23b81870046013c00f814927921ffc6d08041031216f47c54187820e3eac0098fa5099e3e9c7d68477004605243e74013830e3e9c1c5818d1bde041c7d5802300aa3e7423d80130a09061e0c384531f5506360278187020e3eac2298022830f041c78580e71ca2040c0c3845527e9061e7288103020e3c2c073818d1f4e061c0bc93f4830f3eac0c384bb2859061e0838ecd02063c2c07393f5020e3eb40da847f1f3a0e542368f0b0252061c7c581c70b7a43ec1bb41c7808205c20dac1071f5a3c2c073814119f61dec35586ad0d4a1a5c37c86bd036a061c7c581c71bde0fc4a4584cd06263e440199224838f00cc152418d820e105c24b84ea820f071c7d2818d1d9a041c7d584d31f5a3e9c23b966e831b3eac0c68f99038e3e94269845d1f5a3e9c728847707161e0a0c6c2031ca204fc0e38fa503c633ec102821705c636841b68fab09a63eb40c68fa6842f071c7d2820503c60e146f78275284908161f594411bde0fc47d642039f5a071c7d281e3070a07546f7827507e250920f1c3b9077a572c6d041d58216064c94941c789ae3eaa0e2c15901e60a520c6c47722ad060e7ef8daf1f9a108c6fd417b82f637dc7ed83ef1fa505ee0bd8df107da37ca0bdc3f11825052e0a58ea082cb16640f0826882c7128c0afc02309cd028632280a0829301448d5412186161a742ad40ef85e6085437b85b70b761b2c23940eb8cca4be201dc03b092e0a8417793450dbe17b421a8548818317a42fe95aa815b0bf42f884090672150493186fc814f008c272409585e60712044c4d1004501169a68919124e15d4184891905464ccc48c934d05e618c43cf933b008a11b40a740458dce247c022892d0c22446c09487331251011648c86cd2699001e25e85f707c6128c3328007011212f404a921f008a125c48780a7010a43743d6874d1222419c47f40a7aa76255a04ac4a3097a19940448007012a55dc0b88eea808b18243078982800f02243328497014e03ac04484bd092e487c003893d04da00ec4a84007897a14dc1768497094612ac26d84df011203ac022921f0c1202b4003862d095a163c077893f046a1f744bf89530632) (ReplayFast.packedGroup 6 0x16bc32682930436263c1e080a50d0e26248b684c701720fda0b0c161000a058a0b0c15f02c2058e05783e282c30bb48a187af0f5a1d3c3a981610afe1ecc960892e82c31ecc4a6415f92e2058c0b0897312ea057c499416382c229744b9416184aa05840a489710bd215dca6b85ae82c325c428f896c8293058420c896908321e843b0816312ce1e6439e814922f225c413d896c82c710640b18975094625b421e958906c2068c4b84163a87605860a48419248625c20a4c41912e210644b989330292057e2fe91430f5a1b7c3a6894f0a2e14a44b585f5261a072c8c8933f128d053e05387b28293106452e8974828b25f409dc13b0e1629744c1413b827625fa09ec97f2aee04ee121898081830c440604135a286248c3d54131887a05149c080e08243135c01140ffa9820772067c1ad034e03b4067407984424fbca60807903b9031e1d682dc816f00cc4c3400b826a48f409d81390f0a1194231802d00fe48ba003c007008a01044d74007816e298c003955514c9001e00380b714c6298452f84990a3e29842fe8649147e01140da803d14a5001e24c8a5514c2297c32480b714c6001c0058a530aee26bc06387af02624c1a063c51f0b1e1d843a795eb0b5e0d8420b840d091a065c04740b794c202dc3248a5f01fe04c406040b794c2297c2f48a65087a128cac48361018e126201ec4c1007a0b04019832910a205c49f38ed0807b13040199351007a0ca416093e7045602dc132411b927e20244a94115a702446a01ec627055e0c0c08d8587016208fc1228429097e1c5c01e863902420d6c83790d723d601f40dd8114824312fc08d8303047e189c157832b0a6a188480d8043051e0c4c7c6411586560afa075c28f008503a643b877481c717a41b280c681ab158c2ae80f1050100ee48780e9097a244401d8536810b0c1caca403b813624542fe88ff06062404042803a814f135426c84d1011d026e487890d14ba244c0c78910803f007c0b1408f803e029a041c01f02bd008e00f80228103007c0714017803e005a036c01f099501ae00f81d680d3007c1ab4067803e1a6a02ec01f0cfd003e00f800e80ab007c24f4053803e1c92028c01f0f79013e00f808280733a2461a8f0e804305842ba92270f321cf484082d0803f03ac0198021003e01a403381bb007212f42724039800e00860278055003e103409e80eb00d2019c035806d0042014401c87fb1032206c941880280a303ac09e805300a200cc3ff405381d604f4010804f00aa007c20687fb111e02040a78897009a209a028c021027a002400f8055009e03544058365005e014481d841909761fda028c01f00aa013c08a8477024100860278055003e1034449805d01d6203c09e806900ce014c028806b010200e4637818d029e0b1c26c936b053606e441a401f803e023c0c0802102ee133c0a44021803e13740a4401f80d2019c06a81bb00d20084093806900d6019c036817501aa206c3ff8803098a007c075802102de026c25e808e82eb023c0bf932e811f035440c808f082e202c2c6857501d6204c17f851f26be5002047c80f011e015402894e709ba135c270848d02ea22ba01ac0350e1d023e047918f01ab00cc075408f81d601a4033829501aa07040e2880f011e206440585a91025071602780510349035631381c101d601a40108127006603542c381c504c608dc84b8000838b0354075801f279218f429641c1860e070206ac0eb045a03541ea93c08383013c02881a5082e1fc40e0907d09aa44920e0c0eb05f6203c034806700d601b440c92eb0aea17c43d0874f2b1a1fb40a794a11035063619080808303136c0a4403b8bee00ea0bfc06700da21142c2843282ef001c273414f863e053a0bac05500a21c9a0a7c1d1107a0aea090c1cf206d045602a804f00a23acc1f88dd281d704843f180eb029e0454332833c822b019c09087e300da04549bc90bd000e211421984e2822b048425e87e281d703ac08a806700d206ec0ba8323063a0cf20bac11502421f8c022817509b219949c487e10fb61fa4a6587d282eb0484a0487e2822b1f6c3f08115008a01343eb411581d6045419e831d0f75053e09083030fc503ae075806900ce008400f817f037605d49b540eb8f7605fc07587e902421f8c02987d1029e121c3e584c70fb605dc26c913a829f1eec3e8817f00ce03ac3f4804506260154027806b0fb60a6c1478f911f1e1384263814e81d704843f180eb0fae1f84022804d0fb505fea7387ba82ef1f842c7806700da01a403581210fc61efc2f686d10a52565c3e9416d86223f020a7c40d0f9504863ed81210fd2450c3d5867525d61f0a09ec4a3029104863ed87e10fae0484026804482431f843eb858d00a6013c2d1821d2be20a24145831f10de0bcc3e3411580a6013c2d188f90f7601a4033804f00a201ac03688370349038697d922d08c6122c2fc81be805f00bc70c40b5861e0112044c0b501120384ac7826d036604f44d140e1816a02240708aa1169e063427b8c1081c3022405a812114be022405a8951016a02240c0811504da038424c4121816a048404ac09504d9048605a8927150e01ce18482a305e655740b08072816b05dc2d081c102da02d409082f30aea002c0bf814f0c22128c21e911b029256240cc80a7037e008c20b92050bce58f43d087990e9e))) (q (q (ReplayFast.packedGroup 6 0xa4233835f0b06093484683771fda103406980aa8127088403682e90bb600bc07981bb02b618ac2e9820f223101b6049802f01e6065403682210f1a026426c803f2712199a036c093032a00bc04c84d901e606ec0ad88712b96088432c806c813300bc0798093032a06ec0ad954504421e3431582e32b961914063809903f6034e88b8015002237ec7b4825f008a0bec17f8a4e818f0a5c14e84e2813300bc07995cb012655140ca93b50b120cb406381bb02b653cc87d8375091a02ac7f64093805e03cc110862b25461da404882e30f1a0a9c127908d02de00cc022825d0ed2178c2e9802f2546572c90e84df26cd00fea2d80fe805f024c01f802f01aa4d6433385351fdd024e9ac802f01aa010c146866705fe0052030c0151b5e062c72f4043931e4e94136403f900e48ac017880701aa199c01f402f844214fc2498c6326b2037c190802f0b96176c2ec86110cae0ba40218061100e48aa030d1170e2253cc0498099014610441bc80d3066a0182069c535002203ac7f74099a1f6216c0bb4093a9e613740048c3309a60de487d960308ae01860bd8182808700bc63180df0cae1284403803f82ba020a017cc630cb6035406f8221014e0c841259359092614fc07182e921f6445c02184e10e2253cca2d841106be48ac1ba803b005e3edc17f8b5b007e1ee2021cc630cb6035406f8221014e092c9ac80e305d20c84183911725be094431580d300c2023c049803b0096010c04c82071ef1010e6fe804281a7196c05380d30075038e19082e1054e4b8403e945b024e08b401d40dfaa1e1da2061c1a90075021649e80c30f5619d404240c380b6450c4a14085810a12f44a080e32bcd021602d8943127a030c49780df1282161cacb822106061ecc49c81790ba6021493a40df81be038e2f4817881bf24f402d921b1285030e061805b82f224f401d80df0cca250402d8935011224cc071893a81bf00ec49e92f9008a24ec026817880b703e449e805b1262039c06f8941097e47f40bc8a950a6a417a06fc93d01ce473c02280f9126e24cc324857501de037c49740e781f218443248665022a029c4a0893d094603a421e813105be118c49c834d01ce03d420740f9a30a1994044803a81eb14bc49740e981d205e206fc17901be03a628f893a81bf24ec4a180df02c1039e0738179008a03a42b981790a5253e2073c573128605e418f82270b461a643c887610e9e24ecab38fe32a29008617c802081bf0c3c0b240dd8252052a069c0d31871018e304806281af06cc0c640ad862202b2025c033009503563158184817f15ac06a40a3899e0482036c0a303dd018e18b82b680af015c7e340558b1218a4a9b805501120a9202ac0a72a4d012627284e90cae0cda01bc2131f8100d607681972961008e0ac8017a5520a5200ac015002e225401b80151ffe005c75680231cd2040c28280151ffe008c1c5838f1ffa401c01a806d1f7500de06b8015002e225200ac0171d5a008c734810302be3c8c06f93f5006e00547fc403782be008c80280351ffa03e401b80631e46037c00b8ead1cd2040c09f83ed08fe22440958dff0d5650b43899452802b008c0af80f9072a005407a80551f75005601b801103e207e40fa8f6d200e00547aa403782be3c8c06f80171d5a008c734813f006e012406e8dff01fa00d407c817d1ffa039c802868107e21a54a7a9155017e0ee414795ff1f1503f60af8f2301be005c75680231cd204fc01b804901fa513206ec0dd01fb039c0848ffc81cf057c79180df002e3ab40118e6902060e147fa93f502be008c227870e81bb057c79180df002e3ab40118e69027e00dc024944d0066008c69282a501f1035e00b8ead00461a9c73440238046035c07e8ffc81af20347ff838b002e3ab406e9003002e3ab401184531ffe050c22e8ff503aa12ec80288951bfe572c6db80d707e2067206ecee3001a4012011c80d0105005e00b80dd0105005e01180dd1e460544091937b026e39a408093f501ce03947fe8f8b002e3eea091c02301ba292440e40df81be04f46db402381ba0cbc06e80228213133c80140238046400a06ec0dd02124dd206ec0dd00660374734814d037603cc2b0814881bb057c06e846d1ffe03f47fe838b1cd202ec77181050e69037694c909b02be40140cb937b2006135c7718e69020a3ffc0a38dff1ffa03741f892b30d2a1a7c019812282bf134c801414981763b8a011c4cf004504f669280e701ca03647fe8f8b1bfe50b42c483c904620ab413793be81fb135c80140e1887a0382016c02d244502a6a8180a881730c8401d405b8292057c05c80fd02c604f4880805a82c726ac4c585770b22269c2fe8c090f5e1d3c2d7851f133904f607e89a90bd2057c2bb8163135214a44cb85f90b06250c97582fd25821e7a07ec03b0292057c05c817501fa01140c38b330ee619d497583af02f103f60a4815f017205d41d385770b464f2cac783230bf604f40a2836501fa05fc4d340fd8aee147c07e872d2a9104f6191958f0b4604f40bf89a702e6262a0bfc5910c3e038c4c484c30d9d05d64cd899d0bd200ec4c295350ece05d44bd417789c6139cb09907882eb563c0224163a9ae552205cd31f0bee12f405c4161a252011205cc2ed02be05240b08163074e16442bb91430f5e161c3d9871b0e3e1d3c4a98b330e7e) (ReplayFast.packedGroup 6 0x960538001004a0b04194816c804b18e40a7401d8002199a005c00b147600ec01e8a1a8017002c00e8a3902f2009489496371379009604d8a3902f20c041828014803b002c04d80a102e207f4016401b817642ac041401783d2015a001c2f30bd20a8c18486030efa49ac55d86e50dfa1e2c15c833b06724cb407281f9071e000a000c01b0cca029c00082c10a5e0c147db400b803600040538665003a0094044803300160c244c48017008a0c8cac793cb028a172c08e899b0986402a012c6650036007450d83090043008401d401d947200cc4d3401b8002029c332801b00662554160805b060a0bf47db401b8002277c000809f000254b200bc26d0312002e01989708003005c00580010036488c94c80bb022618448ef82ea8037002c16080170002029ca2d94e1006d005e005801b003a06440c984df09c20b043328089014e099c231920f002d0076005801b0002137c05391192b41006e00581b70cca0224000801b22424e0409280ce803748740054017805205ec019896680170004005801700364e040d5401b8582006c00b80a727024dbc84c90fb04ce01fc03e83770a7a00a45058a0f141a147c7f440178002002c16080a7003a095c11385a3219e499488b80170b9608fca698119008636b41b58df8803b000416080a7003a00cc022830f1f81007605386650076012c08c805f1f6d006e00582c10002029c00d94ed0185006e00080a70c520074ad085d30bb60b9419f9405011e01dc00d886a803b002c00081a90582029c036400b803a0004053800b004a009c27284a3001209b44dd8a191456273450685ed0c4610dc3db4027817e46fc2d095b4804b000400580a70c52069c012937b2b42174c2ed85e3062a05442324025803a002c00086112b3a158c17585e30946023c096848a80170b04332801d04f2025c00080a7001600cc044816b2b4e587401380770a124264034804305ae00e2005c09701964f6403b800a803b000411385a3002e49948908097014e199400e808f01e20092014c0dd1d423a9423a8e9c804b18a497d81110216055427f808902dd007688b82ed24ca17eca5280a70cca125c004936f04da147401290670f161b7445881cb003a2f345eb947515de2f1200ec01d145600cc4cc402595f217a430c878b0cea41a48d28abf06ba2bb200ec4ef037a1e2c33a86dd1162072c00e8623086e1c3200ecbf30bda51d431885712c162f8a00bc0172166474429e401787460e84047400b8076426408c40018642029c332800105b600ec160804b1f6d00060058017011e02e4190831f0cb2029c3328629003a00044df401d882e18a400e8a3500030bfc11082c100da3edc1248000803b164c147802514720bfc00e4025851e164c012804d145d00962f482ff0e39005e05c800b0cae029c08f81d280170c8432c80a70c52137ca2d922b001600a401d801702a6118ca758253004a011a014c31f0642541c16d802880171994190800b02a600fc01d400b8642199402a82c10016137c27080a70092396c7f08fd91fce3a8c081838b116d012632b866500aa0b0418f8659014e005c942806700a20124a75400b89be029c92780e1001501b6a84803a80930c841108629285a0924000833100ee03cc0478049094604e4a76806c80a3029c33286590cae015403382210c5200bc38482e9285a0a9c028808110e6105426d81bf10d5019e190862905b600bca1687010122495412394c110e2079403c850100cd01b60d2803a80c3010c7f74053862204ba01ec03302f200f451c85f12b521e6483182c8807b12f4019817904da163c01e89f11562283c8f4921f03fa278440485fb022900f61368649007900b625e8eee805700cc0424017802e00cc7e894f328b6014c015802d007e01c41068033091100fe016802b006606eca79945b00a6005c7e880fb01da00441068feb1cbe01847ef8dfb1b5e134c47a96551fda3f947e383f1071609840548527077a22740fc81f51f9a3fbc2818f4e805b00ac01981bb01f6005c90e93811db23aa47ef8feb09a63fb41588fe48057136400b8fe709b2005c0168fc100663f4400b94f328b6014c0dd80ed01f6137c26c802d0056487401f80bb08da3a8c72d8fd91b563e0c3bd86ab0d2e37d41f88261017900fe019927b1cb63f646fa8dab1fc23a8c1f89435020611dc83d8074805753ac9c08127005600de0f38036805b00cc00684d90652487c333400d806606ec07d80ed29e6516c02980171fa20034016803309be1364a79945b0cca48740198fe71cb63f646fa8dab1fc23e0c01f83f1028e0e2cb2a82251f8214f41308fe9137a26ec2998526807f01b47db402d8066003426c84df037603eca79945b00a6005ca7593811fce3b5c7518fd905623f82006c093006606ec07d84e3097a00cc7e881bb01f653cca2d853d002e3fb42718053005a00fc90e938108ba210429581cd001a3f92016c033037603eca79801701da00b48c283b2805b026407b8267005a0dd204cc37902f627fa01fc53d0066114401f83052caa44a4b10813903d20344295409389a6005c7f5406d805e043201fc4410892062c00a4029844201b417485d3005e53cc04980290b120f64126820b007d00a601780f3212a088403682e90ba6176c0dd815b0126136483e84d70bc60a9c911848f29e618ac152820f0166)) (q (ReplayFast.packedGroup 6 0x7dc2708fd904ee1a4c3588167020a396a008c08b1cbe3aa408281670d661ad435486970ef609dc23b8fdf09ba3f92003c0110342001a008c07d058200040ca819f11b60c74083800f010a0b0400e8f191cbe37ec00a82ab01b210847a786bf25be459c7b4825f002208ec0218dae801f00cc000400d803a0152005c13500d90026a518050800f0b6c31582a5005d001600e8fb08003000c0038005000200244e985f100924bac3cf86df2592072c3a68a3b296e4cb4514851715dd001600e8005000d002600380491131001e0018007007e00240138068800f160c023803b05f6001c2fc92c100d1001e00483110f5a43ac0014005807a006a000c00700720c7c0058003001e003400b80490aea00840008757000a26d2006c00b000200344db400f8016011432480330011002e00e800d00061924004800b00a617a4414963c800b00b400f4003800600cc00c89a5001e25bc0018005006e008c868828b015a0212011c0370092182402295ad0f5619d48d28991008218d2002c005004a00dc01187ab0cea0272011c00500322d4416980368033000c0078037000200ac97c800d14e6025458d4003801e008400c80390005006601480370032008a014c00f004200dc2be857913de44745114023946e28ac3028595006e0124162400f801e00ec01b800f0046151451b804d141a036c15e400f803a003c003800d00ad003e1f58023006e00a408789a500b225f48808d8d0092257c3d5800f0cea46944c84029806e007c0d7826d00662694014805e80af0134030400d801a568a002c037004601cc0024041801e07cc01b4023816e2862007c00f097641dc0ec805d06e5003e8e4800f074612ec011400fa0ee07648e4820706ba17e425d805d08c2055c020800e80ab0b047f64037806e00cc02d40538c920124004404b87d60fcc6018fd680874f3c0528ed9010e01946fd402f80ca00ba01cc00100ad00b601c800680130024029401b80920052004c00900e2006c01b4009805a0134004804300f2012c02a843700c500262d1803700021e9c004806709761532033c001005a168c3d3807900420154025884f0075018e037803a8043018c4eb830900ee27fc01089f880c727144ff80772c6e4bac4d98799005a418c8a18a0480c3035c018404d800e0004026405f8092470202bc00d2121013e00e808280930bfc17e808480630124002806d004a013c02f8001006205148e7807f008900c601d8007064600c2027c049005600ea024c005010100c60228a9f00c500160248031004a001400e961f239e1df40a2400580920014012404980920c9c4d440498062000497c803a80630124000800700620514026c039003d00c60248007008a0094236832500561df40184049804a21fc01282f3008a009410a859d218500960128951007601244ab80070646045c022404980ce03044a940418162013a012c0250109008e2fc835d019a017423040178642001a001c26d006e000c4ef40078002473400096210046197c00b808f000e01040a2896f12a2011454f89988047008c0038a188047001c0009621011e26ec51589ff0b822832003c0012c4200240478629000e197c04185cb002e06dc02080450276045c184901f202e11d423b900d1d62483c1a140078002588400480830002588404d800729c24a640f5802300ad001ea8380010022026c0479621051e001c4da89b9136e1fac20989b2803701240268068801b000400b800d01060c843088009006e18440008017001a020c004826d0bd20c8424b831f060e17ec4dd8a2b2b0e07843c489cd0dc6462a006c0170642184494c80010112516c04d922b001a3aa47f684ad08ee3f9200bc00122520b0400b908b00c2000411e801b00ad005e03080010c220b040e1929928b6005a030c2c10002018442481c30326041c12e95d5000219842ab85cb1092070c0c9825d211a5354048406180021fcc2e59261250a42cca69803322660182044c001225218440448321136a184404483211416283c0268a0c81131844044808d00023ec2044c0890002184416080331ed201140f0897a811300042e5923725be5754044930d012300cc03040898c220234044408f8002508a046c30f1369022691b8fc6804b009417e8066804b00942974081804a1a2a03fc025026501f6012965480f300945084077804a280a038c025137d01b601289a680d3009451c4067804a2552031c0251339017e012897280b700944d14055804a2872029c0251479014601289aa809700944f14049804a28ba023c02513a1010e01289f2807f0094513403d804a0c1201cc285094600048c2861129e600e422180772176488a01cd4f3276a110a01bc0251469002e005826c805b0004894401d804a0072015c025011100a618889a4804b4ce401280af00660094015802900020d02015c0a7243d00a6136800b004a00cc0574025814e14dc01280a702f209b42c7800105da0c0c01491430fba1f7c30480530236254c4c4829f08121ebc031868d059a430c0d8828b05260a4438f81df0016050402285550422154c8b4873b289a13144b8841b07ed00a601980c5065207f40b88ee4804b029c0128536804f0c4435040258002023401280330c72029c01387b312a1009e31c80a70f660094019863b0c720bb401591430f5a0c4435092c11299) (ReplayFast.packedGroup 4 0x78031000200cc00b8003016a001c0044003800a003400080170066001c160862b04ae05a400e8dfb06d636bc001800b27fe0abc14c92d68017095c019833308da00440db81271cbe02ec754877b0d561a5ca458fdf01463faa001c007000a000c00e82c1000200cc12b8dfb06d636bc11092a305d608a411f82490ba60acc13f820128f601ea002c00d0002005c00380330582002c01a8005016a03240094009858200247e3400b800200cc00382c10016005405a801d1f8d00560068001002e001c01982c12b8a004e199801d0023020c25384a900d6070a005c00d0002005c0198007058208840c982eb000a02d406483332556137c2698fea801307dc7e04005800a001e000800727020b0400682cb00660024005819502a6049c080801d1db237ec754808b02ce1acc35a86a90d2e09dc7ef84dd1fca11dc03a400b8012001c9c081a526de013a004c007058206840cd801d27023b647548f19010652ac22984571b5e0a0ca134007860e003c0428001002e0c7408380070336000c00e80090b26002c2f681db092e020a003c001001e003400b800705820b2c00881a50032005400682c1003a020c78c804b0d92004a00cc01705820062008c199002a004400ccdfb03ee37d200aced903ee3b5a008c08b0022))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29308 : (runProg 6 (evenMask 217) (s29308,get4 s29308 0) p29308).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z192 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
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
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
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
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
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
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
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
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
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
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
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
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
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
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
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
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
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
  have Z3950 := (m.poolC true [49] [1, 2] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3974 := (m.poolC true [13, 14] [1] 1 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4014 := (m.poolC true [13, 42] [1] 1 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4029 := (m.poolC true [13, 50] [1] 0 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4037 := (m.poolC true [13, 59] [1] 0 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4053 := (m.poolC true [14, 22] [1] 0 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4074 := (m.poolC true [14, 37] [1] 1 0 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4078 := (m.poolC true [14, 38] [1] 1 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4101 := (m.poolC true [14, 50] [1] 0 0 (by decide))
  have Z4102 := (m.poolC true [14, 50] [1] 1 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4233 := (m.poolC true [22, 50] [1] 0 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4297 := (m.poolC true [25, 55] [1] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4301 := (m.poolC true [25, 59] [1] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4401 := (m.poolC true [28, 50] [1] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [2] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4409 := (m.poolC true [28, 59] [1] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4501 := (m.poolC true [37, 59] [1] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4503 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4529 := (m.poolC true [38, 49] [1] 0 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4533 := (m.poolC true [38, 50] [1] 0 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4601 := (m.poolC true [42, 50] [1] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [2] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4605 := (m.poolC true [42, 55] [1] 0 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 55] [2] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4617 := (m.poolC true [42, 62] [1] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4637 := (m.poolC true [44, 59] [1] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [2] 0 0 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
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
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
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
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [22, 37, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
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
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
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
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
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
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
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
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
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
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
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
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6519 := (m.poolC false [27, 45] [60] 0 0 (by decide))
  have Z6521 := (m.poolC false [27, 46] [48] 0 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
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
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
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
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h27 h28 h32 h46 h64 h78 h86 h90 h91 h96 h106 h109 h111 h112 h115 h120 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u22 := (R u86 Z1076 86)
  have u42 := (R u106 Z2136 106)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s29308 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4090 u15 15) u109 109),(R Z7764 u46 46),(R u1 Z4 1)⟩,⟨(R u68 Z1006 68),(R (R Z5009 u15 15) u124 124),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z2009,(R Z5856 u115 115),Z2009,Z2009⟩,⟨(R u57 Z3002 57),Z7001,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u68 Z173 68),Z4510,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1177,Z5283,Z1177,Z1177⟩,⟨Z2210,Z6206,Z2210,Z2210⟩,⟨Z3353,(R Z7170 u111 111),Z3353,Z3353⟩⟩,⟨⟨Z387,(R (R Z4737 u15 15) u78 78),Z387,Z387⟩,⟨Z1519,(R Z5417 u90 90),Z1519,Z1519⟩,⟨Z2601,(R Z6506 u28 28),Z2601,Z2601⟩,⟨Z3619,Z7424,Z3619,Z3619⟩⟩,⟨⟨Z658,(R Z4874 u78 78),Z658,Z658⟩,⟨(R u4 Z1825 4),(R Z5705 u124 124),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2785 117),(R Z6768 u28 28),(R u117 Z2785 117),(R u117 Z2785 117)⟩,⟨Z3839,(R Z7638 u28 28),Z3839,Z3839⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4198,(R Z7796 u64 64),(R u65 Z25 65)⟩,⟨(R u117 (R u86 Z1058 86) 117),(R (R Z5042 u15 15) u115 115),(R u117 (R u86 Z1058 86) 117),(R u117 (R u86 Z1058 86) 117)⟩,⟨(R Z2052 u48 48),Z5954,(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7036 u64 64),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z225,Z4600,Z225,Z225⟩,⟨(R u57 Z1242 57),(R Z5308 u120 120),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R Z2268 u42 42) u48 48),(R Z6278 u46 46),(R (R Z2268 u42 42) u48 48),(R (R Z2268 u42 42) u48 48)⟩,⟨Z3417,(R Z7243 u28 28),Z3417,Z3417⟩⟩,⟨⟨Z461,(R (R Z4776 u78 78) u109 109),Z461,Z461⟩,⟨Z1595,Z5541,Z1595,Z1595⟩,⟨Z2672,(R Z6565 u64 64),Z2672,Z2672⟩,⟨Z3686,Z7451,Z3686,Z3686⟩⟩,⟨⟨Z745,(R (R (R Z4898 u78 78) u120 120) u124 124),Z745,Z745⟩,⟨(R u68 Z1863 68),(R Z5739 u120 120),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2846 117),(R Z6828 u64 64),(R u117 Z2846 117),(R u117 Z2846 117)⟩,⟨Z3877,(R Z7675 u111 111),Z3877,Z3877⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z4278 u90 90),(R (R Z7827 u46 46) u111 111),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u86 Z1117 86),(R Z5196 u90 90),(R u86 Z1117 86),(R u86 Z1117 86)⟩,⟨(R u121 (R u106 Z2119 106) 121),Z6022,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨Z3206,Z7080,Z3206,Z3206⟩⟩,⟨⟨Z315,(R (R Z4637 u109 109) u124 124),Z315,Z315⟩,⟨(R (R (R (R Z1442 u90 90) u91 91) u96 96) u124 124),(R (R Z5360 u90 90) u124 124),(R (R (R (R Z1442 u90 90) u91 91) u96 96) u124 124),(R (R (R (R Z1442 u90 90) u91 91) u96 96) u124 124)⟩,⟨(R u106 Z2391 106),Z6342,(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨Z3471,(R Z7303 u46 46),Z3471,Z3471⟩⟩,⟨⟨(R u4 Z551 4),(R (R Z4797 u78 78) u90 90),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1659,Z5575,Z1659,Z1659⟩,⟨(R u53 Z2721 53),(R Z6658 u46 46),(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3737,(R (R Z7487 u64 64) u111 111),Z3737,Z3737⟩⟩,⟨⟨(R u65 Z840 65),(R Z4936 u15 15),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1947,(R Z5795 u109 109),Z1947,Z1947⟩,⟨(R u57 Z2922 57),Z6861,(R u57 Z2922 57),(R u57 Z2922 57)⟩,⟨(R (R Z3986 u78 78) u90 90),(R (R Z7701 u28 28) u46 46),(R (R Z3986 u78 78) u90 90),(R (R Z3986 u78 78) u90 90)⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),(R Z4406 u120 120),(R (R Z7852 u64 64) u111 111),(R u4 Z156 4)⟩,⟨Z1137,(R Z5232 u124 124),Z1137,Z1137⟩,⟨(R u106 Z2183 106),Z6110,(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨(R Z3261 u111 111),Z7128,(R Z3261 u111 111),(R Z3261 u111 111)⟩⟩,⟨⟨(R u4 Z346 4),(R (R Z4694 u115 115) u120 120),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1485,(R (R (R Z5392 u90 90) u109 109) u115 115),Z1485,Z1485⟩,⟨(R u112 Z2500 112),Z6430,(R u112 Z2500 112),(R u112 Z2500 112)⟩,⟨Z3570,Z7360,Z3570,Z3570⟩⟩,⟨⟨Z609,(R (R Z4846 u78 78) u124 124),Z609,Z609⟩,⟨Z1765,(R Z5677 u124 124),Z1765,Z1765⟩,⟨(R u117 Z2744 117),Z6722,(R u117 Z2744 117),(R u117 Z2744 117)⟩,⟨Z3789,(R Z7579 u28 28),Z3789,Z3789⟩⟩,⟨⟨(R u27 Z935 27),(R (R Z4976 u15 15) u124 124),(R u27 Z935 27),(R u27 Z935 27)⟩,⟨Z1972,(R (R Z5823 u109 109) u115 115),Z1972,Z1972⟩,⟨(R u121 Z2943 121),Z6964,(R u121 Z2943 121),(R u121 Z2943 121)⟩,⟨(R (R Z4040 u78 78) u124 124),(R (R Z7723 u28 28) u46 46),(R (R Z4040 u78 78) u124 124),(R (R Z4040 u78 78) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4102 u15 15) u115 115),(R Z7773 u111 111),(R u1 Z8 1)⟩,⟨(R u68 Z1013 68),(R Z5023 u15 15),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z2022,(R Z5860 u124 124),Z2022,Z2022⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7010,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R u1 Z180 1),Z4529,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1181,(R (R Z5289 u109 109) u124 124),Z1181,Z1181⟩,⟨Z2225,(R Z6222 u111 111),Z2225,Z2225⟩,⟨Z3373,(R Z7191 u28 28),Z3373,Z3373⟩⟩,⟨⟨(R u65 Z415 65),(R (R (R Z4743 u15 15) u78 78) u109 109),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u32 (R u27 Z1554 27) 32),(R Z5527 u115 115),(R u32 (R u27 Z1554 27) 32),(R u32 (R u27 Z1554 27) 32)⟩,⟨Z2609,(R (R Z6518 u28 28) u46 46),Z2609,Z2609⟩,⟨Z3639,Z7432,Z3639,Z3639⟩⟩,⟨⟨Z666,(R (R (R Z4880 u78 78) u109 109) u124 124),Z666,Z666⟩,⟨(R u4 Z1834 4),Z5719,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 (R u86 Z2789 86) 117),Z6781,(R u117 (R u86 Z2789 86) 117),(R u117 (R u86 Z2789 86) 117)⟩,⟨Z3858,(R Z7648 u46 46),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4218,(R Z7802 u64 64),(R u65 Z30 65)⟩,⟨(R u117 Z1067 117),(R Z5046 u15 15),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u112 Z2058 112),Z5970,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7057 u28 28),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R Z251 u22 22),(R Z4605 u120 120),(R Z251 u22 22),(R Z251 u22 22)⟩,⟨(R (R Z1282 u90 90) u91 91),(R Z5329 u90 90),(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨(R u112 Z2275 112),Z6294,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3425,(R (R Z7247 u28 28) u64 64),Z3425,Z3425⟩⟩,⟨⟨Z493,(R (R Z4781 u78 78) u124 124),Z493,Z493⟩,⟨(R (R Z1602 u91 91) u96 96),(R Z5555 u120 120),(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,⟨Z2677,(R Z6586 u46 46),Z2677,Z2677⟩,⟨Z3692,Z7462,Z3692,Z3692⟩⟩,⟨⟨(R Z755 u111 111),(R (R Z4902 u78 78) u124 124),(R Z755 u111 111),(R Z755 u111 111)⟩,⟨(R u53 Z1879 53),(R (R Z5744 u115 115) u124 124),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2871,(R Z6834 u28 28),Z2871,Z2871⟩,⟨Z3881,(R Z7683 u46 46),Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R (R Z4297 u90 90) u120 120),Z7835,(R u4 (R u1 Z90 1) 4)⟩,⟨(R u86 Z1122 86),(R (R Z5203 u90 90) u115 115),(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨(R u106 Z2166 106),Z6038,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨Z3211,Z7093,Z3211,Z3211⟩⟩,⟨⟨Z327,(R Z4646 u109 109),Z327,Z327⟩,⟨(R (R (R Z1446 u90 90) u96 96) u124 124),(R (R Z5368 u90 90) u115 115),(R (R (R Z1446 u90 90) u96 96) u124 124),(R (R (R Z1446 u90 90) u96 96) u124 124)⟩,⟨Z2418,Z6366,Z2418,Z2418⟩,⟨Z3489,(R Z7339 u46 46),Z3489,Z3489⟩⟩,⟨⟨(R u4 Z564 4),(R Z4817 u78 78),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u65 Z1698 65),(R Z5579 u115 115),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u53 Z2726 53),(R Z6674 u46 46),(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3753,(R Z7516 u28 28),Z3753,Z3753⟩⟩,⟨⟨Z859,(R (R (R Z4944 u15 15) u90 90) u109 109),Z859,Z859⟩,⟨Z1954,Z5805,Z1954,Z1954⟩,⟨(R u57 Z2929 57),(R (R Z6880 u46 46) u64 64),(R u57 Z2929 57),(R u57 Z2929 57)⟩,⟨(R Z4002 u78 78),(R Z7706 u28 28),(R Z4002 u78 78),(R Z4002 u78 78)⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z4414,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1151,(R Z5253 u115 115),Z1151,Z1151⟩,⟨(R u106 Z2187 106),Z6142,(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨Z3317,(R Z7136 u64 64),Z3317,Z3317⟩⟩,⟨⟨(R u4 Z353 4),(R Z4705 u115 115),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1498,(R (R Z5396 u90 90) u109 109),Z1498,Z1498⟩,⟨(R u112 (R Z2504 u111 111) 112),(R Z6446 u64 64),(R u112 (R Z2504 u111 111) 112),(R u112 (R Z2504 u111 111) 112)⟩,⟨Z3577,(R Z7387 u64 64),Z3577,Z3577⟩⟩,⟨⟨(R Z621 u15 15),(R (R Z4851 u78 78) u109 109),(R Z621 u15 15),(R Z621 u15 15)⟩,⟨Z1788,(R (R Z5684 u109 109) u124 124),Z1788,Z1788⟩,⟨(R u117 Z2749 117),Z6732,(R u117 Z2749 117),(R u117 Z2749 117)⟩,⟨Z3803,(R (R Z7587 u28 28) u64 64),Z3803,Z3803⟩⟩,⟨⟨(R (R Z968 u91 91) u115 115),(R Z4993 u15 15),(R (R Z968 u91 91) u115 115),(R (R Z968 u91 91) u115 115)⟩,⟨Z1976,(R (R (R Z5828 u109 109) u115 115) u120 120),Z1976,Z1976⟩,⟨(R u57 Z2947 57),Z6976,(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨(R Z4048 u78 78),(R (R Z7728 u28 28) u46 46),(R Z4048 u78 78),(R Z4048 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4110 u15 15) u124 124),Z7785,(R u1 Z14 1)⟩,⟨Z1023,(R Z5027 u15 15),Z1023,Z1023⟩,⟨(R Z2027 u111 111),(R (R Z5864 u115 115) u120 120),(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨(R u121 Z3037 121),(R Z7021 u64 64),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u65 Z206 65),(R Z4538 u120 120),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u32 Z1200 32),(R Z5299 u120 120),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2239,Z6238,Z2239,Z2239⟩,⟨Z3382,Z7219,Z3382,Z3382⟩⟩,⟨⟨(R u65 Z424 65),(R (R (R Z4748 u15 15) u78 78) u124 124),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u32 (R u27 Z1560 27) 32),Z5531,(R u32 (R u27 Z1560 27) 32),(R u32 (R u27 Z1560 27) 32)⟩,⟨Z2634,(R (R Z6529 u28 28) u64 64),Z2634,Z2634⟩,⟨Z3645,(R Z7438 u28 28),Z3645,Z3645⟩⟩,⟨⟨Z732,(R (R Z4890 u78 78) u120 120),Z732,Z732⟩,⟨(R u68 Z1848 68),Z5723,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2809 53),Z6787,(R u53 Z2809 53),(R u53 Z2809 53)⟩,⟨Z3862,(R Z7659 u64 64),Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4234 u115 115),Z7810,(R u65 Z34 65)⟩,⟨(R u86 Z1105 86),(R (R Z5050 u15 15) u115 115),(R u86 Z1105 86),(R u86 Z1105 86)⟩,⟨(R u112 Z2071 112),(R Z5986 u28 28),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R Z3180 u64 64),(R Z7067 u64 64),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u86 Z270 86),(R Z4610 u124 124),(R u86 Z270 86),(R u86 Z270 86)⟩,⟨Z1313,(R (R Z5335 u90 90) u115 115),Z1313,Z1313⟩,⟨(R Z2316 u46 46),Z6309,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3443,(R Z7264 u64 64),Z3443,Z3443⟩⟩,⟨⟨Z532,(R (R Z4787 u78 78) u90 90),Z532,Z532⟩,⟨(R u32 Z1609 32),(R Z5560 u109 109),(R u32 Z1609 32),(R u32 Z1609 32)⟩,⟨Z2683,Z6622,Z2683,Z2683⟩,⟨Z3722,Z7472,Z3722,Z3722⟩⟩,⟨⟨(R u32 Z770 32),(R Z4925 u15 15),(R u32 Z770 32),(R u32 Z770 32)⟩,⟨(R u117 Z1907 117),(R Z5749 u120 120),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R Z2881 u64 64),Z6839,(R Z2881 u64 64),(R Z2881 u64 64)⟩,⟨Z3885,(R Z7688 u28 28),Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z4306 u90 90),(R Z7840 u111 111),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u86 Z1126 86),(R Z5207 u90 90),(R u86 Z1126 86),(R u86 Z1126 86)⟩,⟨(R u106 Z2174 106),(R Z6058 u28 28),(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨(R Z3235 u64 64),(R Z7117 u64 64),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z332,(R Z4676 u115 115),Z332,Z332⟩,⟨Z1470,(R Z5372 u90 90),Z1470,Z1470⟩,⟨(R u112 Z2492 112),(R Z6390 u111 111),(R u112 Z2492 112),(R u112 Z2492 112)⟩,⟨Z3500,(R Z7344 u28 28),Z3500,Z3500⟩⟩,⟨⟨(R u68 Z581 68),(R (R Z4822 u78 78) u120 120),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R Z1736 u42 42),(R Z5583 u120 120),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u53 Z2732 53),(R (R Z6690 u46 46) u111 111),(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3763,Z7524,Z3763,Z3763⟩⟩,⟨⟨(R Z885 u22 22),(R (R Z4950 u15 15) u90 90),(R Z885 u22 22),(R Z885 u22 22)⟩,⟨Z1962,(R Z5809 u115 115),Z1962,Z1962⟩,⟨(R u121 Z2933 121),Z6899,(R u121 Z2933 121),(R u121 Z2933 121)⟩,⟨(R (R Z4020 u78 78) u109 109),(R Z7713 u28 28),(R (R Z4020 u78 78) u109 109),(R (R Z4020 u78 78) u109 109)⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z4490,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1160,(R Z5263 u115 115),Z1160,Z1160⟩,⟨Z2191,(R Z6158 u111 111),Z2191,Z2191⟩,⟨Z3325,Z7150,Z3325,Z3325⟩⟩,⟨⟨(R u68 Z367 68),(R Z4722 u124 124),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u32 Z1503 32),(R (R (R Z5408 u90 90) u115 115) u120 120),(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6470,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3593,(R Z7397 u64 64),Z3593,Z3593⟩⟩,⟨⟨(R (R Z648 u78 78) u109 109),(R (R Z4856 u78 78) u124 124),(R (R Z648 u78 78) u109 109),(R (R Z648 u78 78) u109 109)⟩,⟨Z1802,(R Z5695 u124 124),Z1802,Z1802⟩,⟨Z2753,Z6738,Z2753,Z2753⟩,⟨Z3826,(R Z7604 u64 64),Z3826,Z3826⟩⟩,⟨⟨(R u4 Z976 4),(R (R Z4999 u15 15) u124 124),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1986,(R (R (R Z5832 u109 109) u120 120) u124 124),Z1986,Z1986⟩,⟨(R u57 Z2953 57),(R Z6985 u28 28),(R u57 Z2953 57),(R u57 Z2953 57)⟩,⟨(R (R Z4060 u15 15) u90 90),(R Z7737 u46 46),(R (R Z4060 u15 15) u90 90),(R (R Z4060 u15 15) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4116 u15 15),(R (R Z7791 u46 46) u111 111),(R u65 Z21 65)⟩,⟨(R u53 Z1041 53),(R (R (R Z5032 u15 15) u109 109) u120 120),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z2033,(R (R Z5869 u120 120) u124 124),Z2033,Z2033⟩,⟨(R (R Z3075 u28 28) u64 64),(R (R Z7031 u46 46) u111 111),(R (R Z3075 u28 28) u64 64),(R (R Z3075 u28 28) u64 64)⟩⟩,⟨⟨(R u65 Z213 65),Z4546,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u86 Z1211 86),(R (R Z5303 u115 115) u120 120),(R u86 Z1211 86),(R u86 Z1211 86)⟩,⟨Z2252,Z6258,Z2252,Z2252⟩,⟨Z3390,(R Z7237 u64 64),Z3390,Z3390⟩⟩,⟨⟨(R u65 Z431 65),(R Z4770 u78 78),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1568,(R Z5537 u115 115),Z1568,Z1568⟩,⟨Z2667,(R Z6553 u46 46),Z2667,Z2667⟩,⟨Z3671,(R (R Z7443 u28 28) u64 64),Z3671,Z3671⟩⟩,⟨⟨Z737,(R (R (R Z4894 u78 78) u115 115) u120 120),Z737,Z737⟩,⟨(R u68 Z1857 68),(R (R Z5729 u109 109) u124 124),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2819 53),(R Z6795 u28 28),(R u53 Z2819 53),(R u53 Z2819 53)⟩,⟨Z3873,(R Z7666 u64 64),Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z4245,(R Z7819 u46 46),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u86 Z1113 86),(R (R Z5054 u15 15) u124 124),(R u86 Z1113 86),(R u86 Z1113 86)⟩,⟨(R u57 Z2100 57),Z6006,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3197,Z7073,Z3197,Z3197⟩⟩,⟨⟨(R Z302 u15 15),Z4619,(R Z302 u15 15),(R Z302 u15 15)⟩,⟨(R (R u27 Z1364 27) u28 28),(R Z5339 u90 90),(R (R u27 Z1364 27) u28 28),(R (R u27 Z1364 27) u28 28)⟩,⟨Z2321,Z6326,Z2321,Z2321⟩,⟨Z3455,(R (R Z7289 u46 46) u64 64),Z3455,Z3455⟩⟩,⟨⟨(R Z544 u91 91),(R (R Z4793 u78 78) u90 90),(R Z544 u91 91),(R Z544 u91 91)⟩,⟨(R (R u32 (R Z1628 u28 28) 32) u64 64),(R Z5564 u109 109),(R (R u32 (R Z1628 u28 28) 32) u64 64),(R (R u32 (R Z1628 u28 28) 32) u64 64)⟩,⟨(R (R Z2715 u115 115) u120 120),(R Z6642 u111 111),(R (R Z2715 u115 115) u120 120),(R (R Z2715 u115 115) u120 120)⟩,⟨Z3729,(R Z7478 u64 64),Z3729,Z3729⟩⟩,⟨⟨(R u112 Z793 112),(R (R Z4932 u15 15) u115 115),(R u112 Z793 112),(R u112 Z793 112)⟩,⟨Z1924,(R (R Z5791 u109 109) u115 115),Z1924,Z1924⟩,⟨(R u57 Z2917 57),Z6850,(R u57 Z2917 57),(R u57 Z2917 57)⟩,⟨(R (R Z3974 u15 15) u78 78),(R Z7695 u28 28),(R (R Z3974 u15 15) u78 78),(R (R Z3974 u15 15) u78 78)⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z4398,(R (R Z7847 u64 64) u111 111),(R u4 Z152 4)⟩,⟨Z1130,(R Z5227 u109 109),Z1130,Z1130⟩,⟨(R u106 Z2178 106),(R Z6086 u46 46),(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨Z3246,(R Z7123 u28 28),Z3246,Z3246⟩⟩,⟨⟨(R u4 Z339 4),Z4686,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1474,(R (R Z5387 u90 90) u124 124),Z1474,Z1474⟩,⟨(R u112 Z2496 112),Z6410,(R u112 Z2496 112),(R u112 Z2496 112)⟩,⟨Z3548,(R (R Z7352 u28 28) u64 64),Z3548,Z3548⟩⟩,⟨⟨(R u68 Z589 68),(R Z4840 u78 78),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u106 Z1749 106),(R Z5658 u115 115),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u117 Z2738 117),(R (R Z6706 u64 64) u111 111),(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3780,(R (R Z7565 u64 64) u111 111),Z3780,Z3780⟩⟩,⟨⟨(R u86 Z897 86),(R Z4970 u15 15),(R u86 Z897 86),(R u86 Z897 86)⟩,⟨Z1968,(R Z5813 u120 120),Z1968,Z1968⟩,⟨(R u121 Z2937 121),Z6934,(R u121 Z2937 121),(R u121 Z2937 121)⟩,⟨(R (R Z4034 u78 78) u120 120),(R (R Z7719 u28 28) u46 46),(R (R Z4034 u78 78) u120 120),(R (R Z4034 u78 78) u120 120)⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z4501 u124 124),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1165,(R Z5277 u109 109),Z1165,Z1165⟩,⟨Z2197,Z6174,Z2197,Z2197⟩,⟨Z3339,(R Z7162 u64 64),Z3339,Z3339⟩⟩,⟨⟨(R u68 Z377 68),Z4730,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1510,(R (R Z5413 u90 90) u120 120),Z1510,Z1510⟩,⟨Z2576,(R Z6490 u64 64),Z2576,Z2576⟩,⟨Z3613,Z7411,Z3613,Z3613⟩⟩,⟨⟨Z653,(R Z4870 u78 78),Z653,Z653⟩,⟨(R Z1816 u115 115),(R Z5700 u115 115),(R Z1816 u115 115),(R Z1816 u115 115)⟩,⟨(R u53 Z2758 53),Z6746,(R u53 Z2758 53),(R u53 Z2758 53)⟩,⟨Z3830,(R Z7633 u28 28),Z3830,Z3830⟩⟩,⟨⟨(R u4 Z989 4),(R (R Z5004 u15 15) u109 109),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z2002,(R (R Z5836 u109 109) u124 124),Z2002,Z2002⟩,⟨(R u121 (R u106 Z2980 106) 121),(R Z6990 u28 28),(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩,⟨(R Z4078 u15 15),(R Z7753 u64 64),(R Z4078 u15 15),(R Z4078 u15 15)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4092 u15 15) u109 109),(R (R Z7765 u46 46) u64 64),(R u1 Z5 1)⟩,⟨(R u68 Z1008 68),(R Z5010 u15 15),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z2010,(R (R Z5857 u120 120) u124 124),Z2010,Z2010⟩,⟨(R u57 (R u27 Z3003 27) 57),(R Z7005 u46 46),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R u68 Z174 68),Z4518,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1178,Z5284,Z1178,Z1178⟩,⟨Z2212,Z6210,Z2212,Z2212⟩,⟨Z3355,(R (R Z7171 u64 64) u111 111),Z3355,Z3355⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4739 u15 15) u78 78),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u86 Z1535 86),Z5521,(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨Z2602,(R Z6510 u28 28),Z2602,Z2602⟩,⟨Z3620,Z7426,Z3620,Z3620⟩⟩,⟨⟨Z660,(R Z4875 u78 78),Z660,Z660⟩,⟨(R u4 Z1828 4),(R Z5706 u124 124),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 (R u86 Z2786 86) 117),Z6769,(R u117 (R u86 Z2786 86) 117),(R u117 (R u86 Z2786 86) 117)⟩,⟨Z3840,(R (R Z7639 u28 28) u46 46),Z3840,Z3840⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4206,Z7797,(R u65 Z26 65)⟩,⟨(R u117 (R u86 Z1059 86) 117),(R (R Z5043 u15 15) u120 120),(R u117 (R u86 Z1059 86) 117),(R u117 (R u86 Z1059 86) 117)⟩,⟨Z2053,Z5958,Z2053,Z2053⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7042 u28 28),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z228,(R Z4601 u115 115),Z228,Z228⟩,⟨(R u57 (R u27 Z1248 27) 57),(R Z5310 u124 124),(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩,⟨(R u112 (R u106 Z2269 106) 112),(R Z6282 u111 111),(R u112 (R u106 Z2269 106) 112),(R u112 (R u106 Z2269 106) 112)⟩,⟨Z3420,(R (R Z7244 u28 28) u46 46),Z3420,Z3420⟩⟩,⟨⟨(R Z462 u42 42),(R Z4778 u78 78),(R Z462 u42 42),(R Z462 u42 42)⟩,⟨Z1599,(R Z5551 u109 109),Z1599,Z1599⟩,⟨Z2673,(R Z6566 u64 64),Z2673,Z2673⟩,⟨Z3689,(R Z7452 u64 64),Z3689,Z3689⟩⟩,⟨⟨Z748,(R (R Z4899 u78 78) u120 120),Z748,Z748⟩,⟨(R u68 Z1864 68),(R Z5740 u124 124),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2847 117),(R Z6829 u28 28),(R u117 Z2847 117),(R u117 Z2847 117)⟩,⟨Z3878,Z7676,Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z4290 u90 90),(R (R Z7829 u46 46) u64 64),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u86 Z1118 86),(R Z5197 u90 90),(R u86 Z1118 86),(R u86 Z1118 86)⟩,⟨(R u121 Z2123 121),(R Z6026 u64 64),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3207,(R Z7081 u64 64),Z3207,Z3207⟩⟩,⟨⟨Z316,(R (R Z4638 u109 109) u124 124),Z316,Z316⟩,⟨(R (R (R (R Z1443 u90 90) u91 91) u96 96) u124 124),(R Z5361 u90 90),(R (R (R (R Z1443 u90 90) u91 91) u96 96) u124 124),(R (R (R (R Z1443 u90 90) u91 91) u96 96) u124 124)⟩,⟨Z2412,(R Z6346 u64 64),Z2412,Z2412⟩,⟨Z3472,Z7305,Z3472,Z3472⟩⟩,⟨⟨(R u4 Z555 4),(R (R Z4798 u78 78) u90 90),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u1 Z1663 1),Z5576,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u53 Z2722 53),(R Z6662 u111 111),(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3738,(R Z7488 u64 64),Z3738,Z3738⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4940 u15 15) u90 90),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1948 u46 46),(R Z5802 u115 115),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u57 Z2926 57),Z6872,(R u57 Z2926 57),(R u57 Z2926 57)⟩,⟨(R (R Z3988 u78 78) u90 90),(R (R Z7702 u28 28) u111 111),(R (R Z3988 u78 78) u90 90),(R (R Z3988 u78 78) u90 90)⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),(R Z4407 u120 120),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1143,Z5233,Z1143,Z1143⟩,⟨(R u106 Z2184 106),Z6118,(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨(R Z3263 u111 111),Z7131,(R Z3263 u111 111),(R Z3263 u111 111)⟩⟩,⟨⟨(R u4 Z347 4),(R (R Z4697 u115 115) u124 124),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1495,(R (R (R Z5393 u90 90) u109 109) u120 120),Z1495,Z1495⟩,⟨(R u112 (R Z2501 u111 111) 112),(R Z6434 u46 46),(R u112 (R Z2501 u111 111) 112),(R u112 (R Z2501 u111 111) 112)⟩,⟨Z3572,(R Z7361 u64 64),Z3572,Z3572⟩⟩,⟨⟨Z618,(R Z4847 u78 78),Z618,Z618⟩,⟨Z1776,Z5679,Z1776,Z1776⟩,⟨(R u117 Z2745 117),Z6724,(R u117 Z2745 117),(R u117 Z2745 117)⟩,⟨Z3791,(R Z7582 u28 28),Z3791,Z3791⟩⟩,⟨⟨Z940,(R Z4977 u15 15),Z940,Z940⟩,⟨Z1973,(R (R Z5824 u109 109) u120 120),Z1973,Z1973⟩,⟨(R u121 Z2944 121),Z6966,(R u121 Z2944 121),(R u121 Z2944 121)⟩,⟨(R Z4044 u78 78),(R (R Z7724 u28 28) u111 111),(R Z4044 u78 78),(R Z4044 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R Z4104 u15 15) u115 115),(R Z7779 u111 111),(R u1 Z11 1)⟩,⟨(R u68 Z1015 68),(R (R Z5024 u15 15) u115 115),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R Z2024 u111 111),(R Z5861 u124 124),(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨(R u57 Z3013 57),(R Z7013 u111 111),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u1 Z186 1),Z4530,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1182,(R Z5290 u109 109),Z1182,Z1182⟩,⟨(R Z2236 u111 111),Z6226,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨Z3375,Z7196,Z3375,Z3375⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4745 u15 15) u78 78),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u32 Z1555 32),(R Z5528 u120 120),(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨Z2610,(R (R Z6519 u28 28) u46 46),Z2610,Z2610⟩,⟨Z3641,(R Z7433 u64 64),Z3641,Z3641⟩⟩,⟨⟨Z669,(R (R Z4881 u78 78) u109 109),Z669,Z669⟩,⟨(R u4 Z1836 4),(R Z5720 u115 115),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2806,(R Z6782 u28 28),Z2806,Z2806⟩,⟨Z3859,(R Z7651 u64 64),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4222 u109 109),Z7803,(R u65 Z31 65)⟩,⟨(R u117 Z1069 117),(R (R (R Z5047 u15 15) u115 115) u120 120),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u112 Z2061 112),Z5974,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7058,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R Z254 u22 22),(R Z4606 u120 120),(R Z254 u22 22),(R Z254 u22 22)⟩,⟨Z1305,(R Z5331 u90 90),Z1305,Z1305⟩,⟨(R u112 (R u106 Z2279 106) 112),Z6298,(R u112 (R u106 Z2279 106) 112),(R u112 (R u106 Z2279 106) 112)⟩,⟨Z3427,Z7255,Z3427,Z3427⟩⟩,⟨⟨(R Z515 u15 15),(R Z4782 u78 78),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R Z1603 u96 96),(R Z5556 u124 124),(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨Z2678,Z6602,Z2678,Z2678⟩,⟨Z3696,Z7466,Z3696,Z3696⟩⟩,⟨⟨(R Z756 u111 111),(R Z4903 u78 78),(R Z756 u111 111),(R Z756 u111 111)⟩,⟨(R u53 Z1885 53),(R Z5745 u115 115),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2875,(R (R Z6835 u28 28) u46 46),Z2875,Z2875⟩,⟨Z3882,(R (R Z7684 u46 46) u64 64),Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R (R Z4298 u90 90) u120 120),(R (R Z7837 u46 46) u111 111),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u86 Z1123 86),(R (R Z5204 u90 90) u120 120),(R u86 Z1123 86),(R u86 Z1123 86)⟩,⟨(R u106 Z2167 106),Z6042,(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R Z3232 u64 64),(R Z7107 u28 28),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z328,(R Z4647 u109 109),Z328,Z328⟩,⟨Z1447,(R (R Z5369 u90 90) u120 120),Z1447,Z1447⟩,⟨(R (R Z2425 u15 15) u48 48),Z6374,(R (R Z2425 u15 15) u48 48),(R (R Z2425 u15 15) u48 48)⟩,⟨Z3493,Z7341,Z3493,Z3493⟩⟩,⟨⟨(R u68 Z574 68),(R (R Z4818 u78 78) u109 109),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u65 Z1700 65),(R Z5580 u115 115),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u53 Z2728 53),(R Z6678 u111 111),(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3754,(R (R Z7518 u28 28) u46 46),Z3754,Z3754⟩⟩,⟨⟨Z864,(R (R (R Z4947 u15 15) u90 90) u115 115),Z864,Z864⟩,⟨Z1957,Z5806,Z1957,Z1957⟩,⟨(R u121 Z2930 121),(R (R Z6882 u64 64) u111 111),(R u121 Z2930 121),(R u121 Z2930 121)⟩,⟨(R Z4008 u78 78),(R Z7710 u28 28),(R Z4008 u78 78),(R Z4008 u78 78)⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z4478,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1153,(R Z5255 u124 124),Z1153,Z1153⟩,⟨(R u106 Z2188 106),Z6146,(R u106 Z2188 106),(R u106 Z2188 106)⟩,⟨Z3319,Z7139,Z3319,Z3319⟩⟩,⟨⟨(R u68 Z361 68),(R Z4714 u120 120),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1499,(R (R Z5403 u90 90) u115 115),Z1499,Z1499⟩,⟨(R u112 (R Z2505 u111 111) 112),(R Z6450 u28 28),(R u112 (R Z2505 u111 111) 112),(R u112 (R Z2505 u111 111) 112)⟩,⟨Z3579,(R (R Z7392 u46 46) u111 111),Z3579,Z3579⟩⟩,⟨⟨Z637,(R Z4853 u78 78),Z637,Z637⟩,⟨Z1789,(R Z5686 u109 109),Z1789,Z1789⟩,⟨(R u117 Z2750 117),Z6733,(R u117 Z2750 117),(R u117 Z2750 117)⟩,⟨Z3806,(R Z7593 u46 46),Z3806,Z3806⟩⟩,⟨⟨(R (R Z969 u91 91) u115 115),(R Z4996 u15 15),(R (R Z969 u91 91) u115 115),(R (R Z969 u91 91) u115 115)⟩,⟨Z1977,(R (R (R Z5829 u109 109) u115 115) u124 124),Z1977,Z1977⟩,⟨(R u57 Z2948 57),(R Z6978 u46 46),(R u57 Z2948 57),(R u57 Z2948 57)⟩,⟨(R Z4053 u15 15),(R (R (R Z7729 u28 28) u46 46) u64 64),(R Z4053 u15 15),(R Z4053 u15 15)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4112 u15 15) u124 124),(R Z7786 u64 64),(R u1 Z16 1)⟩,⟨(R u53 Z1036 53),(R Z5028 u15 15),(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨(R Z2028 u111 111),(R (R Z5865 u115 115) u120 120),(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨Z3066,(R Z7023 u46 46),Z3066,Z3066⟩⟩,⟨⟨(R u65 Z207 65),(R Z4540 u120 120),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u32 Z1202 32),(R Z5300 u124 124),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨(R Z2240 u111 111),Z6242,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨Z3384,Z7220,Z3384,Z3384⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4749 u15 15) u78 78),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u32 Z1562 32),Z5533,(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨Z2635,(R (R Z6530 u28 28) u64 64),Z2635,Z2635⟩,⟨Z3647,(R Z7439 u28 28),Z3647,Z3647⟩⟩,⟨⟨Z733,(R (R Z4891 u78 78) u124 124),Z733,Z733⟩,⟨(R u68 Z1851 68),Z5724,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2810 53),(R Z6789 u46 46),(R u53 Z2810 53),(R u53 Z2810 53)⟩,⟨Z3864,Z7661,Z3864,Z3864⟩⟩⟩,⟨⟨⟨Z35,(R Z4238 u120 120),(R (R Z7816 u64 64) u111 111),Z35⟩,⟨(R u86 Z1107 86),(R (R (R Z5051 u15 15) u120 120) u124 124),(R u86 Z1107 86),(R u86 Z1107 86)⟩,⟨(R Z2079 u120 120),Z5990,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R (R Z3181 u46 46) u64 64),Z7070,(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨(R Z276 u78 78),(R Z4612 u124 124),(R Z276 u78 78),(R Z276 u78 78)⟩,⟨(R u27 Z1353 27),(R (R Z5336 u90 90) u120 120),(R u27 Z1353 27),(R u27 Z1353 27)⟩,⟨(R Z2318 u46 46),Z6310,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3445,Z7272,Z3445,Z3445⟩⟩,⟨⟨(R Z540 u91 91),(R (R Z4788 u78 78) u90 90),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨(R u32 Z1614 32),(R (R Z5561 u109 109) u115 115),(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2684,Z6630,Z2684,Z2684⟩,⟨Z3725,(R Z7475 u46 46),Z3725,Z3725⟩⟩,⟨⟨(R u32 Z772 32),(R Z4926 u15 15),(R u32 Z772 32),(R u32 Z772 32)⟩,⟨(R u117 Z1909 117),(R Z5750 u124 124),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R Z2883 u64 64),(R Z6844 u46 46),(R Z2883 u64 64),(R Z2883 u64 64)⟩,⟨Z3886,(R Z7689 u28 28),Z3886,Z3886⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z4310 u90 90),(R (R Z7841 u64 64) u111 111),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u86 Z1127 86),Z5223,(R u86 Z1127 86),(R u86 Z1127 86)⟩,⟨(R u106 Z2175 106),Z6074,(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨Z3237,(R Z7118 u28 28),Z3237,Z3237⟩⟩,⟨⟨Z333,(R Z4678 u120 120),Z333,Z333⟩,⟨Z1471,(R (R Z5382 u90 90) u109 109),Z1471,Z1471⟩,⟨(R u112 Z2493 112),Z6394,(R u112 Z2493 112),(R u112 Z2493 112)⟩,⟨Z3505,(R Z7346 u28 28),Z3505,Z3505⟩⟩,⟨⟨(R u68 Z583 68),(R (R Z4823 u78 78) u124 124),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R Z1738 u42 42),(R Z5584 u124 124),(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨(R u53 Z2735 53),(R Z6694 u46 46),(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3775,Z7529,Z3775,Z3775⟩⟩,⟨⟨(R Z887 u22 22),(R (R Z4951 u15 15) u90 90),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z1963,(R Z5810 u115 115),Z1963,Z1963⟩,⟨(R u121 Z2934 121),Z6910,(R u121 Z2934 121),(R u121 Z2934 121)⟩,⟨(R Z4028 u78 78),(R (R Z7715 u28 28) u111 111),(R Z4028 u78 78),(R Z4028 u78 78)⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z4493 u115 115),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1161,(R Z5264 u120 120),Z1161,Z1161⟩,⟨Z2193,Z6162,Z2193,Z2193⟩,⟨Z3327,Z7156,Z3327,Z3327⟩⟩,⟨⟨(R u68 Z371 68),(R Z4723 u124 124),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u32 Z1504 32),(R (R (R Z5409 u90 90) u115 115) u124 124),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6478 u46 46),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3594,Z7398,Z3594,Z3594⟩⟩,⟨⟨(R (R Z649 u78 78) u109 109),(R Z4857 u78 78),(R (R Z649 u78 78) u109 109),(R (R Z649 u78 78) u109 109)⟩,⟨Z1813,Z5696,Z1813,Z1813⟩,⟨(R u53 Z2754 53),Z6739,(R u53 Z2754 53),(R u53 Z2754 53)⟩,⟨Z3827,Z7612,Z3827,Z3827⟩⟩,⟨⟨(R u4 Z980 4),(R Z5000 u15 15),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1995,(R (R Z5833 u109 109) u120 120),Z1995,Z1995⟩,⟨(R u57 Z2955 57),(R Z6986 u28 28),(R u57 Z2955 57),(R u57 Z2955 57)⟩,⟨(R Z4066 u15 15),(R Z7744 u46 46),(R Z4066 u15 15),(R Z4066 u15 15)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4118 u15 15),(R Z7792 u46 46),(R u65 Z22 65)⟩,⟨(R u53 Z1043 53),(R (R (R Z5033 u15 15) u109 109) u124 124),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z2036,(R (R Z5870 u120 120) u124 124),Z2036,Z2036⟩,⟨(R (R Z3077 u28 28) u64 64),(R Z7032 u46 46),(R (R Z3077 u28 28) u64 64),(R (R Z3077 u28 28) u64 64)⟩⟩,⟨⟨(R u65 Z214 65),Z4550,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R (R Z1233 u96 96) u120 120),(R (R Z5304 u115 115) u124 124),(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,⟨(R (R Z2263 u42 42) u48 48),Z6266,(R (R Z2263 u42 42) u48 48),(R (R Z2263 u42 42) u48 48)⟩,⟨Z3412,(R Z7238 u28 28),Z3412,Z3412⟩⟩,⟨⟨Z436,(R Z4772 u78 78),Z436,Z436⟩,⟨(R u27 Z1571 27),(R Z5538 u120 120),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2668,(R Z6554 u46 46),Z2668,Z2668⟩,⟨Z3675,Z7444,Z3675,Z3675⟩⟩,⟨⟨Z739,(R (R (R Z4895 u78 78) u115 115) u124 124),Z739,Z739⟩,⟨(R u68 Z1859 68),(R Z5730 u109 109),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2820 53),(R Z6818 u28 28),(R u53 Z2820 53),(R u53 Z2820 53)⟩,⟨Z3874,Z7667,Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z4246,(R Z7820 u111 111),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u86 Z1114 86),(R (R Z5055 u15 15) u124 124),(R u86 Z1114 86),(R u86 Z1114 86)⟩,⟨(R u57 Z2102 57),Z6010,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3199,Z7076,Z3199,Z3199⟩⟩,⟨⟨(R Z303 u15 15),(R Z4626 u109 109),(R Z303 u15 15),(R Z303 u15 15)⟩,⟨(R (R u27 Z1365 27) u28 28),(R (R Z5355 u90 90) u109 109),(R (R u27 Z1365 27) u28 28),(R (R u27 Z1365 27) u28 28)⟩,⟨(R u112 (R u106 Z2385 106) 112),Z6330,(R u112 (R u106 Z2385 106) 112),(R u112 (R u106 Z2385 106) 112)⟩,⟨Z3456,(R Z7292 u64 64),Z3456,Z3456⟩⟩,⟨⟨(R Z545 u91 91),(R (R (R Z4794 u78 78) u90 90) u115 115),(R Z545 u91 91),(R Z545 u91 91)⟩,⟨(R (R u32 (R Z1629 u28 28) 32) u64 64),(R Z5565 u109 109),(R (R u32 (R Z1629 u28 28) 32) u64 64),(R (R u32 (R Z1629 u28 28) 32) u64 64)⟩,⟨(R (R Z2716 u115 115) u124 124),Z6646,(R (R Z2716 u115 115) u124 124),(R (R Z2716 u115 115) u124 124)⟩,⟨Z3730,(R (R Z7483 u46 46) u111 111),Z3730,Z3730⟩⟩,⟨⟨(R (R Z805 u78 78) u96 96),(R (R Z4933 u15 15) u120 120),(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨Z1925,(R (R Z5792 u109 109) u120 120),Z1925,Z1925⟩,⟨(R u57 Z2918 57),(R Z6852 u46 46),(R u57 Z2918 57),(R u57 Z2918 57)⟩,⟨(R (R Z3976 u15 15) u78 78),(R (R Z7696 u28 28) u64 64),(R (R Z3976 u15 15) u78 78),(R (R Z3976 u15 15) u78 78)⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),(R Z4401 u115 115),(R (R Z7849 u46 46) u111 111),(R u4 Z153 4)⟩,⟨Z1131,Z5229,Z1131,Z1131⟩,⟨(R u106 Z2179 106),Z6094,(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R Z3258 u111 111),(R (R Z7124 u28 28) u46 46),(R Z3258 u111 111),(R Z3258 u111 111)⟩⟩,⟨⟨(R u4 Z340 4),Z4690,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1476,(R Z5388 u90 90),Z1476,Z1476⟩,⟨(R u112 Z2497 112),Z6418,(R u112 Z2497 112),(R u112 Z2497 112)⟩,⟨Z3563,Z7353,Z3563,Z3563⟩⟩,⟨⟨(R u68 Z590 68),(R (R Z4841 u78 78) u109 109),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1750,Z5661,Z1750,Z1750⟩,⟨(R u117 Z2740 117),(R Z6710 u64 64),(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3784,(R Z7567 u28 28),Z3784,Z3784⟩⟩,⟨⟨(R u86 Z903 86),(R (R Z4971 u15 15) u109 109),(R u86 Z903 86),(R u86 Z903 86)⟩,⟨Z1969,(R Z5814 u124 124),Z1969,Z1969⟩,⟨(R u121 Z2938 121),Z6936,(R u121 Z2938 121),(R u121 Z2938 121)⟩,⟨(R (R Z4036 u78 78) u120 120),(R (R Z7720 u28 28) u111 111),(R (R Z4036 u78 78) u120 120),(R (R Z4036 u78 78) u120 120)⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z4502 u124 124),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1169,(R Z5280 u115 115),Z1169,Z1169⟩,⟨Z2198,Z6178,Z2198,Z2198⟩,⟨Z3341,(R (R Z7167 u46 46) u111 111),Z3341,Z3341⟩⟩,⟨⟨(R u68 Z378 68),Z4732,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u32 Z1512 32),(R (R Z5414 u90 90) u120 120),(R u32 Z1512 32),(R u32 Z1512 32)⟩,⟨Z2581,(R Z6492 u64 64),Z2581,Z2581⟩,⟨Z3614,(R Z7412 u28 28),Z3614,Z3614⟩⟩,⟨⟨Z654,(R (R Z4871 u78 78) u115 115),Z654,Z654⟩,⟨(R Z1817 u115 115),(R (R Z5702 u120 120) u124 124),(R Z1817 u115 115),(R Z1817 u115 115)⟩,⟨(R u53 Z2759 53),(R Z6747 u64 64),(R u53 Z2759 53),(R u53 Z2759 53)⟩,⟨Z3833,(R Z7634 u28 28),Z3833,Z3833⟩⟩,⟨⟨(R u68 Z999 68),(R Z5006 u15 15),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z2003,(R Z5837 u109 109),Z2003,Z2003⟩,⟨Z2999,(R (R Z6991 u28 28) u64 64),Z2999,Z2999⟩,⟨(R Z4080 u15 15),Z7757,(R Z4080 u15 15),(R Z4080 u15 15)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4100 u15 15),(R (R Z7767 u64 64) u111 111),(R u1 Z6 1)⟩,⟨(R u68 Z1010 68),(R Z5011 u15 15),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z2013,(R Z5858 u120 120),Z2013,Z2013⟩,⟨(R u57 Z3010 57),(R Z7008 u64 64),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z175,Z4520,Z175,Z175⟩,⟨Z1179,(R (R Z5287 u109 109) u115 115),Z1179,Z1179⟩,⟨Z2215,Z6214,Z2215,Z2215⟩,⟨Z3359,(R Z7172 u64 64),Z3359,Z3359⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4740 u15 15) u78 78),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R (R Z1549 u78 78) u90 90) u96 96),Z5523,(R (R (R Z1549 u78 78) u90 90) u96 96),(R (R (R Z1549 u78 78) u90 90) u96 96)⟩,⟨Z2607,(R Z6514 u28 28),Z2607,Z2607⟩,⟨Z3635,Z7428,Z3635,Z3635⟩⟩,⟨⟨Z663,(R (R (R Z4878 u78 78) u109 109) u115 115),Z663,Z663⟩,⟨(R u4 Z1831 4),Z5707,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2787 117),(R Z6775 u46 46),(R u117 Z2787 117),(R u117 Z2787 117)⟩,⟨Z3841,(R Z7641 u28 28),Z3841,Z3841⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4210,(R Z7800 u111 111),(R u65 Z28 65)⟩,⟨(R u117 Z1062 117),(R (R Z5044 u15 15) u124 124),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R Z2055 u48 48),Z5962,(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7051,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R Z249 u22 22),(R Z4603 u115 115),(R Z249 u22 22),(R Z249 u22 22)⟩,⟨(R u121 Z1279 121),(R Z5311 u124 124),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u106 Z2270 106),Z6286,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨Z3422,(R (R Z7245 u28 28) u111 111),Z3422,Z3422⟩⟩,⟨⟨(R Z466 u42 42),(R (R Z4779 u78 78) u115 115),(R Z466 u42 42),(R Z466 u42 42)⟩,⟨(R (R Z1600 u91 91) u96 96),Z5553,(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,⟨Z2674,(R Z6568 u64 64),Z2674,Z2674⟩,⟨Z3690,Z7455,Z3690,Z3690⟩⟩,⟨⟨(R Z753 u111 111),(R (R Z4900 u78 78) u120 120),(R Z753 u111 111),(R Z753 u111 111)⟩,⟨Z1871,Z5742,Z1871,Z1871⟩,⟨(R u117 Z2848 117),(R Z6830 u28 28),(R u117 Z2848 117),(R u117 Z2848 117)⟩,⟨Z3879,(R Z7677 u64 64),Z3879,Z3879⟩⟩⟩,⟨⟨⟨Z88,(R (R Z4293 u90 90) u115 115),(R (R Z7831 u64 64) u111 111),Z88⟩,⟨(R u86 Z1119 86),(R Z5199 u90 90),(R u86 Z1119 86),(R u86 Z1119 86)⟩,⟨(R u121 Z2125 121),Z6030,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3208,(R Z7084 u28 28),Z3208,Z3208⟩⟩,⟨⟨Z321,(R (R Z4640 u109 109) u124 124),Z321,Z321⟩,⟨(R (R (R Z1444 u90 90) u91 91) u124 124),(R Z5364 u90 90),(R (R (R Z1444 u90 90) u91 91) u124 124),(R (R (R Z1444 u90 90) u91 91) u124 124)⟩,⟨Z2413,Z6350,Z2413,Z2413⟩,⟨Z3475,(R Z7306 u64 64),Z3475,Z3475⟩⟩,⟨⟨(R u4 Z557 4),(R Z4814 u78 78),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u65 Z1689 65),(R (R Z5577 u115 115) u120 120),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u53 Z2724 53),Z6666,(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3739,Z7495,Z3739,Z3739⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4941 u15 15) u90 90),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1949 u46 46),(R Z5803 u120 120),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u57 Z2927 57),(R Z6873 u64 64),(R u57 Z2927 57),(R u57 Z2927 57)⟩,⟨(R Z3994 u78 78),(R Z7703 u28 28),(R Z3994 u78 78),(R Z3994 u78 78)⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z4409 u124 124),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1146,Z5234,Z1146,Z1146⟩,⟨(R u106 Z2185 106),(R Z6126 u28 28),(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨(R u112 Z3293 112),(R Z7133 u46 46),(R u112 Z3293 112),(R u112 Z3293 112)⟩⟩,⟨⟨(R u4 Z351 4),(R (R Z4698 u115 115) u124 124),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1496,(R (R (R Z5394 u90 90) u109 109) u124 124),Z1496,Z1496⟩,⟨(R u112 (R Z2502 u111 111) 112),(R Z6438 u111 111),(R u112 (R Z2502 u111 111) 112),(R u112 (R Z2502 u111 111) 112)⟩,⟨Z3574,(R Z7366 u46 46),Z3574,Z3574⟩⟩,⟨⟨Z619,(R Z4848 u78 78),Z619,Z619⟩,⟨Z1782,(R (R Z5682 u109 109) u115 115),Z1782,Z1782⟩,⟨(R u117 Z2747 117),Z6725,(R u117 Z2747 117),(R u117 Z2747 117)⟩,⟨Z3792,(R (R Z7584 u28 28) u46 46),Z3792,Z3792⟩⟩,⟨⟨(R Z966 u115 115),(R Z4978 u15 15),(R Z966 u115 115),(R Z966 u115 115)⟩,⟨Z1974,(R (R Z5825 u109 109) u124 124),Z1974,Z1974⟩,⟨(R u121 Z2945 121),(R Z6967 u46 46),(R u121 Z2945 121),(R u121 Z2945 121)⟩,⟨(R Z4045 u78 78),(R (R Z7726 u28 28) u64 64),(R Z4045 u78 78),(R Z4045 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4106 u15 15) u120 120),(R Z7781 u64 64),(R u1 Z12 1)⟩,⟨(R u68 Z1016 68),(R (R Z5025 u15 15) u120 120),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R Z2025 u111 111),Z5862,(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7017,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R u1 Z192 1),(R Z4533 u115 115),(R u1 Z192 1),(R u1 Z192 1)⟩,⟨(R u32 Z1187 32),(R Z5291 u109 109),(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨(R Z2237 u111 111),(R Z6230 u64 64),(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨Z3376,Z7200,Z3376,Z3376⟩⟩,⟨⟨(R u65 Z421 65),(R (R (R Z4746 u15 15) u78 78) u115 115),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u32 Z1557 32),(R Z5529 u124 124),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2611,(R (R Z6521 u28 28) u111 111),Z2611,Z2611⟩,⟨Z3642,(R Z7434 u28 28),Z3642,Z3642⟩⟩,⟨⟨(R Z676 u46 46),(R (R Z4882 u78 78) u109 109),(R Z676 u46 46),(R Z676 u46 46)⟩,⟨(R u4 Z1837 4),(R Z5721 u120 120),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2807 53),Z6783,(R u53 Z2807 53),(R u53 Z2807 53)⟩,⟨Z3860,(R Z7656 u46 46),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4230,(R Z7805 u111 111),(R u65 Z32 65)⟩,⟨(R u86 Z1103 86),(R (R (R Z5048 u15 15) u115 115) u124 124),(R u86 Z1103 86),(R u86 Z1103 86)⟩,⟨(R u112 Z2065 112),Z5978,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z3158,(R Z7064 u46 46),Z3158,Z3158⟩⟩,⟨⟨(R u86 Z257 86),(R Z4607 u120 120),(R u86 Z257 86),(R u86 Z257 86)⟩,⟨(R Z1310 u28 28),(R (R Z5332 u90 90) u109 109),(R Z1310 u28 28),(R Z1310 u28 28)⟩,⟨(R u112 (R u106 Z2281 106) 112),Z6302,(R u112 (R u106 Z2281 106) 112),(R u112 (R u106 Z2281 106) 112)⟩,⟨Z3430,(R Z7256 u64 64),Z3430,Z3430⟩⟩,⟨⟨Z523,(R Z4783 u78 78),Z523,Z523⟩,⟨(R (R Z1604 u91 91) u96 96),Z5557,(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,⟨Z2679,Z6606,Z2679,Z2679⟩,⟨Z3716,Z7468,Z3716,Z3716⟩⟩,⟨⟨(R Z757 u111 111),(R (R Z4921 u15 15) u90 90),(R Z757 u111 111),(R Z757 u111 111)⟩,⟨(R u117 Z1900 117),(R (R Z5747 u120 120) u124 124),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2878,(R Z6837 u28 28),Z2878,Z2878⟩,⟨Z3883,(R (R Z7686 u64 64) u111 111),Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R Z4301 u90 90) u124 124),(R Z7838 u46 46),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u86 Z1124 86),(R (R Z5205 u90 90) u124 124),(R u86 Z1124 86),(R u86 Z1124 86)⟩,⟨(R u106 Z2169 106),Z6050,(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R Z3233 u64 64),(R Z7114 u46 46),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z329,(R Z4673 u115 115),Z329,Z329⟩,⟨Z1450,(R (R Z5370 u90 90) u124 124),Z1450,Z1450⟩,⟨(R (R Z2426 u15 15) u48 48),Z6378,(R (R Z2426 u15 15) u48 48),(R (R Z2426 u15 15) u48 48)⟩,⟨Z3495,(R Z7342 u64 64),Z3495,Z3495⟩⟩,⟨⟨(R u68 Z577 68),(R Z4820 u78 78),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1712,(R (R Z5581 u120 120) u124 124),Z1712,Z1712⟩,⟨(R u53 Z2729 53),Z6682,(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3756,(R Z7520 u28 28),Z3756,Z3756⟩⟩,⟨⟨Z873,(R (R (R Z4948 u15 15) u90 90) u120 120),Z873,Z873⟩,⟨Z1959,(R (R Z5807 u115 115) u120 120),Z1959,Z1959⟩,⟨(R u121 Z2931 121),(R Z6883 u64 64),(R u121 Z2931 121),(R u121 Z2931 121)⟩,⟨(R Z4014 u78 78),(R (R Z7711 u28 28) u64 64),(R Z4014 u78 78),(R Z4014 u78 78)⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z4482 u109 109),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1154,Z5259,Z1154,Z1154⟩,⟨Z2189,Z6150,Z2189,Z2189⟩,⟨Z3321,(R Z7141 u46 46),Z3321,Z3321⟩⟩,⟨⟨(R u68 Z365 68),(R Z4718 u120 120),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1500,(R (R Z5404 u90 90) u120 120),Z1500,Z1500⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6466,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3589,(R Z7393 u46 46),Z3589,Z3589⟩⟩,⟨⟨Z639,(R (R Z4854 u78 78) u115 115),Z639,Z639⟩,⟨Z1790,(R Z5693 u115 115),Z1790,Z1790⟩,⟨(R u117 Z2751 117),Z6734,(R u117 Z2751 117),(R u117 Z2751 117)⟩,⟨Z3809,(R Z7596 u64 64),Z3809,Z3809⟩⟩,⟨⟨Z970,(R (R Z4997 u15 15) u115 115),Z970,Z970⟩,⟨Z1982,(R (R Z5830 u109 109) u115 115),Z1982,Z1982⟩,⟨(R u57 Z2950 57),Z6980,(R u57 Z2950 57),(R u57 Z2950 57)⟩,⟨(R Z4056 u15 15),(R (R (R Z7731 u28 28) u64 64) u111 111),(R Z4056 u15 15),(R Z4056 u15 15)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4113 u15 15),(R Z7787 u46 46),(R u1 Z18 1)⟩,⟨(R u53 Z1038 53),(R (R Z5030 u15 15) u109 109),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R Z2029 u111 111),(R (R Z5866 u115 115) u124 124),(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R Z3073 u64 64),Z7025,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u65 Z208 65),(R Z4542 u124 124),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R Z1205 u22 22),Z5301,(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨(R Z2241 u111 111),(R Z6250 u28 28),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3385,(R Z7227 u28 28),Z3385,Z3385⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4750 u15 15) u78 78),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u27 Z1564 27),(R Z5534 u109 109),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2639,Z6542,Z2639,Z2639⟩,⟨Z3649,(R (R Z7440 u28 28) u46 46),Z3649,Z3649⟩⟩,⟨⟨Z734,(R Z4892 u78 78),Z734,Z734⟩,⟨(R u68 Z1853 68),(R (R Z5727 u109 109) u115 115),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2817 53),Z6791,(R u53 Z2817 53),(R u53 Z2817 53)⟩,⟨Z3866,(R Z7663 u46 46),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z4240 u120 120),(R Z7817 u64 64),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u86 Z1108 86),(R (R Z5052 u15 15) u120 120),(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨Z2083,Z5994,Z2083,Z2083⟩,⟨(R (R Z3182 u46 46) u64 64),(R Z7071 u28 28),(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨Z281,Z4617,Z281,Z281⟩,⟨(R u27 Z1358 27),(R (R Z5337 u90 90) u124 124),(R u27 Z1358 27),(R u27 Z1358 27)⟩,⟨(R Z2319 u46 46),Z6314,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3446,(R Z7282 u64 64),Z3446,Z3446⟩⟩,⟨⟨Z541,(R (R Z4790 u78 78) u90 90),Z541,Z541⟩,⟨(R u32 Z1620 32),(R (R Z5562 u109 109) u120 120),(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨(R (R (R Z2713 u115 115) u120 120) u124 124),Z6634,(R (R (R Z2713 u115 115) u120 120) u124 124),(R (R (R Z2713 u115 115) u120 120) u124 124)⟩,⟨Z3726,(R Z7476 u111 111),Z3726,Z3726⟩⟩,⟨⟨(R (R Z780 u15 15) u48 48),(R Z4928 u15 15),(R (R Z780 u15 15) u48 48),(R (R Z780 u15 15) u48 48)⟩,⟨(R u117 Z1913 117),(R Z5751 u124 124),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u57 Z2914 57),Z6846,(R u57 Z2914 57),(R u57 Z2914 57)⟩,⟨Z3950,(R Z7691 u28 28),Z3950,Z3950⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4390 u109 109),(R Z7842 u64 64),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u86 Z1128 86),Z5224,(R u86 Z1128 86),(R u86 Z1128 86)⟩,⟨(R u106 Z2176 106),Z6078,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨Z3242,(R Z7119 u28 28),Z3242,Z3242⟩⟩,⟨⟨Z334,(R Z4681 u124 124),Z334,Z334⟩,⟨Z1472,(R (R Z5385 u90 90) u115 115),Z1472,Z1472⟩,⟨(R u112 Z2494 112),Z6402,(R u112 Z2494 112),(R u112 Z2494 112)⟩,⟨Z3539,(R Z7347 u28 28),Z3539,Z3539⟩⟩,⟨⟨(R u68 Z586 68),(R Z4824 u78 78),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u106 Z1743 106),(R Z5585 u124 124),(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨(R u53 Z2736 53),(R (R Z6698 u46 46) u64 64),(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3776,(R Z7530 u64 64),Z3776,Z3776⟩⟩,⟨⟨Z888,(R Z4967 u15 15),Z888,Z888⟩,⟨Z1965,(R (R Z5811 u120 120) u124 124),Z1965,Z1965⟩,⟨(R u121 Z2935 121),(R Z6916 u64 64),(R u121 Z2935 121),(R u121 Z2935 121)⟩,⟨(R (R Z4029 u78 78) u115 115),(R Z7716 u28 28),(R (R Z4029 u78 78) u115 115),(R (R Z4029 u78 78) u115 115)⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z4494 u115 115),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1163,Z5266,Z1163,Z1163⟩,⟨Z2194,(R Z6166 u64 64),Z2194,Z2194⟩,⟨Z3331,(R Z7159 u46 46),Z3331,Z3331⟩⟩,⟨⟨(R u68 Z372 68),(R Z4725 u124 124),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1506,(R (R Z5410 u90 90) u115 115),Z1506,Z1506⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6482 u111 111),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3595,Z7399,Z3595,Z3595⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R Z4858 u78 78),(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨(R Z1814 u115 115),(R (R Z5698 u115 115) u120 120),(R Z1814 u115 115),(R Z1814 u115 115)⟩,⟨(R u53 Z2755 53),Z6740,(R u53 Z2755 53),(R u53 Z2755 53)⟩,⟨Z3828,(R Z7615 u111 111),Z3828,Z3828⟩⟩,⟨⟨(R u4 Z982 4),(R Z5001 u15 15),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1998,(R (R Z5834 u109 109) u120 120),Z1998,Z1998⟩,⟨(R u121 Z2977 121),(R (R Z6988 u28 28) u46 46),(R u121 Z2977 121),(R u121 Z2977 121)⟩,⟨(R Z4074 u15 15),(R Z7747 u64 64),(R Z4074 u15 15),(R Z4074 u15 15)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4120 u15 15),(R (R Z7793 u46 46) u64 64),(R u65 Z23 65)⟩,⟨(R u117 (R u86 Z1053 86) 117),(R (R Z5034 u15 15) u109 109),(R u117 (R u86 Z1053 86) 117),(R u117 (R u86 Z1053 86) 117)⟩,⟨Z2040,(R Z5871 u120 120),Z2040,Z2040⟩,⟨(R (R Z3078 u28 28) u64 64),(R (R Z7033 u46 46) u64 64),(R (R Z3078 u28 28) u64 64),(R (R Z3078 u28 28) u64 64)⟩⟩,⟨⟨(R u65 Z218 65),(R Z4590 u109 109),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1235,(R Z5305 u115 115),Z1235,Z1235⟩,⟨(R (R Z2264 u42 42) u48 48),Z6270,(R (R Z2264 u42 42) u48 48),(R (R Z2264 u42 42) u48 48)⟩,⟨Z3413,(R Z7241 u28 28),Z3413,Z3413⟩⟩,⟨⟨Z440,(R Z4773 u78 78),Z440,Z440⟩,⟨Z1593,(R Z5539 u124 124),Z1593,Z1593⟩,⟨Z2670,(R Z6558 u111 111),Z2670,Z2670⟩,⟨Z3683,Z7447,Z3683,Z3683⟩⟩,⟨⟨Z742,(R (R Z4896 u78 78) u115 115),Z742,Z742⟩,⟨(R u68 Z1860 68),(R Z5731 u109 109),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2821 53),Z6823,(R u53 Z2821 53),(R u53 Z2821 53)⟩,⟨Z3875,(R Z7672 u64 64),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z4250,Z7821,(R u68 (R u65 Z62 65) 68)⟩,⟨(R u86 Z1115 86),(R Z5056 u15 15),(R u86 Z1115 86),(R u86 Z1115 86)⟩,⟨(R u121 (R u106 Z2112 106) 121),(R Z6014 u46 46),(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨Z3200,(R Z7078 u46 46),Z3200,Z3200⟩⟩,⟨⟨Z304,(R (R Z4629 u109 109) u115 115),Z304,Z304⟩,⟨(R u27 Z1367 27),(R (R Z5358 u90 90) u115 115),(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨(R u112 (R u106 Z2386 106) 112),(R Z6334 u46 46),(R u112 (R u106 Z2386 106) 112),(R u112 (R u106 Z2386 106) 112)⟩,⟨Z3469,(R Z7296 u28 28),Z3469,Z3469⟩⟩,⟨⟨Z546,(R (R (R Z4795 u78 78) u90 90) u120 120),Z546,Z546⟩,⟨(R (R u32 Z1630 32) u64 64),(R Z5572 u115 115),(R (R u32 Z1630 32) u64 64),(R (R u32 Z1630 32) u64 64)⟩,⟨(R (R (R Z2717 u115 115) u120 120) u124 124),(R Z6650 u64 64),(R (R (R Z2717 u115 115) u120 120) u124 124),(R (R (R Z2717 u115 115) u120 120) u124 124)⟩,⟨Z3733,(R Z7484 u46 46),Z3733,Z3733⟩⟩,⟨⟨Z811,(R (R Z4934 u15 15) u124 124),Z811,Z811⟩,⟨Z1937,(R (R Z5793 u109 109) u124 124),Z1937,Z1937⟩,⟨(R u57 Z2920 57),(R Z6853 u111 111),(R u57 Z2920 57),(R u57 Z2920 57)⟩,⟨(R Z3982 u78 78),(R Z7699 u28 28),(R Z3982 u78 78),(R Z3982 u78 78)⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z4403 u115 115),(R (R (R Z7850 u46 46) u64 64) u111 111),(R u4 Z154 4)⟩,⟨Z1134,(R Z5230 u115 115),Z1134,Z1134⟩,⟨(R u106 Z2180 106),(R Z6098 u64 64),(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨Z3259,(R Z7126 u28 28),Z3259,Z3259⟩⟩,⟨⟨(R u4 Z341 4),Z4692,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1479,(R Z5389 u90 90),Z1479,Z1479⟩,⟨(R u112 Z2498 112),Z6422,(R u112 Z2498 112),(R u112 Z2498 112)⟩,⟨Z3564,Z7356,Z3564,Z3564⟩⟩,⟨⟨(R u68 Z592 68),(R (R Z4844 u78 78) u115 115),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u106 Z1755 106),(R Z5672 u109 109),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u117 Z2741 117),Z6716,(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3786,(R Z7574 u46 46),Z3786,Z3786⟩⟩,⟨⟨(R Z914 u90 90),(R (R Z4974 u15 15) u115 115),(R Z914 u90 90),(R Z914 u90 90)⟩,⟨Z1970,(R Z5815 u124 124),Z1970,Z1970⟩,⟨(R u121 Z2940 121),Z6940,(R u121 Z2940 121),(R u121 Z2940 121)⟩,⟨(R (R Z4037 u78 78) u124 124),(R Z7721 u28 28),(R (R Z4037 u78 78) u124 124),(R (R Z4037 u78 78) u124 124)⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z4503 u124 124),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1175,(R Z5281 u120 120),Z1175,Z1175⟩,⟨Z2202,Z6182,Z2202,Z2202⟩,⟨Z3351,(R Z7168 u46 46),Z3351,Z3351⟩⟩,⟨⟨(R u68 Z379 68),(R (R Z4734 u15 15) u78 78),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u32 Z1513 32),(R (R Z5415 u90 90) u124 124),(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨Z2582,(R Z6494 u28 28),Z2582,Z2582⟩,⟨Z3615,Z7421,Z3615,Z3615⟩⟩,⟨⟨Z655,(R (R Z4872 u78 78) u120 120),Z655,Z655⟩,⟨Z1818,(R Z5703 u120 120),Z1818,Z1818⟩,⟨(R u53 Z2761 53),Z6751,(R u53 Z2761 53),(R u53 Z2761 53)⟩,⟨Z3835,(R Z7635 u28 28),Z3835,Z3835⟩⟩,⟨⟨(R u68 Z1002 68),(R (R Z5007 u15 15) u115 115),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z2004,(R (R Z5854 u115 115) u124 124),Z2004,Z2004⟩,⟨(R u57 Z3000 57),(R Z6997 u46 46),(R u57 Z3000 57),(R u57 Z3000 57)⟩,⟨(R Z4086 u15 15),(R Z7758 u64 64),(R Z4086 u15 15),(R Z4086 u15 15)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4101 u15 15) u115 115),(R Z7768 u64 64),(R u1 Z7 1)⟩,⟨(R u68 Z1012 68),(R (R Z5021 u15 15) u109 109),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z2016,(R Z5859 u120 120),Z2016,Z2016⟩,⟨(R u57 Z3011 57),Z7009,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u1 Z176 1),(R Z4522 u109 109),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1180,(R (R Z5288 u109 109) u120 120),Z1180,Z1180⟩,⟨Z2224,(R Z6218 u46 46),Z2224,Z2224⟩,⟨Z3372,Z7190,Z3372,Z3372⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4742 u15 15) u78 78),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1553,(R Z5524 u109 109),Z1553,Z1553⟩,⟨Z2608,(R (R Z6517 u28 28) u46 46),Z2608,Z2608⟩,⟨Z3637,(R Z7430 u46 46),Z3637,Z3637⟩⟩,⟨⟨Z664,(R (R (R Z4879 u78 78) u109 109) u120 120),Z664,Z664⟩,⟨(R u4 Z1833 4),(R Z5717 u109 109),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 (R u86 Z2788 86) 117),(R Z6778 u64 64),(R u117 (R u86 Z2788 86) 117),(R u117 (R u86 Z2788 86) 117)⟩,⟨Z3854,(R (R Z7642 u28 28) u64 64),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4212,Z7801,(R u65 Z29 65)⟩,⟨(R u117 Z1064 117),(R Z5045 u15 15),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R Z2056 u48 48),Z5966,(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7053,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨Z250,(R Z4604 u115 115),Z250,Z250⟩,⟨(R u121 Z1280 121),Z5312,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u112 Z2273 112),(R Z6290 u64 64),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3424,(R Z7246 u28 28),Z3424,Z3424⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),(R (R Z4780 u78 78) u120 120),(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨(R (R Z1601 u91 91) u96 96),(R Z5554 u115 115),(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨Z2675,Z6578,Z2675,Z2675⟩,⟨Z3691,(R Z7457 u46 46),Z3691,Z3691⟩⟩,⟨⟨(R Z754 u111 111),(R (R Z4901 u78 78) u124 124),(R Z754 u111 111),(R Z754 u111 111)⟩,⟨(R u53 Z1874 53),(R (R Z5743 u115 115) u120 120),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R (R Z2857 u115 115) u120 120),(R Z6833 u28 28),(R (R Z2857 u115 115) u120 120),(R (R Z2857 u115 115) u120 120)⟩,⟨Z3880,(R Z7681 u64 64),Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R (R Z4296 u90 90) u115 115),(R Z7832 u64 64),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u86 Z1120 86),(R Z5202 u90 90),(R u86 Z1120 86),(R u86 Z1120 86)⟩,⟨(R u106 Z2164 106),Z6034,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨Z3209,Z7087,Z3209,Z3209⟩⟩,⟨⟨Z322,(R Z4642 u109 109),Z322,Z322⟩,⟨(R (R (R Z1445 u91 91) u96 96) u124 124),(R (R Z5365 u90 90) u109 109),(R (R (R Z1445 u91 91) u96 96) u124 124),(R (R (R Z1445 u91 91) u96 96) u124 124)⟩,⟨Z2415,(R Z6358 u28 28),Z2415,Z2415⟩,⟨Z3488,(R Z7332 u28 28),Z3488,Z3488⟩⟩,⟨⟨(R u4 Z561 4),(R Z4815 u78 78),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u65 Z1692 65),(R (R Z5578 u115 115) u124 124),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u53 Z2725 53),(R Z6670 u64 64),(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3741,(R Z7514 u28 28),Z3741,Z3741⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4943 u15 15) u90 90),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1951,(R Z5804 u124 124),Z1951,Z1951⟩,⟨(R u57 Z2928 57),(R Z6879 u46 46),(R u57 Z2928 57),(R u57 Z2928 57)⟩,⟨(R Z3996 u78 78),(R (R Z7704 u28 28) u64 64),(R Z3996 u78 78),(R Z3996 u78 78)⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z4410 u124 124),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1150,Z5252,Z1150,Z1150⟩,⟨(R u106 Z2186 106),Z6130,(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨(R (R (R Z3312 u96 96) u120 120) u124 124),Z7135,(R (R (R Z3312 u96 96) u120 120) u124 124),(R (R (R Z3312 u96 96) u120 120) u124 124)⟩⟩,⟨⟨(R u4 Z352 4),(R Z4701 u115 115),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1497,(R (R Z5395 u90 90) u109 109),Z1497,Z1497⟩,⟨(R u112 (R Z2503 u111 111) 112),Z6442,(R u112 (R Z2503 u111 111) 112),(R u112 (R Z2503 u111 111) 112)⟩,⟨Z3575,Z7381,Z3575,Z3575⟩⟩,⟨⟨(R Z620 u15 15),(R Z4850 u78 78),(R Z620 u15 15),(R Z620 u15 15)⟩,⟨Z1787,(R (R Z5683 u109 109) u120 120),Z1787,Z1787⟩,⟨(R u117 Z2748 117),(R Z6728 u111 111),(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨Z3801,(R Z7586 u28 28),Z3801,Z3801⟩⟩,⟨⟨(R (R Z967 u91 91) u115 115),(R Z4991 u15 15),(R (R Z967 u91 91) u115 115),(R (R Z967 u91 91) u115 115)⟩,⟨Z1975,(R Z5827 u109 109),Z1975,Z1975⟩,⟨Z2946,(R Z6970 u64 64),Z2946,Z2946⟩,⟨(R Z4047 u78 78),(R (R (R Z7727 u28 28) u46 46) u111 111),(R Z4047 u78 78),(R Z4047 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4108 u15 15) u120 120),(R Z7783 u46 46),(R u1 Z13 1)⟩,⟨Z1018,(R (R Z5026 u15 15) u124 124),Z1018,Z1018⟩,⟨Z2026,(R (R (R Z5863 u115 115) u120 120) u124 124),Z2026,Z2026⟩,⟨(R u57 (R u27 Z3015 27) 57),(R Z7018 u46 46),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R u65 Z202 65),(R Z4536 u115 115),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u32 Z1191 32),(R Z5298 u115 115),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨(R Z2238 u111 111),Z6234,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨Z3380,(R Z7204 u28 28),Z3380,Z3380⟩⟩,⟨⟨(R u65 Z422 65),(R (R (R Z4747 u15 15) u78 78) u120 120),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u32 (R u27 Z1558 27) 32),Z5530,(R u32 (R u27 Z1558 27) 32),(R u32 (R u27 Z1558 27) 32)⟩,⟨Z2623,(R Z6526 u28 28),Z2623,Z2623⟩,⟨Z3644,(R Z7435 u28 28),Z3644,Z3644⟩⟩,⟨⟨(R Z677 u46 46),(R (R Z4889 u78 78) u115 115),(R Z677 u46 46),(R Z677 u46 46)⟩,⟨(R u4 Z1838 4),(R Z5722 u124 124),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2808 53),Z6784,(R u53 Z2808 53),(R u53 Z2808 53)⟩,⟨Z3861,(R Z7657 u111 111),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4233 u115 115),Z7806,(R u65 Z33 65)⟩,⟨(R u86 Z1104 86),(R (R Z5049 u15 15) u115 115),(R u86 Z1104 86),(R u86 Z1104 86)⟩,⟨(R u112 Z2067 112),Z5982,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R (R Z3179 u46 46) u64 64),Z7066,(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R u86 Z264 86),(R Z4608 u120 120),(R u86 Z264 86),(R u86 Z264 86)⟩,⟨(R Z1311 u28 28),(R Z5334 u90 90),(R Z1311 u28 28),(R Z1311 u28 28)⟩,⟨Z2308,(R Z6306 u28 28),Z2308,Z2308⟩,⟨Z3441,(R Z7261 u46 46),Z3441,Z3441⟩⟩,⟨⟨Z526,(R (R Z4785 u78 78) u90 90),Z526,Z526⟩,⟨(R u32 Z1608 32),Z5558,(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨Z2681,(R Z6614 u46 46),Z2681,Z2681⟩,⟨Z3719,(R Z7470 u46 46),Z3719,Z3719⟩⟩,⟨⟨Z758,(R Z4923 u15 15),Z758,Z758⟩,⟨(R u117 Z1903 117),(R Z5748 u120 120),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R Z2880 u64 64),(R (R Z6838 u28 28) u64 64),(R Z2880 u64 64),(R Z2880 u64 64)⟩,⟨Z3884,(R Z7687 u64 64),Z3884,Z3884⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R Z4302 u90 90) u124 124),(R (R Z7839 u46 46) u64 64),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u86 Z1125 86),(R Z5206 u90 90),(R u86 Z1125 86),(R u86 Z1125 86)⟩,⟨(R u106 Z2173 106),Z6054,(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R Z3234 u64 64),Z7116,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z330,(R Z4674 u115 115),Z330,Z330⟩,⟨Z1469,(R Z5371 u90 90),Z1469,Z1469⟩,⟨(R u112 Z2491 112),(R Z6386 u46 46),(R u112 Z2491 112),(R u112 Z2491 112)⟩,⟨Z3498,(R Z7343 u28 28),Z3498,Z3498⟩⟩,⟨⟨(R u68 Z580 68),(R (R Z4821 u78 78) u115 115),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R Z1734 u42 42),(R Z5582 u120 120),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u53 Z2731 53),(R Z6686 u64 64),(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3757,(R (R Z7521 u28 28) u64 64),Z3757,Z3757⟩⟩,⟨⟨Z879,(R (R (R Z4949 u15 15) u90 90) u124 124),Z879,Z879⟩,⟨Z1961,(R (R Z5808 u115 115) u124 124),Z1961,Z1961⟩,⟨(R u121 Z2932 121),Z6891,(R u121 Z2932 121),(R u121 Z2932 121)⟩,⟨(R Z4016 u78 78),(R Z7712 u28 28),(R Z4016 u78 78),(R Z4016 u78 78)⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z4489,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1158,(R Z5260 u109 109),Z1158,Z1158⟩,⟨Z2190,(R Z6154 u46 46),Z2190,Z2190⟩,⟨Z3323,Z7143,Z3323,Z3323⟩⟩,⟨⟨(R u68 Z366 68),(R Z4721 u124 124),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u32 Z1501 32),(R (R Z5405 u90 90) u124 124),(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6469,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3591,(R (R Z7394 u46 46) u64 64),Z3591,Z3591⟩⟩,⟨⟨(R (R Z647 u78 78) u109 109),(R (R Z4855 u78 78) u120 120),(R (R Z647 u78 78) u109 109),(R (R Z647 u78 78) u109 109)⟩,⟨Z1796,(R Z5694 u120 120),Z1796,Z1796⟩,⟨(R u117 Z2752 117),(R Z6737 u28 28),(R u117 Z2752 117),(R u117 Z2752 117)⟩,⟨Z3823,(R Z7601 u46 46),Z3823,Z3823⟩⟩,⟨⟨(R u4 Z973 4),(R (R Z4998 u15 15) u120 120),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1984,(R (R Z5831 u109 109) u115 115),Z1984,Z1984⟩,⟨(R u57 Z2951 57),(R Z6981 u64 64),(R u57 Z2951 57),(R u57 Z2951 57)⟩,⟨(R (R Z4058 u15 15) u90 90),(R (R Z7732 u28 28) u64 64),(R (R Z4058 u15 15) u90 90),(R (R Z4058 u15 15) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4114 u15 15),(R Z7790 u64 64),(R u65 Z20 65)⟩,⟨(R u53 Z1039 53),(R (R (R Z5031 u15 15) u109 109) u115 115),(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨Z2030,(R (R Z5867 u115 115) u124 124),Z2030,Z2030⟩,⟨(R (R Z3074 u28 28) u64 64),(R Z7026 u64 64),(R (R Z3074 u28 28) u64 64),(R (R Z3074 u28 28) u64 64)⟩⟩,⟨⟨(R u65 Z212 65),(R Z4544 u124 124),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u86 Z1209 86),Z5302,(R u86 Z1209 86),(R u86 Z1209 86)⟩,⟨Z2242,Z6254,Z2242,Z2242⟩,⟨Z3386,Z7236,Z3386,Z3386⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4768 u78 78) u90 90),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u27 Z1566 27),Z5536,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2666,Z6546,Z2666,Z2666⟩,⟨Z3651,(R Z7442 u28 28),Z3651,Z3651⟩⟩,⟨⟨Z736,(R Z4893 u78 78),Z736,Z736⟩,⟨(R u68 Z1854 68),(R (R Z5728 u109 109) u120 120),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2818 53),(R Z6792 u64 64),(R u53 Z2818 53),(R u53 Z2818 53)⟩,⟨Z3868,Z7665,Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z4242 u124 124),Z7818,(R u4 (R u1 Z37 1) 4)⟩,⟨(R u86 Z1110 86),(R (R Z5053 u15 15) u120 120),(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨(R u57 Z2095 57),Z6002,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R Z3183 u46 46),Z7072,(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨Z291,Z4618,Z291,Z291⟩,⟨(R (R u27 Z1363 27) u28 28),(R Z5338 u90 90),(R (R u27 Z1363 27) u28 28),(R (R u27 Z1363 27) u28 28)⟩,⟨(R Z2320 u46 46),Z6322,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3451,(R Z7288 u46 46),Z3451,Z3451⟩⟩,⟨⟨(R Z543 u91 91),(R (R (R Z4791 u78 78) u90 90) u109 109),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R u32 (R Z1627 u28 28) 32),(R (R Z5563 u109 109) u124 124),(R u32 (R Z1627 u28 28) 32),(R u32 (R Z1627 u28 28) 32)⟩,⟨(R (R (R Z2714 u115 115) u120 120) u124 124),(R Z6638 u46 46),(R (R (R Z2714 u115 115) u120 120) u124 124),(R (R (R Z2714 u115 115) u120 120) u124 124)⟩,⟨Z3727,Z7477,Z3727,Z3727⟩⟩,⟨⟨(R u112 Z791 112),(R (R Z4929 u15 15) u109 109),(R u112 Z791 112),(R u112 Z791 112)⟩,⟨(R Z1919 u109 109),Z5752,(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u57 Z2916 57),(R Z6847 u64 64),(R u57 Z2916 57),(R u57 Z2916 57)⟩,⟨(R Z3954 u115 115),(R (R Z7693 u28 28) u46 46),(R Z3954 u115 115),(R Z3954 u115 115)⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),(R Z4392 u109 109),(R (R Z7845 u46 46) u64 64),(R u4 Z144 4)⟩,⟨Z1129,Z5226,Z1129,Z1129⟩,⟨(R u106 Z2177 106),Z6082,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨Z3244,(R Z7122 u28 28),Z3244,Z3244⟩⟩,⟨⟨(R u4 Z335 4),(R Z4682 u124 124),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1473,(R (R Z5386 u90 90) u120 120),Z1473,Z1473⟩,⟨(R u112 Z2495 112),(R Z6406 u28 28),(R u112 Z2495 112),(R u112 Z2495 112)⟩,⟨Z3540,(R (R Z7349 u28 28) u46 46),Z3540,Z3540⟩⟩,⟨⟨(R u68 Z587 68),(R Z4825 u78 78),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u106 Z1746 106),Z5586,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R u117 Z2737 117),(R Z6702 u111 111),(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3778,Z7546,Z3778,Z3778⟩⟩,⟨⟨(R u86 Z891 86),(R Z4968 u15 15),(R u86 Z891 86),(R u86 Z891 86)⟩,⟨Z1966,(R Z5812 u120 120),Z1966,Z1966⟩,⟨(R u121 Z2936 121),Z6922,(R u121 Z2936 121),(R u121 Z2936 121)⟩,⟨(R (R Z4032 u78 78) u115 115),(R (R Z7717 u28 28) u64 64),(R (R Z4032 u78 78) u115 115),(R (R Z4032 u78 78) u115 115)⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z4498 u120 120),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1164,Z5267,Z1164,Z1164⟩,⟨Z2196,Z6170,Z2196,Z2196⟩,⟨Z3337,Z7161,Z3337,Z3337⟩⟩,⟨⟨(R u68 Z373 68),(R Z4726 u124 124),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1507,(R (R (R Z5412 u90 90) u120 120) u124 124),Z1507,Z1507⟩,⟨Z2560,Z6486,Z2560,Z2560⟩,⟨Z3596,Z7409,Z3596,Z3596⟩⟩,⟨⟨(R Z651 u109 109),(R (R Z4868 u78 78) u109 109),(R Z651 u109 109),(R Z651 u109 109)⟩,⟨(R Z1815 u115 115),(R (R Z5699 u115 115) u124 124),(R Z1815 u115 115),(R Z1815 u115 115)⟩,⟨(R u53 Z2756 53),(R Z6744 u46 46),(R u53 Z2756 53),(R u53 Z2756 53)⟩,⟨Z3829,(R Z7632 u64 64),Z3829,Z3829⟩⟩,⟨⟨(R u4 Z986 4),(R Z5003 u15 15),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z2001,(R (R Z5835 u109 109) u124 124),Z2001,Z2001⟩,⟨(R u121 (R u106 Z2978 106) 121),(R (R Z6989 u28 28) u111 111),(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩,⟨(R Z4076 u15 15),(R Z7750 u46 46),(R Z4076 u15 15),(R Z4076 u15 15)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4190 u90 90),(R (R Z7795 u64 64) u111 111),(R u65 Z24 65)⟩,⟨(R u117 (R u86 Z1056 86) 117),(R (R Z5035 u15 15) u109 109),(R u117 (R u86 Z1056 86) 117),(R u117 (R u86 Z1056 86) 117)⟩,⟨Z2042,(R Z5872 u124 124),Z2042,Z2042⟩,⟨(R u57 (R u53 Z3110 53) 57),(R (R Z7035 u64 64) u111 111),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u65 Z219 65),Z4598,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u57 (R u27 Z1239 27) 57),(R (R Z5307 u120 120) u124 124),(R u57 (R u27 Z1239 27) 57),(R u57 (R u27 Z1239 27) 57)⟩,⟨(R (R Z2265 u42 42) u48 48),Z6274,(R (R Z2265 u42 42) u48 48),(R (R Z2265 u42 42) u48 48)⟩,⟨Z3415,(R Z7242 u28 28),Z3415,Z3415⟩⟩,⟨⟨Z452,(R Z4775 u78 78),Z452,Z452⟩,⟨Z1594,Z5540,Z1594,Z1594⟩,⟨Z2671,Z6562,Z2671,Z2671⟩,⟨Z3684,(R Z7449 u46 46),Z3684,Z3684⟩⟩,⟨⟨Z743,(R (R Z4897 u78 78) u115 115),Z743,Z743⟩,⟨(R u68 Z1862 68),(R Z5738 u115 115),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2822 53),(R Z6825 u46 46),(R u53 Z2822 53),(R u53 Z2822 53)⟩,⟨Z3876,(R Z7674 u46 46),Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z4272 u90 90),(R Z7822 u64 64),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u86 Z1116 86),(R Z5194 u90 90),(R u86 Z1116 86),(R u86 Z1116 86)⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z6018 u111 111),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨Z3205,(R Z7079 u111 111),Z3205,Z3205⟩⟩,⟨⟨(R Z306 u15 15),(R (R Z4634 u109 109) u120 120),(R Z306 u15 15),(R Z306 u15 15)⟩,⟨(R (R (R Z1441 u90 90) u91 91) u96 96),(R (R Z5359 u90 90) u120 120),(R (R (R Z1441 u90 90) u91 91) u96 96),(R (R (R Z1441 u90 90) u91 91) u96 96)⟩,⟨(R u112 Z2388 112),(R Z6338 u111 111),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3470,Z7297,Z3470,Z3470⟩⟩,⟨⟨(R u4 Z548 4),(R (R (R Z4796 u78 78) u90 90) u124 124),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R (R u32 (R Z1632 u28 28) 32) u64 64),(R Z5573 u120 120),(R (R u32 (R Z1632 u28 28) 32) u64 64),(R (R u32 (R Z1632 u28 28) 32) u64 64)⟩,⟨(R (R Z2718 u120 120) u124 124),Z6654,(R (R Z2718 u120 120) u124 124),(R (R Z2718 u120 120) u124 124)⟩,⟨Z3735,(R (R Z7485 u46 46) u64 64),Z3735,Z3735⟩⟩,⟨⟨(R u1 Z814 1),(R Z4935 u15 15),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1945 u46 46),(R Z5794 u109 109),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u57 Z2921 57),(R Z6859 u46 46),(R u57 Z2921 57),(R u57 Z2921 57)⟩,⟨(R Z3984 u78 78),(R Z7700 u28 28),(R Z3984 u78 78),(R Z3984 u78 78)⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),(R Z4405 u120 120),(R (R Z7851 u46 46) u64 64),(R u4 Z155 4)⟩,⟨Z1135,(R Z5231 u120 120),Z1135,Z1135⟩,⟨(R u106 Z2181 106),Z6106,(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R Z3260 u111 111),(R (R Z7127 u28 28) u64 64),(R Z3260 u111 111),(R Z3260 u111 111)⟩⟩,⟨⟨(R u4 Z345 4),(R (R Z4693 u115 115) u120 120),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1481,(R (R Z5391 u90 90) u109 109),Z1481,Z1481⟩,⟨(R u112 Z2499 112),Z6426,(R u112 Z2499 112),(R u112 Z2499 112)⟩,⟨Z3566,(R Z7358 u46 46),Z3566,Z3566⟩⟩,⟨⟨Z599,(R (R Z4845 u78 78) u120 120),Z599,Z599⟩,⟨Z1761,(R Z5675 u115 115),Z1761,Z1761⟩,⟨(R u117 Z2742 117),Z6719,(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3787,(R Z7577 u64 64),Z3787,Z3787⟩⟩,⟨⟨Z917,(R (R Z4975 u15 15) u120 120),Z917,Z917⟩,⟨Z1971,Z5816,Z1971,Z1971⟩,⟨(R u121 Z2942 121),(R Z6960 u28 28),(R u121 Z2942 121),(R u121 Z2942 121)⟩,⟨(R (R Z4039 u78 78) u124 124),(R (R Z7722 u28 28) u64 64),(R (R Z4039 u78 78) u124 124),(R (R Z4039 u78 78) u124 124)⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z4506,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1176,(R Z5282 u124 124),Z1176,Z1176⟩,⟨Z2207,(R Z6190 u28 28),Z2207,Z2207⟩,⟨Z3352,(R (R Z7169 u46 46) u64 64),Z3352,Z3352⟩⟩,⟨⟨Z384,(R (R (R Z4735 u15 15) u78 78) u90 90),Z384,Z384⟩,⟨(R u32 Z1516 32),(R (R Z5416 u90 90) u124 124),(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨Z2585,(R Z6502 u28 28),Z2585,Z2585⟩,⟨Z3616,(R Z7423 u28 28),Z3616,Z3616⟩⟩,⟨⟨Z657,(R (R Z4873 u78 78) u124 124),Z657,Z657⟩,⟨(R u4 Z1822 4),(R Z5704 u120 120),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2784 117),Z6764,(R u117 Z2784 117),(R u117 Z2784 117)⟩,⟨Z3837,(R Z7637 u28 28),Z3837,Z3837⟩⟩,⟨⟨(R u68 Z1004 68),(R (R Z5008 u15 15) u120 120),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z2007,(R Z5855 u115 115),Z2007,Z2007⟩,⟨(R u57 Z3001 57),(R Z7000 u64 64),(R u57 Z3001 57),(R u57 Z3001 57)⟩,⟨(R Z4088 u15 15),(R Z7762 u64 64),(R Z4088 u15 15),(R Z4088 u15 15)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29308 ok29308)
