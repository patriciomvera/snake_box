import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s21964 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 125352379449349) (lf 155653) (lf 155653)) (node (lf 2751782949) (lf 98963563528244) (lf 2751782949) (lf 2751782949)) (node (lf 1071971074416623758) (lf 17181925564) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 3326217) (lf 8560036937906308562980) (lf 3326217) (lf 3326217))) (node (node (lf 1646745) (lf 117656066375708) (lf 1646745) (lf 1646745)) (node (lf 34637904994319) (lf 102262635184186) (lf 34637904994319) (lf 34637904994319)) (node (lf 1777817) (lf 8560009903114404757516) (lf 1777817) (lf 1777817)) (node (lf 3457357) (lf 140749837156408) (lf 3457357) (lf 3457357))) (node (node (lf 14027202705) (lf 113260301844558) (lf 14027202705) (lf 14027202705)) (node (lf 3825639449) (lf 8322416742) (lf 3825639449) (lf 3825639449)) (node (lf 909421) (lf 1153029266276384782) (lf 909421) (lf 909421)) (lf 3383707)) (node (node (lf 18143888236565) (lf 98967723868206) (lf 18143888236565) (lf 18143888236565)) (node (lf 56630151028807) (lf 1022418280818081818) (lf 56630151028807) (lf 56630151028807)) (node (lf 2023651) (lf 1153025968278323222) (lf 2023651) (lf 2023651)) (lf 12080685108))) (node (node (node (lf 1138823) (lf 10603937820) (lf 1138823) (lf 1138823)) (node (lf 15637749925) (lf 14362001484) (lf 15637749925) (lf 15637749925)) (node (lf 6107586579) (lf 124808529166416) (lf 6107586579) (lf 6107586579)) (node (lf 3162391) (lf 140750106181670) (lf 3162391) (lf 3162391))) (node (node (lf 13624369291) (lf 139646433361948) (lf 13624369291) (lf 13624369291)) (node (lf 8781505959233624260750) (lf 8053899340) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1777825) (lf 103363489021964) (lf 1777825) (lf 1777825)) (node (lf 3342681) (lf 7674737355146901635140) (lf 3342681) (lf 3342681))) (node (node (lf 1220629) (lf 10604118118) (lf 1220629) (lf 1220629)) (node (lf 105016045559963) (lf 1022421578413490188) (lf 105016045559963) (lf 105016045559963)) (node (lf 1859787) (lf 7674539170375017906196) (lf 1859787) (lf 1859787)) (lf 117656670355484)) (node (node (lf 105014032031887) (lf 1026916379263598638) (lf 105014032031887) (lf 105014032031887)) (node (lf 5436416069) (lf 1022425977802244128) (lf 5436416069) (lf 5436416069)) (node (lf 16443547829) (lf 1153011674895384602) (lf 16443547829) (lf 16443547829)) (lf 1106032))) (node (node (node (lf 1220741) (lf 13825064988) (lf 1220741) (lf 1220741)) (node (lf 11745452171) (lf 14362034262) (lf 11745452171) (lf 11745452171)) (node (lf 1761367) (lf 7305550241306580729868) (lf 1761367) (lf 1761367)) (node (lf 3260709) (lf 7674701315354766327856) (lf 3260709) (lf 3260709))) (node (node (lf 9961593105863934074886) (lf 927840489888661556) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 97318323159184) (lf 113258020077646) (lf 97318323159184) (lf 97318323159184)) (node (lf 107598678076773038304280644) (lf 1153002877996924942) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3424615) (lf 1153040265822011472) (lf 3424615) (lf 3424615))) (node (node (lf 963853893275631750) (lf 7600869300864496861228) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 4228341807) (lf 1022424877082640398) (lf 4228341807) (lf 4228341807)) (node (lf 8523751535) (lf 8560027921910960783380) (lf 8523751535) (lf 8523751535)) (lf 113260301967438)) (node (node (lf 3422855203) (lf 95665028546606) (lf 3422855203) (lf 3422855203)) (node (lf 8560262142083443769540) (lf 1022413883576811558) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1040507) (lf 7674584212968361459744) (lf 1040507) (lf 1040507)) (lf 8926396492))) (node (node (node (lf 335897) (lf 7516815388) (lf 335897) (lf 335897)) (node (lf 130304007577741) (lf 917606) (lf 130304007577741) (lf 130304007577741)) (node (lf 972895731106496662) (lf 6125012663782550487052) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 3359035) (lf 1044938479991849016) (lf 3359035) (lf 3359035))) (node (node (lf 5435957263) (lf 102265185566778) (lf 5435957263) (lf 5435957263)) (node (lf 103916265447603) (lf 125352379449434) (lf 103916265447603) (lf 103916265447603)) (node (lf 57731273498665) (lf 1153012773601722382) (lf 57731273498665) (lf 57731273498665)) (lf 3252619)) (node (node (lf 14563877015) (lf 927836089560449068) (lf 14563877015) (lf 14563877015)) (node (lf 175926021586976) (lf 1022435872601735188) (lf 175926021586976) (lf 175926021586976)) (node (lf 13577312605488510795824) (lf 8560145015501272629268) (lf 13577312605488510795824) (lf 13577312605488510795824)) (lf 11543085063)) (node (node (lf 125906229469349) (lf 12080578612) (lf 125906229469349) (lf 125906229469349)) (node (lf 52232238784583) (lf 140749300326448) (lf 52232238784583) (lf 52232238784583)) (node (lf 1153061709118619886) (lf 1044938478381236256) (lf 1153061709118619886) (lf 1153061709118619886)) (lf 1026938371845161046)))) (node (node (node (node (lf 286727) (lf 8053899269) (lf 286727) (lf 286727)) (node (lf 3288670245) (lf 98964368982068) (lf 3288670245) (lf 3288670245)) (node (lf 62127843434569) (lf 1022425980218163268) (lf 62127843434569) (lf 62127843434569)) (node (lf 3293453) (lf 7231952429390097743908) (lf 3293453) (lf 3293453))) (node (node (lf 1006739467) (lf 8053800988) (lf 1006739467) (lf 1006739467)) (node (lf 91277957943850287122169870) (lf 113257751363660) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 12765696389844703002650) (lf 1153011673955860492) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3490127) (lf 140750643232836) (lf 3490127) (lf 3490127))) (node (node (lf 1812111379) (lf 117658348208214) (lf 1812111379) (lf 1812111379)) (node (lf 101716906541208) (lf 8322482288) (lf 101716906541208) (lf 101716906541208)) (node (lf 909387) (lf 1153040261392826382) (lf 909387) (lf 909387)) (lf 3506559)) (node (node (lf 1279039888305635348) (lf 102266258800686) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 118211393167559) (lf 1022425977399590938) (lf 118211393167559) (lf 118211393167559)) (node (lf 1859795) (lf 1153040261929697302) (lf 1859795) (lf 1859795)) (lf 1089612))) (node (node (node (lf 1335435) (lf 11677319196) (lf 1335435) (lf 1335435)) (node (lf 1400875) (lf 917580) (lf 1400875) (lf 1400875)) (node (lf 14430134467) (lf 140754334384208) (lf 14430134467) (lf 14430134467)) (node (lf 3326231) (lf 140748629196838) (lf 3326231) (lf 3326231))) (node (node (lf 42334217805837) (lf 783720903766032428) (lf 42334217805837) (lf 42334217805837)) (node (lf 62125695688745) (lf 139646433427532) (lf 62125695688745) (lf 62125695688745)) (node (lf 17248755921) (lf 855760901323079692) (lf 17248755921) (lf 17248755921)) (node (lf 3473755) (lf 936856480941473860) (lf 3473755) (lf 3473755))) (node (node (lf 10182836929063844724740) (lf 139648580960368) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 9224227824150620029098) (lf 1022435872064864268) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 9224444023323630321834) (lf 6051252713483388846100) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 6845333511)) (node (node (lf 855771900802187406) (lf 7896134300734210031662) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 7047094345) (lf 1044959918857977888) (lf 7047094345) (lf 7047094345)) (node (lf 8121147495) (lf 1153022670011826202) (lf 8121147495) (lf 8121147495)) (lf 1089660))) (node (node (node (lf 188423) (lf 835612) (lf 188423) (lf 188423)) (node (lf 26941055082509) (lf 14362312790) (lf 26941055082509) (lf 26941055082509)) (node (lf 65426915254343) (lf 6051198665889813790732) (lf 65426915254343) (lf 65426915254343)) (node (lf 3260711) (lf 1153029268558086192) (lf 3260711) (lf 3260711))) (node (node (lf 113810124955787) (lf 13825720398) (lf 113810124955787) (lf 113810124955787)) (node (lf 3959840787) (lf 117655261102166) (lf 3959840787) (lf 3959840787)) (node (lf 9003074085041039229124) (lf 1153006176531857422) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3391851) (lf 1153049062452035672) (lf 3391851) (lf 3391851))) (node (node (lf 2214797335) (lf 11543461932) (lf 2214797335) (lf 2214797335)) (node (lf 105015911243935) (lf 1022435872199081998) (lf 105015911243935) (lf 105015911243935)) (node (lf 7449927759) (lf 846773496901402644) (lf 7449927759) (lf 7449927759)) (lf 10604306534)) (node (node (lf 12013838499) (lf 95665028644910) (lf 12013838499) (lf 12013838499)) (node (lf 6107553867) (lf 1022425978204897318) (lf 6107553867) (lf 6107553867)) (node (lf 2056379) (lf 8560036935707285307424) (lf 2056379) (lf 2056379)) (lf 113255738097669))) (node (node (node (lf 1187975) (lf 963883575726948380) (lf 1187975) (lf 1187975)) (node (lf 6936768500368374268044) (lf 983152) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1108003719927611542) (lf 7010456379322219577356) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3506491) (lf 8560145035292481929272) (lf 3506491) (lf 3506491))) (node (node (lf 3288604689) (lf 117658348077132) (lf 3288604689) (lf 3288604689)) (node (lf 99517816152213) (lf 8322416730) (lf 99517816152213) (lf 99517816152213)) (node (lf 66527500755017) (lf 1153018271159943182) (lf 66527500755017) (lf 66527500755017)) (lf 3449251)) (node (node (lf 12416458905) (lf 963864886311043116) (lf 12416458905) (lf 12416458905)) (node (lf 5033730115) (lf 1022405086409916438) (lf 5033730115) (lf 5033730115)) (node (lf 958515) (lf 1153040261795479572) (lf 958515) (lf 958515)) (lf 94566926483500)) (node (node (lf 8412526037914533249156) (lf 98964368621620) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 100949364644900102929465414) (lf 1022424879901212728) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 2105598) (lf 8560145022098342395936) (lf 2105598) (lf 2105598)) (lf 117655797940229)))) (node (node (node (node (lf 548875) (lf 8322482181) (lf 548875) (lf 548875)) (node (lf 7046832169) (lf 117660227125306) (lf 7046832169) (lf 7046832169)) (node (lf 12396576851988690042896) (lf 1044959921273897028) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 3260687) (lf 1153025969217847332) (lf 3260687) (lf 3260687))) (node (node (lf 9597722763) (lf 125351842578460) (lf 9597722763) (lf 9597722763)) (node (lf 97318524477583) (lf 117654589980748) (lf 97318524477583) (lf 97318524477583)) (node (lf 52232909938767) (lf 7674638245168773726220) (lf 52232909938767) (lf 52232909938767)) (node (lf 3342673) (lf 140751985410136) (lf 3342673) (lf 3342673))) (node (node (lf 12013707411) (lf 1144031963700510806) (lf 12013707411) (lf 12013707411)) (node (lf 12416516248) (lf 1022399588180606988) (lf 12416516248) (lf 12416516248)) (node (lf 109412288176133264657432618) (lf 6789077440436839301140) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 10604306460)) (node (node (lf 88521357615255) (lf 125356003328046) (lf 88521357615255) (lf 88521357615255)) (node (lf 963880284776317062) (lf 1044959918455324698) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 2007157) (lf 6493974574551758274586) (lf 2007157) (lf 2007157)) (lf 737285))) (node (node (node (lf 1597603) (lf 95664357097500) (lf 1597603) (lf 1597603)) (node (lf 3154468875) (lf 117661569302606) (lf 3154468875) (lf 3154468875)) (node (lf 1777861) (lf 127558583386206) (lf 1777861) (lf 1777861)) (node (lf 3178785) (lf 7969822198936891752496) (lf 3178785) (lf 3178785))) (node (node (lf 81000834017453136398098436) (lf 94568604172332) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 7583703085) (lf 963883578008715342) (lf 7583703085) (lf 7583703085)) (node (lf 140751985574048) (lf 8560172032700990390284) (lf 140751985574048) (lf 140751985574048)) (node (lf 3318163) (lf 1153049061109858372) (lf 3318163) (lf 3318163))) (node (node (lf 1237015) (lf 7600842279266732589100) (lf 1237015) (lf 1237015)) (node (lf 9224227823600260169882) (lf 1022398488803180558) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7584194605) (lf 846764700808249364) (lf 7584194605) (lf 7584194605)) (lf 94568603549701)) (node (node (lf 2214830105) (lf 927837188803641390) (lf 2214830105) (lf 2214830105)) (node (lf 14564270279) (lf 1022418281489170468) (lf 14564270279) (lf 14564270279)) (node (lf 7986798679) (lf 140750106083354) (lf 7986798679) (lf 7986798679)) (lf 102263507779642))) (node (node (node (lf 1237127) (lf 17046683676) (lf 1237127) (lf 1237127)) (node (lf 103915728511147) (lf 983130) (lf 103915728511147) (lf 103915728511147)) (node (lf 103367511432038939215151174) (lf 846758103201513484) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3457325) (lf 936845485825196080) (lf 3457325) (lf 3457325))) (node (node (lf 7600770206283894702214) (lf 1294438) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 12148170899) (lf 1026938370838528086) (lf 12148170899) (lf 12148170899)) (node (lf 57731273252903) (lf 7674566188674247294990) (lf 57731273252903) (lf 57731273252903)) (lf 3408241)) (node (node (lf 3825410069) (lf 11543707692) (lf 3825410069) (lf 3825410069)) (node (lf 105015844126878) (lf 1022401787740766228) (lf 105015844126878) (lf 105015844126878)) (node (lf 7449731119) (lf 7969822183543728963604) (lf 7449731119) (lf 7449731119)) (lf 10604306552)) (node (node (lf 55528894308389) (lf 95665834098734) (lf 55528894308389) (lf 55528894308389)) (node (lf 44535388921869) (lf 1022418282294476848) (lf 44535388921869) (lf 44535388921869)) (node (lf 208915598884972) (lf 1153018272367902752) (lf 208915598884972) (lf 208915598884972)) (lf 113256543404039))) (node (node (node (lf 1187973) (lf 113257214492700) (lf 1187973) (lf 1187973)) (node (lf 8707709974640019669132) (lf 17046683768) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1549287205854838808) (lf 1153006176397639692) (lf 1549287205854838808) (lf 1549287205854838808)) (node (lf 3547567) (lf 7969885253729721565240) (lf 3547567) (lf 3547567))) (node (node (lf 10805715087) (lf 10604183628) (lf 10805715087) (lf 10805715087)) (node (lf 103915996881045) (lf 139646433460314) (lf 103915996881045) (lf 103915996881045)) (node (lf 66528037642313) (lf 8560117990604973473806) (lf 66528037642313) (lf 66528037642313)) (lf 3375485)) (node (node (lf 50029725442059) (lf 94566053789740) (lf 50029725442059) (lf 50029725442059)) (node (lf 14161600707) (lf 1022425977131155478) (lf 14161600707) (lf 14161600707)) (node (lf 811059) (lf 6789122477532624715798) (lf 811059) (lf 811059)) (lf 963865986695086126)) (node (node (lf 88859811084653856798556166) (lf 963869283149594676) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 131405666967751) (lf 1044959920468590648) (lf 131405666967751) (lf 131405666967751)) (node (lf 3514795) (lf 1153029267484344352) (lf 3514795) (lf 3514795)) (lf 125353251864666)))) (node (node (node (node (lf 1138821) (lf 1294364) (lf 1138821) (lf 1138821)) (node (lf 12416524455) (lf 12483166266) (lf 12416524455) (lf 12416524455)) (node (lf 14027448465) (lf 124807858077766) (lf 14027448465) (lf 14027448465)) (node (lf 3227925) (lf 6789194543922755797030) (lf 3227925) (lf 3227925))) (node (node (lf 10403045515) (lf 8322334748) (lf 10403045515) (lf 10403045515)) (node (lf 8781505959783715651750) (lf 7516930124) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1576312102422495310) (lf 7674674273965792755724) (lf 1576312102422495310) (lf 1576312102422495310)) (node (lf 3211609) (lf 1153030369009254462) (lf 3211609) (lf 3211609))) (node (node (lf 14161207443) (lf 139648580960346) (lf 14161207443) (lf 14161207443)) (node (lf 11585104751532957909018) (lf 1022408384273760268) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1941675) (lf 6493947549655459119124) (lf 1941675) (lf 1941675)) (lf 5100503045)) (node (node (lf 105014166282391) (lf 11677958190) (lf 105014166282391) (lf 105014166282391)) (node (lf 4899528773) (lf 1022418281220735008) (lf 4899528773) (lf 4899528773)) (node (lf 8389566565) (lf 7674566195271317061658) (lf 8389566565) (lf 8389566565)) (lf 15301910628))) (node (node (node (lf 172037) (lf 12080021532) (lf 172037) (lf 172037)) (node (lf 11745468587) (lf 13825343566) (lf 11745468587) (lf 11745468587)) (node (lf 1613973) (lf 5903597691702104670220) (lf 1613973) (lf 1613973)) (node (lf 3326241) (lf 972880885416919088) (lf 3326241) (lf 3326241))) (node (node (lf 94567664820356) (lf 95668115554350) (lf 94567664820356) (lf 94567664820356)) (node (lf 797232803100295312) (lf 113257214591054) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 1859779) (lf 140746884366348) (lf 1859779) (lf 1859779)) (node (lf 3424613) (lf 1153035867104346182) (lf 3424613) (lf 3424613))) (node (node (lf 118208171548823) (lf 783720901215895596) (lf 118208171548823) (lf 118208171548823)) (node (lf 12685099188) (lf 1022408384407977998) (lf 12685099188) (lf 12685099188)) (node (lf 7315497005) (lf 8560009907512451268628) (lf 7315497005) (lf 7315497005)) (lf 1294343)) (node (node (lf 10805829777) (lf 963865985285799982) (lf 10805829777) (lf 10805829777)) (node (lf 15638012101) (lf 936838890701586468) (lf 15638012101) (lf 15638012101)) (node (lf 13872496543863466164312) (lf 140747823890458) (lf 13872496543863466164312) (lf 13872496543863466164312)) (lf 8926216268))) (node (node (node (lf 598023) (lf 113254932774940) (lf 598023) (lf 598023)) (node (lf 103915728511141) (lf 15301738596) (lf 103915728511141) (lf 103915728511141)) (node (lf 119311441649815) (lf 7969660049559096819724) (lf 119311441649815) (lf 119311441649815)) (node (lf 3227955) (lf 140749300285488) (lf 3227955) (lf 3227955))) (node (node (lf 1187857) (lf 17046945918) (lf 1187857) (lf 1187857)) (node (lf 1482805) (lf 1144031961552912470) (lf 1482805) (lf 1482805)) (node (lf 1908841) (lf 6789149494732342476814) (lf 1908841) (lf 1908841)) (lf 3506545)) (node (node (lf 5973155865) (lf 94566053675052) (lf 5973155865) (lf 5973155865)) (node (lf 4228325409) (lf 124807187431444) (lf 4228325409) (lf 4228325409)) (node (lf 62129722695761) (lf 103364025892884) (lf 62129722695761) (lf 62129722695761)) (lf 139648581017726)) (node (node (lf 99517413499043) (lf 113261777895476) (lf 99517413499043) (lf 99517413499043)) (node (lf 12249124496039062568972) (lf 936845486160740400) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 14093884496544902529086) (lf 8560118000500578123808) (lf 14093884496544902529086) (lf 14093884496544902529086)) (lf 113258624155726))) (node (node (node (lf 1253521) (lf 117653784674332) (lf 1253521) (lf 1253521)) (node (lf 26941189349391) (lf 927843783860142138) (lf 26941189349391) (lf 26941189349391)) (node (lf 1777879) (lf 846764700271378444) (lf 1777879) (lf 1777879)) (node (lf 3227975) (lf 8560226100085774745656) (lf 3227975) (lf 3227975))) (node (node (lf 11879456909) (lf 113260301598798) (lf 11879456909) (lf 11879456909)) (node (lf 9002839869819446395028) (lf 125352647983204) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 128108407095464) (lf 1153025967741452302) (lf 128108407095464) (lf 128108407095464)) (lf 3473789)) (node (node (lf 86871821664394) (lf 94566322405420) (lf 86871821664394) (lf 86871821664394)) (node (lf 11953940559313576148996) (lf 1044959918186889238) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 2007267) (lf 7969822184643240591382) (lf 2007267) (lf 2007267)) (lf 95666572230702)) (node (node (lf 92370185240710) (lf 98964368736308) (lf 92370185240710) (lf 92370185240710)) (node (lf 1071971074416656582) (lf 124809066807384) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 3211529) (lf 1153040262600785952) (lf 3211529) (lf 3211529)) (lf 8053800967))))) (node (node (node (node (node (lf 548869) (lf 125352379449351) (lf 548869) (lf 548869)) (node (lf 3288670247) (lf 98964100399156) (lf 3288670247) (lf 3288670247)) (node (lf 1071970524325265550) (lf 1022424880303865918) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 3195149) (lf 846773497975144484) (lf 3195149) (lf 3195149))) (node (node (lf 1646761) (lf 1144031961552699420) (lf 1646761) (lf 1646761)) (node (lf 34637770743823) (lf 1026922977675739194) (lf 34637770743823) (lf 34637770743823)) (node (lf 52232909905947) (lf 1153009474932572172) (lf 52232909905947) (lf 52232909905947)) (node (lf 3490125) (lf 1153049060304551992) (lf 3490125) (lf 3490125))) (node (node (lf 7674638256168252850316) (lf 113260301877326) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 8120639541) (lf 139646433362022) (lf 8120639541) (lf 8120639541)) (node (lf 893027) (lf 7969885230639977381902) (lf 893027) (lf 893027)) (lf 3408255)) (node (node (lf 18143888236557) (lf 810743595539005486) (lf 18143888236557) (lf 18143888236557)) (node (lf 56630687899719) (lf 124807187480602) (lf 56630687899719) (lf 56630687899719)) (node (lf 2023635) (lf 1153029266813255702) (lf 2023635) (lf 2023635)) (lf 98964099989511))) (node (node (node (lf 1204359) (lf 125354929586204) (lf 1204359) (lf 1204359)) (node (lf 12416589993) (lf 737356) (lf 12416589993) (lf 12416589993)) (node (lf 1761491) (lf 1044959922079203408) (lf 1761491) (lf 1761491)) (node (lf 3211543) (lf 1153025969352065062) (lf 3211543) (lf 3211543))) (node (node (lf 7453250302387237781643) (lf 8322482204) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1450033) (lf 8322334796) (lf 1450033) (lf 1450033)) (node (lf 2105553) (lf 1044938477039058956) (lf 2105553) (lf 2105553)) (node (lf 3359067) (lf 891820484667686980) (lf 3359067) (lf 3359067))) (node (node (lf 29139004497941) (lf 10604183654) (lf 29139004497941) (lf 29139004497941)) (node (lf 103916399648939) (lf 1022424876948422668) (lf 103916399648939) (lf 103916399648939)) (node (lf 1859755) (lf 7969687075554907602964) (lf 1859755) (lf 1859755)) (lf 117656804573212)) (node (node (lf 105014031999119) (lf 95664357343278) (lf 105014031999119) (lf 105014031999119)) (node (lf 5973286981) (lf 1022431475360464928) (lf 5973286981) (lf 5973286981)) (node (lf 2007221) (lf 846773497304055834) (lf 2007221) (lf 2007221)) (lf 983045))) (node (node (node (lf 1351813) (lf 14362001436) (lf 1351813) (lf 1351813)) (node (lf 12550758563) (lf 14362132566) (lf 12550758563) (lf 12550758563)) (node (lf 48934106587207) (lf 7674485122781442850828) (lf 48934106587207) (lf 48934106587207)) (node (lf 3309861) (lf 7969849220534656024624) (lf 3309861) (lf 3309861))) (node (node (lf 9961593105863866925062) (lf 98966650683444) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 1466419) (lf 1144027563506401358) (lf 1466419) (lf 1466419)) (node (lf 107598678076773038304280612) (lf 7305586271203111387150) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3457383) (lf 140751447769168) (lf 3457383) (lf 3457383))) (node (node (lf 963857191877664902) (lf 102266124582956) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 8523341883) (lf 1022425976594284558) (lf 8523341883) (lf 8523341883)) (node (lf 7584211023) (lf 1153011674492731412) (lf 7584211023) (lf 7584211023)) (lf 117658348077061)) (node (node (lf 2886000675) (lf 95665565417518) (lf 2886000675) (lf 2886000675)) (node (lf 1663051) (lf 1022418281623388198) (lf 1663051) (lf 1663051)) (node (lf 1007707) (lf 8560027928508030550048) (lf 1007707) (lf 1007707)) (lf 8926462028))) (node (node (node (lf 598041) (lf 8053686300) (lf 598041) (lf 598041)) (node (lf 103915460010125) (lf 983142) (lf 103915460010125) (lf 103915460010125)) (node (lf 1108004270019068054) (lf 6493947545257412608012) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 3391803) (lf 140750106329144) (lf 3391803) (lf 3391803))) (node (node (lf 2214731789) (lf 102265185599546) (lf 2214731789) (lf 2214731789)) (node (lf 101716973740181) (lf 7517028442) (lf 101716973740181) (lf 101716973740181)) (node (lf 66528037642343) (lf 7674638246268285353998) (lf 66528037642343) (lf 66528037642343)) (lf 3375481)) (node (node (lf 10805780629) (lf 9371873825534146887724) (lf 10805780629) (lf 10805780629)) (node (lf 175925618933792) (lf 124804502634516) (lf 175925618933792) (lf 175925618933792)) (node (lf 974965) (lf 1153025968144105492) (lf 974965) (lf 974965)) (lf 94566926204972)) (node (node (lf 125906229502117) (lf 12080611380) (lf 125906229502117) (lf 125906229502117)) (node (lf 44535523106831) (lf 140752723509296) (lf 44535523106831) (lf 44535523106831)) (node (lf 1153061709118619838) (lf 140750106132512) (lf 1153061709118619838) (lf 1153061709118619838)) (lf 117654589980679)))) (node (node (node (node (lf 548871) (lf 8926462054) (lf 548871) (lf 548871)) (node (lf 3825541157) (lf 1144013269855305780) (lf 3825541157) (lf 3825541157)) (node (lf 62127843434513) (lf 1022431477776384068) (lf 62127843434513) (lf 62127843434513)) (node (lf 3162383) (lf 1153022670682914852) (lf 3162383) (lf 3162383))) (node (node (lf 1812045835) (lf 8322236444) (lf 1812045835) (lf 1812045835)) (node (lf 91277957943850287122137102) (lf 113258019799116) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 12765696389844702937114) (lf 1153012773467504652) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3178833) (lf 140750777450566) (lf 3178833) (lf 3178833))) (node (node (lf 1812127763) (lf 117658348290134) (lf 1812127763) (lf 1812127763)) (node (lf 12416614568) (lf 124807724097604) (lf 12416614568) (lf 12416614568)) (node (lf 909355) (lf 140747018584078) (lf 909355) (lf 909355)) (lf 3539327)) (node (node (lf 1279039888305635340) (lf 11677564974) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 118211393151171) (lf 1022431474957811738) (lf 118211393151171) (lf 118211393151171)) (node (lf 1859763) (lf 140747555454998) (lf 1859763) (lf 1859763)) (lf 13825531982))) (node (node (node (lf 1597579) (lf 95662612267036) (lf 1597579) (lf 1597579)) (node (lf 3154485291) (lf 983116) (lf 3154485291) (lf 3154485291)) (node (lf 14430134419) (lf 124809066037336) (lf 14430134419) (lf 14430134419)) (node (lf 3473693) (lf 846777896827027504) (lf 3473693) (lf 3473693))) (node (node (lf 80999653353768227677749252) (lf 94568603811884) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 7583703087) (lf 8412679181188222074958) (lf 7583703087) (lf 7583703087)) (node (lf 14564335777) (lf 8560145011103226118156) (lf 14564335777) (lf 14564335777)) (node (lf 3490139) (lf 8560226106682844512324) (lf 3490139) (lf 3490139))) (node (node (lf 10182836931263069331460) (lf 139648580960376) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 9224227824150620029082) (lf 124803965763596) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 7584194661) (lf 6125039689778361270292) (lf 7584194661) (lf 7584194661)) (lf 8926396444)) (node (node (lf 855771900802154638) (lf 927837186790375470) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 7047159881) (lf 140752723378208) (lf 7047159881) (lf 7047159881)) (node (lf 8121147479) (lf 855787293628678170) (lf 8121147479) (lf 8121147479)) (lf 17046741118))) (node (node (node (lf 319495) (lf 917532) (lf 319495) (lf 319495)) (node (lf 11068532859376786292772) (lf 139652339056726) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 48934106488855) (lf 6124985642184786214924) (lf 48934106488855) (lf 48934106488855)) (node (lf 3309863) (lf 891809489551409200) (lf 3309863) (lf 3309863))) (node (node (lf 113811198697611) (lf 14362591318) (lf 113811198697611) (lf 113811198697611)) (node (lf 11289668610479358230546) (lf 117655797973078) (lf 11289668610479358230546) (lf 11289668610479358230546)) (node (lf 9003074085041039229092) (lf 6125039686479826386958) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3457387) (lf 140753058463838) (lf 3457387) (lf 3457387))) (node (node (lf 3825410071) (lf 125355869110316) (lf 3825410071) (lf 3825410071)) (node (lf 140200551866543) (lf 1044959917650018318) (lf 140200551866543) (lf 140200551866543)) (node (lf 7449927727) (lf 7674638249566820237332) (lf 7449927727) (lf 7449927727)) (lf 10604290160)) (node (node (lf 12013854883) (lf 95665833951278) (lf 12013854883) (lf 12013854883)) (node (lf 13893198019) (lf 936839988602601510) (lf 13893198019) (lf 13893198019)) (node (lf 1711436586065756268) (lf 846773497706709024) (lf 1711436586065756268) (lf 1711436586065756268)) (lf 113255738097671))) (node (node (node (lf 1253511) (lf 113255738097692) (lf 1253511) (lf 1253511)) (node (lf 8707709976289488486564) (lf 1015920) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1777753) (lf 7674539165976971395084) (lf 1777753) (lf 1777753)) (node (lf 3522875) (lf 1153025970560024632) (lf 3522875) (lf 3522875))) (node (node (lf 5436088337) (lf 125354929586252) (lf 5436088337) (lf 5436088337)) (node (lf 103916265447589) (lf 139646433362010) (lf 103916265447589) (lf 103916265447589)) (node (lf 66527500754985) (lf 7305739393590442262542) (lf 66527500754985) (lf 66527500754985)) (lf 3473785)) (node (node (lf 14564139161) (lf 9371909854331165917228) (lf 14564139161) (lf 14564139161)) (node (lf 13356277955) (lf 1022408384944848918) (lf 13356277955) (lf 13356277955)) (node (lf 974947) (lf 140747421237268) (lf 974947) (lf 974947)) (lf 11678031918)) (node (node (lf 8412526040113556504708) (lf 927840485325258804) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 100949364644899552838074382) (lf 1022425979412856888) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 3162371) (lf 1153025968949411872) (lf 3162371) (lf 3162371)) (lf 117656670634070)))) (node (node (node (node (lf 286739) (lf 8926494840) (lf 286739) (lf 286739)) (node (lf 7046897705) (lf 12482986042) (lf 7046897705) (lf 7046897705)) (node (lf 12396716465226540187664) (lf 140752723673156) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 3326223) (lf 1153035864822644772) (lf 3326223) (lf 3326223))) (node (node (lf 10403029131) (lf 125352379449372) (lf 10403029131) (lf 10403029131)) (node (lf 105015240155279) (lf 117655797940300) (lf 105015240155279) (lf 105015240155279)) (node (lf 69825364451415) (lf 1153018271025725452) (lf 69825364451415) (lf 69825364451415)) (node (lf 3424599) (lf 17181409374) (lf 3424599) (lf 3424599))) (node (node (lf 14161191059) (lf 10604118106) (lf 14161191059) (lf 14161191059)) (node (lf 101716906541208) (lf 1022401787203895308) (lf 101716906541208) (lf 101716906541208)) (node (lf 1958125) (lf 846759203250028564) (lf 1958125) (lf 1958125)) (lf 98959536390151)) (node (node (lf 88521357615247) (lf 11677777966) (lf 88521357615247) (lf 88521357615247)) (node (lf 963883583378350214) (lf 1022407286104293408) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 8389599349) (lf 6789122479731647971354) (lf 8389599349) (lf 8389599349)) (lf 1089626))) (node (node (node (lf 7158066364012550996100) (lf 95665028186140) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3959775267) (lf 13825163342) (lf 3959775267) (lf 3959775267)) (node (lf 2007257) (lf 17181728862) (lf 2007257) (lf 2007257)) (node (lf 3211553) (lf 8560118009296671146032) (lf 3211553) (lf 3211553))) (node (node (lf 774698310208405636) (lf 11678236718) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 91882494582086001678942224) (lf 963883578277150798) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 827491) (lf 1153030365653811212) (lf 827491) (lf 827491)) (node (lf 3342687) (lf 7969930297422576746566) (lf 3342687) (lf 3342687))) (node (node (lf 1252013892092182534) (lf 7895990184446622285868) (lf 1252013892092182534) (lf 1252013892092182534)) (node (lf 103916399665325) (lf 1022401787338113038) (lf 103916399665325) (lf 103916399665325)) (node (lf 8389501029) (lf 7010483405318030360596) (lf 8389501029) (lf 8389501029)) (lf 95668115193861)) (node (node (lf 2214830097) (lf 9371873826633658515502) (lf 2214830097) (lf 2214830097)) (node (lf 15638012103) (lf 124807187562532) (lf 15638012103) (lf 15638012103)) (node (lf 17114783959) (lf 1153025968546758682) (lf 17114783959) (lf 17114783959)) (lf 102263642062906))) (node (node (node (lf 1368199) (lf 102259682131996) (lf 1368199) (lf 1368199)) (node (lf 97318390292621) (lf 1015898) (lf 97318390292621) (lf 97318390292621)) (node (lf 103367511432038389123694614) (lf 7010429357724455305228) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 3522861) (lf 1153035865627951152) (lf 3522861) (lf 3522861))) (node (node (lf 7600842263877932630150) (lf 1294448) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 12550824099) (lf 117655261200470) (lf 12550824099) (lf 12550824099)) (node (lf 108203214782563847118798918) (lf 1153009475066789902) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3441009)) (node (node (lf 5972893717) (lf 11543740460) (lf 5972893717) (lf 5972893717)) (node (lf 139650796044462) (lf 1022405086275698708) (lf 139650796044462) (lf 139650796044462)) (node (lf 17114718415) (lf 8560117993903508357140) (lf 17114718415) (lf 17114718415)) (lf 10604216325)) (node (node (lf 88253503491431971867082756) (lf 1144009971320422446) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 44535388872717) (lf 124807187660848) (lf 44535388872717) (lf 44535388872717)) (node (lf 1711436586065756268) (lf 846777895753285664) (lf 1711436586065756268) (lf 1711436586065756268)) (lf 113258624057422))) (node (node (node (lf 1253509) (lf 113257751363612) (lf 1253509) (lf 1253509)) (node (lf 8707709976289488437388) (lf 17046683772) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1549304248486510616) (lf 6125039685380314759180) (lf 1549304248486510616) (lf 1549304248486510616)) (node (lf 3227973) (lf 891813887597920312) (lf 3227973) (lf 3227973))) (node (node (lf 11879456911) (lf 10604216396) (lf 11879456911) (lf 11879456911)) (node (lf 6936804533563976614036) (lf 125352379465828) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 66528037642281) (lf 1153022669206519822) (lf 66528037642281) (lf 66528037642281)) (lf 3391869)) (node (node (lf 50031738724379) (lf 94566322225196) (lf 50031738724379) (lf 50031738724379)) (node (lf 8338874188302428700867) (lf 1022431474689376278) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 679987) (lf 1153011674626949142) (lf 679987) (lf 679987)) (lf 95666437832750)) (node (node (lf 10847144904496058220550) (lf 963869283820683316) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 114912858267791) (lf 140752723574840) (lf 114912858267791) (lf 114912858267791)) (node (lf 3547567) (lf 1153030366995988512) (lf 3547567) (lf 3547567)) (lf 8926396506)))) (node (node (node (node (lf 1204357) (lf 10603823132) (lf 1204357) (lf 1204357)) (node (lf 15637749927) (lf 12483231802) (lf 15637749927) (lf 15637749927)) (node (lf 114912791167120) (lf 1044959921408114758) (lf 114912791167120) (lf 114912791167120)) (node (lf 3277077) (lf 8560081975002093977638) (lf 3277077) (lf 3277077))) (node (node (lf 11476787339) (lf 139646433280028) (lf 11476787339) (lf 11476787339)) (node (lf 8781442908838841073806) (lf 8053801036) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1576329145188270158) (lf 7969822179145682452492) (lf 1576329145188270158) (lf 1576329145188270158)) (node (lf 3227993) (lf 1153035866567475262) (lf 3227993) (lf 3227993))) (node (node (lf 12013756563) (lf 125354929602660) (lf 12013756563) (lf 12013756563)) (node (lf 11585104751532957843482) (lf 1022413881831981068) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1958115) (lf 6789095454835348815892) (lf 1958115) (lf 1958115)) (lf 5100503047)) (node (node (lf 105014166282383) (lf 139649654702126) (lf 105014166282383) (lf 105014166282383)) (node (lf 5436416071) (lf 124807187529760) (lf 5436416071) (lf 5436416071)) (node (lf 8389566517) (lf 7969714100451206758426) (lf 8389566517) (lf 8389566517)) (lf 835589))) (node (node (node (lf 303109) (lf 98962892029980) (lf 303109) (lf 303109)) (node (lf 11611234467) (lf 13825409102) (lf 11611234467) (lf 11611234467)) (node (lf 2007189) (lf 6493893502061884063756) (lf 2007189) (lf 2007189)) (node (lf 3178789) (lf 103365904941104) (lf 3178789) (lf 3178789))) (node (node (lf 1171471) (lf 95668115652654) (lf 1171471) (lf 1171471)) (node (lf 97318457409704) (lf 113257751461966) (lf 97318457409704) (lf 97318457409704)) (node (lf 1859747) (lf 1153049057351761932) (lf 1859747) (lf 1859747)) (node (lf 3457381) (lf 140750776680518) (lf 3457381) (lf 3457381))) (node (node (lf 118208171532435) (lf 783720901484331052) (lf 118208171532435) (lf 118208171532435)) (node (lf 12685099180) (lf 1022413881966198798) (lf 12685099180) (lf 12685099180)) (node (lf 15906676909) (lf 1153009475469443092) (lf 15906676909) (lf 15906676909)) (lf 1294471)) (node (node (lf 88521290481808) (lf 963865985822670894) (lf 88521290481808) (lf 88521290481808)) (node (lf 14564335817) (lf 124805576376356) (lf 14564335817) (lf 14564335817)) (node (lf 13872496543863466164280) (lf 1153049058291286042) (lf 13872496543863466164280) (lf 13872496543863466164280)) (lf 6040420359))) (node (node (node (lf 204817) (lf 117653516156956) (lf 204817) (lf 204817)) (node (lf 97318390243469) (lf 15301804132) (lf 97318390243469) (lf 97318390243469)) (node (lf 118211661586583) (lf 8559955859918876213260) (lf 118211661586583) (lf 118211661586583)) (node (lf 3424565) (lf 1153049059767681072) (lf 3424565) (lf 3424565))) (node (node (lf 1140973581) (lf 927843788423544890) (lf 1140973581) (lf 1140973581)) (node (lf 31339638464533) (lf 117656066654294) (lf 31339638464533) (lf 31339638464533)) (node (lf 62129454243941) (lf 7305658328797149446158) (lf 62129454243941) (lf 62129454243941)) (lf 3539313)) (node (node (lf 10268893333) (lf 94566322110508) (lf 10268893333) (lf 10268893333)) (node (lf 4228259873) (lf 1022424877485293588) (lf 4228259873) (lf 4228259873)) (node (lf 62129454063665) (lf 1044938477575929876) (lf 62129454063665) (lf 62129454063665)) (lf 139648581034110)) (node (node (lf 125905692565667) (lf 117659824472116) (lf 125905692565667) (lf 125905692565667)) (node (lf 1695823) (lf 1022431476434206768) (lf 1695823) (lf 1695823)) (node (lf 115457101795695841518534718) (lf 1153022670414479392) (lf 115457101795695841518534718) (lf 115457101795695841518534718)) (lf 1144027563506122757))) (node (node (node (lf 1384593) (lf 117654589980700) (lf 1384593) (lf 1384593)) (node (lf 34637904994343) (lf 927843785336537146) (lf 34637904994343) (lf 34637904994343)) (node (lf 14564384969) (lf 7010483400919983849484) (lf 14564384969) (lf 14564384969)) (node (lf 3260743) (lf 1153035866164822072) (lf 3260743) (lf 3260743))) (node (node (lf 14026940557) (lf 1026933975342153806) (lf 14026940557) (lf 14026940557)) (node (lf 9002857884217955877012) (lf 1144039658134306916) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 128108407095464) (lf 7305793436785970806798) (lf 128108407095464) (lf 128108407095464)) (lf 3506557)) (node (node (lf 102265185853586) (lf 1144008871808729132) (lf 102265185853586) (lf 102265185853586)) (node (lf 11953940561512800755716) (lf 140752723296278) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 2007251) (lf 8560117995003019984918) (lf 2007251) (lf 2007251)) (lf 95666438078510)) (node (node (lf 95668787273862) (lf 1026919677932896308) (lf 95668787273862) (lf 95668787273862)) (node (lf 936862535504150670) (lf 15235252318) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 3227913) (lf 140748226543648) (lf 3227913) (lf 3227913)) (lf 8926494810))))) (node (node (node (node (node (lf 90119) (lf 125353252061284) (lf 90119) (lf 90119)) (node (lf 3825541159) (lf 98964100481076) (lf 3825541159) (lf 3825541159)) (node (lf 1712209) (lf 1022431477373730878) (lf 1712209) (lf 1712209)) (node (lf 3244301) (lf 7674638258362913259556) (lf 3244301) (lf 3244301))) (node (node (lf 7379454317793767374980) (lf 6845841436) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 34637770711055) (lf 1026922977944174650) (lf 34637770711055) (lf 34637770711055)) (node (lf 52232909840411) (lf 6789140486433576091660) (lf 52232909840411) (lf 52232909840411)) (node (lf 3440975) (lf 140750240579646) (lf 3440975) (lf 3440975))) (node (node (lf 1204243) (lf 1144027565653999694) (lf 1204243) (lf 1204243)) (node (lf 8120639529) (lf 8322482278) (lf 8120639529) (lf 8120639529)) (node (lf 893003) (lf 1153030365788028942) (lf 893003) (lf 893003)) (lf 3441023)) (node (node (lf 15944730714125) (lf 7896017207143898185774) (lf 15944730714125) (lf 15944730714125)) (node (lf 56630687948871) (lf 1022421579353014298) (lf 56630687948871) (lf 56630687948871)) (node (lf 2023603) (lf 7674737329858134196246) (lf 2023603) (lf 2023603)) (lf 98964972994612))) (node (node (node (lf 1335431) (lf 10604036124) (lf 1335431) (lf 1335431)) (node (lf 15637815465) (lf 15301640268) (lf 15637815465) (lf 15637815465)) (node (lf 1728707) (lf 140751447810128) (lf 1728707) (lf 1728707)) (node (lf 3227927) (lf 891803991993270310) (lf 3227927) (lf 3227927))) (node (node (lf 1155085) (lf 139646433427484) (lf 1155085) (lf 1155085)) (node (lf 3288719405) (lf 8322416716) (lf 3288719405) (lf 3288719405)) (node (lf 1712289) (lf 140750105968652) (lf 1712289) (lf 1712289)) (node (lf 3391835) (lf 8560181070686570725444) (lf 3391835) (lf 3391835))) (node (node (lf 83417800140907063963435012) (lf 10604216422) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 103916399648923) (lf 1022425976460066828) (lf 103916399648923) (lf 103916399648923)) (node (lf 2056395) (lf 8559982885914686996500) (lf 2056395) (lf 2056395)) (lf 6040027141)) (node (node (lf 720663361889681550) (lf 95665028431918) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 7047028805) (lf 1022435873407041568) (lf 7047028805) (lf 7047028805)) (node (lf 2023543) (lf 1153018271965249562) (lf 2023543) (lf 2023543)) (lf 1089656))) (node (node (node (lf 1613957) (lf 737308) (lf 1613957) (lf 1613957)) (node (lf 12550758539) (lf 14362214486) (lf 12550758539) (lf 12550758539)) (node (lf 52232775721031) (lf 639588119208902668) (lf 52232775721031) (lf 52232775721031)) (node (lf 3162407) (lf 1153025970023153712) (lf 3162407) (lf 3162407))) (node (node (lf 113811198713999) (lf 12483543098) (lf 113811198713999) (lf 113811198713999)) (node (lf 3959857203) (lf 113258020143182) (lf 3959857203) (lf 3959857203)) (node (lf 128108474179749) (lf 1153003977508569102) (lf 128108474179749) (lf 128108474179749)) (node (lf 3506535) (lf 1153049061915164752) (lf 3506535) (lf 3506535))) (node (node (lf 1253401) (lf 113261241024556) (lf 1253401) (lf 1253401)) (node (lf 8523341871) (lf 936826794463068174) (lf 8523341871) (lf 8523341871)) (node (lf 7584210991) (lf 1153012774004375572) (lf 7584210991) (lf 7584210991)) (lf 117658348478550)) (node (node (lf 3422871587) (lf 1026916380874407982) (lf 3422871587) (lf 3422871587)) (node (lf 5302231115) (lf 124807187578918) (lf 5302231115) (lf 5302231115)) (node (lf 1007675) (lf 1153011675298037792) (lf 1007675) (lf 1007675)) (lf 8926494796))) (node (node (node (lf 598057) (lf 8322121756) (lf 598057) (lf 598057)) (node (lf 130304812884133) (lf 1015910) (lf 130304812884133) (lf 130304812884133)) (node (lf 9076770979996205891734) (lf 6789095450437302304780) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3440955) (lf 7674701319752812838968) (lf 3440955) (lf 3440955))) (node (node (lf 3288473613) (lf 1144016570537721914) (lf 3288473613) (lf 3288473613)) (node (lf 103915996995749) (lf 8322334810) (lf 103915996995749) (lf 103915996995749)) (node (lf 62129454243913) (lf 792711606051405838) (lf 62129454243913) (lf 62129454243913)) (lf 3408249)) (node (node (lf 12416393365) (lf 963864884297777196) (lf 12416393365) (lf 12416393365)) (node (lf 1597507) (lf 1044959918052671508) (lf 1597507) (lf 1597507)) (node (lf 958563) (lf 1153030366190682132) (lf 958563) (lf 958563)) (lf 94566926385196)) (node (node (lf 6641602578041397330052) (lf 139650057355316) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 52232238784527) (lf 140754334122032) (lf 52232238784527) (lf 52232238784527)) (node (lf 1153061709118554302) (lf 7674701306558673305632) (lf 1153061709118554302) (lf 1153061709118554302)) (lf 117656804704342)))) (node (node (node (node (lf 155659) (lf 8053899271) (lf 155659) (lf 155659)) (node (lf 7046766629) (lf 12482871354) (lf 7046766629) (lf 7046766629)) (node (lf 62127843418185) (lf 1022435875822960708) (lf 62127843418185) (lf 62127843418185)) (node (lf 3211535) (lf 140750106165284) (lf 3211535) (lf 3211535))) (node (node (lf 1812062219) (lf 139646433181724) (lf 1812062219) (lf 1812062219)) (node (lf 105015240155307) (lf 1144027563506122828) (lf 105015240155307) (lf 105015240155307)) (node (lf 12765696388194831515674) (lf 6789194529629104635916) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3244369) (lf 1044949475376562256) (lf 3244369) (lf 3244369))) (node (node (lf 10134659219) (lf 117658348355670) (lf 10134659219) (lf 10134659219)) (node (lf 12416614552) (lf 1022395190134030348) (lf 12416614552) (lf 12416614552)) (node (lf 811051) (lf 1153049057485979662) (lf 811051) (lf 811051)) (lf 98964972404743)) (node (node (lf 1279038238836817932) (lf 117659421818926) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 7896134315035445444742) (lf 1022435873004388378) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1728691) (lf 1153049058022850582) (lf 1728691) (lf 1728691)) (lf 14362001413))) (node (node (node (lf 1335443) (lf 927837185984806940) (lf 1335443) (lf 1335443)) (node (lf 3154468899) (lf 1015884) (lf 3154468899) (lf 3154468899)) (node (lf 1728709) (lf 1044959922616074328) (lf 1728709) (lf 1728709)) (node (lf 3490077) (lf 7231952435987167510576) (lf 3490077) (lf 3490077))) (node (node (lf 81000833945388945089052676) (lf 94568604024876) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 62125695688721) (lf 963883576800755790) (lf 62125695688721) (lf 62125695688721)) (node (lf 17248755873) (lf 1153025967607234572) (lf 17248755873) (lf 17248755873)) (node (lf 3539291) (lf 8560262135479863541828) (lf 3539291) (lf 3539291))) (node (node (lf 12147925139) (lf 139648580960380) (lf 12147925139) (lf 12147925139)) (node (lf 9224227824150619963546) (lf 1044959917515800588) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 8389533805) (lf 6493974571253223391252) (lf 8389533805) (lf 8389533805)) (lf 8053293061)) (node (node (lf 855771350710796430) (lf 927837187595681838) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 13490512069) (lf 1022408385884373028) (lf 13490512069) (lf 13490512069)) (node (lf 8523800679) (lf 103364428546074) (lf 8523800679) (lf 8523800679)) (lf 17046683655))) (node (node (node (lf 581639) (lf 983068) (lf 581639) (lf 581639)) (node (lf 90673421184014633310388236) (lf 835674) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 52232641372183) (lf 6493920523659648335884) (lf 52232641372183) (lf 52232641372183)) (node (lf 3162411) (lf 8560181059691454447664) (lf 3162411) (lf 3162411))) (node (node (lf 113811198828687) (lf 1294426) (lf 113811198828687) (lf 113811198828687)) (node (lf 12550840499) (lf 117656066408534) (lf 12550840499) (lf 12550840499)) (node (lf 9003056068993060733092) (lf 6493974567954688507918) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3285391)) (node (node (lf 5972893719) (lf 11543560236) (lf 5972893719) (lf 5972893719)) (node (lf 140200551866527) (lf 140752723230734) (lf 140200551866527) (lf 140200551866527)) (node (lf 8523735119) (lf 1153018271562596372) (lf 8523735119) (lf 8523735119)) (lf 10604306544)) (node (node (lf 8338730055520019054755) (lf 95665834033198) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 13893197963) (lf 1044959919260631078) (lf 13893197963) (lf 13893197963)) (node (lf 1711436586065756268) (lf 7674638256163890004000) (lf 1711436586065756268) (lf 1711436586065756268)) (lf 1026933971449659397))) (node (node (node (lf 1384583) (lf 1026933971449659420) (lf 1384583) (lf 1384583)) (node (lf 8707655931444491223180) (lf 17046683760) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 66526426882073) (lf 7969687071156861091852) (lf 66526426882073) (lf 66526426882073)) (node (lf 3350935) (lf 8560172056890246201400) (lf 3350935) (lf 3350935))) (node (node (lf 5436219409) (lf 10604036172) (lf 5436219409) (lf 5436219409)) (node (lf 103916265447573) (lf 8322482266) (lf 103916265447573) (lf 103916265447573)) (node (lf 66528037642341) (lf 7674674275065304383502) (lf 66528037642341) (lf 66528037642341)) (lf 3187075)) (node (node (lf 1269787) (lf 94564845830188) (lf 1269787) (lf 1269787)) (node (lf 13624713411) (lf 1022418280549646358) (lf 13624713411) (lf 13624713411)) (node (lf 974931) (lf 1153049057888632852) (lf 974931) (lf 974931)) (lf 95666437718062)) (node (node (lf 1368103) (lf 927840487338524724) (lf 1368103) (lf 1368103)) (node (lf 114912858300615) (lf 1022431476971077688) (lf 114912858300615) (lf 114912858300615)) (node (lf 3227907) (lf 7674728328156437577760) (lf 3227907) (lf 3227907)) (lf 117655797940231)))) (node (node (node (node (lf 548883) (lf 95668115193884) (lf 548883) (lf 548883)) (node (lf 11342766245) (lf 125356808634426) (lf 11342766245) (lf 11342766245)) (node (lf 12396716465226405969936) (lf 1022431477910601798) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 3178773) (lf 1153040262869221412) (lf 3178773) (lf 3178773))) (node (node (lf 11476770955) (lf 7517028380) (lf 11476770955) (lf 11476770955)) (node (lf 131404458762415) (lf 1144031961552699468) (lf 131404458762415) (lf 131404458762415)) (node (lf 69825364451407) (lf 846777894411108364) (lf 69825364451407) (lf 69825364451407)) (node (lf 3490135) (lf 140753059151976) (lf 3490135) (lf 3490135))) (node (node (lf 10403111059) (lf 10604183642) (lf 10403111059) (lf 10403111059)) (node (lf 1531963) (lf 1022405085738827788) (lf 1531963) (lf 1531963)) (node (lf 1941731) (lf 1153003977911222292) (lf 1941731) (lf 1941731)) (lf 229383)) (node (node (lf 105014166282395) (lf 11677859886) (lf 105014166282395) (lf 105014166282395)) (node (lf 963883583311200390) (lf 1022408385615937568) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 8121131109) (lf 846764701210902554) (lf 8121131109) (lf 8121131109)) (lf 737287))) (node (node (node (lf 1089541) (lf 95665565057052) (lf 1089541) (lf 1089541)) (node (lf 3959775243) (lf 125358150811726) (lf 3959775243) (lf 3959775243)) (node (lf 1777813) (lf 17181925470) (lf 1777813) (lf 1777813)) (node (lf 3244321) (lf 1153022671488221232) (lf 3244321) (lf 3244321))) (node (node (lf 79174300680324) (lf 927837191353778222) (lf 79174300680324) (lf 79174300680324)) (node (lf 97318524526761) (lf 9371909873022863589454) (lf 97318524526761) (lf 97318524526761)) (node (lf 843875) (lf 1153035863212032012) (lf 843875) (lf 843875)) (node (lf 3514795) (lf 936857580453101638) (lf 3514795) (lf 3514795))) (node (node (lf 10256777027746147745798) (lf 783720899202629676) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 103916332548268) (lf 1022405085873045518) (lf 103916332548268) (lf 103916332548268)) (node (lf 8389501005) (lf 7674566191972782178324) (lf 8389501005) (lf 8389501005)) (lf 1294341)) (node (node (lf 1297054836503805968) (lf 963865983809404974) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 14027399365) (lf 1022424878559035428) (lf 14027399365) (lf 14027399365)) (node (lf 66528306077785) (lf 1153035864151556122) (lf 66528306077785) (lf 66528306077785)) (lf 117656670355532))) (node (node (node (lf 1630343) (lf 102260621656092) (lf 1630343) (lf 1630343)) (node (lf 103915460059301) (lf 17046683738) (lf 103915460059301) (lf 103915460059301)) (node (lf 119311441748167) (lf 7231790286609372577804) (lf 119311441748167) (lf 119311441748167)) (node (lf 3457327) (lf 1153040263674527792) (lf 3457327) (lf 3457327))) (node (node (lf 7600842271574581174406) (lf 1294456) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 12550824083) (lf 117655798071382) (lf 12550824083) (lf 12550824083)) (node (lf 108203214782563847118798886) (lf 7674584203072756809742) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3457393)) (node (node (lf 3825475609) (lf 139649520484396) (lf 3825475609) (lf 3825475609)) (node (lf 139650796044446) (lf 1022408384810631188) (lf 139650796044446) (lf 139650796044446)) (node (lf 17114718383) (lf 1153022669609173012) (lf 17114718383) (lf 17114718383)) (lf 10604290172)) (node (node (lf 88255274414891845003001860) (lf 102266661453876) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12249124497688531386436) (lf 1022424879364341808) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 2089087) (lf 7674674284960909033504) (lf 2089087) (lf 2089087)) (lf 113258624122958))) (node (node (node (lf 1384581) (lf 113258019799068) (lf 1384581) (lf 1384581)) (node (lf 1433647) (lf 102260621803578) (lf 1433647) (lf 1433647)) (node (lf 12691900403601495359512) (lf 6493974566855176880140) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 3260741) (lf 8560181064089500958776) (lf 3260741) (lf 3260741))) (node (node (lf 14026940559) (lf 139648580960332) (lf 14026940559) (lf 14026940559)) (node (lf 9002857885867424759972) (lf 125352647901284) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 15638233288) (lf 140750105985038) (lf 15638233288) (lf 15638233288)) (lf 3416479)) (node (node (lf 102815008776339) (lf 1026915280557473836) (lf 102815008776339) (lf 102815008776339)) (node (lf 1613893) (lf 1022435872735952918) (lf 1613893) (lf 1613893)) (node (lf 111830139851395718072385586) (lf 846773497035620374) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 95666437931054)) (node (node (lf 783718705347707014) (lf 963869284357554228) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 113813078204559) (lf 124807724630084) (lf 113813078204559) (lf 113813078204559)) (node (lf 3383707) (lf 8560226086891635212320) (lf 3383707) (lf 3383707)) (lf 8053800965)))) (node (node (node (node (lf 1335429) (lf 113260301500444) (lf 1335429) (lf 1335429)) (node (lf 11879653541) (lf 12483264570) (lf 11879653541) (lf 11879653541)) (node (lf 6107619411) (lf 140752723689542) (lf 6107619411) (lf 6107619411)) (node (lf 3293461) (lf 1153018272770555942) (lf 3293461) (lf 3293461))) (node (node (lf 13624270987) (lf 8053981212) (lf 13624270987) (lf 13624270987)) (node (lf 8781505959783715651726) (lf 139646433181772) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1777873) (lf 1153022669072302092) (lf 1777873) (lf 1777873)) (node (lf 3277145) (lf 1153040264614051902) (lf 3277145) (lf 3277145))) (node (node (lf 14161240211) (lf 125354929684580) (lf 14161240211) (lf 14161240211)) (node (lf 11585104749883086422042) (lf 1022418279878557708) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1958091) (lf 846761402273316884) (lf 1958091) (lf 1958091)) (lf 113258757996572)) (node (node (lf 87421577519247) (lf 837765196256067630) (lf 87421577519247) (lf 87421577519247)) (node (lf 5973286983) (lf 1022421579755667488) (lf 5973286983) (lf 5973286983)) (node (lf 7852564533) (lf 8560009910810986151962) (lf 7852564533) (lf 7852564533)) (lf 1089638))) (node (node (node (lf 565253) (lf 12482723868) (lf 565253) (lf 565253)) (node (lf 12550774955) (lf 13825441870) (lf 12550774955) (lf 12550774955)) (node (lf 16443285653) (lf 846754804666581004) (lf 16443285653) (lf 16443285653)) (node (lf 3195173) (lf 1044938479454978096) (lf 3195173) (lf 3195173))) (node (node (lf 9961448974183116652550) (lf 95668115734574) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 97318457409680) (lf 113258019897422) (lf 97318457409680) (lf 97318457409680)) (node (lf 1876069) (lf 846758103335731214) (lf 1876069) (lf 1876069)) (node (lf 3359079) (lf 1153049061244076102) (lf 3359079) (lf 3359079))) (node (node (lf 711652314142883974) (lf 9371729710346070769708) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 12685050028) (lf 1022418280012775438) (lf 12685050028) (lf 12685050028)) (node (lf 1957999) (lf 6789140490831622602772) (lf 1957999) (lf 1957999)) (lf 102265185058821)) (node (node (lf 2617548835) (lf 9371909855430677545006) (lf 2617548835) (lf 2617548835)) (node (lf 15638077641) (lf 1044959919126413348) (lf 15638077641) (lf 15638077641)) (node (lf 13872496543863466033208) (lf 6125057710773940551712) (lf 13872496543863466033208) (lf 13872496543863466033208)) (lf 125353251864652))) (node (node (node (lf 335889) (lf 6040420380) (lf 335889) (lf 335889)) (node (lf 103915728511117) (lf 15301836900) (lf 103915728511117) (lf 103915728511117)) (node (lf 135804116066455) (lf 1153002877862707212) (lf 135804116066455) (lf 135804116066455)) (node (lf 3178809) (lf 882808893406216248) (lf 3178809) (lf 3178809))) (node (node (lf 2214731791) (lf 963872585442574394) (lf 2214731791) (lf 2214731791)) (node (lf 11363716797751741530148) (lf 1144031961552978006) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 66527500755045) (lf 7674593210272011567118) (lf 66527500755045) (lf 66527500755045)) (lf 3359091)) (node (node (lf 10805780631) (lf 927836088084054060) (lf 10805780631) (lf 10805780631)) (node (lf 3825606689) (lf 1022425976996937748) (lf 3825606689) (lf 3825606689)) (node (lf 13577312605488510992464) (lf 140750106034196) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 783720902222528556)) (node (node (lf 99517413531813) (lf 12080332852) (lf 99517413531813) (lf 99517413531813)) (node (lf 44535523139655) (lf 124806381682736) (lf 44535523139655) (lf 44535523139655)) (node (lf 141304358953151) (lf 855787294031331360) (lf 141304358953151) (lf 141304358953151)) (lf 1144027563506122759))) (node (node (node (lf 1646737) (lf 117655261069340) (lf 1646737) (lf 1646737)) (node (lf 26941189316623) (lf 963872582892437562) (lf 26941189316623) (lf 26941189316623)) (node (lf 14564384921) (lf 7674566187574735667212) (lf 14564384921) (lf 14564384921)) (node (lf 3342663) (lf 972878680890736696) (lf 3342663) (lf 3342663))) (node (node (lf 11879587985) (lf 113260301697102) (lf 11879587985) (lf 11879587985)) (node (lf 9002857885867424645268) (lf 125352648048740) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 15638003880) (lf 7674728318260832927758) (lf 15638003880) (lf 15638003880)) (lf 3539325)) (node (node (lf 102265185853578) (lf 94566322470956) (lf 102265185853578) (lf 102265185853578)) (node (lf 1026930679425286276) (lf 1022405086678351898) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 2007219) (lf 1153022669743390742) (lf 2007219) (lf 2007219)) (lf 95665565057031)) (node (node (lf 95668720124038) (lf 1026919678603984948) (lf 95668720124038) (lf 95668720124038)) (node (lf 8781587041621250719886) (lf 127558584074344) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 3260681) (lf 1153049058693939232) (lf 3260681) (lf 3260681)) (lf 125353251881060))))) (node (node (node (node (node (lf 155655) (lf 8926396518) (lf 155655) (lf 155655)) (node (lf 7046766631) (lf 1144013269855240244) (lf 7046766631) (lf 7046766631)) (node (lf 62127843434573) (lf 1044959920871243838) (lf 62127843434573) (lf 62127843434573)) (node (lf 3260685) (lf 1153018272636338212) (lf 3260685) (lf 3260685))) (node (node (lf 1138699) (lf 7516930076) (lf 1138699) (lf 1138699)) (node (lf 91277957943850287122169894) (lf 113256543404108) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 12765696389844703002698) (lf 7231862344203410636812) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3457359) (lf 1044942878306795588) (lf 3457359) (lf 3457359))) (node (node (lf 1543675923) (lf 117658348109910) (lf 1543675923) (lf 1543675923)) (node (lf 11511308765289616048152) (lf 139646433427558) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 892971) (lf 1153035863346249742) (lf 892971) (lf 892971)) (lf 3473791)) (node (node (lf 18143888187405) (lf 810743598491795502) (lf 18143888187405) (lf 18143888187405)) (node (lf 98530627489893313900199942) (lf 1022424877887946778) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 2056419) (lf 1153035863883120662) (lf 2056419) (lf 2056419)) (lf 12483338298))) (node (node (node (lf 1204363) (lf 10604216348) (lf 1204363) (lf 1204363)) (node (lf 15637881001) (lf 835660) (lf 15637881001) (lf 15637881001)) (node (lf 1728659) (lf 140752723771472) (lf 1728659) (lf 1728659)) (node (lf 3277079) (lf 1153035864956862502) (lf 3277079) (lf 3277079))) (node (node (lf 24740957921293) (lf 139646433460252) (lf 24740957921293) (lf 24740957921293)) (node (lf 62125695688749) (lf 8322482252) (lf 62125695688749) (lf 62125695688749)) (node (lf 2105505) (lf 7674701295563557027852) (lf 2105505) (lf 2105505)) (node (lf 3440987) (lf 7969930296323065118788) (lf 3440987) (lf 3440987))) (node (node (lf 10182728842672787832836) (lf 10604216432) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 105015911276699) (lf 1022431474018287628) (lf 105015911276699) (lf 105015911276699)) (node (lf 1663147) (lf 1153006176934510612) (lf 1663147) (lf 1663147)) (lf 6040027143)) (node (node (lf 855771900802187414) (lf 95665565302830) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 5973352521) (lf 124805307940896) (lf 5973352521) (lf 5973352521)) (node (lf 8523817079) (lf 846777895350632474) (lf 8523817079) (lf 8523817079)) (lf 983047))) (node (node (node (lf 122887) (lf 15301640220) (lf 122887) (lf 122887)) (node (lf 1417261) (lf 14362280022) (lf 1417261) (lf 1417261)) (node (lf 52232775720983) (lf 1152999579327774732) (lf 52232775720983) (lf 52232775720983)) (node (lf 3227943) (lf 7969876242132420296752) (lf 3227943) (lf 3227943))) (node (node (lf 96217938911371) (lf 1294412) (lf 96217938911371) (lf 96217938911371)) (node (lf 3959840803) (lf 117654590013526) (lf 3959840803) (lf 3959840803)) (node (lf 130307497435301) (lf 846761401870663694) (lf 130307497435301) (lf 130307497435301)) (node (lf 3359083) (lf 140751984640088) (lf 3359083) (lf 3359083))) (node (node (lf 1677910037) (lf 117659287601196) (lf 1677910037) (lf 1677910037)) (node (lf 69823216705583) (lf 1022431474152505358) (lf 69823216705583) (lf 69823216705583)) (node (lf 8523735143) (lf 6789194534027151147028) (lf 8523735143) (lf 8523735143)) (lf 10604306522)) (node (node (lf 11208532131) (lf 9371972905825460846638) (lf 11208532131) (lf 11208532131)) (node (lf 6107537483) (lf 1022424878693253158) (lf 6107537483) (lf 6107537483)) (node (lf 2089211) (lf 6789149504627947126816) (lf 2089211) (lf 2089211)) (lf 963883579015348302))) (node (node (node (lf 79791760605869320014184452) (lf 139646433067036) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 130304812884109) (lf 17046683750) (lf 130304812884109) (lf 130304812884109)) (node (lf 1108004270018969750) (lf 846761401736445964) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 3473723) (lf 7969849224932702535736) (lf 3473723) (lf 3473723))) (node (node (lf 5435957261) (lf 113260301500492) (lf 5435957261) (lf 5435957261)) (node (lf 103915996995733) (lf 139646433280090) (lf 103915996995733) (lf 103915996995733)) (node (lf 62129454243881) (lf 8560081961807954444302) (lf 62129454243881) (lf 62129454243881)) (lf 3424633)) (node (node (lf 14563877013) (lf 963864885774172204) (lf 14563877013) (lf 14563877013)) (node (lf 4765294659) (lf 140752723279892) (lf 4765294659) (lf 4765294659)) (node (lf 958547) (lf 1153035863748902932) (lf 958547) (lf 958547)) (lf 94567060602924)) (node (node (lf 8412490009117514285188) (lf 98964100186164) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 52232104501263) (lf 124807187726392) (lf 52232104501263) (lf 52232104501263)) (node (lf 1148555360443678910) (lf 7969849211738563002400) (lf 1148555360443678910) (lf 1148555360443678910)) (lf 117656804786262)))) (node (node (node (node (lf 286731) (lf 8926494832) (lf 286731) (lf 286731)) (node (lf 3825606697) (lf 113262180548666) (lf 3825606697) (lf 3825606697)) (node (lf 62127843418129) (lf 124807723860036) (lf 62127843418129) (lf 62127843418129)) (node (lf 3244303) (lf 7674701308757696561188) (lf 3244303) (lf 3244303))) (node (node (lf 5033385995) (lf 125351171489820) (lf 5033385995) (lf 5033385995)) (node (lf 105015240155303) (lf 117653784674380) (lf 105015240155303) (lf 105015240155303)) (node (lf 104576584825607806998102042) (lf 846773496364531724) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3260753) (lf 140751448539216) (lf 3260753) (lf 3260753))) (node (node (lf 10403094675) (lf 117658348388438) (lf 10403094675) (lf 10403094675)) (node (lf 101716906541208) (lf 1022398488668962828) (lf 101716906541208) (lf 101716906541208)) (node (lf 614443) (lf 5903633724897170210836) (lf 614443) (lf 614443)) (lf 8926216199)) (node (node (lf 1279039888305586188) (lf 11677679662) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 927851487757353094) (lf 124804905287706) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 9224480056518695862450) (lf 6125039693076896153626) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 14362386518))) (node (node (node (lf 1597587) (lf 95663551791132) (lf 1597587) (lf 1597587)) (node (lf 3959808043) (lf 17046683724) (lf 3959808043) (lf 3959808043)) (node (lf 1728661) (lf 140752723837016) (lf 1728661) (lf 1728661)) (node (lf 3522845) (lf 7674674293757002055728) (lf 3522845) (lf 3522845))) (node (node (lf 81000834017446539126980612) (lf 94568604106796) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 3288702993) (lf 963883577471844430) (lf 3288702993) (lf 3288702993)) (node (lf 17248690337) (lf 7969876222341210996748) (lf 17248690337) (lf 17248690337)) (node (lf 3244383) (lf 1153040265016705092) (lf 3244383) (lf 3244383))) (node (node (lf 810731505810817156) (lf 95669054717996) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 9224218816401005428890) (lf 140752723214348) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 7584194637) (lf 6789122476433113088020) (lf 7584194637) (lf 7584194637)) (lf 8053293063)) (node (node (lf 1318945) (lf 927837188266770478) (lf 1318945) (lf 1318945)) (node (lf 14027399367) (lf 1022413883442593828) (lf 14027399367) (lf 14027399367)) (node (lf 8523800663) (lf 1044938477978583066) (lf 8523800663) (lf 8523800663)) (lf 1026922976333217797))) (node (node (node (lf 1171591) (lf 1015836) (lf 1171591) (lf 1171591)) (node (lf 11068532859376786292748) (lf 917594) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 65427317907479) (lf 6789068428839538032652) (lf 65427317907479) (lf 65427317907479)) (node (lf 3375405) (lf 1153030368069730352) (lf 3375405) (lf 3375405))) (node (node (lf 6420178585566483398790) (lf 15302115428) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 12148170915) (lf 1026938370301657174) (lf 12148170915) (lf 12148170915)) (node (lf 9003074083391570215076) (lf 846764700405596174) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3375473)) (node (node (lf 2214797333) (lf 11543642156) (lf 2214797333) (lf 2214797333)) (node (lf 140200551768223) (lf 140754333843470) (lf 140200551768223) (lf 140200551768223)) (node (lf 8523735087) (lf 846777894947979284) (lf 8523735087) (lf 8523735087)) (lf 10604290168)) (node (node (lf 1351717) (lf 1144009971320356910) (lf 1351717) (lf 1351717)) (node (lf 113263322349706) (lf 140752723427366) (lf 113263322349706) (lf 113263322349706)) (node (lf 208915598884980) (lf 7969786161343779700768) (lf 208915598884980) (lf 208915598884980)) (lf 1026933973664432206))) (node (node (node (lf 1646727) (lf 113256543404060) (lf 1646727) (lf 1646727)) (node (lf 8707709976289488486540) (lf 1015928) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1549304248486510664) (lf 8559982881516640485388) (lf 1549304248486510664) (lf 1549304248486510664)) (node (lf 3522881) (lf 7674737348549831868472) (lf 3522881) (lf 3522881))) (node (node (lf 9731956877) (lf 10604118092) (lf 9731956877) (lf 9731956877)) (node (lf 101716973625493) (lf 139646433427546) (lf 101716973625493) (lf 101716973625493)) (node (lf 62129454227529) (lf 828740403070435342) (lf 62129454227529) (lf 62129454227529)) (lf 3219847)) (node (node (lf 50029725442067) (lf 94565516918828) (lf 50029725442067) (lf 50029725442067)) (node (lf 13624729795) (lf 1022424877619511318) (lf 13624729795) (lf 13624729795)) (node (lf 811091) (lf 1153006177068728342) (lf 811091) (lf 811091)) (lf 927837189676056622)) (node (node (lf 10846892702916925472774) (lf 9371873829932193398836) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 114912858300559) (lf 1022435875017654328) (lf 114912858300559) (lf 114912858300559)) (node (lf 3416479) (lf 8560172043696106668064) (lf 3416479) (lf 3416479)) (lf 117656804851798)))) (node (node (node (node (lf 77978150488493595035746308) (lf 98966650126364) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11879653543) (lf 12483084346) (lf 11879653543) (lf 11879653543)) (node (lf 14027448521) (lf 1022435875957178438) (lf 14027448521) (lf 14027448521)) (node (lf 3195157) (lf 1153049058962374692) (lf 3195157) (lf 3195157))) (node (node (lf 13624254603) (lf 8053899292) (lf 13624254603) (lf 13624254603)) (node (lf 7010555477762724118670) (lf 6845841484) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 69825364418639) (lf 7231952416195958210572) (lf 69825364418639) (lf 69825364418639)) (node (lf 3178841) (lf 882809986878046270) (lf 3178841) (lf 3178841))) (node (node (lf 12013723795) (lf 10604216410) (lf 12013723795) (lf 12013723795)) (node (lf 11585104751532957909034) (lf 1022407284762116108) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1941707) (lf 6125012668180596998164) (lf 1941707) (lf 1941707)) (lf 1105948)) (node (node (lf 88521357582479) (lf 11677925422) (lf 88521357582479) (lf 88521357582479)) (node (lf 1646665) (lf 1022413883174158368) (lf 1646665) (lf 1646665)) (node (lf 8121131061) (lf 7010483408616565243930) (lf 8121131061) (lf 8121131061)) (lf 1106010))) (node (node (node (lf 106501) (lf 95665833492508) (lf 106501) (lf 106501)) (node (lf 90067113590792198824411146) (lf 13825261646) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 2007237) (lf 140753059471464) (lf 2007237) (lf 2007237)) (node (lf 3277089) (lf 936852088397889584) (lf 3277089) (lf 3277089))) (node (node (lf 94567463469188) (lf 963865988372807726) (lf 94567463469188) (lf 94567463469188)) (node (lf 97318524526737) (lf 113256543502414) (lf 97318524526737) (lf 97318524526737)) (node (lf 1876195) (lf 1153040261258608652) (lf 1876195) (lf 1876195)) (node (lf 3391845) (lf 8560226107782356140102) (lf 3391845) (lf 3391845))) (node (node (lf 1252047977019793414) (lf 783720900679024684) (lf 1252047977019793414) (lf 1252047977019793414)) (node (lf 103916332548268) (lf 1022407284896333838) (lf 103916332548268) (lf 103916332548268)) (node (lf 8389500973) (lf 7969714097152671875092) (lf 8389500973) (lf 8389500973)) (lf 1294469)) (node (node (lf 10805829785) (lf 963865984614711342) (lf 10805829785) (lf 10805829785)) (node (lf 14564270277) (lf 936838889090973732) (lf 14564270277) (lf 14564270277)) (node (lf 66527500640313) (lf 1153040262198132762) (lf 66527500640313) (lf 66527500640313)) (lf 6040420357))) (node (node (node (lf 204807) (lf 102262634922012) (lf 204807) (lf 204807)) (node (lf 103915460059277) (lf 15301656676) (lf 103915460059277) (lf 103915460059277)) (node (lf 135804250415303) (lf 7674512144379207122956) (lf 135804250415303) (lf 135804250415303)) (node (lf 3309873) (lf 1044931877553291312) (lf 3309873) (lf 3309873))) (node (node (lf 7600842271574514024582) (lf 1294460) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 837768498751226002) (lf 117656066588758) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 108203214782563297027211302) (lf 1153011674090078222) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3482023)) (node (node (lf 5972959257) (lf 94565516804140) (lf 5972959257) (lf 5972959257)) (node (lf 4228325425) (lf 1022418280415428628) (lf 4228325425) (lf 4228325425)) (node (lf 16040714415) (lf 855787293226024980) (lf 16040714415) (lf 16040714415)) (lf 10604306556)) (node (node (lf 88255274414894044227608580) (lf 12080218164) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 12249124497688531386380) (lf 1022425978875985968) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 14093884496544902529118) (lf 7969822190140798730272) (lf 14093884496544902529118) (lf 14093884496544902529118)) (lf 113257751363591))) (node (node (node (lf 1646725) (lf 1144027563506122780) (lf 1646725) (lf 1646725)) (node (lf 26941189349415) (lf 102262635069498) (lf 26941189349415) (lf 26941189349415)) (node (lf 1549304248486395928) (lf 6789122472035066576908) (lf 1549304248486395928) (lf 1549304248486395928)) (node (lf 3342661) (lf 936849883871707192) (lf 3342661) (lf 3342661))) (node (node (lf 10805715085) (lf 963883580558852174) (lf 10805715085) (lf 10805715085)) (node (lf 9002857885867424759956) (lf 1144039658134224996) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 15638233256) (lf 7231979438893234110478) (lf 15638233256) (lf 15638233256)) (lf 3441021)) (node (node (lf 102815008776331) (lf 94565517017132) (lf 102815008776331) (lf 102815008776331)) (node (lf 11953832472922519257092) (lf 124804636852246) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 2023669) (lf 1153018271696814102) (lf 2023669) (lf 2023669)) (lf 95666438012974)) (node (node (lf 783718705347707014) (lf 98963563429940) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 131405532684431) (lf 124808529936464) (lf 131405532684431) (lf 131405532684431)) (node (lf 3178761) (lf 1153035864554209312) (lf 3178761) (lf 3178761)) (lf 8926462042)))) (node (node (node (node (lf 1597573) (lf 117658348077084) (lf 1597573) (lf 1597573)) (node (lf 12416524453) (lf 139650460008506) (lf 12416524453) (lf 12416524453)) (node (lf 6107586627) (lf 1022435876628267088) (lf 6107586627) (lf 6107586627)) (node (lf 3326229) (lf 8560118003799113007142) (lf 3326229) (lf 3326229))) (node (node (lf 11476885643) (lf 8322416668) (lf 11476885643) (lf 11476885643)) (node (lf 8781505959783715618958) (lf 125352647884876) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 2105561) (lf 855787292689154060) (lf 2105561) (lf 2105561)) (node (lf 3293529) (lf 140750239809598) (lf 3293529) (lf 3293529))) (node (node (lf 7748434236364146507923) (lf 125354929750116) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105016045559987) (lf 124807187365900) (lf 105016045559987) (lf 105016045559987)) (node (lf 1958059) (lf 7010456383720266088468) (lf 1958059) (lf 1958059)) (lf 117653515763717)) (node (node (lf 105014032031895) (lf 95663552036910) (lf 105014032031895) (lf 105014032031895)) (node (lf 7047028807) (lf 1022424878290599968) (lf 7047028807) (lf 7047028807)) (node (lf 2007269) (lf 1153009475872096282) (lf 2007269) (lf 2007269)) (lf 1089648))) (node (node (node (lf 1155205) (lf 622620) (lf 1155205) (lf 1155205)) (node (lf 12550791339) (lf 139651802185806) (lf 12550791339) (lf 12550791339)) (node (lf 1098997070428668052) (lf 7010402336126691033100) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 3227941) (lf 140750106263600) (lf 3227941) (lf 3227941))) (node (node (lf 9961593089371192508422) (lf 12080889908) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 97318457376912) (lf 113258019995726) (lf 97318457376912) (lf 97318457376912)) (node (lf 57731139018789) (lf 7674512145478718750734) (lf 57731139018789) (lf 57731139018789)) (node (lf 3408231) (lf 8560262142076933308496) (lf 3408231) (lf 3408231))) (node (node (lf 7895918115861830975622) (lf 810742496027377708) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1564735) (lf 124807187382286) (lf 1564735) (lf 1564735)) (node (lf 7584211047) (lf 7231862348601457147924) (lf 7584211047) (lf 7584211047)) (lf 10604306508)) (node (node (lf 2885984291) (lf 95664357457966) (lf 2885984291) (lf 2885984291)) (node (lf 15638143177) (lf 140752723410980) (lf 15638143177) (lf 15638143177)) (node (lf 1024123) (lf 6493992592248802672672) (lf 1024123) (lf 1024123)) (lf 8926314572))) (node (node (node (lf 598033) (lf 6845726748) (lf 598033) (lf 598033)) (node (lf 130304812916909) (lf 139653278580836) (lf 130304812916909) (lf 130304812916909)) (node (lf 1108004270019068102) (lf 1153003977374351372) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 3277113) (lf 936852088934760504) (lf 3277113) (lf 3277113))) (node (node (lf 3288473615) (lf 102265185321018) (lf 3288473615) (lf 3288473615)) (node (lf 11363716797751741530132) (lf 125351842578522) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 57731273498697) (lf 7969741115451901263886) (lf 57731273498697) (lf 57731273498697)) (lf 3424627)) (node (node (lf 12416393367) (lf 927836089292013612) (lf 12416393367) (lf 12416393367)) (node (lf 175926021652528) (lf 1022431474555158548) (lf 175926021652528) (lf 175926021652528)) (node (lf 13577312605488510992432) (lf 7674701299961603538964) (lf 13577312605488510992432) (lf 13577312605488510992432)) (lf 11543085061)) (node (node (lf 125905692598437) (lf 12080513076) (lf 125905692598437) (lf 125905692598437)) (node (lf 44535523139599) (lf 1044959919931719728) (lf 44535523139599) (lf 44535523139599)) (node (lf 141304358887615) (lf 972880884343177248) (lf 141304358887615) (lf 141304358887615)) (lf 117656670388310))) (node (node (node (lf 1384601) (lf 117655797940252) (lf 1384601) (lf 1384601)) (node (lf 61026184060967) (lf 102262098313274) (lf 61026184060967) (lf 61026184060967)) (node (lf 1777865) (lf 7969714092754625363980) (lf 1777865) (lf 1777865)) (node (lf 3375437) (lf 1153040264211398712) (lf 3375437) (lf 3375437))) (node (node (lf 14027071633) (lf 113260301779022) (lf 14027071633) (lf 14027071633)) (node (lf 1515577) (lf 1144039658134372452) (lf 1515577) (lf 1515577)) (node (lf 128108407095464) (lf 882783598598979598) (lf 128108407095464) (lf 128108407095464)) (lf 3359103)) (node (node (lf 102264984453258) (lf 1144008871808794668) (lf 102264984453258) (lf 102264984453258)) (node (lf 1630279) (lf 1022413882771505178) (lf 1630279) (lf 1630279)) (node (lf 2056439) (lf 140750106050582) (lf 2056439) (lf 2056439)) (lf 95666438111278)) (node (node (lf 1384489) (lf 1026919679140855860) (lf 1384489) (lf 1384489)) (node (lf 1071971074416656526) (lf 17181728956) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 3293449) (lf 7674593222366639472676) (lf 3293449) (lf 3293449)) (lf 125353251962980))))))
set_option maxRecDepth 524288 in
private def p21964 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3d0a17ec05505f93c662ab8f189e5b15347964f098b923c226fac2151be93bf60208efc9dff010477f4eed844e3bb2778c0931de107de02981f683f3014c0fc41fd80a607f21c8c05507210e5602a8394871f01541c7438d80aa0e321c9c0550725178e2e385e28bcb171c2f245e18b8e17822f3c5c70bcd07ee02981fa83cf010c0f343318b920cc205bc03f016d02d601f80b4839b12ec0e6437389720dca097c041025d034e02780d281af013c06b413f80a204fa0a0c0510281050e028814281ab013c06a40cf809e033a068c04f01a102e601f80b8827b014409e44cb896e132a266c4b70999079602181e483d3010c0f441eb808607aa1bec04506f90ca62e4832886571724195432d8b920cb2197c5c9065d133e25b84ce95e316fc5784025808600927a0c0531e8117ae2f580169f2f03b47cac39b0e1124ee7ca82ab056224ea7cac9cd054a25e21b8c39109720dc42c74f938b1e047c7c64f918a460914121858f1f1f10a421580329f1b148c29080a31e5d3e2e6f18e6306ba38fa7c4c36f071d2bc62e185c115e13e1e02a84609f0b33e413e8e229f0735540c08da88dbf00ac1e686de9daf108c21f4de9879a0324051402580da00940f44d9f8042008c0bc45d38b7e174a6cac5990a6617362df85cc8ca31b5c3284d919c1a357416d8e629b1f06145be4d2d9b2234b40c28c748b9f16fc2e74d2b845e3b5a639cd8f18e606146954d6184a214a2655cd3b190606146cf46878dae1a1a63cc4930bad319e6b08cab030e37a2330c66118f206146ca46618302061c63345d38ba619827c0c6fd1eff17cc1af445588aa163a7bec1931df13dee32a86669ee308045e646bb9ee2019a058c0671ee202c2305c6d70d7502fe02386ed0c1602fa7bcc047017d3dde2a384d28bf71b842fd80668c731a440da866d0c711c26209870900cd3d860338f6103a53dd635c86e90ded3dce22c81aa9ecf1a5c310c6ed0c411bbe0da8f670c49185e37786169ee33d8c2fc4f0b820e04d2301cf0b0c051b7e1c884028aeb1ba436f85749edf183c34dc6e10d353db63188f6b8dda182a7b4c69b1ecf1b8431a4f65868628727b1c6ef0c053d8631e85f89ebf11dc2fec0670bfa1a727aec2ed06711c2638485fa9eb71a6c384c6e10d191aae02782a08c7f1b8431f45db82d602120bec5af0926107424486ab0d6a19a4384831b0a16176a0bdc17d004e05ea7acc20903a53d5e29b85d08d271ba434946898d6a1a22335c6710cd51b0e36b86c29eab3b943784f17896a3c5a7a9c38509a53d4611183129e9f17f40334f15844213f2351c4790d451bfe2e4834b0bc917d62fa85d68d9715042eb45118d961442379c5b30bc117be2f786f28d4b101c2b045f58b861bfc38185f50bde1bc43528f150a0a1742790c5c3078e14d47904f4d847e14a27a5c5c9047e0d2c2aa85e70b0a0cc27a4c0cd07fd1a8e211846288cf172411f834b0aaa0ca42c285e6884f1c043514425884a109c01942bd8b920d342f342bb857a01ec15d446188ce160c2304f47879a0f2c01945cb8b82172c78785d98b8216b42a385d89e8b089427d44d7896a135a7a1c21b042a132a7a0c4bb03ed1b1e2fa86c70a213cfe28886f10e021b1a2f8c5f10d553cf629a8f3b892a170479c85cb0de217d435186ff0e153ce624a83c90a9a17042b185670bae3b8c2434f378dea1a92771cee30d493cd601781789e670ac42af4f3189b61352382c6c10e093cbe25c84bb00653cb62d784970bad1a0636b86809e5714c420383c501520f5a794c40507fd3c9e2af8f258de61bd43684f239d9e1b3a790c7030bde1a9437f85f50de2172c2b384869e3f150478ec5c10bb13c6e6f58d63030e32b278cc0cd047e0d2414e4dc3896e14ec6e14f0f9e1e1bfa360c6e90d810c3618685109e2f0e1426b4f158b86121c2b385ce8baf17042eb4f13880a157233fc48707ae1a8c380867e9e231a8c787c7010de1195636b86548bfb1b342fe42fd86d60e3a179c043042a071c0f4428f85e615f417e41f580a6085c14781f4816700fc12e80b29e1b185c785c6ef0c65044e08981110b1d3c26166832887e30ebc1f8841a9e0f16142c6845e9e0b01040b280849beb071c0f34def842e08541354ded9bda37bc1d08df49e072e841cd8ba29bdb0ea41d28dec9b87172411e85289b7b36f46e482011b8536f6103820d1b793bee0298efa9b7f08441068dbe9e03014c10c80849dff043c0974efd821e05940974efb83f200c41c84ef982d206ea77bc0550766021277acdfd0ab637da779c25d05813bc61318eea9ddf043c177812e9ddb0ef427e4eeb807e02ca31ec6ef0c793ba610a8053038e07e236ec053042e07ea2e9c5f50de2174a332c3bd0109140e28185d30de217d433086dd062e14342ba45038a06141c2ba83170dbe1ba43324ee78aae100a772c7010cc13b8e2f787029dc30e2c0194edf859a0bea264c4b709913b7631286e10c1d1c2e2e0854d0792175c2b684868cdf1c2c1b085f38be619ba76dc5d10a0e0c5a76ac3190ad23b5276cc7030cc71bd43314ed7858a0c5a76ac31b0a0e1732769c3b909f93b462e086a30d4a17d42f786f10e06172c28085d68d93182c376868a861b1bd4364430b861a01fc18545bd8b2e0c0c2de4ecf8e021bfa766c0a9031513de03c807f058113d627a808309ed) (ReplayFast.packedGroup 6 0x16bc24346d7896a1b5a84ccf110919425e2e68f111e1542562a982bca1273e8c7928f32a12317347dc85b8a11f37346f283571ba942361bf840507f1422e34786f0a1131be4348855c98f316bc63c50878b721b8c26950858aa60fe27dac5bb0cfa1b4a125c2b104953cce2988f3288fb06dc23e84b08c9f1b1c32746d983723ed2341c6830db1420e2a085a709da3c8c78e46e58a5a1742350c4ed098616ec35086e48db7194c36d4fed8a763fb2791cf230ab9420616d81d2a0ff050408cc119022e163a83ec09101de02d200ac015001a0f8c7bc83870c97192c309507b81e2064c0dd5079a0da17b283bc107025118e60758639082141d61698243065d41ce29d84caa0e318d40da506f82be0864187506d8c4204ca322c03701ce17b2200c1090302049a1fdc3fb08010ace2fc8645056541ae1a28341143d07c60f8863aa00f01fc80350698266004c0f7506787660e4a832c555069e1792831c55b1d9541862ff81eea0bf0efc27e416b82d60c4205fc08d017d41761cf85faa0b7020c15f50598a5a3fc282bc5170a4e09aa08dc11b01260c940bf41f18bfe07c282ac6190c1d414e08d858ea0a3041c093461d898a13fa304c06300be01940e986010c3a1824827c125001a02aa826c4590281412e0848185024d412604980b4a08f02247bc80ad1ec61832822c125201e04d2821c09101de034276ccf1d1db20c5a770cf8f204a117c09d8ee0a08308740f44f279e4e173281fc21f03cd40f60a490312077042c3078625026940e67a780670c4e192c09a8015070d035e24980d6a06f168c212843e9eeb3dd4260503581be03746e6503382ca0bb41895031811a3de2666c0eb01c23332723c3a70742391a69fc039007a00ec69f502f874e308a816c16505f540ae04080830621408603d9020a05301ec03c83128dd716a42c985bb0dd61b9436185ef09a614042e6502782be0c42812cf8f08c51c162d685d90e0a1ae2811c5850b1a118a810c0790621407e11782888deb0eb437a501d837a074a80dc25b03cd406678785d0831f02a40c750179e1e173a80ac0f70171404e0ae8142a02303c406a500f8c2e188a806c09902f1402e8028a98a013164c2e7500780f20afa1ecc3c707b1401629a85d0a007045409f50018a3e0cc27ffc5a30b1d3ff62d485749ff708e414e49578a6a255a7fcc3250b1d3f6e2f185e50b0a3f6a7fbc09100653fd62a789c882fb05cc0be4ff38b2617327f8c59b0b993fbe0ad813c9fdb078c26549578a6e255a7f5c2cd06551c2e2a8870a9fd309141964fe78b36173a7f2c56f0a213f8e2fd860e9fc3164c7cc4fdf82c2050a7eec21903f53f6e28f83289fb301f41be4fd782d20c427eac2cd05ed3f4e190817a84cb09942944fd182ba04f27e7c1e31f9b14ec2674fcb847a0ca2768c2cd0b1d035e2d38ed08137026c06b4f09847a3c227e4c0951dd53b462c984879da2121c28285090b9a3c3c2eb4fc79d9e121c28485d69f8b3c3c2e64fc386d60e327e0cf37090d3efe1bb865900cd1b8e34786e29f7b08fc1504fbb8132033a7dcc5ef0dc93ede10f83109f6b10642584fb39dde00bc1c74fb1844e13e27d7c59509ba16ea7d6c5f90c8607ba7d5c165025d3ea611f83289f4f026406b4fa5822604ba380c7011d953e8e29b85cc9f4304d431085ec9f3f167c2644f9d81320342379c5550de53e6e2aa85e49f3314d42e64f978b2614d47ab8f959e2217327bbcf5506353d662a986f29eaf10747a9c3c7090d3c2e1e484869de7045409e4eef88c2117c215813c9db7089427e4ed58aa61782342c6850d261142695c0f301a91c2e115851087f714741fd47019d0216dc76346f586d60e42376c04d1f2d1ba60268f94816300dc058467f8b8619fa281c5bf0a051b9e2df8eda8dbf008436f417d8b8a05f2370c5bf1da91b5e2d88f528dab125438546cd8b8a34aa35ec0491e151ae625a8f768d6f00ec7ac46b58b7e3d5a359c1651ddd1ac607c8ef28637171418d44c189661302092c0390249134e25a84d283ab00ec0ea41d38076074a1bbc03d06ed0de601e8378815f00dc05740ab806e02aa056c037015904d60248134826f012409b4133809204ca094c039025102f602380bc8187011c06140c1808e03020f8c04b03e107ce02581f283df012c0f7412b807204aa1bdc03d06f5075e01d81d6824f00e40934387809a0e1a26ac4b509a91a8637a86b68d1f1c0435e46758d9a19d2324c6cd0c91190636686408c0f1b3430346118d9a184233dc6cd0d1d19e6366867a85971b8416540178dc2005a339c6e10ce5191e37086468c4b1b8431246198dc21862338c6e10cf1194e33886528c5f19c431746958d6a1a52341c6b50d0518b635a862c8a231b5c28846918dae1b5233ec6e90dcd196e374865a8cef1ba435c466d8cda1aca32cc66d0ced195e33686a08c9b19b4348464b8cda19f2322c6b10cad190e358864a8c031ac432142378dda08da2f5c6ed0bd517fe37686448597196416542378c9a08da033c60100cd17e62ff80668bef17e403345ed8bee019a00bc5ed002d3cc629f84b51e610c5e2e283168633171418c431d8b8a0c722e8c5bf0ba1122e2e1848a891f170c24744878b86121a244c5c3091112362e1848c898712cc2614f8980aa3e2237fc5550dfd1bce2e386f2816703e40594f43896e)) (q (ReplayFast.packedGroup 6 0x3f0a17ec3ad05f937d60218df4a2ff155c06682a09f030aac7c0905885a30b448bf461f82a6187a8cbc66b0dfa173a8cacee5062d464e24a848a9db3141424545db8d861352283c5010a0e3b62239c2230bb511be1de8f4480c711bc0318472a3230e9c07685eca07303ec05c40038b3e1332000d0390006000486a518f809205342fd518d87ca03028c5c51707fd45a61119007062119ce1f2841086ef05648b4400b807a19cc2fd800b06ed462607c8eea8d93036c04483e522721b2420851878a3e149c201518581f641228c1c5130a3e09aa8c0c0f501a519961128664813f028404f8528a2ff0b3c019517d8202106a1eac535078e0f52768c5c91da13ee61818d951f723eba8bdc2cf05a23d1a8bcc3c507a945de155855ea2eb0ebc1c74905922224142488918853f3dac3108f79001a04ca14bc29f0a3e0a5a144c545051145ce25a853f0d8d45c60788f9c9dd7024c7755051828e4142829cf4f0d3a11d208ec11d20a545661b39158a2df01fc03d81baa2db00f41d08f4ea2d7023489b5165806e03ac0a49164a0e3417483846038c0602b28b4c5b708ed459e1bc8124a2cb012483c51639e9e18dc0da506d81f602d2139d06d024909a6134851904e518ce31981b4a2c30e442208134a0db41b430a5037804e008c00d802d206d1bbe0c086ee86f30b64185406580ca01841bc50ada15a06d28afc3b30721457607b80b4a2b716cc896515987360e1a8abc2270109411e06d83d307ca411a801c19120054556044915381b63de28a8c1150281453e1d083d3030e217431c849110b545360ce9132a2971044346868b0ce63dac1bb80111ef11d6e76e90308eb31d6c3ac8084a293154c2f2505d809a41728a3c01b004602120e4c1c905ad451600c80210109450e1cd83e10821413e7b1904ea2830db41be513f85da3eaa200c14f08013bf61768efca27b025404b8528a27713141be513987ca3de210ac2850179079610a81e4a26f0f8c7bc51018072440289ac08907a602ba899c161200544c60778eeaa25f00fc07b8084a25b154c2f3512b869e07da837c55320de17921fbc3f507ee14a2894c10905b60492893c07f010213f2892c3b31f1118761dc861c9ed306d47b484708ddf052408586ef0265187e30f8126a24700ac0695121840206f40ea40038cf23d3c0018386a23f06d478681268ccb0404332511d807a0e8c7a7511b811a02f288cc26b04e2445e07c80b4a20f148c25b84bb220e02d403d80f903d209aa88ac44b16f1444e1a48178a2230264797503d81ba40f2883c523220d443e0278069221b0a8415f510b868623125accb5917cd442606e8b46a20f09c4820826ea20b156c5d150eb828e041c09950e78d221aa24ffc4b713f627fc27189fc9ee3439c60883a118452ef68758f711779440e0ab814f16c144067a7861b024d43fe5c18183163d43f607190fb811602aa87ccbe706ba2f4a820c4b70976410287bc0ed01be2d1a87aca5b14c643ce26d8a68a1e30d3c2f34a05940a280a5accb5905b62eca877c0f521db024405a502d861640b418850eb841a081c5d650e9807a00ec5da50e787520e946054f61837a3d82872cb5903022e0a871c0e301d62c9a827c617209d43860798293057d437e010806901694376177821ea1b7059486cc2230621435e0258047167137be04880d297bf37bc0fc489d8ab622725e0cbc117be080c5e64bc18422081c5e050d58c4e04d2869cb9f03022e1a868c893186d420e2959082912712dc44950cf82ba43360cc81baa17304d47b384709127224c85c888f89c613b44474a0589b62812865c183219542be0ad90aea197038c04580ab0c07180c0da50c9873617da10fc4b70976087a863c027016943161f9838ea18712fc5cf50c1829204d285fc04d00922dc285ec35d17a942ee61b8c2f0b6e2fca85cc4b71123225426e8890a16f12dc27a4fed896e12ec11081e8913b09f415943b5876a0df244bc0411fd9224e25b86599126227426d889686f7019c32c837aa16b2fc41ae8bde843f087c0f450b197562fcc1ae8be296ef3064615844b16ed41be0d084028ddb0f8c3764fed821e024c7974efb8a82169c78e47a78b423fb210cc049043233122fec5fd08e11e0e2898519053910f629d84c88433012c670804d1a0a2d3c5a6821903f200b40e5843d08b63bec0a0443d809a34140258ce1043207e4016904d1a123ba466b87a70b3e41bc679843d1a1a0ecc27d443d8b3e01642db8d010f0610f416d8cc0a09b05848264219809633847748cd7009a3414041807f0432342422c90b08433012c670821919e6086c686807f0f4e16dc3c182db198242be086812e8f4f012c670804d1a0a2d3c5a685a3215e116422d8d09039607e410d82191a1a33cc2db87a6a15f012c670804d1a0a3bec857804d21623412857c0830102168c85746758252187e30f865708e101662db84bf1005015e005805700b20de623883790cea1a72859c16108b20ec4858c141005e0e42857c04b19c201346828b4f169a07e401681cb0282116e22d845d0b1d42b6319861702493bee040807f1df542ae10c81f8a15304340ad8140a14f1a6c23841e5838e0792852c0f91dd5428e1698243065142860b1812ea13f133c11084c882cf059c77f4fbb81e23eea84ec051009e06b27ffc4231ffd426e20e9096890f) (q (ReplayFast.packedGroup 6 0x1ae2789cf131e91421e26e9086a53715042d386f90dee1bc4348867d1d9e157c2dd83571df5476627691d89f8f109c7e34ee39dc64a2294cc54714c94a5e07c9048a52b0a8c14e5293845e47fa491c4db12454a460b6848e9e4b3c947cc51fda3fa1572947cf110b9d4a3619f8f08a12316a429684e321214a2e29684d521161732944c54d092a175a943c6f90d2245da57ec4e309b62bf2942c3f925070ec41c8528185561a927cac5350ada158c7ca8f52a2af03f41604f259e4a48527e0c3bd22ad19fe1e38fc08b2f0c0c2cb85ba8a7314e4054867ea4ff0ac4352527d8b5e1b2a84bc41d0922425a773c0cd1e923b9c20b8390a4f70f242a68fc0a4f3167c26552778bde174293ac38907f53d861008f60a0d318943239068a4e7022405e527184ba4622937c04b1e9d0ede1db8045009e03cc239526d82c63bfa735c35b1cd549ae20e84911e1543f635d90fca4d30f1c28841f1840207c291cc4b72471488e2c592228053090c014467381c219ca8c6c0e1231900561cd8014a45716b491552678b66178a8e8c52d23a141e60259078a4cb137457d5263a43603cc0d549fd89c613744fe5045820e411218bc22f062d1a9629786a4a4c34504201525f86d60df221ec59f087949762a0855ca173053485c525b88160fa2900c53524014966211847908c2118c2bb925785fa10fa92ac4e30dad07c60de81f103a9494e0b991c0a4a30f4c301524f84720a6a926c4e30d71492e11582a723993f162838fc4849b08ac153824ca49314b42e6524782be0502922c22f2461490e7748298a483086c0fd523f89c6134a91ec5a70d9548ee2a08c78a47313d461b52378126457291ac0cd0aae3d24293829ca46702ec15052318aa20f1436351ff879247fa917c0cd035548b66f781a8a457151c26b52298e161be2913c6fb1fcd3dde7bb85cea44b08bc18e52238af212dc6fa82f4a4433a4474a85b71cc546862d9858e9dbb3b747bc4e679b9e399a172c2e50b1d2c260ad91a08bd70d1490f42c996120cc2163c2c9058e17ac31d81d2a43f153c78e521d8a8214b47e2521b8356069c04c80d2a02f153c1a290171e3910a6231846108520e3a7a6c5c70aaa3d3282dc07d20b548261a685e29f030c0c7c046ada4120cc215ec5b3057909ce083814704e504761a7912c813f027c08e46538ca61ab290cc97509ba25da8dbc2ab236d485e2d990f0a42b0aac2a28560a42716cc22f50f18aaa43c2856c1812159484625a8549079214427fec4b51ff9483e1ae8da6a41b08ac15291cca4170eac8295209847a0cf2865c157219514362868571062d481e198832d059a0cf2902c3a90821480e16691a48517012c023828aa4030f1428851ff8aa214428fec3e109a5479e818815523cd47ee29f84e323da0d5c2af51f98a4e09b2324c1ef0c92189a0e2c1c520c246428e3c53f238d47de45782a5117947d61bf84d6a3e70f1c1eb51f1869a234a26ac53f09c616a426a51ef8a5a3fca301c08b01c6060c30150ad8212053c8564f0d9e1a06d28f6c4e30b5216ea8f5c4e3144d47a627191769283101c4a051e787523f8a8f2c341045e0c6a8f1c48d0a1e0c6a8f0c54323b1477e049817ea3bb06540dd51db86ba378236dc6db0ac1047608e817ea3b3101c2ae51d7857624ec715423b859e08ea8cac341133108ee11d9194a3ab145c2938270a3a70ffc1e18510a3a314bc2958a9ea39f40a477c51cd815214e412743cf84460ae21b6c36d079d472e11e82cd06660cba784c3331e1147261e4848e8d4b150c35251c789c6157a4f1c9e314dd409e03d9026961316142f34af996122be426e8b00a38b13b458251c3a00e39c2350c52b0d4147061e3848ca37f44f405a51bd836a3db489c5119a232024c13851bb844a0afa8dcc0f9017146de2a2855e9e6b00ac79a51b380ce19342084e3180fa02040dd493d9c6224f44bd4e4da36629c2347c68f0d9d339e67383e71c9939f627b8e7181fa06ea718c2b1054a273a6e7ce3106ae0d646e74d799cfa35e42268e7095ef138c57b4e319c620d6c6eb51b580a2013c0d551b3860627928d8c101058124f6155893c80530b4c01483308d57014c35544c9a13e13f426451af8b5214fc27184d50dc616ea4f1c30313c546b67a184cb1da6133a8d5c53b04b2132c26783b91db546a618882f8a34f03340d44f498aae3d228d2c23f06920cc27e0cc79083a124c7e08702a347024c05b51a1821a04fa8cfc4ed22ed46762998599098545de2a29176a32b07640e65075805241d2285c6f10a164652014c029005a05e2327c2a70456193c1274fb59f6a157a8cdc029047644627e2cfc51e391b367f88f550d9900060248000a23f053c88f510f80da443a885d10b11b13e462e48f9086e301541b8467f878e19fa339c3a70ce545de2969176a2cb042c8b251078a2a441a00ac0e100293fbe0868feea0bf089c82f437787560dda894c151225145ae070916aa26f038489b513981c244e289ac0e12269420610590809f5f16a47d75199877a3b6a81bc12d206d1876110861ca2770ee489d5131843607e280ec201203943f60c190fc8daf152436b501b843a406a81ac0e1206933360768ccc92af14b44ab46bd828e1af235cc5ad0d711ace02086b28d63088c3584fcf812244c210cc047043137be0778dee8b4316847e74fc3875a) (ReplayFast.packedGroup 6 0x3145b786230d7a41546074299896e12ba062c0c520c22f52062c2991806057c5e3804b0072146c29184b90546080c813829b0346050c09e8027219a3bbc03e80c501e203d41c78b9f181630240a790c89ddf057c14c8c030a46146c15190270536068c0a1813d004e43345e38203009600e425b8eef173e053c7d84eef82be0a6460185230a360a8c813829b034604f401380d1028643345e38203009600e42c090e9181a3bbc0a983f30bee0e9c60550e98a36148425592b4a19b160406c80ed01d203446058b9f07e612ac77750278532300c81380d901ca03a406f8b23173e2d040488199019d409e5e38203204e0a646018bc7009600e425b90cd1f6317dc1cb8a611f623042866c15f029e43345cf44af9f623dc214cc15f178e0a6413d90d917a90a6619f851b0a4641845ea8299095e302c4ca90a5896e156c776c4f5182112be6098bc720c22f54101804b00723bb46088a61214a17dc07484aea14b053c257c4af173d41860af90d8a0ab110425c8447089a30349418c089f5b012c10385f683e72d040f9927320aa0492254cfad216e304460985b709513eb67d68c11096e43d27d6c0fd055e09d48dd42af98260abc0aa8159173e12a62568c0c855f0abc2548205042a3d160258bb521d206f47d644a9896e0e5c6098f4518223dc425492caa08313746084a61872e4b2c1cf865d88b2302231dc58b0af24ae417b9040855f08145308bb5037a11bc5ea9061055d11be07480ed08dd0abe31d82af0cba29845da805b040a454c5cf91211682036c59192d9214a009c18382d905b642845ad52d984ba2fd2890d153173e18ec5308bb5037a0364291858b009e4484123901d21020b645ad8bf502c64b3c19c81bb03360cc2890c04f0c760abc32e8a61176a016c10285230b1644841838bf505b20b6c5ad92cf06620cd2890c29305750abe1578a61842a2f5406f80e516822c8c5fa82631f9d11be5cf8c13095e302a157c1ed06062ed4890901d048e0abc5ea846f1816039c5918a6101c22d02530c091214911be25b846f182213742768a60a2a703740718f8d97ea2d0459180b3812202ca323d0dd043e2d6c16c8187029e049210ad2b917e907ce5a080db014a011c00982151f1a067c0ca8b6f181e2e7c083814916b60e0c307864703e64b645e34383811212e489c915318160f6c1f39175181107ce01b81f325b62fa20f9c6250b02162c2c38579040a07cc2fd8137072e11041c1837118113e360828b870212042c5ad8b6f008201447c652db9dfa2fd296cc215020a029425d805303f242ac969807517d22f547c681950d670d745cf42158a36148c10a82a125a60a7210acb4118064b5c04480db042a183c3238013097607f45e392d916de042c0838b8716b607bc102820117d21acc5da52d99682300c96b8105014a014496c8b871f1a04240208b5aa5b3014460185810a36179c57b876b25920d0c4c452d7897609d414292d6842b12ec05e821504ea4b5e0fe8bc68cdf19bc2ec52d581ba03a459d50f389ba43ca57bc5e9096e13d457b52d389764b4610b81f89623060c58852cf808212ec25c8099021e00ca966c32106712bee296853315f54aee0d1811ea54b12ec89852658b1612dc25d8579254a0bd417b901b25752c0e9668ba095ef30dc57b84b714d24994581502fa05e0eac1d48c1ea05f40bc61643b5896e12e41da52cd972a13445d44bcf979e30da965c3a507563032890cbb522422f1a855c4bb21552f3e5e784d1183946c611191b097e72fcc5d452c982ea05dc7974faba18e3eaa6c7cd8f258f061c0c18b50a58b089495452b7896e12ec95b52c3963e2fd41e98bf6a5832c545cb824917252dfe5bf8b8106ba2df27dcc5a91f71363e6c78b52a57f06440dd4baf8416083c5d752bd86ea10fa22cc4b908b20e425d6cbad097e2f1a861c15d03752fce8618b92977f03241ff4b67977e2fcc16d8b66960f14fc8494aff840a3d3a160c21705812bde57b84ed09b62c1a57bc4b715ee2bfa5f1c55b17c54aee0868f8ca1f343e45cd52b9896e12ec12c92b7843a079a882cba9220a2e5a87ecb9f16462e1c071814f21f9444608a9110a56b11641fc52b39ac635341408cc0879f03f41e752b18a5a3cea957c593202d4ab629b8ff28d5b1ab4195518b8a26462a6e2cb2f16ce061c5d54c899912061c6e240d7883a035a955c5350b26138c8448f98a537341c1f38eb8a123164c848521f9d863aec1f18d0aa09b14b42c9929b1fe50e361d8904d08b200bc1c6519b8a6e0d1480c921e83b714ec0ed919a88d3014402a8468a46711142258d8a87db0ebc1f8841b07da14a28e4c1ed24653cfe2f78fe69e2f061c64f46db8de2109c8e045d3883a4722153c52f0a8a0a9c36d91cc8ae30ebc1c8456b8b623c5a259c4b30a663cfc6ca431d8ba60c72281c56f0aca15ac2b88502a55312dc27d51f38a6a47ca953c22103cd464e169824306613c5e2a48f16890f107424984869fe30f248c94fc58a6a3fc2285c0930065141e2b9856d0ace0d0c2838fc50a161732952c5a30086010417c51a98b4601d4021804100e646a2454c2b111513d567aa8316a54716a45324f6180963d82843c5ab070a152484351d98a864762922c5c524894a8628983f8837f06fc0e94f758a663dd46ca529f82e6287a8b8c19322e14a761bf86b989ba)))) (q (q (ReplayFast.packedGroup 6 0x2fd413181ea8157001c5b781070092002460580c517d205440908039161612dc25d80e70026049416c82db176a18ec1798fed03d62f545e38c111ee2091c2ad80b114b20acc53583d104fe09dc2594013820e012460580c517d2054401c84b90c2a186c3108f4f072e0e6c8b08c08800f002460580c517d2054409080390b1615e401280d10cbe186c0f480071682011c2fb863d01562ed417c82db024a004c0ea883b060e42dc82041d3897612e401f850a8157002460581e9007200940628be902a2001c5a080470bee3d8c068861b00a2048428d8523096e12ec25c80430c762f540e982d9024a0414006810900662e1c0498b230156091c9538df518222f1c14d855b04fa20ca0e9c0c5024218ec5ea804717d2054401c84b709760bcc7f681eb178e3044123889c800f002460581e901a2186c0128051018a2fa40a88039096e12ec0f98bd5000e2ed40219111170e042409282d905e63fb40f58bf5178e304412382631f5a2c8c7b1808a800f034430d81f317aa002460581e9004a01440628be902a200e416d9129024a2e1c0038013222217dc01f863d164609240e941f380a203145f48151024218ec5da82db225204945c381051ea244420f4c0c517d2036407680e101ce03ac5ea8b4116462e7c2548091032e2f1c14880ce81a3002477780d0837b085c1488f4081a300e40048c0b004a03145f4815101a23d3a0a2d07d164503460258bc7018a2fa425b80d105e62ed416d871281a304842c585791dd20be2012c397074e0e6c32e8c0c80130314090858b0af2002417c863b17aa2fa41ae8f44801303145f48009173e42f40048b9f01a22e1c08480c517d2054401281250c361904090863b176a06f40a28b40837b12ec1ac8c0303ea0a4c15d8bc7048e40720a2c009173e03445c3802501ba42b2004c0c517d2002425492d3178d00260de8bb501a22e1c08480c517d2054401281250c36181c5ea8009164609240454009a0722f540de8bb501a22e1c08480c517d2054401281250c36190430b8145048e075c80e9081178e002441d81e9254a30420f4c0c517d2054401c84df08de17da0dec0d1170e04240628be902a20094092861b0c0e048425b84bb0c7607ac5ea824701162c8c1318bf48117022c07280aa804b03445c380c517d205140a88121007216042c4858b0b0e12dc25d84b90af20b6c5da8bf5008618ec0f48fed004a07ac179826317aa020c6088247178e2c8c072804b21f618142fd905d14c230248628f9281a303145f481bd05b20b6c5da8fed01a106f606281210b1615e40de82f9107106f60de8b9f230a2c8c10a80c517d205441008b4104e6065460192d703e509ce0de8b9f053209cc5b7429981fe430a100c0c500862fa40a8804f2222080210ac0c517d2039406d8bd5168212a40c98bc705223eea0dec0c517d2054409081bd01d2038c06e8bd516462d0431d803f24e2013c8888b590403303c5b79055208906f60628be902a200e425d835906ba2fd46018bd5257249c40fa8bb516462f1c16d81bd055e09d415d82470c123d820a2c4b703fe084c60883bd09f103464498c10818b03147b1820101a22f543588b9f028a03a47be814f053218f430b835b18062fd419082151dd63bc41238bb506720b6435b80130249085614c80d117aa1ac45cf8bf506b6300c19080e9028a053c06286171ec6148c28a8b23042a02ac827800d05b2191c13683349efb03ec07a8b231682085404480aa81a3080406881451e8b12945cf4145853208040c391851645034614c80d1164604fe9388bf481a308040628f6301a204fc5a080891e8a02aa09fc1450532031430b804f013204fc5cf814f024a04140838f2f16de3d46039819d027904fe0b481931ce103460a2820102020a6406286170b02162402d80e301b604945cf8b41020a041c0b4819301322dbc068813f09560fcc22f41458402040414c814501c6036c5cf8f7d1681051616c80c51ec63e34055800d1ea2031430b8145024d3e361008f45848e46c214cc2990d6312941004299970e04240628617173e434c0a791668403048401c85890b1612ec25c90ab178e012c777820117aa080c1e78b9f029e0d6c60186b104ea09f45a0804f1e8a0a6401f80ef012200cc95d80ce85333d141e790ab178e08045ea820300960a6401c8b23042a43f27a2c20117aa42ac5e3803900963bbc10183cf173e053c605829906b6300c358827d168209d485285fb0d1a06847d383db08251ac660590a5053217ec30782b3048e08545fa8b231f9e2d0488d8b87095f0c8419d43cf894e304a15cc0f702d2477210ac4b70976091c124903f1769080606290ab178e3bbc14c8f6300720ae45a084af1646022410a8b9f01fa1ac47a280ab048e4adc1e78bb504ea08047c68199094249cc5b78c0d231e183a7a2c169030a47745c346b1842a2e7c07e82b9044642ac28d8523221908562578b2321562f1c777804b053200e40a78215030e2ed41009162895f1ac45fa42b9895e42ac5e380c51dde409c14c8fb1173e053c30b8f631646061c15c82470156003409342b9976a08040798223057209d47a25027843e0bac5fa4fb1a1562f1c7778299176a08047c680390326065c5c38b6f0212051c83c4f8d82d239c2777cc0b01da03840738f8d17a912be0598bf485330e5c14c40c5a156) (ReplayFast.packedGroup 6 0x3ac0ab902f183601340558b2d006e181c8b140ab983601340098007076a308c0758157205e10e45b28039015507d600383b5205e004c25b84b908ca15c40fa84fb185a308c59680eb08722d941be8039075a306c02680ab8bfa17dc1cb8617015610045c844fb800e15c40fa801308ca0ed481784b7097210e427d8bef17da2c745ab80eb00720df41d68beb009a17f42fb844b0c2e2db420080ab170113ee00383b5087213ec2b881f50026119481786090b0d18ee08491008b0f001c21c83b50026161c07583b720fa2c9a27dc4b700722d842db84fa8c1315c40fa84b7008e18242db880321e62032304cb2920fa2d222c3c013000e17dc03386170cae0ddc5b08b29080204dc5c645718a4612dc28a84bb03fe15c41088213041a081c5e88bb11786079c95c8bde8ae307fc25d8bf1040a07e45e641f58026038c01b8465000e0ed481784bb0b0e30b45f88607087215c45b28359216a0c0c603812b03ea186c9378bcc8c0f004c003818708722d922c3c013000e161c303818708722d5a303c0070b0e004c071803708ca142c8388bea8b0f004c2328007076a40bc2c3860708722d82303c01301c600dc00384b7097216dc1c184391ebe01345ae45878026061c44945718e5e3d7a285c4b709720e0a27dc80921e6200227cc39d0bf9138658b90dd1639034602880d088230e9c2088f5b08e1137e03692a8898303a40718b1a8953055c0a48b7488df01340258bc888cb055c1e7c15517dd0ede0759108872f30b488a8c1a828b27fc1cb90f309da280204cc10b2171004e0a284a7000e004c59a8025076a10e45d48ba307522d4c83e8b1501ce119404c815102a62e641db8ba481330f3c5c981bd172a012c5d4820d007601142fb86170132412c5be4099837a2e5402784bb09720264888803316d2041483c4465a0fa2ea41e78523096e145488292c104da25d4879897687a316242c5811f24e22e6a1e7cba9079e2e641da8431174a16dc1e892b917350f468828a68879f087c1758b9a85670bc47f64145800e0acc218851b000e16042908589096e12e41be83ad08be0fe460e8c27185e30cc1f08144872f28144ff4383875a0df213fd0b721a1004e009827f000e0acc1ed82fd096e13d4449833598460f8c60d42b3876a001a157cbcf0fc909fe00982af04fd0a4628d852107fd09fe00383b50176001c28d85210522148428d80bb07fa12dc003827f077213ec05d851b0a46089410d8bd717920a6c13e882c84ff02ec28d852105660ff460d84b704fd0abe00980bb000e146c29084b706fe0abc85b83b507fa308c13fc86f04fe21b2157c01306fe02ec20285210a360ff425b886d10ea1664299886f0b9a1be430584c104ff13744394013800e004c13f8335055d02fe20880bf0d150cd61da8ba301c212dc25c843108722e940128b5306fa054c5d4803900fa0eb45cd80b91742098c12e83e31b7e441437442af962a10e46c7427f8026001c13f8439055d0c1e61b8be3184d0abe00380bb060e0abc1c18521076a146c1fe8335000e0ed421883cf030a2ca4593839716550f3e00383b508622d7c5b18b61072f0f8c0a24383860e10c42c0858908bd0cd6592818516b90c1e1da82b38a36148414842af800e0ed45c580bb17120f8c5c48521000e0ed428d83fd08622e342c0858908be05145c74299841617f213fc0bb000e146c29083b504fe0a461ff82fc84ff001c1488521076a146c05d83fd04fe16042c480070862117c2538c1d185e0516222814485230ed407b8c1918422fec21c8b63007210c40128c2b017230c40a9826304ba2eec5ee82090ab61bb213fc3b507b60bf40044013802602ec003851b0a420ed41ff82fd04fe00260048c2107c6306213fc00708620bf42c4858108be074c100814484e716647ba420196ee0804222844716e1080660b844d16e9074e0ae9002828b12dc5558aad156614cc2cc85cd0df2182c87984c08027004c02380bb000e160428d85210b1212dc5d38b5300720ed41ff8ba305fa03841f28ba11e0610c45d2845f02a611145558aad156614cc2cc8d950df2182c26084db09c21c2209bc4b70972024c7ec80b48157014408a81d2804b12dc25c83b906f9004e21c800680130f941f38c14800f00240038b5b096e10d4606801307563bb2009c013028a302a009c00716b600945c38435181a03145a0810f015610146078013026e2dbc0288897164611c47b78382826f001c5ad8405181a043c00984710d2e188409b4025815608046068273004a05162518c12804b01440038b5b008204347978087181e302c009802501d611c434b869b1ed618d489c81b51682060c0a24273981e08046068b6f20aa042c60984a3181608561d390b88157001c0558b5a8403127c60941f38b0216240f4c05100aa11920eac04f1fed04fe136833c81a3043479740c5809e4b3a058c4b90ae102ae0ab84351819004e607800716b6010428d85210972110482a844516de30240288b09072a2efc7974007818a2fa40038bd5079e1aca004c3cf173d001e0048007018a2fa425d80131646061c0558b9e802703145f484bb002602ae25492d1178d004e0048007027e434a004c0c517d20484107820b17aa18ec5da4007801203145f48151000e2dbc08380ab164602c40928eef002502c60628be9096e12ec16c82db176a)) (q (ReplayFast.packedGroup 6 0xd61548477006a1e7c2a087b90f6a0d9c2d785f4855300d42cf84330f8613ec3de40358f3e00d4154859124910aa601a879f0a820aa433f92490b261fda154c4771f32164c3f540358f3e1bc476780350b22158c23b8f1f068a1e7c2a0801b0ee219fc3b94035877a167c23286f70cfa1be4348879f0a5a150400d80350ee61fdc387830f08de169c220855f0aba16e42dd82a9055a10340ac85fc88cb1e7c2a0867f077a167c2bd85770df21b0c3c7847908be0dfc3d287990d721e721dec6f11d9e1e7c2a0847707790c3e3788ecf0f3e150418743bd877a0c3e18787de877b1e7c2a0867f0f1d0cde1518f18861f31e43c9401b803615c423285a30f120c3c123807300ea0c4c19b83bd007e01147318e5d192a128c1e98e5e803711942d1857d061e091c19e823f003600647d49113065d1196232857108ee1ea43c980d70f1d11de0208045084611e421f430f8ae21e2423285d500ea01dc2da84cf0bd213fc1878601008200fc02284d1197635b424e84a51d9610fc6fe84930846061c390430f80ea01dc2328571099e1e242da84ff0baa17a42d185c108ee161c181830e8b83164423285a71f32035c37b867d0b82180630084dd09da201a300c7ff09c61ff22e0c5a30b22010401f8035008601142688eb11976385c6b685b90b7612941d1820b05b6054c6fe870d01c617f2267c043008a000c2cf84cf09b214ec3b2904d0ed116d602180450b6a167c267853b0ec516d62b8846508de1fcc82687fa8b0f2014276880e8ae31e2423285c1008201143fb8813078e3cf429a87d50ae21fac2118479087e202c2bb8591096a151c2e5845f1f320cfc1bf86f90d861444915822903da45fc3a745718cfe1504534450b8a8219fa27dc595008201143dc87c501ae14cc2e687b50df2108c361843f0aee1efc94e845e89c301247d044d1807e0114260ccbb1d620f4c76244ad859a46a223bc5a30f0911be3f984ed0fe10c3e0398075061e3a0a232c7ab0e6e0104022906521e215dc2c1849f087d11662bb843e889334dc63f81851b35100624f85e087a31e941dec3030f010ede2c6843e876b314469881831a390e5e0aa8d50870703348c3917e86cf1ed424987b88543014c02785270a3a0a82175c3ad24bd0ae60ba82d5234903d607a83af07e6448c1c741f581c245b20eac5c9067102ce0598ea907c63a8a059c3e707ca3a8202fc05b00be2da42538b7a80bf02cc252805f0166001c1ba85890af2128421f40b184ba0cf202fc0b30162017c06c90c702c6162c25b84bb0af2075409782eb20360bd40ebc25d2371017e05980b10a46162c02f82b90126043c77e832902fd017e05980b10b02146c29085890972075c0ea81f5086a0ffc23183950402017c1b380e1183d0d9e5a484ad16990bae87b8b3b01c22f6a02fc05f013107d659980e11715075e06c90c7016102ce058805b016607d40eb805b0162001c1ba84b70976075459a80df172e406c0f38bf3034a233a0fac05b016207d48c28ba283eb02c402d80e101da2cd45cb81d5018a0f420ebc0b1004e41b2059cba301c203b459a8b9701662e6a0eac03f097612e40ea40b183ae02c424e80e700b62e8c2568c26816316042c4846300b602c425284a3175502c605881d701b6039c02d851b0a422e8c5b98c15168e307c22582eb18420fe40fa42eb8a46162c0cd819306622e2c508884302e629020fac05f01b202ac7ce8b8a8163075c06d80e700be001c1ba85890af202c45b98b47183e30840558b8b018a10fa0ebc05b162a129c59740ab888e026202dc0e300b602ac06e8b0d037a2c6487181e7165a07d459284d1000e12dc58f92b9162e12fc52b405b815603ac02d83b701662fda02dc0dd21de016c5a180070156079c5a584bb096e406c59b84bf25a62ce42688a5680b716042c480b100b61274231405b81ba02ac877800703ce2d2c25d84b720362cdc25f80b1075e110402d805f00ba0dd42c4857908b22d2421f847102b60434097869f20720b64300824703ad07d61f984b922e9079e1de92c4826f0d9c1c341338c9204ca055c0e901d64b5426090ef17b50096084911e80270e6c7a74007800e10c40038025015607d41cb80ab026e081c1c181f50026079c85581f483cf018402e81ff096e12ec5aa8b19177a087c0f382d9048e061c1da4137815607d409b821f05d62ff21dad04f0c650e5e09b84b70976406c8558bc0870702ac0fa90dd026f42ac5de40ab800e10e40558b610026440c0fa838308de001c1da8c1f01d640bc2008b8d072e04dc59443978156004c00383b522062d8460f80eb070600e46168c1720ba18d40c381b4815707d400383b5205e0e0c23780ab0026055c17f8439072e112427085fd08ca2d742228b6288cb11bc0ab82ff09c217f44498187164a11145954449800e0ed481781f5070612e425b8439072e11941be807d08de02ac009815705fe146c290813720fa02d41fe8087089200e420085fb17122ccc30791368893055c25b8b5d16a22cc41f1916b0c1e184c34d85fb0c9a11c423b803b0f9a104c22485b50d411196237801302ae001c1da846516be00e42fe44e1807200ec01b84e1161d11be855846e88cb001c1da8c15088a3082200c1810c750e5e00383b5002603641db90ed21c50e0e28580068157001c25b84b90706004c00383b51846) (q (ReplayFast.packedGroup 6 0x82c1078e06800b0e8400245878b0e38fa156c2ad19251cde1048fe28e2708942da470f859a20f42c288190e261c3a395c34110511c8627a83b305fa1322389c34121e220a2387c34310a11c362d78842861305a407f83088ddb08e4374c4b70a7614a2172c5a305c91b9e06d82828d9b054c0ab81591a5d1aee1d581570bf91ae60ab8f68801f3f1c378800e8a73101c29c43719a3e365c0c38c688397072c0fc402f86e200bc1c846b78b5a16bc52146b3830a060c69946b181e60212355c05304360212350cd6b030237ea34fc5450a8614fc4d646978832105c042468b8926125443444c38986377228ec4470a3919de6d28db50ab636ea335c5190a261aaa16bc03d007600dc64340318dba0732017c02f00620b5a2cad145228e05fa261cf171aad110e271801e865716ac360867d1ffa134c22185b885ff0b540ba832a839f165433b867d098616ec0e782ff05e90a9e11582a683ef3d0c0fb42218442089c17c45478a8e19a22fac5470a823fd22b1c2ed215d14760a684751ece0112280c5170a3a44f48ae413385620a944d2400f8ba2173c28085630be9003610190690c1e02f4006800f0265140e1a68fda863315cc18c43df82e63dda1b0c3c721323e621afc17306bd0a1e1a0828686bf479433580410dfa159c2e742878a0608bc2df852d0a8a0aac2e886f90de21bf432a86910a223b942f98289050e48548db91e506c20d7c07083df040e479a342c5c324d114c601b803d1962325c2db8cae849b14c4126465f8a6a197a33cc0fb083519a61a18f1d0e06198c2f785cf0ad21b9a332c4070a55197e01b803d07b119762e88f1124d5193e29d823d0666472c0f19118849b00dc01d824c8117039410186bb011519260fd81fd010600c41c740d18b620e142a484910792107434283e880330064068464780324442320c019259118f600c917a85a300641684473803211ca31dc0190cc918e600c8ee08c670064812460980323e3a303c0191f21181600c8f46884b0064212460180323cba2e0c0191e0116d600c8ef6806700640194085803202122c3cca5049238321a3c997068e286a2b8c5c7234114ae29a8f24858b00ec16244658a8a1192009c04d002512ce2df84b28a0b00ec7b044ff8a56476227dc595210d13462e1929283eb011c0fa44cf8b264a2a09bc399026d010e1e68042895b168c7ea44778b463b4217ac5a305e90bee2d182fa85ef168c17b446f83263eea163c14f229d0b1616282c688cb14c4327440d8a86496a125c5bf240102b62e191fe803b14c4125401180a6443a005c1911fdd00161e9800b0c0a02b400280110039096e12d9188802703ac0094283828e041c226828321a90f466f183591cc50ef619d833d064a0be62d182f8870f001c59083d318090c4e048915c861300647e042838c2219e47bc8011070d09e681c80b504c244f2120c07d00f613f2065c0cd0aae0d247de40b3892e241a03bc3a107523a9203acd5d030e3292039c02b005e05fa038c0711bd60d5c6ed407186ba39aa022c14d0269010e12080cb01450106334866b0be21bf424685050ba100fe1b7915e803b00f41e983a11f7d006e289851f04e1006600d876b003200743c340198f5200641a087a50b2646a41619197062d00d693b86d0803b12b400cc01d09b200640218045006a000c3de403580321f0400e84ed0f85007600c87c1003a00643c087c5003f4a1c82c401d80361db400cc3bd003600643b787d30a8a1f6429a87810086011482c82ab0df21a442af84d90faa467c00187ce8033006c00c8777080e150c3ba801b0efe4aac3bd4019808200d400e807100ee0ef420d80190036034c01f801f008a0e3c05983d3188a0f84620401d877a006c00e801f00ea01dc1f283e3050a07dc1c78e24806b09e4020880f0a6a00d43c0803f008a1b343d8807307ca1d2c1a68ca907a63a5a039c01900e2006c1de80d300e600d41a6874a80e700fc0228cf707a630fa020c2790f0201c403b83bd0836006400d80d300e6010403a8313050632fc16d830919d90a0e13c880f0a6a1e042cd85bf00e201dc1de841b0e960f441408283081a48c43788f98881b006c0388075057e2f621e8c80f0a6a01c403b83bd083600d43c08041007e1b343d8834d0e56329c74d8d5f030e129c6f24313901e14d43c0859b0b7e15440388077077a106c01a80190036034c0218bb719aa1d2c7cc86f90de2480492282830f620d34707427980e201dc1de841b006a006400d80d3003a010c03a840704f20c4c5db8bb919aa1d541e88e0f225637fc15f827d1c090f46297828105061a9491886ce86270c4c00d8071008201d415f82ab1a950c4e3c0801b00e201d416d8313057e0aac717431380e601d418942798a5e1e042df859b0b9a101c297855100e201dc1de841b0032006c069801d00ea1be437886910ac209e45a2923104ee07dc66e4279880e14bc00d801d00ea09e413e923103ee2f2a01ac0350f550ef63cf83bd00360aac3b543bd8f521e7c3c0859b0036416437b867d077a1dec18191ed0ee90ef63c090590dfa17cc37c86910a5a01d40398313003601c415f83db008200fc0229177242a0ea41e88d471c5a32341b1818707a6053c31c4367883a1232187c1870302318a059c0b319fa33fc1f08cfa855b06146d24035806a1ea2154c5a31dbd) (ReplayFast.packedGroup 6 0x2bcc3fe421d85ee3edc17d4001893e000476a91490b0a0d342fb821c8f0f12743ba45f7877e1e0419c421d8002127c8a485f7069a3b542c2878705b2087424e84ef103627f409589308f0f127c00088fb229117de255819b0ee900064fd87b5093a10cc24f87f1086212843c382c70f6a127c25084310fe2127421989fb0f0e281419d824709ea0b64132906513fa1ea436e9263156612743d284f513fa1dac24090d901e617dc0008504940b13d4832834d24c60b1c4feca0512611e1e83285a1095e486c2f2807d0f0d27ee3da849d0866127c3f8843109424194966921b0bca498c03e82410a2624c42648a05058d1ed621884a1093e1b9c24e87b5093e0cec2d08763058f13d432c8eb11d8a37f465d8d6d058e3b2a3b1ccab0ec627f4693421d843a27ea3dac49f06721b9e1a692090bca161480045058f6a361c65a8d671d723b0c3738d0687373a1c1e98ca280031d3c57e8505030e32e46458cb3193a08141cd844d000114166a18d450a0a359257ecc5f030e345257ac52d0a5e2192579c74f0f092ace0d08fa695571f341e648fb869a0ce200fc0f30bee01d400f45f78f4a320c2fb8f631bee37c489a8cd2902b20540c18181189d20264048d2111f63662404c80911f6060c62b4809901234d2530cf7b203d0ff6175914107f9281641281871035280606e80e3188d0e7e07380ed01c230ea1ccc1871925004e0099163073e0e624bac1811b610c3e1878d2c928324c433b8941030225d21accdd106b238d24ffc185194927f60c38c7093f70cec19c825902d60be23cccd8d1aee156c6c3477b8f321dea4bbce531c4e39ec6c38d07001b037c006491b852634aa436c1811ab504460978111106520966498cbb0ab632d2410ccab05e621b448d8d26903b161408f481b9a9a35b42ad8d6681a3207440d8821103e034441249759a9a156c6b649418cee24c40c08d66927f481c19d49359a9a06046d249319dea374248fc33b076a20621e6cdcb123e352205bcfcf0aa60ffc1e680b692470b9c2c7400d8296003248fc187191d20160cf91328f3f423c402879e911f21b448d8d24861f223c18781831899246e0c38c6e90372074203881a91f706040c38c6a8ecb0d5c6e542ffa1460bfc3b248eda1ca2e6a0d3d0a9034d23ae82b83fe91832e9c5d08b691606113452146b180921ac21cfc013073e458a454c25f1ac10cd619a8b4a913b14b432e488f861e346240acc65030e346a00fc01f102921b60c0818318b5208e6c78b15258e2c3c0c08b12902f14ec26444db9a920d746a7401f904e209440b882309b6007a434c2f104d920ee10b81ca90673bfc356833884e31454291827084a7094c1308528897f12fc730482d89223e5a409c5150a4609ba407c10f02fd2036810828e8f3b0d340d540f38f3a03ca405cd39190206146ce4659911e1962132c3b10725095612a82649013061463e48078aaa490a402c35d06b6399201ac0350ac1200e8a881aa8f130ac43c44801928224fa3ffc59f20e50a6e2aa829a8ffb380c71582db1a911fee28b91f88fef27f427689fa86e700cc2128372873f0e941cf8ea08fe7339c72b47f182c245423efc7df1a691fae57e91c515e91f7e6ea82db1b811f66026804b008e336a3d4c25905751dde1df8f148ed700e401e803718a913be3d487d880ef13bc03b83999d6e0e6475546b1809a1dda079c76b1a1e052c69740cf86b60d74734409d83fe07ec3b6402b81e61ac415a80cf01aa00ac04e839121091ea607487a88fb31ea407680e518f91f5601c803b006e31223e9c3270b1d1dd61fd83b10f9d13c65f992c1129507c616d81f085e70bcc48f84e3123501de1cd807689df13bc27884e515e50bce276892281df03bc0488775208507960f2843d05e51f3615588a889f71f3420384fa8f9f154c31bc3ff0c6b0fec1e58390802703ac0da86350c6e17ec009807687cf0f9c73744fb91e223b447584fb11d11f3648188fd120223047dc88fa8f3303a43cc477b8ef61e623cec14f0f3914161cd85048f8b171c2ee831f0b1d1dee076877a897f476c71e437b807612fc1d2837a8f8739b41068e088f83014c10b80848f7f1efc6a9820d1a791efe10582131a8107861d681e105d51ef610682071bfd1ee60a881531cfd1da607380db1a0d0e5e36683968bef37b43b787690bed1dae0a8814f028e35c23b4c76b0ed11ac602786b08f6b1ed4762839f1d711ed61d4839b1d791ec606d80e719c51eae31090ea8f531ea407180eb19211ea663a80e71b991e963d287a901ce038461c47a998fa036c66847a581c603ac06e8c428f3f38bc1ac8e408f3b05540a48d108f3340d46668ce2843b087411182f88f2714b42c98f268f1f0ac415589348f130aac49c47878a2613223c2c2b1055624c23c0c22109f91dfe2c983608ef7037c66843ad80aa0eb40424777808e330a095c14f1e1a04aa3bad0f101a51dce0af91508ebb0ac4155875c8c971af48079050826f0f8c8b5864b026d1dc60d18fee85d3168c174858e8edf012c0238cca8edb1db43b782110406387a3b7c76d1c32081c719476d840a084c1078e1a8ed7081c1098dc68ed337241028dd88ecb3fa4019466181520f621dac6610769003613e800c8ec7060c0c08c5c85070e6c1f082828dcf0f9c3734755996e0f4c757474fa43e0f941f08d048e97))))) (q (q (q (ReplayFast.packedGroup 6 0x1afc3628f370d121a5424783eb08a605b405d8131035908d65358a49147a08d453292550d7e3cdc2e98a52846b204457680bd160908ce11a8a11148a14b45238ff30df21b0c518854314861354025823287031fb43f4828713750d7e564835f137108ce3c68232863b1a7c55889a90eca2ab2145c2ab05160a1a11ac235063a29fc534893114f50c762968a0f0cba284a11ac23514d228e418e8a4e846b08d42c992490df21bc4361842707d249541c043e98b2649243788ee5084e1bdc33e86f90d2214b45198173063247ec1c043dd89c6424422284d2846b08d448d4381949a49ac51b4235884e29449358a3a846712d42df852d0b26138c2d492490f261be437b86c30d2219f426a84d30aba47b42dc82030702102c1ee81590bf21444321822f046607ba05ec3850a9216c425a841d09220f242e986a90d4e1a1c361869307d60fa420686d708a2114c2ac840909ce463c26884330c1e08d405e4931a4d617c437d90088cd33b941a0850d24890c762488593063915362a68668923f209478f45d38922174a446ca55147e297c446926a92371bc437249018a5a1b9432e86f1147e3b3c91d431da51e0c7218cc31923c50c760b98ed9063923f620e849111fa3c2a18ec5cd0de2109c0b9848b0912143c2b9831c84f7135413d91c691fb17c49134683a4fe1a0c79540bf81c202fa47dce911afe111c74945d382e6174a40ac41d24a51d9615584e30f250f3640a876486b70f341ad84c290db36bc4368de0911b17c437d8d948ffb35744ba8de289b7136c0c087fc8d6703342ab80b51ff50dc61b886b318f60604629488386720cec16781d905f11a863508db88ecb34bc63b81851b250d6e1ad876490ef378c4ba84351ab9200e40181a887370e6c746486b992a353c0c28da6904b14b480c45179036145c4124823906621a449f48218af2162495e80068d570ecc89386aa85f70bec459480586062352134c81305d209a201bc039006e31420efc2eb03be0eb2400ce671b9e379c1ae8e42824b054c09247659bba1d946e947fda41e368a3ecc10721711ed67b690308f6335ac65c81871bf51e1e6dc8cb9030a35aa3bbc30313b11c46011802102f2208c388474f82fe069236ec04f00aa0fea36ac60507fd1ac61a692668d1706ac19081a4862f0d0418b45cf9e72173c37884271d9e1b52323c00706ea3dc45d48c23165a2e448b28b788b0f161c6aa461b871600ca146c28d052a14a227dc2f31b1a37f427d8dba806b14b401a42819f0a09ec1408ce0855b0ab46a644c9811a13222fbc2e50391161e0c38c9c87330e646a64517830a19da282c10b218114067b983fa89f740f468644ef81ba06d2002c0e70009132607591bc872f053c1cb44338b864842050c0a102fd02ce24a80b2877f051c83b43798a4a14021acc04f0c8d0d1e0289264864f14fc95542fb86822312038c07106b23912163c5c91ff10ade76190631cb1099613287fb25410ad674f8e8106ae396214dc34714e10a4e149868b10d6125c43c429391062234248887684cb1fec136851f07f1087625c85210a364a120efc1df0ffd086e15582b1126502d615b82b5010900ae06e80e31879007e40781a4800310d40004013803e37f2000c49f005600048a48fdf03461e1a000c02b02c200040a08027222e000401581610282009c05a849f000200ac250821b093a08746f7877b100a19dc40d893100260de48564013893e00ac10e80011bde09940b084a1028200b40fe87d9052612743bd84311036004c49842938056058424f80010942086c0a08027100a127405a894080271db401c814f002508768328fde84373e6c7ef87f1245902d612080b480570004015907d0f0d00ae000849d0056410c24f826508d6035417d40f3926a374206ac74f2536487a068c0e1050501de07080ed19d100ae000907d08621274250849f20ca00043ce81a50eea024c82491a304ca01ec06c80f90482408421e86b103f6206c07980770eda05fc01c8f4f020a186c0948f8b05b20ce200fce5b06ba3a0a000c0011fbe127c00080d5003e452424e877505260aec82d90070055007e24f800101aa007c48d8f9b1a55007e24f80d508fe3b6c21884a1000211ac00f817b01a210f448f401f893a128424f80d508fe3b6c24084310ed60994000846b0dfe1b7486c82bb048e10f4068821b064e0c8410e801e84373c2427d850481a3208406840d5893a128424f80d51daa15dc2c2821b077e1ddc27a905f0f0210c47e6833d1f15086e24f8001094227f440c40d58002128410d849f053609043bb84f520be10c421980d51f9a1bfc19d8f8a8537127c00084a104360a6c0bd86ff1f4d0a6e4fe85f68437127c2508001058e0efc27e84f5043610c4219909f102e144c28c85e1053616143c08819067a2aaa17dc9031202424447e42c7893e12844fe8775000211ac068428f81ca039c729412b81ca1ec2000c49d093e161c00084330862140c832812b077e3b6c3bb84f520be0a3c13484c900e6144c28b92830bca41bc0d082fa8257127400084a10862127c832812b057610f4163807580ea378a095c49d093e000425084ef1262206c4fe8f8b06f204aa2c3c0010942127c2c3800109420ed4218849f20ca12742fb82bb087a0b1a2fbc4ef1262206c01286768b0f0efc76d905f1f150bee2c38e8f1002) (ReplayFast.packedGroup 6 0x259c1e49009096a14dc914423b8d3e0c741e4823b04361e4c01a84e3080e2a4211dc52d0b7e26ec56a89690dca12d4914403f847614b401f85932492425c37c86910f0a471c51b403f8a5a1b9432e86f91362194401f41c98476107429681c90b2649241b0865d0dee1ddc33e91ed150d07660098041003e0764522824b0b26492437c86f70d2219f418e824f0b52138c8bb85971309093e2c989b70cca2a42125c9bb13ea2ac42cd8665152507660ec823b94d2164c51c928f24d5076629681c90b26173484b86f70cfa1ddc8f68a36839314b432e8a3a803f007c52041138b262b242718b06803f044c519834d1e12007c4e08ae314d225bc9568551096a08ac37c824b1531007e1a68f0914661e3c2a1801f0b2649243c986f909c6194454b896d249626fa00fc9c31536007c4b841138226293c0d8ca510b26492437c86c302674954526411393d626ac55d8ab708862ae2020c04114e601045248113008249ec51e40a78d524a42020c113002601040ec8133014e2ad41a48f0912d62b642a182b1006a101c54a40a7859a46940b683491e12029c93585f10df60d24784818b8dca1ad44bd40a78fb61f744b18ac3003b14dc20e82b10d6a1be437886fb0dfa194434884270c5a17cc1b391c10a1e142400e824f1e66158410680a7075246cc0d8818902a20d8a056cfe7140e47bc5054041822617a400981d9026601040c581c9137a25ac152822b0a6e2b7495686f9015a0aec5f041c98082124493585f10df609540e4823a84ab40244bf418b802601041998a4b09223a4a020cab50316258c35a89b3156a062c37c8651008108ee95689d283930f242e185371f4607242b386a91e1508ce7718ff083b3044c0ec8a4b046627bc44e8a06846723f44808ac283c7416437e85f30dee19f420285ab060616f41b1846b035e12c20ecc133022507267d185650e15044e529811314a9062e327888c825b0e1434386c307d647242b54113802617a40898a33039204b43788ecf03150726199818b0e0617bc7498497200a2a3a0d3c6f90ca2288490689468227044c52a418b9e5a2902089ca41146627740898f2c82fb0c0c528408381063d4a099c5cf081a28c2096c6b50dca25ba091c6b5201240144ac40e5860612342b685730b2e16f416e82df0756083409185fd0366062c072836282273cfc381409f8dca402a041c653241901064b1920d151900fe4af920d1511007e20382a68027010450e823302fa004c83284a321e215dc06690650eea129c04f4013808208cc0be8a6b0002004c25281b9003e066c017c4a72291007e36e85530b8e0ffc8c583fb0f9e0a44293803f237e1bd4041905b1f3e07ec20584d1073638f4137813312b5004e020823302fa154c53580010b8e00bc25891491daa105c2c0801f07de41f40d087630872004c064cde3194a060c6d8401386760ce445482ed08a613d42058012803f154c36f80c920da01d4854801e8193154c36f8ed50b0616142bb833b06720324854812d0e9d03262a9843f0f021bd43d39260805f128c0be80410466154c8ca8a6b0002171c18880c920fa069c0ec85dd0342068c1da843b087210bc0f1802f07f214848ea81130b1e0ba40e441e392760aec71b8e391aea38ec6d18e47015500be83e83b5005e09a42d090e1044a102c6d78de10306328a017c02f220e02047d241d99bba327c2618183101e36aa0d3d07d01921b742e3833b0672168c0d385dd03c614841fa863d0b1e109421781d904c9078e2d186dd0aa6171c84286f5206e180412a81e3085e248a0f1c5a3087e163421282f91fba08ea0d3c3390676154c89685850b06069c37a843907f209941e581e284cb09948b482f883c7078c89d840b18cd069e2d19037087e05fc0d343118dba154c1ff918b07f61dd43e7803f0dea0204041905b1f3e07ec188840b097e134619d8339206e08ec302417d808205f2229c33b0b420ce2219c4e31395102e3f58af887030fec85981a482fb29cc5298f6502fa2922050d0a920fe160c21f409f819a1b747a4829107f6027c37a8583087e42a40d2810f0141027e2ab80cd1e92462c292809f0a4a155c06681a52152046483f8605248e01e444191bf076907e62498a48808308cc21980410aa60e041a790f10b4a285c0fc8a190812422c37241f9942e03342df8a6914fa29dc540852d0dca10741e386f122e6109c11491c1053a45fc0b6821703f2469c0d6802d036e05021c0c041143628641afc9890a8a0aac3c9828b89c6285a020c041069e43c42d2828b148e288480286f90d86290c2048a44851743c42d2834f05160d7c80286f90de21b0c2138815149e1024526435f8b26289c514840b24910a2e53486e50de2109c515881514a10106020838106be26342c992490df219541a085450f1a0a2a1c0c38114d1010602090050de2109c40a8a4f0f221e54143898e8083262c11783410082288a219c43314da10cc50f8433149614b452a8a2f02e6107436d85d0886710cc50c8235149d11461a28988886710cc50888250a8231e45094433886616bc1a1891e886708d4520440d8b5e124c007c41d001d102e37c86c3081314fc27184d509a607b41bf8382863703343598239082e45fc1fd81ed23e9010620e817300820c6a11ac1730a0e0d0c02086e11e220c62119c233046a28721f4c38524aa)) (q (ReplayFast.packedGroup 6 0x76009801f00220d3400b8f09010600fc0268993003a26542c984e3160e24ba00ec55307b629a43d18789127226ec3be86e5003a1be40b68651059208a48e689a6809b013404f90090df2194434891e9129e4834514409f94d21b9437c865112a24834515404d94c6402437c8651129a4834513403f931e2934528803f0df2402201fc69123d2293a00bc011003e004c1a690950b0a0c2c356816d002e278c529804d007e0cf404191d6807f42542d285850aee0d347e58a6b14ca027c271853f13323c6406582a3235607b401f8a9f235e16744f4409f95b629a455389d1083a14fc78c80cb238246ac0f686a90816176a026c34d14a642542c286ad02da278c84a85a514ca29bc535854b09c60aac516803f8a5e157c7da86d10ace3cdc8e040178022007c00990950b0a0d34356816d0b4a17541ed803f067a020c4ab8017009a1744378842713160f1c1b3898c809b0aec18580a713821e3c715403f869a175484a85810b4a16142bb855307b617247e58017009a00fc04f90090df21bc4361842701ca10741b391c1078622a46e18f1913423ee44c140e5931a3c6420491ab13e63ee4567409f8b9229a437286f90de21b0c213809f083a0d9c8e083c3134e22a478c409f94d226ec78c80cb235607b47988ad0807f172401f859320121bdc37886fb0dfa196c33e84270c5a17cc07283c3078e22a478c89a2807f280c550803f15a90136053809f0df21bdc361867d149a044c53489c31e32032c8d581ed1e622b8200bc12d002e289c51590090df21a448f48a28802f14d41e390050df21bdc37886fb0dfa1a04361865b0cfa109c31685f30cbe470424583670ace15bc20f842109361abc072854b0d0a08c41168017009a012c26b40e586ce039456a412d814e027c37b867d149a2944089c59323da293a01fc41d02590046009801f002200fc2f48113010624ec15d8e5914e607e452941138bd23c2432791cb067e0d240ca817d080a29cc35b8113139a274484189c48227153c2f587070d22044c56b8ae90cfe2a92089d1d1242902b605483c708c900fe00885e902d6004c00f8113010602b401f840d131902b635b85eb23361c0c2f78133015a47bc4b84113803e0f6c00982471e120ccc8e5816d032a067c0d0817d230a3a4c6f18d7f19ea32940d991550112183c30686130c4a1a6c7b1866d022602bc47d8e912182126403184210efd05f608984b082d717a4008801f002605ac041899b002605ac52a8a6d1496062c37c86510de20aec49e8e5917c216fc1ed852d0a8a2554115824d0f5a1b1c242801c82d70b3478483330c9e472c1a48e9315f606540cf8d7f02d6273c4de89d3138e113c7f984ed039e1bda0b5c333022623ec2588ad9080a0aac2a2803482270ccc21a82a9095a07740b5403f822600fa099c40d0265020e1a480cd1e32020c0654133948a069c372403f938226d43728f0f007d02b6564896f0b5e466a01fc5af1e3e00fa041c4f7042e455c40140118022020c2f48a490616278c740849314a5020e53980118106007c0098011081a276c009801f0022166c7f384870dee19f45228a47060647b452140a782fa2772008c9dd1482293c2d7859b0a5a150482c921d0df20cfc3488113047e0ae478c8557054600442b084051e92181405390a2810729b4009801f0bd202b41858e4d1cc60cf4041813313c9020e7318af70b923c640658557107622a48d283c302da020a099ca4b0a5a1be43488a7113360aac0f19214814f029c19e412d8db63f12089c345131d029e35b85410a5a033404f86f90d861a442b084050c6a020418d8a4c8107295437286f1084e0d9c52540418b26166c4fa403f8b5e17ac4ca401f8026010400f803f14920d347848113036210740998ac116020f2424885490106155411f8f4b025a029a041c979139a020c5524133869a3c2408981b1083a299429f81c90aaa08fc7a5816d0266138c29f89611e661b4479b91c11515072627181b1057624ec51e8491070a395c8338e4a83632b9455e8ae912e614fc27192550d1e3cca089caed15b629a4562897d083a124429c8aa6807f007c0208013069a044c01f8a4914d610747a5816d047e1554532853f147a04ce1e48491025a1aa42474113803e0104009803f149229bc53585ab083a0d3434f8a3d079212441f489cb05562a8c35290e71ea500fe5768ae5157a2b344fc8ae90b56138c92a86e30b2d007e0208013069a007c8788f4b0b4a05b401f8f09022604cc0d88a4520121bc421386f90d221b0c2968a310792122c5218543039106c65588a6912d2150c1588035080e2a4a099c13320121bc4213926b1472107480486f1084e0d9c284848924d61be436183dd0fa21e6c00e895c826708ec534411382662b2c563811312c904ce52781b10b26492437c86c3026628ca0d8cabb12e20ac42a18035080e2a6a01fc0130082007c7a5816d08ce43c42d28577047e0d3419e803f0362291429686e50df21bdc37886fb0dfa1b0c348865b0cfa109c31685f3148e164c51883c90a86122c07281c989c647f2072c9f10f361f8c07241b19e9605b40e4403f948200fc4fb8ab915c629a41818fb9070a2b7c37591ab09b2201c3ff403f836228ca00fc04100260d3400f81d91e1200fa11dc52d0f4619743eb801d12bd00fe2df803f047626e45578a6915a6) (q (ReplayFast.packedGroup 6 0x1ac401d81b7067a12942508461049611043518111025e10e42d2833f03360d2401681fd001a0e2440b84f501de07c46be8da9013239fa0f8ce4d0bea0c720efc03b246e00ec0db8301003e0cf413184a50942005c19c80650d6206e4126819703321ab410c81df1d0236a471a8d551cfe39ec6798e0b00721ee41d38077011a0f9439b8f7883bf3c1c2c6857d1c9a05463a5837f088210fc0ef84f509b207e425e81f104ce00e40a88357043233a47298e5501c2073a133c3571a9907c667c8e231c8a358c708870504fa07c2126c03b0942007c19c801700ca099c0d686ad23260244126426783aa0ce419e823d04ce098c35881b7060205141bc85290a7a1294220833f03360cdc7408da91afa39ec679807706350cde72683298d46169418ecf1d0e0617bc4f182df8dca4024534400d92ee003403b82311b5235f418d8cf2803f00ec00f8191215e0194095803b003e06640c881b905be00dc19642df802e00ec00f84a500ca06649338bff1d26398c7428379057308c47a482b8806f08f47e4401f8076005c03284410942129400f81d9006e04ac0c98e631c7e35fc7488d5d1d1e01dc1078107074e0b7a0ecc4a5094211049368d7f1b623a4407d8e8e803f06dc0dc84a1094a0c042309259042e007c0ef84f5098a41f40ec4301825e009c8ae424d8b0a093207dc3a7013102062c38dda80770c0401d92cd00ca01c201dc01700ca0c040ea8339067a020411e844101e61d8c1318267028a0c441078167093a41b407d815501220fb410c835d19a637e401d8df301be13e20b3c47909610206857868b063a059c77f80f50962020403c8f1908350c7685786a30b0a469485780f503490c6e08583e52062183c31280450d7a39fc21a8d5486233e0c6ed430180ca3e2a17fd18500e9051691c8b6702890b7e0a584e084671e0c1194187830e112216ec46124b2085c36c81de850b223c40540f588f2118407a84b084af099c89e825706de00ca140c2811c8a38741428ce8858f393c6748e49026e369215cc07b1c990aa6106837a854f1894022429587a61042053ce4d045a029a137c07b20d6266a0bec17d046221aa132c1510296344a0f1c1e318e5095e12b82670a5109561d380aa823f10ac16a811e84a7427417f832d0716461a127c6dd0c360fea126c46100aa18ca125c5770af6118a120c0e104730f9481842338472076c136422d8b4e16b453140a7814e3934119822c846308c4053423b88ae1152118c22d092a3932116c777147500ee01c803b1a51069e2db920a81df069c0778ebf074a3a9a115c5310f45085e21184590d4507e612086aa830f061c62c81831a45061e0c3818118d9078e0f18c4b0306345a0f1c187030231820eec69b0bf611c4025804719bd069e1d381a683b73ba414b4155872e1b340aa41d9a30623aa0e8c6090c72207401941b181f20a548df41a99df61764531406580ca17a20aac1551bad00c6018826c82ab05440aa8d36834f0e841d48eac82ff0f94681416b8416083467840ef87460eac75540cf87ca02fa05bd0ff173501ee1a1845080cb005c03285b3212a0ce403d855322b6129c2e384230d4611a409d90af033e068c1da849f0946208405b83ff231646fc4ef89e10c0a09040ed87f710d901ee00b80650b66425418583390aa6456c25392170b8e110421186a308f211a409d90af033e068c4109213076a0e2425180b723160ffc8df860500f6090407c81db03f60ff40d440738846495c9094065802e108c23c92130b661a8c8578065094e485c039819f0bce0bf429e843f0b22167c27a830b01de033c3bb89e313be260433289d6819f277c8e887f702d6033c6ec416b9f6a1e4c95140ef93da29a44c38a090cca279a039c065094e005c90b80ef069a0ce418581c902d6278c4ef86e50a5a1bc44c089d50cd2275a032c0730672005c2d981a70362067c2f3851b033a42bc25392170882108c23c82c708be16442cf8437094613d419e830b00ca0c0c4f18a691456265c3328a3a80cb19240bf806524e2098c3bd8d3f03b10196324817f0f4a1dac0ec905b0f520e3c1b281d10d9a01943ef8e790f7a1aea0e8cdd71aa2061c64d40658ed60e9c2fe87c30f7e36f4032818703a232120ecc09d10021e7c36681cf874e17f20bfc04b008e3362039c1b1034e01cc00b85b3033e179c28f83290b1a15f4857849f24ae3c1a039c017034e06c40cf90af0276129c24f80170b660c2c90b842308be01cc0bf838f0126416c1ad41b1834e42bc25380ef0bbe068c24f84a3036107266d38d4f0302374a0d8c34d002e485c2e38441084606c490941b3997a060466341b190420ce41da830b05fa192421f859f09ea06a415d905b1f12094a0d4c77b0eda136c6e9876f1bbe34c46f68301060600e482940ef894e005c2d985e70352147c07783b50672127c1988f070afa163492b41a7802e06862d986a283170e9c23a417d9b5a35640c28ca082d71ddc4f641339aaa36a40c28c9c825704ac6d8412d8f0a26ba095c9ff1ab9044e3c78a4e81cb0d144c040ad830a36da04fc33713a1003672c8e291d02342c0068d8a8107020c24a8493155d020e55c849715910136095839f193100fe1528966803f40547e7903923460e04258401d8026007c008834d002e3c24041801d1332294c5328a6b096a170c4a980ad1459) (ReplayFast.packedGroup 6 0x225c023801902b642bc048805b21b20d1a02dc01901220a4487c810d0b02162429185150972437413580b900fa0e3c22f9246808f208444b80310a4612dc28a84bb00be011c02d84f521b62f7c0e481f080b700c44108897008e148c28a818b04d5011e2c4858108c6162c291832f09723f3c14881a5072a080440f890711ba05cc5c14031896e016c41080670032158c857808705e200c406287a5018e13d48548441008e4b4c5de412f984630c489c8b4a808f05d40ce8145025e001c25b804716922cf402c8b36825f0674003803d0bda17f47b5812e828b001c01e8c2d1696011c2fe40c785e2148c28a826d02f900c60ba80190b02146c29085230b1612dc051814509ea06f40e480311fde068c06385e7066224fc57b824700f62e145ce90cb164100c60038031183e00145944057800e00f41ba85fd0096073402b41458a46145400c85210146056c2c587711045019e25885890b02118c095882100b6067425b84bb0972019c08780c51dfa00cc1488087072a08040a284f525a623040e48132828b019c2c0851b0a4614542f485e7259a21a42574067828a4ae40ee84b709ea4b4c0e4819d0256017c003803d023e019c32b86470546160428d81df0bd2102c44990090bce00c437e833f06ee3dfa0a2c12b033a001c076814502a22ea46118b9124a22cb20a8c893006205445bf80ab16222da20a2c5890b02118c095805f000e00f425c82b322be051485f82010bda17f43108ba516ea14145c6405b8962208444b81d703a205d40d9814503f200640488019010e04340ad805b033a001c01e858109763fbc2f4814121e211040fe90d7026617f45d241f9836607440a2805b03e316242c0846302560674003803d097241f414881a5072a42fc10085fd11ee00245a441eb90c60a6c1c341df896e13d40ba819d000e00f402f92d3023e2ef47af86470062224a0eec223206507660ec80ed85da03b20ecc4b709ea0c1c85d8a6883ab12dc0eb84f5060e29a485d81d185da40a47d541cd975a2f320e4c1c90426081c5e141c997e208145e641b3896e12ec13182f103d504fe1498c328117001c01e8bf91706055c58f8bb317a62f141d182490096022a076c5230a2a087c09f405b80b62e8c0768b968357001c1ba8b9b25862c7c3018b8282af2e6c0ab8bf8828b05145d78209176104ae254812a82eb05d41e78ba4833b001c1d083a3183d062e86e90f882fb3fbc320833a826f112c09b417582b2055c5cc4151974e2e3c0c18b2a828b2ebc5e84133a1ae001c01e805b03ba17f4307812f9856307c89c8b4882572e940a68b68823f012c0248b6a822301bc26f40ad996e02b46b440fd9b6637ac0c18cac81eb1f348fb40e5842608141058e00805b11047f7907d005902c68858036814f01940e4408994d2249c49488bd0b4e4aba040c30b079a019640288be809b23542d388d8807706cc66740379bd6358c0c08db2802f005c7414031974a2e340c18b28805b234c27a84fa8057181c198400d8616003200fce831ada005e16d8e16801b005c03280310d6200ac857813b00a2003400f8191032e066435691930b0a00b40588323006e04cc1188786806f37a412784ab0c7100b6018802b003e06640cb8191001a03f400b80650d6242bc129832d006e05f200fc00d005a0cf412c825d002e019401886b1005642bc09c8051003e1d8c3d88e4d259a06741188f1b00761274280403b80ca1f5400b8441096218ec20b8697016a07fc01d8c8905b6039201dc2191a7635a46b68a010d7500b60158031002e019435890af001a01d401d816d033e06748c284b10a0200b201dc00d00ca00ac857807501f200c401b80170b9223b419781670b0a163424e827907e2117a018c065002e00ac018819924ce064419c90af17fe398c749812b1d0a0de425282b88063005c032802b027642bc19c87fd23be01d2015c065002e00ec006804d067a096419c8145005606dc12f8251016203f425084a508c20154040819503260c940ba817701120e243598031049d022601d9259002d020600b846100aa096412f825100ca1ac40ea811f02661e1c11883f707120e2c6f481ad0f8200cc18f81cc809b00ec006802b036e005c03284411cc635fc6ae82650d7a18a432b80fd0882128425284611d223a3c0c58713244100ee006802b00ca005c220926d0d46058c2bb85850b4a16cc0978479020a013419c833d022246ac8d2833f09ea129421c80ef03e200ea026c01700ca0762015c00d00ca005c015804d06720cf4358868b04ba1ec40408763259a08c491780f4809b0194015800d00ea03e403a90490ff900ae0068065002e1104351857f0b0211e425884610202466421c83af22fa0fc413c83f3045606940d58219259a3a547488de31cc6084c01586ba807735f485c8e7e805b029c00fc311010249c4731400d803e0ce419e801700ca00ec22084a503be00340c8819524da064c0168c9d009a35546be8e811cf633cc35e808907ca3b72016c6b1036e06e425284a11c9a092c2308423042e0b7430e8150801b077c01d84a5003e0ce419e823d002e0194358800d027642bc0cb819923261e1c09982311bd2093a006c1df0076128400f8339067a08f400b80650d62118402a800d0f0e04cc72682311e3237a41c581d123260cfc2fa8328801b005c032801f0672)))) (q (q (ReplayFast.packedGroup 6 0x245440a890c80b7401402d419b859a472c327833305ee3cd4815837c831b22ac39888b1009622b20c5c8ef115e19844894091812205f64658493119900c6018892681131f3404440a384423b4a048c8d3014602420b8c3c7091617c437d900480770ed483e803a82cb20f42a3884882af055c42e413f90c622247ab887e825f40248028aa8825717ac4cc40578b520c1427585ba8083015c0208493122a4abc45c404180ae22dc02090168037237411a8906800704ac001808b109629ac002800d0b46171c534801d084616cc90b8ed70ae211dc174812105860b9c80486f10df6109c772862d149e28640b98319244a063419f80a50bce006c4d280a9126d000e001884f000a022c0958003001a168c00e84230b66484c2b886a306fe04445378a2d14ca14bc271811f0d821b4c8f08a3c800704ac001808b025e108c2d9921724260dfc426859324921be4361811f02ca05d40b887270e4a04fa0bac7190e36214c143882a82e3484c1bf859324921be4361811f0d02485c32f8047808e285a0b2d095105221bc332885e825f0594393888910ba1c9443c859324921be4348812f11090596426883f0b26492437c86810cbe05442c992490df21b0c7cb815b90924244222811e82af219c06b885a82a3012c43d4133914a04cc249887e80070014296812b001a168c001808b0b8e007421185b3242e3b5c2b886a308ee0b9c08881570b26492437c86810d22056c0a887bb0f6e29d4143899e82a3101c1e286a507ae0a8c0a8878e82b729e43e587c9050e26aa0abc7f50ff2270c1438a8080070014095800d0b46022c0ab859324921be4361801d084616cc9098ed70ae21a8c1bf8111023e289c002800d0b46108c2b882e70b8e16cc17484770b26492437c86910d0214b41e3865f02b6101c27f8f2b23c21a941eb84d90546029400182691295056e90b8a17135a1f44143415794560014045812b0b8e00342d1852d078e007421185b3242e3b5c2b886a305ce1b9437c86810d22044451d84070d4a0f5c151878902a3029413441118aa644b431e81a307fd012e2c992490dee19f437c86910a5a42442678327238e47b40258203081e04420a2c3c70a5a16fc92483611fca1be2095c8d30256206209fc82f050e2152097d1e9025d04ce4318009114904ae46b812b119904be2c992490dee19f437c86910a5a16fc29f84e32122133c19391c723da0cac2368205038904ae46a859324921be436184b10bd204ac211921306fe047c468412b918e164c92486f90d020f1c32f812b02e205cc468859324921bdc33e86f90d221bc429685bf0a7e138c84884cf064e47a48e391ed22e6424c0ac804b040a070c11b919082570f1c2c992490de2109c1b388ca823f16a4043411182b2073a081c8f11256142c4864091925a1504048410191e223a44738593213503b65278a6d046a2862072c40d1215031e42284931085031644588650cfe220205bc04b15fd028e37286f11d9e49f44654091922e243c33f88f2811717a425840878a7e48fa041c3431079014e002805280fb156c18740678ffa075c3b1405f800a0aec11f828d127d016e80488f080af169c2d7890c80a746e413081b0808f1ca414388308063240c20388f28033025c1b640099e423e543654005801212840048005094e07cc088805500a6014400c4009800a044402a805300a216042c4846900121274251801984020aba004c51b000a013c2908055080616242c084690222014425b8009093e08043f787e10fca1f1c26e83348013146c002804f0a42015420185890b0211a42f084b1086a2d3486f80090e22004438e400782020eec2394005800a128c5ff80050032079c251849d000e077485d82a30a3616042f0840515ee12dc5348541186e00d42054019800a001c2518bff094a128c00c80ed216100665ff906d004e44fc8584007800a12744104005800a10d40038005093e12846e2827e800f001c002849f17fd001e00281d7093e12dc28d84f5060e16042008af708f230cc10e8082800b001400380311042002c00c85210a46028c01ec1971fdd00c600284a7000e20845ff81630b121604231851b0bc21484291858b097207640ee8e71002200c4773829107f211bc0cd915f066242ec0f54007800e00142538bfe8063146c2c085e1027d001e0028821094e0752002c19d0062011c01e882100b6017c00c80070a42148c25b80b70146015c27a92b7037a2ef45fb8b1f02ae001202bc0b7215e162c25b84bb00ce05d417a9223254e015a033c0b721ba42ac045405b833a09c486e817500b6017e1ac800706ea2fdc58f92c3167e1b245fd405b84e2437425b881309ea00642908523016e028c0de80578392224c0038c23000a2cb201ec4b90b12160423188210062011c01e805b018a0a441ca82010256017c0ce8bf9216e019c95b807d17ce4b4c072805680fb4adc2c58579044640b2033c4b90b12160423180c505220e5400383750782080409590f9018a040c25d84b9021e00cc043819d000e0dd425b90dd02ca3c1427885c103fe04ca02dc12b035500f62c4858108c604ac02f819d000e00f429184b70a2a12ec25c827109ea43745ef811f039217b47b5805b021e03140198291010e0e54100812f17f2069c5f3405b896e13d4291851509762f7c0e480b71126191a023c0311042) (q (ReplayFast.packedGroup 6 0x18da01dc003086a05ec01d80438002234a01dc35501622062018c90500622414059849311ed00ae1a18a1280370bfc3fe40038006006c015803b09464194021807300a620a4427884b0d3e1d943cd804680e7000c00d802b094600ec009800d0b46499c2d980430b8e108c039805f0d46484c173819f075e19e40644043a0ca10147ac801d00a620a44278593008614ac42540538e5e228c3968a6910ae0a1c41a403b894641941a686b10dce45240bb91810f3a200c0af900700e100ae00188d711aa101446888d3064e231a00dc02b0036294a018c0b311f100ae015801b00061014527852d14a2164c92486f90d2249742718a4c8057006c0018405153a2bac577832715cd006e00d802b114e000c44f8541018a1104251840510ca2bd41e3803b10ea1254451923d0e0e1a048bc803107ad00ee44f8541080a226445185ad09c6157436986cf0d823b3c92684d51e3e17ac1bf81ed104e0cfc1c18836806337ec76380e307461ae2015c0310036000c202805300563cec01d885910e221cc19388488077014c20b84190066206442685930b9a1bc4767884b0b2606a403e833f014220a2015c405005500c600d8003080a2144018803b0266124c0ab832710f502860658f19245e04e43e0402b90ce228445283271135006e00d802b14e63d9494c822d1e3a1c0c79b8663014205cc50e40a186322872002c00504ad027e002823a812f00140504095800a3d32045c00508ed0206002845a80bf00147ff404d800a0462016c0050b1d00ae002801b0006128c2e4802b005a003400882cd1ffe169404084052532013424a8a8b158a2b0455f852f00be138c7914081800a004400682cd0b923ffc2d2840508324a6404087070d22022c04a807f869201fa04aca2d14d614bc90a843324b9022e5538a690a5e485404f8560810329942ec812b067e01fe0658f191e120b02026d2991bf6175c3818f37009a05b40c191cb207232e2026c48b078e28b2016c01b11ad00ae539801b8006101400d800d005600b411a8a1b20121be43408a0d07aa47cc1ba80a912861684076904d09da2852016c02b00360044001802d006f28ac51491eb209900b6002800d084611dc2d28441080a401437c86f10d023b3c8f9865f0bd602a40168593200a1bc47678535006e3c2419f83491df6172c4e44037929e012c4a6402d94d206a494689508057006c0088441025e1be43408a71145e197c536804b14cd006e001804d11b205ec2518355081a173c885802b003603f401b8417207210e421d881700590136001840511b201340408441118e022c03f88d281170b7c37c86f10d023b3c8f980a911a63c7c946818c8103039408180d7119501fe463852d078e01fc37c86810d220f541eb925d06ea02a426c82f3087a063203fcf9920b2164c461407d8a5a492437c86f10d861a447678efb04f6212202fc5ad251228f2015c5cf046a236a00cc5a3059a00aa001c08b0032000c216805f109e2134029921306fe164c2e686f90d86212c08f884880bf0064427805f0e3e216c43f815110f9017e422884d107e164c7cc86f91f2e212c361815a80b70d144144047808e2252029c52d0a6a2182019c03302c9010e0ba886080631c3401d80310e061b2a01dc88714d2227c06b887c8067169c42640318bde3cdc09f8fe102ad0066002808b0b8e000c21c842d086e00c400684b1003a11042d99217242615c401d86a308ee0dac1758111022e177c0cf81a305a200cc00c8095227a1ba4263833b101a02e2019c005059e11dc4048187076a1e941d3833b0bee0b8429d87d502aa0f340fb847103c602dc34e4031800610dc2168439011600c42d984b10d4600ec002805b0bbe15c408b921305d60dac2e3813d00fe01e401983510086014c05c80190dd9014e1da833b06721bb489287a6808700141a885df0ae2171c02181cb20fa02e4029924e80670b4c18f8033076a025c6e180b880b706cc0bd403ba2b601ca018c05f011612c40018437085a10e41ba803b010201f40bd8809030e0ed41b8803106760ce417d805b0aaa1bdc37885e70cfa109c2c2819d01460a143d385b705e624747d78920810300142e385dd0bbe0d442c785c706ea020403ec0a500fa245c49388e30ea6069a03ec05b00fa2332040c00502f620240c383b500620cec19c805b05ca0b8437883cd084e06742db8285077213d476d87fb0dd900ee0bd8437085a10e4040912d0dea16141fd80bb20fa00ec19d833901460a143d382f3123a43cc4904081800a05ec2e385dd0b1e1bd40404043876a010c19c4081a10a0fec31e80bb067200ea021c0050b8e17741a8858f008618f4168836b2109017e001808b087210b421b84b111ae171c1ba810102e2029c466805f014a016c03ec6f90de21a0421388d30a5a23241ec926b11d1017e404805b0df21a0402f82cd0101017e1da83750d5a0cc40cd80a30a32149c4ab805f050a01f40c540a7800a17743e284770616029a0b8c0050b8e154c0b885dd0f8a163c83a83b505aa41f436a41718aa60b2437a8527210904060b681b1119a040453488ff121620b447741018a5a04044648491121a23a43a181aa820305c408041b3800a171c2ee87d2836305b437a90850786016c3788427119a0d9c48688e90e86242c0d5c04b1211069e4878903017a24920cec8f111c2) (ReplayFast.packedGroup 6 0xfc058855d02b20f0c8c885110bfe09dc0e181ee807f14fc2718087211a1572010c04f00aa00841fd80410e2e01ac034806d00de1e8401f80110e821d5c3ac92b10e8d00fe38b8041009e0154034806d00de011c01f87450fca00340098023012a13f402f8f09057e02e43f94047809e015401083fb0f1500fe3d080410002008402a803f0e920e140238eb5080e1cfa023c02100aa013c023844700e500fe38b8041004201a4036800d0026008c04a8f09057e02e401f84910f2d0086010875700a210143a4853f0a5a1d4427190891fe501463a68021804212948da40218196367c06b80cb00421c5c02a8051093a032206bc0cb00d601a48ee40cb894a013c02881a50e750326230801080470d34009402180d601a40118021009e0144036806f02f21e742ca40bb9d8e48cc75d40b98eba1d9c1528778812b0d2c150866b012901ce0bf8eb280cf13a42728a6880bf1f9c27187ee808f015402780511b0a0f94661403f80aa013c01f8e4a808311e4039403f99ca0f8c7284035857624f400a402f807e26e200ec035005e485c00e884a805f00d4535802f006a286401a8041068208bc5278a690b260f7c4254041932a00d60238553006a017c03380bb0172154c03380408177456c020404780be14b401a85c5069e011a033c2ab00cd011e8ad801d225a16942a9884d008e2122033c52d0b8a15141178341019217342b2856900ce0c5c05d86670d22144490a83c31e51032611785450b8a1be437886550d223b9414492150a1a02ec20291d280bf017c00e884e80bf11e4039847922b616cc02f86a2817316cc23c84230d4607a402fc199000500d601780c90a5a16fc2a98a17006a0d3c08e92170b4a00740238856806b02e40178a170a7e03242e3835f0f66215c4ce801d055616cc351805f006a101408840c9805e287205cc02f001a20f2023c4090d821b4c0668047238e08a494a4047896a14fc27184090d7e1b0418686d307863c4a017c34d008e00bc05c40478aa60af400e804681730d348da80028163083c109855e813f0aec00a404d9fa2404c2d9804c81273d542e6402d85ce00b2015c1c72261009e0158a54804b03743da84ee802b009c72a8479002a35dc0138e550942127472984351a9a024c674914d01e6374407580251b49024e6e88e59002a35dc0b0809322a23692049c14f03021322013c0151aee01442358003094a39640138441088a393c85480151aee074c6d28e53074e39646a681530212024c64980f720fa0864674807707ca40c43078619017202c40934093807200546bb81d31b4a3964729815d051e061404981b9032e086467483e52062411c3078e490bf607fc1d64093802a404c6bb4027802a35dc028846b0006057401381911de5009e04980151aee01442358003094a009c64980c91fde027c0cb8ce88193369472983a71a9a02ce084861e804f369400a8d7700a211ac00184a51ca60e9c72c907d19d201dc1f2808d1ef2183c34d80271a9a054c2384027802a35dc028846b000612947298be520fa4574013809302ba10ec7f790af033210e472282c70e1e02040a04093802a35dc028846b0006129472983a71cb2032483e8ce900ee0f940498da5011a3de4307869b016611c40ac8e3481633534058803902a638d471f82630e9617ea049c115012606440bc40c9802a35dc028846b0006057406481971fde3bcc15640c9802a35dc028846b0006324c674809f055a029e08a81911fa1027e00a8d7700a211ac0018e59094a394c1f283a7001610e46d28e4907a602fa00ac131014e0054729849d1cb23954223809f0006013c039874500261a2c71f409f814e0054729849d1caa3964223800300e61c8a00ac09f1caa0e9c0648ce9014e000c02a8e4f0896005485c409f886a027a064c04f013e029c21a8002813f029c6e880eb0292353404f8399018b06d43d58630813f35340538dd101d6032472a86ef20fa029c72c8da51ba203ac0a48ce907ca027c0da829f0c61027e0538e59013e113472783b1088204c471f80c50d163cd41c840c5802605ea04fc0a71cb23744075814917ca1af431386290c4218443368631036a38fc0628e4f20fa33a41f2918d09360d14722811b1fa60c8400680130b46027a062c28301890326053840508d612c2053c4a51ca6029c6d2810b0942396472a84470429031683e8ce8814f029c72484a51ca6128421c8e591caa353422383a70fb1029e0648d4d028e129472980c50196035c83e8c93051e128472c80a71ca9035e2528e53019603141d08ce900ee452a065c3db22e233a41f28e58819339642528e53018a0e8405b8ce900ee0f948a540c587a648dc64940b7821e064c80640b381ee3be4058800d05da38fa058c16901ee353491b8da50212396425284a10376394c72a800d02a60e9c16c8129015618546bb8f6b032e33a403b8238814f111c20840a5844e16d2050c0a119de39dc1f18e728143028467583e119d902861f283e6807700ec6bc40918aae0bf2044c479000501f67ac8001000501ce0288f8680cf0d04530831680a7164c2d3921c808f00044254041803a20a201dc44b088e39ca018c003093a10d423f803b0086206402380670d4203cc018808911b2472c020404782da234c37286f10122109c48c891111ea10748e040318d421d8c018907d0aae))) (q (ReplayFast.packedGroup 6 0x49640f082eb0146462c265403b847e026a00cd0a902da043421c801900764a7c52a401980320b34198845d00a901de67c80e11d3501a676080e11a11002e252876900d2341c623800b00ed01a606f80e1002a32d4005c1d70015013e02784a100e63d642d98e3100d210a403c8fb31fa101a671890cf0851013e0cc81a0806f01cc6dc400f807e003c23c80730006022400381af202a0cf402782d90d6a1bec3168441006e02a40c78ecd196a32dc0a98109074e19d2007c5d5001e05f400880c6801f175400788430022232a007c5d5001e211400888cc807f01a44a9808312aa253c29685bf0ebe1d844a48f3b128a155c4a6803f12a1020e034804d00f701cc37f404d80e60132034c073129e01bc4974047851611f4010804701060fec1bf8a170e0a0cfc034807a810706bc066898900f6285c155866e808f11ec1c49275032e1182017c2bb005d00ee01d9203008d01060068842803f010400f406f857601ba03ac333000d01ae718916f09f900be017801480bb136427687a7003900b62d1802c80b7442c2aa82fa802f010400b401d908e296c52c801d14be297482684e314ad00765128a5900b6233c00e9217146a264494086d10bde1b9452e405b94b2233c00e800d0026008c51a8f090d06252a02ac527048a090c02a404f812a212a026c33b000d011e04188508077016c4284039801a20e200dc4a70942003473881bb01fe38c48b784fd0036011c07880d9009e017401c926d215e10e433b879901de01940558e7e807313f4023800d0a2e001c40d8339259a1bfc9339149028602741c9879900ca051c08380390142013401d8aad09ca138202ec00d11a5014614088b28037003400d404d9cf233c46bd80d11ce9011e38082b714d1010632c889114d1003e2d7800e805f086c017403b826200ea00ec01d008101162e3804c807b15f41db402b9eca29ca012c0f1032e430a00dd0290375001e012800711f600ac0128e91000e35fc0058d5d020e42e40128e91000e35fc0058d5d020e051c1d383a3075602d47478e891d2a006c03581350c46185c89d8d91077d00ae01580071afe002c3258d5c8057009400388fa804b001c6bf800b1aba051c2508de30192031401580251d1500ae250800b1d26006c74780751bc603240038d7f1aba0a0c05c4025801612843fe8075004a0ec4015825b01f2014406b8e0c8057009400a8203042208247108e9500563832012c4a11bc603240038d7f001635740a380390092009467a8045003601d43fe8e8f007a3a4c2fd83e50c1e1c2406082ab252e38fa022c4a11bc603240038d7f001635740a38039009201148b14025804a011601e849d1d1d00f61d084311d1100962508de30192001c6bf800b1aba051c01c804922c6002c83e80748017002c058800b004a02cc6d880d901e233d401e8e91000e35fc0858e9311f60f943ad8044804b00f474883a7000e35fc0248025029a017465286450c4202cc6d8810b008d01760128e91000e35fc0a680b31b62042c21c8e8920fa33d40fa8627008f23ec02240259d22002c0b181ff008e0174652800b08723a240598db1000e35fc1898cf5026e3a2c1d98e95004a084c731405d80ba0f4c21c8e8880bb017474883a7000e35fc0598db10216024c20a88fb054e1a32049c05d1d220e9c0038d7f016636c4085800b02c63a4c47d8093008a13cc3138e950cf6039405291431d1502ce0038d7f001610d4748814d08723a2405b8e9311f633d491b8ca501b60f9414a403d8942002a012ce95041a081c7068e2105de0792005c4350005001e003800b0005001e059803d0016378c0b080cb1fbe42a43f881411aba36c4082814f004a447c67a80eb01d2068c7478e3f1d0a001c1e840cb8166002c3f888768193038c0648ca48167002c0b3800b019500f600580cb00160f6c7498e8f09620f84076400b9d26129474780b300160f9401e8cf4801702cc7f78c010166002c6d8810d09423a442528e8f074e03cc220819719ea0384818860f0ce21a6c21d90a108723a24238915902b23a2c73182e3010102ce2508e91094a3a3c7498d5d02a602cc06e8cf501c20f9407b8191001a36c416c81092062183c30c812881bb02cc6ae907d01b903de0598d5d02ba06ec07b80dd93fe0372059c4a101e6110474884a51d1e0e9c6ae80a7016636c2079d01303a612847498197033242a42528db11aba0424748815319ea3a3c07083e52062183c30c80f3001a049a079c2d91fd6004c09240ed871a3a2a072ce63040a082c7108ee91c1903760538db081af082c73140cb893a000a064c0dd017341f467a40b5873a0e8c745836b1d1102c62528e8e811312740444095909a02542718848812b4134427409382161472047c15d257d0226252800280af36543788ee523ca1bdc33e86f90c1616641a08533012608bc2a584dd00ae12cc139919d011e0da4162408780e6419446240859d9236342238eca80fb044c04f4073894e127c001406f85560052010c021011101b6010807c8063008401840038042000a003c021000d0066010801880d70084184400580420012034c0210d65017e01080b480ab00841b94051804211ca027c021225d011e01080848083235c2df87350e72154c46888d5007f164c29685cd0dee19f437c86910d8612d429f84e3099e42442d491c723da) (q (ReplayFast.packedGroup 6 0x1c39e8a0d142e2384025800c800f001c010800a800f129c003400b801e235c00888dd11be10344728a0d0a6a021c32e800b1191004646b80730062001e0038333007e00341588e7d0029003e40c88d7118e401437884271dca233411a88d9119a0c5440c817306320cfc02d8010801301ec004801711650026039800f067e002400688d711aa00647c08075117d006613a806e80170064005400d91a601cc00d800f0012003200dc00510950036006801a80130024904401980e6006200ec04f001d006e0118000801b003c23c800c8033002476a4001909e20f442680190b4e00042a68840803301cc428801b003100064268019009a00cc03980070672168c42886f320ca210c425805d000201b403580450109006e8328818803300640268073000e0ce42d18829000e46ac00a82ab10950066414804d048e20f4426801d0e2a015c424400b86a2002a00bc34d001d004603985e4801f01cc7cd800b80e6499c00885e30016003c009884a8023234c007c07324ce000400785c70022178c0018577001606dc0098843107a1cac74f8e9d088a111c74c8d811f86025a008c07324ce00040018073001e499c00080112386005c01481fd00a1005e8e18073002a206400792670556262445b88bb11721ccc05e88b480234044001400d809e000a004c5b300160024001800123e10026005834d0b66404c1a58073001245bc8e188191fae005407a807500ca006c6be8e810902111c73f400b80e61bfc00685b30016010c001400b801600348e1400b8b0a003c006800b00e60044038916f03f60142008c073002a00341858f0901e900360078073001216cc37381770022005400b902120561dcc7ee921b01a60e4c140800d094202ea00bc07300220054373800f00e20ad40c9800d0502490400b400d80e60024414800d00fa1244096401780e61b9c03881930372023c00a85e50a2600242bb82a505560a045348ee9235a005c93684a11e124864042401780e6179428985770dce01c40c982811dd246b42818585077a0be4959800d002e00e2008c0730a0616142bb82bb0f52416c8038edb1e1246ac00688391066436400f400d869a3c24006400980e61bfc2d98009069a232a004c5b3119616cc0048f090081003e0399148801700ec7d38330801301cc017400580e6001c0088021037211e4220808900e611f4006800f067600d40298275000a118400c80090626033492c82fd05da0bc42d082d709ea03bc0058db71ade36d46388da91b4201240a680e70531002e077800b004a362470a8eaf1cfe3b2465b87550092052c07382a8804b0b5c0558c5f1b0635f46b98d8d01ce05641058059039d002e76080991b0d002600c837f001a06b419f800900160f6c17e85a109ea03bc01283e51d8202ac6c34025998a026468440199d8e3b0c6c580fb1b71002e004800b1d82361c683814d011a40ec061400b8016331412a8d088017038412086130c9a19b424d849902e6285c38284d900ce43cc90287a708261ebc541804b150900266648db71ade36d48c6814d074e0152002c073011200440108479001e0cec23e81b9006a014c13a8247001a0b6422090cf004a04ec0238005001200dc6648da11b6e36d46d980e1231a0e9c013802b0c1e184c31f869b0c9a19b403184710ce6104c24d859300c215040df8144800b168c21183db01aa117400282fd1dae00b45a783e51851001622e85a3084630d4040802d007a0b3c3c38091000900260088021004a06e48678073011211e4007833b08fa00d40298275088200340058ec71d863a7c68583a7004e00ac04680e1018602fc30786130d361934238841302a6002400c8d6a80170044010800f067601cc044847908fa06e401a8053219e00940238275001a0b642208af100163a6c7608d071c263094013802b011a030c241816f02e6183c309869b0cda018c24d90090b26169c37b857503820b2a005c0110042003c19d8073011211e423e81b9006a014c8678025048e002c0348e9d1a12009c046824102e618347b1805f04ba02b465b84390eaa02ba02fd235141d011e12c81da801701cc0088021004a08640dc90cf0112003c19d800d0b460b6422083a7008e009c015816f00be01dc23886990d3a185c0948cc105da0bc421c800b1f9a335c68084f502d6447203bc15902a633cc7ae8cc080bf0e9c06780e10482401430786130dee1a6c326866d0cfa11c40318413093605642c985a700ba16ea023c3a70022110467c8077008d014e008844106a609bc74f8db31d363a741d380ab1b02009467c807707ca011e120860f0c261a6c326866d00c6104c24d849900a628f40b98046806b0cec0d78011088200340b68195209241ec0538461204600d41378e9f1d3633e46568e9d1b020e9c1f29155029a0156853860e806b168c11982a304b246ac86c805f05f20e240908189003a18ac31786910dfa36545168a6b0d4a28f2007c011004206e400685a3084611e4044807308fa0ccc04582cd202a169400780350692469403f823f20f6029c02a925908c218ac178843906fe1b0c03c8783052e0a74390927903da14f420584d709822a8a03cd157044a133420584c1145900d649d809e801f004400681b908fa048c37d862d00aa480c007803480ab0b340d785a3084611e40b6907b014e06242308121087e) (ReplayFast.packedGroup 2 0x2001c0018013001200740024009800e000c0108012800f00240028002800300340008009012a2142001c00d0016002446c88d7000e235482685a7117e235c29688d51fe61bf42f986f70cfa01cc00383030b7a11ac00181af06c6156c8e780891cf5002e00788c4800f002c220800f11ae))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21964 : (runProg 6 (evenMask 217) (s21964,get4 s21964 0) p21964).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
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
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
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
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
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
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z608 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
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
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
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
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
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
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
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
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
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
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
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
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3911 := (m.poolC true [25] [1, 2] 1 0 (by decide))
  have Z3943 := (m.poolC true [44] [1, 2] 1 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3991 := (m.poolC true [13, 26] [2] 0 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z4001 := (m.poolC true [13, 37] [1] 0 0 (by decide))
  have Z4003 := (m.poolC true [13, 37] [2] 0 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4013 := (m.poolC true [13, 42] [1] 0 0 (by decide))
  have Z4014 := (m.poolC true [13, 42] [1] 1 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4017 := (m.poolC true [13, 44] [1] 0 0 (by decide))
  have Z4019 := (m.poolC true [13, 44] [2] 0 0 (by decide))
  have Z4031 := (m.poolC true [13, 50] [2] 0 0 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4037 := (m.poolC true [13, 59] [1] 0 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4049 := (m.poolC true [14, 21] [1] 0 0 (by decide))
  have Z4053 := (m.poolC true [14, 22] [1] 0 0 (by decide))
  have Z4061 := (m.poolC true [14, 26] [1] 0 0 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4063 := (m.poolC true [14, 26] [2] 0 0 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4065 := (m.poolC true [14, 28] [1] 0 0 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4085 := (m.poolC true [14, 42] [1] 0 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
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
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4129 := (m.poolC true [21, 26] [1] 0 0 (by decide))
  have Z4131 := (m.poolC true [21, 26] [2] 0 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4243 := (m.poolC true [22, 59] [2] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4333 := (m.poolC true [26, 42] [1] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4337 := (m.poolC true [26, 44] [1] 0 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [2] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4349 := (m.poolC true [26, 50] [1] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4357 := (m.poolC true [26, 59] [1] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4397 := (m.poolC true [28, 49] [1] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4481 := (m.poolC true [37, 44] [1] 0 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4483 := (m.poolC true [37, 44] [2] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4521 := (m.poolC true [38, 44] [1] 0 0 (by decide))
  have Z4523 := (m.poolC true [38, 44] [2] 0 0 (by decide))
  have Z4529 := (m.poolC true [38, 49] [1] 0 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4535 := (m.poolC true [38, 50] [2] 0 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4543 := (m.poolC true [38, 59] [2] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4603 := (m.poolC true [42, 50] [2] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4637 := (m.poolC true [44, 59] [1] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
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
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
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
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [21, 38, 50] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [22, 37, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 38, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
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
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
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
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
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
  have Z5923 := (m.poolC false [33] [48, 60] 1 0 (by decide))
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
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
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
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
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
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6379 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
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
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h27 h30 h32 h46 h64 h78 h91 h96 h106 h109 h110 h111 h112 h115 h120 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u42 := (R u106 Z2136 106)
  have u102 := (R u112 (R u110 (R u106 Z2385 106) 110) 112)
  have u126 := (R u112 (R u110 (R u106 Z2386 106) 110) 112)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s21964 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4681 u124 124),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u4 Z973 4),(R (R Z5408 u115 115) u120 120),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R Z2028 u111 111),(R (R Z6568 u30 30) u64 64),(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨Z3359,Z7499,Z3359,Z3359⟩⟩,⟨⟨(R u68 Z172 68),(R (R Z4874 u78 78) u126 126),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1137,(R (R Z5563 u109 109) u124 124),Z1137,Z1137⟩,⟨(R u112 (R u106 Z2281 106) 112),Z6791,(R u112 (R u106 Z2281 106) 112),(R u112 (R u106 Z2281 106) 112)⟩,⟨Z3675,(R (R Z7731 u64 64) u111 111),Z3675,Z3675⟩⟩,⟨⟨(R u68 Z379 68),(R (R Z5009 u15 15) u124 124),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u32 Z1406 32),(R (R (R Z5864 u115 115) u120 120) u126 126),(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨(R u53 Z2721 53),(R Z7015 u64 64),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3881⟩,⟨⟨Z653,(R (R Z5193 u27 27) u91 91),Z653,Z653⟩,⟨Z1771,Z6250,Z1771,Z1771⟩,⟨(R u121 Z2936 121),(R Z7264 u64 64),(R u121 Z2936 121),(R u121 Z2936 121)⟩,(R (R Z4254 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u65 Z24 65),(R (R (R Z4743 u15 15) u78 78) u109 109),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u68 Z1012 68),(R (R (R Z5445 u27 27) u91 91) u102 102),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u57 Z2102 57),(R Z6662 u111 111),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3422,(R (R Z7596 u30 30) u64 64),Z3422,Z3422⟩⟩,⟨⟨(R u65 Z219 65),(R (R Z4900 u78 78) u120 120),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1181,(R (R (R Z5699 u102 102) u115 115) u124 124),Z1181,Z1181⟩,⟨(R u112 (R u110 Z2493 110) 112),(R (R Z6845 u30 30) u111 111),(R u112 (R u110 Z2493 110) 112),(R u112 (R u110 Z2493 110) 112)⟩,⟨Z3732,Z7797,Z3732,Z3732⟩⟩,⟨⟨Z440,(R (R (R Z5047 u15 15) u115 115) u120 120),Z440,Z440⟩,⟨Z1476,Z5994,Z1476,Z1476⟩,⟨(R u117 Z2747 117),Z7062,(R u117 Z2747 117),(R u117 Z2747 117)⟩,(R Z4014 u78 78)⟩,⟨⟨Z745,(R Z5252 u102 102),Z745,Z745⟩,⟨(R u4 Z1831 4),Z6322,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u121 Z2981 121),(R Z7319 u64 64),(R u121 Z2981 121),(R u121 Z2981 121)⟩,(R (R (R Z4356 u27 27) u91 91) u120 120)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R (R Z4802 u27 27) u78 78) u91 91),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u117 Z1065 117),(R (R (R Z5473 u27 27) u91 91) u109 109),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z2189,Z6724,Z2189,Z2189⟩,⟨Z3493,Z7654,Z3493,Z3493⟩⟩,⟨⟨(R Z306 u15 15),(R Z4941 u15 15),(R Z306 u15 15),(R Z306 u15 15)⟩,⟨(R (R Z1234 u96 96) u120 120),(R (R Z5748 u120 120) u126 126),(R (R Z1234 u96 96) u120 120),(R (R Z1234 u96 96) u120 120)⟩,⟨Z2581,(R Z6900 u64 64),Z2581,Z2581⟩,⟨Z3787,(R Z7836 u64 64),Z3787,Z3787⟩⟩,⟨⟨(R Z543 u91 91),Z5077,(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R u32 Z1555 32),Z6070,(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨(R u53 Z2808 53),Z7093,(R u53 Z2808 53),(R u53 Z2808 53)⟩,(R Z4080 u15 15)⟩,⟨⟨(R u1 Z819 1),(R (R Z5288 u109 109) u120 120),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1865,Z6402,Z1865,Z1865⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7405,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩,(R (R Z4498 u102 102) u120 120)⟩⟩,⟨⟨⟨(R u4 Z155 4),(R (R (R Z4845 u78 78) u102 102) u120 120),(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1118,(R (R (R (R Z5499 u27 27) u91 91) u115 115) u120 120),Z1118,Z1118⟩,⟨(R Z2237 u111 111),Z6766,(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨Z3589,(R Z7695 u30 30),Z3589,Z3589⟩⟩,⟨⟨(R u4 Z341 4),(R (R Z4976 u15 15) u124 124),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1315,(R (R Z5825 u109 109) u124 124),Z1315,Z1315⟩,⟨Z2670,(R Z6970 u64 64),Z2670,Z2670⟩,Z3854⟩,⟨⟨(R u68 Z581 68),(R Z5146 u126 126),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R (R u32 (R Z1630 u30 30) 32) u64 64),Z6150,(R (R u32 (R Z1630 u30 30) 32) u64 64),(R (R u32 (R Z1630 u30 30) 32) u64 64)⟩,⟨(R Z2883 u64 64),Z7143,(R Z2883 u64 64),(R Z2883 u64 64)⟩,(R (R Z4131 u27 27) u91 91)⟩,⟨⟨Z905,(R (R (R Z5324 u27 27) u91 91) u124 124),Z905,Z905⟩,⟨Z1982,(R Z6489 u64 64),Z1982,Z1982⟩,⟨(R Z3258 u111 111),(R Z7451 u30 30),(R Z3258 u111 111),(R Z3258 u111 111)⟩,Z4600⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R (R Z4697 u115 115) u124 124),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u4 Z982 4),(R (R Z5415 u124 124) u126 126),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z2036,Z6602,Z2036,Z2036⟩,⟨Z3378,Z7514,Z3378,Z3378⟩⟩,⟨⟨(R u1 Z176 1),(R (R (R Z4880 u78 78) u109 109) u124 124),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1153,(R (R Z5660 u102 102) u124 124),Z1153,Z1153⟩,⟨(R Z2318 u46 46),(R Z6805 u64 64),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3686,(R (R Z7747 u30 30) u64 64),Z3686,Z3686⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z5024 u15 15) u115 115),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1441 u91 91) u96 96),(R (R (R Z5869 u120 120) u124 124) u126 126),(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨(R u53 Z2728 53),(R Z7030 u64 64),(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3885⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R Z5208 u27 27) u91 91),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1796,Z6266,Z1796,Z1796⟩,⟨(R u121 Z2942 121),(R Z7286 u64 64),(R u121 Z2942 121),(R u121 Z2942 121)⟩,(R (R (R Z4322 u27 27) u91 91) u102 102)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R (R Z4769 u27 27) u78 78) u91 91),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1023,(R (R (R (R Z5450 u27 27) u91 91) u102 102) u120 120),Z1023,Z1023⟩,⟨(R u121 Z2123 121),(R Z6672 u64 64),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3430,(R (R Z7631 u64 64) u111 111),Z3430,Z3430⟩⟩,⟨⟨Z248,(R Z4904 u15 15),Z248,Z248⟩,⟨Z1189,(R (R Z5706 u102 102) u124 124),Z1189,Z1189⟩,⟨(R u112 Z2497 112),(R Z6853 u111 111),(R u112 Z2497 112),(R u112 Z2497 112)⟩,⟨Z3738,(R Z7805 u111 111),Z3738,Z3738⟩⟩,⟨⟨(R Z464 u42 42),(R (R Z5053 u15 15) u120 120),(R Z464 u42 42),(R Z464 u42 42)⟩,⟨Z1495,Z6010,Z1495,Z1495⟩,⟨(R u117 Z2752 117),Z7068,(R u117 Z2752 117),(R u117 Z2752 117)⟩,(R (R Z4031 u78 78) u115 115)⟩,⟨⟨(R Z755 u111 111),Z5259,(R Z755 u111 111),(R Z755 u111 111)⟩,⟨(R u4 Z1837 4),Z6342,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u57 Z3001 57),(R Z7352 u64 64),(R u57 Z3001 57),(R u57 Z3001 57)⟩,(R (R (R Z4362 u27 27) u91 91) u126 126)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R (R (R (R Z4808 u27 27) u78 78) u91 91) u115 115),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1088,(R (R (R Z5479 u27 27) u91 91) u126 126),Z1088,Z1088⟩,⟨Z2197,Z6734,Z2197,Z2197⟩,⟨Z3503,(R Z7666 u64 64),Z3503,Z3503⟩⟩,⟨⟨Z322,(R (R (R Z4955 u15 15) u27 27) u91 91),Z322,Z322⟩,⟨(R u57 Z1254 57),(R (R Z5792 u109 109) u120 120),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2607,(R Z6931 u64 64),Z2607,Z2607⟩,⟨Z3803,(R Z7848 u64 64),Z3803,Z3803⟩⟩,⟨⟨(R u4 Z551 4),(R (R (R Z5094 u27 27) u91 91) u109 109),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1593,Z6082,Z1593,Z1593⟩,⟨(R u53 Z2818 53),(R Z7108 u30 30),(R u53 Z2818 53),(R u53 Z2818 53)⟩,(R (R Z4104 u15 15) u115 115)⟩,⟨⟨(R u65 Z845 65),(R (R Z5303 u115 115) u120 120),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u53 Z1885 53),Z6422,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7421,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩,(R Z4521 u109 109)⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z4850 u78 78),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1123,(R (R (R (R Z5503 u27 27) u91 91) u120 120) u124 124),Z1123,Z1123⟩,⟨(R Z2241 u111 111),Z6770,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3595,Z7703,Z3595,Z3595⟩⟩,⟨⟨(R u4 Z351 4),(R (R Z4993 u15 15) u102 102),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1322,(R (R (R Z5833 u109 109) u120 120) u126 126),Z1322,Z1322⟩,⟨Z2674,(R Z6981 u64 64),Z2674,Z2674⟩,Z3861⟩,⟨⟨(R u68 Z589 68),(R Z5162 u124 124),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u1 Z1666 1),Z6174,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u57 Z2918 57),(R Z7166 u64 64),(R u57 Z2918 57),(R u57 Z2918 57)⟩,(R Z4182 u126 126)⟩,⟨⟨Z914,(R (R Z5361 u102 102) u126 126),Z914,Z914⟩,⟨Z1998,Z6502,Z1998,Z1998⟩,⟨(R (R (R (R Z3312 u96 96) u120 120) u124 124) u126 126),Z7459,(R (R (R (R Z3312 u96 96) u120 120) u124 124) u126 126),(R (R (R (R Z3312 u96 96) u120 120) u124 124) u126 126)⟩,(R Z4609 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4721 u124 124) u126 126),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u4 Z989 4),(R (R Z5422 u27 27) u91 91),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R Z2052 u48 48),Z6622,(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨Z3386,(R Z7538 u64 64),Z3386,Z3386⟩⟩,⟨⟨(R u65 Z202 65),(R (R Z4890 u78 78) u120 120),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1161,(R (R Z5675 u102 102) u115 115),Z1161,Z1161⟩,⟨Z2412,Z6823,Z2412,Z2412⟩,⟨Z3696,(R (R Z7762 u30 30) u64 64),Z3696,Z3696⟩⟩,⟨⟨(R u65 Z421 65),(R Z5028 u15 15),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R (R Z1445 u91 91) u96 96) u124 124),Z5962,(R (R (R Z1445 u91 91) u96 96) u124 124),(R (R (R Z1445 u91 91) u96 96) u124 124)⟩,⟨(R u53 Z2736 53),Z7042,(R u53 Z2736 53),(R u53 Z2736 53)⟩,(R (R Z3976 u15 15) u78 78)⟩,⟨⟨Z732,(R (R Z5216 u27 27) u91 91),Z732,Z732⟩,⟨(R Z1815 u115 115),Z6286,(R Z1815 u115 115),(R Z1815 u115 115)⟩,⟨Z2946,Z7295,Z2946,Z2946⟩,(R (R (R Z4337 u27 27) u91 91) u109 109)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4779 u78 78) u115 115),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u53 Z1039 53),(R (R Z5455 u27 27) u91 91),(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨(R u110 (R u106 Z2173 106) 110),(R Z6702 u111 111),(R u110 (R u106 Z2173 106) 110),(R u110 (R u106 Z2173 106) 110)⟩,⟨Z3469,Z7638,Z3469,Z3469⟩⟩,⟨⟨Z254,(R (R Z4918 u15 15) u124 124),Z254,Z254⟩,⟨(R u32 Z1197 32),(R Z5722 u124 124),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨(R u112 (R Z2505 u111 111) 112),Z6861,(R u112 (R Z2505 u111 111) 112),(R u112 (R Z2505 u111 111) 112)⟩,⟨Z3756,(R Z7817 u64 64),Z3756,Z3756⟩⟩,⟨⟨Z493,Z5062,Z493,Z493⟩,⟨Z1499,Z6030,Z1499,Z1499⟩,⟨(R u53 Z2757 53),(R Z7072 u30 30),(R u53 Z2757 53),(R u53 Z2757 53)⟩,(R Z4049 u15 15)⟩,⟨⟨(R u32 Z770 32),(R Z5265 u124 124),(R u32 Z770 32),(R u32 Z770 32)⟩,⟨(R u68 Z1853 68),Z6358,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u57 Z3013 57),(R (R Z7361 u30 30) u64 64),(R u57 Z3013 57),(R u57 Z3013 57)⟩,(R Z4406 u120 120)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R (R Z4812 u27 27) u78 78) u91 91),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1104,(R (R (R (R Z5485 u27 27) u91 91) u109 109) u124 124),Z1104,Z1104⟩,⟨Z2210,(R Z6738 u30 30),Z2210,Z2210⟩,⟨Z3531,(R Z7675 u111 111),Z3531,Z3531⟩⟩,⟨⟨Z329,(R (R (R (R Z4961 u15 15) u27 27) u91 91) u115 115),Z329,Z329⟩,⟨(R u121 Z1271 121),(R Z5804 u124 124),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2623,Z6940,Z2623,Z2623⟩,Z3827⟩,⟨⟨(R u4 Z560 4),(R (R (R Z5099 u27 27) u91 91) u124 124),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R (R Z1600 u91 91) u96 96),Z6106,(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,⟨(R u53 Z2822 53),Z7123,(R u53 Z2822 53),(R u53 Z2822 53)⟩,(R (R Z4112 u15 15) u124 124)⟩,⟨⟨Z879,(R (R Z5310 u124 124) u126 126),Z879,Z879⟩,⟨Z1928,Z6450,Z1928,Z1928⟩,⟨(R (R (R Z3182 u30 30) u46 46) u64 64),(R Z7433 u64 64),(R (R (R Z3182 u30 30) u46 46) u64 64),(R (R (R Z3182 u30 30) u46 46) u64 64)⟩,(R Z4535 u115 115)⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R Z4855 u78 78) u120 120),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1127,(R (R (R Z5507 u27 27) u91 91) u124 124),Z1127,Z1127⟩,⟨(R (R Z2264 u42 42) u48 48),(R Z6778 u64 64),(R (R Z2264 u42 42) u48 48),(R (R Z2264 u42 42) u48 48)⟩,⟨Z3620,Z7713,Z3620,Z3620⟩⟩,⟨⟨(R u68 Z365 68),(R (R (R Z4999 u15 15) u102 102) u124 124),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1331,(R (R Z5837 u109 109) u126 126),Z1331,Z1331⟩,⟨Z2683,Z6990,Z2683,Z2683⟩,Z3873⟩,⟨⟨Z608,(R (R Z5169 u109 109) u124 124),Z608,Z608⟩,⟨(R u65 Z1700 65),Z6206,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u57 Z2927 57),Z7191,(R u57 Z2927 57),(R u57 Z2927 57)⟩,Z4218⟩,⟨⟨Z940,(R Z5385 u115 115),Z940,Z940⟩,⟨Z2009,Z6526,Z2009,Z2009⟩,⟨Z3337,(R Z7467 u64 64),Z3337,Z3337⟩,(R Z4626 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R (R Z4736 u15 15) u27 27) u78 78) u91 91),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u68 Z1004 68),(R (R (R Z5427 u27 27) u91 91) u120 120),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u112 Z2065 112),(R Z6642 u111 111),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z3415,Z7567,Z3415,Z3415⟩⟩,⟨⟨(R u65 Z212 65),(R (R (R Z4896 u78 78) u115 115) u126 126),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1177,(R (R (R Z5683 u102 102) u109 109) u120 120),Z1177,Z1177⟩,⟨(R (R Z2423 u15 15) u48 48),Z6833,(R (R Z2423 u15 15) u48 48),(R (R Z2423 u15 15) u48 48)⟩,⟨Z3726,(R Z7781 u64 64),Z3726,Z3726⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z5035 u15 15) u109 109),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1470 u30 30),Z5978,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u117 Z2741 117),Z7056,(R u117 Z2741 117),(R u117 Z2741 117)⟩,(R (R Z4001 u78 78) u102 102)⟩,⟨⟨Z737,(R (R (R Z5220 u27 27) u91 91) u126 126),Z737,Z737⟩,⟨(R u4 Z1822 4),Z6306,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u57 Z2951 57),Z7301,(R u57 Z2951 57),(R u57 Z2951 57)⟩,(R (R Z4346 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R (R Z4784 u27 27) u78 78) u91 91),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u117 Z1053 117),(R (R (R Z5460 u27 27) u91 91) u120 120),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u110 (R u106 Z2180 106) 110),Z6716,(R u110 (R u106 Z2180 106) 110),(R u110 (R u106 Z2180 106) 110)⟩,⟨Z3475,(R Z7647 u30 30),Z3475,Z3475⟩⟩,⟨⟨(R (R Z280 u78 78) u102 102),(R (R Z4929 u15 15) u109 109),(R (R Z280 u78 78) u102 102),(R (R Z280 u78 78) u102 102)⟩,⟨(R Z1229 u96 96),(R (R Z5728 u109 109) u120 120),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R Z6882 u64 64) u111 111),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3778,(R Z7822 u64 64),Z3778,Z3778⟩⟩,⟨⟨Z526,(R Z5070 u124 124),Z526,Z526⟩,⟨(R (R (R Z1549 u78 78) u96 96) u126 126),Z6050,(R (R (R Z1549 u78 78) u96 96) u126 126),(R (R (R Z1549 u78 78) u96 96) u126 126)⟩,⟨(R u53 Z2763 53),Z7080,(R u53 Z2763 53),(R u53 Z2763 53)⟩,(R (R (R Z4063 u15 15) u27 27) u91 91)⟩,⟨⟨(R u112 Z793 112),(R Z5281 u120 120),(R u112 Z793 112),(R u112 Z793 112)⟩,⟨(R u68 Z1860 68),Z6379,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R Z3073 u64 64),(R (R Z7396 u64 64) u111 111),(R Z3073 u64 64),(R Z3073 u64 64)⟩,(R (R Z4482 u102 102) u109 109)⟩⟩,⟨⟨⟨(R u4 Z147 4),(R (R Z4838 u78 78) u102 102),(R u4 Z147 4),(R u4 Z147 4)⟩,⟨Z1113,(R (R (R Z5495 u27 27) u91 91) u120 120),Z1113,Z1113⟩,⟨Z2224,Z6743,Z2224,Z2224⟩,⟨Z3557,(R (R Z7686 u64 64) u111 111),Z3557,Z3557⟩⟩,⟨⟨Z334,(R (R (R Z4965 u15 15) u27 27) u91 91),Z334,Z334⟩,⟨Z1288,(R Z5813 u120 120),Z1288,Z1288⟩,⟨Z2666,Z6960,Z2666,Z2666⟩,Z3831⟩,⟨⟨(R u4 Z566 4),(R (R Z5135 u102 102) u124 124),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u32 Z1612 32),(R Z6130 u30 30),(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨Z2871,(R (R Z7134 u30 30) u111 111),Z2871,Z2871⟩,(R Z4118 u15 15)⟩,⟨⟨Z895,(R (R Z5316 u27 27) u91 91),Z895,Z895⟩,⟨(R Z1949 u46 46),Z6469,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R Z3233 u64 64),Z7442,(R Z3233 u64 64),(R Z3233 u64 64)⟩,(R Z4546 u126 126)⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R Z4868 u78 78) u109 109),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1132,(R Z5534 u109 109),Z1132,Z1132⟩,⟨(R u112 (R u106 Z2269 106) 112),(R Z6783 u30 30),(R u112 (R u106 Z2269 106) 112),(R u112 (R u106 Z2269 106) 112)⟩,⟨Z3645,Z7721,Z3645,Z3645⟩⟩,⟨⟨(R u68 Z372 68),(R (R Z5004 u15 15) u109 109),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1338,(R (R Z5858 u120 120) u126 126),Z1338,Z1338⟩,⟨(R (R Z2715 u115 115) u120 120),(R Z7008 u64 64),(R (R Z2715 u115 115) u120 120),(R (R Z2715 u115 115) u120 120)⟩,Z3877⟩,⟨⟨(R (R Z647 u78 78) u109 109),(R (R Z5188 u120 120) u126 126),(R (R Z647 u78 78) u109 109),(R (R Z647 u78 78) u109 109)⟩,⟨(R Z1736 u42 42),Z6226,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u121 Z2932 121),Z7243,(R u121 Z2932 121),(R u121 Z2932 121)⟩,(R Z4240 u120 120)⟩,⟨⟨(R (R Z967 u91 91) u115 115),(R (R Z5395 u109 109) u126 126),(R (R Z967 u91 91) u115 115),(R (R Z967 u91 91) u115 115)⟩,⟨(R Z2024 u111 111),(R Z6550 u30 30),(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨Z3352,(R Z7482 u64 64),Z3352,Z3352⟩,(R (R Z4639 u109 109) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4683 u124 124),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u4 Z976 4),(R (R Z5409 u115 115) u124 124),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R Z2029 u111 111),Z6570,(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨Z3373,(R Z7502 u30 30),Z3373,Z3373⟩⟩,⟨⟨(R u68 Z173 68),(R Z4875 u78 78),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1143,(R Z5574 u124 124),Z1143,Z1143⟩,⟨Z2308,(R Z6792 u64 64),Z2308,Z2308⟩,⟨Z3677,(R Z7732 u64 64),Z3677,Z3677⟩⟩,⟨⟨Z384,(R (R Z5010 u15 15) u126 126),Z384,Z384⟩,⟨(R u32 Z1407 32),(R (R Z5865 u115 115) u120 120),(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨(R u53 Z2722 53),Z7017,(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3882⟩,⟨⟨Z654,(R Z5196 u102 102),Z654,Z654⟩,⟨Z1773,(R Z6254 u30 30),Z1773,Z1773⟩,⟨(R u121 Z2937 121),(R Z7271 u64 64),(R u121 Z2937 121),(R u121 Z2937 121)⟩,(R Z4303 u124 124)⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z4745 u15 15) u78 78),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u68 Z1013 68),(R (R (R (R Z5446 u27 27) u91 91) u102 102) u109 109),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u121 (R u106 Z2112 106) 121),Z6666,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨Z3424,(R Z7604 u64 64),Z3424,Z3424⟩⟩,⟨⟨Z225,(R (R (R Z4901 u78 78) u124 124) u126 126),Z225,Z225⟩,⟨Z1182,(R (R (R Z5700 u102 102) u115 115) u126 126),Z1182,Z1182⟩,⟨(R u112 (R u110 Z2494 110) 112),(R Z6846 u30 30),(R u112 (R u110 Z2494 110) 112),(R u112 (R u110 Z2494 110) 112)⟩,⟨Z3733,(R Z7800 u111 111),Z3733,Z3733⟩⟩,⟨⟨Z452,(R (R (R Z5048 u15 15) u115 115) u124 124),Z452,Z452⟩,⟨Z1478,Z5998,Z1478,Z1478⟩,⟨(R u117 Z2748 117),Z7063,(R u117 Z2748 117),(R u117 Z2748 117)⟩,(R Z4016 u78 78)⟩,⟨⟨Z748,(R (R Z5253 u102 102) u115 115),Z748,Z748⟩,⟨(R u4 Z1833 4),Z6326,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u121 (R u106 Z2982 106) 121),(R Z7333 u30 30),(R u121 (R u106 Z2982 106) 121),(R u121 (R u106 Z2982 106) 121)⟩,(R (R (R Z4357 u27 27) u91 91) u124 124)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R (R Z4804 u27 27) u78 78) u91 91),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u117 Z1067 117),(R (R (R Z5476 u27 27) u91 91) u115 115),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2191,Z6725,Z2191,Z2191⟩,⟨Z3495,Z7655,Z3495,Z3495⟩⟩,⟨⟨(R Z307 u15 15),(R (R Z4949 u15 15) u124 124),(R Z307 u15 15),(R Z307 u15 15)⟩,⟨Z1235,(R Z5749 u120 120),Z1235,Z1235⟩,⟨Z2582,Z6910,Z2582,Z2582⟩,⟨Z3789,(R (R Z7841 u64 64) u111 111),Z3789,Z3789⟩⟩,⟨⟨(R Z544 u91 91),(R (R Z5088 u27 27) u91 91),(R Z544 u91 91),(R Z544 u91 91)⟩,⟨(R u32 Z1557 32),Z6074,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R u53 Z2809 53),(R Z7094 u64 64),(R u53 Z2809 53),(R u53 Z2809 53)⟩,(R Z4085 u15 15)⟩,⟨⟨(R u1 Z823 1),(R (R Z5289 u109 109) u124 124),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1871,Z6406,Z1871,Z1871⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7409,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩,(R (R Z4502 u102 102) u124 124)⟩⟩,⟨⟨⟨(R u4 Z156 4),(R (R (R Z4846 u78 78) u102 102) u124 124),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1119,(R (R (R (R Z5500 u27 27) u91 91) u115 115) u124 124),Z1119,Z1119⟩,⟨(R Z2238 u111 111),Z6767,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨Z3591,(R (R Z7696 u30 30) u64 64),Z3591,Z3591⟩⟩,⟨⟨(R u4 Z345 4),(R (R Z4977 u15 15) u126 126),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1317,(R (R (R Z5828 u109 109) u115 115) u120 120),Z1317,Z1317⟩,⟨Z2671,Z6976,Z2671,Z2671⟩,Z3858⟩,⟨⟨(R u68 Z583 68),Z5147,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R (R u32 (R Z1632 u30 30) 32) u64 64),(R Z6158 u111 111),(R (R u32 (R Z1632 u30 30) 32) u64 64),(R (R u32 (R Z1632 u30 30) 32) u64 64)⟩,⟨(R u57 Z2914 57),(R Z7144 u64 64),(R u57 Z2914 57),(R u57 Z2914 57)⟩,(R Z4158 u109 109)⟩,⟨⟨Z908,(R (R (R Z5325 u27 27) u91 91) u126 126),Z908,Z908⟩,⟨Z1984,(R Z6490 u64 64),Z1984,Z1984⟩,⟨(R Z3260 u111 111),(R (R Z7452 u30 30) u64 64),(R Z3260 u111 111),(R Z3260 u111 111)⟩,(R Z4603 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R Z4698 u115 115) u124 124),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u4 Z984 4),(R Z5416 u124 124),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z2040,Z6606,Z2040,Z2040⟩,⟨Z3382,(R Z7521 u64 64),Z3382,Z3382⟩⟩,⟨⟨(R u1 Z180 1),(R (R (R Z4881 u78 78) u109 109) u126 126),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1154,(R (R Z5661 u102 102) u126 126),Z1154,Z1154⟩,⟨(R Z2319 u46 46),(R Z6817 u64 64),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3689,(R (R Z7753 u30 30) u64 64),Z3689,Z3689⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z5025 u15 15) u120 120),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R (R Z1442 u91 91) u96 96) u124 124),Z5923,(R (R (R Z1442 u91 91) u96 96) u124 124),(R (R (R Z1442 u91 91) u96 96) u124 124)⟩,⟨(R u53 Z2729 53),(R (R Z7035 u64 64) u111 111),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3886⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R (R Z5210 u27 27) u91 91) u102 102),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1802,Z6270,Z1802,Z1802⟩,⟨(R u121 Z2943 121),(R (R Z7291 u64 64) u111 111),(R u121 Z2943 121),(R u121 Z2943 121)⟩,(R (R Z4328 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4772 u78 78) u102 102),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u53 Z1027 53),(R (R (R (R Z5451 u27 27) u91 91) u102 102) u124 124),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u121 Z2125 121),(R Z6678 u111 111),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3455,(R Z7633 u30 30),Z3455,Z3455⟩⟩,⟨⟨Z249,(R (R Z4909 u15 15) u102 102),Z249,Z249⟩,⟨(R u32 Z1191 32),Z5719,(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨(R u112 Z2498 112),Z6854,(R u112 Z2498 112),(R u112 Z2498 112)⟩,⟨Z3739,Z7806,Z3739,Z3739⟩⟩,⟨⟨(R Z466 u42 42),(R (R Z5055 u15 15) u124 124),(R Z466 u42 42),(R Z466 u42 42)⟩,⟨Z1496,(R Z6018 u111 111),Z1496,Z1496⟩,⟨(R u53 Z2754 53),Z7069,(R u53 Z2754 53),(R u53 Z2754 53)⟩,(R (R Z4034 u78 78) u120 120)⟩,⟨⟨(R Z756 u111 111),(R Z5260 u109 109),(R Z756 u111 111),(R Z756 u111 111)⟩,⟨(R u4 Z1838 4),(R Z6346 u64 64),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u57 Z3002 57),(R Z7353 u30 30),(R u57 Z3002 57),(R u57 Z3002 57)⟩,(R (R Z4366 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R (R (R (R Z4809 u27 27) u78 78) u91 91) u120 120),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R Z1098 u30 30),(R (R Z5480 u27 27) u91 91),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2198,Z6735,Z2198,Z2198⟩,⟨Z3505,(R Z7670 u111 111),Z3505,Z3505⟩⟩,⟨⟨Z323,(R (R (R Z4957 u15 15) u27 27) u91 91),Z323,Z323⟩,⟨(R Z1256 u27 27),(R (R Z5793 u109 109) u124 124),(R Z1256 u27 27),(R Z1256 u27 27)⟩,⟨Z2608,Z6933,Z2608,Z2608⟩,⟨Z3806,(R (R Z7852 u64 64) u111 111),Z3806,Z3806⟩⟩,⟨⟨(R u4 Z554 4),(R (R Z5096 u27 27) u91 91),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1594,Z6094,Z1594,Z1594⟩,⟨(R u53 Z2819 53),Z7112,(R u53 Z2819 53),(R u53 Z2819 53)⟩,(R (R Z4106 u15 15) u120 120)⟩,⟨⟨(R u65 Z851 65),(R (R Z5305 u115 115) u126 126),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u117 Z1909 117),Z6425,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R (R Z3179 u46 46) u64 64),(R Z7424 u30 30),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩,(R Z4523 u109 109)⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R Z4851 u78 78) u109 109),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1124,(R (R (R (R Z5504 u27 27) u91 91) u120 120) u126 126),Z1124,Z1124⟩,⟨Z2242,Z6773,Z2242,Z2242⟩,⟨Z3596,(R Z7704 u64 64),Z3596,Z3596⟩⟩,⟨⟨(R u4 Z352 4),(R (R Z4996 u15 15) u102 102),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1325,(R (R Z5834 u109 109) u120 120),Z1325,Z1325⟩,⟨Z2675,Z6985,Z2675,Z2675⟩,Z3862⟩,⟨⟨(R u68 Z592 68),Z5164,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u65 Z1689 65),Z6182,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u57 Z2920 57),(R (R Z7171 u64 64) u111 111),(R u57 Z2920 57),(R u57 Z2920 57)⟩,(R (R Z4194 u27 27) u91 91)⟩,⟨⟨Z915,(R Z5365 u109 109),Z915,Z915⟩,⟨Z2003,Z6506,Z2003,Z2003⟩,⟨Z3317,(R Z7460 u64 64),Z3317,Z3317⟩,(R Z4610 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4722 u124 124) u126 126),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u4 Z990 4),(R (R (R Z5423 u27 27) u91 91) u109 109),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R Z2055 u48 48),(R Z6626 u64 64),(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨Z3390,(R Z7556 u64 64),Z3390,Z3390⟩⟩,⟨⟨(R u65 Z206 65),(R (R Z4891 u78 78) u124 124),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1163,(R (R Z5677 u102 102) u124 124),Z1163,Z1163⟩,⟨Z2413,(R Z6828 u64 64),Z2413,Z2413⟩,⟨Z3719,(R (R (R Z7767 u30 30) u64 64) u111 111),Z3719,Z3719⟩⟩,⟨⟨(R u65 Z422 65),(R (R (R Z5032 u15 15) u109 109) u120 120),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1446 u96 96) u124 124),Z5966,(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨(R u117 Z2737 117),(R Z7043 u30 30),(R u117 Z2737 117),(R u117 Z2737 117)⟩,(R Z3987 u78 78)⟩,⟨⟨Z733,(R (R (R Z5217 u27 27) u91 91) u115 115),Z733,Z733⟩,⟨(R Z1816 u115 115),Z6294,(R Z1816 u115 115),(R Z1816 u115 115)⟩,⟨(R u57 Z2947 57),Z7296,(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R (R (R Z4338 u27 27) u91 91) u109 109)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4780 u78 78) u120 120),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u53 Z1041 53),(R (R (R Z5456 u27 27) u91 91) u109 109),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u110 (R u106 Z2174 106) 110),(R (R Z6706 u64 64) u111 111),(R u110 (R u106 Z2174 106) 110),(R u110 (R u106 Z2174 106) 110)⟩,⟨Z3470,Z7641,Z3470,Z3470⟩⟩,⟨⟨(R Z275 u78 78),(R (R (R Z4922 u15 15) u27 27) u91 91),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1205,(R Z5723 u126 126),Z1205,Z1205⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6868 u64 64),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3757,Z7818,Z3757,Z3757⟩⟩,⟨⟨(R (R Z514 u15 15) u27 27),Z5064,(R (R Z514 u15 15) u27 27),(R (R Z514 u15 15) u27 27)⟩,⟨Z1531,Z6038,Z1531,Z1531⟩,⟨(R u53 Z2758 53),Z7073,(R u53 Z2758 53),(R u53 Z2758 53)⟩,(R Z4053 u15 15)⟩,⟨⟨(R u32 Z772 32),Z5267,(R u32 Z772 32),(R u32 Z772 32)⟩,⟨(R u68 Z1854 68),(R Z6362 u30 30),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u121 Z3037 121),(R Z7369 u64 64),(R u121 Z3037 121),(R u121 Z3037 121)⟩,(R Z4412 u124 124)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R Z4814 u78 78) u102 102),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1105,(R (R (R (R Z5486 u27 27) u91 91) u109 109) u126 126),Z1105,Z1105⟩,⟨Z2215,Z6739,Z2215,Z2215⟩,⟨Z3534,(R Z7677 u64 64),Z3534,Z3534⟩⟩,⟨⟨Z330,(R (R (R (R Z4962 u15 15) u27 27) u91 91) u120 120),Z330,Z330⟩,⟨(R u121 Z1279 121),(R (R Z5807 u115 115) u120 120),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2634,(R Z6945 u64 64),Z2634,Z2634⟩,Z3828⟩,⟨⟨(R u4 Z561 4),(R (R (R Z5100 u27 27) u91 91) u126 126),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R (R Z1601 u91 91) u96 96),Z6110,(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨(R u117 Z2846 117),Z7126,(R u117 Z2846 117),(R u117 Z2846 117)⟩,(R (R Z4113 u15 15) u126 126)⟩,⟨⟨Z885,(R Z5311 u124 124),Z885,Z885⟩,⟨Z1937,(R Z6454 u30 30),Z1937,Z1937⟩,⟨(R (R Z3183 u30 30) u46 46),(R Z7434 u30 30),(R (R Z3183 u30 30) u46 46),(R (R Z3183 u30 30) u46 46)⟩,(R Z4538 u120 120)⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R Z4856 u78 78) u124 124),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1128,(R (R (R Z5508 u27 27) u91 91) u126 126),Z1128,Z1128⟩,⟨(R (R Z2265 u42 42) u48 48),Z6780,(R (R Z2265 u42 42) u48 48),(R (R Z2265 u42 42) u48 48)⟩,⟨Z3635,(R Z7715 u111 111),Z3635,Z3635⟩⟩,⟨⟨(R u68 Z366 68),(R (R (R Z5000 u15 15) u102 102) u126 126),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1335,(R (R Z5854 u115 115) u124 124),Z1335,Z1335⟩,⟨Z2684,(R Z6991 u64 64),Z2684,Z2684⟩,Z3874⟩,⟨⟨Z609,(R (R Z5170 u109 109) u126 126),Z609,Z609⟩,⟨Z1706,Z6210,Z1706,Z1706⟩,⟨(R u57 Z2928 57),(R Z7214 u64 64),(R u57 Z2928 57),(R u57 Z2928 57)⟩,(R Z4222 u109 109)⟩,⟨⟨(R Z941 u27 27),(R Z5386 u120 120),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨Z2010,(R Z6530 u64 64),Z2010,Z2010⟩,⟨Z3339,(R Z7473 u64 64),Z3339,Z3339⟩,(R (R Z4634 u109 109) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z4739 u15 15) u78 78) u102 102),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u68 Z1006 68),(R (R (R Z5428 u27 27) u91 91) u124 124),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R (R Z2079 u102 102) u120 120),Z6646,(R (R Z2079 u102 102) u120 120),(R (R Z2079 u102 102) u120 120)⟩,⟨Z3417,Z7576,Z3417,Z3417⟩⟩,⟨⟨(R u65 Z213 65),(R (R Z4897 u78 78) u115 115),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1178,(R (R (R Z5684 u102 102) u109 109) u124 124),Z1178,Z1178⟩,⟨(R (R Z2426 u15 15) u48 48),Z6834,(R (R Z2426 u15 15) u48 48),(R (R Z2426 u15 15) u48 48)⟩,⟨Z3727,(R Z7786 u64 64),Z3727,Z3727⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z5042 u15 15) u115 115),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1471 u30 30),Z5982,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u117 Z2742 117),Z7057,(R u117 Z2742 117),(R u117 Z2742 117)⟩,(R (R Z4003 u78 78) u102 102)⟩,⟨⟨Z739,(R (R Z5221 u27 27) u91 91),Z739,Z739⟩,⟨(R u4 Z1825 4),(R Z6310 u30 30),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u57 Z2953 57),Z7302,(R u57 Z2953 57),(R u57 Z2953 57)⟩,(R (R (R Z4349 u27 27) u91 91) u115 115)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R Z4794 u78 78) u115 115),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u117 Z1056 117),(R (R (R Z5461 u27 27) u91 91) u124 124),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u110 (R u106 Z2181 106) 110),Z6719,(R u110 (R u106 Z2181 106) 110),(R u110 (R u106 Z2181 106) 110)⟩,⟨Z3488,(R (R Z7649 u30 30) u111 111),Z3488,Z3488⟩⟩,⟨⟨Z281,(R (R Z4932 u15 15) u115 115),Z281,Z281⟩,⟨(R (R Z1230 u96 96) u120 120),(R (R Z5729 u109 109) u124 124),(R (R Z1230 u96 96) u120 120),(R (R Z1230 u96 96) u120 120)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6883 u64 64),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3780,(R (R Z7831 u64 64) u111 111),Z3780,Z3780⟩⟩,⟨⟨Z532,(R Z5071 u126 126),Z532,Z532⟩,⟨(R (R (R Z1550 u78 78) u96 96) u126 126),Z6054,(R (R (R Z1550 u78 78) u96 96) u126 126),(R (R (R Z1550 u78 78) u96 96) u126 126)⟩,⟨(R u117 Z2786 117),(R Z7081 u64 64),(R u117 Z2786 117),(R u117 Z2786 117)⟩,(R (R (R Z4064 u15 15) u27 27) u91 91)⟩,⟨⟨(R (R Z805 u78 78) u96 96),(R Z5282 u124 124),(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨(R u68 Z1862 68),(R Z6390 u111 111),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R Z3074 u64 64),(R Z7397 u64 64),(R Z3074 u64 64),(R Z3074 u64 64)⟩,(R (R Z4483 u102 102) u109 109)⟩⟩,⟨⟨⟨(R u4 Z152 4),(R (R Z4840 u78 78) u102 102),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1114,(R (R (R Z5496 u27 27) u91 91) u124 124),Z1114,Z1114⟩,⟨Z2230,Z6746,Z2230,Z2230⟩,⟨Z3566,(R Z7687 u64 64),Z3566,Z3566⟩⟩,⟨⟨(R u4 Z335 4),(R Z4968 u15 15),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1302,(R (R Z5814 u124 124) u126 126),Z1302,Z1302⟩,⟨Z2667,Z6964,Z2667,Z2667⟩,Z3832⟩,⟨⟨(R u68 Z574 68),(R (R Z5136 u102 102) u126 126),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u32 Z1614 32),Z6138,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2878,(R Z7135 u30 30),Z2878,Z2878⟩,(R Z4120 u15 15)⟩,⟨⟨Z897,(R (R Z5318 u27 27) u91 91),Z897,Z897⟩,⟨Z1977,Z6470,Z1977,Z1977⟩,⟨Z3237,(R Z7443 u64 64),Z3237,Z3237⟩,Z4549⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R Z4871 u78 78) u115 115),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1134,(R Z5538 u120 120),Z1134,Z1134⟩,⟨(R u112 Z2273 112),Z6784,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3647,(R Z7722 u64 64),Z3647,Z3647⟩⟩,⟨⟨(R u68 Z373 68),(R Z5006 u15 15),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1339,(R Z5859 u120 120),Z1339,Z1339⟩,⟨(R (R Z2716 u115 115) u124 124),Z7009,(R (R Z2716 u115 115) u124 124),(R (R Z2716 u115 115) u124 124)⟩,Z3878⟩,⟨⟨(R (R Z648 u78 78) u109 109),(R Z5189 u120 120),(R (R Z648 u78 78) u109 109),(R (R Z648 u78 78) u109 109)⟩,⟨(R Z1738 u42 42),(R Z6230 u64 64),(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨(R u121 Z2933 121),Z7246,(R u121 Z2933 121),(R u121 Z2933 121)⟩,(R Z4242 u124 124)⟩,⟨⟨(R (R Z968 u91 91) u115 115),(R Z5403 u115 115),(R (R Z968 u91 91) u115 115),(R (R Z968 u91 91) u115 115)⟩,⟨(R Z2025 u111 111),(R (R Z6558 u30 30) u111 111),(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨Z3353,(R (R Z7487 u64 64) u111 111),Z3353,Z3353⟩,(R (R Z4642 u109 109) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4686 u126 126),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u4 Z978 4),(R (R Z5412 u120 120) u124 124),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z2030,Z6578,Z2030,Z2030⟩,⟨Z3375,Z7506,Z3375,Z3375⟩⟩,⟨⟨(R u68 Z174 68),(R (R (R Z4878 u78 78) u109 109) u115 115),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1146,(R Z5575 u126 126),Z1146,Z1146⟩,⟨Z2310,Z6795,Z2310,Z2310⟩,⟨Z3683,(R (R Z7740 u30 30) u64 64),Z3683,Z3683⟩⟩,⟨⟨Z387,(R Z5011 u15 15),Z387,Z387⟩,⟨(R u32 Z1412 32),(R (R (R Z5866 u115 115) u124 124) u126 126),(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨(R u53 Z2724 53),(R Z7021 u64 64),(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3883⟩,⟨⟨Z657,Z5199,Z657,Z657⟩,⟨Z1782,Z6258,Z1782,Z1782⟩,⟨(R u121 Z2938 121),Z7272,(R u121 Z2938 121),(R u121 Z2938 121)⟩,(R Z4306 u126 126)⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R (R Z4746 u15 15) u78 78) u115 115),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u68 Z1015 68),(R (R (R Z5448 u27 27) u91 91) u102 102),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z6669 u64 64),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨Z3425,(R Z7615 u111 111),Z3425,Z3425⟩⟩,⟨⟨Z228,(R (R Z4902 u78 78) u124 124),Z228,Z228⟩,⟨(R u32 Z1184 32),(R (R (R Z5703 u102 102) u120 120) u126 126),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨(R u112 (R u110 Z2495 110) 112),(R (R Z6847 u30 30) u64 64),(R u112 (R u110 Z2495 110) 112),(R u112 (R u110 Z2495 110) 112)⟩,⟨Z3735,Z7801,Z3735,Z3735⟩⟩,⟨⟨Z461,(R (R (R Z5049 u15 15) u115 115) u126 126),Z461,Z461⟩,⟨Z1479,Z6002,Z1479,Z1479⟩,⟨(R u117 Z2749 117),Z7066,(R u117 Z2749 117),(R u117 Z2749 117)⟩,(R (R Z4017 u78 78) u109 109)⟩,⟨⟨(R Z753 u111 111),(R (R Z5254 u102 102) u120 120),(R Z753 u111 111),(R Z753 u111 111)⟩,⟨(R u4 Z1834 4),Z6330,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2999,(R Z7342 u64 64),Z2999,Z2999⟩,(R (R (R Z4358 u27 27) u91 91) u124 124)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R (R (R Z4805 u27 27) u78 78) u91 91) u109 109),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u117 Z1069 117),(R (R (R Z5477 u27 27) u91 91) u120 120),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2194,(R Z6728 u111 111),Z2194,Z2194⟩,⟨Z3498,(R Z7659 u64 64),Z3498,Z3498⟩⟩,⟨⟨Z317,(R (R (R Z4952 u15 15) u27 27) u91 91),Z317,Z317⟩,⟨(R u57 Z1242 57),(R (R Z5750 u124 124) u126 126),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2602,(R Z6916 u64 64),Z2602,Z2602⟩,⟨Z3791,(R Z7842 u64 64),Z3791,Z3791⟩⟩,⟨⟨Z546,(R (R Z5091 u27 27) u91 91),Z546,Z546⟩,⟨(R u32 Z1562 32),Z6077,(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨(R u53 Z2810 53),(R Z7106 u64 64),(R u53 Z2810 53),(R u53 Z2810 53)⟩,(R Z4088 u15 15)⟩,⟨⟨(R u1 Z825 1),(R Z5301 u126 126),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u53 Z1874 53),(R Z6410 u30 30),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7410 u64 64),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩,(R (R Z4506 u102 102) u126 126)⟩⟩,⟨⟨⟨(R u4 Z157 4),(R (R (R Z4847 u78 78) u102 102) u126 126),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1120,(R (R (R (R Z5501 u27 27) u91 91) u115 115) u126 126),Z1120,Z1120⟩,⟨Z2239,Z6768,Z2239,Z2239⟩,⟨Z3593,Z7699,Z3593,Z3593⟩⟩,⟨⟨(R u4 Z346 4),(R Z4978 u15 15),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1319,(R (R (R Z5830 u109 109) u115 115) u126 126),Z1319,Z1319⟩,⟨Z2672,(R Z6979 u111 111),Z2672,Z2672⟩,Z3859⟩,⟨⟨(R u68 Z586 68),(R Z5157 u109 109),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1659,Z6162,Z1659,Z1659⟩,⟨(R u57 Z2916 57),(R Z7157 u64 64),(R u57 Z2916 57),(R u57 Z2916 57)⟩,(R Z4174 u120 120)⟩,⟨⟨Z911,(R (R Z5326 u27 27) u91 91),Z911,Z911⟩,⟨Z1986,(R Z6492 u64 64),Z1986,Z1986⟩,⟨(R Z3261 u111 111),Z7455,(R Z3261 u111 111),(R Z3261 u111 111)⟩,(R Z4604 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4699 u115 115) u124 124),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u4 Z986 4),(R (R (R Z5419 u27 27) u91 91) u102 102),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z2042,Z6610,Z2042,Z2042⟩,⟨Z3384,(R (R Z7530 u30 30) u64 64),Z3384,Z3384⟩⟩,⟨⟨(R u1 Z186 1),(R (R Z4882 u78 78) u109 109),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1157,(R Z5662 u102 102),Z1157,Z1157⟩,⟨(R Z2320 u46 46),Z6818,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3691,(R Z7757 u30 30),Z3691,Z3691⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z5026 u15 15) u124 124),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R (R Z1443 u91 91) u96 96) u124 124),Z5954,(R (R (R Z1443 u91 91) u96 96) u124 124),(R (R (R Z1443 u91 91) u96 96) u124 124)⟩,⟨(R u53 Z2732 53),(R Z7036 u64 64),(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3911⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z5213 u27 27) u91 91),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1813,Z6274,Z1813,Z1813⟩,⟨(R u121 Z2944 121),(R Z7292 u64 64),(R u121 Z2944 121),(R u121 Z2944 121)⟩,(R (R Z4333 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4773 u78 78),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u53 Z1036 53),(R (R (R (R Z5452 u27 27) u91 91) u102 102) u126 126),(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨(R u110 (R u106 Z2167 106) 110),Z6682,(R u110 (R u106 Z2167 106) 110),(R u110 (R u106 Z2167 106) 110)⟩,⟨Z3456,Z7635,Z3456,Z3456⟩⟩,⟨⟨Z250,(R (R Z4916 u15 15) u115 115),Z250,Z250⟩,⟨Z1192,(R Z5720 u115 115),Z1192,Z1192⟩,⟨(R u112 Z2499 112),(R Z6855 u64 64),(R u112 Z2499 112),(R u112 Z2499 112)⟩,⟨Z3741,Z7810,Z3741,Z3741⟩⟩,⟨⟨(R u106 Z476 106),(R (R Z5056 u15 15) u126 126),(R u106 Z476 106),(R u106 Z476 106)⟩,⟨Z1497,Z6022,Z1497,Z1497⟩,⟨(R u53 Z2755 53),Z7070,(R u53 Z2755 53),(R u53 Z2755 53)⟩,(R (R Z4037 u78 78) u124 124)⟩,⟨⟨(R Z757 u111 111),(R Z5263 u115 115),(R Z757 u111 111),(R Z757 u111 111)⟩,⟨(R u68 Z1848 68),Z6350,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u57 Z3010 57),(R (R Z7359 u30 30) u111 111),(R u57 Z3010 57),(R u57 Z3010 57)⟩,(R (R Z4367 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R (R (R Z4810 u27 27) u78 78) u91 91) u124 124),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1099,(R (R (R (R Z5483 u27 27) u91 91) u109 109) u115 115),Z1099,Z1099⟩,⟨Z2207,Z6736,Z2207,Z2207⟩,⟨Z3517,Z7671,Z3517,Z3517⟩⟩,⟨⟨Z327,(R (R (R (R Z4958 u15 15) u27 27) u91 91) u109 109),Z327,Z327⟩,⟨(R u121 Z1268 121),(R (R Z5794 u109 109) u126 126),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2610,Z6934,Z2610,Z2610⟩,Z3823⟩,⟨⟨(R u4 Z555 4),(R (R (R Z5097 u27 27) u91 91) u115 115),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1595,(R Z6098 u64 64),Z1595,Z1595⟩,⟨(R u53 Z2820 53),(R Z7117 u64 64),(R u53 Z2820 53),(R u53 Z2820 53)⟩,(R (R Z4108 u15 15) u120 120)⟩,⟨⟨Z859,(R (R Z5308 u120 120) u126 126),Z859,Z859⟩,⟨(R u117 Z1913 117),Z6442,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R (R Z3180 u30 30) u64 64),Z7428,(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩,Z4529⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z4853 u78 78),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1125,(R (R (R Z5505 u27 27) u91 91) u120 120),Z1125,Z1125⟩,⟨Z2252,Z6774,Z2252,Z2252⟩,⟨Z3613,Z7710,Z3613,Z3613⟩⟩,⟨⟨(R u4 Z353 4),(R (R (R Z4997 u15 15) u102 102) u115 115),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1326,(R (R (R Z5835 u109 109) u124 124) u126 126),Z1326,Z1326⟩,⟨Z2677,Z6986,Z2677,Z2677⟩,Z3866⟩,⟨⟨Z599,(R (R Z5167 u109 109) u115 115),Z599,Z599⟩,⟨(R u65 Z1692 65),Z6190,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u57 Z2921 57),(R Z7172 u64 64),(R u57 Z2921 57),(R u57 Z2921 57)⟩,(R Z4206 u102 102)⟩,⟨⟨Z917,(R Z5370 u124 124),Z917,Z917⟩,⟨Z2004,Z6510,Z2004,Z2004⟩,⟨Z3321,Z7462,Z3321,Z3321⟩,(R Z4611 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4734 u15 15) u78 78),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u68 Z999 68),(R (R Z5425 u27 27) u91 91),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R Z2056 u48 48),Z6630,(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨Z3412,(R Z7560 u64 64),Z3412,Z3412⟩⟩,⟨⟨(R u65 Z207 65),(R (R (R Z4894 u78 78) u115 115) u120 120),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1164,(R Z5679 u102 102),Z1164,Z1164⟩,⟨Z2415,(R Z6829 u30 30),Z2415,Z2415⟩,⟨Z3722,(R (R Z7768 u30 30) u64 64),Z3722,Z3722⟩⟩,⟨⟨(R u65 Z424 65),(R (R (R Z5033 u15 15) u109 109) u124 124),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1447,Z5970,Z1447,Z1447⟩,⟨(R u117 Z2738 117),(R Z7052 u64 64),(R u117 Z2738 117),(R u117 Z2738 117)⟩,(R (R (R Z3991 u27 27) u78 78) u91 91)⟩,⟨⟨Z734,(R (R (R Z5218 u27 27) u91 91) u120 120),Z734,Z734⟩,⟨(R Z1817 u115 115),Z6298,(R Z1817 u115 115),(R Z1817 u115 115)⟩,⟨(R u57 Z2948 57),(R Z7297 u30 30),(R u57 Z2948 57),(R u57 Z2948 57)⟩,(R (R (R Z4339 u27 27) u91 91) u109 109)⟩⟩,⟨⟨⟨Z35,(R (R Z4781 u78 78) u124 124),Z35,Z35⟩,⟨(R u53 Z1043 53),(R (R Z5458 u27 27) u91 91),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u110 (R u106 Z2175 106) 110),(R (R Z6708 u64 64) u111 111),(R u110 (R u106 Z2175 106) 110),(R u110 (R u106 Z2175 106) 110)⟩,⟨Z3471,(R Z7642 u64 64),Z3471,Z3471⟩⟩,⟨⟨(R (R Z276 u78 78) u102 102),(R Z4926 u15 15),(R (R Z276 u78 78) u102 102),(R (R Z276 u78 78) u102 102)⟩,⟨Z1209,Z5724,Z1209,Z1209⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6873 u64 64),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3763,(R Z7820 u111 111),Z3763,Z3763⟩⟩,⟨⟨(R Z515 u15 15),(R Z5065 u109 109),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R (R Z1547 u78 78) u96 96),Z6042,(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨(R u53 Z2761 53),Z7076,(R u53 Z2761 53),(R u53 Z2761 53)⟩,(R (R (R Z4061 u15 15) u27 27) u91 91)⟩,⟨⟨(R (R Z780 u15 15) u48 48),(R Z5277 u109 109),(R (R Z780 u15 15) u48 48),(R (R Z780 u15 15) u48 48)⟩,⟨(R u68 Z1857 68),Z6370,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z3066,(R Z7387 u64 64),Z3066,Z3066⟩,(R Z4478 u102 102)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R Z4818 u78 78) u109 109),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1107,(R (R (R Z5487 u27 27) u91 91) u109 109),Z1107,Z1107⟩,⟨Z2217,Z6740,Z2217,Z2217⟩,⟨Z3540,(R Z7681 u64 64),Z3540,Z3540⟩⟩,⟨⟨Z332,(R (R (R (R Z4963 u15 15) u27 27) u91 91) u124 124),Z332,Z332⟩,⟨(R u121 Z1280 121),(R (R Z5808 u115 115) u124 124),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2635,Z6953,Z2635,Z2635⟩,Z3829⟩,⟨⟨(R u4 Z563 4),(R (R Z5101 u27 27) u91 91),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R (R Z1602 u91 91) u96 96),Z6118,(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,⟨(R u117 Z2847 117),(R Z7127 u64 64),(R u117 Z2847 117),(R u117 Z2847 117)⟩,(R (R Z4114 u15 15) u126 126)⟩,⟨⟨Z888,(R (R Z5313 u27 27) u91 91),Z888,Z888⟩,⟨(R Z1945 u46 46),Z6462,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨Z3211,Z7438,Z3211,Z3211⟩,(R Z4542 u124 124)⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R Z4857 u78 78) u126 126),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1129,(R (R Z5524 u102 102) u109 109),Z1129,Z1129⟩,⟨(R Z2267 u48 48),Z6781,(R Z2267 u48 48),(R Z2267 u48 48)⟩,⟨Z3637,Z7716,Z3637,Z3637⟩⟩,⟨⟨(R u68 Z367 68),(R (R Z5001 u15 15) u102 102),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1336,(R (R Z5855 u115 115) u126 126),Z1336,Z1336⟩,⟨(R (R (R Z2713 u115 115) u120 120) u124 124),(R (R Z7000 u30 30) u64 64),(R (R (R Z2713 u115 115) u120 120) u124 124),(R (R (R Z2713 u115 115) u120 120) u124 124)⟩,Z3875⟩,⟨⟨Z637,(R Z5179 u120 120),Z637,Z637⟩,⟨Z1712,Z6214,Z1712,Z1712⟩,⟨(R u57 Z2929 57),(R Z7228 u30 30),(R u57 Z2929 57),(R u57 Z2929 57)⟩,(R Z4234 u115 115)⟩,⟨⟨(R Z964 u91 91),(R Z5387 u124 124),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z2016,(R Z6538 u30 30),Z2016,Z2016⟩,⟨Z3341,Z7477,Z3341,Z3341⟩,(R (R Z4637 u109 109) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4740 u15 15) u78 78),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u68 Z1008 68),(R (R (R Z5429 u27 27) u91 91) u126 126),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u57 Z2095 57),(R Z6650 u64 64),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3418,(R Z7577 u64 64),Z3418,Z3418⟩⟩,⟨⟨(R u65 Z214 65),(R (R (R Z4898 u78 78) u120 120) u124 124),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1179,(R (R Z5686 u102 102) u109 109),Z1179,Z1179⟩,⟨(R u112 (R u110 Z2491 110) 112),(R Z6838 u64 64),(R u112 (R u110 Z2491 110) 112),(R u112 (R u110 Z2491 110) 112)⟩,⟨Z3729,(R Z7790 u64 64),Z3729,Z3729⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z5043 u15 15) u120 120),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1472 u30 30),Z5986,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u117 Z2744 117),(R Z7058 u30 30),(R u117 Z2744 117),(R u117 Z2744 117)⟩,(R Z4008 u78 78)⟩,⟨⟨Z742,(R Z5232 u124 124),Z742,Z742⟩,⟨(R u4 Z1827 4),Z6314,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u57 Z2955 57),Z7305,(R u57 Z2955 57),(R u57 Z2955 57)⟩,(R (R (R Z4350 u27 27) u91 91) u115 115)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R (R Z4799 u27 27) u78 78) u91 91),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u117 Z1058 117),(R (R (R Z5462 u27 27) u91 91) u126 126),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u106 Z2182 106),(R Z6721 u30 30),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨Z3489,(R Z7650 u30 30),Z3489,Z3489⟩⟩,⟨⟨(R Z302 u15 15),(R (R Z4933 u15 15) u120 120),(R Z302 u15 15),(R Z302 u15 15)⟩,⟨(R (R Z1232 u96 96) u120 120),(R (R Z5730 u109 109) u126 126),(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,⟨Z2560,(R Z6891 u30 30),Z2560,Z2560⟩,⟨Z3784,(R Z7832 u64 64),Z3784,Z3784⟩⟩,⟨⟨(R Z540 u91 91),Z5072,(R Z540 u91 91),(R Z540 u91 91)⟩,⟨(R (R (R Z1552 u78 78) u96 96) u126 126),Z6058,(R (R (R Z1552 u78 78) u96 96) u126 126),(R (R (R Z1552 u78 78) u96 96) u126 126)⟩,⟨Z2806,Z7084,Z2806,Z2806⟩,(R Z4065 u15 15)⟩,⟨⟨(R u1 Z814 1),Z5284,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u68 Z1863 68),Z6394,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R Z3075 u64 64),Z7398,(R Z3075 u64 64),(R Z3075 u64 64)⟩,(R Z4490 u102 102)⟩⟩,⟨⟨⟨(R u4 Z153 4),(R (R (R Z4841 u78 78) u102 102) u109 109),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1116,(R (R (R Z5497 u27 27) u91 91) u126 126),Z1116,Z1116⟩,⟨Z2235,(R Z6747 u64 64),Z2235,Z2235⟩,⟨Z3581,(R Z7689 u30 30),Z3581,Z3581⟩⟩,⟨⟨(R u4 Z339 4),(R Z4970 u15 15),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R Z1310 u30 30),(R Z5815 u124 124),(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨Z2668,Z6965,Z2668,Z2668⟩,Z3833⟩,⟨⟨(R u68 Z577 68),(R Z5143 u115 115),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u32 Z1623 32),Z6142,(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨(R Z2880 u64 64),(R (R Z7136 u30 30) u64 64),(R Z2880 u64 64),(R Z2880 u64 64)⟩,Z4124⟩,⟨⟨Z901,(R (R (R Z5319 u27 27) u91 91) u109 109),Z901,Z901⟩,⟨Z1978,(R Z6482 u111 111),Z1978,Z1978⟩,⟨Z3244,(R Z7444 u30 30),Z3244,Z3244⟩,Z4551⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R Z4872 u78 78) u120 120),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1135,(R Z5556 u124 124),Z1135,Z1135⟩,⟨(R u112 Z2275 112),Z6787,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3651,(R Z7724 u111 111),Z3651,Z3651⟩⟩,⟨⟨(R u68 Z377 68),(R (R Z5007 u15 15) u115 115),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1340,(R (R Z5860 u124 124) u126 126),Z1340,Z1340⟩,⟨(R (R (R Z2717 u115 115) u120 120) u124 124),Z7010,(R (R (R Z2717 u115 115) u120 120) u124 124),(R (R (R Z2717 u115 115) u120 120) u124 124)⟩,Z3879⟩,⟨⟨(R (R Z649 u78 78) u109 109),(R (R Z5190 u124 124) u126 126),(R (R Z649 u78 78) u109 109),(R (R Z649 u78 78) u109 109)⟩,⟨(R Z1761 u102 102),Z6234,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u121 Z2934 121),(R Z7247 u64 64),(R u121 Z2934 121),(R u121 Z2934 121)⟩,(R Z4243 u124 124)⟩,⟨⟨(R (R Z969 u91 91) u115 115),(R Z5404 u120 120),(R (R Z969 u91 91) u115 115),(R (R Z969 u91 91) u115 115)⟩,⟨Z2026,(R Z6562 u30 30),Z2026,Z2026⟩,⟨Z3355,(R Z7488 u64 64),Z3355,Z3355⟩,(R Z4674 u115 115)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4694 u115 115) u120 120),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u4 Z980 4),(R Z5414 u120 120),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z2033,Z6594,Z2033,Z2033⟩,⟨Z3376,(R Z7511 u64 64),Z3376,Z3376⟩⟩,⟨⟨Z175,(R (R (R Z4879 u78 78) u109 109) u120 120),Z175,Z175⟩,⟨Z1151,(R (R Z5658 u102 102) u115 115),Z1151,Z1151⟩,⟨(R Z2316 u46 46),Z6798,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3684,(R Z7746 u30 30),Z3684,Z3684⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z5021 u15 15) u109 109),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1418 u27 27),(R (R Z5867 u115 115) u124 124),(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨(R u53 Z2725 53),(R Z7026 u64 64),(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3884⟩,⟨⟨Z663,(R Z5205 u124 124),Z663,Z663⟩,⟨Z1787,Z6262,Z1787,Z1787⟩,⟨(R u121 Z2939 121),(R Z7282 u64 64),(R u121 Z2939 121),(R u121 Z2939 121)⟩,(R (R Z4314 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R (R Z4749 u15 15) u78 78) u126 126),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u68 Z1016 68),(R (R (R (R Z5449 u27 27) u91 91) u102 102) u115 115),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u121 (R u106 Z2119 106) 121),(R Z6670 u64 64),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨Z3427,(R Z7622 u64 64),Z3427,Z3427⟩⟩,⟨⟨Z242,(R (R Z4903 u78 78) u126 126),Z242,Z242⟩,⟨Z1186,(R (R (R Z5705 u102 102) u124 124) u126 126),Z1186,Z1186⟩,⟨(R u112 (R u110 Z2496 110) 112),Z6850,(R u112 (R u110 Z2496 110) 112),(R u112 (R u110 Z2496 110) 112)⟩,⟨Z3737,Z7803,Z3737,Z3737⟩⟩,⟨⟨(R Z462 u42 42),(R (R (R Z5052 u15 15) u120 120) u126 126),(R Z462 u42 42),(R Z462 u42 42)⟩,⟨Z1485,Z6006,Z1485,Z1485⟩,⟨(R u117 Z2751 117),(R Z7067 u64 64),(R u117 Z2751 117),(R u117 Z2751 117)⟩,(R (R Z4019 u78 78) u109 109)⟩,⟨⟨(R Z754 u111 111),(R (R Z5255 u102 102) u124 124),(R Z754 u111 111),(R Z754 u111 111)⟩,⟨(R u4 Z1836 4),(R Z6338 u111 111),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u57 Z3000 57),(R Z7343 u30 30),(R u57 Z3000 57),(R u57 Z3000 57)⟩,(R (R (R Z4359 u27 27) u91 91) u124 124)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R (R (R Z4807 u27 27) u78 78) u91 91),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1076,(R (R (R Z5478 u27 27) u91 91) u124 124),Z1076,Z1076⟩,⟨Z2196,(R Z6730 u64 64),Z2196,Z2196⟩,⟨Z3501,Z7662,Z3501,Z3501⟩⟩,⟨⟨Z321,(R (R (R (R Z4954 u15 15) u27 27) u91 91) u102 102),Z321,Z321⟩,⟨(R u57 Z1253 57),(R (R Z5791 u109 109) u115 115),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2605,(R Z6922 u30 30),Z2605,Z2605⟩,⟨Z3801,(R (R Z7847 u64 64) u111 111),Z3801,Z3801⟩⟩,⟨⟨(R u4 Z548 4),(R (R Z5093 u27 27) u91 91),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1568,Z6078,Z1568,Z1568⟩,⟨(R u53 Z2817 53),Z7107,(R u53 Z2817 53),(R u53 Z2817 53)⟩,(R (R Z4092 u15 15) u109 109)⟩,⟨⟨(R u65 Z840 65),Z5302,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u53 Z1879 53),Z6418,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7412,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩,Z4520⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R Z4848 u78 78) u102 102),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1122,(R (R (R Z5502 u27 27) u91 91) u115 115),Z1122,Z1122⟩,⟨(R Z2240 u111 111),(R Z6769 u30 30),(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨Z3594,Z7700,Z3594,Z3594⟩⟩,⟨⟨(R u4 Z347 4),(R (R Z4991 u15 15) u102 102),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1320,(R (R Z5831 u109 109) u115 115),Z1320,Z1320⟩,⟨Z2673,Z6980,Z2673,Z2673⟩,Z3860⟩,⟨⟨(R u68 Z587 68),(R Z5161 u120 120),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u1 Z1663 1),(R Z6166 u64 64),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u57 Z2917 57),(R Z7162 u64 64),(R u57 Z2917 57),(R u57 Z2917 57)⟩,(R Z4176 u120 120)⟩,⟨⟨Z913,(R (R Z5360 u102 102) u124 124),Z913,Z913⟩,⟨Z1995,(R Z6494 u30 30),Z1995,Z1995⟩,⟨(R Z3263 u111 111),Z7456,(R Z3263 u111 111),(R Z3263 u111 111)⟩,(R Z4608 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4714 u120 120) u126 126),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u4 Z987 4),(R (R Z5420 u27 27) u91 91),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z2046,(R Z6618 u111 111),Z2046,Z2046⟩,⟨Z3385,Z7533,Z3385,Z3385⟩⟩,⟨⟨(R u1 Z193 1),(R (R Z4889 u78 78) u115 115),(R u1 Z193 1),(R u1 Z193 1)⟩,⟨Z1160,(R (R Z5672 u102 102) u109 109),Z1160,Z1160⟩,⟨Z2321,(R Z6819 u30 30),Z2321,Z2321⟩,⟨Z3692,(R (R Z7758 u30 30) u64 64),Z3692,Z3692⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z5027 u15 15) u126 126),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1444 u91 91) u124 124),Z5958,(R (R Z1444 u91 91) u124 124),(R (R Z1444 u91 91) u124 124)⟩,⟨(R u53 Z2735 53),Z7038,(R u53 Z2735 53),(R u53 Z2735 53)⟩,(R Z3943 u109 109)⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R (R Z5214 u27 27) u91 91) u109 109),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R Z1814 u115 115),(R Z6282 u111 111),(R Z1814 u115 115),(R Z1814 u115 115)⟩,⟨(R u121 Z2945 121),Z7294,(R u121 Z2945 121),(R u121 Z2945 121)⟩,(R (R Z4334 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4776 u78 78) u109 109),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u53 Z1038 53),(R (R (R Z5453 u27 27) u91 91) u102 102),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u110 (R u106 Z2169 106) 110),(R Z6686 u64 64),(R u110 (R u106 Z2169 106) 110),(R u110 (R u106 Z2169 106) 110)⟩,⟨Z3458,Z7637,Z3458,Z3458⟩⟩,⟨⟨Z251,(R (R Z4917 u15 15) u120 120),Z251,Z251⟩,⟨(R u32 Z1196 32),(R Z5721 u120 120),(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨(R u112 Z2500 112),Z6858,(R u112 Z2500 112),(R u112 Z2500 112)⟩,⟨Z3753,(R Z7811 u64 64),Z3753,Z3753⟩⟩,⟨⟨(R Z487 u78 78),(R (R Z5058 u27 27) u91 91),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1498,(R Z6026 u64 64),Z1498,Z1498⟩,⟨(R u53 Z2756 53),Z7071,(R u53 Z2756 53),(R u53 Z2756 53)⟩,(R (R Z4039 u78 78) u124 124)⟩,⟨⟨Z758,(R Z5264 u120 120),Z758,Z758⟩,⟨(R u68 Z1851 68),Z6354,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u57 Z3011 57),(R Z7360 u30 30),(R u57 Z3011 57),(R u57 Z3011 57)⟩,Z4397⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R (R (R Z4811 u27 27) u78 78) u91 91) u126 126),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R Z1100 u30 30),(R (R (R (R Z5484 u27 27) u91 91) u109 109) u120 120),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z2208,Z6737,Z2208,Z2208⟩,⟨Z3527,(R Z7672 u64 64),Z3527,Z3527⟩⟩,⟨⟨Z328,(R (R (R Z4960 u15 15) u27 27) u91 91),Z328,Z328⟩,⟨(R u121 Z1270 121),(R Z5803 u120 120),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2611,(R Z6936 u30 30),Z2611,Z2611⟩,Z3826⟩,⟨⟨(R u4 Z557 4),(R (R (R Z5098 u27 27) u91 91) u120 120),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1599,(R Z6100 u64 64),Z1599,Z1599⟩,⟨(R u53 Z2821 53),(R Z7118 u30 30),(R u53 Z2821 53),(R u53 Z2821 53)⟩,(R (R Z4110 u15 15) u124 124)⟩,⟨⟨Z864,(R Z5309 u120 120),Z864,Z864⟩,⟨(R (R Z1919 u102 102) u109 109),(R Z6446 u64 64),(R (R Z1919 u102 102) u109 109),(R (R Z1919 u102 102) u109 109)⟩,⟨(R (R (R Z3181 u30 30) u46 46) u64 64),Z7429,(R (R (R Z3181 u30 30) u46 46) u64 64),(R (R (R Z3181 u30 30) u46 46) u64 64)⟩,Z4530⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R Z4854 u78 78) u115 115),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1126,(R (R (R (R Z5506 u27 27) u91 91) u124 124) u126 126),Z1126,Z1126⟩,⟨(R (R Z2263 u42 42) u48 48),Z6777,(R (R Z2263 u42 42) u48 48),(R (R Z2263 u42 42) u48 48)⟩,⟨Z3619,Z7712,Z3619,Z3619⟩⟩,⟨⟨(R u68 Z361 68),(R (R (R Z4998 u15 15) u102 102) u120 120),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1328,(R (R Z5836 u109 109) u124 124),Z1328,Z1328⟩,⟨Z2678,(R Z6989 u111 111),Z2678,Z2678⟩,Z3868⟩,⟨⟨Z606,(R (R Z5168 u109 109) u120 120),Z606,Z606⟩,⟨(R u65 Z1698 65),Z6202,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u57 Z2926 57),(R Z7187 u64 64),(R u57 Z2926 57),(R u57 Z2926 57)⟩,Z4210⟩,⟨⟨(R Z938 u27 27),Z5372,(R Z938 u27 27),(R Z938 u27 27)⟩,⟨Z2007,Z6514,Z2007,Z2007⟩,⟨Z3331,Z7466,Z3331,Z3331⟩,(R Z4612 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4735 u15 15) u78 78),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u68 Z1002 68),(R (R (R Z5426 u27 27) u91 91) u115 115),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u112 Z2061 112),Z6634,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z3413,(R Z7566 u64 64),Z3413,Z3413⟩⟩,⟨⟨(R u65 Z208 65),(R (R (R Z4895 u78 78) u115 115) u124 124),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1176,(R (R (R Z5682 u102 102) u109 109) u115 115),Z1176,Z1176⟩,⟨Z2418,Z6831,Z2418,Z2418⟩,⟨Z3725,(R Z7773 u111 111),Z3725,Z3725⟩⟩,⟨⟨(R u65 Z427 65),(R (R (R Z5034 u15 15) u109 109) u126 126),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1469 u30 30),Z5974,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u117 Z2740 117),Z7055,(R u117 Z2740 117),(R u117 Z2740 117)⟩,(R (R (R Z3992 u27 27) u78 78) u91 91)⟩,⟨⟨Z736,(R (R (R Z5219 u27 27) u91 91) u124 124),Z736,Z736⟩,⟨Z1818,Z6302,Z1818,Z1818⟩,⟨(R u57 Z2950 57),Z7298,(R u57 Z2950 57),(R u57 Z2950 57)⟩,(R (R (R Z4340 u27 27) u91 91) u109 109)⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R Z4782 u78 78) u126 126),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1044,(R (R (R Z5459 u27 27) u91 91) u115 115),Z1044,Z1044⟩,⟨(R u110 (R u106 Z2179 106) 110),(R Z6710 u64 64),(R u110 (R u106 Z2179 106) 110),(R u110 (R u106 Z2179 106) 110)⟩,⟨Z3472,(R Z7646 u30 30),Z3472,Z3472⟩⟩,⟨⟨(R (R Z279 u78 78) u102 102),(R Z4928 u15 15),(R (R Z279 u78 78) u102 102),(R (R Z279 u78 78) u102 102)⟩,⟨Z1211,(R (R Z5727 u109 109) u115 115),Z1211,Z1211⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6877 u64 64),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3776,Z7821,Z3776,Z3776⟩⟩,⟨⟨(R (R Z518 u15 15) u27 27),(R Z5069 u120 120),(R (R Z518 u15 15) u27 27),(R (R Z518 u15 15) u27 27)⟩,⟨(R (R Z1548 u96 96) u126 126),Z6046,(R (R Z1548 u96 96) u126 126),(R (R Z1548 u96 96) u126 126)⟩,⟨(R u53 Z2762 53),Z7077,(R u53 Z2762 53),(R u53 Z2762 53)⟩,(R (R (R Z4062 u15 15) u27 27) u91 91)⟩,⟨⟨(R u112 Z791 112),(R Z5280 u115 115),(R u112 Z791 112),(R u112 Z791 112)⟩,⟨(R u68 Z1859 68),Z6377,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z3072,(R Z7391 u64 64),Z3072,Z3072⟩,(R (R Z4481 u102 102) u109 109)⟩⟩,⟨⟨⟨(R u4 Z145 4),(R (R Z4823 u78 78) u124 124),(R u4 Z145 4),(R u4 Z145 4)⟩,⟨Z1110,(R (R (R Z5494 u27 27) u91 91) u115 115),Z1110,Z1110⟩,⟨Z2223,Z6742,Z2223,Z2223⟩,⟨Z3550,(R Z7685 u111 111),Z3550,Z3550⟩⟩,⟨⟨Z333,(R (R (R (R Z4964 u15 15) u27 27) u91 91) u126 126),Z333,Z333⟩,⟨(R Z1282 u91 91),(R (R Z5812 u120 120) u126 126),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2639,(R Z6958 u64 64),Z2639,Z2639⟩,Z3830⟩,⟨⟨(R u4 Z564 4),(R (R Z5134 u102 102) u120 120),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u32 Z1611 32),Z6126,(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨(R u117 Z2848 117),(R Z7128 u30 30),(R u117 Z2848 117),(R u117 Z2848 117)⟩,(R (R Z4116 u15 15) u126 126)⟩,⟨⟨Z890,(R (R (R Z5315 u27 27) u91 91) u102 102),Z890,Z890⟩,⟨(R Z1948 u46 46),Z6466,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R Z3232 u64 64),Z7439,(R Z3232 u64 64),(R Z3232 u64 64)⟩,(R Z4543 u124 124)⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z4858 u78 78),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1130,(R (R Z5529 u102 102) u124 124),Z1130,Z1130⟩,⟨(R (R Z2268 u42 42) u48 48),Z6782,(R (R Z2268 u42 42) u48 48),(R (R Z2268 u42 42) u48 48)⟩,⟨Z3641,(R Z7720 u111 111),Z3641,Z3641⟩⟩,⟨⟨(R u68 Z371 68),(R Z5003 u15 15),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1337,(R Z5856 u115 115),Z1337,Z1337⟩,⟨(R (R (R Z2714 u115 115) u120 120) u124 124),Z7001,(R (R (R Z2714 u115 115) u120 120) u124 124),(R (R (R Z2714 u115 115) u120 120) u124 124)⟩,Z3876⟩,⟨⟨Z639,(R (R Z5183 u115 115) u120 120),Z639,Z639⟩,⟨(R Z1734 u42 42),(R Z6222 u111 111),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u121 Z2930 121),(R Z7237 u64 64),(R u121 Z2930 121),(R u121 Z2930 121)⟩,(R Z4238 u120 120)⟩,⟨⟨(R Z966 u115 115),(R (R Z5393 u109 109) u120 120),(R Z966 u115 115),(R Z966 u115 115)⟩,⟨Z2022,(R Z6546 u30 30),Z2022,Z2022⟩,⟨Z3351,(R Z7478 u64 64),Z3351,Z3351⟩,(R (R Z4638 u109 109) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4742 u15 15) u78 78),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u68 Z1010 68),(R (R Z5430 u27 27) u91 91),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u57 Z2100 57),Z6654,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3420,Z7586,Z3420,Z3420⟩⟩,⟨⟨(R u65 Z218 65),(R (R (R Z4899 u78 78) u120 120) u126 126),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1180,(R (R Z5696 u102 102) u126 126),Z1180,Z1180⟩,⟨(R u112 (R u110 Z2492 110) 112),(R Z6839 u30 30),(R u112 (R u110 Z2492 110) 112),(R u112 (R u110 Z2492 110) 112)⟩,⟨Z3730,(R (R Z7795 u64 64) u111 111),Z3730,Z3730⟩⟩,⟨⟨Z436,(R (R Z5044 u15 15) u124 124),Z436,Z436⟩,⟨Z1474,(R Z5990 u30 30),Z1474,Z1474⟩,⟨(R u117 Z2745 117),Z7059,(R u117 Z2745 117),(R u117 Z2745 117)⟩,(R Z4013 u78 78)⟩,⟨⟨Z743,(R (R Z5250 u102 102) u109 109),Z743,Z743⟩,⟨(R u4 Z1828 4),Z6318,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u121 (R u106 Z2980 106) 121),(R Z7306 u64 64),(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩,(R (R (R Z4354 u27 27) u91 91) u120 120)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R (R (R Z4801 u27 27) u78 78) u91 91) u102 102),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u117 Z1064 117),(R (R Z5463 u27 27) u91 91),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u106 Z2186 106),Z6722,(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨Z3491,(R (R Z7651 u30 30) u64 64),Z3491,Z3491⟩⟩,⟨⟨(R Z303 u15 15),(R (R (R Z4937 u15 15) u27 27) u91 91),(R Z303 u15 15),(R Z303 u15 15)⟩,⟨(R (R Z1233 u96 96) u120 120),(R (R Z5745 u115 115) u126 126),(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,⟨Z2576,Z6895,Z2576,Z2576⟩,⟨Z3786,Z7835,Z3786,Z3786⟩⟩,⟨⟨Z541,(R Z5076 u102 102),Z541,Z541⟩,⟨Z1553,(R Z6062 u30 30),Z1553,Z1553⟩,⟨(R u53 Z2807 53),Z7087,(R u53 Z2807 53),(R u53 Z2807 53)⟩,(R (R Z4076 u15 15) u102 102)⟩,⟨⟨(R u1 Z817 1),(R (R Z5287 u109 109) u115 115),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u68 Z1864 68),(R Z6398 u64 64),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7399,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩,(R (R Z4494 u102 102) u115 115)⟩⟩,⟨⟨⟨(R u4 Z154 4),(R (R (R Z4844 u78 78) u102 102) u115 115),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1117,(R (R Z5498 u27 27) u91 91),Z1117,Z1117⟩,⟨(R Z2236 u111 111),(R Z6763 u64 64),(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨Z3585,(R Z7691 u30 30),Z3585,Z3585⟩⟩,⟨⟨(R u4 Z340 4),(R (R Z4971 u15 15) u109 109),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R Z1311 u30 30),(R (R Z5824 u109 109) u120 120),(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨Z2669,Z6966,Z2669,Z2669⟩,Z3837⟩,⟨⟨(R u68 Z580 68),(R Z5145 u124 124),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R (R u32 (R Z1628 u30 30) 32) u64 64),Z6146,(R (R u32 (R Z1628 u30 30) 32) u64 64),(R (R u32 (R Z1628 u30 30) 32) u64 64)⟩,⟨(R Z2881 u64 64),Z7139,(R Z2881 u64 64),(R Z2881 u64 64)⟩,(R (R Z4129 u27 27) u91 91)⟩,⟨⟨Z903,(R (R (R Z5323 u27 27) u91 91) u120 120),Z903,Z903⟩,⟨Z1981,Z6486,Z1981,Z1981⟩,⟨Z3246,(R Z7448 u30 30),Z3246,Z3246⟩,(R Z4590 u109 109)⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R Z4873 u78 78) u124 124),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1136,(R (R Z5562 u109 109) u120 120),Z1136,Z1136⟩,⟨(R u112 (R u106 Z2279 106) 112),Z6788,(R u112 (R u106 Z2279 106) 112),(R u112 (R u106 Z2279 106) 112)⟩,⟨Z3671,(R Z7726 u64 64),Z3671,Z3671⟩⟩,⟨⟨(R u68 Z378 68),(R (R Z5008 u15 15) u120 120),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1394,(R Z5861 u124 124),Z1394,Z1394⟩,⟨(R (R Z2718 u120 120) u124 124),(R Z7013 u111 111),(R (R Z2718 u120 120) u124 124),(R (R Z2718 u120 120) u124 124)⟩,Z3880⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R Z5191 u124 124),(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨Z1765,Z6246,Z1765,Z1765⟩,⟨(R u121 Z2935 121),(R (R Z7256 u30 30) u64 64),(R u121 Z2935 121),(R u121 Z2935 121)⟩,(R Z4246 u126 126)⟩,⟨⟨Z970,(R Z5405 u124 124),Z970,Z970⟩,⟨(R Z2027 u111 111),(R (R Z6566 u30 30) u64 64),(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨Z3357,Z7495,Z3357,Z3357⟩,(R Z4678 u120 120)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21964 ok21964)
