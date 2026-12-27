import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s30382 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 963857190736281630) (lf 90119) (lf 90119)) (node (lf 3825541157) (lf 86865311350814) (lf 3825541157) (lf 3825541157)) (node (lf 8117504253868195217548) (lf 1035944469373550650) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 2056403) (lf 140752253517844) (lf 2056403) (lf 2056403))) (node (node (lf 11476787339) (lf 126452763508794) (lf 11476787339) (lf 11476787339)) (node (lf 3288719377) (lf 94564040261676) (lf 3288719377) (lf 3288719377)) (node (lf 990910679573217476) (lf 1135024762163773526) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 3227907) (lf 12617973816) (lf 3227907) (lf 3227907))) (node (node (lf 117110136316053) (lf 86867458637852) (lf 117110136316053) (lf 117110136316053)) (node (lf 139100905971885) (lf 139646432919598) (lf 139100905971885) (lf 139100905971885)) (node (lf 69825364418591) (lf 15235072038) (lf 69825364418591) (lf 69825364418591)) (node (lf 3522871) (lf 8560118009296671146032) (lf 3522871) (lf 3522871))) (node (node (lf 10551960982613777399830) (lf 112156629106716) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 56630687899719) (lf 98963563429940) (lf 56630687899719) (lf 56630687899719)) (node (lf 811051) (lf 7231790286609372577804) (lf 811051) (lf 811051)) (lf 3457387))) (node (node (node (lf 1335443) (lf 94565516541959) (lf 1335443) (lf 1335443)) (node (lf 1400875) (lf 1134993975837933598) (lf 1400875) (lf 1400875)) (node (lf 16040845511) (lf 125351037239354) (lf 16040845511) (lf 16040845511)) (node (lf 7986798647) (lf 17181098006) (lf 7986798647) (lf 7986798647))) (node (node (lf 918813498284261508) (lf 116557293158484) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 3959857203) (lf 963864884700430380) (lf 3959857203) (lf 3959857203)) (node (lf 119311441748119) (lf 7516979290) (lf 119311441748119) (lf 119311441748119)) (node (lf 3244301) (lf 108864402407486) (lf 3244301) (lf 3244301))) (node (node (lf 7895918115861830975622) (lf 1035922479140667420) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 8523341871) (lf 117654187327534) (lf 8523341871) (lf 8523341871)) (node (lf 1859779) (lf 2097403) (lf 1859779) (lf 1859779)) (node (lf 3227973) (lf 855787295641944120) (lf 3227973) (lf 3227973))) (node (node (lf 999903581552459918) (lf 117655261069340) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 7047028807) (lf 139646432919606) (lf 7047028807) (lf 7047028807)) (node (lf 1663147) (lf 990882087370522636) (lf 1663147) (lf 1663147)) (lf 3449251))) (node (node (node (lf 1171591) (lf 126452763508782) (lf 1171591) (lf 1171591)) (node (lf 103915728511147) (lf 1035914782559649822) (lf 103915728511147) (lf 103915728511147)) (node (lf 101553901350691461164236816) (lf 9298113888429124780108) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 2072701) (lf 17181130778) (lf 2072701) (lf 2072701))) (node (node (lf 3288473613) (lf 126452897726560) (lf 3288473613) (lf 3288473613)) (node (lf 99517816152213) (lf 1135001672419770412) (lf 99517816152213) (lf 99517816152213)) (node (lf 53332287332377) (lf 1144040757645852768) (lf 53332287332377) (lf 53332287332377)) (node (lf 3293463) (lf 17181491270) (lf 3293463) (lf 3293463))) (node (node (lf 972878684850667668) (lf 139646432821276) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 17047216286) (lf 1035953265466703918) (lf 17047216286) (lf 17047216286)) (node (lf 57731273252903) (lf 1022421581366280248) (lf 57731273252903) (lf 57731273252903)) (node (lf 3424597) (lf 990906280384790596) (lf 3424597) (lf 3424597))) (node (node (lf 95119098552483) (lf 1135032458745249820) (lf 95119098552483) (lf 95119098552483)) (node (lf 15638143177) (lf 1035945568885194806) (lf 15638143177) (lf 15638143177)) (node (lf 16980484269) (lf 17181032462) (lf 16980484269) (lf 16980484269)) (lf 3539327))) (node (node (node (lf 1646737) (lf 8926265398) (lf 1646737) (lf 1646737)) (node (lf 8707709976289488486564) (lf 963864884029014060) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14430134419) (lf 1135023662652145748) (lf 14430134419) (lf 14430134419)) (node (lf 14093884496544902529086) (lf 104464745218086) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 12013707411) (lf 1144040758115811430) (lf 12013707411) (lf 12013707411)) (node (lf 93696104730988573316399126) (lf 6040240174) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 139103053717709) (lf 1022421578547707918) (lf 139103053717709) (lf 139103053717709)) (node (lf 3260711) (lf 990888686051000356) (lf 3260711) (lf 3260711))) (node (node (lf 86871821664394) (lf 125351036895260) (lf 86871821664394) (lf 86871821664394)) (node (lf 55531042086981) (lf 98962489425972) (lf 55531042086981) (lf 55531042086981)) (node (lf 13282160193960348811304) (lf 1022435876628267088) (lf 13282160193960348811304) (lf 13282160193960348811304)) (lf 3473761)) (node (node (lf 56628540203047) (lf 774706004842872862) (lf 56628540203047) (lf 56628540203047)) (node (lf 121510062301387) (lf 1135033558256894006) (lf 121510062301387) (lf 121510062301387)) (node (lf 13577312605488510992432) (lf 114359142055956) (lf 13577312605488510992432) (lf 13577312605488510992432)) (lf 6442680327)))) (node (node (node (node (lf 548875) (lf 1035914784774340638) (lf 548875) (lf 548875)) (node (lf 7046897705) (lf 86867458834462) (lf 7046897705) (lf 7046897705)) (node (lf 8707854109071898083468) (lf 117653784674362) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1728691) (lf 91269531746326) (lf 1728691) (lf 1728691))) (node (node (lf 7453250302387237781643) (lf 7516667911) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 7583703085) (lf 1135001672419328044) (lf 7583703085) (lf 7583703085)) (node (lf 990910679573102740) (lf 117655261151318) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 3416479) (lf 118759604551736) (lf 3416479) (lf 3416479))) (node (node (lf 954862087049461892) (lf 86868935032860) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 16912982188) (lf 1035940071326973998) (lf 16912982188) (lf 16912982188)) (node (lf 17114587295) (lf 2056380) (lf 17114587295) (lf 17114587295)) (node (lf 3391803) (lf 140750106263600) (lf 3391803) (lf 3391803))) (node (node (lf 105014032031895) (lf 1144026463994478620) (lf 105014032031895) (lf 105014032031895)) (node (lf 12027736550504451858438) (lf 9298194940028278063156) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 1941731) (lf 96766418878476) (lf 1941731) (lf 1941731)) (lf 3408241))) (node (node (node (lf 106501) (lf 3892690949) (lf 106501) (lf 106501)) (node (lf 3959775267) (lf 9298077834343338311710) (lf 3959775267) (lf 3959775267)) (node (lf 1071978771065159878) (lf 139646433230906) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 17248755897) (lf 140750106050582) (lf 17248755897) (lf 17248755897))) (node (node (lf 81604190059559036492267526) (lf 117656670568534) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 12148170915) (lf 94564443177004) (lf 12148170915) (lf 12148170915)) (node (lf 122609976631495) (lf 1135032458745249882) (lf 122609976631495) (lf 122609976631495)) (node (lf 3244303) (lf 122058542137406) (lf 3244303) (lf 3244303))) (node (node (lf 1677910037) (lf 98959536537628) (lf 1677910037) (lf 1677910037)) (node (lf 69823216705591) (lf 1135024762163740718) (lf 69823216705591) (lf 69823216705591)) (node (lf 57731139018789) (lf 1044959919126413348) (lf 57731139018789) (lf 57731139018789)) (node (lf 3211591) (lf 990906279579484216) (lf 3211591) (lf 3211591))) (node (node (lf 2885984291) (lf 125351037190172) (lf 2885984291) (lf 2885984291)) (node (lf 5973352521) (lf 112157702848566) (lf 5973352521) (lf 5973352521)) (node (lf 8389533805) (lf 140752253452300) (lf 8389533805) (lf 8389533805)) (lf 3391869))) (node (node (node (lf 139271) (lf 138547391594542) (lf 139271) (lf 139271)) (node (lf 103915460059277) (lf 1134993975838244894) (lf 103915460059277) (lf 103915460059277)) (node (lf 1728595) (lf 112157702963276) (lf 1728595) (lf 1728595)) (node (lf 208915598884972) (lf 91270471270436) (lf 208915598884972) (lf 208915598884972))) (node (node (lf 11879456911) (lf 9060614240) (lf 11879456911) (lf 11879456911)) (node (lf 103915996881045) (lf 954862082686615598) (lf 103915996881045) (lf 103915996881045)) (node (lf 14564384981) (lf 1035953266137808996) (lf 14564384981) (lf 14564384981)) (node (lf 3490077) (lf 127557308317776) (lf 3490077) (lf 3490077))) (node (node (lf 32437539397651) (lf 98962086723612) (lf 32437539397651) (lf 32437539397651)) (node (lf 21475344432) (lf 126451354222638) (lf 21475344432) (lf 21475344432)) (node (lf 128108608413863) (lf 17181728956) (lf 128108608413863) (lf 128108608413863)) (node (lf 3277145) (lf 990910679236673616) (lf 3277145) (lf 3277145))) (node (node (lf 125906229436579) (lf 1144040757645852700) (lf 125906229436579) (lf 125906229436579)) (node (lf 6107521035) (lf 125351037190198) (lf 6107521035) (lf 6107521035)) (node (lf 8523751535) (lf 999902480899489806) (lf 8523751535) (lf 8523751535)) (lf 3087237125))) (node (node (node (lf 7379454317793767374980) (lf 138547525812278) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 8707709976289488437388) (lf 1035922479140683820) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 12544308436063486623812) (lf 116555749523540) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 141304358887647) (lf 127554489745446) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 14161207443) (lf 138547525812336) (lf 14161207443) (lf 14161207443)) (node (lf 3825655833) (lf 7516635182) (lf 3825655833) (lf 3825655833)) (node (lf 16913244364) (lf 140754333892628) (lf 16913244364) (lf 16913244364)) (node (lf 3522861) (lf 990906278237306916) (lf 3522861) (lf 3522861))) (node (node (lf 156132597465100) (lf 139646432886812) (lf 156132597465100) (lf 156132597465100)) (node (lf 117111747289283) (lf 1144013269854797876) (lf 117111747289283) (lf 117111747289283)) (node (lf 15638257833) (lf 1022439175700070488) (lf 15638257833) (lf 15638257833)) (lf 3391845)) (node (node (lf 127004935774371) (lf 86865311285278) (lf 127004935774371) (lf 127004935774371)) (node (lf 121509793849485) (lf 1144052852273938486) (lf 121509793849485) (lf 121509793849485)) (node (lf 974965) (lf 127553281785876) (lf 974965) (lf 974965)) (lf 126452897726492)))) (node (node (node (node (lf 1204357) (lf 1134993976576671774) (lf 1204357) (lf 1204357)) (node (lf 15637749927) (lf 86868935229470) (lf 15637749927) (lf 15637749927)) (node (lf 16040730823) (lf 117655261069370) (lf 16040730823) (lf 16040730823)) (node (lf 8389566517) (lf 104463671476246) (lf 8389566517) (lf 8389566517))) (node (node (lf 81000833945388945089052676) (lf 139646903238714) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 97318323159184) (lf 8412634126500250615852) (lf 97318323159184) (lf 97318323159184)) (node (lf 65427317923927) (lf 1026938370301657174) (lf 65427317923927) (lf 65427317923927)) (node (lf 3178761) (lf 17181376568) (lf 3178761) (lf 3178761))) (node (node (lf 47832447000599) (lf 94561624227868) (lf 47832447000599) (lf 47832447000599)) (node (lf 4228341815) (lf 116554273030190) (lf 4228341815) (lf 4228341815)) (node (lf 193520556818520) (lf 15235416144) (lf 193520556818520) (lf 193520556818520)) (node (lf 3522875) (lf 1153025970023153712) (lf 3522875) (lf 3522875))) (node (node (lf 122608365592731) (lf 1026937269984591900) (lf 122608365592731) (lf 122608365592731)) (node (lf 15503777987) (lf 116553870164022) (lf 15503777987) (lf 15503777987)) (node (lf 1958115) (lf 107761535320076) (lf 1958115) (lf 1958115)) (lf 3506545))) (node (node (node (lf 1155205) (lf 112159112134702) (lf 1155205) (lf 1155205)) (node (lf 94569476931722) (lf 9371900839435329765406) (lf 94569476931722) (lf 94569476931722)) (node (lf 1071978771065127054) (lf 1144039658134208570) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 17181638840) (lf 96767358402586) (lf 17181638840) (lf 17181638840))) (node (node (lf 9961448981879698046982) (lf 7516930053) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 31339638464533) (lf 1026915279752134700) (lf 31339638464533) (lf 31339638464533)) (node (lf 999917878962176150) (lf 138546787516506) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 3195157) (lf 118760409858116) (lf 3195157) (lf 3195157))) (node (node (lf 5972893717) (lf 116553870065692) (lf 5972893717) (lf 5972893717)) (node (lf 69823216672815) (lf 7516930094) (lf 69823216672815) (lf 69823216672815)) (node (lf 107598678076771388835266596) (lf 1022421580158320678) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3375437) (lf 140751448539216) (lf 3375437) (lf 3375437))) (node (node (lf 11476983971) (lf 139646433181724) (lf 11476983971) (lf 11476983971)) (node (lf 14027399367) (lf 116554675683382) (lf 14027399367) (lf 14027399367)) (node (lf 7315693645) (lf 84671925010446) (lf 7315693645) (lf 7315693645)) (lf 3506557))) (node (node (node (lf 1384583) (lf 98964972453940) (lf 1384583) (lf 1384583)) (node (lf 103915728511117) (lf 9298194927933650157598) (lf 103915728511117) (lf 103915728511117)) (node (lf 5704933395) (lf 1144026463994642508) (lf 5704933395) (lf 5704933395)) (node (lf 141304224522429) (lf 104464611000356) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 14027202705) (lf 125353251962980) (lf 14027202705) (lf 14027202705)) (node (lf 846776247694688404) (lf 1035926877187244078) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 14564368537) (lf 1144039658134306916) (lf 14564368537) (lf 14564368537)) (node (lf 3490079) (lf 14899970142) (lf 3490079) (lf 3490079))) (node (node (lf 50031738740763) (lf 1135006070465789980) (lf 50031738740763) (lf 50031738740763)) (node (lf 4765294659) (lf 1144052852273938478) (lf 4765294659) (lf 4765294659)) (node (lf 8781695141208057757862) (lf 1022431477776384068) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3440987)) (node (node (lf 125906229502117) (lf 774706000950558750) (lf 125906229502117) (lf 125906229502117)) (node (lf 1663171) (lf 125351037239350) (lf 1663171) (lf 1663171)) (node (lf 8523735087) (lf 82473304375316) (lf 8523735087) (lf 8523735087)) (lf 98964972404764))) (node (node (node (lf 5033271307) (lf 116557292929082) (lf 5033271307) (lf 5033271307)) (node (lf 91277957943850287122169894) (lf 810742498443296812) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 119311307530389) (lf 1035944470044786772) (lf 119311307530389) (lf 119311307530389)) (node (lf 1153061709118554334) (lf 104465416306736) (lf 1153061709118554334) (lf 1153061709118554334))) (node (node (lf 1220629) (lf 1144052852877934716) (lf 1220629) (lf 1220629)) (node (lf 12416622761) (lf 116553870164014) (lf 12416622761) (lf 12416622761)) (node (lf 69825498701915) (lf 1022421579084578838) (lf 69825498701915) (lf 69825498701915)) (node (lf 3457327) (lf 8560081975002093977638) (lf 3457327) (lf 3457327))) (node (node (lf 52228882915351) (lf 6040272924) (lf 52228882915351) (lf 52228882915351)) (node (lf 125907840344261) (lf 954862084565925940) (lf 125907840344261) (lf 125907840344261)) (node (lf 909421) (lf 17181728988) (lf 909421) (lf 909421)) (lf 3359079)) (node (node (lf 126455112851590) (lf 86867861422110) (lf 126455112851590) (lf 126455112851590)) (node (lf 130306960662733) (lf 1026932871938015290) (lf 130306960662733) (lf 130306960662733)) (node (lf 974947) (lf 7010555462912068419604) (lf 974947) (lf 974947)) (lf 139647037456412)))) (node (node (node (node (lf 1335431) (lf 94566925910060) (lf 1335431) (lf 1335431)) (node (lf 12416589993) (lf 86867861520414) (lf 12416589993) (lf 12416589993)) (node (lf 16040730767) (lf 126450683035706) (lf 16040730767) (lf 16040730767)) (node (lf 8523800679) (lf 118757322850326) (lf 8523800679) (lf 8523800679))) (node (node (lf 112709673787531) (lf 1144026464464650316) (lf 112709673787531) (lf 112709673787531)) (node (lf 11879645328) (lf 8412670155297269645356) (lf 11879645328) (lf 11879645328)) (node (lf 103367511432038939215151174) (lf 1144031961552912470) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3293449) (lf 1802428) (lf 3293449) (lf 3293449))) (node (node (lf 118207768879251) (lf 963864884028997660) (lf 118207768879251) (lf 118207768879251)) (node (lf 4228309039) (lf 116555749425198) (lf 4228309039) (lf 4228309039)) (node (lf 843875) (lf 15235530846) (lf 843875) (lf 843875)) (node (lf 3473729) (lf 990906279042613296) (lf 3473729) (lf 3473729))) (node (node (lf 122608365592719) (lf 117653784674332) (lf 122608365592719) (lf 122608365592719)) (node (lf 1646665) (lf 125351036928054) (lf 1646665) (lf 1646665)) (node (lf 1859787) (lf 14765096972) (lf 1859787) (lf 1859787)) (lf 3424627))) (node (node (node (lf 122887) (lf 8926216238) (lf 122887) (lf 122887)) (node (lf 11068532859376786292772) (lf 9298122870339612098590) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 62128917192777) (lf 138546787516474) (lf 62128917192777) (lf 62128917192777)) (node (lf 1007707) (lf 118757591285786) (lf 1007707) (lf 1007707))) (node (node (lf 1187857) (lf 138547525812314) (lf 1187857) (lf 1187857)) (node (lf 101716973740197) (lf 9298185928430976794668) (lf 101716973740197) (lf 101716973740197)) (node (lf 1777753) (lf 1135032458745249888) (lf 1777753) (lf 1777753)) (node (lf 3162391) (lf 114362497499206) (lf 3162391) (lf 3162391))) (node (node (lf 14563877015) (lf 125351036829724) (lf 14563877015) (lf 14563877015)) (node (lf 2080959) (lf 126450683084846) (lf 2080959) (lf 2080959)) (node (lf 8707908163813707907236) (lf 1022421580829409328) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3178833) (lf 1153030369009254462) (lf 3178833) (lf 3178833))) (node (node (lf 1351717) (lf 138546787385372) (lf 1351717) (lf 1351717)) (node (lf 14564270277) (lf 1144030862041055286) (lf 14564270277) (lf 14564270277)) (node (lf 16980484325) (lf 104463134605326) (lf 16980484325) (lf 16980484325)) (lf 3408255))) (node (node (node (lf 1384581) (lf 1135006071070359604) (lf 1384581) (lf 1384581)) (node (lf 130304812884133) (lf 810742494416715820) (lf 130304812884133) (lf 130304812884133)) (node (lf 14430150867) (lf 1144026463994773580) (lf 14430150867) (lf 14430150867)) (node (lf 1153060609606779068) (lf 127554355527716) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 1812111379) (lf 126451354222597) (lf 1812111379) (lf 1812111379)) (node (lf 31339772698647) (lf 3892756526) (lf 31339772698647) (lf 31339772698647)) (node (lf 12765696389844703002650) (lf 1144052852273938544) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3227941) (lf 17181687902) (lf 3227941) (lf 3227941))) (node (node (lf 86871821664394) (lf 116553870131228) (lf 86871821664394) (lf 86871821664394)) (node (lf 14161600707) (lf 918833285130829876) (lf 14161600707) (lf 14161600707)) (node (lf 62129454243941) (lf 124809335324742) (lf 62129454243941) (lf 62129454243941)) (lf 3318163)) (node (node (lf 8412526040113556504708) (lf 7895981169550786134046) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 44535388872717) (lf 125351842578486) (lf 44535388872717) (lf 44535388872717)) (node (lf 62129856913489) (lf 96766955749396) (lf 62129856913489) (lf 62129856913489)) (lf 9060171804))) (node (node (node (lf 10403029131) (lf 6442926087) (lf 10403029131) (lf 10403029131)) (node (lf 1450033) (lf 94565516623916) (lf 1450033) (lf 1450033)) (node (lf 121510599237829) (lf 117654187360342) (lf 121510599237829) (lf 121510599237829)) (node (lf 17249067261) (lf 14765391920) (lf 17249067261) (lf 17249067261))) (node (node (lf 83418980732527781374738436) (lf 86865042718748) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 11585104751532957909018) (lf 125351036928046) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 69825498701855) (lf 1022439171270885398) (lf 69825498701855) (lf 69825498701855)) (node (lf 3424565) (lf 999902482510102566) (lf 3424565) (lf 3424565))) (node (node (lf 34636696838159) (lf 7516667932) (lf 34636696838159) (lf 34636696838159)) (node (lf 8412670170696942895236) (lf 963869283820683316) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 909411) (lf 990869992742436876) (lf 909411) (lf 909411)) (lf 3539303)) (node (node (lf 3288670247) (lf 810734797969588254) (lf 3288670247) (lf 3288670247)) (node (lf 121509793800333) (lf 1144026463994478650) (lf 121509793800333) (lf 121509793800333)) (node (lf 811059) (lf 8191210134026410508308) (lf 811059) (lf 811059)) (lf 86870478733342))))) (node (node (node (node (node (lf 548871) (lf 86870479028254) (lf 548871) (lf 548871)) (node (lf 7046766629) (lf 918821190502891550) (lf 7046766629) (lf 7046766629)) (node (lf 8707800064226900869260) (lf 116555749425210) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 2056371) (lf 1153043560330412052) (lf 2056371) (lf 2056371))) (node (node (lf 13624270987) (lf 126452897726522) (lf 13624270987) (lf 13624270987)) (node (lf 7583703087) (lf 1026915279751823404) (lf 7583703087) (lf 7583703087)) (node (lf 990910679573217428) (lf 1144031961552732246) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 3252619) (lf 104465953177656) (lf 3252619) (lf 3252619))) (node (node (lf 810731505810817156) (lf 86867861291036) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 12685050028) (lf 954875276826345518) (lf 12685050028) (lf 12685050028)) (node (lf 17114587351) (lf 15235153968) (lf 17114587351) (lf 17114587351)) (node (lf 3277113) (lf 855787295105073200) (lf 3277113) (lf 3277113))) (node (node (lf 10551960982613777399822) (lf 1026932871938015260) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 12027664485213765386246) (lf 1144013269855060020) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 614443) (lf 990873291277369356) (lf 614443) (lf 614443)) (lf 3539307))) (node (node (node (lf 1597587) (lf 1144008872278605868) (lf 1597587) (lf 1597587)) (node (lf 3154485291) (lf 1144001175226892318) (lf 3154485291) (lf 3154485291)) (node (lf 14966907023) (lf 126450683084858) (lf 14966907023) (lf 14966907023)) (node (lf 7986667575) (lf 7674593214670058078230) (lf 7986667575) (lf 7986667575))) (node (node (lf 918828891447050372) (lf 1135023663390621780) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 3557187619) (lf 8412679162496524402732) (lf 3557187619) (lf 3557187619)) (node (lf 122610110881991) (lf 138546787385434) (lf 122610110881991) (lf 122610110881991)) (node (lf 3326221) (lf 114361960628286) (lf 3326221) (lf 3326221))) (node (node (lf 963853893275631750) (lf 94565516541980) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 8523341855) (lf 1026938369496236078) (lf 8523341855) (lf 8523341855)) (node (lf 1859747) (lf 1022408385884373028) (lf 1859747) (lf 1859747)) (node (lf 3293509) (lf 7674701319752812838968) (lf 3293509) (lf 3293509))) (node (node (lf 999903581552427150) (lf 1135024762163740700) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 5436416069) (lf 963882476215304246) (lf 5436416069) (lf 5436416069)) (node (lf 9224444023323630321834) (lf 990888684440387596) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 3187075))) (node (node (node (lf 1237127) (lf 126452897726510) (lf 1237127) (lf 1237127)) (node (lf 97318390292621) (lf 86868935524382) (lf 97318390292621) (lf 97318390292621)) (node (lf 14027432137) (lf 963882476886474828) (lf 14027432137) (lf 14027432137)) (node (lf 1711436586065756268) (lf 990888685379911706) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 5435957261) (lf 7516979205) (lf 5435957261) (lf 5435957261)) (node (lf 103916265447589) (lf 1144008871808729132) (lf 103916265447589) (lf 103916265447589)) (node (lf 12691760790363645214744) (lf 138546787516512) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 3326231) (lf 118761215164496) (lf 3326231) (lf 3326231))) (node (node (lf 1269787) (lf 98959670804508) (lf 1269787) (lf 1269787)) (node (lf 4228325425) (lf 125351842578478) (lf 4228325425) (lf 4228325425)) (node (lf 108203214782563847118798918) (lf 1022425979412856888) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3490133) (lf 999920076709412932) (lf 3490133) (lf 3490133))) (node (node (lf 99517145063587) (lf 1144039658134208540) (lf 99517145063587) (lf 99517145063587)) (node (lf 1663051) (lf 117655261069366) (lf 1663051) (lf 1663051)) (node (lf 15906480301) (lf 7305658328797149446158) (lf 15906480301) (lf 15906480301)) (lf 86870478536732))) (node (node (node (lf 1384601) (lf 8926396470) (lf 1384601) (lf 1384601)) (node (lf 8707655931444491223180) (lf 94564040163372) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 963886882651390098) (lf 1144030862041104468) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 14093884496544902398014) (lf 114360350015526) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 14161191059) (lf 138546787516421) (lf 14161191059) (lf 14161191059)) (node (lf 1515577) (lf 6442893358) (lf 1515577) (lf 1515577)) (node (lf 138553297895628) (lf 15234924564) (lf 138553297895628) (lf 138553297895628)) (node (lf 3309863) (lf 1153018272636338212) (lf 3309863) (lf 3309863))) (node (node (lf 15944730714125) (lf 126450682740764) (lf 15944730714125) (lf 15944730714125)) (node (lf 97926090784102505085681668) (lf 1026919677798334516) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 13282160193960214593576) (lf 124809335406672) (lf 13282160193960214593576) (lf 13282160193960214593576)) (lf 3490145)) (node (node (lf 88858040197222780681601030) (lf 9297933719155262193694) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 114912724082829) (lf 1144040757645852726) (lf 114912724082829) (lf 114912724082829)) (node (lf 13577312605488510795824) (lf 118757188632596) (lf 13577312605488510795824) (lf 13577312605488510795824)) (lf 9060483100)))) (node (node (node (node (lf 286739) (lf 86870344990750) (lf 286739) (lf 286739)) (node (lf 11342766245) (lf 86867861487646) (lf 11342766245) (lf 11342766245)) (node (lf 14966989003) (lf 117654187327546) (lf 14966989003) (lf 14966989003)) (node (lf 137454121795762) (lf 96767089967126) (lf 137454121795762) (lf 137454121795762))) (node (node (lf 1155085) (lf 9060614202) (lf 1155085) (lf 1155085)) (node (lf 7583703081) (lf 1144008871808286764) (lf 7583703081) (lf 7583703081)) (node (lf 1761367) (lf 1135024762163822678) (lf 1761367) (lf 1761367)) (node (lf 3514795) (lf 14765457464) (lf 3514795) (lf 3514795))) (node (node (lf 954862087250813060) (lf 1134993975837704220) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 138551150149804) (lf 112157702848558) (lf 138551150149804) (lf 138551150149804)) (node (lf 139652943757470) (lf 15235268670) (lf 139652943757470) (lf 139652943757470)) (node (lf 3440955) (lf 7231979457584931782704) (lf 3440955) (lf 3440955))) (node (node (lf 122606218076311) (lf 963886874261880860) (lf 122606218076311) (lf 122606218076311)) (node (lf 14430052551) (lf 1135006070466281524) (lf 14430052551) (lf 14430052551)) (node (lf 2056429) (lf 101164465455116) (lf 2056429) (lf 2056429)) (lf 3441009))) (node (node (node (lf 172037) (lf 8925954094) (lf 172037) (lf 172037)) (node (lf 3959775243) (lf 954849988461625374) (lf 3959775243) (lf 3959775243)) (node (lf 999913480043151502) (lf 1035953265466703930) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 15638143161) (lf 7674701301061115166742) (lf 15638143161) (lf 15638143161))) (node (node (lf 9961376916589078724614) (lf 1135024762902249558) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 12148170899) (lf 1026915279752085548) (lf 12148170899) (lf 12148170899)) (node (lf 118211661586583) (lf 1144039658134208602) (lf 118211661586583) (lf 118211661586583)) (node (lf 3260687) (lf 17181425726) (lf 3260687) (lf 3260687))) (node (node (lf 3825410071) (lf 3624255516) (lf 3825410071) (lf 3825410071)) (node (lf 34638576082975) (lf 6443188270) (lf 34638576082975) (lf 34638576082975)) (node (lf 107598678076773038304280644) (lf 140752723410980) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3227975) (lf 999920075904106552) (lf 3227975) (lf 3227975))) (node (node (lf 11208532131) (lf 126450683035676) (lf 11208532131) (lf 11208532131)) (node (lf 7047094345) (lf 1135019264605519926) (lf 7047094345) (lf 7047094345)) (node (lf 7584194637) (lf 81373390077966) (lf 7584194637) (lf 7584194637)) (lf 3416479))) (node (node (node (lf 79791760605869320014184452) (lf 138547525812270) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 103915728511141) (lf 1144001175227203614) (lf 103915728511141) (lf 103915728511141)) (node (lf 5839167571) (lf 1135019264605634636) (lf 5839167571) (lf 5839167571)) (node (lf 1711436586065756268) (lf 96768029491236) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 14026940559) (lf 139646903238752) (lf 14026940559) (lf 14026940559)) (node (lf 846777897163571364) (lf 963869282075574318) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 14564384969) (lf 9298194966416557129828) (lf 14564384969) (lf 14564384969)) (node (lf 3522845) (lf 17181573200) (lf 3522845) (lf 3522845))) (node (node (lf 50029725442067) (lf 98962489376796) (lf 50029725442067) (lf 50029725442067)) (node (lf 175926021652528) (lf 1135033558256893998) (lf 175926021652528) (lf 175926021652528)) (node (lf 131407143297191) (lf 1022425979815510078) (lf 131407143297191) (lf 131407143297191)) (node (lf 3342681) (lf 140752254074968) (lf 3342681) (lf 3342681))) (node (node (lf 99517413531813) (lf 138546787516444) (lf 99517413531813) (lf 99517413531813)) (node (lf 1679563) (lf 7516930102) (lf 1679563) (lf 1679563)) (node (lf 7584210991) (lf 990899679691046926) (lf 7584210991) (lf 7584210991)) (lf 8925855772))) (node (node (node (lf 1006739467) (lf 139646903238710) (lf 1006739467) (lf 1006739467)) (node (lf 26941189316623) (lf 94565516558380) (lf 26941189316623) (lf 26941189316623)) (node (lf 12544308436063486623764) (lf 1135023662652194900) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 141304358887615) (lf 17181229094) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 12013756563) (lf 139646903238768) (lf 12013756563) (lf 12013756563)) (node (lf 3825639465) (lf 138546787041326) (lf 3825639465) (lf 3825639465)) (node (lf 138553297895628) (lf 15234940950) (lf 138553297895628) (lf 138553297895628)) (node (lf 3359023) (lf 6789194543922755797030) (lf 3359023) (lf 3359023))) (node (node (lf 1302559) (lf 112155286781980) (lf 1302559) (lf 1302559)) (node (lf 125907840311491) (lf 918833286070501428) (lf 125907840311491) (lf 125907840311491)) (node (lf 15638241481) (lf 140754334449752) (lf 15638241481) (lf 15638241481)) (lf 3424613)) (node (node (lf 92370185240710) (lf 918821190502826014) (lf 92370185240710) (lf 92370185240710)) (node (lf 121510062301381) (lf 963882476215304250) (lf 121510062301381) (lf 121510062301381)) (node (lf 958563) (lf 17181081620) (lf 958563) (lf 958563)) (lf 9060614172)))) (node (node (node (node (lf 1335429) (lf 1144001175697211422) (lf 1335429) (lf 1335429)) (node (lf 11879653541) (lf 1134993975837900830) (lf 11879653541) (lf 11879653541)) (node (lf 14027382927) (lf 1144031961552699450) (lf 14027382927) (lf 14027382927)) (node (lf 7852564565) (lf 107762206408726) (lf 7852564565) (lf 7852564565))) (node (node (lf 81000834017446539126980612) (lf 139647037456442) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11879678120) (lf 918828889500385324) (lf 11879678120) (lf 11879678120)) (node (lf 52232775720983) (lf 9371972927815693402198) (lf 52232775720983) (lf 52232775720983)) (node (lf 3211529) (lf 12752224318) (lf 3211529) (lf 3211529))) (node (node (lf 47832447049751) (lf 94561892663324) (lf 47832447049751) (lf 47832447049751)) (node (lf 4228341807) (lf 116554675683374) (lf 4228341807) (lf 4228341807)) (node (lf 193520556818512) (lf 15235481688) (lf 193520556818512) (lf 193520556818512)) (node (lf 3350935) (lf 990899681972748336) (lf 3350935) (lf 3350935))) (node (node (lf 105014031999119) (lf 1035944469373550620) (lf 105014031999119) (lf 105014031999119)) (node (lf 127008023044291) (lf 117653516009526) (lf 127008023044291) (lf 127008023044291)) (node (lf 2056431) (lf 108861046964236) (lf 2056431) (lf 2056431)) (lf 3539313))) (node (node (node (lf 1220741) (lf 116557158711342) (lf 1220741) (lf 1220741)) (node (lf 1417261) (lf 963857187716382750) (lf 1417261) (lf 1417261)) (node (lf 1071978770662473870) (lf 126451354222650) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 15571026104) (lf 12617728026) (lf 15571026104) (lf 15571026104))) (node (node (lf 10671497359) (lf 8926396506) (lf 10671497359) (lf 10671497359)) (node (lf 11363716797751741530148) (lf 94565516967980) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 972895731106496662) (lf 139646433362010) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 3227925) (lf 14765555780) (lf 3227925) (lf 3227925))) (node (node (lf 5973155865) (lf 117653515911196) (lf 5973155865) (lf 5973155865)) (node (lf 69823216672799) (lf 138546787336238) (lf 69823216672799) (lf 69823216672799)) (node (lf 128108474179749) (lf 1044959919260631078) (lf 128108474179749) (lf 128108474179749)) (node (lf 3391821) (lf 127558114312296) (lf 3391821) (lf 3391821))) (node (node (lf 12013854883) (lf 125351037239324) (lf 12013854883) (lf 12013854883)) (node (lf 14564270279) (lf 1026937269984591926) (lf 14564270279) (lf 14564270279)) (node (lf 8389501005) (lf 91268994875406) (lf 8389501005) (lf 8389501005)) (lf 3539325))) (node (node (node (lf 1646727) (lf 1026919680013271092) (lf 1646727) (lf 1646727)) (node (lf 130304812916909) (lf 1134993975838375966) (lf 130304812916909) (lf 130304812916909)) (node (lf 6107619411) (lf 9298185946023162839116) (lf 6107619411) (lf 6107619411)) (node (lf 139104127525053) (lf 114360215797796) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 936845489248256140) (lf 1135032459349426276) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 846777897163456660) (lf 98963563118638) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 977398781112287384) (lf 1135033558256975974) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 3522847) (lf 15571058792) (lf 3522847) (lf 3522847))) (node (node (lf 50031738707987) (lf 1144013269854748700) (lf 50031738707987) (lf 50031738707987)) (node (lf 13356277955) (lf 98963563135028) (lf 13356277955) (lf 13356277955)) (node (lf 1044962122311188646) (lf 1044959921273897028) (lf 1044962122311188646) (lf 1044962122311188646)) (lf 3473755)) (node (node (lf 6641602578041397330052) (lf 774706001218994206) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1663115) (lf 7516979254) (lf 1663115) (lf 1663115)) (node (lf 17114718439) (lf 84672327663636) (lf 17114718439) (lf 17114718439)) (lf 98965106622492))) (node (node (node (lf 1812062219) (lf 117656804573242) (lf 1812062219) (lf 1812062219)) (node (lf 91277957943850287122169870) (lf 9371756731943835041836) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 121510330785989) (lf 9298194957620464107604) (lf 121510330785989) (lf 121510330785989)) (node (lf 1153061709118554302) (lf 107763951239216) (lf 1153061709118554302) (lf 1153061709118554302))) (node (node (lf 46731190542357) (lf 774706000279355420) (lf 46731190542357) (lf 46731190542357)) (node (lf 12416622745) (lf 117653516009518) (lf 12416622745) (lf 12416622745)) (node (lf 53332690034719) (lf 1022425977131155478) (lf 53332690034719) (lf 53332690034719)) (node (lf 3244337) (lf 7674674288259443916838) (lf 3244337) (lf 3244337))) (node (node (lf 34636696870927) (lf 6442926108) (lf 34636696870927) (lf 34636696870927)) (node (lf 125908377247941) (lf 9371900851529957670964) (lf 125908377247941) (lf 125908377247941)) (node (lf 893027) (lf 17181925596) (lf 893027) (lf 893027)) (lf 3408231)) (node (node (lf 126455045701766) (lf 1035914782559289374) (lf 126455045701766) (lf 126455045701766)) (node (lf 121510062301325) (lf 1035940071326974010) (lf 121510062301325) (lf 121510062301325)) (node (lf 974931) (lf 990888684977258516) (lf 974931) (lf 974931)) (lf 774706000279355399)))) (node (node (node (node (lf 1204363) (lf 94566925942828) (lf 1204363) (lf 1204363)) (node (lf 15637815465) (lf 1026907583170428958) (lf 15637815465) (lf 15637815465)) (node (lf 14966939847) (lf 7516930106) (lf 14966939847) (lf 14966939847)) (node (lf 8523800663) (lf 14765178902) (lf 8523800663) (lf 8523800663))) (node (node (lf 112711552835723) (lf 116557293027412) (lf 112711552835723) (lf 112711552835723)) (node (lf 97318323159184) (lf 954857686519414828) (lf 97318323159184) (lf 97318323159184)) (node (lf 103367511432038939215151126) (lf 9372081014206750490710) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3326217) (lf 14899707998) (lf 3326217) (lf 3326217))) (node (node (lf 118208171548823) (lf 94564040146972) (lf 118208171548823) (lf 118208171548823)) (node (lf 4228309023) (lf 1135023662652096558) (lf 4228309023) (lf 4228309023)) (node (lf 811043) (lf 16846143582) (lf 811043) (lf 811043)) (node (lf 3522881) (lf 990910677089189936) (lf 3522881) (lf 3522881))) (node (node (lf 855771350710796430) (lf 117654187327516) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 4899528773) (lf 126450682773558) (lf 4899528773) (lf 4899528773)) (node (lf 1859755) (lf 122055186694156) (lf 1859755) (lf 1859755)) (lf 3506547))) (node (node (node (lf 188423) (lf 8926265390) (lf 188423) (lf 188423)) (node (lf 90673421184014633310388236) (lf 9371909846634584522782) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 62128917192721) (lf 139646433361978) (lf 62128917192721) (lf 62128917192721)) (node (lf 1007675) (lf 14765211674) (lf 1007675) (lf 1007675))) (node (node (lf 1140973581) (lf 139646433181701) (lf 1140973581) (lf 1140973581)) (node (lf 101716973740181) (lf 9371972904725949218860) (lf 101716973740181) (lf 101716973740181)) (node (lf 53332287348821) (lf 1144039658134208608) (lf 53332287348821) (lf 53332287348821)) (node (lf 3211543) (lf 118760544075846) (lf 3211543) (lf 3211543))) (node (node (lf 12416393365) (lf 126450682675228) (lf 12416393365) (lf 12416393365)) (node (lf 17047216286) (lf 7516979246) (lf 17047216286) (lf 17047216286)) (node (lf 1044961022799544484) (lf 124809335144496) (lf 1044961022799544484) (lf 1044961022799544484)) (node (lf 3244369) (lf 1153040264614051902) (lf 3244369) (lf 3244369))) (node (node (lf 55528894341157) (lf 139646433230876) (lf 55528894341157) (lf 55528894341157)) (node (lf 15638012101) (lf 117653784674358) (lf 15638012101) (lf 15638012101)) (node (lf 15906676941) (lf 114358739402766) (lf 15906676941) (lf 15906676941)) (lf 3441023))) (node (node (node (lf 1646725) (lf 1144013270325116980) (lf 1646725) (lf 1646725)) (node (lf 130303739076749) (lf 94561624244268) (lf 130303739076749) (lf 130303739076749)) (node (lf 14295916739) (lf 963886874932985940) (lf 14295916739) (lf 14295916739)) (node (lf 1139548160517701820) (lf 17181212708) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 1812127763) (lf 126452763590758) (lf 1812127763) (lf 1812127763)) (node (lf 34638307581975) (lf 112155286749230) (lf 34638307581975) (lf 34638307581975)) (node (lf 12765696389844702937114) (lf 15234859020) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3309861) (lf 17181769832) (lf 3309861) (lf 3309861))) (node (node (lf 10604470418) (lf 117653515976732) (lf 10604470418) (lf 10604470418)) (node (lf 8338874188302428700867) (lf 954862082686664756) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 62129454243913) (lf 1022439174492110918) (lf 62129454243913) (lf 62129454243913)) (lf 3375457)) (node (node (lf 8412526040113757855876) (lf 774706003366477854) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 12249124497688531386436) (lf 1135032458745249846) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 62129856716849) (lf 101165002326036) (lf 62129856716849) (lf 62129856716849)) (lf 112159246352412))) (node (node (node (lf 11476770955) (lf 9060483130) (lf 11476770955) (lf 11476770955)) (node (lf 3288719405) (lf 1135001672419295276) (lf 3288719405) (lf 3288719405)) (node (lf 121510599237781) (lf 1026938369496268886) (lf 121510599237781) (lf 121510599237781)) (node (lf 17249059068) (lf 122057602613296) (lf 17249059068) (lf 17249059068))) (node (node (lf 83418980840614172431630340) (lf 86865311154204) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 11585104751532957843482) (lf 126450682773550) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 69825364451415) (lf 15234973722) (lf 69825364451415) (lf 69825364451415)) (node (lf 3408183) (lf 7674701309857208188966) (lf 3408183) (lf 3408183))) (node (node (lf 52228882882575) (lf 138546787074076) (lf 52228882882575) (lf 52228882882575)) (node (lf 8412670172895966150788) (lf 9371909858729212428340) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 909387) (lf 5682263784414951669772) (lf 909387) (lf 909387)) (lf 3309929)) (node (node (lf 3825541159) (lf 810734800385507358) (lf 3825541159) (lf 3825541159)) (node (lf 130305886822541) (lf 116554273030202) (lf 130305886822541) (lf 130305886822541)) (node (lf 679987) (lf 1153025968144105492) (lf 679987) (lf 679987)) (lf 86870478766110))))) (node (node (node (node (node (lf 155659) (lf 86870479077406) (lf 155659) (lf 155659)) (node (lf 3825606697) (lf 954849988058726430) (lf 3825606697) (lf 3825606697)) (node (lf 8707854109071898132620) (lf 1135023662652096570) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1859795) (lf 84672461881366) (lf 1859795) (lf 1859795))) (node (node (lf 11476885643) (lf 7516667909) (lf 11476885643) (lf 11476885643)) (node (lf 3288703017) (lf 1035922479140782124) (lf 3288703017) (lf 3288703017)) (node (lf 972894631594852500) (lf 1026938369496318038) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 3260675) (lf 107764488110136) (lf 3260675) (lf 3260675))) (node (node (lf 954846693886673028) (lf 1026907583170199580) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 138551150149804) (lf 963882476215304238) (lf 138551150149804) (lf 138551150149804)) (node (lf 14967038111) (lf 15235219512) (lf 14967038111) (lf 14967038111)) (node (lf 3309881) (lf 120958896963632) (lf 3309881) (lf 3309881))) (node (node (lf 10551960982613777367054) (lf 1035940071326973980) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 12027736542807803314182) (lf 98963563479092) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 109412288176133264657432618) (lf 82472767504396) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3285391))) (node (node (node (lf 1597603) (lf 98964972404782) (lf 1597603) (lf 1597603)) (node (lf 3959791659) (lf 918821191442595870) (lf 3959791659) (lf 3959791659)) (node (lf 16040648847) (lf 7516979258) (lf 16040648847) (lf 16040648847)) (node (lf 17248887001) (lf 846773497035620374) (lf 17248887001) (lf 17248887001))) (node (node (lf 918828891648401540) (lf 1144030862511161428) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 3959873587) (lf 963864885774172204) (lf 3959873587) (lf 3959873587)) (node (lf 122610110881943) (lf 139646433230938) (lf 122610110881943) (lf 122610110881943)) (node (lf 3162383) (lf 118760007204926) (lf 3162383) (lf 3162383))) (node (node (lf 963857191877664902) (lf 1135001672419213340) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 34638576148527) (lf 1035945568885194798) (lf 34638576148527) (lf 34638576148527)) (node (lf 1876069) (lf 1022413883442593828) (lf 1876069) (lf 1876069)) (node (lf 3342661) (lf 8191210153817619808312) (lf 3342661) (lf 3342661))) (node (node (lf 8191210140077751713934) (lf 1144031961552699420) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 5973286981) (lf 112156226453558) (lf 5973286981) (lf 5973286981)) (node (lf 1941613) (lf 990893082486964236) (lf 1941613) (lf 1941613)) (lf 3219847))) (node (node (node (lf 1368199) (lf 8926396462) (lf 1368199) (lf 1368199)) (node (lf 103915460059301) (lf 1144001175227154462) (lf 103915460059301) (lf 103915460059301)) (node (lf 14027432081) (lf 963882477960216652) (lf 14027432081) (lf 14027432081)) (node (lf 1711436586065756268) (lf 990893083426488346) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 5436219409) (lf 8926396512) (lf 5436219409) (lf 5436219409)) (node (lf 103916265447573) (lf 98959670804526) (lf 103916265447573) (lf 103916265447573)) (node (lf 12691792317210438467608) (lf 139646433362016) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 3244315) (lf 14765654096) (lf 3244315) (lf 3244315))) (node (node (lf 32437673631771) (lf 98959939239964) (lf 32437673631771) (lf 32437673631771)) (node (lf 175926021652528) (lf 1135032458745249838) (lf 175926021652528) (lf 175926021652528)) (node (lf 108203214782563847118798886) (lf 104466221916222) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3424599) (lf 990906280519008326) (lf 3424599) (lf 3424599))) (node (node (lf 99517413499043) (lf 126451354222620) (lf 99517413499043) (lf 99517413499043)) (node (lf 6107537483) (lf 1144031961552699446) (lf 6107537483) (lf 6107537483)) (node (lf 1957999) (lf 7674638246268285353998) (lf 1957999) (lf 1957999)) (lf 94560953008133))) (node (node (node (lf 1646745) (lf 9060614198) (lf 1646745) (lf 1646745)) (node (lf 8707709976289488486540) (lf 94564442816556) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1744981) (lf 1026937269984690260) (lf 1744981) (lf 1744981)) (node (lf 14093884496544365527102) (lf 14765309990) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 10403111059) (lf 138547391594608) (lf 10403111059) (lf 10403111059)) (node (lf 3825655861) (lf 125351036895278) (lf 3825655861) (lf 3825655861)) (node (lf 14832795852) (lf 1022424877485293588) (lf 14832795852) (lf 14832795852)) (node (lf 3375405) (lf 855787294299766820) (lf 3375405) (lf 3375405))) (node (node (lf 156132597514260) (lf 7516635164) (lf 156132597514260) (lf 156132597514260)) (node (lf 97926681079912863791333380) (lf 1035926877187293236) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15638257893) (lf 1044959922079203408) (lf 15638257893) (lf 15638257893)) (lf 3514795)) (node (node (lf 88859811084653856798556166) (lf 9371720695450234617886) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 121509793849541) (lf 138546787516470) (lf 121509793849541) (lf 121509793849541)) (node (lf 13577312605488242360368) (lf 14765162516) (lf 13577312605488242360368) (lf 13577312605488242360368)) (lf 125351036682245)))) (node (node (node (node (lf 77978150488493595035746308) (lf 86870479208478) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11879653543) (lf 1026907583170396190) (lf 11879653543) (lf 11879653543)) (node (lf 14027415695) (lf 1026938369496236090) (lf 14027415695) (lf 14027415695)) (node (lf 8389566565) (lf 101165136543766) (lf 8389566565) (lf 8389566565))) (node (node (lf 42334217805837) (lf 138547391594554) (lf 42334217805837) (lf 42334217805837)) (node (lf 7583703057) (lf 918828888023990316) (lf 7583703057) (lf 7583703057)) (node (lf 52232775721043) (lf 1144031961552781398) (lf 52232775721043) (lf 52232775721043)) (node (lf 3547567) (lf 122058139484216) (lf 3547567) (lf 3547567))) (node (node (lf 1237015) (lf 1144001175226662940) (lf 1237015) (lf 1237015)) (node (lf 138551150149804) (lf 1135019264605519918) (lf 138551150149804) (lf 138551150149804)) (node (lf 53332690018385) (lf 15235317828) (lf 53332690018385) (lf 53332690018385)) (node (lf 3473723) (lf 7969849220534656024624) (lf 3473723) (lf 3473723))) (node (node (lf 105014032031887) (lf 116554273030172) (lf 105014032031887) (lf 105014032031887)) (node (lf 15503794375) (lf 1144013269855240244) (lf 15503794375) (lf 15503794375)) (node (lf 1941707) (lf 12617613324) (lf 1941707) (lf 1941707)) (lf 3457393))) (node (node (node (lf 303109) (lf 3892690951) (lf 303109) (lf 303109)) (node (lf 11611234467) (lf 954849988864278558) (lf 11611234467) (lf 11611234467)) (node (lf 1071971074081079438) (lf 125351842578490) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 17181769944) (lf 990906277297782806) (lf 17181769944) (lf 17181769944))) (node (node (lf 9961448974183116652550) (lf 1144031962022789206) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 98968060313746) (lf 94565516918828) (lf 98968060313746) (lf 98968060313746)) (node (lf 122609976533143) (lf 126451354222682) (lf 122609976533143) (lf 122609976533143)) (node (lf 3326223) (lf 108864805060676) (lf 3326223) (lf 3326223))) (node (node (lf 5972893719) (lf 3892690972) (lf 5972893719) (lf 5972893719)) (node (lf 69823216705583) (lf 125351037190190) (lf 69823216705583) (lf 69823216705583)) (node (lf 107598678076773038304280612) (lf 140754334023716) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3260743) (lf 999903583498125374) (lf 3260743) (lf 3260743))) (node (node (lf 11476967587) (lf 7516930076) (lf 11476967587) (lf 11476967587)) (node (lf 7047159881) (lf 1144026463994478646) (lf 7047159881) (lf 7047159881)) (node (lf 7584194605) (lf 8191020979543525720078) (lf 7584194605) (lf 7584194605)) (lf 3441021))) (node (node (node (lf 1187975) (lf 139646903238702) (lf 1187975) (lf 1187975)) (node (lf 97318390243469) (lf 9298185920734395400222) (lf 97318390243469) (lf 97318390243469)) (node (lf 6107603027) (lf 1144026463994593356) (lf 6107603027) (lf 6107603027)) (node (lf 141304224653533) (lf 101166076067876) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 11879456909) (lf 139647037456480) (lf 11879456909) (lf 11879456909)) (node (lf 846777897163571348) (lf 98962086723630) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 14564384921) (lf 9371981942711529554020) (lf 14564384921) (lf 14564384921)) (node (lf 3359007) (lf 14765719640) (lf 3359007) (lf 3359007))) (node (node (lf 50029725442059) (lf 1026919677798285340) (lf 50029725442059) (lf 50029725442059)) (node (lf 21475295280) (lf 138546787516462) (lf 21475295280) (lf 21475295280)) (node (lf 1071984270166999238) (lf 138003474792510) (lf 1071984270166999238) (lf 1071984270166999238)) (lf 3359067)) (node (node (lf 125905692598437) (lf 139646433361948) (lf 125905692598437) (lf 125905692598437)) (node (lf 13758980291) (lf 138546787336246) (lf 13758980291) (lf 13758980291)) (node (lf 8523735143) (lf 990900779202691086) (lf 8523735143) (lf 8523735143)) (lf 3087237127))) (node (node (node (lf 1812045835) (lf 112159246352442) (lf 1812045835) (lf 1812045835)) (node (lf 34637904994319) (lf 1135001672419229740) (lf 34637904994319) (lf 34637904994319)) (node (lf 121510599237843) (lf 1144030862041153620) (lf 121510599237843) (lf 121510599237843)) (node (lf 141304358756543) (lf 101166881374256) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 14161240211) (lf 139647037456496) (lf 14161240211) (lf 14161240211)) (node (lf 3825639449) (lf 139646432886830) (lf 3825639449) (lf 3825639449)) (node (lf 1826911) (lf 16845553686) (lf 1826911) (lf 1826911)) (node (lf 3408175) (lf 846773498109362214) (lf 3408175) (lf 3408175))) (node (node (lf 17044242358287) (lf 116553870163996) (lf 17044242358287) (lf 17044242358287)) (node (lf 125908377182403) (lf 9371864822732938641460) (lf 125908377182403) (lf 125908377182403)) (node (lf 15638241449) (lf 124809469722718) (lf 15638241449) (lf 15638241449)) (lf 3457381)) (node (node (lf 1035920284480454790) (lf 963857187447619614) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 130306155323589) (lf 112156226453562) (lf 130306155323589) (lf 130306155323589)) (node (lf 958547) (lf 7231862348601457147924) (lf 958547) (lf 958547)) (lf 138547525812252)))) (node (node (node (node (lf 1138823) (lf 1144001175831429150) (lf 1138823) (lf 1138823)) (node (lf 12416524453) (lf 1144001175226859550) (lf 12416524453) (lf 12416524453)) (node (lf 16040845521) (lf 6443188282) (lf 16040845521) (lf 16040845521)) (node (lf 7852564533) (lf 108861718052886) (lf 7852564533) (lf 7852564533))) (node (node (lf 81000834017453136398098436) (lf 112159246516300) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 97318323159184) (lf 9371864818334892130348) (lf 97318323159184) (lf 97318323159184)) (node (lf 48934106488855) (lf 1035945569556414550) (lf 48934106488855) (lf 48934106488855)) (node (lf 3227913) (lf 13960183888) (lf 3227913) (lf 3227913))) (node (node (lf 84022336846697872777953286) (lf 918828887084204060) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 4228341791) (lf 1026937269984591918) (lf 4228341791) (lf 4228341791)) (node (lf 193520556769360) (lf 1859804) (lf 193520556769360) (lf 193520556769360)) (node (lf 3375425) (lf 1153029268558086192) (lf 3375425) (lf 3375425))) (node (node (lf 122606218043535) (lf 116555749425180) (lf 122606218043535) (lf 122606218043535)) (node (lf 15503909063) (lf 6040272950) (lf 15503909063) (lf 15503909063)) (node (lf 1958091) (lf 114358605185036) (lf 1958091) (lf 1958091)) (lf 3359091))) (node (node (node (lf 1351813) (lf 117656670355502) (lf 1351813) (lf 1351813)) (node (lf 26941055131685) (lf 963857188119035934) (lf 26941055131685) (lf 26941055131685)) (node (lf 1712209) (lf 1135033558256894010) (lf 1712209) (lf 1712209)) (node (lf 1024123) (lf 104463939911706) (lf 1024123) (lf 1024123))) (node (node (lf 10671480971) (lf 7516930055) (lf 10671480971) (lf 10671480971)) (node (lf 11363716797751741530132) (lf 1144008871808598060) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 999917878962077846) (lf 1144052852273938522) (lf 999917878962077846) (lf 999917878962077846)) (node (lf 3277077) (lf 127556503011396) (lf 3277077) (lf 3277077))) (node (node (lf 10268893333) (lf 6040174620) (lf 10268893333) (lf 10268893333)) (node (lf 69823216607263) (lf 139646433181742) (lf 69823216607263) (lf 69823216607263)) (node (lf 1062977070778040516) (lf 140752723427366) (lf 1062977070778040516) (lf 1062977070778040516)) (node (lf 3457357) (lf 17181671612) (lf 3457357) (lf 3457357))) (node (node (lf 12013887651) (lf 126450683084828) (lf 12013887651) (lf 12013887651)) (node (lf 15638012103) (lf 116555749425206) (lf 15638012103) (lf 15638012103)) (node (lf 8389500973) (lf 96766553096206) (lf 8389500973) (lf 8389500973)) (lf 3359103))) (node (node (node (lf 1187973) (lf 1035926879268028468) (lf 1187973) (lf 1187973)) (node (lf 130304007577741) (lf 1144001175227334686) (lf 130304007577741) (lf 130304007577741)) (node (lf 5839151171) (lf 9298194953222417596492) (lf 5839151171) (lf 5839151171)) (node (lf 1153060609606910172) (lf 14765293604) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 1204243) (lf 1144039658604183652) (lf 1204243) (lf 1204243)) (node (lf 34638441930791) (lf 1135006070465789998) (lf 34638441930791) (lf 34638441930791)) (node (lf 52232909905947) (lf 1144040757645934694) (lf 52232909905947) (lf 52232909905947)) (node (lf 3178789) (lf 2097372) (lf 3178789) (lf 3178789))) (node (node (lf 50031738707979) (lf 3892756508) (lf 50031738707979) (lf 50031738707979)) (node (lf 13624713411) (lf 1135006070465806388) (lf 13624713411) (lf 13624713411)) (node (lf 1071983720075411622) (lf 140752723673156) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3490139)) (node (node (lf 8412490009117514285188) (lf 7527046288075924013086) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1679437) (lf 138546787385398) (lf 1679437) (lf 1679437)) (node (lf 1958119) (lf 90169885884436) (lf 1958119) (lf 1958119)) (lf 9060139036))) (node (node (node (lf 2885902347) (lf 9060433978) (lf 2885902347) (lf 2885902347)) (node (lf 91277957943850287122137102) (lf 94561892745260) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 121510330785941) (lf 1135023662652325972) (lf 121510330785941) (lf 121510330785941)) (node (lf 1153061709118423230) (lf 108863462883376) (lf 1153061709118423230) (lf 1153061709118423230))) (node (node (lf 46732801187861) (lf 86864505847836) (lf 46732801187861) (lf 46732801187861)) (node (lf 101716906541208) (lf 6040272942) (lf 101716906541208) (lf 101716906541208)) (node (lf 69825498701911) (lf 1022435872735952918) (lf 69825498701911) (lf 69825498701911)) (node (lf 3309873) (lf 8560118003799113007142) (lf 3309873) (lf 3309873))) (node (node (lf 52228882915343) (lf 125351036928028) (lf 52228882915343) (lf 52228882915343)) (node (lf 7822338331541218279556) (lf 963869282344288308) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 893003) (lf 140753059471464) (lf 893003) (lf 893003)) (lf 3424615)) (node (node (lf 1384489) (lf 86868935163934) (lf 1384489) (lf 1384489)) (node (lf 130306155323533) (lf 112157702848570) (lf 130306155323533) (lf 130306155323533)) (node (lf 974899) (lf 990893083023835156) (lf 974899) (lf 974899)) (lf 86870344450078)))) (node (node (node (node (lf 1335435) (lf 1035922481221517356) (lf 1335435) (lf 1335435)) (node (lf 15637881001) (lf 1035914782559387678) (lf 15637881001) (lf 15637881001)) (node (lf 13624729743) (lf 138546787336250) (lf 13624729743) (lf 13624729743)) (node (lf 8523800631) (lf 122055857782806) (lf 8523800631) (lf 8523800631))) (node (node (lf 112711552868493) (lf 1026937272199315540) (lf 112711552868493) (lf 112711552868493)) (node (lf 1466419) (lf 9371900847131911159852) (lf 1466419) (lf 1466419)) (node (lf 122610110882003) (lf 125351037239386) (lf 122610110882003) (lf 122610110882003)) (node (lf 3178765) (lf 15570796648) (lf 3178765) (lf 3178765))) (node (node (lf 118208171532435) (lf 94564442800156) (lf 118208171532435) (lf 118208171532435)) (node (lf 8523341879) (lf 1144030862041055278) (lf 8523341879) (lf 8523341879)) (node (lf 1876195) (lf 15571116136) (lf 1876195) (lf 1876195)) (node (lf 3547567) (lf 999920075367235632) (lf 3547567) (lf 3547567))) (node (node (lf 999886538786652302) (lf 1026938369496236060) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 5436416071) (lf 7516667958) (lf 5436416071) (lf 5436416071)) (node (lf 2056395) (lf 127552744914956) (lf 2056395) (lf 2056395)) (lf 3539315))) (node (node (node (lf 319495) (lf 9060483118) (lf 319495) (lf 319495)) (node (lf 11068532859376786292748) (lf 86867861782558) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 12396644407632368042000) (lf 1144052852273938490) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 2072827) (lf 122056126218266) (lf 2072827) (lf 2072827))) (node (node (lf 3288473615) (lf 139646903238746) (lf 3288473615) (lf 3288473615)) (node (lf 103915996995749) (lf 1035922479812231212) (lf 103915996995749) (lf 103915996995749)) (node (lf 53332287348809) (lf 126451354222688) (lf 53332287348809) (lf 53332287348809)) (node (lf 3227927) (lf 14765572166) (lf 3227927) (lf 3227927))) (node (node (lf 14563877013) (lf 7516569628) (lf 14563877013) (lf 14563877013)) (node (lf 17047216286) (lf 138546787385390) (lf 17047216286) (lf 17047216286)) (node (lf 1062975421309026468) (lf 1044959919931719728) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3342673) (lf 999920076306759742) (lf 3342673) (lf 3342673))) (node (node (lf 88253503491431971867082756) (lf 1035953265466703900) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 14564335817) (lf 117654187327542) (lf 14564335817) (lf 14564335817)) (node (lf 15906676909) (lf 14765113358) (lf 15906676909) (lf 15906676909)) (lf 3473791))) (node (node (node (lf 1253521) (lf 8925954102) (lf 1253521) (lf 1253521)) (node (lf 130304812884109) (lf 94561892679724) (lf 130304812884109) (lf 130304812884109)) (node (lf 14295916691) (lf 116554675732564) (lf 14295916691) (lf 14295916691)) (node (lf 2089087) (lf 101166210285606) (lf 2089087) (lf 2089087))) (node (node (lf 10134659219) (lf 126451354222599) (lf 10134659219) (lf 10134659219)) (node (lf 93696104730989123407855654) (lf 116553870131246) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 12765696388194831515674) (lf 15234875406) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3162407) (lf 846773497975144484) (lf 3162407) (lf 3162407))) (node (node (lf 10604470410) (lf 6040240156) (lf 10604470410) (lf 10604470410)) (node (lf 1613893) (lf 963869282075623476) (lf 1613893) (lf 1613893)) (node (lf 62129454227529) (lf 1044959921408114758) (lf 62129454227529) (lf 62129454227529)) (lf 3408225)) (node (node (lf 1368103) (lf 8412490003615593103390) (lf 1368103) (lf 1368103)) (node (lf 12249124497688531386380) (lf 1144039658134208566) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 62129454063665) (lf 12617678868) (lf 62129454063665) (lf 62129454063665)) (lf 117656804573212))) (node (node (node (lf 13624254603) (lf 125353251864634) (lf 13624254603) (lf 13624254603)) (node (lf 62125695688749) (lf 1144008871808253996) (lf 62125695688749) (lf 62125695688749)) (node (lf 119311307415701) (lf 1035945568885227606) (lf 119311307415701) (lf 119311307415701)) (node (lf 3162371) (lf 127555160834096) (lf 3162371) (lf 3162371))) (node (node (lf 83418980840616371454885892) (lf 918821190502694940) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 11585104749883086422042) (lf 7516667950) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 52232909938719) (lf 16845586458) (lf 52232909938719) (lf 52232909938719)) (node (lf 3424567) (lf 846777896827027504) (lf 3424567) (lf 3424567))) (node (node (lf 52231030431767) (lf 139646432919580) (lf 52231030431767) (lf 52231030431767)) (node (lf 8412670172896167501956) (lf 98962489688116) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 909355) (lf 81373255860236) (lf 909355) (lf 909355)) (lf 3359083)) (node (node (lf 7046766631) (lf 810734801861902366) (lf 7046766631) (lf 7046766631)) (node (lf 130306960629901) (lf 116554675683386) (lf 130306960629901) (lf 130306960629901)) (node (lf 111830139851395718072385586) (lf 990906277163565076) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 918821194462494750))))) (node (node (node (node (node (lf 286731) (lf 1026907585519583262) (lf 286731) (lf 286731)) (node (lf 7046832169) (lf 963857187447685150) (lf 7046832169) (lf 7046832169)) (node (lf 8707854107422429315212) (lf 1144030862041055290) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1859763) (lf 90170020102166) (lf 1859763) (lf 1859763))) (node (node (lf 13624369291) (lf 8926396474) (lf 13624369291) (lf 13624369291)) (node (lf 3288702993) (lf 94565516656684) (lf 3288702993) (lf 3288702993)) (node (lf 990909030104334484) (lf 1035945568885276758) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 3326211) (lf 114361557975096) (lf 3326211) (lf 3326211))) (node (node (lf 7822230218758660702340) (lf 1035914782559158300) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 16912982196) (lf 112156226453550) (lf 16912982196) (lf 16912982196)) (node (lf 140202699579551) (lf 1859772) (lf 140202699579551) (lf 140202699579551)) (node (lf 3359035) (lf 999902483181191216) (lf 3359035) (lf 3359035))) (node (node (lf 87421577519247) (lf 112157702848540) (lf 87421577519247) (lf 87421577519247)) (node (lf 98531217821732469624815622) (lf 1144013269855109172) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1958125) (lf 90169349013516) (lf 1958125) (lf 1958125)) (lf 3375473))) (node (node (node (lf 7158066364012550996100) (lf 8925921326) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3959808043) (lf 918821191845249054) (lf 3959808043) (lf 3959808043)) (node (lf 16040845455) (lf 138546787385402) (lf 16040845455) (lf 16040845455)) (node (lf 17248886969) (lf 7674674279463350894614) (lf 17248886969) (lf 17248886969))) (node (node (lf 1171471) (lf 1035945570965700694) (lf 1171471) (lf 1171471)) (node (lf 3691405347) (lf 9371909854331165917228) (lf 3691405347) (lf 3691405347)) (node (lf 119311441649815) (lf 125351842578522) (lf 119311441649815) (lf 119311441649815)) (node (lf 3211535) (lf 14765506622) (lf 3211535) (lf 3211535))) (node (node (lf 963857191810515078) (lf 1144008871808172060) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 34638576148511) (lf 117655261069358) (lf 34638576148511) (lf 34638576148511)) (node (lf 64328477483045) (lf 1022418281489170468) (lf 64328477483045) (lf 64328477483045)) (node (lf 3162439) (lf 990899682509619256) (lf 3162439) (lf 3162439))) (node (node (lf 2617548835) (lf 6443188252) (lf 2617548835) (lf 2617548835)) (node (lf 7047028805) (lf 1026932871938015286) (lf 7047028805) (lf 7047028805)) (node (lf 7584194661) (lf 1153025967607234572) (lf 7584194661) (lf 7584194661)) (lf 3375485))) (node (node (node (lf 1630343) (lf 9060614190) (lf 1630343) (lf 1630343)) (node (lf 95119232770189) (lf 86868935573534) (lf 95119232770189) (lf 95119232770189)) (node (lf 114912656949392) (lf 112156629221452) (lf 114912656949392) (lf 114912656949392)) (node (lf 208915598884980) (lf 1153025968546758682) (lf 208915598884980) (lf 208915598884980))) (node (node (lf 9731956877) (lf 7516979207) (lf 9731956877) (lf 9731956877)) (node (lf 101716973625493) (lf 98959939239982) (lf 101716973625493) (lf 101716973625493)) (node (lf 12691792317210304249880) (lf 1144052852273938528) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 3375389) (lf 122059750096976) (lf 3375389) (lf 3375389))) (node (node (lf 50029859676187) (lf 963869282075574300) (lf 50029859676187) (lf 50029859676187)) (node (lf 21475344440) (lf 1144039658134208558) (lf 21475344440) (lf 21475344440)) (node (lf 108203214782563297027211302) (lf 127558584074344) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3227993) (lf 140752253927494) (lf 3227993) (lf 3227993))) (node (node (lf 125905692565667) (lf 1135033558256893980) (lf 125905692565667) (lf 125905692565667)) (node (lf 6107521091) (lf 6443188278) (lf 6107521091) (lf 6107521091)) (node (lf 7584211047) (lf 990888684574605326) (lf 7584211047) (lf 7584211047)) (lf 94567060045852))) (node (node (node (lf 1646761) (lf 138547391594550) (lf 1646761) (lf 1646761)) (node (lf 8707709974640019669132) (lf 1026915279751725100) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 48933972254741) (lf 1035944469373648980) (lf 48933972254741) (lf 48933972254741)) (node (lf 115457101795695841518534718) (lf 122056931524646) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 12013723795) (lf 138546787516423) (lf 12013723795) (lf 12013723795)) (node (lf 3825655849) (lf 126450682740782) (lf 3825655849) (lf 3825655849)) (node (lf 16913244372) (lf 1022425976996937748) (lf 16913244372) (lf 16913244372)) (node (lf 3457325) (lf 8191210142822503530532) (lf 3457325) (lf 3457325))) (node (node (lf 156132597514252) (lf 138546787041308) (lf 156132597514252) (lf 156132597514252)) (node (lf 97926681115943860034904068) (lf 98963563167796) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 15638257865) (lf 140754334384208) (lf 15638257865) (lf 15638257865)) (lf 3375461)) (node (node (lf 88859811120682653817520134) (lf 86865042849822) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 112713566560397) (lf 139646433361974) (lf 112713566560397) (lf 112713566560397)) (node (lf 13577312604388730732592) (lf 122055723565076) (lf 13577312604388730732592) (lf 13577312604388730732592)) (lf 125353386082332)))) (node (node (node (node (lf 1138821) (lf 1134993976442454046) (lf 1138821) (lf 1138821)) (node (lf 12416524455) (lf 1035914782559354910) (lf 12416524455) (lf 12416524455)) (node (lf 14966988999) (lf 1035945568885194810) (lf 14966988999) (lf 14966988999)) (node (lf 8389566549) (lf 12617695254) (lf 8389566549) (lf 8389566549))) (node (node (lf 80999653353768227677749252) (lf 138547525812282) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 91882494582086001678942224) (lf 918828888426643500) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 52232775721031) (lf 8486529212276024311894) (lf 52232775721031) (lf 52232775721031)) (node (lf 3383707) (lf 127555697705016) (lf 3383707) (lf 3383707))) (node (node (lf 47830836387863) (lf 94561087356956) (lf 47830836387863) (lf 47830836387863)) (node (lf 1564735) (lf 963886874261880878) (lf 1564735) (lf 1564735)) (node (lf 1585320401457315920) (lf 15235334214) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3506491) (lf 990896383437815856) (lf 3506491) (lf 3506491))) (node (node (lf 122606218076303) (lf 116554675683356) (lf 122606218076303) (lf 122606218076303)) (node (lf 14430036163) (lf 112155286782006) (lf 14430036163) (lf 14430036163)) (node (lf 1941675) (lf 104463000387596) (lf 1941675) (lf 1941675)) (lf 3482023))) (node (node (node (lf 565253) (lf 9060171822) (lf 565253) (lf 565253)) (node (lf 11611234443) (lf 954849989938020382) (lf 11611234443) (lf 11611234443)) (node (lf 1071978771065159822) (lf 1135032458745249850) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 17181769912) (lf 140752253534230) (lf 17181769912) (lf 17181769912))) (node (node (lf 9961448981879765196806) (lf 9060483162) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 1482805) (lf 1144008871808548908) (lf 1482805) (lf 1482805)) (node (lf 999917878962176198) (lf 1135033558256894042) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 3178773) (lf 114362363281476) (lf 3178773) (lf 3178773))) (node (node (lf 3825410069) (lf 112155286683676) (lf 3825410069) (lf 3825410069)) (node (lf 69823216705567) (lf 126450683035694) (lf 69823216705567) (lf 69823216705567)) (node (lf 107598382910851810972958756) (lf 1022413883576811558) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 3342663) (lf 140750240579646) (lf 3342663) (lf 3342663))) (node (node (lf 12013838499) (lf 138546787336220) (lf 12013838499) (lf 12013838499)) (node (lf 13490512069) (lf 116554273030198) (lf 13490512069) (lf 13490512069)) (node (lf 8389501029) (lf 82472901722126) (lf 8389501029) (lf 8389501029)) (lf 3473789))) (node (node (node (lf 1253511) (lf 98964972421172) (lf 1253511) (lf 1253511)) (node (lf 130304007577765) (lf 1035914783230836766) (lf 130304007577765) (lf 130304007577765)) (node (lf 5704933443) (lf 112157703012428) (lf 5704933443) (lf 5704933443)) (node (lf 141304224653501) (lf 12617809956) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 14026940557) (lf 1035953267681312868) (lf 14026940557) (lf 14026940557)) (node (lf 828761849185206420) (lf 1026919677798285358) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 14564368585) (lf 1135032458745348196) (lf 14564368585) (lf 14564368585)) (node (lf 3408159) (lf 17181638744) (lf 3408159) (lf 3408159))) (node (node (lf 50031738724379) (lf 98963563118620) (lf 50031738724379) (lf 50031738724379)) (node (lf 1597507) (lf 139646433361966) (lf 1597507) (lf 1597507)) (node (lf 1071984270166999206) (lf 140754334236734) (lf 1071984270166999206) (lf 1071984270166999206)) (lf 3391835)) (node (node (lf 125906229469349) (lf 774706000413687838) (lf 125906229469349) (lf 125906229469349)) (node (lf 13758980235) (lf 139646433181750) (lf 13758980235) (lf 13758980235)) (node (lf 7449927727) (lf 140752253468686) (lf 7449927727) (lf 7449927727)) (lf 9060073500))) (node (node (node (lf 2885787659) (lf 116557158711354) (lf 2885787659) (lf 2885787659)) (node (lf 91276186993368266130636814) (lf 1144008871808188460) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 119311307530437) (lf 1026937270790029396) (lf 119311307530437) (lf 119311307530437)) (node (lf 140203773386943) (lf 12617908272) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 7748434236364146507923) (lf 1144052852743716988) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11511025036863824265240) (lf 112155286781998) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 53332690034775) (lf 1022408384944848918) (lf 53332690034775) (lf 53332690034775)) (node (lf 3440943) (lf 990888686185218086) (lf 3440943) (lf 3440943))) (node (node (lf 34636696870935) (lf 117653516009500) (lf 34636696870935) (lf 34636696870935)) (node (lf 117111747322053) (lf 954862083089530932) (lf 117111747322053) (lf 117111747322053)) (node (lf 1049465172316979368) (lf 127558584336488) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3506533)) (node (node (lf 1035920284480454790) (lf 86867458768926) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 114912724033677) (lf 112156629106746) (lf 114912724033677) (lf 114912724033677)) (node (lf 958515) (lf 990882087907393556) (lf 958515) (lf 958515)) (lf 139646903238684)))) (node (node (node (node (lf 1204359) (lf 94566925844524) (lf 1204359) (lf 1204359)) (node (lf 15637749925) (lf 918821190502924318) (lf 15637749925) (lf 15637749925)) (node (lf 14966988943) (lf 125351037190202) (lf 14966988943) (lf 14966988943)) (node (lf 7852433461) (lf 114359276273686) (lf 7852433461) (lf 7852433461))) (node (node (lf 95117487743115) (lf 112159112429644) (lf 95117487743115) (lf 95117487743115)) (node (lf 11879678096) (lf 954857685043019820) (lf 11879678096) (lf 11879678096)) (node (lf 52232641372183) (lf 1135024762163953750) (lf 52232641372183) (lf 52232641372183)) (node (lf 3260681) (lf 14497054808) (lf 3260681) (lf 3260681))) (node (node (lf 84023517438318590189256710) (lf 954857684640038940) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 8523341883) (lf 1035944469373550638) (lf 8523341883) (lf 8523341883)) (node (lf 827491) (lf 2056412) (lf 827491) (lf 827491)) (node (lf 3408193) (lf 990900781484392496) (lf 3408193) (lf 3408193))) (node (node (lf 122608365592727) (lf 1144030862041055260) (lf 122608365592727) (lf 122608365592727)) (node (lf 8486466154191170060422) (lf 6442926134) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1958059) (lf 118756651761676) (lf 1958059) (lf 1958059)) (lf 3391859))) (node (node (node (lf 1613957) (lf 6040174597) (lf 1613957) (lf 1613957)) (node (lf 26941055082509) (lf 963857189192777758) (lf 26941055082509) (lf 26941055082509)) (node (lf 62128917192781) (lf 1144040757645852730) (lf 62128917192781) (lf 62128917192781)) (node (lf 1040507) (lf 114359544709146) (lf 1040507) (lf 1040507))) (node (node (lf 711647915559436422) (lf 9060614234) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 103916265447603) (lf 1026915280557473836) (lf 103916265447603) (lf 103916265447603)) (node (lf 999917328870719638) (lf 125351842578528) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 3293461) (lf 17181474884) (lf 3293461) (lf 3293461))) (node (node (lf 12416393367) (lf 6442827804) (lf 12416393367) (lf 12416393367)) (node (lf 1564830) (lf 125351037239342) (lf 1564830) (lf 1564830)) (node (lf 1062977070778040484) (lf 1022418282294476848) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 3490125) (lf 140752388063326) (lf 3490125) (lf 3490125))) (node (node (lf 8338730055520019054755) (lf 7516979228) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14027399365) (lf 1135023662652096566) (lf 14027399365) (lf 14027399365)) (node (lf 7315497005) (lf 12617629710) (lf 7315497005) (lf 7315497005)) (lf 3383707))) (node (node (node (lf 1253509) (lf 98964972896308) (lf 1253509) (lf 1253509)) (node (lf 103915460010125) (lf 9372080983420424912926) (lf 103915460010125) (lf 103915460010125)) (node (lf 6107586627) (lf 1135019264605814860) (lf 6107586627) (lf 6107586627)) (node (lf 1153060609606910140) (lf 122056797306916) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 1543675923) (lf 1144039658738401380) (lf 1543675923) (lf 1543675923)) (node (lf 34638441930775) (lf 1144013269854748718) (lf 34638441930775) (lf 34638441930775)) (node (lf 12765696389844703002698) (lf 9372081023002843512934) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3195173) (lf 127558247841886) (lf 3195173) (lf 3195173))) (node (node (lf 85232590831888008332066826) (lf 112155286749212) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 14161584323) (lf 1144013269854765108) (lf 14161584323) (lf 14161584323)) (node (lf 1908841) (lf 1022435875957178438) (lf 1908841) (lf 1908841)) (lf 3539291)) (node (node (lf 8412526037914533249156) (lf 7822194193255813709854) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 44535388921869) (lf 139646433230902) (lf 44535388921869) (lf 44535388921869)) (node (lf 2089199) (lf 91269397528596) (lf 2089199) (lf 2089199)) (lf 8925954076))) (node (node (node (lf 9597722763) (lf 6442926085) (lf 9597722763) (lf 9597722763)) (node (lf 91277957943849737030778894) (lf 1026915279751790636) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 117112149942421) (lf 1144030862041284692) (lf 117112149942421) (lf 117112149942421)) (node (lf 1148555359906676926) (lf 114361021104176) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 83417800140907063963435012) (lf 810734797835190300) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 11585104751532957909034) (lf 6442926126) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 53332690001951) (lf 124809334931478) (lf 53332690001951) (lf 53332690001951)) (node (lf 3375413) (lf 120958896881702) (lf 3375413) (lf 3375413))) (node (node (lf 52231030431771) (lf 126450682773532) (lf 52231030431771) (lf 52231030431771)) (node (lf 8412634141899923931268) (lf 963869282746941492) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 892971) (lf 78074720927756) (lf 892971) (lf 892971)) (lf 3457383)) (node (node (lf 2751782949) (lf 1134993975837835294) (lf 2751782949) (lf 2751782949)) (node (lf 130306960629957) (lf 1135019264605519930) (lf 130306960629957) (lf 130306960629957)) (node (lf 811091) (lf 855787293226024980) (lf 811091) (lf 811091)) (lf 86870478667806)))) (node (node (node (node (lf 1597579) (lf 94566926385196) (lf 1597579) (lf 1597579)) (node (lf 8560118009301034123428) (lf 86868935262238) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 14966939791) (lf 139646433181754) (lf 14966939791) (lf 14966939791)) (node (lf 7986798679) (lf 127553416003606) (lf 7986798679) (lf 7986798679))) (node (node (lf 774698310208405636) (lf 116557158940756) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 3691421747) (lf 963864884297777196) (lf 3691421747) (lf 3691421747)) (node (lf 119311441748167) (lf 126450683084890) (lf 119311441748167) (lf 119311441748167)) (node (lf 3195149) (lf 2097340) (lf 3195149) (lf 3195149))) (node (node (lf 711652314142883974) (lf 1026915279751708700) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 4228243487) (lf 117653784674350) (lf 4228243487) (lf 4228243487)) (node (lf 1892579) (lf 2097379) (lf 1892579) (lf 1892579)) (node (lf 3195205) (lf 8560289146082511536176) (lf 3195205) (lf 3195205))) (node (node (lf 999903581552459926) (lf 1035945568885194780) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 5973286983) (lf 138546787074102) (lf 5973286983) (lf 5973286983)) (node (lf 2056363) (lf 17181016076) (lf 2056363) (lf 2056363)) (lf 3252619))) (node (node (node (lf 581639) (lf 125353251864622) (lf 581639) (lf 581639)) (node (lf 97318390292645) (lf 1026907583170691102) (lf 97318390292645) (lf 97318390292645)) (node (lf 12396716465226405969936) (lf 954875277229064268) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 2089211) (lf 127553684439066) (lf 2089211) (lf 2089211))) (node (node (lf 5435957263) (lf 139646433181703) (lf 5435957263) (lf 5435957263)) (node (lf 103915996995733) (lf 9298194935630231552044) (lf 103915996995733) (lf 103915996995733)) (node (lf 53332287348761) (lf 1135033558256894048) (lf 53332287348761) (lf 53332287348761)) (node (lf 3277079) (lf 127556637229126) (lf 3277079) (lf 3277079))) (node (node (lf 14564139161) (lf 138546786975772) (lf 14564139161) (lf 14564139161)) (node (lf 17047216286) (lf 139646433230894) (lf 17047216286) (lf 17047216286)) (node (lf 1892455) (lf 140752723509296) (lf 1892455) (lf 1892455)) (node (lf 3375445) (lf 1153043563148984382) (lf 3375445) (lf 3375445))) (node (node (lf 88255274378863047984037892) (lf 125351842578460) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 15638077641) (lf 1026938369496236086) (lf 15638077641) (lf 15638077641)) (node (lf 16980484301) (lf 122055320911886) (lf 16980484301) (lf 16980484301)) (lf 3506559))) (node (node (node (lf 1384593) (lf 117656670355510) (lf 1384593) (lf 1384593)) (node (lf 6936768500368374268044) (lf 954857684640055340) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14430134467) (lf 116555749474388) (lf 14430134467) (lf 14430134467)) (node (lf 14093884496544902529118) (lf 12617826342) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 10403094675) (lf 1135033558861054054) (lf 10403094675) (lf 10403094675)) (node (lf 93696104730989123407855638) (lf 117653515976750) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 104576584825607806998102042) (lf 16845488142) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3227943) (lf 7010555471708161441828) (lf 3227943) (lf 3227943))) (node (node (lf 10403070090) (lf 6442893340) (lf 10403070090) (lf 10403070090)) (node (lf 55530505183301) (lf 98962086772788) (lf 55530505183301) (lf 55530505183301)) (node (lf 62129454227497) (lf 140752723689542) (lf 62129454227497) (lf 62129454227497)) (lf 3440993)) (node (node (lf 30239724199971) (lf 8486276979910565527582) (lf 30239724199971) (lf 30239724199971)) (node (lf 114912724082885) (lf 126451354222646) (lf 114912724082885) (lf 114912724082885)) (node (lf 13577312605488510992464) (lf 104463537258516) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 9060433948))) (node (node (node (lf 10403045515) (lf 125353386082362) (lf 10403045515) (lf 10403045515)) (node (lf 3288719401) (lf 918828887084318764) (lf 3288719401) (lf 3288719401)) (node (lf 121510330671253) (lf 117655261102166) (lf 121510330671253) (lf 121510330671253)) (node (lf 3195139) (lf 17181311024) (lf 3195139) (lf 3195139))) (node (node (lf 117110136283283) (lf 954849988058529820) (lf 117110136283283) (lf 117110136283283)) (node (lf 94905178124557991190806554) (lf 138546787074094) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 69825364451359) (lf 15235055652) (lf 69825364451359) (lf 69825364451359)) (node (lf 3473719) (lf 7010591507102250238000) (lf 3473719) (lf 3473719))) (node (node (lf 52231030431759) (lf 112156226453532) (lf 52231030431759) (lf 52231030431759)) (node (lf 1630279) (lf 1026919677798596660) (lf 1630279) (lf 1630279)) (node (lf 811083) (lf 6051198665889813790732) (lf 811083) (lf 811083)) (lf 3391851)) (node (node (lf 3288670245) (lf 9371756724247253647390) (lf 3288670245) (lf 3288670245)) (node (lf 8707854109071898132676) (lf 1026937269984591930) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 2056419) (lf 999920073488187412) (lf 2056419) (lf 2056419)) (lf 954849991481524254))))))
set_option maxRecDepth 524288 in
private def p30382 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xbda837c2252061419613d9064a0db1bc43864f899f1217f2375c7b70dd541ae0fb8d32a0c3418402550698096418404a50679f0a1c52832c22304e11d363a687b70eb6143a398c73107b5418e26484ae8edb1e3c3b64d1b8b9a150a34ac79f0d2a012a34bc04b0d2e06f267ec60d0b5e145c16781b90a5a19143b5c76b0f421eb2676c4a3094e068a66fcd1b19fa337c256816d19d91ae63d186b88f2f1eac3cb85fc8d631e9435850618d3e1a4a82fc0d7022d417631f833aa0b704e408f5059998e328c27d8c8aa0af0e5c2194b5585420a945aa46fd8f421bf282ac6150f331e843cc85fc8d4b1e8c352469f8f4a1a7a829c69f0f4a1aea63dc4f118f5414602581bf0d2f1b5c34944c7898e012c34b8748a09f0b1418347478e8e1e7c39d46d98f3e1b6246bc8d511ae01a2826c0cb00d1412e7a98344a09304fc03447558992139a0aec61b09f6114c26c87550eca1c3c3df82fb0afa199a0adc15d0036056a7c0c5d10c363e02823c12b0266126a7c9cf570c1e3e4a822c2fb0e22137a7bbc639054a05447bb84d90e231c4438e8756a08718fc2e98672a08318ec1948f9499ab33543a646658c7213c418b86648e8b1e843a2503f81a201a27c8c63b029e3e4281ec71d0e2140ee37f87778f1e1dda7e3c63b06523f1a3dac7b50e0e198631b86610bea0bda81cc75d0a2140de7c287a6a06318ec1888fc69f1f18ec18a815120620be42c18f8ea06b114c27784d6a06718ec0a884f309b540c618a8f54a05f16b47ec502d8f561d72815c6190b9a197a7f6c7631fd940a62ac85e0a04f0f2c1ff5025877601a2811c69700951c163ac8704a043114c24d468f8d1e1b9280fcfc90cbd40762e4865e8f031e042c246898d121ea27e4c6390f6a1ee434786890f4e1d3c7e485750c91190e31c83c50b66190a80dc37307fd192e31c87630c963fb280cc7150691192e3a6865f0d1e17a432550178f6e1d327f6c63909b613642bd8feca02b18dc33250138c6a16d413d864920230d24807c7a90f561c5a7cac61d0cc51d8e31a87b50f721a3c34487a70e9e3e52345c68b0ec540362e4861d0cbd402e3a6868f20131d6c28950078976126a14bc45b08ba009a149c29700be0a4a802c0a7085d400e2e886370c3a0cc4330500187a60f440134fff8c6e18642e686608a8f14642a34ffd8a3e17541ca85549ff70844105853683db147c29181ec8efb1a3c3be85848eff1614138877f0f561bb27fcc68b0ea93fde3d5874e879f0f3c1e680269feb197c46ec8dd0e9d3fce14485e09fe315642a24fef8eea1eea7f6c5f30cbd3fae2908523004d1cd63c787349fd310d42174fe78bc23f963d487ab0f113f8e7a887869fc316b47e785e10dd61edc3c34fdf878a18dc321c7b90d121d3c3da868f0f4e190c2f684d69fbb17247edc6370cc13f6614485e29faf14742dc85369fab06cc0f94fd39f7e1ed27e8c6ef0eeb1e843ba4fcf844609f41384f599eb216127e6c0cd05313e0631c8227065a053c7c086669f97053c3414fc98c72135c2f686469f8f0a9417b44998896126232fc6370cbd3f1626b83dd0e631d343db87309f87089c14182709f831d347dfc7b70f4d1bc63c786f09f7b1bc43c787bc83d701140f546978f0a1a5a7ddc035041606ac0eb4fb9808a08340f5409f8062094404f40e181c603843054ec38c1212ba75dc49d0c153ae675c8ebb073a3b0a7dbcfb71cda082473e4fb7840a081c7474eb9873e0ea475c4fb5806604ec0344fb38a3e152c2d14fb1835607527d6cfad1d6a0e8c7644ead9d5a0e741cd8eae9d5b3ae41d18eac9f5f343c1ce8d109d7f3ebc75f839b1d693ebe1d083a71d593eb61d583a71d5d3eae2ea83cb0b4539267248e6903ee3962724c1fd040639227d4c0df02053e9e06f813b020512a6254860a9f4b3b6c2ee8eca9f47094414d4fa19cf619b473f4f9f8a3e3e7631f860a9f37095c393c031013d1b5e3d286d68e131e8c39346cf8e121eac3674f998d1e192e3d3864a9f2f18d4383870f0d1e1a2c3d387551f2b136426d85ed1f2715d43254f9185fa3e3e2fd84dc9f1b18f42dc86569f170efc03445738ae6192c3d3868f0e0e1e5417b85810bf915ce2b985770bfa0bdc7c4c7990f421c2a7c3c05d09a510fe21f8cac9f0b1edc3834f838c6e0a9430e82ff1ed219827afcf750a1d33563db875a91bb1a243dc48d9871e009a21fc9c5087e053c61946c784f60d2221fccd5138a3d7c347875b0e2a1b1c21f8c328de718dc384870f0d121a2c3dc87550cbe15ec26d46838c6e0cb47c1443f89e218dc46c88dd062e144c288816502ce0d241a383a90262030c102804b0d2a1a0c379873b087e0a3c7c1c5d1044e19947c0cf6905f510fe061808d087d3dae17283469ebf13c43da8f6b1ebd3dfe25d850e8a6b147429a4f7d8d7a1e7c3544f7b8f821c6e1a4868d8d1a1c6a7bcc3b90c593dde0a882fe9eeb3d443ad4f73822606027b8c6490aee0bda7b7c1d11edb14741b9853c9ed718745ef4f6385f217bc7b14f698f723d9e3d587089ecb0a8417b4f6385f615dc3224f618c6e1d343a7868f0d121e9c3dc86430ae2197a7afc6370cbe3d762e88b489eb7054411384d90bf60bfa39cc6a50f461ce27acc7ab0efd3d5e31c844d09ad3d5631c815105f53d4e38a8f518f6e1ed27a7c5b50c913d3602e80630535) (ReplayFast.packedGroup 6 0x15c432f510f9ea2135c886c57b0cbd43363d3901721993f3e2ab85651f9e2f62885c5570c59442600e82aca20f159488151059ff21362881c54d0aa6161c87dcffb21f607aa880cfd30c8943fe0d781d2a1fb1d0c3d850fb835614da87cc64521ef40dc17c50f588b21202879c7110e9d43c62b3854ca1df08440f550ed836607aa875c0e10576040a874cff709ad439e30790c4a1cb0d8c389804aa1c73b3c76084951c410dc62dd83710a6943862dc8534a06b0d8481a50df80fe02da81cc4bb2071437610c82f4a1b703840814fc58b623f1281ad0351f2143662da8644a19f051c8675039a0721ede7fb86890f6d435e33f86a6a1ab1ae4343501b8b76406a869c5bf0ca943461e2878ca19f417c26c50cd9f461362865c52b219311a43a1876ea18f139432a50c58b661912861c5bb06e614d2860cfc10c8d42fe2d9909f1f82191285ed03705f542ee2df8656a17316fc2708654a16f1efc85ac68b0a25427e2299069878a135a82fd01720af1d6c2885045843615ba81ac4690e4a1d427f0c0e5023d3f7e1e284da9f9f184c7e2c3610a553efe11382fe9f47051c4b2442b8b2a10aa7cac353072d3e4e2eb86709f230f147ab4f83805241a267ec63519f93dde31d90449ee318e47e24f5b86563d6a2b9c6350ae53d9631a8f70810701040414f63802a415a7a7c3c51f21346e1938f7682bb18ec0ae47b78c6a3e4a3d5c27d1fc11e9631a8f628f4716a47ef47a186523e0a3cfc637213d1e7631d8f648f3700ec82f47958a32346a3c7c6371f7d1e3631c90348f0b18d47a74783826e0bd23c0c5cb1f9d1dc631b8f948ed303347d142fb8c760bea295c5170a5503de01580f68a8714642a141bf805a06fa0dec02d03790d96017836486c700bc1b140938052024a047c029011d02460148090812b00a404a41178076045a08ac03b022903ee01580fa815300e405440ad807202b2055c039015502c601c80b0815f00e405741e5807a07920f3c03d03cd078e01e81e286cf00bc1b340fd805603f207cc02b01f10e1601f8384870f00fc1c34383807e0e0a1c4c03f0711198e31b86628a8b14642a247338f561cca3b2c7ab0ed11a663db86988e5b1edc3b846cd8f6e1b32342c7850d091b863c286e08d571e14355472b8f0a1cb2340c79f0d011c863cf87208dbf1e7c36f46bd8f3e1af2359c79f0d651c763cf872a8e031c7438046e98e3a1ba2369c71d0da51b2e38e86ca8e871d943a147378eca1cda368c7650da11b263b286c88ef71e3c3c047418f1e1e3237cc7a10df11c963d087408e271c4c392474b8e261d2a39ec7130e791cbe389872e8eb31d643bd46f58eb21bd2371c7590dc51b6e3ac86da8cff1e9433f471f8f4a1c7a33ec7a30cf91b763d186dc8bfb1e742fe469b8f3617f234cc7950bf916163c1858480971a6c02546938d32012a348c69300951a1e348804a801b1a1c00646858d0a0032340c681001919fe33f800c9fe3171c28c8ff08e9f13fc197815105f217ec31b82fb0b0617d42be86670f721eac3a784de85ef18ec17b42ff8c760bfa17cc63b05f10bf631d82fc8c9318d432446678c6e199a26dc63909b5137e31c84de89af18e426b44d98c72136226ec63909b914b628b852c8a5f145c29745318a2e14c282dc04320b53f560228fd4a167082c0f5409f819a027a7fdc51d1ff53ec61058fb09f4f00cc7d34fa980663ea20f7c04503dd07ce02281f2872f011c1cb46758c7e19d2339c63f0ce519c631f86708cef18fc33b41f1808a07c20eac03503a9196631e8658814700c405140a1806202820dbc523036d0d6e290835a821300cc084410580660412081c0330205155628f85548243010c09041238086048a093c043024d04960218124816f010405b40a580620292083c033020d047e021811e821700cc08545378a3a14da29dc51d0a75154e28f85528aa3147c2a8454f8a3e153a2a6c51f0a99074e01a81d283b700d40ed41d7806a075a0ecc03503b10dde01b837686eb00dc1ba437b806e0dea1bcc03706f10df601b837c8a73147429c453d8a3a14f232dc63d0cb5195e31e86568cab18f432a4c1d8c6a30720f6c04503d942c685985d7216142ce85690b194222ba45f38335215f0cfc75550ad8c7e0cdc339467d8cfa0032041c0b70102020c2d150aba1560a0c1448a6ca1572d3413d8ac086b30e5c29083590c1542a66c28dd102c63812853c60b01de428a852c45f08c2009a851c59b0b3202247f54c1d8c7218ec60e50a1808e12d284fc5cf0c32199a665c5170a32332a84ec4c90c61426e75985291ca9415e00f83d320ad426622c8484a12f0f4c05a8088a12b04e409b8630827f18b4317813f05e9424e1e5842ea123133425a508f9b6235dc0b18daaa11b38ec70d816d1b79422e00a801702b13e6631a8f98a05b14642e7862121151ed6113832d0f691ea681687a8a11707842a247b58ba21c1e31a87b48d1f1a3c38350899fa209c2843c60d0b5e191631a86448dcf1e3c373508582c633ea841c6230ae542067188dd902c636227a9cf53068d41fe11390308c8f18d43234f65844e3d9283ecdeb02c6367a83dc2410b4541e66f58d9f02c639027dfc45309f613623dac6451f7e1ed283bc4fb0cbd36366c681631c653e667cc8706a0eb1ecc3468344a0e7127c3055071853a223431d8227064a)) (q (ReplayFast.packedGroup 6 0x445c487855712761e1414485c71fcd497692c893f0c1a18444948935127a16a449c85ed20d20f1421b87531ff21cd43d883db0f0a0d74898890ea4b713a476a52599256491c4a086790bae3e4c28485030ce613b447a8933061e24d408992590e161d448a5892ca4b317bc2f485ed0dfa1d1416f849b24af0b8c25c8630a4ab419c1a247918e6e1e42929c289068949462e485ab086e177a927c3172497089417b5247a4961ee42f4893d0b92491a925c9351ece3fdc2f684f109ae160c925524d837208e2925c5ef125a0c5c17b5249863a24aa923c65f09e224d27b7c5c31edd49161648488a4870c8c7bd8fdaa4831d943c447a38b9213c43d1865ea47f09a413281c5045e009a91ec5590a5548ee2d48648a4733f8c32f5237886e143a8a9c5bd22a548d630786448ef310fc65e47018ef21c0417050ed8ad243b42aa5233888e032c21941198042006c08c91c2a4630ac40de522f826e48b609180e981d2039c305522b80ee031c05b46ad87061cbc3565223a4461a1a914c0d701f516562c38595080510262aa856e880310242c68400a44f0ff41f485a28e471b6c39152258b7a14da911c6b9022a05ac05b52218052030c3434713804200740af46f5877e111a218c72f0d8510ae21584308dbb174c33b428f8d261bd4147455b86420c4c18c8ba083cb00f401681a70ab6079436e86d50d0e15740df46a386c61c4c351521f853239fa90ec0d1088d486e9058446a32f018c8cb5219822a002c0f1521784320a6290ac5d7212541467c28715068d156e016855b0ab241421b2c55906c91c6e38d8792a427038408251d98b524762908cf6b201e483e2d49156a41b170432d520b87c60fd42d1520988de182a903c0eb240b01e40af52038a660de2900c0eb0c1547fe06b80f8a3fb06bc0eb51fb8582040a8fcc5bb0a6d47de24584d2a3eb037c08251f381b2058c07c51f180f202828f7c6db0d6d079e16c81a703cd47b603580ab012247ae34f86a6a3d303dc8d78116a3cf01ac05651e588f60412330cf511f0a19828f1c7170e2a3d9c7a88660a3c318ec2f8877b0e1a1ef433045f18be217e48efcfdb23bb3da417b48d9a14a470c257811d11b1476e10981d6a3b33f9c32251ada00246b28ebc29f05ca0aca812c0372049475614b8484a3a713d427d8c9ca3a317d417b51cf817a39da8e6c0730155472e05f8db4a39300ac017802d1bd94176064905d0105158e34987590ac5471e229844b18c547163108572a387429425851c18c1212c28dfc22704e53e561d78f94a37b069c0de4c85849a075263dcc9318f632128ddc0c9052146e685b9014a36f04f408551b59fa619228d9c4bb01ea112c23551b181ee46be35886baa35b17542d151ab8ba2199a8d4c16d1b71469e30b82e5053e0ad607a82b4a3230c6c8c851a5853e453a8d1c1131c2146861588d8aa33f080c811519d8c1e43628b2c5b122c9466e15082f8a3330c6c508519780ba0a62261d023098546562e88b3aa32742ec27251918226188c8c344c38e92130a3afc75f0a21463e0ee8274a31b16cc324518b81ca04828c4c57b09ad461e172829f05bd46160ad8e348f4b054418a87a4a307056c7205181844e3d528bfc5c10cad45f625c910aa2f717541ca854ca2f303d44e6517786661dc28bac58305fd45ce2e89014a2e3183c323516f8aee19128b6c15105f945ae2d785b5156d45a60a39167889a13628b2c3610a61458e1e29032a2c3053c8a0515f879644662ea9118a2bb16ec29a515b8afe135a8acc077004d05760a7815ca2af18443225147854a451a64ac6210c4632528aac135023d454e0e88536a2a307841384fef9fde40b28a7c5190c421e623b1c1470ec6198a8a6c5570a9d452e19382a502a20bfc2c19032a293184432350078896401a8a3c29f16cd45162d08264a2870a9417c51419f2e0be289fc139024944f610781f0a277160c26f513988b2120a89bc05d088d3e8e0a282f8942328445e98bcb09e63e8c4b2814702b638f289ac2590b4544ce3588690a2630744897c5bd0a7944b630790c51f823e42895c22505f544a62258468a23b186c25d90cd8cc63dd67ba8510a163183c25d8fcf8c8e1ea42884fa389da42c42858bcb219a2f4c5d48a111f9e2ed422c83c517ce13241918fa309b61d5c7fc86d30f7e0604815810d087e0e542594fcf97ce3e443a98ff90eda1efc815843f072a17547e7854ca19b2f2c50890cd176a44a45f284e1223944a65e98fa317ce3fb43b18ff920561ec421f9117210e2f62893c60d0c8943361e58be717a611347d1832309b21d5c7fc90170da61efc3ad81832056405428980a7087e171421a8395085942c685890cd0cf22f9288eca111796259488dc14702b638ea866ca1121622f2c5e9911b176a19a431f84ed0a062f0c88e90cd1752449686891238b6644867fc87b10c91433622983cb2242433432351218c2218345a98bd90a3a0dcc2dd853d080e0ffc2d181d1019e447e03d8726a23b2f2c2298bd30c8213a41e58965028e13643ab8ff9202e1b2c3d8875b02ce191c3248513011618342d2843508060dcc5ec511b89da40e42818bc29ec311347b05119872a10a27e7c5651f9e16c45ec51178aca430a88ac35706e9444e2e98670a21b19147e9865e9ec3183c3db8f6109ae1ee488651118eba1d6c3448f510c8a) (ReplayFast.packedGroup 6 0x191a9dbc31117614ed67c282f6a76731749d8c14f09b54ebe1808656a75b0c5c0a7927505f54eae38882fca75315c42bb91dea74f2f9461c83251699412610c9048849b084c126829aa74b1e5c37d82dca74704ec90951f986ea47e41bc53a1875203143434723819e02920dfc3a70a52028439383d504660d9c39181be88ef11dc305539f807604b434a539d8a6a07520dfc1fd0a52069c0df539b80ce018414c53998a0a12d29cbc58d085d0d8e10481330d29000e01787210d2a000c1b15395819a4dba39cc73908794e4e2cb85a108654e4606783f323e14d9609e936502094e3e0da82309f17086c7c54087810e02142d15201819e48029c6c2a9004d42ce0d590b2a71716cc1e283daa7130aa41559000a70f032404153859fca178a9c1c2830bc14d8e99580db26c54e062e58272a6ff14642e3877ca6fb16e432d537b8f8240529bcc7b91ece450a9b6d36d07fd4dde821856ea6eb071c0db53738a4214741bc523d8b4e48f29b8cf5f20394dbe03c87268f43089c3d0536d8b861c9c20040f981ae03e28ffc12923fd1b0617786c102294dae9998396a6d301ac9b44f6d8b763db29b4c0bb01214d9e12385a2873b0d441ce5365802e004409e83bd00d14bfe1d980688e93408c3a484c49dfb3c0c16b8efca4030fbc0505061819e4bfa134c16300da030c830935681db03b4900425f84be163c13451d58036005c008802123a94d8e7be81148a9315240f74d5382c6354a9b0c3bb06f14d7e1da8396a6bb074c95381d6a6b70d4c1d78374a6b30ee4269535781860f640484d5380da0242382c50325090e761ce83828d831c1436040f9825203e46a953558b1a10ca9a9c06b017602aa9a8c0e902414d3e1d38690a69b0394091534b80ee031c050534981ba048a409c815102601a29a3c0df23c94d16008801700d14d0e0d782aca683003c00a8068a67f0ae4305518b8316462a98bc0e9262d4cf61aa8376a6771e5c3b98546a67300fc1a890e4a66f0ae40eb53359f2a4cce2ea854ea6630b147d3532f80f601f42d1518b894a462a996c3bd0272129426952038776480a94dc20b25354cae0b691cca60700ac981532986a215041c250df831a437a993c2530525462e09c918aa64b031c3935323881a10642d15321877a111a394c39b06a20e0c1b1871f0e514c7e189879ca63b0c5c1128660a637140c7c9504b8c3a0c74172904b1fb51096180920c883b107421285a281ef036415880f6a63308dc0495317827212940905313834e1b8c36d9312a62b069c01e86910d261b5c3719313837a09ec0f151e5827a47927c3c0611f0d4c4622c84c9090903e68d780f89f1703447c5530f80e602a2986c90d261723ec19688f4a613098413380cd01414c1e03f8feaa59f4b3c4d953058b364c12694c04d05310e661cc92c71a514c1613391db04c94b869708d06a0d717746884d658252354e06b81149aa30ef490e4d299aa2354c1d18d649a47348c8358d28a607408c35a80f8a3b7147429191daa60304d406e8104a5ff0fcc0504d23840607f46914d5187560e9c6a84697834e1a5a97ec47f07f20dea672c02b005e339269ec0c9053134ce00a804d01410b1e16392c89a5f34bc69e81f91a6534be10381fd1a5d4b7e1d992de9ac7344c68c850d1a2134ee6b185dd1a754bee17c81650d921c3a97cc0df02114a9609a92a4a593147429192c8a5ef14a468652f58672066a979c03f007633ca978c6050966103c25852ef816610ba976c2fd25d7160c26e52e98a3a148c10b81d6a19716c41b090caa5cf053c972c4ef08a61362971c51d0a4211e41bc52e1a56a34523acc7590d254b7e28f852109460e5a3e8c7d10fa601a23e7c7cb0f9e01a296ec3eb076e0dda96dc19102b54b6616c8ceaa57b00cc95e52d78276042a96ac3b7019e0fbc22352d38f723d9c17c52d1a57618ca961c31725854b3e4da8559136d4b36822813ea597085413152c9842a075a963c3f3258b033c2234d699a0a33fc1588ce29ab7147428f856e99f3356c6b4849519f14b0e18e8b96a583051c60a52bf843a0bd295ec0df00f23faa95dc51d0a3e4ae603280630add4ade23d91b6a56b194468f52b38eae40f417c52b1829e466a957c31120de4ab68338348a55713ec2788c0a9813302427a8c14a55306cc15652a78b7a14d2952c0dd02054a8e1a98378a54312ac305529f841e07ba94ec0dd026a048a94dc1ab03a54a660668726959f18443068acea52f1554877854ca52b14f410b8534a527170c13341a5808601040d2529186c2498a947c61d1fb54a3624283f909054a2e22c860aa5131d047f95287a1b23f947f950b58b52191485a87b0a50b175c33b41e584060792941ce771d460d0c743528186fe10d4214527f826e049293ec7af0e82177a93dc395095d41de30d9076a4f3138432d4fab8a3e3eaa93bcf51205549d681e87c11fb549ce18e8fdaa4e315642e38ff2a4df13cc288526d9fb615f417b526b851208e2934c0ed08c53fce2d68ff2a4cf44541ba8353095d49963b68752a4c714ac1ed87370edd3de61be83bb1ef1076e10b81daa48f491c49b525f87760dda92ec5c9062e478292cc5650c65491e92389410c7e496449f860f0c1a184449889391252147449e893524be24bc274925d09de24cc26484590906182c930c2bf1d31497e2d48f6f2186))) (q (q (ReplayFast.packedGroup 6 0x52ce27d8f60a96317447ed54af8b9216a488045fd9372421c4d945f18e1617c22c0c5810bfa1e6481e85f18f7649b22c0c5810be109de0538276a95b194471953b9a7721e72049c06b0176024aa55c31729530c4c59f541d8d1a5072a53cb3b044e40c45e954a58a0e19d2a51c70b263d52860a28e40a01f403c1a3549f844e4ee4818549d8bf21e5aa4dc44b210552663889166a92f0f2c201505f829e417a7d0cfa11ce12996144828314c952560cd866d0339463e06b8129231d524e2849284a92319aca47c08725f10e4e1c99296a91b13cc867505fa0be459aa45d427080d15362e9854ca91313cc93781510eba3fdc8b3548785064ffaa42c3b906f9520e21a842aa9031d043b0547f8506172c2f1547d806e00d429e547b86360d2a81ac44d206951e60d582629c8b16d486c827b044639143d75477844609eca0d50838c6a0c441529082a8c70a943079462a83f507c17e5475829e1372a39c1450e8551c6307863508963f422fcc5810bf20bdaa31c44b28c551be0a88145136150262ab9408a8db0c64496546b979e0c6459a546982c63662a33c5590c42150aa32d03721b1518e3118572a8c33e1480b844d029e51227c7cf85202e3e3aa2fc045008e1552370c5a104c5078e0f186e10d7d451e8a3914ea8bb278413d89f494e32b4c13d8a70a8b72ab413d8b30a8b30f141ee478183c21e02a2bc2832839494e86c900f24a546c61a18ea6a31f46c408a46dd8ba61b742a7830f231d14e62dd8538a8ab2bcc8bd8afa9fa314647e8545381c204223c8c79107b5490630985ab24823f122ecc3610c26145c1e285ab0eda1cd43bd8fc50bb20f6aa28c14f289f0c4c11382fa8e870c448a1469b88d21d0c34d5429844e0c4ca14544d804a0dac9f4544b9fee3d9ca24c4dd288f160c17d54458b060bf2a21c37908014bb680b8f8525d9510600d8104a5f303b40af4e458dce08f26face4525f237d2a1fd34b033550f60a78a449e070c4c781514d8b961bc43a08781229a3fca7e8c61f0f3115161388fd10a8950ee378874104e217848a6c1dd22994956113828324aa0bdaa1cc55722a54f4e15493d2a86f174c2a75435a4aa40c29e9c22d27a550ce21794278b1a168413354078a3a16f48989407284d50c61448348a0a341448a1542f806a00c412f5429828a50a4a0e542d828a05444d7542b885e0f0c3bd43d787ae178aa14c7171ece0beaa12c3572849509e8989153284b0eec1ba54238b56169c629542187961012a0fc5f90ef5369679483d91b49507618f8348a83702342db823ca8330c641a4541797ca0a0c575541594a60a0c4fb54139b7a386c0bd8ed0a82304ec8fa43fb87ce0fec2d1540f878a1372a06d32f0141502e35293a0a48349042f0540985c618caa03c3550b45501606680a4a8070d541bd540187720de29ffc5cb0bc14ff62b2854ea7f70d541ba53f9828e38ea39ec04b0e7a10f29fac5370a760ebc1a985bb06e929be9fa8a6f1585041e09e81068727011c1c980268e5b1cb43c353f784360a6a9fac28904f62d3a9f9c0430082068a9f8c0d1053545e68bc8b8c94df0a0c5374ec39d86416c25b53ef8b5a08f29f6c401080a00dc1e753eb8c7211343cb53e98a7a4a540e94f1b9e3637cc2338f12a7cf0c749474f4f864613fc80a4585878a16143bd903d0ea63d3a874d07708a613ec87487b8a7cb01e4051477d8efa1e1a9f1c227054a078437fc2dd04e21bc437f4bb9a7c60c5c1888bb8a7c7301c18e8b90a7c3155c2f053df8b9e0a0c84453dd816610aa090c0dd02414f6e93f8125026a0b329ecc61d1ea23e147ed857d20614f5e2d7860d0a594d8e2e59362a7ab170c20353d3838a06da7f6c4ff028e3fb2844c1e121124eca9e8cc03132a053c62f53cf8b920a2482553cd844e421c81b9030a79719143d38f85062e1874818857d22014ed63d3857d27694f2627f8151202a198c2be857b0be63dda814c28320514f1e2e7855926c54f1600e802102b14f0e2e882831ef640529e0c01d045a4c22374c6e90f6544068808fdaa2af455c81b879ca76715648164fa385423e8a925c2a124954cee28c933aa437033c90d53838a3e182a8d6c51f2359236628288d8a67316a49d9531384024c4a93ac39b26711b0609586c09a530144694511d89ea44721acc04706b13dc61e28f709eb718ec7ad43ad8c3a49d21b1c3ad06c544a63079128a6c716a49c152ab82da4d8a604d2ab1811046602b8118a2ab03748aa45f18af217c281cc4ef207140d630990348f57172c3d553bd854a4ef2947c5c9251d03de09780f6a633030498c5329874e4ca28f6c0bb23d948c61009230849b033412651d581fe475299bc215266d15261088548a37b07dc8de53058b124c128f3c0bb23cd32161098c84a39f02fc8e751cb818a472a8b5c5a922d51e6e094879a8f2b18643ca53bf841a07ba3b4c2190ed14c9603b9324a5470ebc95152e387724b8a93cc5bf24f13ec601a8fb0a4eb0ca493a8fc6a77b089419482f6a76f0a0c9dd5075850641d4907538d85564e329d9d101251d4eb65fe8c5d131e15d42b88577029e4ecc6368317275a0bec2f9870f1ff213729d9cc690b5231ac4c78c5d029e15d42bb93b705f61c3438786f11ff24ecc33c84ed18d215c42bb911318ce2c4c141827103c22ec29ddc31324aa4c7a9dcd03d0f66) (ReplayFast.packedGroup 6 0x10dc39852ad8c3a536a867c61b296543362e49014a13f13f484f4f5b854a453a61bc283062630d6808908698470e4494b47a18c3a1e82607d0171f0a3d6a600c5a924692e6e1c784b6943b13e460c4977a25609ec9564759a97a3da4a2747338f5e1d049b145618eb2158236fcc23181e30dcab38733143a2e6c3998a1d12ee1b7c60087b91fee540a60cc3232199303e60c8c35181e1b7c6008c230976112cab38733219e2872ab2cf9124ca459261ad565186a55a633c931aa19f433c4bb55678e66287461184f31831559636f8c011846183c3998a1d12ee191c3d390172a0730648b4c4f322d1490e2eb8428973745dc5cd4c33885230ae1d983968dbf1b7c60c4bf3882a168a5b2d5030a1d1b7e6198b6517e6308c21b83c50e66287427985130eba3fdc36f84da96cb1ccc50e8977028e308c0ad84f324862d9471d8e3d1c82138461a8e3306123dbc61590870f4e405c7f684d9186e114c3368705181d490e3998a1d12ee051c0ad82af1c6638ec27083069ee31724144924295f7051c71e47338e66308a542c5b7011a3dc2399cc3318322a1457d8733181e43447fc87bf2aaa558c61b4a85950a30cc3998c0f1ea2555461b8afb2ac719e4ab0c5091f25555627a90938c364072542cafb17e6424c38a8a84a7870c849e14a8589c242e433c8c3718662a145b29561217219e461b9555068d55861728b9a950b109454282892aaa0d22849c733181e300425d875b0e66303c28884ef18312bee61a8c2315f630dc3998c0f1832186c27a901f0b9230ca57dcc351866308c3998c0f0b5214247c99285061e19ac57d828324761ebc3d386f10e82405ca3f843717e6424c05393810b061e3460c47338e663062aafc1b505593d862788f60aab70a7c30b87968e671414aad8732aabb139c1ff555b98462e6c32e831d09e20ce475447338e6630daaacd0150f6e1ee2939c61d24e5555618e8b9aa4331a2432447338a0e4a1457d8507186648641418733031a0624aac8bf31f2619ac33c9093186a16a42f187890d125552849c4352125556657d8c332ab2555c61a55598b560a0c61184370bc61e2434492351802220e22c84c909611cce6118afb18660a0c18785070c7e22044418f930cd61ccc5f99557186a16a460c83cb2aaa1ebc3d686f10e821c94a3f8435085e10a405380b503264e041108223150a170c20e851d0c0e18146b18feb185612e426480ef0c1a3004078844d08d555562d49235210e555460083731855555e33c8f928e6730cc2838f9315f60a0c90c85ab086e178c3c487330d1230cc21b85ab18320f141ed835d2aaa19e461a55558f0a421c9078a85185644c45b252199866172c57d46df828e25da34bc32312f907de0fb86968d7b1af436f9218aaa701ac054539584a24e52aa8c24b2535553e1ea935aaa9b03a408f5133877200dc02080c92091119e75b8ecf08ce37aa06cc13101b244caaa5c0cd053555268079086aa8f4f5c3b59086a48b3db41b99244aa8b1d04386554381ae4c0aa32d46520dd55061e2877aaa7f114c841516f9ece1a248b790308e9f0cbc3a7544d8b76513208cc04f0231459630991649f8b184c7e254238b52508a99bc1af266d488e01e9222a62b00b498a54e3854a538c83f553d844e1dfaa9dc435080954e61169292aa6f0cdc33a53f5a1664fd2a9ac1b103e554ce19289f4aa6316e4a3e552f8d1e0bdaa96d03720fd54ae2e385deaa530d742ab90e0a3d3035c8f455279ece549611382f6aa47548c55650f7a1ee191aa91d3af1701548662f84f118d1547e66184f1196154763b58644aa3708b40f5551986a60dda8bacf671fee45d2a8bc6b323fd545605980d2aa2717dc8345511886e16ac2f1550f8b92177a170c03d00760b828bad17509bd54361ae8530aa1718ec2e882270ef55426282927aaa0f07149e054db854a18ec278844d29b554160a28a42aa0712e42405501886e0f6aa7fc339034153f68bd8cd2a7930d7424353af8b824eba3a7c74f1ed24f22a7dd03d0f821c3c7fc845309f6199c2bd84dea26744cc07d54f989e241a2a7bc14f228541062789040a797053ca0749f3872a12da3d0c2a506524f2a127c23f049e168a34dc51706c21a6a34cc5d10f41146e8bd89f2854f146c1538698a9eb4ea488054f3829e2caaa78c14f147953be0738126a9db3e6417b519d854a4672a75c5a90c8937fe07a8dfea9d30e3c1ad54e7808601040cd51038a6a4d6c88154e5844a0eb2a71c1e10e161bf416e515b8f5a1e9c3cc901722b553860748126a9bf19f49d053398b924ce2975c14f25d60bfaa6ec2a5178d536e82094b50f7615e43cc519d844a4674a6cd03705ed50e6a1c902ca9af174446ec78f11ba41daa6ac5c920ed534e043815ea96b18e432f87bb296a1ee2a0fc2250b5a507a8efc32d0ba2089c8ef54d18f321d4426b54cf8bae19ca11dc1b9047553362cb8264a9970a842c054c98f5a1c94235526d9ea23e149364a3589f628d285ed0bd0c8d531e2de81d6a3030cac8c054c5835e182aa61d31d0dc9530615e860aa2a30edc2144135844609ec8a84121826a0482a5fc3950baa4a5aa5ec32129611dfe28c85cf03c21dfa7facff51f2114062808c78a9773fe47c854b994ca2acc13d8b3aa96f07842a354b58f323fdc8ad45818c6e16029e5d3a92795527631d8f672939)) (q (ReplayFast.packedGroup 6 0x1db49eb81b914fa098c04587b10d9205a25abcb4712d2166c2c4851d17ba4b845f48d470aae421c3d7876d27ae06e453e826301161ecc34687b10d9234fc3038cfd16ae0d1c158816894fb14745a38bdd25c22fa46a3855714fa183428f8be32b562f9a6a3c51f168e2f8c28e8bdd1a8e15645f34d47968e57346a38be8ab9b190433d53bf8a3e148c9df55cb89ce3452ae4d51d0c655676675816d19b951be01985230a4201fc06f8026a87b51bca1e890c999b0544279914096a30894a764b47999a4b845a8851d168e16bc3068b01054a43e44a0814f16694fdeace93f6ab8f171c2f055c59a8234c416c8cf0a5b3341466bd2d91a01333628f852303e60ce469881e1199a4b8466b4ccd8a3e148c0f983391a6214740f08ccd279a1b7c0f08b00a7c718842e7832527c556f665d8559198934fe9708d3e9abf357c6874d3f9a7e56f4971867b1ae156f6ade92dd8cf618b26bac51d0a424b726afcd010a82347269acd351ae921d609d88749a93147c291929e9a6b34d42a08d5e9a7f34fc97092c9058619ec6a44d6f84324fc269fcd3f25c219ea6a3cd470ca235baae1c6510cf5355616292d69a5735d46aa85291a5534fe69f851f0a4608640f795bd0a3a35d46aa8d2b1a6a14a46668bdd03c22d1aae0d2f71a3934feade851d1aea35546958d3f0a5233441418b46ab7f2bb41888b00ab7b189c68f55bba6821c9aadcd28d06ed56de66d8d03046e33fa842d08519c556d602c80550521349610082051a4956ce1ae8484ab63098c18455af87de0ddaad6c51f0a42129c1cb551d88fa56a297bd2f719fd42fe27790be88130f04204452baa3a14aa159c2a1056507b610881ecab3b147428f806180c25672ad5c5c7250d56a61dc9372ab4f13bc65552418ab24902ad2c67b0c5d568e28e85230496084c0ea4d3b9a7635ba835cd1d20d6340aad0d28d26954c1e0729306ab3f0f042b7559d80be15ba8bcd17918ed52362738ed4a09b0ef482654839cb6367c11b8e7ea72f0c849aac2831e2149de2c39396a46f0a2473c5189874e4352862c5bd0aca14da7bac27b0512211260ccea70ca23a4a449c4c90c5921d616282f490e7161c9aa45518aa221ea438c87f009a011c0208053088e10aa436d4830bbd154643a8551008e0104438886d10e613c4449887f8bae0f2c219487390e221b42a88047008212e421583cb086a10cc28785d70baa1d6c439889290e31544023804108560f542a9c04d00a6111a2a8c4b910f6154c44788750aa221b427687b70eba143c21b888a8f6f3fdc34490690bda43122a8c4ed008e01041e5888b0b5221fc21684350a1e1d843ae87411fee1a243db864510e217b48c4855090ff13b42eb85d511261b7c7ba902a8aa3222c0238045008210b421a85df0aae430c2a8959b10fd21ce93b86de8aa721d4445887b09da12e491b88732b3a014c02784d310e6306443f888b0b4e21ec0238045217219e431288930aa6555436f87bd0ab21d04a43882ea46f21ec25c85050ff6132491b88709833222c43d84ed09723064a4684c909c221cc43a959d90da10dc3a6c74d21a1523643d804f00a612e426988710a0a21d43fd9237889a52343ec4c198b7221ec276804f008e011402984b90caa189433c855311261b7c30c923709a6141460c87faa46f16e432a86791126011402386250aa61b7c276902b0f7e1a2c43d84b9218648dc436559b8ab21b7a2e9c5d328bd1c6e141871b28fd56668688c1b2aaa307aacbd59709ea13ec6505597991213c463f53c18b7a071c9e055958086011c25b5593863a3ffa86bd0d7015543ee9fe85bd0aca43ea9fac56527e93a8e2868ea2a5ff011c97f43ff86b6103c1ff559187960da4a74469b8c261a6a925c7b921e73d9c18b924a84eb43cc8b3426f84ea15f413753a5853e185c17293a48e031c042a3506d8b9e41b2383c5d10e0d53ee93b87a6a2eb186ca5842ff89f6114ca7d917505fe1ee42be8666ab1f1be42f854e387620e5a2c0c44b0c361602954c62129c5155628f83950baa27cc305855501d24aa213bc277086556361e980b50865511e18b84fb0c36114c0a784df29f6511aa97c5ad2a5e49aaac5c7a70c913e667cc82fcab1340f43d9864885f7089c17d5587819e1bd2a2cd31f2a8a521a8eec5b328b11c1e38395870bde4772ac3cfdb0bd21c1aac2c329251d449e2d89126ab073fe43df8757207a0c5c8e8506d864a41fc0f0906d04e1560610b81d48eff088c13d877ea83b0a0ca0e87b2a9eb0c6c7b55075863241d29dac5fb0be617b418b93a929ea4ed4322557f833e01fc0d1557d806a00cc16752ef888a4bbaabdc289139d55e673c86511cdd4fd62e9854d27ea153a81bd0372a4955de01e81f6aaeb05144c7557382a245b42fd84d8a917170ca4555719daa19b476842358b9e150a0d4c1ff046a06a40de476b8ed63f12ab7c5a107fd55b689485129e2b3c542948ee2a2531ea484350fd86c2439c87e91288ed71dac873433186624ce2887d017221d55ae3b68fc4a5130e3c21449eda5121ef228dc51b13d9559e18e8770a2e70c848b955039fa64052a6dc5af24690cae1e5955c85f70cac17d51d1a02a198c2be91d0a25b421c3d687250f5e1cd42268361225a4e2c2868468a96713cc71e4fc7889612ec2344f898c6e0a947c48fc68e63169c1b083c51f22) (ReplayFast.packedGroup 6 0x51f44684d979bc6365c0b18e38a3ef40cc2c19572a3e705d40b68e1ca3df36fc0b88daea3d3182424351bd8c1212128d4ce350cda38f28acce3523523842899c60f29353ed695984d89f5f139c7b0cde528d238ea6b6c87d2a6222325a8c5b516a135a630990ca9aaf16eca3e48e191d615644704d5586a2012c93a872f08ca47dc1c14d0d875e5462647d23123de03da642c323062a2c02453c63d060d2086238860a8e973d844b846d98c3a255204fc50324f501cea43892c809316c4948400d99d61b6404f882119f6036c3a58cfb0db200c405c806d06ba147429186e319ba567405e80731a0632142b08cff2b824efc006804727ae0ec420792f1033a412496c8a0c801b01b468783511a3a01240178d01034e0034397932890431b6445388211a21229e36c80bf018a337468186e328de355a410d3911a291d2e36c801b20c2345204fcd11017e031466e8d03013e341a371c0310a4614848ac46d999b61b640608d028db31b6405c92168db31b8c2b086d90c651b8e3718cda8db3336c36c86e38186344236cccdb018202ec66e8d03082e104c2b093bf1abe3474687804119d60ef405c806d06ba181428e851f1a3212dc24b8c8f114e4bdc82482131a7e04f482646b78c3a0a9417f4561877e57621bdc3510705078e0f1811486df189468f43638742408a148c0c921bd082e02195ce83ef0a249f741e7980628bc3a78c5e80db347c1b18d0d19ba01b41dd95d90c4e576c6868d1f06c633740f3851d00da0eec28f856f1a0a340c1028d11018a338c097802b0a4214749b0846507760ddc02080370b3216242918211042e340467f8d69007a07dc68992e3080a01dc01380d501f61ad435b902326263ebc16c95ad19d507de01e8d03018a338c01584b9075256e46aa81f683cf148428e806d0e964d82036d5db1a3a082c67f8203005a010401b851f0a4634441d585612a3a344c0f38d032592031403686d9273e33ac06e8feb00ee56dc94f8d012b8e46f2036d46f19f61a8468a851d0a4211fc97e837b19b60f54036931883cf15842908d1103ce030c66d851d25fa34520f3c20b19fe4efc68080c90ac254746898d1d1a220eac101802d008200dc291852103ce336c03b802701aa0374675812d24460b6490b8d0483cf340401e8d1d1a220eac67f8203005a1474290836f0d261b8c1488d051042022c6808d1d0406166428e8589080a11fc95193011abe079c67542918116166c10c8d6d10ea4a4c148436faa3a344c099812d1a0a33ac10c8fb51ada0dbc9804d6d8a3a1484410c74b06f5158668e8d110756338c2b08cdb018620846b6812f026234148998d129adb082c67f93bf1a0200f468e8203005a00dc28e85210d221a7c3588d6d19f6354c8f491f29adb4efc68080c90082148c290807f260e009c67580d524460b6c86f8d0a904334442b08cdb0186338c68e83ab041633fc0168041006e166c2c4851f0a4641acadb8263104235b49838ceb0252345468392e30ca218cc18682af05e207dc0f78d00a3d311941ea837a9adb336c84289229aaf181430380ef272a341a2b0cd6d2695082e68e80410b321624aed91e91a0a08248ff927f19c634fc6ab802b025e101406392c91a2656a41dc8d111a0603148358d1d075600dc28f84c909a23e540348d0f041600fc6af8560a59312e4319527fa3d257228ffd1e925c618ca8f4d2c90586341a6bac2c925d1355628e852304665604adb4cf9a09218ba07cc2d901f11a7609491e886c7355468683631a1e1a7428e8521075e0ddc951851f1f2a029c2c88599085e12b46758cf91adb0fe468a4cf987aa11942cc858919b610149b4847f0d42545c671469d8a3a148468783af06ee0f5495186051aea33e42078cdb1a3247b40bd816b19d656b48aa848286c735546868d6d06c50e26094954286c7147428f85211a220edc6ba8cf926e60ddc66d83d5005201ac05d809123da1a8434e816b0d4a02b41b181ed1a0209ac8228d0286c71acc38e8465007234741d083631a26547467191ff19d60e24682812f04121a521c4cd491a3a0e841bf8d5f0712122c93f4363874200e430284b906c6120c68282c719fe080c9cf915519d535b61bf80a70b22166421a842c9aaf181428e852106f60ddc1dc84829aab3434aeb8d551a2a33e405385910b32147429083f906ee0ebc2164d558a3a148466d90852a3a3454683847f1aaa4d843194cf98a3a14841db95ae99ef35b46ac849719ed14ae30685af0a5533d667c8cf5091e124c6794cf59aae125c67a55d7abae029c68685910b32576c21755d79a1a575caedcd751a29576628e851f2089575e0538d0d0b22166428f842d1f2a14140ad55b98c0a147429083bb2b724d82aeac65109cd574e32884e8a3d74554259474b88fe3452361d1eb011d131608b86c30e961312ae8c3a9098945660209158ab9f03747f55441a8821c9aae6c47b09cd571e15792a4ab570fcc39154e387e64b84274546f808251ba9ebc51f0a42538a6a3c651061134fe30395a3059a476a67ec25105252f8e12b9324813f01dc04f4b47863a2b6253ecb4714fa0c64adf8a7c96af0c6c1888a22968f2bb42ad8a7d9a3e147c5a38be30a3a2f746a3855725c22fa42d790870f5e1d0453e82792b8e2f9a53ecb5701e22d1c4b4859b0b1214745ee92e117d2351c2ab90870f5e)))) (q (q (q (ReplayFast.packedGroup 6 0x4c4158827054a00cc00785af0c1a43e441987ca80ab11248414033802620ac18888268027003c0188037002600cc141853910c644c49e688d080670c4c00782271c7206ec32440138026003c01880371036221c42e913105060c6461a887c8027004c189831910b9004e02b800f00aa004c02c805b10fa18340f588870b964a1c2ab94370065016e02b822304f6003c02d81bb210e23420ddc0310f4e1ecc7c2868d05ee0d1414e82e32af9016e111800f0b6a00c402d92530c8a0b8c3d3957d1f0a0a7417b405b801e16d42f795892a49015e02d831300ad016e13d800f0b6a221c2e585a524321e2202bc00f00ae016ca32886280b700d401b853b0aae17bca92870d0aca1ddc431902d11b5015e01a80370a76155c13d8057001d015600781bb006a00dc426889106260154411827b0e36235429d88eb0aae015e2e585a5250e1e242f7952680ab06ec018805700aa00dc02c805b2262235c38dc00f0376224442693cd10d514e67ba889f103d003e38d800f111a219c02c801303d621240dd88ef0f6a237ca1b85650a711c6e00788490506239229cc8e5001e2124141805500b20a6400788d30b4e14e42ab800f10ce21240dd88ef290e1e243c98f670d1a1c6c171862728f65584407471b801e212401890712af914e6007886700b2004c0f58849037623bca1b88df0ab20784778413f8e66483a019c8810ab221f2018c033037623ac00788ef109a00c490787af0e824d8c2d4947f1196155c0dd88eb001e2134141805500b20a6401a8037086e19ec44c8f150a722352019c0330062003c424813f0fea1c6c90787b30d1a53d4413403380660a0c38d413f8e3600cc007813f0506212209fc5090e36175c01885a90cee0c3c908813e864b0c948ab471b908a1c6c1879493063e202a38dc00f11ca211401980311eea207c95988d10b5e455c44340338062003c019884911ca219c17293b7111904fe413915710b900ce018813f241e1ecc346805500b20a6401980351bb2392c158834c827f00c4422813f2776221a09fc03105ca218a018c8250376216c4278059002607ac2eb88570506003c42c8851186e1ed442993fd10a9004622984dc801f015402c829900623dd4008800f1e1100c60078031006a097c40f800f006200d412f881700220a0c78440118cf21c6a007c71b001e19e43f7400f827e0c04ada8011001e20ac40d87d704f6057c3a847ef8e3620643f7904290332064a98805900b615ba40cc71b113a18bc171881910c6211446d881d86224aa240cc13f06021c6c44e95b5113e206401880352905206640b88190f6a207244fcf750506205a44ec01300b207aca1b486f8caa1704181483188a63ed23f7d561066d1ed6113906c8ea300cc0189080827f1c6c33c953100b2016c09f8751066e4dda3a8d5630e371c6c01a87ef0ea21ed472747ef83761c6c42688232b6a09ecabc475183761d44418885a8ea306ec02a884d0066016447582990506376444882b1276d1c6e0dd88cb109a00cc01b871b114a42e498888bd113222b486887530dce1d4442d93af104651dc3f7475183761c6c45288bd21722264465803700664c4445690d10eae40f4426931f11211c6e0dd88bd037654c446a884d006200dc3a888990b7e0f2c47584030b4e10d42ad871a8ea311340dd88cb2a62235430985b106c20f143a8906910de155c865850d24c521be0dd88cb078a54c446a87510f1a22b4226861322f618b425c88e121951d461b0844d0c261d4c3a8876d0e4a3f148be84689077155cab54585856e04fa198c6390b0906ee0dd85d1064221bc1418331044e20d68f18348866306ec43782830642015402c829910761744198865d006a00dc41a88311ada206c19c885d1dbe3c2c801852913d920d60dd886f0506174441a8850912f194473c486f910e06ec2e8886f10ae4c7c81e87c111661994462486f907606ec2e88831103e5394431485f8b4e0c842e890291fc63ffa41dc83b00aa016414c81bb066223949cb865d0671169601a803728fa14ec2d293e09077197433d48398542477a41ad04b10b920ce0a7883883770cc442481bb1062205c42285c9104e5394415483180aa01641808299285d06ee0dd88448f6b194472a41bb904a0cc44249531107e015401a805905321ed440b81bb05123b8c76e86511dc11ed602a805905320cc442485c9006200d42e08263105608841d688268a7300d401b8538866320d441888330f6a0cc4415882706524ce2419c60f0c1a355c44e4831906a1ed41988831106620ac87387a71ea220ea198c8350f6a217c437885d0c1e0cc242fc7b50b521c1e1968706907756144134835912e1e9c7a8883510be20ea44bd23b0f6920d63da88612aaa00cc01b9311106921862d491b490bf400c4304835906a400c42f47b5908a17448e8889f0f6a00cc01b931124fe22a2383c2270e0d1ed644b91d1113e00d47b688d10c1a38e442287b5110d4746431861d0c1e191c3d38f51297a21127e9d01d1fa653aa197cf851ea213e419791d0a5e317242f052e981ea3792971cf510ded4b66278958329f14b262e48ff2a56700d401b912ea5231e9c3c2527fa44622ca1c4c03b071148c625c85109f1318747c45223878a43a290bc5f3203947fe1e58406a0ab145c82a4f7386363dca805d00b21a138e62d285af0b52) (ReplayFast.packedGroup 6 0x37de7418e510562377a55dd341268a057a55cc06700c6134a1d0c3a10ac52ade5cc81e115f12ac65af829f17292aae26b83c509b225ac0a38a1684173d9c7fb814f276213642c1820a952315d42f684d6923f2ac448f8aaa94cf10dc85b491f923e2aec2788a6727862ada541c4f9219929de7728f21056237da4eec2a903a9247e5418aab123e19e455c916b152219243d3850913b9247e5338a772636247c5554aa385420bda54cd10f0e7d2a4655b8f930cf22ae45488a6715460a0c7d08a9922e21ecc3468705061e0d227d0cab715222a8c5338f930cf22ae48b584c90c923b8418787048f53144c3d4864895232aac5338fa114ed27767c789dc923f0c645519089066e2a4448f5089956e0a4c9aa4fa1956213bc55b829305060c647d0506d8c1612041ae806c9523524c1878a91061241b453b4a9188a62a0c53b814f0b8a015c548907103762ae2838c679217541b654182a51556053c17f9563157541a69bc9584a0c7017417a50558b9e52da5d6cbe7175a10dc5eb504d9376273421b89888edf16ac21b85e68e6f11341e2836122ca5594826876f0a1a1cdc1ed504d86c243248b24ffb9ff607aa3afc7250ebd0f5e2e4822505120c5c98e8d7923c21e1c1eb504b863a187415287e32752562a2c0c61705421602824c065226d40fe10b821d059d40d68988cbaa05316ac21b952a9fb316dc7ec5001854241527aec5cd0b923d727f5c2c303a53f1611693749f170eec1ab83789efb065c8aa4f758432085412f4f4185960aa40f544c5825a131278cc0c31aa53c5618e8f532acd15e62bd857929a11a8e9ab83d90d453c2e27f84d89ddf14743054ee39bda13c48824ee18f661a343d7874111030a0c9b1940906891af66f684f12975078e2f485f3110102a632486470ae217a480f4007904245f481a400583f21af435480a9000a001c0f14edd827a11f49ac4ec38672067a71cc32d2355199e30e8ded1ff213c431b844d09ae15ec2bf86672ab61ee26f7c5650c5d37b63df8d7e9b47053c8954d7f89e2433480a87710ba22ba26bec5fb05f10ad639f86f70c2e03d415a925708d535e611285c90512530c9f74d6d829e42f26adc2270b960a0c2d4943b0e1a1ebca928d578bde53aa67cc14f191f52b471d48eb862623aa61ad44f207a06ec3d985ed0c8d2d5e7be935293db0d24833879c92ef143ca4085de91df43440a793aa91d716a414190110c91239618d834891c309f49ff48df8c72550246dc3cd06b5040e081802103a500b6014802d005e00ac6f78d7f07f237b246cc5a9236a555246bc3171fb61ee47b386890c8e17bc7b248d586264952469d31d0dca2022083c0e1020d23462998e5a841717ec17e400f801e082a465c00f2099231600792fe9183003c9c448bd801e4e32459c00f209122be0078f8a915b003c91f48a9801e46b2452c00f11b1228600791c2913f003c852489d801e429a44dc00f214522660079000879f003c1e74297801e0a5a44ac00f1fd5009e007802680d3003c03448919b463c641ec8f12911b0e6c6aa48878c0a4f240364881a18213623cbc5170c2a0a7c3cb487daa0653aa435c00f077a40fa433cdc102f2388208ac12b0229218e309912c90bb04f490942ff8c360bfa42dc6091d852166016957690af0c4c4bb483d8b4e20f23ebc6010fad21561df8d5a90a718441594851863a2d5a427c3cb25dd0ad630b82b486f70e6c1bd484d88be53a2424c45f2b21211e05d9552908b18eca0f484383fe4c52420c63922b520fe2e39088907b171c81442b585420ad2415c6170569205630893b8901316b493545d98c721762402d1b11cf11ffe18c93de8fc70c749ec479f805e49d22e2c31129ed00c6164955080030f6400186a10122000400480308a83185c8d943938cf63b6219ac041008e10ac2858541066a20ac3fe880d086e3b1219ac541102a201444a88c90082011c21584ed001e22bc00b8015003220f419a88c10baa0e4a19ac3350b560f1428c879f0f7a542c43d45419046011c02083cb085a17542e28815085613b43f18541116e2034423877911420cd43cf87b91fee45a43f545418a821ef4815901510120cd44214541809a011c02280510e8220ac40187f710121ffc226902b0f723fdc26b857505320a0ca438f170a823bba3f1c805115e20f4460889b066a11343cf87b91fee13640a387e290471164411483388b213242414815902a20ae020804321164232413c5870b1a10b2412c3611e81208e0238043099212ca410cf9124ca3f1240fc24504b2109a0d3c1a7191d109e213841f0b45206e2139386903304f4410921281571aac39580ab00120e0a40bc5a70b522f6a407c02901761a1a405c45920c51fd627c90b721991fbe01580291af91f5e09e847124251f2e03f8f628f2716b4111827d0471007e00f802302bd1d4675583431d211cce05e80c11af11c6e2e1822f0136098a2d2ca4b14160ca450c453b826e553229cc02d233d075e096811683771c3c81e8ff90f66137407bc5750c9102be12f8265035a075a02dc00f00d2412410d862e80b3003c0688f8b19f1015ea7b8711281d00de05f80ae806b058c07b403385ae3592018c02f07b20e8c87240138b0e165c133400f806200d401b80131056209c007883f0a7644c429c8817108a41bc2b2870d10821d042e385a4801f)) (q (ReplayFast.packedGroup 6 0x1efc34587b91fee1ef43a08155057a06e4039937d0f22138416e85c90c06181c304933f123a245c48d844d09e2135c2ba87e50bc2155c91886328fcb0a0c48747918b921e4448a891d086e4b041e2891a8f2306e416e476582aa1a3c0dc80732b0a077e2e48911044a234a0aac68f25fa05544af81df0f7235fc4ae41df82aa25940e889610b4e06e4347876503be17a430c861b0a5a258c4ad854f8aae45ea0efc76503a205544b089650d1e4bf47ee87bd0e82153a0aad2fd03721a3c0e8842505820a7430e8155136e26fc28b87db0f72077c4c384e1132a1e444d647db8c3a52c449e41df8b623fdc3b29165132a26b486894f9134217b4a86931082ab1a3c30e92fd00e6074421295850f7a1ee43b687410a9e26cc0aa89830b5610dca3f893882ab1f9414e861d2b0a1eec37e82e10f723d9c7fb87bd0e821bc42e484e1132226a422684f122963b8c26b815502a6160c2ba83c712720a0ca3f8fc32702077c21d90d68a9f10942a784e10b4e06e43ed9089290e24c23edc29d0aae15643ed8809a1664cca3edc517132626ac3c8c61327d5153e0dc81cb0b82180c15482ab0f221f6c40485570ab2261445485d52a36153a404c5a70a5a521c92347918b4e1a3c2e492fd0372109430186070c124cfc16084e50f22269c1e290e913361324988863306ba155c2974791a4a210dc2ab86330972132486484f50dbb13c44cc468f8d1e25a436e877d8cf24eba36ec68f12ca06e403992fd053a2444112952e8d1f180c3038609267e0af40dc80730d1e1b7433c8f8d1f411b764e682dd124d1a3e34793af0cf241344c489cd03a2270c2d3851700e626c41e289410af318ec11385788d1f4ebc33c89cd0b820aac3f882a9079e07444e182bd00e6181c3018941044e1ffc4e485d51f564a5c1278247072222b22bcc5cb0efa51fa16ec22520de1a3c40441278af252d2039c12712f6255497e86090c0e0a7430189730f2219e44be89790c3a1b743dd86fd215e01cc2ab863305c64cfc16e8fd703ba25d42ac93330dbd01ce97e89550dba1ee47fb87bd0e82049c4bd92c924a2244c4b5830124f225c44b684f1089a135c2ba8072a15f4bf44aa8973024e25ec3c8867912fa1b743df868b097225c427885108f2325548578791234618c23c8c971024e25ec95590b912d60f149d789130b6e25cc8578955057625e414491a3086e1824242910b06ba1e443b752aba15e049c4bd8955234618c415b8658a3473e4c30386030a124c6c47d9317234542be4b8812712f64ebc489897312aa4bf44be90af0dba13c46f6816b0f7a3fe497f930712da113426b85830aea15ec2bf892d04f64aaa983c12712f642e44b590d10a0a25ba97fd2fd12fa13c419c8f3ea5030da40134127a5fa2554093897d0dba1ee434487bd0e821e14843891312ea454c2ab897926c624b236ec61d296224b2093c95505561b74ab0931b11f6049c8d1c96f200b044c71046dd92f2175c4aa92fd0dba244c3c287af0de224b48a687810dbd1b762eb87d91182180c36e860d0c1e25d44b6913125660db411788bc8dbb468c33687d91182255449682830b9616a42eb91d929d6155c3d791530de21ddc3a08975250251fc36f8435200a1b728d1c5d705564bf433b89550a12140c47d8127234625ba97ed2f728da255297bc311062624aa977c3b7088d44ee89d92ed862a0c4447c513b91f60c6c4aa4f5582a2405c7c2913b1ea91e5e27895670c3a1e5c3dc52c18b561d0439a83db2a52177a27ec45309fa1362959c51d0b7a168a940c5c70c4215642ef92810a854aae37386f111be08f611e9003a3da09ca7f7c6511c813d667f79002919718e421b83c50bc61e247fb95131eb11c7602088ca870b0d4438e872106ca0e12954c1b50c154a1e02393fd1f2a11642648eef036a229293fc1ad03a5131606d83a9098949d609881331bb549ae2cc85910859499623a84e69f170904129841c8a6714cc99b860b08b23e2a054d10f0f4e02a2931d583288d27b618989eca4af42cc1088f40a4ab188c4b442ff829e0bfa929c14f05fa1c443c7523f836607ba908c5890ca9478e0a78a1ea3c350f451150a78cba2a7c8538aa8a3a3266c27d89a6954f2c8427d8b2a950b10dc5424a9f954e13c427a8a9e954f2abc2778aa691df273465988ef1931470eac68026a367187430c861b178146b630e8910a357304c2778c1ea33f058c6ef517d819201a28b6c2d7255542de07690b6a2b728cc48194f1143128ce51992c112e528ce0a28151134d140651985011496323427e8ca4a2af4a948a8c505110521161e585d5085908c60da823100360ab22edc7530eae1cd4373903d07ba506c2ed8844a26f13cc0a8949922d944b6022821100d144ae2e694e517950ad6150844d029e4bb415a437d9a1a45441be51098f7a4332865c61325592a162298a84a1933d7c86641af835e0762558c2a1156142f6076860b216f44240af4659a3261962853c4fb154142960238432a1474c44686880a96ef2ddc27884f516e92dde5be84fb16ed28d65c38b8309de2dea280ca350a0228f251ac4ff14694226309852c9f430aa4ac0862e9503274c5408147122528ee2e49222946728cc27c84f709e6320a519ca33148a13bc51d4a3389ea13c45194f21a58652a46144ee5829e2372418c14f09de20c2728c4c909c9) (ReplayFast.packedGroup 6 0x90c12a85a29dfb3b4c77e8e94a26b16242cd8264a21704f407091fb1031439603c80df02bd41069b680a09f6f39bc2ee8e949f0716348a24e3f8b0e53326f4c63f291d36766f48d9d02c638fa6cacd951bc138de12291349b2b38dc0b18d949e5304e48244f23827a436a1fdc24907f60242781c5c308093bf62ee8e789097212c9414efb9cf60d0c7544ef390a2280418b8a149dd70a0c56a8ac7158a2b2c567908294b30a241418a589c4b3bf4712425b84b64d9a0e3c4cf254e48940e381cd24124d1415646e18b1a1b824f6c28313d93b26013829706b53ad61418f029d5f52042f145398a723772747c2b11e513a1e18f8e709c4f389c6f04e85825e4c0a73ec6a126d138ae2d4927d241d389e74382b11ca5370e01f803d0072370a711c24b05253606015802f005236026edd35d23fa476a4c2c9851ba204ac6ed4e1f83ea07c40fc4e17a5fe03140608d949c274aac6f292ef1d923a1c104914a800311947d68e131c3e17747578d951c2e03040004e1f9f6e4bfc9448e6c9c273eb473e8eb51b3a387c88580009c170ef48f74e09ab8256dc48f42db85b63c8c71582d91df50b6e16d8e2705aa388a16dc2d705b63bca6ddc2d705b639726d5c5092455364e9188dba9b23163cab74d8b81de22526c3ce931b0b05bc7194d779c16177470f484b9cf2177476947c5a5364a9c7dd46a58d4a08da390c2832af51a967d68fb71dd6452a1c4c5d7085e10ac1e8839686cf4dac2154179a2b21f146d881791c0908de8d08de0835f0b5470440098012212a048c35d00da095c12e82490a6e4cf42d1408f83fe08147264009818a4592001c40121860f542328d770c7e000c7428d051b163a3c8208ddb08e2182c0048e4d035e47f42e1805f23dd00261d385290e4208da001d0c307aa11946bb808f00060e9c769400388ca386c017803b02561e7c87280030d220d3c00486a10e3e02441b38d9d1b2614a49b58fbb1b0d023e1ea8e131d6a023c2ae83cb080e170c89b408f825600ec6c882891f0500067db8465071200040958ddb08f63a2a000c465071200ec00086a52642032c0478dab08f636f2352cde108f63b12047c06b00521a5435286a104fa023a6bbc0b9018a02f40608d771b2236146ca932107aa105c2098d9b2396364a944cd891ce6382c7d693571ced479e05c844725fd476e291860aa34337642ee8de89dd710d477585dd2511203e73685dd1d1d1a9640786a523cd452e7d6914a8407080c7264e598402082472c4e4fa3b6084ca62935c9b5f00ec6d74dd7808a08340344dd5a342361a29cce810562393a0fdd3131ba2376c6f48dd51bae07ec09583ab0a721c0c98a5313817e36aa977c4352556386c76993131d151c8639086a0876f19ec2eb92ef00be0edc28481eb266a48ca433c8671d55232e46584b28e431c841b34daf807236ba4c1cfad03f6260c34846a387461a8a4c2c12f025238324c1c98513054d5e0958000a2fb01048be535581724aac0208068a68301140345329a92619ea98cc6730a154c5616c82eea6270eac1048388a60f0bc431952ff9b12030c73b52c99b6a02ec6c452aba556030c05f8d76a557365405d8dba8387070c1675297852e121c077928082db39046e0816d1c414a2673b8e7d1c160eac1c452319c2e05ec76351ffa642231443f51cfa682524c0b051cb892e1ca26e2c041018e01a2425d1cf239637122f3c84b10d21a6447845e58bce15c42f251f385120a0c53151efa3fe111a8d1c5d72ac242b28b2c0bd1b75452e1c48e16a26f0a2448f43af808e0ebc0345089808a4222885c0c51d9108de11b8094a1af02f40608d768d871b0c9a950af836e0a5a6bdc0391af61aa43528695101e00bc6c04d7ba39a4d4c6bd5089917a009c0d582d09c3304c40948e18a09318fc9164363807e0d8a820ce851c1a0e9c1c44fa181964bba785c8870cf618cc26888330c7e4d42780c13902453bd696392d5077a1212778c63309a213240914eeb9bd20e2470f4dcb89ea13bc4d84b779b96348251acb7714691a1e01d802b07121a1c23286b909a6122c3cd4e69805e43926e5c63f0c7a19ea134c3a304d136ce31f850a9b1b16242cc84029aab18947eb49ab857e20624c9c19322a92646160860a83f700f401c8db283f307ec4c8820703f23bd24c8c1fb1dd607f478041fb83f608241028ef0930b07f41048e5c930739a40fd8e8e91a70fc482448cb831612ba456c44d1dc51f963dc81471fee3c2a3edcd8d1bb91f168ac817302de36ba002c26b00091e463c891f323dd1e466d88e0502f638f21ecc3d91b951d962e0829a8d1f0e8c000452f8b56089c2e582831195077e2eb8503251105560398155275e259433c89cd0c3a0a748ef893c82ab26dc0ef815500e625944918909135a41bc81e87c1208255844e641df82aa01cc14e8965124641bc112870f1ff2077c4ca91371359077e85c898722c626b20aac07325fa19e44b2892303be2732088c07325fa1a3c0aa811112ca248c0efd06f207a1f043ed411182aa1a3c0dc807303be1d943dd87450dfa1ef43a087770eda1a3c2e481550c06181c304933f037201cc97e82a9053a187417087912b023ec40ea863300ce018c0fa84b905ba1f1448f891d0b4e4ccc49085590a86543c928852d0a5e4224394843b087217b46aa84f50222126a3c8c7650d1e))) (q (q (ReplayFast.packedGroup 6 0x1ac436b800b03f6378206ac3fb000211e4236847b08ca18fc1ac83d50b860ffc3128629099e1344237867708fa148429186070b3201b41cb82cf0806072c38e91ff009a02e406a934d03d6261469783ee81ab148c1c4889b01aa07bc6978dc3076d11f631f846f0b864124a60860b291e1b84154840303e60cdc10f80d78e3a5252005c0fb0016035c0de8e0688df161c2cb85912982098a16dc985046e3eb401982db1cee394c71388431cc500ce4c2880f1aee00ec06b90230d6a1afc07d80331bed0fee26786690002194423c847b08ca18fc28484e907aa0f2c2e18403081e1114237824b048234a445986250b4613440368dd71a4644fc1fd446f8002194427483cb08da11e42e18403081e0d6c22284170a1219a4336847b07fe3dbc314815b09a211bc3038389059e072c03487cf0aa21f9c3ea87e9044e1ffa237c63f262e1fe41b643ff8002194418343fb930a00341f7c79f1a1d0ede75f8d051d0a338a1c4d08519b50db63058e3706cf1c6c45e4359aba6000212cc819057e3c8a122c2831dd62b342298aca841b086c8be409190120c1a000c0010122175c31f84cf09a219dc106847d2692091404d83cb23b634542e183cb08fa134486d881901c20aa4a698337033a01042098ec8848b175c31f92c52696071c21789ab221616342d083d32611083604885d709a21894000863f110e083404d83cb0b8602742d18249048608b4122846f052e476c028804123fd091624383ef1df9083604885d7099e189400092c5269610bc1e980a1019a3bf400084cf258a175c048934b085e0f4c05080cd0c4a0e2429f858d110e3ca433c86290c7e095c1fd8807291e47a4167819d1cf23b4c2ee8d93282a0a0c567851b13d627c485f89ee8003000423e82670122133c314813d0c7e08340e3910b1e4626ac7a0825e838f148428f8599072e071a106c13d0c4a18fc10689ab1d310836290859926d6071a0d5c92f086e24da000c8870122175c31f84d10cf219dc82480010796170c20385a306d2482411781ab1d31080e4a1894d125225149e6895081f337747078e8101f2397a0d5c5d70c7e0c1c45e83370082011c1ff400189a218a42678625110e02442eb863f000206ac1018d51048a34348f482cd06b24ccc1068fbb22fa50ca122d2430856509c109917c840718fc12f8f83038e34348f482cd06b23eec99941c78bae34720d5c4d1099e18942de92a7244a4f040e6836d035635448be8ffb06cd06ae2de85d70cee3e0c1328337045e175c3129225039a4a9c8a9867909a218fc0f583b7038e4a1c9ee40018c52134444380910bae19dc8248679099e1894232863f0a5e201c0008d510496094c120905d291e168c955933d1c261e446ce82451cb2080a000c4cf0c4a19e440386290c7e00040238d0d23d2121c1ac845d266606ac8d042459b0226146d7908f21523acc1d38d7b20461a5406b86b50d5203ec9a98dd48357096412281ab1151000604884cf110e189433c85d709a241243148a0f00021b8468ed2332485000644388070bae18fc12c82451c6e523c991933d22960002507c6250a9a02442eb8679099e10ac2198f6326421b840268807267a121c14b81c5060d04fe485890711ee24142ac813e900f454c183452f89a2221c2eb90490cf218a426786250c7e0c1c8a9880707fe14bc0208d510496490c404c8c1059d201e68691e906b22024167452f8bae18fc1ff8041016601a499081cb0dc2490a1ffc433033a1634a4741e59c363a9c0b78e3a837f23f447a8901120614bc47d40918a1219b42eb84650c7e1894267862909a219e491881e50122026c1e585c3013a283c238847d02420ffc8ed8417081e15344038d87049a090c6eb921b00da347467f81bf1a01361e6c382610b36436c40c815b0ff222f26c3cd072215201e26884cf0c7e094412b89ab0a4607cc183821f01fe01a48e787f98aa205e43fc880710224f343fb4a0f8b860f2c04d88871e1648ac2d1815b0492090c1168179109648048f492970aa23ad43fb409183ca19e42688629099e189433685d70c7e4b14699934b0122095486d8819118244dc4254255a5be49aa048c5d70c7e0244507824d04a9283e96290ae8123024412b8e4c83cb397423e81e504cf0f2c9ea41e5a2b2142472e812103ca48c42688629099e1894336863f1aa248fc13390db1e82056c9998a0f1b0e386a507ced3141e386c6dd8ea6a47f442c10992df22fa49aa8acce5d09a245628e5c8fd086e240a72ec63f0bae133c31486792462079474c88870496094c12085a307964cf4726d1e92341079674c867909a218a431285090cda175c31f8e4d110e3c2c0f283cb0b863c0c2038e371bd20c1c20b920906d21c6c0bc88bd1cf20a0c3fb4e4d935616242cd9165060d079633c86290c4a142433685d70c7e221c78591cb2642102c207805f017215340f88e37130a08cc7538ed31cf20a0c1a18e4d03ca39728e5c6290cda472a918c6250cf2454c8fdc3071d31476e04d809d26d9472e312884aa37f1afc01951a1859e0c1a8b2c2c904c5456631f8d15135542be73c90af1da5452e73c8d9d215f17747624a0f941e15645064f41841a3d021f3c20d247d095644380cd048609549978dd71a52168c98483e723d242bc24342678b12166c1335145844e46fc3768f6705ed26ae4d590daa26f) (ReplayFast.packedGroup 6 0xe001807b0bae0cdc33b407b8006056c03d41f9880613a203dc66d0006175c000863f00f619e47c384e7157218a414d81f9082e4cb41de844702f20b6c91b88f285b739e475382db07ea14bc39342db930a3a2c39990a9211e45b471d41f980f607ae0008f8715720a6c33c86290c4a139c336884a80f7000c000807b086a103c20b83bd072e4b1c23c866d09da18fc25c86250cf20c242a684e90fb645740f581791a0e4c5a0f5c90b1206241c48285a90b8e15644bb41c78796406a03dc003000218fc33686290cf2189418484650bae1004236847909d2430c03d93171b1a48ac12a407b80f60a4c0bc922b0fb6385c352407b852618fc0e387db1a0e489c305807b036a1c9c02f80b903d607540fc91c905b5100633c862506120a4c77e41c791e623e41448e248007100433c8397038e175c28480030c7e4ca40c684e907e221fc9eb948e838f000c0e383cb0dc1071e00186790a12146c26781c68dc314242eb842f031a19da28dc5090bae18fc994818d01da10bc2c694d28007000c0008509264a1b84067851a8dc34c942eb842f242a0f4c05146d7877a134a358cd3b10b916862ac89208007000c200c67909ce0e5a1adc625215d08c61e585bf0809000e28485d7000218fcaab83090b42000c236847b09d20f2c1f88401033a010405a82450c164e3c2d140038b42134426785090bae18fc0018edd08e24d240ce80410826103405a923306b611f440c88bd21b5000e2d080010a12555c2eb8309052618a426884cf0c4a18fc3ed888720920674209840d0e3a02d491981f5046247a416680031cdd08c6020836924120fb445e82312645168628483ff8002555c312830907fd146e9b787270036146a1aac12b06a914be99783091a0d146e780819c892f056c3ed44879d023a4c1a18e6e88fb16242cc840687330e6416644019a0e3ca21ffc29307f73edc74e43e7879e4a0476443b98c0e42da1dbc2cd05563bc21ccc9dd05a50e5e00083598cf20c2474c42458c0e18146c541b3917a0b32005c1b325650006005800104890d5616c8004848b19e4101c4e71d31002e000800b04064b84ad485991f0e18a41ac8355027a041400d824486b34c841f98d1486ab095c97086072341091627390408487147c68c8d051a1e33ac6808d5f092e0b645e042038016000497095a90b321624101823789d63452101c4e7080d07ee09e91f483670ee49fd413f807e00ec70a400b801604fc12e85d71bd105861dc835723f104fe0b0863f0002002c7c386790c4a06cc2e185d7250a0f2c86f8e3710fe4894951813e83df169c65c41b380023e1c99081b282c319a431f800b01da07bc2e180870a1205820f7c0011f0e18a433c862526422ae414c866d03dd002e2eb80011f0e002c124863f04ba168c0fd932f0c4a094410183e9215d080e0008f87014107ee1f193208017175c00541ef89d6212a005c0010cf23e1c00581ef2642139c13341ef8002002c33c81ef09ce10020f7c0010367189455c86791f0e0a6427590ae827f139c07cce0b080100ce129907a8017000455c86790c52189431f8edd0772002c019922523f24a8c012854d03de139c11980d79bca39546cc8e8b1c76399406ac163034d00ce31f83cb1c6d002e1dc948506ea48941aa8e36800303546838001001618fc23c86250cf24a9c06a84e90c5211ec019866b244e091c12182d30a7209147374033a50a19e42688629099e1894005800108f211ec232863f0cda19a4019918b00f2261427483d50b860274a47806d25be33941cc92f3001a056c0af816b268a07d43cf90231a96339c6a191bf19e500ce06a8d070002002c1ac809d07d2035433686690c4a11e4268862908f611b477a84650c7e489c12382431b56035c9a8842d118a07d40bc91c9046e3eb474a80090065035e31486250c7e52540748ef081ab000423d800b08da3bd4312824904a218fc0fd80d50cd641ac91340d58002002c236847b1dea1894942824904a218fc334906b244e574a005c00108da002c7cf8625286e06cc7dc80d500161894a1b90b304bd0356000846d00163e7c31294370a9a19e42e9863f09d2170c1e58fb3045e0c1c1c888bc80170354000800b08f618fc31480d701f20b4c69f8359250a19ac1e5824e81f3035c33c8629000211e431292a7001611ec236863f260a393c00983590b86523c10140d78cf2134431480d5000211e431292a7001611b423d863f226a3e0c12f8e3f0cee3ca41ac85c304ca100c117948f01f2072c06b833681f3119431f8ddb0f8a017c07c80b70f221f6c09f88f481f305ac07c40d58c4a0354334800b000211e4236847b0c7e4a9c1ac84e10c520e5c16982cd1a7e093c0e282ab1a520f3a1cbc5c30c7e4c147278de9040714e43ed820286b300040fdc67909d1035631f800108da002c89a860b04be11e47c186690cda134433c80d50396412427485c3080609946f4840f0e3a08bc1ad949502f222f440887f711d6154206ac6790c7e0004236800b226a182c12f84790c4a4a9c99b8f830cd219b423d84650f8a03542e184031bd2142420b931702f203e63ed80f881ab13a4000400b800211e423d8d8108ca08cc31f865107f6035412582530482189431484cf09a2574c942866b060e0abc167860705560aa41f390490b460f841e7805100824d544c28e491306)) (q (ReplayFast.packedGroup 6 0x160028ed484c30c7c6424005800a056c68a84cb04c24b141fa83e3019e103433d863f0bae0d6a206c261000a48ac33c8d93067a42347798ea686b74cbc6a842618dc6132426582610b1217fc30386052b5247bc02680cb0ff2129444e4261800a3d8413084350996122c206844701960d6c33d86b10a06338c423435b800a12e433c8d9306b510361578005099212e4245840d0cf6140c3588ce311fe2404485844d0b521a7468e46b18c7e34ea206c005099a132431284350c7a193c33c88951b261ac4206871d080e0af40e78fd68d631ac43c88b569b2718f469dc4cd2a99225621a84b9094a105c1add13b067605e41ad426184c21b8e002815a8d2f0c5434b4261860e229c26480050c9e098406584192642225404142618cf200147b088a7086a133437182611b52364c3fcc5990b2234ec3fc4da989da12940df8d9d867a05e2371c679114e001426684c9086a22543718d938d622d5caa6817896af2404481890d09e234ba358c4cd09720c3c358835b9202240c48684f106b51b8e21a84b909da129419e8179261a0d6a358d54d0f210d6e48190c91219091676087291d6d001600281c38c523b52071d0b9269503769928249264500160028ed481af00fc01c8dcc800b001406e84c9099a189406b9301020a038c33d863f0a0e52543588413096d035e1ad80d7077a4b141f186e301ba00142668b570c7e175ca498d930082104c03b8dc50326091425b83050c12070c44f4d938bae525469dc4a708652d5e06e867a8dc70374283867a8b3f0c0499240dd86b6132406b92d5077a4b141f1884d0a0a193c31e800501ba010c250811d0cf2167c42580770dc6009c95493228b3f064ca7f40dd81ae033c2978505000a03740ce452f827a46dc180944081bb0ef420c8041258a0f8c31e82452649035e26480d701ba35cc29740dd81ae18945ab80dd1a76167a5abc63d01ae2d5c908885c9b1718f442e4b578c7a037406b86250d61037606b800516ae4c8402680cb0a0a067406e84a7113609646c3c5930b3a10ca5abc4c901ae2d5c44a859f8b3e46da68ec6490c1e53225abc4c90c7a217444ad5a908f9087e0d881ad043d117e2b6862e81af035c76a42bda8024a8c22f84b681af14140028b57033e046c312811d0942035c02080b501664ca48bd88950c7a182c2658fd5057a01a25abc0d70082231431284cb099a0c1c18480b322f601a40e582cf043e0aa40f940d7800a212c06b88c58cf20ce206bc0051ec205ac33d86250c7e141ca4a8d1d0942129c08e83070612153444d82331f3a53047ea80d69097066c25281a082c336a47008dcf02c238ba423cdbd1bca386c6cc816196ae1e6a002c0051da903e60c48808800b1324002818d2926001433d86250c9e132c0c3818f01f205821b6c63d06d905860c6884a81f318f403f80410196111c6af841301f212dc9b98161113e06b499141fb885611bc8394005800a13240fd446f8b321644217436d918a057a072c505085500161ad84c901ca14141de800500a2017c22383cb08de0e3c24f8411108e18fc33c83070612072c1b68607059d211e33d863d0c9e357c8f79373291d11be1de805f088e21fc19c40058c4a45ec07281891cf214141de816b08de111c05c81f11d16386c73282d900091a7634e8e1a88df133422291ff0671039673c8505077a4fcc38281a319da046c250862522f6361c96281a301ca057cac685930b22182c23788471a5d361e0728445079601a421985930b22182c7ea82bd843e0af49a1409381261e6a423ca6514de13c48f940938d761afc34f86ab012609f44234d819cfe370405e88429af737048f68d9e9aef24c4956892a9abf4b8431e80ed2409167e16482590b16167cad84d51901e1c9a54fd0a7153e2ad2047c08f1c9608047364d4b84ae3e6c02f81d49a8726cc4b992cf129624dc2d39458800b261470d8dbd000a3992697cefb1d1931ee63d91d32b4e32ea0d3ce3d1d1a379c72b81a71ccd34a67ee8fe325e130ce290851f0b3216446194c4798a2311c27d8c429a473b5c73d85dd1d8d2986141828914c13476021819d0f851b7636e89bb1b96269236ed1d11b961b72679c2d302220b32156d0b303e60aa41654261809a4c8419a41b5a6860ab40da826090bf1b7c42f8974839b07349124ce7a472178a672c5a70b5a247a2d0c5a1123d338e71d8e1b02e23b425e0ce411c4205c476c4acf85923a7a16dc04105b52b2e55c8298941f0c241838257059d05ee7108ed902f63702005c00b254d21be437830693e318ac17882c302c210024f5c44d1f69277686b92c8930748b40ce49778a7a15ba4a6d27f0b4511be2cb858704c611bc9a1492189d23a62421ce7f1b82210c71080051cd5231697080ec9153138c76a48439d22388416c8e6a848b026c122880f8b8609242d148098ea239fa403c3091d3d1fe6303860511391f9eace8cfa8f9f1c8473f47c58b863c0c23c84028e670b949dd46e1819a3f34028805a8daf45fc14946a59c8238840b78eaa8b0b028412e932e8ad30b14317452f827a35c44d5451b84a25012204d03f0811103e27695708803182c2c2862e87ff0a0c9c043979dd23a3c6fe4359842e43fa16dc0c900b5000600091a283d715a4034407b9f4a39fa001c2bd21fd0006001813d00021b5c1ff81eb00030004001847b06b1) (ReplayFast.packedGroup 6 0xc31e80f90916132c26689ab05b6023c252850502b613941ea86e10489023e00184cd0996024432882db0ca603e42158e230526011c1ca838f0602016c02f808f06ea14f4966408f8122194426584cd000603e416d842b0c7a129c37089ab07aa10140ad833d0f2235ec779808e880b000c04884cd01f2132c32882db03470ce40d1438586420c4c4be42bd81f2000c04890d30c4a132c2df8e230526489412883850809024626480910e0a0e9a048c09101f2000ca46867b0cd60af433d866d09460c1a2b4c38f004d0af6993905c812303e400185050122321499482bc81570f2c3e240918992000c0558d3d04320a4c7118041057a19ec31f80f310ba024215ec0c900820af2055c50501f20c1c05584a38cf619ac31f81fa88031674a4743cd99fa3d82122c16d255609121d3c4e70cf63b521c2c3cd28850af626584cd00b5068e2828c84827f16a47f3923a81f3000c1de921d079604fc31e80f9083200cc14940f980060ef490e83cb070a04fc2df80f90e0a18f406881a3057a10540ad825900660d6c9f8805100b219447b08894857b000c1de921d07960e1409f85bf232e03441d388af10d6084c7eb80590ca2132415e8cfd080d0e9e0288298834714140d14059899a01621c3c5a9270a48ea1c2c003077a487425084a5094e04fc31e860b01d2216c250863d0c160f2c07c85bf052609041809323216e212a09fc13f0e0a0d9633d82698eaa3b5209fc003077a48741e580f985260ce4079c63f263619ac019400582ea36e2001c0051562000a06acd490c5d000e68f8002811f37ec6d381631c8d00fe2c5859d080500d62839112805b053c4564003807e18ac3128035000603e401a8003007e18ac312802d000600d4252803f0c4a023a049c0cb2641023e98d94fe805b064c4044003805a001400184c900f2139c31e92f8805b00140018035007e132427283d50c5600149a3862502d6122c73f8deb1b3e38843a88093031a3702001c4c9000a139401f83c1000a03cc96384c9070a00d431586250916139c06a863d09463aec001802d07f226140b58ecb1cfe388409f8ead011e031486a809481e7001426484e5000a132401f8385006a05ac312848b01e6035420b89dd07aa0912079c3d502d60e9a001c21704ae000a06ac19f01574c6c19c40958f36045c06d8dd2806b00d42648094806b056c00280f3007e00d426680ab0e3a18940b68035007e0f0426680ab000a4b1c38e89dd09920e141b240ab82b6001401a803f0c4a084402f84c9070a0f04963862b09ce18f469d80ab13ba26140b68842806b056c26684c9000a0e1c01a803f078203542b78005099218942008bc10946139c31e82691d75100601a803f078203542b784cd080237148af84a31089100601f800509920e141ea83a78c4a122c70b824481ab03540798004870f139c31e954c81ab00fc31280d502b648ac0b6800501aa132401f83850c56261410886252456002442140d5800a132401f838502b6084410b862b0c4a37ac7488d9f1c8239ac72d948301a90e166c584e686cb0f54312848b048909a62ea90ec848b37ac6cf8e411aa23882094c15113d500d600280f3007e00d42b683c1099a16ec00283f90a7a095c0ad8dc50c4a05b401f86250f9d00d6002803501e713246c984e6806b00fc2b6862b0c4a133426483c1006a1c74222912d26ca03cc0ad816c81e726146c04035807e18941ea862b099200140ad84e70c7a21744c287ef1d9639fc6f58e911b3e39047108f19040a00ec35082690d663adc01a88d0815710641f884e70c7a020a04ac4e50009012e3cd80ab0d7d00fe5ab84cd09960014245812909421294253807b009615a403d92c707aa0fac04a89dd1d7e1fbc6cf8deb1db639fc7608eb71b82081c01f8245070a03cc73e409580f61c740fa8ebf0fde367c6f58edb1cfe3b0475b824501820e141c386a1025e03cc7488095042a520a025d32100be032c6c38400807f00fc348804b0e3e1cbc1b24387807e22321b2c35106ca0e1a094c00516ae15a4265848b074e01ec71092c71ca20fac34387ef0076367c6f58edb1cfe3adc094879b040e03048c4468782d6056a1d3c00516ae15a426684c90996122c03d8e21074e2f0420b816c874f01ec96383a71b1238c46ec879b0d761afc34f86ab0e561a1c4ee91e707d6104c739837b1ce91a1e6a983d52642032c9958db4874f39046cf80c120fa1fbc6cf8deb1db61e6c09482070d761afc34383630d3e0e9c7608d532a9e3ada2b4c569256d35463cd90531aa533b61e59242990b33b42154aed95c213c45764b57800a2ac632887548feb0a0c3da41c38fea070a470c5bb28411fd63fa89bb09fe269a3fac4f309f226c2347c3230fe9030e061868e90fb172443e42ada27a0ab23b2c21b0ec922761578ab0909b16b447043d78b560f5a1e8c1292451095612a846e83bf0f440ef4847842a3faa0e6c56d03991fe61e8884c8eff172ca1d4059877a01622aac5050aa9036601580d88dc713cc8fb46b186321dfa34ec6b90f35070e480890d09e2240a002c1c30d3a35c4002869d1ae6096234ec4c9000a1334206867b0c7e3454909440d8c7a4b8442e4005800a3b520fdc42b03f610bc02388c087eb2434480890309e223f448688ff1202241c2e486191fe900163128005215d0f8e18c83131401))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4a468a802c825300b495a802d0992572a02cc4f900b100b60f3849d09da00b42648003184a31a46508245148e0ad4661863d0c160a7418a8128856b05447cb9181167509160f38507048909d681e937a84d30104023842a83cf00b40018c25194226dc0a781e72ad233141228a4702b613fc71e4245805a000c0f38ca1099231a44db8c25029e113466282b5062e189420241e7805a1d52079c3231d5100b60169569005a18fc12284c9000603cc42e830904a2139c0ad8e3b1ec21a7a079c245005a0a4c1348307049618fc264885d0c520b3c15482ab0a0e1824aca8705113203ca047cb1918de4f345da402d848a09e42648003005a0b6c1228365005a132431e885d000612e415e815b03ce09d432883cc805b132400184b9005a300c63b83172a420fd462f402d865e0d9426e8651099218f442e808f005a0c0418b84a4805b023c197836509ba18940018303005a1a42047c32f06ca137432886290c4a000c047856f005a25e22b7cb670a0a3cac1728b9c894b1324001856f0d561a82197c36509ba1944264863d10ba091413c8003065e000c5618c3b255e2f9a197c30109490b6e63b8c03145e0c8c1979018848b0b6cab482450eab000c2648c69184a330c30786470f4e3e14a53472f9fee1a2438f424585b655a4122446982b65282122c4c9000612e42348245145e31d4601872f18bd091660e846905b6000c25c824522e21eb43d387b11f0a1a2c3aa8a110ee6290ca3989ac848b000c25c824514a51dce152860f089a3e3c8a78a4f263618948bd4755983649bc50f44698992000c2348c7518062c6462f93d1186911a616d80030972307498d87050c4a18a4187917b0eaa1dcc30791710f5e1eb43d386f10eee1c947c28795089a11ac23480f106ba1fe43cd94610f8a2d247ad8ae88f8b41fc4b2479b8e0a0c3c2eb850711162e7436f8afd229e173c31081e1053a04d42a38f9d059e2a1c1bf8461038a470a3b9cc1d18722d346588be519a61134152907f0f6a1c2c855914f22a6184c6674755983a1d5430791710f5a1e9c7c28773089a1e6c3e28ad316922ba4150914e8f8b4c7c83f8b528f372e748a386de8f2b306c598907f17951dce60d8b81263e2cc23aacc39169a2e2c5f28cd305ca20723a8c317064227a2397c31509e633342f78fce8e3f192454886468dc316dc35840f7a76a0c5c2788d7f2b061ee426b868901ed1aee6138b3d0d322f52359c31d172914f61899524894f0bc403444a5a2f2379216dc2db094e19ec32886291cf23a2c19d91b085b7129c31284c900060b6c4db8c2518d233146508317089a053c202d44b0f723ffc20242db894e132433d8d8b0ca2189400184b9094a1acc35d82db005b0c04001853d062e00b4556917b22561de229ec4b90a791aee25c8979135a0c5c27883f48d67132400184b90d660b6ea908c0318be144418b82da8d67000c264856f0d420c5c355c02d25d22e02350c08f16ce14146ff456f932a15bc4bc44a5894e19ec2648d8b0ca218a400189cd187632cc0a786a106021292350c9cd22f22e346fa8df305420d0c97d44a7894e09a426e81e684eb24244d6832305b649ba0f3c4c90c7a217400181e7275e364c3508c2518d2291c650915b09fe09d2350c15b1c824f4434f907d264a05b450f8a43062e00b20f3c1e702b637ac720869f01ea2d9c4fe874f17011a7e484857f92f205444d644dd894e0ad4134445f85ca3c5215ac4c9000612e415a8c692a42317c5dc83f4856b000c264863d10ba0ad49d782af099a132c25c869f136e30944648ca115662f4c18b814f089a512c9de8225054a015c7da87730e1e313c2768ff909ba15fc7c48613196e1a843178def08be155c3bc80690f2a11141bf93dc8d4318ac4f8915c8d3f14f418b869f005a1a4234fd523179653942e88b308d230c5c4d6892312ca35fc7b4906e8a7b023c60d8b9d0a22113430e910f0eb50ad626480030a7a26dc6128c6919420ad45c2453d8992000c29e9521132a300c62f865384160c5c0d1453d800614f418b856f005a2e0407a8dea8adf0c5c4d6894f0cce259229ec979011e2d9c07a85051c05129e0018cb30992000c63b89cd04d230ec15a814f171a4ebc252cac310ae2d3a251cbb51f92559a15eccc518760af46594405a2f61de21fac51105b71a2c6f642bda9122952122cc39291232c211bd04b17a506fe18b81a786422bf20d1c7b91afd023e612808f187503e67b48e3881ab2d44a7685af123d02463d08bd2811f13c460d405989e2290a001c08f25c2023c2648003046e01b41ae85990b125572001c0592ad2000c06883bd011e181402c85032b2a22cc036835d2b46181c2c484c9099a139c8f7825128820b3c18640598006023cad192e10ac201b41ae867b1a56158428e851f01aa01640238d35119d023e26480912ad2023c00180910c7a13344d582450a3603e4252850502b60cec7b084ed0c7a0a4c129881b02f206fa07cc003048a146c048863d099a26ac265808f01f2388c149823304a619543128629034603246eb82bd02b63d840e181a6857b133400180f9012218f404789ab048a146c711829304a619543128fd7034645ec18080b506da3b0c7b084a10c160a74762904d0356350c42f843723be18744ab41a3a2f610ac25381a302b63d843c883f4848b0af4047c0910ca2) (ReplayFast.packedGroup 6 0xd9c93c829306ab18f4970825106a90d9e267858b052618f4906851b06ab09647b043318496134402d807d08f60e4c3ed81630526215c4258301146a27b41b2424b849603ac02d424b80fa016c06684cf09a218f442b83b3049642e42df8367079611f431280d106aa430c6eb829d18f63b4c99983650ab2277464388451095092e1d9805b00fa092c9068292849701f41d9885700b60a4c6238143099e0c041258331003e21bc6aa83768767016c03e83b30dae01f402d84e1188e11e442b814305260cc62d5824b06ca212c89794ab289e089c2e58c7b207a145c3e0833118f245d465243b389c211e426784d10c4a19448708e9d10ae31ec2ac921d0286212c1d98dd72666277464f94d7190d0ece06483b2872718f4270934b25c2260a066d395019a49e48f8405b8cf6523403e867b24b61344267839310ae0ff482c805b1daa09e42388387086a0d9a02dc5c9119a016a238c4cf09a20fcc134805a87fb03440668ed509d20d9e055829283b338d48cf8d8e838b1e0c0ce40e3860e0c2415481c5059d01f6071807d097207644dd899b131e26dc36e89a70b92186c8678ff50cbe26e43de87bb0f721bc43a29021021a067c0ce830f1db2029c4c085bf0c7a263c4cd844b136e189474d865106ce11f46919323044224dc141827286cf167c4a586170dea25ca0ecc0e300fa0d9ca4681d921a642ec23883c109a64aeca4690bb08e20f042698139033a18f455c8f8710ba3b642df863d079602d4553908107f20ff47cd85d512ed11c6a4685bf15723e1c2388edd26ca14bca4b44719db2215c03d83f3154e42021b3caa90cf6194474d885710960d9419c8eb483b3139455440e383b2038c075c0931db1038e0ec807d01c62a9c73f40e390ae3e1c31280e30f9616fc31e86511a0e03b49028e6f10861612071c4e5264242ba049ced10ca23a6a03ec1d906ce42e403e89bb133626dc4d38a3b130101f61b38ed903b20d9c85c80eb188e038c76e847b0caa161c2e0858500fa224494e80930339038e07581d910ae0d9c85c863d01c6133c268858b1305038e0718a9f21010d9e1b386dd0d850d9e0ec80eb09a20d9c76884e108e10d9e0ec836709c2215c3e5ca9f1cf10d9e07581d90c7a13442388367253a3b0a2c5c5990b2230cc9eb923286cf221c1b38f6088e318f423d86510fb6341c1b3d34b130507661c988570cf62a7c73f41cb9376266c0a189b70b9223744d340eb81d6072c76c85851cfd072e07581cb0b82195423693af25c218f485e41cb81d6072c0ec8f090b0a3cda0ecc3090397072c0758393154e3c220e5c4cf060e072c06f847105920afc0af808500f2098c2c3858b27061f2a0e5c0eb1daa0c1c26784d103b2007c27480ab088a2aec02882f103960d9c16741d9860e133c03c84e9240e057c04e8a0f002e129a075ca91156203ac9a38e790b0a3a6a075c67b24f24f9400f863d0c4a18a42678e990c9a11b423c853503b20b34169839901d63ec402f815f26d6111c03f842a83b31c4c0ec8e0921792ac6548867b0ca239e42c28ed0952319ec31e92e101da2a443288aa99cf23b44553c9eb153f0a0c4254a918b824b8431e815f29a601e471f4a8d9fba4a3c30d8bbc8d771aec6634a438c921e9c7a88f8505f230a4612928f172d27f66448cc510ae152a4f8c5190f323f4430c8c8c93d70ad44db8c89198a30940ae8ca086ab182c904846d080d02f605e83548b0b215c425827d153d152e6128ca11f022cea200cc271852161460a43b388560ecc619801f26d630ac2a5842f0b1a10024eed5bd1981274e3068c9c935732940a78c288b0b46cc80f43fd87fa161405243fd87fa0d6a4c8c30722ca0c22361c9bb136e4f0c49b41719c6605c4707416f82de3aa20bec6c31c6a05f470241759b6e05d471949859c32378a4abd23b22e228ba470c6052b6601b2468c06d06ba36321f1c3e313d20c444f348cfa26a264412f48b38c0e181483648ad93a60c444e84899a7e235bc10dc21b0c6511f6036835d08f9216e42d8ece912b0de44709114911b05cc71d486b84c23bca135cf071b9209ac77c485f96ee489a42dced90a1a3b2a361c17102ee384209bc13726a1070674a850d1d35045616b8114836f08b46e2912d038206da035c06b0d85215eacb8cc490972a9c59f48458c36477a35bcca31916309c5ea814f0d6d1d561f68bf28d33308459b869917a11c8e09687548863033c21887228eab04cc7064431a23e482a1bdcf4b1c5e12547a341d79c763b3470d87551d7a3acc06d837b0862075a0b7ce3d02de3872421ce3f291d20d630d861d12b5206e2d485ad124901c65b984bb16f501be038806f0ef520267ae9014900b186c30e8bbc8f9f2acc5548aa114762a3a3e2cc1518162fbc1b28c2517fa172430d8ff48f370c5c0ae477388a63b8a3aace1b1d7a125476646f585425272355c28910691a86a188a8c8d3f18ec800469188a64b62030c0610de9129e17984a68adf3b34768850d1d891376109939c894b08b40134405a32e43721fac61529950f362e28bd686cb3024614432f9bf23c941588ee680fb4c94051872300fa10ba01fc03f0b2a523a192c09b07cd0b6e1908f532979058e6f38d9b02c638f215ec8051d15049e278844d024d0ad661283171989091671d81751b79079e2da8324825339e40608d98805b)) (q (ReplayFast.packedGroup 6 0x30942d486490f5e1ecc3a0868d15ee0e4c44040ef81fe03ba008c0bf0a1202fc0ae83b7061e16a400882a511d62b8a008c6490f4e405c7c28011081a17b49754011881a053c1d58f991642160c008440d965641fc5e343ab844e41fc7cc814f178d0cc62e1825b080505761988ca0817f05744b9899b137605ac4db83170dba269c229861b1fba1ee47fb87bd0e821bc43c784d70b0615d41e28937050651fca439381075602fa1b2c2931cdd0ad61b993e883fb1b1c55940bf817e1ce48e6415d82ba30a415a8bfd1816112c30d887710f230942e48365182a197c7fa87bd0f761f0487486f10e821d1434685830aea2bdc790828328fe521c138938106960eac0fe80bf208e1cf20e5d3e725c6469a0aec2b50396331402d815d081a2ad414492af17ad10366368c8d238e10341808bd70c4611c2206cc6d191a471c5c38617167e0a8431d93b7263e1034171870b0b4e27c465d92591981123e309804888e32f5c18882a50c762cfc19c853d050623546a2870b0f6a0b8c3cc8cc10c26496465d440da76e5024a2c42b5856a0d946128c2927862bda200c14f24a615f446e43fd88a64f2a15ac15d0c76016c0e58c8d198a2f5c152862306220ad44d58ca50e86114c386870b0e1e015c3a08ff918a249e42709245060232ec55a851705ba1e6400885270af63fca15ac1cb17ae0c445c382e5135641420e5c8052586072c7ed87b91ece0ad41fe814f29b90ff68ef94f305f10fee84386450b6a247a0aec15d07f6331c66285a918520c3c5eb82a51356290a1fdc15d061e0fec6128c0b184e172430d88611fb50fee0ae830f0d6e0fec64483fd0ef217347728ca087fb0fec02d848e87f705741878861151905761fd84ed02ba30a46638bd7135632947cb85c482bb0ff40ae8c250b9210020aec3fd02ba0fec276840d19861de42e6901f194110361fe83fb081a057427685c910c2197a1fec3fb09da016c1fe8c251816309c84987b90d1211c48438c2087fb016c1fe8cc3091f2f4c3d0860d08e232da1fec05b08e2103440284ed07f911c62b292dc881b2f5419486b687f70fec02d867b081a32346148cc717ae0c447978f3f1e760c24183848f091a3ce48418f950c1a40d2206c67b25863cfc35b880510ae17242d48a8d22021ee42f78f670d123d94200c36508010fee33d840d0a3e3c847978d4f06120c1c16182f3218a48b41fd8143033d103633d805b0c610fee79086bb07f630a46628cbb17ae16a430682a51f32089c59f43fb900a072c34c85af0c1a44021e6c509076f4ca433a4393972e0c6457b40cd97aa32fc3da8b3c80b7016c28480cc856b513c1c940cd819a016c27686c2819b0334646805b09da32944d582b508a6441438742b5879a32920ecc623054a1e620aec61b0c32321a066c471019a07640ae805a84970d5483c415d95723e1c276829902ba39e41db89fc82bb1034276815d15723e1c14c89fd04960a0c73f86250ca20d541f983fa82bb4b8431e84e50f8a27f442e82b51cf20c5c141815c88e307641d340f9865a03e43ce43559ec219443ed41d988e2016c06684ed03b2138493c89eb0a5e0d5473c83b78506092e57b8b2b24c62c820ecc24b00b613b40ec87cf076e0c3c866854b8f821a34a1843b7819a07643e7824b00b613b425c829314ca1614086819b2696420423d8e7883b30ce40ec415d95ee2cac0ae8b2083b311c42e0824b0b92016c06684ed09720edc32a93af08f607640cd810d0a9631e46058fcb164107669a58f2103b1092e1258c888b0b17242c28c4307ae302a2c2c61b0cbe1eec3dc87451ece408424d8c150bf6493a297c9eb0526299473c43b7819a1894314847113d6072c2978425060211ec3ed83b7287d14be268805b019a4b84314863d09da12e486d852f0fb64d2c0cd810d0a9631e46218c0b164216ac1e2822724b9152e30d865f0f761d148108c15165620e45be452f8ca20d5415e44718cf63a7c02d84ed06120c1c92d8f6f08e2322c6519263184d11c64f584710bd2186c43e8c0b065a2c82238c9eb07fb072c2d4901f13a644320e5c5c9232903360e580cd00b6050c27683fd18da32948b38757207a0f361e68c2887fb016c0a184ed13fa17241fe8c1511ba302a1fec3b32b0617ec15284d9178d0ece18b92d32029033602d80cd19123314276854a819b0ff402d8471191a3294229819109da30a46528143076609e40668b3f2956172c113944f1eee1c342ba83c50e82178c628851b886a11f6270823087672cfca5583b31d6a0a0c3288f1088e3016c27684711816050c3418b2088e3016c27684710b92050c46e8c1488e3186c2e481430cbe1a0c3dc8f6707250ff60a183fd19123314650878f1ff21efc3d88cc3198a322430d805b09da197c2b8864887fb016c0a184ed08e2016c276814307f911c66468cc7194a114c26c8ff90f6248ea1fec5c907fa31e464585a90c950ff630d85c911ba197c4308ca287672cfca5582831e1d0e4e3a18ae286cf40f43d9923a80b7016c00089b719423094198d5571986053c59d807d986a309202dc07d00b6266c36e89a7066212e44dd861b04f226dc2e490770f7a1eec3788745204204340cf819d061e029c49b93810b0643a2198c05b03950ad62728f610a363a6202dc05b1f0e2b2c03e424b9942309415a815c80b7016c03e824b0662) (ReplayFast.packedGroup 6 0x156c56b42db86720b6a0f5c56703d50ff614f867a87c306bc70643d18a0a01c2085d2d7021646dc968945287670c5c2c242db9bba03d45dc8e92854708b444f429f8cf20c1c1018071060e1c142838459110613249528189090a120c3ed83f909d10a3e95292b7096104660858109236e0462126c40525960bd2123ca5914e101c603882a2815f0f448d78d6480e301c433c830712420c1c1268e9900220b6c74d8d07015e01c431f824700023a5c2868e9507e252441d9424d85b601c40088e9b1a0e02bc31f8e9909ce0ecc335824700023a5c2868e9507c20fc41f985a30fb611d4070955f0c15091e5c084ef16f1070623f8402836b465c86d40af80e20a8c33c80af060e080a057c07105b60a8c33c80bf053e18fc1d9830f0cd60c1c68380af036a093429c8e6f051e170c74c948f0f8a091c3ed41b5860e341c86d8f2301c2465c74c8e971cde11d40e0828f0c160fc40da40af860e3a6c3148627080a3a6474b90c31cde14341478e9507e63dd405743b3a92601c2176c05f20c50a3e85591490f4e1ecc7c2868d1ed60a3c9588b9d051229d2057c5c3015d076e0ed82170b762532175d2b90c65093629c824d04261f6c389948f298e074a16dc50900e10a8eab08070853f0a7cab18070853f0c1c490428f913a2e54a928ae084170a0ca0c41bf897e1442038c071060e19ec74f416789e2194a038c0710021053631085cf053d052e2778437201503e6815843e80e301c407c8b7b1826320c0a7814a81f301c407c8c1118fe565c32940f980e2172407c8b5d146a2dd410587b90cc903e6038814d181203e20a6c5c900e20a844f68b1f09e2053c1d9414b811a2f1207cc45f172501c603880f916d22e0c0a792e50eae40f4a288ad681f328d407c879b16ce4f0c56340f9946a2e049e18acc80e3052c03880f9235630ec5fc8805086e402207cc1bf09de053c105808d0eba2eb42894071829601c427a845f01f22e7427a93c30de62bba07cc4f508be186c11982a10f360c5c07c926d0e2a1d6c1a4834705da0bac2898511029a031425e88b1116a0a3a0a6c6f31749052e03885c1029605348d58c3b0ebe301c270927916021f3c2e582831862169c0b384352842094473c41679d5e144a0a6c5c1029a13840b381bf996627b459a416789de053c10592e50eba1d5c28986cb086a059c0459420829b06fc4f68cb3029a31da0dfcb1d166a0536277875e829701c42e0863d0c6e186c27a83fd09c249e420087cf0a82306c4428889037e2bf461684531bda35fc2e894d705b6145c30a910f23721a2c3dd90e90296053417682eb0f321c5428883c70546537c1a4454189ea117c9e18ad88803119427a861b07aa0a843cd831701f2198c93685f10f721d9c38a87751ece0d241a382f705da0bac110857d0f9e3eac5988b2d165e0a3430a923d0ab21e7c2a143fd89ea0ff43b0840087fb117c3cd83170b022eba046c31105ca4142038c303011a28d41fe92790a822da45c18b7300e2417a2a0c61b0a822d7c5ad84530976443c82b45418f360c5c88e8b6e87fb15045c68b69170629cc1fe8b6c8a8315043cd8b670de62d622a0cb810de62daa046c303011a49e4350854123561d7c603454185421c442a0875f0e7e13bc7c2931f16691c46631871115391d7e2a084bb0ebd1a8630d84f50d421f2c6018c1b0a82112c54c47cb89ea1d8622f95550f761c942a08b908d431e6c18b8845219a16043dc90f3152d023635087cb011a46ac61d8a8b150a307a046c2a1011a2b0c11288ee811b27b404684ef1669023621b85ab0a261d843ae87350e82082c0468aaf07ba15ec7ec47cb97f22a543e58c4c8d4313d422f86a10de62e74422c61b0f360c5c556924b0cc51bce27a8a672aa91a8627a845f0c361a845498bf50de63122350d5550f821a345c7879b062e1a82421cf45092a38b213ac32d04ea5492420c45309de210241cc2b11b051bce11282a1029e1bcc17e440189ea186c41c8453221e100439f8541180520e660d88391661100630d82a11072100459848059ea2405cacc8bf88f9f0dcc7b6825704cd1f2e1508711844a053c17e871125c902360468aae86e315ac1b847c58b86217c13247a1803a006c0f781088f3b09ec552478f94c22c9a3c5d1f316611e0e19094b11f7a4192046c08d18991cf628c85cf11bd1ce60539380853f078418c829f05ca1bfa36bc3190b9e04d2361c7850bb748ec55643fd8b5a08940a783fd078a02342ed46bb803e49a235bc225044e29aa34cc56522051a0e18b85808ceb49742f1808b078654ea32acb6f275e2a5a325d54528fd015e0a780568c3f465c45742358c3e08d21c6c5d5071a43c22fdc4a70c65015e18880568b3f089c18983fe86fb500c1be458b894e18c22c2c321168d0e1e21a838689f7186c27d80a988a602a2297d03f2b3d149e0dd85c489b7155c953447183a24312206c60f0c1a2ffa05fc0bf002225cc2849557136e257c20689b50fea24da206c5d7126e26e41898d5a80230044ab180be876f1e2ca4343ab84421dfa15ad0c105690e4e6be9448856b053c0ae857509b507be2dd82b4819b0b9483a405b8fea319a008c0111986309c65180bf00b62f5415285c506221c342eb8b3d044e0a0c46a80cd05c649640f7877e82bb19143d39017029e136c26c85830bf63e62008c05b0022))) (q (q (ReplayFast.packedGroup 6 0x13a427388d108ca0b1c319885503ea084401e800f0112104c84b84af024100f603683a50c0a147c29084b1001a00f49af8cf502590b1e2cd858902760b1c162841e88870ed42c886710c620b1400481190a010f4605e83b50b2216641e8946f214a4af21e8cd1529c60ed405e86051ac60f4400884b1001e01dc23742b1842e0b2c7d4412d80da00bc09684c2817b0f8c31880bd1a2a341c3288633076a166c2c482b10ac22642158c3e3017a34543188d070ca20ac205ecd1525c2341c1f18633095a110c05e44ad87e6561a221c3e30c6210f6284867a817b0f8c3198631076a10f4336802b03da455405e443d87c619ec318441f861a437413143e39a3e0f8c33c8a7d067210061d98d0a87c70ed48278d0687a3456c67d43b59a2a0dd668f88e12baa341a1b6c607141d0bd60998d0485db349469b412d825a33aa01ec03d007633ba16dc257108d0b66222844315750b5e00b804f020906d620f80b5036902f630382bd0562283c6d580bd21ca525205ec15b0fce0f8c6a08cf11a6234e405e8ce0856301b41ae85990b1207e214fcd05025633aa136ca110a3e148c0f982532b8909a6390945c84a746645089533143d0866020842307cd070627484e70b8607020dac4231d9106be0da82d7035d06d60da8e10815b1a5435480ac83a70f2c21641c59d26361470741b79d0606d616c8e608097438c02540c98012056a051c4e9064a139a042c003000101c614b824c801301c4004808504da025601684c90cb102161e8807104d206d410c80950012071406480850c7a18b425887650c0a195c0db818d014506de0db91ba810b07141e8807104d206d410c8095096a011c042800902320ac416d8fae838b0f440388269036a086404a84b5010a002424581c51f4e074c136863d056212c430286590606094c437948f09ca10441ea885b25563b2c21e8ece836b01c41e8829f008206d416dc07f097906d61e8808503690ac644182f511250a7e03883d1010a09a400482db04da18f4316821d012a12d444184b10c0a118432c830310de057c2e084e50e36523c29984110b2909b6004807104d209b408d92bf11265232136c07107a2061c8fd4085810a09a40388009053e3b541768d5f23e209b4273408587a209a40048085264a0ac2042c26900e20f4400482db2696170c316808505eb046c95f42db84d20f4400482b1838a0874316404b9d7237ac6e08e2100963b0214fc07104d2455c96b4203805a132432c820284db116494641b5801201c476a81b520f109a6134800904da01c2147c21b0cad09b684e8631005a1962134c00900e2086c0388009213a139c79a424d86e61212118c6010c0a1164a29421b805a18c2103cdf11dfe0ac476f4085808212d425886010c0a02120dbc19d1f1612d20dac1b5051d06c60d8947882334a944418118836b116408c41879106139a0a0c459096504be2868d9681af092412e85a2812f009c44f8b9a810f09a42b4842a810b02d420e822d114901e659782831959002604b8071001201e40428e99005a4a9404384132731021e952850503390216004809700f23d8474c829f010a4c9412e88a70cf64b8406e408580f20a7c038850529fd01e604b8e9900e20a7c016867b0c9e18f4004809706da4b840428079010e00dc18180710316046c0c48ed11d4e3c84126855b08023a2c1728aec806f10449cc40098012025c74c40098012025c14f80710cf618f4016802b006e0d5408588b3036900de038829f005a19ec31e8097006e042c22c88b3216e41b201bc29f067201c400480370432025414f867b0a0a028eabf836c812b046c17a403780e2141404b8009053e19ec038802d005618cc419863d046200dc9cc838b071e0e541ba82931c4644bc8224037830e10ac23790b7254100ae12887690436552a004c0971d3200ac0389157001100ae00488a702150026038802d0056025c03888331cf23b147b0848b02d63b3400486271da6081c2ee80a30ade063c0c587ef1bca36bc70c8e1b0d3a4e82004cf61001215bc0c882bc80133d84004818d057900ae04b8e9900e200b403888a700564a948a8810a805704bc04b8071106602543138e791d8a01c4245816b215e028c2b78ed31bca3b3410381310056065c0ca8036805700ac01d8e1a806f3a9c7668de5026215bc0b5819b095a00da051cc6925d22e1204ac12f012e18cc73c8e8b040a028c7628071091605ac06b856f057a06640cb8daf005737947668e1b00564e8435c809481af01c40048041264a031c03b82bd0332064c25888a1096a050430483b5036d0026038848b001100de76280d71b7a09b46f28ecd006e00aca05412f80f20a7c1b6867a8013028c0048e8b1bca3b1473c8ecd1b7a081401583a9025d091e6de8e651c363a2c05e8e7883a738644c2812d1ba104be01c8748814b0ea41d18eb0814749d4097409780e20f4416d84bf09ca1164441880b051e047408d93110a82194404b80a3014a501400e805f05da074c29c82471cdd150616d84e8812f0d4c6868d33039a4f041d78097004d12fe03882db07a20a7c33d84e50c7a1164264828f11c242f41aa412f9d1204bc6f1443d875210f43a395d0897b1c4c450811d02bd120e26684cb00d110169cd91971bad0ff62b2853485b70f4414f807107fa194493c811905b60ce474984018766) (ReplayFast.packedGroup 6 0x516a20fcadf297e2b9a20ec96b1f2225b2204c14723c5100649f8933125a491c495953f1269076e59982831961003600681da81af003406b43ef801a48ba198c00d066104de006813687c70034a7043d1801a1d521dec00d226d0ed60068430807f003401f4259801a096206ec00d01b90d6e006835a874b0034a0643a3801a203a019c00d00650e26006922c84b7003412d4375801a38da1b7c00d291d0db60068de88687003479142f5801a5302177c00d26a10bb600694d2820f003408342db801a207a16cc00d084d093e006824e858f00347ce42b1801a1f5a14fc00d103109d6006885c84db0034aa64263801a11da12ac00d2645090e00690da81db00340764215801a10720fcc00d267d07d6006921283e7003494540e9801a03a20f6c00d244d020e006808281c3003407041c1801a12a20c7c00d0b450636006860a82ff507491d401387f2004a0bec321249102ee8c680ba82ef175ca4988c1032610ba0b7cf8f2b1504d60a391e0825b051c27e4121801a04ec875860a81e742249e940c5a666267a061c17d02dd02f600693a2800b001405e817702fe36c205ec0051c7a05cc6df40059d52001471a40bba476261a051cfdb1ffe18744b14089801a14ea036c5d104e901ae2e8878280c713e40794061863204d202fd4ef27b500f605d806a8057172c01540398c721e5a017c6130e6d00ae1898fc2801b0034683400f95720a6a006cd151a3e1944007802b005a10d40178039001a00044db89a109de26b201cc435005a1944017800d0db900be25c800d0a3a00bc53e8001136e26fc4e591290a1d00be28e802f0a3e40ac4de89b5133e271c287861b0c1a4442017c7b90f7e1a24345850f0bf900ae017800f005618bc01686510972003428e8039000226dc4df89cb210e1ec43458c3309da144201cc02b005e570c317402f86de003a015c51f0a42003c0168c2b0c5618a405e800d00da0d7428e8d491a6a34ac4de400f87c618cc01583b5001e00e442a802f1a2900e63038063056100be1da802b25c200ba007cd1507c618cc0078561076a166c31884ad0b1235d41318d46805f01b41ae85990b1243940fc402b9a2a341c1ba83e30c6618c401e806d0b3614742c4851f1aea194400788550ac212b402881f500c2028c13183d5061a031423280ff0f3e226c2098d0e801f0f8c318865106ea18cc2cc800f27ee00ac0e0400f87c618c432883750c6635d401e800d00da0d742cc858900be003c20184eb08ca336c0618d10801f0f8c31883750ca2048418682af0c6635d402f8089001e00f4036802f264a04b46b18cdd0072408c3818d051a060bbc1a18d0b03da3df466b412d87c60dd409086331aea017c044800f007a0034036802f0a3a26cc48e87e10d2a1cec6898d111a06131c1448361088104861ba83e30c6635d4044800f007a08cc09082af19fe21640f68d008243003c044837507c618cc6ba805f0a3e14849528d1319d600ec0628465025a122c24a935f1a1d03161f195d50c6102f6036835d0c0a17fc28e82150586376a051cd030182336a044cd11018a340a02fc2ed1a4a07fc693403d85ea344a007c06d07460e946b0400d9a0e0034007813d007a0ef401684d308f6119428f8521185601b42c8859900be4d2491983d51ab233dc394405fa5c2003c02f800d005a10f400786290242142c000866d04d9017e006800f027a00f41de802d058d00366838d150a3e003c016859100be0e240a1800d1a320224328867114fa140400884f509e2302463e86190eb22c7a044c05f001a34641c4851f0a42003c0168c2b0b22181c04486290c4a056c0048011059e028c33b81892166090a051c4e708ca13a41ea851f0a4230ac036851d14fa31ec27a84f10e5231fc63e85591ab9022602f800d1a320e2428f8521001e00b461585910b3219c453e850108660634200400d80be0e242c892db1a1600343288673076629f2006c05f0712003c8c5800d007a147c290802d185601b430384e909ce02241ea84650c52189414f815b00120b3c69f8e1f07dd022628f92db001e00b42c886730a16002429181f30a4230ac27484e709a2022431782f105b102262c886070a3a102202fc51f0a42003c0168c2b007a148c83095ab002a006c97080a2807b00f40078d1525c2573201ec00f017a003c619800f017a00f4007805f01120e2202fc03d001e017c044c18f04a9017e01e800f25be0024303851d0a46341c02f8629059e095c6a5932503aa006c0318ab90246221ca4a95c280bf341c044806d06ba147428f85230c5e0b6c3b4929f00f634d4ae08cc8807b003c05e803d1866003a01ec00f007a0db405e805e86db01b41ae85990b12341c68a84032ba5017e01e805f0cf2142a02fcd07001e00f4314836c807b02240078589007a224c0168657291900f62c8803d00be0e22163c4d308f635c2044c00f011230cc05ec02d1a0d022600783c1011204f405e800f0c4a18ac2c4828f213a572a05ec4d308f63452044c00f0c0e147428f80890a5e0022044c00f0c4a164401e8d07071200b402fd2db263100f6007922b04a9003e1da806d06ba166c3038589017a0f44007946f007a18c4319846f10aa0efc2b0805f00c6085c8f782631f52351c165403d876a003c9988d06801f0f4405e83b50b3218142cd8d191a26345468384430ca2)) (q (ReplayFast.packedGroup 6 0x1b7ca2a839503d6046c25a413f82ee16a428483cd061e175c000813f12da48d43d787b30e821a3444081aa870f0b8c1a5413f83561f644b785cb050625c4277838709d2213c2fd8557027d17ee3ec93070c66430c14c84a712ea3c7c1c6959a870f3c749cd856f0c3e03442fd41778c9e309c0bb83270a122bdc14185cb0bae19dc1878b97017e45c43d9813f09ce1a342ab834522f60b8c36f849f03c20ab477b41778a122bdc14185cb10f618fc05f888303e60e1c0bb464f801225ec5cb8b61019a2bda325c4ef1835079e0d5892312ca253c4bc81e713950bb606f82ec8c2b0a0c30a8733175518562d584370c964c7a305cb0d086e2d32303d123213d181627887530f7a485c26b45ff82a213cc7cb86e31ff21ec43d245fda1ee17b40dd45f38b9216b41448225263a35e43c386748be30b9450a441b8836140c2cdc33b0aff3bcc26a44bd91f64edc47b441b8be219e420d84bd0b3628cc2bf459b8be219e420d84e10afe05140a38c1f17da166c60d457f8be219e419d82611c6912f627082df06761a5c71a84bd0ac2166c2bf45f18a06169619d84771d55166e21b868e8837166c20d85c1099244e431e8303057e07ca20dc4c92272166c31e81f301c20afc411830302a610841c7841b07da063a2cdc4c926fa49e422c90f5227234348f545958c7a07ca28dc16b02b6528416f449b828a51cc3678f7285bf166c2b4899b017e25cc18a805f1296257c8c886fb1ece456c8cd405f8b2a4ebc48e859b0ad225cc18a80bf1336257c08982a50c4641bc385903d0dfa1d143e082df05c6017c24d89bb27ce26da24dc63d2a6e18c427684b9010a126c0aa851a8b470a4c73f459b926e26dc2ca82831cfe0a4c2e093af051e25cc4a5859985c64eda2cac6790b1b26ec0d585d112e6089c4af83ad12e516162aa8ffd22f60aa48774581947a282c2c084ed1206163450c82a5062216148b08a488b1b163451e8a0b148e240c33c8a4924761e9c7c285c51431164626480008b1b282c5238a4b0b9249cc18e87b91ece28648ad91428b1340dc32245858b0213b44818a3d22b617143878ff91fbe289c85c9167064d16065238a190b02292c2d2915b20d2282a2c0ca191416240ca9b86790b021e9c7c285c514791606524923b148d0eee8989153077618949334575862e50c211cc27b047115a605f89028817102c4698415031d159e1d492208ac325fc4b5815111f9156e35691cc8a970afc0c644c5801206aa1b1c4930a1a1312104c20906c5151607692048a831b7c0a78151120d127e0168632893b127c24e802d099210a42c683cb0cae22a229dc5cf03c2151229cc4f3054a089c68d85ed09e605446078fbf0f4e1c3c3228ff90aea40ca299c0e920b50ec690e83bf07621532177d09505dd08e62da90d90dd208e2297c0432141148e2d48af715c619243d38f850b8a06aa290c3d506ba4d6c1ed83c308663e8421443c986264512193cbfd064e31b45d88c6927ce1ee47b3898f0b8a3172193cbb10a4628b419382a518d20f2462d80010c46044c290863105c60b7c37d8f6728e6263a290c523145a55d433c8c6b0a4628b45d88c69064e0a949d690f90c1a14821e4cbb10a4628b419382a50a5e0be481e87b3263619e41e48c6a8a5f148caba8a2c8a47016cab18c6a80b731a4589805b186e3192290c05b18c9147e24e800080bf017c71444df85ca3d4cac243c9a75a19220c1cf8502a20c546be8f5480b72c4c5d893f500b5043e0dc8852815b3fe436884df0302060c1e4810f0159146e224818c8a1f152c54144d598323aaa258cf670d12355c29e44a597d62c141138ba320623e1438a820b188910063d38f8520fe2c120d5c935125a02c44a08937248e35dc0588941126e24b407b893f0c7a13c418b893d219a1eec3dc86fd1ece10044998459099206340d58929233612942aa8505127612c430c810d230e24aa0d5c401126602c44a0893709e224b418b90cd0f723d9c3de87410b9203dc49f82a9125652fc837893b121e0c0493c892f03560f1492892c10ab224e2200c0b1128224dc278892d062e43343de87410f7217246f68ff901ee24fc92384530c36434437a892f12521384212890f0b5a0a246bc85e30116146a0a9c459099220cc0c684b3057e4a9207ec3151c6902c62879561016219e420040b18a1e524c49a89370a1e03f4058830f0a0e24b449582a50c76491c49e8679127e45bc2d4878929d643e4a7687ad09aa15f48a7893b072a45ec40585570c4a139c2ef84350add03f62838f92816324d4287830f0a0e05ac496892b054a491c3e687c9127a19e449f916f0b521beca7594ed22821e9c2c182290456054c80b8f5709ae24c422485f308ae220c342867f058e04340c986b50d4e461c07e80b11252372415f8dac8a3b4e6c90e450f925a4bb419b893502b6129471a446b89de114c80384bb231e11aa27ec679299d13ae15d84d388ea0632263c60908ea0b3223bc55b08ed12fe18e89d0895b12b44d644bda87a25f2256c9cd12121d3c4bc44a9a1b20a2480844a5829e054447a4477876656fa1f6c22f09490f7e1f683df031d04d6a1e897d026a307a237c17d12fa0c444b440d58d6e0a9406a44438c1e18346374441862e1aca21ecbb7180a0c4431c8c41176e2c6c6028c73078a16ac141953c88631724aac4427a3e6) (ReplayFast.packedGroup 6 0x454ca12871b03d1002e60087ad0c1e16a4a3894ed15be08841518adb021e1894005415798021e9c7c287af0e6a1eb43078289050616a431d82a5226640c48a182210afa08ac1148157164a29a4151940716122b4421b852109b638aa0abc6fd02d618848a782e1089a11442278837163e1a043c582a30d8a501c0048156831318ec02d8ae31672300430782a50f5a453c2268b2a80af03a41448283004600cc28485d70b22062402b8a5b21f62b9c0878adb1ede1312087d23b0f5e1eb43a086f92052155c3199153244a0b8c0878ac480af0a0c2eb8677061e015c2c8863f054a06f410fc1ab0b5219243d787a7068e1d047c282e320621714319857d0aae177c21b8b06837b16a41e585bb031e08840de41898a462caa0c3c5a90c76172c1138313030e19142f585ef079214f4053870d0e821deca3f83c31fd1061e11385cb0c761ebc3d386f10e823e149c0947f0bf2029c21a942a81d300cc28485d70cee0c3c13740578b52486438b40338046175c019800100ae0f3418781870b96089c14180e903120a9410f89c713464ff492c862303ba0b8c37f421f8506077ca0493e28313008c1e6818701d2259a0c3c189079a0c3c019802315d60a940c381aa83d3213c0134189806602fa0c3c1871651015e28485d70cee0c3c0198023017e015c0748aeb16520a940c3c831166503a6187828306921c5c7b3907f28a22f3202bc93f12ce270411382830b4e1ffc4e3877f0e1a41fa019c0570e0a0c3c28485d7004618fc1b580e90796213c08d818906fe0e3c01981870b8605dc0c7822f114a06c404284c928022d542e1818f04420bdc386877703d2505c1418b4b168a171ca3341e99cde093c1de84e72915061e14990ab061239ba019c189071e14242eb80e907960dac31f801d0066064c8558187095606c41828e6e836322f40c641878c7e175c07483cb032642ac0c341938b8608b40c741878bae18fc07483cb006639e4284818680670a4c1278033077a54e20c4c5090bae19c4074884f07960dac382863f2b1a33b443f8193096a12dc04286250c52120c44f8177052642ac10f818f07e23c1208dd4bf1ffa0e541c681e92682046c84840e98a120dac2eb867100ae1c14187848b004605ac074837d09c60bac15394bf1ffa45ec31284b50326062408d887301ca07ac1d89587017206c48558e431e263c5c6e3839b06a2156a153c4e306fa508c66582a7076e0d7c156838b16962c345a285c724810ab621a8437055a312a1c5c2270b9615e42f183c30f0e10cc375873885d714242eb80e909c6015c1be8705061e008c1ca838b054e0d7c175921d076e0eac1568227195e2f3441f8ca8876f2f5459e8cbf036632e2156cccb28460eac11382ad1756314c41f8c548757182c586882516890d7e0ed8283167a2d2c3058b0d168a0f142ac848e85d714242eb80e9072a0a9c02b837d09c618fc1af83ab03ea02f417543ab8c7e09d21afcf1b010a3c12153c43d18c103a628480570b2211644058d0d09d2120202bc705061e14242eb80230c7e0a9c1af82a5051a0dac151805703e6202c441837f071e043407483ed256623041db93430b8e1884066922515aa155c8c3903b0a850dae020804710e1015e31f85d70a1219c4153836b051a07340f8835f00460a8c27183bb076e0eac02b8b32876f32fc5a586151711015e22682a3051a07340f883ab161a015c49f43ab83c239921b5c28d11463184151843c86bf0a9c2eb835f21f62f821afc02315d614242eb8bcd054e18fc28c886917aa0a8c5d585ab05590a8e1e5884f05464aca153c2a700450ab621b83c50af10a9e8558705061e0a3415682a717c24abc55f42ad95d64abc53642a78f6a29ec5e689670d8e419c6d142a3839a08bc116848311490a361ca910683f7170c0c741bda9b219220bbc5c3031e08bc151402786e244c425381d106d6009c45e80e1059d008e0bb83cd061e175c31f802303f61b7c0de828304de2e7c146871904150a3614185cb0e824534a888a8917ee43ec1e585c3185e063c2d383aa837b1b7c00482af0a123e4c2eb8aff15b220b4414863524761e9c3d887b30d161a34a1883470692297417182e905ce0a3487d813f15f2155c312860d0a56551c1ae82ad15de10dc3b5835f2ada145434984c3091a1b6c0de8491054d0ab636f85d30a12175c31f83cb109e170c2fd818f15e62bd4116903918462bc48ea83ec83f705dc01180090a120f3418785c703f62bfc56c85a90c4248ec3d787b30eee1d043469431068e297417182ad0aae150c2ef902906fe10d46768aee855b00248a9863315f2000404284c90ab2139c79941fb850607ec137d011247507ee141853f173e07840d98c2f03be155c8a9830905260ab477641df8c420a0c816853b0eea15dc1db4023804625ea0d9d3b30e5a20f209fd17b000218ca05ac77f0dbd008e01180b4819b18840f08700816b25140d580cd12a9008e31f813f0046025e03981f2804704fc2d483cd061e06ac011896d1dc248d2011c2830a123e4c31f802d0c4a18a42a8917b0dbe0ab405a80970046006c07081b2816b183c2068b9122a607841498eec812f14247c9862522f61b7c2a88629005a0a0c2e585a9061e175c31f94eb23b21ebc2ac86f10e8251fc21a81df03f6029c0c980b504de025c45e8ab703920b2a2fdc82f0916)))) (q (q (q (ReplayFast.packedGroup 6 0x149404780b315fa008c59d88631615023e0478c028167002c01980570a12175c01780790092421c3d786f10f5a11343068c1d0e0a0c3c31f93cd111630944318bf50796213c08d86df0c42453c36b80b3053a05dc0c6407998362cc406a8c5e809300bc2848057183a00cc00580490e0a0c3c03c85d70ce202ec6018c2d17ea183c22693f50b66439c1e286df0f5a1ac48d28a8707762d9a05dc0d5019a0a34637407995fa2c645a182a50c1e11349fa85730c422d22024c02f00ae1c1418785090bae00cc005884f0236012457e8b1916920a94307844d238901262eb8509109e0f2c0178057183a1c141878033001618fc08d836b0092110c6168c6f19920a94113844d00f10126427811b07960a8c2dd83710526063c110953500921b7c638919d1579012631080b304f601243da84a7029a2d9a059ca8715360a94307844d0ae501260f0862104f614ec7768557093d00be28485d700ae19c460e8705061e00cc005863f169a30e44748be518ea32c411382a5089a00bc66793f519a6146431081e1274a2e2c02482a321561ed2024cc5707760f143708ac0805f330c63a8cb1089a0c3c292861301660f0c1e5940309c6315c1b085b1017600bc7a1850d0372426c02440bb8d3635a4310855729f902ce5a6807919a6046c1ca80b3086501e62e7862103c24cec8a7837f0dde09da02bc0330016015c9fa8079169a30e45f28c9718ea333c31d82a50c46112c28b86130f321c2c83f40798066015c28493f5001601e45ce8c111806309461686230c9612eca6d90fd0f5a1ec45fa87450d160f2c24c8f7f06fe10d492140798066015c9fa800b011e01e45938bc3279a324203cc033079a015c28493f50016110c1c6830f06d6175c31f844b01762f4c5748bd90976089c2d790fd102a162468e8ba916a60a7407883cb109e129c03c40bb8896110c84140578066002c02b8b4d1872239c4718be5192e334c63a8c95089607842e78519054a18ec83f881d0f6a1c3438582e705d20a043bb8799205a151c30983810ac5015e019800b00ae033405d8b2717860356a969170819b2ed46388b19279a41fc40e87b518de1c34172827b0eee2dc4a1c8a9a8177183c225908317a642c42778bca80f30b3416781b906ea08e453c40579822300c612864b216101562e78883101604341bf80cc8067002c0198cc3001600cc5f28b4d1872272c83f8f850e2a1c3c3648ff9001223a49d385d70c7e1b1c1a48ac100aa315c1e5819301d2076c11792e7052e325c42481b080ab002c4e58c3907aa076c27492e7029e325c0b280f1106500ce00580331836015402b405b8b9e033202bc00b18362fd431f89790012015c89284e9182207cc930883280af002c6124055801600cc612800b00662bf45ce831900aa25e40048f6f20262a1a02ac00b00662bf45ce83190bae18fc61690870f661a3402a80e90d8e2a1a02ac00b00662e7457e8c2d210e1ecc346860d07960c6444585d70c7e25e400486c7150e064c1178297036206344248c23053a304464a88408067002c019831300aa4f3483f870d207a1ddc3d98057102a016c01389bf2186445c2ab902d1389016e65386c31ede2e0202bd07f207a1ecc8c68c49004e02ea02ac00b1796002c0198c35029e2592019c00b15d224f4598802786220a942e2814f0bf9008e1528b430c1a16bca76805501a9002e28485d7004600cc2d4800b00ae19dc187802715c62cdc59582a50c1a43e40a78936804f14242eb8677061e009c011803300ae16a431f805b035609bc324810f03e60a243d3829d1f0a01e2087c5a904de192414487a7202e3e1403c82a515c24b9c56f407985f20bdc0a7822101d2298a02dc5090bae19dc18780270b22008c019805724761e9c3d990171f0a1a3410f8ae10726053c0d540278bae14240118033004e015e141818680ab088407440278a12175c33b830f006609bc28485d70cee0c3c1b5800b0066008c2d4863f0512009c58a8add14be016c3069087054a45bc3d787ad0f4e43e43c487350df23e140a19031044215f42c180e9160610dc1ed83dd0bbe022c2ab85590a52425c58b91d700f215345648b0f072201540d840278a12175c33b830f0066008c2d48c010f5e1e9c3a08f85004e2b8c0c490310afa01e4a318b20804f00cc0118c010f4e3e1480b87ad0e8a1c9430782890a12175c33b830f0016009c02b8ae514b6043c56d886315c1043e29f85d702d618fc1e5819301d2107c1108ae105ee2a8c97385f508d5015e60087a71f0a1ebc3a085a90a12175c31f9031226608842be858300f21e3c074805680f345ec08d83950aae02cc43640578f5e1cd42d4810e804f00cc0118c010f4e3e143d787410eda1eb430782890bae002c2d4863b0c7e009c15290310442015c0748078821f100459183612a0101e60878b411612218c03c410f8c1e453c2268b2d160e15643b540e9879607ea02bc28914d2453c226878a804f2b9452d8ae7247a171c2ac835d06c2177c56d84350b860caa005c033004614242eb863f01d20a0c1448057250a0c3c7c993f506d6062400585a915ba297c58b82a5004e2c0c21b923b0f5e1cd43a0852109b640a2013c5bd0796213c0c9818f044208bc17b8027207a2b243d9920e80170a24141827902ae296c57381cd03e2002c14e82a11dde3f14562913103a2) (ReplayFast.packedGroup 6 0xa2421b80bb1e1235bc79841cd862a50c20dec4270b4506d662f8b11050619e47c98e7f0a0e0a4c00082330c6219542cc8bfa83630a8418b958f0565049e3f18bae811f0e5404740838b2e163c0658082810b06d4093890b010a24340d887a71ea2559c47c41278356049c47b8085121a06d447d806d854201b20dac0850385049e2c081b511e60c04042890d0c6e24242e488fb261606ac113828311f218749f382a50f7a1bc43a082712a22078447e890724f211c447f8901120a184c09341b7a3da08ea0dac5810466021448681b511fa24242e482892a221e1c7a893e711f106d647985bf036e13840da8908836f23cc0db88ff0b0223ec042890d12024ab447c41b7836e16b448441b7921217a42f68085121a172414481b7036a06f427088ff1202070c309910f203a241437287870f723fcc7fb855709ae14dc2c1924c837b0a242f48085121a472c0e18160836f021448685bf11fa0f5c47d41b5810a243447d85f307ae23f20d8c1b1231a23f20d8c785210e23cc48281b11ede45c447f41b1a29223da0d2c2a505ed02160d588fb010a242c4758908810b242433c8f93010a147c31881ab05c60a0c73f82930efa12f2042c6790c7e063414e81a50b0e195c0d5808501660b8c46a88fa834b19e48564015802a06c20c9c0150545062600a83ec82f700542c54165802a06d2038c01500e1056600a81ea821f00542414105802a0c92078c015094d039600a93ec814300541f34087802a22f2039c015204901a600a889e80a700541e74051802a0a5a027c01500d101360268dbb036d01361f08e10808f18fc0f984e68087010450985810cf255a40008a071412010c502804589763b3a021d0b90296280a020c9e711d6280200cc14f0b5219243d390171f0a0e4a00bc679004500560208047008a10ac00a85090672010c00ac04f002a19e402940158032142c0398019021e05ec0268045101a00040278047002e00540208051104e175c07881590cae02843fe8437016621d46ca404f80a6175c02740538032142a027c04f008a03c4274404f80e60064087817b101a20040228335000204140c48669086e03c43fe4019821e013c026805100a6006404388130ff6043c2c0807302ce200a043c045008e010407240198a06011400b8015003201040434045834a154c2df81bd009a0f2c31e8073002e005402284150a0a056420d82d7032605941ad8f60808b06942a985bf037a01140878017002a4fcc297880d0006196c0ac8164837b043c0e6804d00a61fdc400880d009e01440de881300e605ec27a93c2839b0114021c04f009a0104021805100a62aec0cd41bd834a011427e41a5821e01cc027804d00a2014c0de81a511da232444588e9101a2aec45b81d309e2053c0f18571203d06960de81db11e2172444781cd008a07a40d281430bcd07a6039850511563b9445c41db839a16a400b801502be074e0228435021e01cc0d284ed0a0a1ea40bd41cd809a014c0de810f009e014440888130ff616a438387f6837b043c039802306d6140c406858110221fec40188010b5244849734045809e013402880531576005403981d320c206f4087804d008a005c020804300a2154c0e690791d3e47948278ecf0e460a646c041d3837a154c76a81cd808e010433d866d10fd06f6039804d002a01440de85530b7e059421290d30cb61c9c14d8355058a010c020810f008a091a0b2c073002a41842708164837b01cc0048336832701cc3ed8e9907e634ca087c10f02d6422c0b58041008636720a6c3e90745043e00a801702d605640208043021e05340bc4189808e010c4218f48821f05ac0208043021d061e14f82cc82f700442c041779fde38ca0b2c2d7049505862e48ce682af106c28541079ebe197a082c04700860dea078c0470082074a06ac7872a2101ce06a87ed02ae01cc8bf810701aa23143f640738faa03c43f8861d0f8e055c083830f0fd64f9c14485ad279e1f0469487d30d1a155c2ba8073070e03543f6804f002e00640288cf3059604140ea937d0b7211fc29a41578fb2041c06a87ed009e013402880530faa055c3e383010fa20b9419c85d30fd220740d541578faa1f64837870d207a1bc43e081570ba61fa436b81aa82af1f543f893e70fd50536336816c820f041c3e193f329ce050c3ef814d0a121fc20a6c5050356535c3ee41078082010c083817881ab03c43f58641035619ec06a410fa1161e42083c16b211503c63f585d30fd206ac3ec87f50fa9035602680510506487a068c197011103363109054817719e405980851d3d02ce33c8630811f1754a2f917b07823ff4108808f13e604e40348625051a132405984450e3a3de49198d870ff20f4c29981b10aa902ce21493dd0b3a09b2047d17b07823ff410885d528be023c0348625051a18ac01684a108b21824300848b093a0344222871d019e21cc9c98265051e3ec4271817b0596041c0b0408f8942424203cc1f308b2161202bc27b124501263ce8b2680670a0c0d5402faac6008e28485d70c7e002c01980570e0a0c3c0178023173a2ba45da8bcb044e183c5e98d6d22e21ebc3d386f11f0a0bdc14e82c7009216cc431873d17b24fd45ef404995d221940b58ba90796213c0bb811b14f22f7c13d8e450b9e400a011c02f00ae1c1418785d70066002c31f80790092)) (q (ReplayFast.packedGroup 6 0x160203ec16100fa32820b0cb3b001603140b080bb0b02056c0d9830f018a00645e3836728e506ce0a280fc82c302ec2c08b3d0cf2146a05dc0bb1676002c0628ae30622076c59e8019165502ee05d8c25018a00245e9907f0e1a1ddc0b081b704fe0a0446188c717a61df466181b3197a207431093cd205a415417483a083671df46618bd308e206ca0dbcbd30f6a32f401a867908e2330c0d9d3cd196d05865e9907f1f0a1c5418981fc8177031400480bb002e05820bec2931e1d05861418035294a39fc36f8b97061e0a4c0ef81b30aae454c61040bb818a008c0b08f850e2a0c4c141834505c602ea0b0d07f28a22f1a062c2df0b1a008c042915b035625cc17d903d0f66074c91d89b68167046485140a38cf23b5202fc0a31ece4f9c2e48955062e40540d584b1263e259c4a1805f09e202ca051d3e70b921e24062821f03560c8414180a30a9e1792062c0c50b9202147a780b2818b4f9c2e480b320ee256c06294bd035503169f384350c32258c282839527ba046a059d3e712b901ae03081610166155c0fb81ab106a256c378832100d61e040ee80c482c301840be85692aaa1ef437886e70b5a0a2430d84f502c206ac030817d0ad210dc2d682890b920c84111823c82fb05ac14482330cba06ac056c293067e08ba030c65d051202cc2ab8061010a0c8c0568fff0f821a340be861905be0d2c1718633097228720bec3872b4902b603080850166155c8bd89b50646143a030c0b30aae45ec03082390f821a342ba86de80c3141411c87bd0b921bc40568061035502b611c87bd0e8205f42e4902f086a1bc414481ab044609cc053927704721ef43738619016615640b585570b5a0a244b0895f0a6e257405681b6847306ac2e480b30aae0c848bd80a2843f256ca6a895c83a70b7c4dc40b38b5a0a2497880b30f0e3d440d583210f5607742e48ffd014502ce3c38f51035652f430d81d281632684059821f12de268c11c80b112b502ce10f89a50cf226840d582830166168a10fc9a1043e25bc4a3831709be256a059c77d128e0004059859912dd08e62d4958a816326947c2907f016108be7438084845b11d474c421f92de07844d1904b12b507864b785c91336074c0fb87b912b61bc43a08f67035641bc015828312320784a888425133e1294270847113162664865899c83ef1ef40e9d3e712b5073e2858ed882170da40c440f593620e9c0e781d303ee25f431e800901ea0cfc085886b1bbd074e5c68ad7170e254c00489ff03ee45a43ab868d28ad073638a81cc839f07dc0e9821f0012053c4ff82a1039e1bdc2f8882a843f254c4e682a112d20b9446a81aa83a705ac0ad815103a5073e80b8f85288a073a0fbcc07132e00240a7815b1462301c0e9c33b01f907462ee834c839f1134a3a41cb912e39fa0c9c31d1ef64f9a0abc5c9078a073c30240ad89e210dc0b04059811a0164650408d89e213fc2c0408b83a6140203cc94512de025c4b64045886e144c3db875c8027141c056400b95fa2bd40058b0115ee022c579804509e2004c57f850500f21164264927b247653ec36f407980262bfc57b800b160213c457881cb0861004e57b800b160213c403c81cb0026442203cc08b15e6011457b800b160213c4282863d00f211dc19c88091e7a299c2708aee8027022c579804515ee002c58084f10b920234282863d055e2bc40ab8aef0796072c86691b91bda1f0421a843908761a2c34691190a221b7c260861903ee2be4a188a5d084a074489881930602004a0fbc7410eee1db42d3861324e215647f888590a59072e00583b31601055e39881cf15f1023626280448117002c5808af715fa55543df868b0f7a1b9c2e481ab011a2bfc022800909ea1bcc289851115de10d425d8af108fa49e457a808b060243a452e858303ed02360058b0115ee236457e4045808a002c285800b1602087c4f48af515ee37b47fc808d15e245a40d5408d93d2011457a800b1602087c04680ad82b6106a046cb0115ee37b47fc8aff1fda06aa022c00b16022bd44f484ff0089002e00587052ad2008c19b404582b6055a005caf715ea0234416882915e613bc2298afd008a19e457f800b0b5227a43d4843b087206ac137923b028e0a2c05687b082af2bec0d5404595fa00045798af702ae0114578415783962bbcab089e915fa2bd457b8af32172055c91d8afe83972bf457a8af702962bca046c08d15b1055e3d3901725ca051c058408d861e524c18d89e880c7002419d8063011a055c5d08145062a46120abc00910a20cec26a408d801228544ff8a23287a0232031c0090676072c116832302b638d48ad814700c6055c093422d8012166a0e5c5c900120cec0e5844d045a15fa0e5c0090676072c19184d48397002450481cb13f508b63f28f4e84570cf48c2421f84c21d42108c43709e6144c66a916283f717242788437237107aeacb8cb309de32620f4c67922fd076e283955683a7002436e41cf878a10dc96041b58ada073c29b412783b626340e98a2b0012049c1808a9718be06d40f48c6283a726345fd812702d605140ad8e410ca238ea0dac1b5145619e45fd84691319049e0e98c6318be049c1418b10824f2fec18b8349024e1c520f4c5c917f6078e18b82250d55074e19381d303b731845fd8c5f11d62c420e9c67920e245fc62f8c3f152e) (ReplayFast.packedGroup 6 0x1ac48a4195864612fa0a2c30119e5049660b831513523e8c81e87c1028a05ac0ad8c9d194e049472086791955061e19c84771d25061632386490bda17bc2bb81bb05f9033e282802f1ca20ce423b80ce82ff09a421390ab0c0e01220b0c0151b7905063c8814082a70ea49cf4141833a021209ec2b7031904ee15d84d3282104de31481868267109c5378773009100ce0198916825704ac60b8145147d04ae0a3814f143504a65ec8041979204ac506804117b6205c09440418082047c5ee8503177e2f440a58ba7000219e485c8ecf09762eca095c11f005e2f72020c11f17ba3e4c020867917b501065e4811f17ba01042d4812982de2e62092c3231505047e5e88bc909e24f0c572411b80be26fa08bc3171225045623a812082070024011410182060a2401840e186f249e41bb40cf9d4a3a8c75440339246033c493863f01b60f2c2eb80330b760dcc08081c68067033c493802f010a031431f80e101b6247c08a8925210e00cc3d385570b42405c2a6917b123204fc9728137028642342118ce2822b033c4938679217100ce672891f124e0314843852b0f5e1e9c1ae8741202e164487a89190f1a15ec01985e0819f038406784f10189033e006891f019e24943068923235a3f4a067c0cf0bd20452067c0cf123e145c49192790c7a038406d805f0f760c0c084891303c2114c0478910822b17bc48991df0355033e06d80ce821307cc15f883282030ed420340e1816e26b400689a901ce26c433c89af0c1a0fec3d9868d01c1039e4d6806b123503864ae891b0512239406ec02f0109036e27083090526015c73740a98c3602a2006d1170019032e08680a70309008e4a2894f0046254c02f87b91ece06ac83f894280472524065894f0cf225442d48023010a05bc4a240cb9286558404280cb128e044c31f82ef1c41032e98d867912921c141878951004602144a280c5035614e44a140c79d4a384424a8ea08177142c06140b7852639fc02bc1ab0066015a047c63b03b101265308048808300bc020408387960f42021c02f008501de05d80be80d3023c93d406781020862014c35b0749006e08f812508c2039c1634015802a48ac68b80150052065474c801b017e0e2409c93252696170c06e856e803700549928e99001200a4033819517c601dc00d860900d20b3c9e982f1018e046c0f8401b802a3a64004801b264a09440c682b70579019e0049301057e04ea014c01b0052019c00a93251d3209249a585c305b1019e00d819e805318fc23b8d4c80370054915802f0671005671d8f611d32345c0b08015082e019c2458e99002a006c74580b71d9a04cc7b08d171326386c01d8ec508463af425981410462040416480651caa00a41008eb3073a1c242b38d9880cf005400d8199081e142a014c3571129005674580b71d9a04cc7b0801b1a2e264c70d80db1d323b4467181090926045c76286bf0e5604a46cc802908263af41cf801500ce0efc69e8114802b032c4c98ce3088e10640eb838307be0d3c040808300120afc00a80e104c6118a094c993082612d208aced302520822084ce1b1da2338c1b140318812541460d401b9ec23a6400d92a5057e4c0468b813a80373a6400d8f61016e3b3408480311b3104261078874816f3a6468b82591ec100c67b0801b1d323a2c0188e1b01b6079475381150d7204ac01d85671d8a032c20282bc806308041028e55006239e200dc01b1ec23a6473282c51d1602dc16a8ea6816f04247b0801b1d320b2472a82c51d16080415f8d17016e386c980813b83e64a7205bc16b055e02da084cf6100363a641628e8b0592395410082af22aa079470d81af016f036c360401b9ec200249528e991a2e079470d80b700ba04f409d801b1d9a3a2c08481af02fe054c211811882ff281c24984951da2108c75e40b79ec2345c121401b8036002405b41039502053c0a289da820311640fa4071a326139a006d0c302020dcc0068601090a0f043018593019e13842dd9295079618ac98884d10132013ca4b80c7085a4d7ca2683090599003608080cf09c201c4032805d001a03c4268824d0612131a006c07100ba040406784e10b760dcc94a90c31eda49fc0f7929b001a007439382952622525c045840b04aa040c00493c502c5040e0d5808b061a09aa038c101019e13842dd8373252a430c7b68099292e4c94038944d03de003400e929926224d7c215850b00120c3473781ab03ce09f440d8925124e1c1c489407186e616ec861929500e202661df8445009d01c6861856b06e616eca4b8f6d0392040494a90c3009e026403880510c4a0bd474f4101819e13842dd8373252a430c08183bf088a013c080817f061634220bfcf6d21860efc2dd8373252a1114027810106b2134a006c3cb0c7e175c0064103819e11d42dd8373252a3db4a4b817f02060b041638373019e3db42dd9295292e05fc08184e10cf62b3a0bfc05d02021e8439340cf8b760dcc94a90c30796101c81380cf0e4e0efcadd801d09a24fa4080848882c304ec162824280fb022484e4055aad202ec2c080c500aa051c651817f1941015602a84e700fa330c6518161017616040628283063e4c6c9fc8ea71cf219b48cb82911fc2504a02ac07d1986058405d85810c7e11640f98591053a0c7c5ea8503013e015465f407d80fa05fe0b080bb02fe))) (q (q (ReplayFast.packedGroup 6 0x3fe43df84f10e624034020405f818e45ec2ab83171042017a063c31d178502ee22694f91ff21efc278865d08ca16e40ab902b0d3210fa02bc0570147119427280a2816f13cc0c181cc81170894144903105ba1c340dc87411fae155c3b7406d887215742ef405f8072247c08f8c2c801f014c33c846f0072003c01e80e6801f014c33c80c5001e015c8688ff91bda052c4e64057807201b2007c00f0c360314277803900ae3dec331400f80a6017c2458039139a249c144808b016e02ec7528039001d02ee7878f0d0ca218a424340b78072036c753408b8072249c4e68289018a017c25d899701b605f2041c033122901b60cc898680c700e4149405f807a0ce2029c039016d00f601c8679016d00e608c833908ee077c02f803902b6050c08c808b0206002405881ab007a535c1c28453037625f201ec9b100da25c201cc119067200f408c803900a6020c02f8119055e022c0318ea70ca23cb2031c11908dd014e01e803900a60434031408388de3aaa031c1ab00be02c408c82af01160e140ce80630c36198c03687bb0dfa461c4aa4063850604640e440538232017c285803d00720abc04585c10c7a066c05382d9035608841c2819d05064e0437686f11ece1ef498f917312f900e601c803d8232017c0f080090a16022c07540398046014c03181452602020c01e8039033d020e08c83388073014c08c805f0a16018c0a293010072066c041939b232e083431940838602121a031c05f016200e408c863d08de0fbc031850b0672066c21180c680c7046419c819f0079014e180842500be170431e84e12a0e018c1f7808308ba11cc02940838c7a109403184eb00be0fbc17982f10232020c0a092f50a15020e31e818d00725684088939b22f9018e18085c1084a1384a83805f028a11fc07f929d00a7046419c803d033e05940cd403d8232017c05d80848073014c09b8629038600e4011842508f6051201cc05f0232014c36e80c5097202c401c803d086e018c30d937080c7017c08c86dd018a1d344d8403d80be02c40628119010500e60e181370c4a014c01c8987218606ba01cc03d0372017c02980b10232076401c85ed08a626c44b881b105ca257201cc05300be018c0e181370c4a046436e80390236430c0f281aa8073017c05881d900721a7ca5181aa8073031408c897112fa00e44aa41d98232186c92a411b8232046c4e141af80be02c408c89cd135a25e44df861b08de114c1fa4083939a26b43488978807b04dc31e82af068618a408c805303560e140ce803d05060ce4103403d80a604dc03181ab033a194431e82af0686070c314805f02321b742e0825104820764285816b05b200f40d781e5010602aa0d7c0c507aa10dc28e8396833b017c08c86dd03c500f60d5805f02321b7411982670a3a07940ce8397035e00f41ec41e583ce26220ecc11900a606ac1c281370c7a0abc1a1862900be1b7419c832e80c7046402981370c5218940e185c10cb611e40d58385254e18f4236818d055e0d0c0ec8063042647f20ecc119026e18a40d041c380be3e1c55c829900a604dc314863d04ea0514011805f02321b740e183391a5d070e02f863d04ea170408c81c30cb6014c05881e503b1079e036896a83cb046402f850b026e18a4029863d035611bc09c83390506066c16d8206838704dc31486510385078e4e6806d12f1070e08c81a18672121a09bc11900a6047623783391d55014e08c805f00a64ebc0458009039d014e08e811900be18f431481a1084a0c0409b84e10c120aac154827500a604e41aa82d3026a096c04d83f9010e236c091c4211d85047608c805f0c7a04740d08425060204dc27282ab09a211ec091835526964bd409a41a18232017c04580090a16024a08ec119275e00242d241198cf2468a07ac5d701d1018e19c8a7680bf07840318505023255a4081800900be182407a84af096e00b408e917f268611bc19c862914ed03d60f0956900c6141402f80f50c7a0ee476140f5871e018c282956900be07842e0863d023a06241dc8339042a0682031c06301ea04d619d886b1d2503d60f4806380c64c6c2d240638cf2194409a405faad218f40f981e100c6002408180f5024e185c4d681e10012040c31e818d089226c402f895d0f720c7430e86f512e103d60f0800901ea07840818009018a18f4278846f1bda070c7fc899512da17244ac83ad031a160c22484d68387113406284f11bda199c6bf8ff90f72135c7b385831546255209ac33b10d63a9a031c15b03c20cec4358e35026a078c03181c3278606aa0f1c86b045600c42564111a75e0c0431e88cf04be0d5408841e1a75e19e423b833903bf0c04749400f9f0e003a0edc2b70c6106de4d081b7134904e609c838883b327344bc8683132907264be873312d102b60d58057015906ce220946a824b1e9c0c2411f8512064c094411b823e0c040048103023625d43dc8f670391047e08f891f060206cc0928b63184213e422f8128824b047c48f830103661d3c09241b38b02021450d81670365047e2e4811f03c6286a08fcf710c3a047a06ac5c726fe03520e3c67904660abc0e341d786524ef47b4877083a711941ae86a316c9072698f81aa838f0c0c74f41bb85423ed20dbc06b123106ce51f8125824a2dfa073c0e7136106be41c8da0833b369479341999312) (ReplayFast.packedGroup 6 0x5522079c233001d036e01a8ed481af13cc662403980c20a94035401380360644009401b81fe036c06b86690cda189c07c86090c7e0bc4171801b02b600d4079847521860b4401c81d5035a07b2079c0f30232025402080e5044a0a241889434823303cc4ab87b30d1a0d1c4568289069903ce5088a2f0116287c4f082532339006e179801b02b6071206dc0d70c7e18a40c6813d057600d405d928d092e036a06bc0d7079600d206bc6690c7e035c08c813c81af035c334863f01e6046605d803508ba116c2e18189031d03ce31f8629031a07e415d82ab017600d4242836903124a4a06bc6690c7e18a406b825b01e6063415d811781764a3401a40f38c12044416840219b2a04bc0b1401d803a00840794007800e05fa023c007008d038e00380e2822b001c5074111800e4992087c0072a3d0426003942c8207001ca0a4101800e505a07fc0070cf503e6003830881db001c5cf40eb800e28e2073c00713ed03960038a1281c3001c66140df800e26ba06ac00712cd034e003897a819f001c4e540bb800e139a05bc007190102ce0038cc6815b001c52b40a3800e2baa04bc00717d102560038a208127001c528408b800e294a044c007193501fe0038c3c80e3001c64b406b800e2f92031c00719b101860038c3880bf001c65a4057800e32c2029c0071451012e0038bf68083001c4f1403f800e293201ec007060d00e63ed8084806f15045204035800e13a200fca7914b629d400388eb14f5004e0039328801f201c003c03d02b600bc0078ed5000e00f40ad8039052639e4537842709e2024c0c884771d4d003e003803d02b6004c06f91e5007e0104326800f0096007c93c803511961044067401f867200f4009804123ea00e47a684e5006e001c0a1801e809700f423a84e5006e1aea00fc477003d010601f803d0026037c8f2807108ea18f40908630807f00f400980df23ca194499886308027004c01ac007007a050c01c829308ee0ce400fc1331ce1004e003803d0286004c01c863d003e061c3288631027a112401a889908ee0ce47388a6f1dc6109a01ac63d0026061c00f865103b600f40ad80ed02be01fc2a2800710b6062c96d81c10069007e01e8013000e1c4c0ad8039005a132404a862509ca193431482d3003e0fac26e8e6f0a0a024c53784f1084d007e009802d007a18f42a284cb01da057c03f801f007200fc07081b5021e0a4c0694007800e00f4389815b007218f400885450082012c02b80530ca20d9201bc4e10ca200f4009863d0b7e0dbc2a280ed003e056c8f2813b260218cc01b803f24060b2c28291c080a716fc31e80ed0072039402988991cf1015e01c94b88097012c2728039052652e473c4053805a3a62025c007007a056c00880130c7a13240f984591196012c31982bb057242647eb8d0c8097001c01e815b0022132400f80130c7a012c08490f526fa497a025c0410c4e00e4328829303410106003803d02b6004400f80130c7a3b5404a862d0c62010485c81f3022a076c8de8f8d24bd01060098007007a056c00880950c620bcc316821d1daa18f4076815f00fe151427285bf0a0a0264a4b842b075e00e422282932a2900f6031803d1cde072c01ec007007200f4025804102ed012e0258039150e09ec005403d800e00e40258ed5007a2a1c4428c1b184a0a1c142827b191e05840808147261e1aa433c8c3b034e13c47688ea71bda065c3458e1b0a22054c289403d9daa00e401e84268097012c6478e4080970a0c0058007007201060a78426807b33e40034035a556219c0254013800e002401c830302b638cc0808364801f18f41764007807a001c00780391232001c01c891b018a01040098007007218f401a8083122e07cc02992fd03f60552029c039000e245c01980831246055c28280b2806b004c0038039022e244c278844d1bda3fe426b85830af60eb44884013800e00e44934007806a001c0078013131655a44cb401380a6004c0e3802280a700d44be8035001e269422c89b10c72004c06280390c7a089418192791312273402f83c50b6e0a2404280d50aaa2722009c035001e00e431e8013134a014c06d810924f1014e00980350c7a003c4d2805302aa07ca029c013006a26242db89b1078a003c4d284590c7203141448053044a084406a808513921324a844053802600d431e800f012e2692009c00f0162004caab40358cba00d402980c500d6008c278845f12c9014e00780b100d605542ca80c5000e049c278896d03ae2562003c0c500a619e401a800f007206dc02b800701120184278897903ae2592044c16b07aa27344be8289044a11bc4b481a50e1a1b9c37893ef23da167c0d54057800e015c2df8085001e18f4058815b051e022419b86a480bf25f405b89cc80af19e4020c0390159001e0038041007219e40de4041800e00d601c80e6800f015c0628041000e028c4e68289139216dc1e2863901aa0894111800a800f015c0628041001e001c01a8c13178a3264112906f0e1a022c2ec8c92806b003c02b80c5000e010423280351386017c61d8be720de45ec41d870c80bf0f1421b854f091d00d62dc8698800f11941e2844d0cf2431c82191130b7213b426b80070eae04a481e805f006a0cda02fd06f1819010600780bb00821134a7c8ff90f7e13c435e805f0cba03e2020c44d29f2)) (q (ReplayFast.packedGroup 6 0x3e1401c80f7169e514404f4045808a015c0178a1e808b03fc232804480af0164029805709e613b434380b11359016623280ba80af05ac02b833b08ca015c05d957080af015c23280bb1d4d015e0b5919880a700e430780530b0201dc66280911849014e062846502d6328405d911a806303ec01880c9004500c607d8023001200c401e8e328097064433494ce8073038402b80cf0072018c0b38060807300bc067806100ae053c02980390116056c02580791c7600b401e81db008d014e029810f00c5014e02b802f011613cc070404b811638f433680fd00c100e6035804b00c601c403083290072015c17f80ce8097012c017808a809701c407084f700c2126c067404983e6011605d8ed48083016465980d714a900ae01580ac800f001c020403f9f1e0492015c5810092040c02287410116039c2e5951100a600fc3bb86f10c7e175c1e580f5012a00ac2cf81dd014e4ff4049804b0aae179421a842d01b60dfc11a80ea809716ec29b823f06ea39ba024c03f020601143a0808b01ce172ca8880530b761b9c020884d0aae14dc0dc8792807f040c02287410de2022c07385cb007e169c41e85e10126155ca1b81dd00560252022c71901ce022c10580e48067009c042401f8176023a006c72f0345001e00380bb01f23a62003c00701f204d2003c045001a001c55080dd0c0e2a3c2328ab324761e9c80b812d0065001e06e800d09e6001c3ab87b30e3d001e34686d3008a03740068465003e0c6c47280070092020c0a380f2808b0374006805509e617fc54385a9008a48ec3d4804b0f4e10d436685d70a061c141e580db11060c3c065400d81de275407489d700da421c006891e80db278404689e501ba1e9c80b80cd13b216043c683c70af603bc4ea80e913ae003448f860d09de1ec434581bf22d61ecc34687af0e821db43f98109022601b4734923d0a56277c2ab813f05c6074406e80cd13b2160427787a8822710ec28941098c1a0a2c2af91d881df03344ec80dd224a1602074c0dd019a276481c8580819b03342d489e0819b16044f0808d13ca19243d787410eee140c00f80cd13be45ec2ab9487139d03364f085c7139e09a4a3f80cd2a2210d41bf8ced13a902364ed84fb13b2007c0ca861d01d2277c2e6808d203d03a600f861d051a278448f860d295d037e004802281bb007c06e831914c5037606e87170d12176a06ec42706910116279804481b7140c21740d39f820612058c01500cb0914768402380ca03fc01780b501be031404284f300464bdc05a80df00ca02140a8815b2351019605a811d0c7e033c7c980650162000431880d507de1424802808480cb02d40118507010a04248c1405d80ca0174266817a816b027c06240a18ba2028446b87a70bd2191a04fc09f004623ac0d5409f8046027c06e80230bfe26b204fc9cd01ee26b203cc15b021238ca011c023018901be0ac862e804725e4077897d005e0214069806f12ea25c427990870f4e405c01183c307961e3426b8075083a02c422480db0b22027c36f402392e2034c0378975210e1e9c80b80ef12fa1ebc37887b10d16008c28180b10f1a160c01780850bae06ac3a085a905060c7c9e380b4804703bc4be802f010a25c427980d302b6008c2eb863f0cee0c3c28984a91c7a10d421b89130ac210bc07480a7035608841ff406f92e203bc4be802f010a008c2eb863f01a613cca7587ad0f4e1c9480b806f12da107405d83cb0b76063c03c84351b2250841ae922b1f8e485428180b080f3008c85a80d280df008c06994eb0f621a2c3d390170f5e1d0439a80ef12fa00bc04284f30b52175c31f863500f201d401a8aab086e002c9c591dd089217dc22b85cb00de074a03cc3cb1eda430c1b99117001a0cc42ab86df086a54aa011c0ef12fa18fc06986110c1a183c011897512da01e44bc8971029601d407dcf6f001903be4bc80d301f61b7c30c897101de1e8c02540fb823225d42e48113222e15944b5917b01f602c208cc11912e103be08980d312e225e408c89750b760dcc1fe800d0dbe44c430c80230c2203ba08cc0d309e2183436c8fd28227034c4b686d90e9503ee9118970816f13c427a80b681e7044c27b81808143089c19685d10cc1021e15582a9010e0d4c05040db8ab240a47f2912680972e3c025807517f2187406d8bf10c1a2fd45f780ef17d9036e03a8bf90096036c5ac8611063a4ce45fa40ef89e23f4a06dc04b01b611c453f85b5051a129403a8bf917de13d48da956681b701d45fc86df01b6454c2ab8f590015036e03a8bf90dbe29fcac987b90d121e1402540c1863a4ce203ec2ab01dd01d65f6803512d600bc88d8a1680bf26c407f80c100fa002415780f3155e017c64180bf1daa036c76780bb09763dbc03a405f81e62abc03e800900be3b5406d80bb1ede046465540c181f6030410140fb818203cc557808f00fa00241578c8301b602ec7b7846500e90306047807d00120abc05d80350c4a119426490c300ea320a047c0ff1da901d603a8caa80fb03fc5228d211daa023c05d807d02b60cfc352408f8a02073a03acc1f00be421c3d9868d0f621b243d38f850f5e1db43d685af0c1a145c45d88bf179e06cc8188743011e0d241a380750452052422a820505d219fc33e86af0daa03ec0d481692a8e14c4060934e82333a7c10d82e30366) (q (ReplayFast.packedGroup 6 0x396c7678deb08ce00ec0ff80d8801f00040018009000e001407f86090c620ac4167800f20f10046003800508b2007a003c007000a03fc690818c801f000c0b5800b04ae00aa003c00501fe3b54001800900160adc00280ff0436180c01b813901f20aa415582bf000241e405d8035029a048c0824005805e000e00080050006003c008866d002a001a008c0ff001f3b54001c00b0002000c8aa80110222003a008c0390009003e005854b0065000e05d803500060004002800b01fe00f431f8669006603e400d80290b86038c007931103e60fac1f282ab007d003e31f800707c600c40bc802700cd000e0009079000a002c01480f88003004432e80ff0002001c19d83231d550006008865d01fe3b5405d8003017e0024008865d01fe172400784b909a211e42678001086a00d41f8844501e2013c03792952366041c05b84f109ea31ec5dd860d018100060078035099e000400580f9015603e4903809d0041003e008865d01fe002400581db000218b43188035207e0bcc04c80030012004432e80ff0c620bcc9a6800108ca02fc157816b10b637ac71092db015e0c74755400380120abc008865d01fe0004005800300ba086c31681db05860bc476a80350176116484c81f3001e1c4c46583eb00e633a46b58d2d046615246b380b9026239ac1d488588023005c009886b0016004407f80090006076c69080488027002c00880ff0026086c171900f2475004e00980970286086c17183470e2e3d9c3a1807e8027025c188807e8023004400b807f0022005c05980970112050c3a1870f1ff24b9c02f4011802e00442d486490f4e3e1480b814300be4b945e2874318250046008815a8003000400593310026005e017815a802703fc3184001a68e002c01680011da9002e009800b00660aec0c3863f031a08b405e400b830e004c00b8633005e4554019800b066e495c02640178c7e164413a4013830e004c74c80190066005c05d80350b22170c00e87db02b6012c1b6401d806a02ec08b809b00a100660c3802f0031005e012801c80273a640c380130032005c0214013830e00cc00982cd008e010401e9493003501060c3863f00660b341f7802b02d6056c0204013830e02ec2c8803500661824126801305a618cc10b83988027061c01980bb006a16448de83f70c12045c02280130fb5011631f94cf005619bc068816b06da0102021d53702d600aa020c007004605b49159078806f076c0c64021806603c408a401982b60012005c00d0042001c0058b97178e0c5400c80c4801700840068007006e17fc279872f0e2e515c0054037972a23ac5704021800e03b4051810128520352000c00101fd001601b8b7722aa01040118043006a02ec022800524560f8c02a909907d60082002c007066e0012022c007008a0d040024045808602ec01a8023008200cc01b8b7722aa48ac0b1850108b242640f984af07ee021c04082148087008c01b9155000e3d849158064808300dc5bb8532807f100c085818e806f0cdc01b403d8cda03fa01bc0c3033e001a019c0df02b600f40198036807313b400386011b6600b4259842319bd00a612e80bb006a0fa41fc809d262236cc28585d70051005600a8dbd111a3a9a01bce9f0046037c0038037038a4a943ed8e931c6605cc9158db6806f037c74d866d067500ce01180df000e05c40ba92a524561f6a015c02b01fe003a015c007002e003a003c00700562804006923b0f661a34105800a800f001c006802b11d6279a003c02b000e0c4415290f7293e02140a789ee800f00ac3078007140a00cc0934007805618342f68007025228fc042812b0a4d001e01f8039000e3dbc01f8039000e454c2ab8471001a0214015923b0f5e1d040ad8581006a38ec0a780372052289201fc02b0c2227e401989fa807300ac1128039007e2854818903d0f661e1201fc02b0b020c5c01f85e90bde49b4948403f805603dca328a088073003401587850f4e3e1483780428057040c072800d032600aa018c63f01e9009e22e807c801b00e405a800d00a6051c01c8027008200c401f8057007100c60068053028e00e4013816b02b605bc32487a7202e04b4608850329663092013c031004d0106022800d00a600e460185ff064d00c602c8041001a05ac508805309fe00e48bb87b90c861a244c39087006226fa02cc00d02d6284430e833300a613fc3b18038808300340b58a110c3a0ccc02984ff008a00e43b18994801b0104017800c80af16cc2d7805700e900360298045007200341938c7709e2128a006c00d0082009c22c84c900b200e402d82371849016e029803909e23f24815402780a600e461d8be7004e273202cd5090ef1010602c8a11001a0104382830f008a28bc22c84ed00d2293c31f8883021a07cc405829d06fe016c4fa40598072014c50f8061010900360068a370b02021450f803900a6102402c400d805e0032030c2b5029e17b406984d880b3034c9734057806230b2006c0bf00a607ac01c800d139a326489280570b5e18340ae8c3a801b02fc02981eb007202a405f805303d600e4063800c80af011463b8c5900623342029c0530f4e3e143ca4053808a049c01c9087231a329c0188c48808b014c01c860f00ae01144fa949f1421014e0228039005e014c65980a11661014e029802f008a00e430786470f4e) (ReplayFast.packedGroup 1 0x11800d0006004405f80070c02001400482af0002002c07f8ed5006a003c16282c307de41e41fc83f30ed201ec7658e7f0c5610ec0528e411c42)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30382 : (runProg 6 (evenMask 217) (s30382,get4 s30382 0) p30382).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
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
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z258 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z347 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z353 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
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
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z608 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z718 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z721 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z724 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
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
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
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
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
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
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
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
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2575 := (m.upC 49 0 [51, 57, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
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
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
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
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3977 := (m.poolC true [13, 21] [1] 0 0 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3981 := (m.poolC true [13, 22] [1] 0 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3983 := (m.poolC true [13, 22] [2] 0 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4025 := (m.poolC true [13, 49] [1] 0 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4051 := (m.poolC true [14, 21] [2] 0 0 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4197 := (m.poolC true [22, 28] [1] 0 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4199 := (m.poolC true [22, 28] [2] 0 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4221 := (m.poolC true [22, 44] [1] 0 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 55] [1] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4657 := (m.poolC true [47, 55] [1] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [2] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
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
  have Z5253 := (m.poolC true [22, 37, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [22, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [22, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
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
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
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
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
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
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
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
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6044 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  intro h16 h30 h32 h46 h64 h78 h80 h87 h91 h93 h96 h103 h109 h112 h120 h122 h123 h124
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u39 := (R u103 Z1977 103)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s30382 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z4088,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u4 Z984 4),(R (R Z4952 u91 91) u93 93),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1972,(R Z5546 u93 93),Z1972,Z1972⟩,⟨(R u121 Z2940 121),(R (R Z7169 u46 46) u64 64),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u65 Z213 65),(R Z4402 u93 93),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u32 Z1190 32),(R (R Z5107 u93 93) u109 109),(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨(R Z2183 u122 122),(R Z5794 u109 109),(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨Z3321,(R (R (R Z7434 u16 16) u30 30) u80 80),Z3321,Z3321⟩⟩,⟨⟨Z482,(R (R Z4743 u78 78) u109 109),Z482,Z482⟩,⟨Z1544,(R (R Z5234 u87 87) u93 93),Z1544,Z1544⟩,⟨Z2420,(R (R Z6298 u16 16) u80 80),Z2420,Z2420⟩,⟨Z3579,Z7641,Z3579,Z3579⟩⟩,⟨⟨(R Z728 u16 16),(R (R Z4842 u78 78) u112 112),(R Z728 u16 16),(R Z728 u16 16)⟩,⟨Z1773,(R (R Z5393 u109 109) u120 120),Z1773,Z1773⟩,⟨(R u53 Z2732 53),Z6740,(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3806⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4175 u120 120),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1023,(R Z4977 u93 93),Z1023,Z1023⟩,⟨(R u103 Z2020 103),(R (R Z5566 u93 93) u112 112),(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨(R u57 Z3014 57),(R (R (R Z7201 u16 16) u64 64) u80 80),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R Z276 u78 78),(R Z4576 u120 120),(R Z276 u78 78),(R Z276 u78 78)⟩,⟨(R u57 Z1242 57),(R Z5158 u112 112),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2219,(R (R (R Z5819 u109 109) u112 112) u120 120),Z2219,Z2219⟩,⟨Z3375,(R (R Z7454 u16 16) u80 80),Z3375,Z3375⟩⟩,⟨⟨Z541,(R Z4763 u78 78),Z541,Z541⟩,⟨(R u32 Z1562 32),(R (R Z5278 u87 87) u112 112),(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R (R Z6348 u16 16) u64 64) u80 80),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3635,(R Z7688 u30 30),Z3635,Z3635⟩⟩,⟨⟨(R Z755 u80 80),(R (R Z4872 u78 78) u120 120),(R Z755 u80 80),(R Z755 u80 80)⟩,⟨(R u4 Z1828 4),(R (R Z5430 u91 91) u93 93),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2751 117),(R Z6802 u46 46),(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3861⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z4234 u87 87),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1104,(R Z5031 u109 109),Z1104,Z1104⟩,⟨Z2056,Z5670,Z2056,Z2056⟩,⟨Z3158,(R (R (R Z7306 u16 16) u64 64) u80 80),Z3158,Z3158⟩⟩,⟨⟨(R u4 Z346 4),(R Z4656 u112 112),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1322,(R Z5188 u120 120),Z1322,Z1322⟩,⟨Z2255,(R Z5846 u112 112),Z2255,Z2255⟩,⟨Z3428,(R (R (R Z7473 u16 16) u64 64) u80 80),Z3428,Z3428⟩⟩,⟨⟨(R Z595 u80 80),(R (R Z4783 u78 78) u87 87),(R Z595 u80 80),(R Z595 u80 80)⟩,⟨(R (R (R Z1605 u87 87) u91 91) u93 93),(R Z5298 u87 87),(R (R (R Z1605 u87 87) u91 91) u93 93),(R (R (R Z1605 u87 87) u91 91) u93 93)⟩,⟨Z2623,Z6498,Z2623,Z2623⟩,⟨Z3710,(R Z7804 u46 46),Z3710,Z3710⟩⟩,⟨⟨Z891,(R Z4892 u78 78),Z891,Z891⟩,⟨(R u68 Z1864 68),(R Z5476 u91 91),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2788 117),(R (R (R Z6945 u16 16) u64 64) u80 80),(R u117 Z2788 117),(R u117 Z2788 117)⟩,Z3886⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R Z4342 u91 91) u112 112),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1124,(R Z5064 u87 87),Z1124,Z1124⟩,⟨(R u121 Z2125 121),(R Z5766 u109 109),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R Z3233 u64 64),(R (R Z7414 u16 16) u80 80),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u65 Z421 65),Z4706,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1367,(R (R (R Z5214 u87 87) u91 91) u109 109),Z1367,Z1367⟩,⟨Z2391,Z6066,Z2391,Z2391⟩,⟨Z3503,(R Z7508 u46 46),Z3503,Z3503⟩⟩,⟨⟨(R (R Z651 u93 93) u109 109),(R (R Z4807 u78 78) u91 91),(R (R Z651 u93 93) u109 109),(R (R Z651 u93 93) u109 109)⟩,⟨Z1729,(R (R Z5333 u93 93) u112 112),Z1729,Z1729⟩,⟨(R Z2691 u60 60),Z6654,(R Z2691 u60 60),(R Z2691 u60 60)⟩,Z3761⟩,⟨⟨Z935,(R Z4917 u120 120),Z935,Z935⟩,⟨Z1952,(R Z5501 u91 91),Z1952,Z1952⟩,⟨(R Z2881 u64 64),(R (R Z7076 u16 16) u80 80),(R Z2881 u64 64),(R Z2881 u64 64)⟩,(R (R Z4023 u78 78) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4104,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u4 Z990 4),(R (R Z4958 u91 91) u109 109),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1976,(R (R Z5551 u93 93) u109 109),Z1976,Z1976⟩,⟨(R u121 Z2944 121),(R (R Z7189 u16 16) u80 80),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z225,(R (R Z4407 u93 93) u120 120),Z225,Z225⟩,⟨(R u32 Z1197 32),(R Z5113 u93 93),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨(R Z2188 u122 122),(R (R Z5798 u112 112) u120 120),(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨Z3331,(R (R Z7439 u16 16) u80 80),Z3331,Z3331⟩⟩,⟨⟨(R Z491 u78 78),(R (R Z4747 u78 78) u120 120),(R Z491 u78 78),(R Z491 u78 78)⟩,⟨(R (R (R Z1550 u78 78) u93 93) u96 96),(R Z5253 u87 87),(R (R (R Z1550 u78 78) u93 93) u96 96),(R (R (R Z1550 u78 78) u93 93) u96 96)⟩,⟨(R u103 Z2447 103),(R (R (R Z6312 u16 16) u30 30) u80 80),(R u103 Z2447 103),(R u103 Z2447 103)⟩,⟨Z3591,(R (R Z7651 u30 30) u64 64),Z3591,Z3591⟩⟩,⟨⟨Z743,(R Z4848 u78 78),Z743,Z743⟩,⟨(R Z1790 u39 39),Z5410,(R Z1790 u39 39),(R Z1790 u39 39)⟩,⟨(R u117 Z2738 117),(R (R Z6781 u16 16) u80 80),(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3827⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R Z4197 u87 87) u93 93),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u53 Z1041 53),Z5000,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u103 Z2024 103),(R (R Z5571 u93 93) u112 112),(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R u124 Z3097 124),(R (R Z7256 u30 30) u64 64),(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩,⟨⟨Z302,(R Z4606 u120 120),Z302,Z302⟩,⟨(R u121 Z1270 121),(R (R Z5165 u109 109) u112 112),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2226,(R Z5826 u109 109),Z2226,Z2226⟩,⟨Z3385,(R (R Z7458 u16 16) u80 80),Z3385,Z3385⟩⟩,⟨⟨(R u4 Z548 4),(R (R Z4768 u78 78) u87 87),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1566,(R Z5283 u87 87),Z1566,Z1566⟩,⟨Z2576,Z6394,Z2576,Z2576⟩,⟨Z3644,(R Z7719 u46 46),Z3644,Z3644⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z4877 u78 78) u109 109),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u4 Z1836 4),(R (R Z5450 u91 91) u120 120),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2755 53),(R (R Z6880 u46 46) u64 64),(R u53 Z2755 53),(R u53 Z2755 53)⟩,Z3874⟩⟩,⟨⟨⟨(R u4 Z144 4),(R Z4246 u87 87),(R u4 Z144 4),(R u4 Z144 4)⟩,⟨Z1110,(R Z5040 u112 112),Z1110,Z1110⟩,⟨Z2083,(R (R Z5683 u109 109) u120 120),Z2083,Z2083⟩,⟨(R (R (R Z3182 u30 30) u46 46) u64 64),(R (R Z7398 u16 16) u80 80),(R (R (R Z3182 u30 30) u46 46) u64 64),(R (R (R Z3182 u30 30) u46 46) u64 64)⟩⟩,⟨⟨(R u68 Z366 68),(R (R Z4660 u112 112) u120 120),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1331,(R Z5198 u87 87),Z1331,Z1331⟩,⟨(R u124 Z2271 124),(R Z5853 u120 120),(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨Z3456,(R (R Z7477 u16 16) u80 80),Z3456,Z3456⟩⟩,⟨⟨Z605,(R (R Z4791 u78 78) u109 109),Z605,Z605⟩,⟨(R (R u32 (R (R Z1630 u16 16) u30 30) 32) u64 64),(R (R Z5303 u87 87) u120 120),(R (R u32 (R (R Z1630 u16 16) u30 30) 32) u64 64),(R (R u32 (R (R Z1630 u16 16) u30 30) 32) u64 64)⟩,⟨Z2649,(R (R Z6566 u30 30) u64 64),Z2649,Z2649⟩,⟨Z3729,(R Z7833 u46 46),Z3729,Z3729⟩⟩,⟨⟨Z899,(R Z4897 u78 78),Z899,Z899⟩,⟨(R u53 Z1891 53),(R (R Z5482 u91 91) u109 109),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u53 Z2808 53),(R Z6998 u30 30),(R u53 Z2808 53),(R u53 Z2808 53)⟩,(R (R Z3981 u78 78) u87 87)⟩⟩,⟨⟨⟨(R u68 Z174 68),(R Z4364 u91 91),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1128,(R Z5068 u87 87),Z1128,Z1128⟩,⟨(R Z2157 u46 46),(R (R Z5770 u112 112) u120 120),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨Z3245,(R (R Z7421 u16 16) u80 80),Z3245,Z3245⟩⟩,⟨⟨(R u65 Z428 65),(R Z4716 u120 120),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u32 Z1400 32),(R (R (R Z5218 u87 87) u91 91) u120 120),(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨(R (R (R Z2398 u78 78) u109 109) u112 112),(R Z6168 u64 64),(R (R (R Z2398 u78 78) u109 109) u112 112),(R (R (R Z2398 u78 78) u109 109) u112 112)⟩,⟨Z3534,(R Z7553 u46 46),Z3534,Z3534⟩⟩,⟨⟨(R (R (R Z678 u16 16) u30 30) u46 46),(R (R Z4812 u78 78) u91 91),(R (R (R Z678 u16 16) u30 30) u46 46),(R (R (R Z678 u16 16) u30 30) u46 46)⟩,⟨Z1743,(R Z5339 u93 93),Z1743,Z1743⟩,⟨(R u124 Z2701 124),Z6678,(R u124 Z2701 124),(R u124 Z2701 124)⟩,Z3776⟩,⟨⟨Z947,(R (R Z4923 u87 87) u93 93),Z947,Z947⟩,⟨Z1959,(R Z5508 u91 91),Z1959,Z1959⟩,⟨(R u57 Z2914 57),(R (R Z7080 u16 16) u80 80),(R u57 Z2914 57),(R u57 Z2914 57)⟩,(R Z4032 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4116,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u68 Z1006 68),(R (R Z4962 u91 91) u120 120),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u103 Z2009 103),(R (R Z5555 u93 93) u120 120),(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R u57 Z2953 57),(R (R Z7193 u16 16) u80 80),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z250,(R Z4418 u93 93),Z250,Z250⟩,⟨(R (R Z1229 u87 87) u96 96),Z5132,(R (R Z1229 u87 87) u96 96),(R (R Z1229 u87 87) u96 96)⟩,⟨Z2195,(R Z5803 u120 120),Z2195,Z2195⟩,⟨Z3351,(R (R (R Z7443 u16 16) u64 64) u80 80),Z3351,Z3351⟩⟩,⟨⟨Z503,(R (R Z4753 u78 78) u91 91),Z503,Z503⟩,⟨(R u32 Z1554 32),(R (R Z5269 u87 87) u109 109),(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨(R (R (R Z2477 u16 16) u46 46) u64 64),(R (R Z6326 u16 16) u80 80),(R (R (R Z2477 u16 16) u46 46) u64 64),(R (R (R Z2477 u16 16) u46 46) u64 64)⟩,⟨Z3596,(R Z7659 u64 64),Z3596,Z3596⟩⟩,⟨⟨Z747,(R Z4862 u78 78),Z747,Z747⟩,⟨(R u103 Z1803 103),(R (R Z5421 u91 91) u93 93),(R u103 Z1803 103),(R u103 Z1803 103)⟩,⟨(R u117 Z2742 117),(R (R Z6785 u16 16) u80 80),(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3831⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z4206 u87 87),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R (R Z1070 u87 87) u93 93),Z5020,(R (R Z1070 u87 87) u93 93),(R (R Z1070 u87 87) u93 93)⟩,⟨(R u103 Z2028 103),(R Z5576 u93 93),(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨(R u124 (R (R Z3101 u122 122) u123 123) 124),(R (R Z7295 u16 16) u80 80),(R u124 (R (R Z3101 u122 122) u123 123) 124),(R u124 (R (R Z3101 u122 122) u123 123) 124)⟩⟩,⟨⟨(R Z307 u39 39),(R (R Z4633 u109 109) u120 120),(R Z307 u39 39),(R Z307 u39 39)⟩,⟨Z1302,(R Z5172 u112 112),Z1302,Z1302⟩,⟨(R Z2238 u123 123),(R (R Z5833 u109 109) u120 120),(R Z2238 u123 123),(R Z2238 u123 123)⟩,⟨Z3413,(R (R Z7463 u16 16) u80 80),Z3413,Z3413⟩⟩,⟨⟨(R u4 Z561 4),(R (R Z4774 u78 78) u87 87),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1571,(R (R (R Z5288 u87 87) u109 109) u120 120),Z1571,Z1571⟩,⟨Z2585,Z6414,Z2585,Z2585⟩,⟨Z3671,(R (R Z7758 u30 30) u64 64),Z3671,Z3671⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4882 u78 78) u109 109),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u68 Z1851 68),(R (R Z5466 u91 91) u112 112),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2759 53),(R (R Z6917 u16 16) u80 80),(R u53 Z2759 53),(R u53 Z2759 53)⟩,Z3878⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z4258 u93 93),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1116,Z5049,Z1116,Z1116⟩,⟨(R u57 Z2093 57),(R Z5692 u112 112),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z3200,(R (R Z7402 u16 16) u80 80),Z3200,Z3200⟩⟩,⟨⟨(R u68 Z379 68),(R Z4678 u120 120),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R Z1339 u122 122),(R Z5203 u87 87),(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨(R u124 Z2284 124),(R Z5859 u120 120),(R u124 Z2284 124),(R u124 Z2284 124)⟩,⟨Z3465,(R (R (R Z7483 u16 16) u46 46) u80 80),Z3465,Z3465⟩⟩,⟨⟨Z615,(R Z4797 u78 78),Z615,Z615⟩,⟨(R u1 Z1663 1),(R Z5312 u87 87),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2662,Z6606,Z2662,Z2662⟩,Z3737⟩,⟨⟨Z908,(R Z4906 u91 91),Z908,Z908⟩,⟨(R u117 (R u103 Z1909 103) 117),(R (R Z5488 u91 91) u112 112),(R u117 (R u103 Z1909 103) 117),(R u117 (R u103 Z1909 103) 117)⟩,⟨(R u53 Z2821 53),(R (R Z7038 u16 16) u80 80),(R u53 Z2821 53),(R u53 Z2821 53)⟩,(R Z3986 u78 78)⟩⟩,⟨⟨⟨(R u1 Z182 1),(R Z4384 u93 93),(R u1 Z182 1),(R u1 Z182 1)⟩,⟨Z1151,(R Z5084 u120 120),Z1151,Z1151⟩,⟨Z2166,(R Z5779 u120 120),Z2166,Z2166⟩,⟨(R Z3258 u123 123),(R (R Z7425 u16 16) u80 80),(R Z3258 u123 123),(R Z3258 u123 123)⟩⟩,⟨⟨Z440,Z4732,Z440,Z440⟩,⟨(R u124 Z1435 124),(R (R Z5225 u87 87) u93 93),(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨Z2404,Z6198,Z2404,Z2404⟩,⟨Z3540,Z7576,Z3540,Z3540⟩⟩,⟨⟨Z718,(R (R (R Z4818 u78 78) u93 93) u109 109),Z718,Z718⟩,⟨Z1750,(R Z5378 u120 120),Z1750,Z1750⟩,⟨(R u53 Z2721 53),(R (R Z6698 u46 46) u64 64),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3784⟩,⟨⟨(R (R Z968 u87 87) u91 91),(R (R Z4930 u87 87) u112 112),(R (R Z968 u87 87) u91 91),(R (R Z968 u87 87) u91 91)⟩,⟨Z1964,(R Z5526 u93 93),Z1964,Z1964⟩,⟨(R u57 Z2920 57),Z7109,(R u57 Z2920 57),(R u57 Z2920 57)⟩,(R Z4048 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4130 u91 91),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u68 Z1013 68),(R (R Z4972 u93 93) u112 112),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u103 Z2013 103),(R (R Z5561 u93 93) u109 109),(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u57 Z3010 57),(R (R Z7197 u16 16) u80 80),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z258,Z4510,Z258,Z258⟩,⟨(R (R (R Z1233 u87 87) u96 96) u120 120),Z5151,(R (R (R Z1233 u87 87) u96 96) u120 120),(R (R (R Z1233 u87 87) u96 96) u120 120)⟩,⟨Z2210,(R Z5813 u120 120),Z2210,Z2210⟩,⟨Z3357,(R (R (R (R Z7449 u16 16) u30 30) u46 46) u80 80),Z3357,Z3357⟩⟩,⟨⟨Z523,(R Z4759 u78 78),Z523,Z523⟩,⟨(R u32 Z1558 32),(R (R Z5273 u87 87) u120 120),(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R (R Z6338 u16 16) u80 80),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3617,(R Z7674 u46 46),Z3617,Z3617⟩⟩,⟨⟨Z751,(R (R Z4868 u78 78) u109 109),Z751,Z751⟩,⟨Z1818,(R (R Z5425 u91 91) u93 93),Z1818,Z1818⟩,⟨(R u117 Z2747 117),(R (R (R Z6789 u16 16) u46 46) u80 80),(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3837⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R (R Z4222 u87 87) u109 109),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R Z1098 u30 30),Z5027,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2047,(R (R Z5582 u93 93) u120 120),Z2047,Z2047⟩,⟨(R u57 (R u53 Z3122 53) 57),(R (R Z7302 u16 16) u80 80),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z334,(R Z4644 u109 109),Z334,Z334⟩,⟨Z1316,Z5181,Z1316,Z1316⟩,⟨Z2242,(R Z5841 u112 112),Z2242,Z2242⟩,⟨Z3422,(R (R Z7468 u16 16) u80 80),Z3422,Z3422⟩⟩,⟨⟨(R u68 Z581 68),(R (R Z4778 u78 78) u87 87),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R (R (R (R Z1601 u87 87) u91 91) u93 93) u96 96),(R (R Z5293 u87 87) u112 112),(R (R (R (R Z1601 u87 87) u91 91) u93 93) u96 96),(R (R (R (R Z1601 u87 87) u91 91) u93 93) u96 96)⟩,⟨Z2609,Z6458,Z2609,Z2609⟩,⟨Z3689,(R Z7781 u64 64),Z3689,Z3689⟩⟩,⟨⟨Z864,(R (R Z4887 u78 78) u112 112),Z864,Z864⟩,⟨(R u68 Z1859 68),(R Z5472 u91 91),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2784 117),(R (R Z6937 u16 16) u80 80),(R u117 Z2784 117),(R u117 Z2784 117)⟩,Z3882⟩⟩,⟨⟨⟨(R u68 Z166 68),Z4306,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1120,(R Z5057 u87 87),Z1120,Z1120⟩,⟨(R u121 Z2112 121),(R Z5704 u120 120),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R Z3207 u122 122),(R (R Z7409 u16 16) u80 80),(R Z3207 u122 122),(R Z3207 u122 122)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4693 u120 120),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1349,(R (R (R Z5208 u87 87) u91 91) u93 93),Z1349,Z1349⟩,⟨(R Z2318 u46 46),(R Z5871 u120 120),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3491,(R (R (R Z7487 u16 16) u64 64) u80 80),Z3491,Z3491⟩⟩,⟨⟨(R (R Z647 u78 78) u109 109),(R (R Z4803 u78 78) u91 91),(R (R Z647 u78 78) u109 109),(R (R Z647 u78 78) u109 109)⟩,⟨(R u65 Z1700 65),(R Z5328 u93 93),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2667,(R Z6638 u46 46),Z2667,Z2667⟩,Z3756⟩,⟨⟨Z915,Z4912,Z915,Z915⟩,⟨Z1937,(R (R Z5495 u91 91) u120 120),Z1937,Z1937⟩,⟨Z2865,(R (R Z7070 u16 16) u80 80),Z2865,Z2865⟩,(R (R Z3996 u78 78) u93 93)⟩⟩,⟨⟨⟨(R u65 Z206 65),(R (R Z4395 u93 93) u112 112),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1182,(R (R Z5098 u91 91) u120 120),Z1182,Z1182⟩,⟨Z2173,(R (R Z5789 u109 109) u112 112),Z2173,Z2173⟩,⟨(R u124 Z3291 124),(R (R (R Z7430 u16 16) u46 46) u80 80),(R u124 Z3291 124),(R u124 Z3291 124)⟩⟩,⟨⟨Z462,(R (R Z4736 u78 78) u91 91),Z462,Z462⟩,⟨(R Z1470 u30 30),(R (R Z5229 u87 87) u93 93),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2411,Z6222,Z2411,Z2411⟩,⟨Z3566,(R Z7594 u30 30),Z3566,Z3566⟩⟩,⟨⟨Z722,(R (R (R Z4822 u78 78) u93 93) u120 120),Z722,Z722⟩,⟨Z1762,(R Z5386 u120 120),Z1762,Z1762⟩,⟨(R u53 Z2726 53),(R Z6727 u46 46),(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3792⟩,⟨⟨(R u4 Z976 4),(R Z4937 u91 91),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1968,(R Z5531 u93 93),Z1968,Z1968⟩,⟨(R u57 Z2927 57),Z7142,(R u57 Z2927 57),(R u57 Z2927 57)⟩,(R Z4064 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z4092 u109 109),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u4 Z986 4),(R Z4954 u91 91),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1973,(R (R Z5547 u93 93) u120 120),Z1973,Z1973⟩,⟨(R u121 Z2941 121),(R Z7171 u64 64),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u65 Z214 65),(R Z4404 u93 93),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u32 Z1191 32),(R Z5109 u93 93),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨(R Z2185 u122 122),(R Z5795 u109 109),(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨Z3322,(R (R Z7435 u16 16) u80 80),Z3322,Z3322⟩⟩,⟨⟨(R Z487 u78 78),(R (R Z4744 u78 78) u112 112),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R (R (R Z1547 u78 78) u93 93) u96 96),(R Z5248 u87 87),(R (R (R Z1547 u78 78) u93 93) u96 96),(R (R (R Z1547 u78 78) u93 93) u96 96)⟩,⟨(R u103 Z2444 103),(R (R Z6302 u16 16) u80 80),(R u103 Z2444 103),(R u103 Z2444 103)⟩,⟨Z3585,(R Z7643 u30 30),Z3585,Z3585⟩⟩,⟨⟨(R Z729 u16 16),(R Z4843 u78 78),(R Z729 u16 16),(R Z729 u16 16)⟩,⟨(R Z1787 u39 39),(R Z5396 u109 109),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u53 Z2735 53),(R Z6744 u46 46),(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3809⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4186,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u53 Z1027 53),(R Z4978 u93 93),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u103 Z2021 103),(R (R Z5567 u93 93) u112 112),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u57 Z3015 57),Z7221,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R Z279 u78 78),Z4584,(R Z279 u78 78),(R Z279 u78 78)⟩,⟨(R u57 Z1244 57),Z5159,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2220,(R (R Z5821 u109 109) u112 112),Z2220,Z2220⟩,⟨Z3380,(R (R Z7455 u16 16) u80 80),Z3380,Z3380⟩⟩,⟨⟨(R Z543 u91 91),(R (R Z4764 u78 78) u120 120),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R u32 Z1563 32),(R Z5279 u87 87),(R u32 Z1563 32),(R u32 Z1563 32)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6350,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3639,Z7699,Z3639,Z3639⟩⟩,⟨⟨(R Z756 u80 80),(R Z4874 u78 78),(R Z756 u80 80),(R Z756 u80 80)⟩,⟨(R u4 Z1831 4),(R Z5445 u91 91),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2752 117),(R Z6825 u46 46),(R u117 Z2752 117),(R u117 Z2752 117)⟩,Z3866⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z4236 u87 87),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1105,(R (R Z5032 u109 109) u120 120),Z1105,Z1105⟩,⟨(R u103 Z2057 103),(R Z5673 u112 112),(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨(R (R Z3179 u46 46) u64 64),(R Z7339 u46 46),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R u4 Z347 4),(R (R Z4657 u112 112) u120 120),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1325,(R Z5189 u120 120),Z1325,Z1325⟩,⟨(R Z2266 u60 60),(R (R Z5848 u112 112) u120 120),(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨Z3430,(R (R Z7474 u16 16) u80 80),Z3430,Z3430⟩⟩,⟨⟨Z599,(R (R Z4784 u78 78) u91 91),Z599,Z599⟩,⟨(R u32 Z1611 32),(R (R Z5299 u87 87) u120 120),(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2634,Z6506,Z2634,Z2634⟩,⟨Z3713,(R Z7812 u46 46),Z3713,Z3713⟩⟩,⟨⟨Z892,(R Z4893 u78 78),Z892,Z892⟩,⟨Z1871,(R (R Z5477 u91 91) u120 120),Z1871,Z1871⟩,⟨(R u117 Z2789 117),Z6964,(R u117 Z2789 117),(R u117 Z2789 117)⟩,(R Z3976 u78 78)⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R Z4354 u91 91) u120 120),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1125,(R (R Z5065 u87 87) u109 109),Z1125,Z1125⟩,⟨(R Z2131 u109 109),(R Z5767 u109 109),(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨(R Z3234 u64 64),(R (R Z7417 u16 16) u80 80),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4713 u120 120),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1394,(R (R (R Z5215 u87 87) u91 91) u112 112),Z1394,Z1394⟩,⟨(R (R Z2395 u109 109) u112 112),(R (R Z6110 u16 16) u80 80),(R (R Z2395 u109 109) u112 112),(R (R Z2395 u109 109) u112 112)⟩,⟨Z3505,(R Z7511 u64 64),Z3505,Z3505⟩⟩,⟨⟨Z657,(R (R Z4808 u78 78) u91 91),Z657,Z657⟩,⟨Z1734,(R Z5334 u93 93),Z1734,Z1734⟩,⟨(R Z2692 u60 60),(R Z6658 u46 46),(R Z2692 u60 60),(R Z2692 u60 60)⟩,Z3762⟩,⟨⟨Z938,Z4919,Z938,Z938⟩,⟨Z1954,(R Z5502 u91 91),Z1954,Z1954⟩,⟨(R Z2883 u64 64),(R (R Z7077 u16 16) u80 80),(R Z2883 u64 64),(R Z2883 u64 64)⟩,(R (R Z4024 u78 78) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4106 u120 120),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u68 Z999 68),(R (R Z4959 u91 91) u112 112),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u103 Z2005 103),(R (R Z5552 u93 93) u112 112),(R u103 Z2005 103),(R u103 Z2005 103)⟩,⟨(R (R (R u121 Z2945 121) u122 122) u123 123),(R (R Z7190 u16 16) u80 80),(R (R (R u121 Z2945 121) u122 122) u123 123),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩⟩,⟨⟨Z228,(R (R Z4408 u93 93) u120 120),Z228,Z228⟩,⟨(R u32 Z1200 32),(R Z5114 u93 93),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2189,(R Z5800 u112 112),Z2189,Z2189⟩,⟨Z3337,(R (R (R Z7440 u16 16) u46 46) u80 80),Z3337,Z3337⟩⟩,⟨⟨(R Z492 u78 78),(R Z4749 u78 78),(R Z492 u78 78),(R Z492 u78 78)⟩,⟨(R (R Z1551 u78 78) u93 93),(R (R Z5254 u87 87) u120 120),(R (R Z1551 u78 78) u93 93),(R (R Z1551 u78 78) u93 93)⟩,⟨(R (R Z2450 u109 109) u112 112),(R (R Z6314 u16 16) u80 80),(R (R Z2450 u109 109) u112 112),(R (R Z2450 u109 109) u112 112)⟩,⟨Z3593,Z7652,Z3593,Z3593⟩⟩,⟨⟨Z744,(R Z4859 u78 78),Z744,Z744⟩,⟨(R u103 Z1796 103),(R Z5413 u120 120),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u117 Z2739 117),(R (R Z6782 u16 16) u80 80),(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z3828⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R Z4198 u87 87) u93 93),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u53 Z1043 53),(R Z5013 u109 109),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u103 Z2025 103),(R Z5572 u93 93),(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R u124 Z3098 124),Z7259,(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨(R Z303 u39 39),Z4616,(R Z303 u39 39),(R Z303 u39 39)⟩,⟨(R u121 Z1271 121),(R Z5166 u109 109),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2230,(R Z5827 u109 109),Z2230,Z2230⟩,⟨Z3386,(R (R (R Z7460 u16 16) u64 64) u80 80),Z3386,Z3386⟩⟩,⟨⟨(R u4 Z554 4),(R (R (R Z4769 u78 78) u87 87) u91 91),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1567,(R (R (R Z5285 u87 87) u109 109) u112 112),Z1567,Z1567⟩,⟨Z2581,(R Z6398 u64 64),Z2581,Z2581⟩,⟨Z3645,(R Z7727 u46 46),Z3645,Z3645⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4878 u78 78) u109 109),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u4 Z1837 4),(R Z5452 u91 91),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2756 53),(R (R Z6886 u16 16) u80 80),(R u53 Z2756 53),(R u53 Z2756 53)⟩,Z3875⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z4248 u87 87),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1113,(R Z5041 u112 112),Z1113,Z1113⟩,⟨(R u57 Z2086 57),(R Z5685 u109 109),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R Z3183 u30 30) u46 46),(R (R Z7399 u16 16) u80 80),(R (R Z3183 u30 30) u46 46),(R (R Z3183 u30 30) u46 46)⟩⟩,⟨⟨(R u68 Z367 68),(R Z4670 u112 112),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R Z1336 u122 122),(R Z5199 u87 87),(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨(R u124 Z2276 124),Z5855,(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨Z3458,(R (R (R Z7478 u16 16) u64 64) u80 80),Z3458,Z3458⟩⟩,⟨⟨Z606,(R (R Z4792 u78 78) u112 112),Z606,Z606⟩,⟨(R (R u32 (R Z1631 u16 16) 32) u64 64),(R Z5305 u87 87),(R (R u32 (R Z1631 u16 16) 32) u64 64),(R (R u32 (R Z1631 u16 16) 32) u64 64)⟩,⟨Z2658,Z6574,Z2658,Z2658⟩,⟨Z3732,(R (R Z7845 u46 46) u64 64),Z3732,Z3732⟩⟩,⟨⟨Z901,(R (R Z4899 u78 78) u120 120),Z901,Z901⟩,⟨(R u117 (R u103 Z1900 103) 117),(R (R (R Z5484 u91 91) u109 109) u120 120),(R u117 (R u103 Z1900 103) 117),(R u117 (R u103 Z1900 103) 117)⟩,⟨(R u53 Z2810 53),(R Z7012 u46 46),(R u53 Z2810 53),(R u53 Z2810 53)⟩,(R (R Z3982 u78 78) u87 87)⟩⟩,⟨⟨⟨(R u1 Z176 1),(R Z4366 u91 91),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1135,(R (R Z5069 u87 87) u120 120),Z1135,Z1135⟩,⟨(R Z2159 u46 46),(R Z5772 u112 112),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨Z3246,(R (R (R Z7422 u16 16) u64 64) u80 80),Z3246,Z3246⟩⟩,⟨⟨(R u65 Z430 65),(R Z4718 u120 120),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u32 Z1405 32),(R (R Z5220 u87 87) u91 91),(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨(R (R Z2400 u78 78) u112 112),(R (R Z6174 u16 16) u80 80),(R (R Z2400 u78 78) u112 112),(R (R Z2400 u78 78) u112 112)⟩,⟨Z3536,Z7567,Z3536,Z3536⟩⟩,⟨⟨Z705,(R (R Z4814 u78 78) u93 93),Z705,Z705⟩,⟨Z1744,(R Z5355 u109 109),Z1744,Z1744⟩,⟨(R u124 Z2706 124),(R Z6688 u64 64),(R u124 Z2706 124),(R u124 Z2706 124)⟩,Z3778⟩,⟨⟨(R (R Z964 u87 87) u91 91),(R Z4925 u87 87),(R (R Z964 u87 87) u91 91),(R (R Z964 u87 87) u91 91)⟩,⟨Z1961,(R Z5523 u93 93),Z1961,Z1961⟩,⟨(R u57 Z2916 57),(R (R (R Z7081 u16 16) u64 64) u80 80),(R u57 Z2916 57),(R u57 Z2916 57)⟩,(R (R Z4036 u78 78) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4118,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u68 Z1008 68),(R Z4964 u91 91),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u103 Z2010 103),(R Z5558 u93 93),(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u57 Z2954 57),(R (R Z7194 u16 16) u80 80),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z251,(R Z4420 u93 93),Z251,Z251⟩,⟨(R (R (R Z1230 u87 87) u96 96) u120 120),(R Z5134 u120 120),(R (R (R Z1230 u87 87) u96 96) u120 120),(R (R (R Z1230 u87 87) u96 96) u120 120)⟩,⟨Z2196,Z5806,Z2196,Z2196⟩,⟨Z3352,(R (R (R Z7444 u16 16) u30 30) u80 80),Z3352,Z3352⟩⟩,⟨⟨Z512,(R (R Z4754 u78 78) u93 93),Z512,Z512⟩,⟨(R u32 Z1555 32),(R (R Z5270 u87 87) u112 112),(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨(R (R (R Z2478 u16 16) u46 46) u64 64),(R (R Z6330 u16 16) u80 80),(R (R (R Z2478 u16 16) u46 46) u64 64),(R (R (R Z2478 u16 16) u46 46) u64 64)⟩,⟨Z3613,(R Z7663 u46 46),Z3613,Z3613⟩⟩,⟨⟨Z748,(R Z4863 u78 78),Z748,Z748⟩,⟨Z1805,(R (R Z5422 u91 91) u93 93),Z1805,Z1805⟩,⟨(R u117 Z2743 117),(R (R Z6786 u16 16) u80 80),(R u117 Z2743 117),(R u117 Z2743 117)⟩,Z3832⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z4214 u87 87),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1076,(R Z5021 u109 109),Z1076,Z1076⟩,⟨(R u103 Z2029 103),(R (R Z5577 u93 93) u120 120),(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u124 (R (R Z3102 u122 122) u123 123) 124),(R (R (R Z7297 u16 16) u30 30) u80 80),(R u124 (R (R Z3102 u122 122) u123 123) 124),(R u124 (R (R Z3102 u122 122) u123 123) 124)⟩⟩,⟨⟨(R u103 Z316 103),(R (R Z4634 u109 109) u120 120),(R u103 Z316 103),(R u103 Z316 103)⟩,⟨(R Z1310 u30 30),(R (R Z5174 u112 112) u120 120),(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨(R Z2239 u123 123),(R (R Z5834 u109 109) u120 120),(R Z2239 u123 123),(R Z2239 u123 123)⟩,⟨Z3415,(R (R (R Z7464 u16 16) u46 46) u80 80),Z3415,Z3415⟩⟩,⟨⟨(R u4 Z566 4),(R (R Z4775 u78 78) u87 87),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1572,(R (R Z5290 u87 87) u109 109),Z1572,Z1572⟩,⟨Z2602,Z6442,Z2602,Z2602⟩,⟨Z3672,(R (R Z7764 u30 30) u46 46),Z3672,Z3672⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4883 u78 78) u112 112),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u68 Z1853 68),(R Z5467 u91 91),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2761 53),(R (R Z6933 u16 16) u80 80),(R u53 Z2761 53),(R u53 Z2761 53)⟩,Z3879⟩⟩,⟨⟨⟨(R u68 Z163 68),Z4290,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1117,(R Z5052 u120 120),Z1117,Z1117⟩,⟨(R u57 Z2095 57),Z5696,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3204,(R (R Z7405 u16 16) u80 80),Z3204,Z3204⟩⟩,⟨⟨(R Z384 u80 80),Z4686,(R Z384 u80 80),(R Z384 u80 80)⟩,⟨(R Z1340 u122 122),(R (R Z5204 u87 87) u120 120),(R Z1340 u122 122),(R Z1340 u122 122)⟩,⟨(R Z2290 u112 112),(R Z5864 u120 120),(R Z2290 u112 112),(R Z2290 u112 112)⟩,⟨Z3467,(R (R (R Z7484 u16 16) u46 46) u80 80),Z3467,Z3467⟩⟩,⟨⟨Z618,(R Z4798 u78 78),Z618,Z618⟩,⟨(R u65 Z1689 65),(R (R Z5323 u91 91) u120 120),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2663 u123 123),Z6622,(R Z2663 u123 123),(R Z2663 u123 123)⟩,Z3738⟩,⟨⟨Z911,(R Z4907 u93 93),Z911,Z911⟩,⟨(R u117 (R u103 Z1913 103) 117),(R (R (R Z5490 u91 91) u112 112) u120 120),(R u117 (R u103 Z1913 103) 117),(R u117 (R u103 Z1913 103) 117)⟩,⟨(R u117 Z2843 117),(R (R Z7053 u16 16) u80 80),(R u117 Z2843 117),(R u117 Z2843 117)⟩,(R Z3988 u78 78)⟩⟩,⟨⟨⟨(R u1 Z186 1),(R Z4388 u93 93),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1153,Z5087,Z1153,Z1153⟩,⟨Z2167,Z5781,Z2167,Z2167⟩,⟨(R Z3259 u123 123),(R (R Z7426 u16 16) u80 80),(R Z3259 u123 123),(R Z3259 u123 123)⟩⟩,⟨⟨Z453,(R Z4733 u78 78),Z453,Z453⟩,⟨(R u124 Z1436 124),(R (R Z5226 u87 87) u93 93),(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨Z2405,Z6206,Z2405,Z2405⟩,⟨Z3547,Z7582,Z3547,Z3547⟩⟩,⟨⟨Z719,(R (R (R Z4819 u78 78) u93 93) u112 112),Z719,Z719⟩,⟨Z1755,Z5381,Z1755,Z1755⟩,⟨(R u53 Z2722 53),(R (R Z6700 u46 46) u64 64),(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3786⟩,⟨⟨(R (R Z969 u87 87) u91 91),(R Z4932 u87 87),(R (R Z969 u87 87) u91 91),(R (R Z969 u87 87) u91 91)⟩,⟨Z1965,(R Z5527 u93 93),Z1965,Z1965⟩,⟨(R u57 Z2921 57),(R Z7114 u46 46),(R u57 Z2921 57),(R u57 Z2921 57)⟩,Z4051⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4134 u93 93),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u68 Z1015 68),(R Z4973 u93 93),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u103 Z2014 103),(R (R (R Z5562 u93 93) u109 109) u120 120),(R u103 Z2014 103),(R u103 Z2014 103)⟩,⟨(R u57 Z3011 57),(R (R (R Z7198 u16 16) u46 46) u80 80),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z264,(R Z4564 u112 112),Z264,Z264⟩,⟨(R (R Z1234 u96 96) u120 120),(R Z5153 u120 120),(R (R Z1234 u96 96) u120 120),(R (R Z1234 u96 96) u120 120)⟩,⟨Z2212,Z5816,Z2212,Z2212⟩,⟨Z3359,(R (R (R Z7450 u16 16) u30 30) u80 80),Z3359,Z3359⟩⟩,⟨⟨Z526,(R (R Z4760 u78 78) u109 109),Z526,Z526⟩,⟨(R u32 Z1559 32),(R Z5275 u87 87),(R u32 Z1559 32),(R u32 Z1559 32)⟩,⟨(R u57 (R u53 Z2525 53) 57),(R (R Z6340 u16 16) u80 80),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3619,(R Z7678 u46 46),Z3619,Z3619⟩⟩,⟨⟨(R Z752 u80 80),(R (R Z4869 u78 78) u112 112),(R Z752 u80 80),(R Z752 u80 80)⟩,⟨(R u4 Z1822 4),(R (R Z5426 u91 91) u93 93),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2748 117),(R (R Z6790 u16 16) u80 80),(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3840⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R (R Z4226 u87 87) u112 112),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1099,Z5028,Z1099,Z1099⟩,⟨Z2050,(R (R Z5583 u93 93) u120 120),Z2050,Z2050⟩,⟨(R u57 (R u53 Z3123 53) 57),(R (R (R Z7303 u16 16) u46 46) u80 80),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4645 u109 109),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1317,Z5182,Z1317,Z1317⟩,⟨Z2243,(R Z5842 u112 112),Z2243,Z2243⟩,⟨Z3424,(R (R Z7469 u16 16) u80 80),Z3424,Z3424⟩⟩,⟨⟨(R u68 Z586 68),(R (R Z4779 u78 78) u87 87),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R (R (R Z1602 u91 91) u93 93) u96 96),(R (R (R Z5294 u87 87) u112 112) u120 120),(R (R (R Z1602 u91 91) u93 93) u96 96),(R (R (R Z1602 u91 91) u93 93) u96 96)⟩,⟨(R Z2610 u122 122),(R Z6478 u46 46),(R Z2610 u122 122),(R Z2610 u122 122)⟩,⟨Z3691,(R Z7790 u64 64),Z3691,Z3691⟩⟩,⟨⟨Z882,(R (R Z4888 u78 78) u112 112),Z882,Z882⟩,⟨(R u68 Z1860 68),(R (R Z5473 u91 91) u109 109),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2785 117),(R (R Z6940 u16 16) u80 80),(R u117 Z2785 117),(R u117 Z2785 117)⟩,Z3883⟩⟩,⟨⟨⟨(R u68 Z167 68),Z4310,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1121,(R (R Z5058 u87 87) u91 91),Z1121,Z1121⟩,⟨(R u121 Z2117 121),(R Z5754 u112 112),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R Z3209 u122 122),(R (R (R Z7410 u16 16) u64 64) u80 80),(R Z3209 u122 122),(R Z3209 u122 122)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4694 u120 120),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1358,(R (R Z5210 u87 87) u91 91),Z1358,Z1358⟩,⟨(R Z2319 u46 46),(R (R Z5970 u16 16) u80 80),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3495,(R (R (R Z7488 u16 16) u64 64) u80 80),Z3495,Z3495⟩⟩,⟨⟨(R (R (R Z648 u78 78) u93 93) u109 109),(R (R Z4804 u78 78) u91 91),(R (R (R Z648 u78 78) u93 93) u109 109),(R (R (R Z648 u78 78) u93 93) u109 109)⟩,⟨Z1706,(R Z5330 u93 93),Z1706,Z1706⟩,⟨Z2672,Z6642,Z2672,Z2672⟩,Z3758⟩,⟨⟨Z916,(R Z4913 u109 109),Z916,Z916⟩,⟨(R Z1945 u46 46),(R Z5497 u91 91),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨Z2869,(R (R Z7071 u16 16) u80 80),Z2869,Z2869⟩,(R Z4004 u78 78)⟩⟩,⟨⟨⟨(R u65 Z207 65),(R (R Z4396 u93 93) u112 112),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u32 Z1184 32),(R Z5100 u91 91),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨Z2175,(R Z5790 u109 109),Z2175,Z2175⟩,⟨(R (R (R Z3314 u96 96) u112 112) u120 120),(R (R Z7431 u16 16) u80 80),(R (R (R Z3314 u96 96) u112 112) u120 120),(R (R (R Z3314 u96 96) u112 112) u120 120)⟩⟩,⟨⟨Z464,(R (R Z4737 u78 78) u93 93),Z464,Z464⟩,⟨(R Z1471 u30 30),(R (R Z5230 u87 87) u93 93),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2413,(R (R Z6234 u16 16) u80 80),Z2413,Z2413⟩,⟨Z3574,Z7599,Z3574,Z3574⟩⟩,⟨⟨Z723,(R (R Z4824 u78 78) u93 93),Z723,Z723⟩,⟨Z1763,Z5389,Z1763,Z1763⟩,⟨(R u53 Z2728 53),Z6732,(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3799⟩,⟨⟨(R u4 Z978 4),(R Z4944 u109 109),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1969,(R (R Z5543 u93 93) u109 109),Z1969,Z1969⟩,⟨(R u57 Z2928 57),(R Z7144 u64 64),(R u57 Z2928 57),(R u57 Z2928 57)⟩,(R Z4068 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4096 u112 112),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u4 Z987 4),(R Z4956 u91 91),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1974,(R Z5549 u93 93),Z1974,Z1974⟩,⟨(R u121 Z2942 121),(R (R Z7173 u16 16) u80 80),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u65 Z218 65),(R (R Z4405 u93 93) u120 120),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u32 Z1193 32),(R Z5110 u93 93),(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨(R Z2186 u122 122),(R Z5796 u112 112),(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨Z3323,(R (R Z7436 u16 16) u80 80),Z3323,Z3323⟩⟩,⟨⟨(R Z488 u78 78),(R Z4745 u78 78),(R Z488 u78 78),(R Z488 u78 78)⟩,⟨(R (R Z1548 u93 93) u96 96),(R Z5249 u87 87),(R (R Z1548 u93 93) u96 96),(R (R Z1548 u93 93) u96 96)⟩,⟨(R u103 Z2445 103),(R (R Z6306 u16 16) u80 80),(R u103 Z2445 103),(R u103 Z2445 103)⟩,⟨Z3586,(R (R Z7648 u30 30) u46 46),Z3586,Z3586⟩⟩,⟨⟨(R Z730 u16 16),(R Z4844 u78 78),(R Z730 u16 16),(R Z730 u16 16)⟩,⟨(R Z1788 u39 39),(R (R Z5399 u112 112) u120 120),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u53 Z2736 53),(R (R Z6749 u16 16) u80 80),(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4190 u87 87),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u53 Z1032 53),(R Z4994 u109 109),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u103 Z2022 103),(R (R (R Z5568 u93 93) u112 112) u120 120),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u124 Z3095 124),(R Z7228 u30 30),(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩,⟨⟨(R Z280 u78 78),Z4586,(R Z280 u78 78),(R Z280 u78 78)⟩,⟨(R u57 Z1248 57),(R Z5161 u120 120),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2222,(R (R Z5822 u109 109) u112 112),Z2222,Z2222⟩,⟨Z3382,(R (R Z7456 u16 16) u80 80),Z3382,Z3382⟩⟩,⟨⟨(R Z544 u91 91),(R Z4766 u78 78),(R Z544 u91 91),(R Z544 u91 91)⟩,⟨Z1564,(R Z5280 u87 87),Z1564,Z1564⟩,⟨Z2560,Z6354,Z2560,Z2560⟩,⟨Z3641,Z7702,Z3641,Z3641⟩⟩,⟨⟨Z757,(R Z4875 u78 78),Z757,Z757⟩,⟨(R u4 Z1833 4),(R (R Z5446 u91 91) u109 109),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2753,(R Z6835 u46 46),Z2753,Z2753⟩,Z3868⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R Z4238 u87 87) u120 120),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1107,(R Z5035 u109 109),Z1107,Z1107⟩,⟨(R u103 Z2060 103),(R Z5676 u120 120),(R u103 Z2060 103),(R u103 Z2060 103)⟩,⟨(R (R Z3180 u30 30) u64 64),(R Z7349 u46 46),(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨(R u4 Z353 4),(R (R Z4658 u112 112) u120 120),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1326,(R (R Z5193 u87 87) u91 91),Z1326,Z1326⟩,⟨(R Z2267 u60 60),(R (R Z5849 u112 112) u120 120),(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨Z3445,(R (R (R Z7475 u16 16) u46 46) u80 80),Z3445,Z3445⟩⟩,⟨⟨Z602,(R (R Z4785 u78 78) u93 93),Z602,Z602⟩,⟨(R (R u32 (R Z1628 u30 30) 32) u64 64),(R Z5301 u87 87),(R (R u32 (R Z1628 u30 30) 32) u64 64),(R (R u32 (R Z1628 u30 30) 32) u64 64)⟩,⟨Z2635,(R Z6533 u30 30),Z2635,Z2635⟩,⟨Z3719,(R Z7819 u46 46),Z3719,Z3719⟩⟩,⟨⟨Z895,(R (R Z4894 u78 78) u120 120),Z895,Z895⟩,⟨(R u53 Z1879 53),(R Z5480 u91 91),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2806,Z6976,Z2806,Z2806⟩,(R Z3977 u78 78)⟩⟩,⟨⟨⟨(R u68 Z172 68),(R (R Z4356 u91 91) u120 120),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1126,(R (R Z5066 u87 87) u112 112),Z1126,Z1126⟩,⟨Z2136,(R Z5768 u112 112),Z2136,Z2136⟩,⟨(R Z3235 u64 64),(R (R (R Z7419 u16 16) u46 46) u80 80),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4714 u120 120),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u32 Z1395 32),(R (R Z5216 u87 87) u91 91),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨(R (R (R Z2396 u78 78) u109 109) u112 112),Z6138,(R (R (R Z2396 u78 78) u109 109) u112 112),(R (R (R Z2396 u78 78) u109 109) u112 112)⟩,⟨Z3527,(R Z7522 u30 30),Z3527,Z3527⟩⟩,⟨⟨(R (R (R Z675 u16 16) u30 30) u46 46),(R (R (R Z4809 u78 78) u91 91) u120 120),(R (R (R Z675 u16 16) u30 30) u46 46),(R (R (R Z675 u16 16) u30 30) u46 46)⟩,⟨Z1735,(R Z5335 u93 93),Z1735,Z1735⟩,⟨(R u124 Z2694 124),Z6666,(R u124 Z2694 124),(R u124 Z2694 124)⟩,Z3763⟩,⟨⟨Z940,Z4920,Z940,Z940⟩,⟨Z1955,(R (R Z5504 u91 91) u120 120),Z1955,Z1955⟩,⟨(R Z2884 u64 64),(R (R (R Z7078 u16 16) u46 46) u80 80),(R Z2884 u64 64),(R Z2884 u64 64)⟩,(R Z4025 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4108 u120 120),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u68 Z1002 68),(R Z4960 u91 91),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u103 Z2007 103),(R Z5553 u93 93),(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R u57 Z2951 57),(R (R Z7191 u16 16) u80 80),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z248,(R Z4414 u93 93),Z248,Z248⟩,⟨(R u32 Z1202 32),(R Z5130 u109 109),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2190,(R Z5801 u112 112),Z2190,Z2190⟩,⟨Z3339,(R (R Z7441 u16 16) u80 80),Z3339,Z3339⟩⟩,⟨⟨Z493,(R Z4750 u78 78),Z493,Z493⟩,⟨(R (R Z1552 u78 78) u96 96),(R Z5256 u87 87),(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨Z2459,(R (R Z6318 u16 16) u80 80),Z2459,Z2459⟩,⟨Z3594,Z7655,Z3594,Z3594⟩⟩,⟨⟨Z745,(R (R Z4860 u78 78) u109 109),Z745,Z745⟩,⟨(R u103 Z1797 103),(R Z5414 u120 120),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u117 Z2740 117),(R (R (R Z6783 u16 16) u30 30) u80 80),(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3829⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R Z4199 u87 87) u93 93),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u117 Z1056 117),(R Z5014 u112 112),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u103 Z2026 103),(R (R Z5573 u93 93) u120 120),(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R u124 (R (R Z3099 u122 122) u123 123) 124),(R Z7279 u46 46),(R u124 (R (R Z3099 u122 122) u123 123) 124),(R u124 (R (R Z3099 u122 122) u123 123) 124)⟩⟩,⟨⟨(R Z304 u39 39),Z4618,(R Z304 u39 39),(R Z304 u39 39)⟩,⟨(R (R Z1282 u91 91) u93 93),(R (R Z5168 u109 109) u120 120),(R (R Z1282 u91 91) u93 93),(R (R Z1282 u91 91) u93 93)⟩,⟨Z2233,(R (R Z5828 u109 109) u120 120),Z2233,Z2233⟩,⟨Z3390,(R (R Z7461 u16 16) u80 80),Z3390,Z3390⟩⟩,⟨⟨(R u4 Z555 4),(R (R (R Z4770 u78 78) u87 87) u93 93),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1568,(R (R Z5286 u87 87) u109 109),Z1568,Z1568⟩,⟨Z2582,(R Z6400 u64 64),Z2582,Z2582⟩,⟨Z3647,(R Z7738 u30 30),Z3647,Z3647⟩⟩,⟨⟨(R u65 Z843 65),(R (R (R Z4879 u78 78) u109 109) u120 120),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u4 Z1838 4),(R Z5453 u91 91),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2757 53),Z6898,(R u53 Z2757 53),(R u53 Z2757 53)⟩,Z3876⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z4250 u87 87),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1114,Z5045,Z1114,Z1114⟩,⟨(R u57 Z2089 57),(R Z5686 u109 109),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3198,(R (R Z7400 u16 16) u80 80),Z3198,Z3198⟩⟩,⟨⟨(R u68 Z372 68),(R Z4672 u112 112),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R Z1337 u122 122),(R (R Z5200 u87 87) u109 109),(R Z1337 u122 122),(R Z1337 u122 122)⟩,⟨(R u124 Z2278 124),Z5856,(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨Z3460,(R (R (R Z7479 u16 16) u46 46) u80 80),Z3460,Z3460⟩⟩,⟨⟨Z608,(R Z4793 u78 78),Z608,Z608⟩,⟨(R (R u32 (R (R Z1632 u16 16) u30 30) 32) u64 64),(R (R Z5308 u87 87) u120 120),(R (R u32 (R (R Z1632 u16 16) u30 30) 32) u64 64),(R (R u32 (R (R Z1632 u16 16) u30 30) 32) u64 64)⟩,⟨(R Z2660 u123 123),(R Z6588 u46 46),(R Z2660 u123 123),(R Z2660 u123 123)⟩,Z3733⟩,⟨⟨Z903,(R (R Z4900 u78 78) u120 120),Z903,Z903⟩,⟨(R u117 Z1903 117),(R (R Z5486 u91 91) u109 109),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2817 53),(R Z7018 u46 46),(R u53 Z2817 53),(R u53 Z2817 53)⟩,(R (R Z3983 u78 78) u87 87)⟩⟩,⟨⟨⟨(R u1 Z180 1),(R Z4376 u93 93),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1137,(R Z5071 u87 87),Z1137,Z1137⟩,⟨Z2163,(R Z5773 u112 112),Z2163,Z2163⟩,⟨Z3247,(R (R Z7423 u16 16) u80 80),Z3247,Z3247⟩⟩,⟨⟨(R u65 Z431 65),(R Z4720 u120 120),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u32 Z1406 32),(R (R Z5221 u87 87) u91 91),(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨Z2401,(R (R Z6176 u16 16) u80 80),Z2401,Z2401⟩,⟨Z3538,(R Z7568 u30 30),Z3538,Z3538⟩⟩,⟨⟨Z716,(R (R Z4816 u78 78) u93 93),Z716,Z716⟩,⟨Z1746,Z5362,Z1746,Z1746⟩,⟨(R u124 Z2707 124),(R Z6690 u46 46),(R u124 Z2707 124),(R u124 Z2707 124)⟩,Z3780⟩,⟨⟨(R Z966 u87 87),(R Z4928 u87 87),(R Z966 u87 87),(R Z966 u87 87)⟩,⟨Z1962,(R (R Z5524 u93 93) u109 109),Z1962,Z1962⟩,⟨(R u57 Z2917 57),Z7087,(R u57 Z2917 57),(R u57 Z2917 57)⟩,(R Z4044 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4120,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u68 Z1010 68),(R Z4965 u91 91),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u103 Z2011 103),(R (R (R Z5559 u93 93) u109 109) u112 112),(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨(R u57 Z2955 57),(R (R Z7195 u16 16) u80 80),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z254,(R Z4488 u112 112),Z254,Z254⟩,⟨(R (R Z1231 u87 87) u120 120),Z5137,(R (R Z1231 u87 87) u120 120),(R (R Z1231 u87 87) u120 120)⟩,⟨Z2198,(R Z5807 u120 120),Z2198,Z2198⟩,⟨Z3353,(R (R (R Z7447 u16 16) u30 30) u80 80),Z3353,Z3353⟩⟩,⟨⟨Z514,(R Z4756 u78 78),Z514,Z514⟩,⟨(R u32 Z1556 32),(R Z5271 u87 87),(R u32 Z1556 32),(R u32 Z1556 32)⟩,⟨(R (R (R Z2480 u16 16) u46 46) u64 64),(R (R (R Z6334 u16 16) u46 46) u80 80),(R (R (R Z2480 u16 16) u46 46) u64 64),(R (R (R Z2480 u16 16) u46 46) u64 64)⟩,⟨Z3614,(R Z7666 u64 64),Z3614,Z3614⟩⟩,⟨⟨Z749,(R (R Z4864 u78 78) u120 120),Z749,Z749⟩,⟨(R u103 Z1808 103),(R (R (R Z5423 u91 91) u93 93) u109 109),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u117 Z2744 117),(R (R Z6787 u16 16) u80 80),(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3833⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z4218 u87 87),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1077,(R Z5022 u112 112),Z1077,Z1077⟩,⟨Z2030,(R Z5579 u93 93),Z2030,Z2030⟩,⟨(R u57 (R u53 Z3110 53) 57),(R (R Z7298 u16 16) u80 80),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u103 Z322 103),(R (R Z4635 u109 109) u120 120),(R u103 Z322 103),(R u103 Z322 103)⟩,⟨(R Z1311 u30 30),(R Z5177 u112 112),(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨(R Z2240 u123 123),(R Z5837 u109 109),(R Z2240 u123 123),(R Z2240 u123 123)⟩,⟨Z3417,(R (R Z7466 u16 16) u80 80),Z3417,Z3417⟩⟩,⟨⟨(R u68 Z574 68),(R (R (R Z4776 u78 78) u87 87) u109 109),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1573,(R (R Z5291 u87 87) u109 109),Z1573,Z1573⟩,⟨(R Z2607 u122 122),(R Z6446 u64 64),(R Z2607 u122 122),(R Z2607 u122 122)⟩,⟨Z3675,(R (R (R Z7765 u30 30) u46 46) u64 64),Z3675,Z3675⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z4884 u78 78) u112 112),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u68 Z1854 68),(R (R Z5469 u91 91) u120 120),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2762 53),(R (R Z6934 u16 16) u80 80),(R u53 Z2762 53),(R u53 Z2762 53)⟩,Z3880⟩⟩,⟨⟨⟨(R u68 Z164 68),Z4294,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1118,(R Z5053 u120 120),Z1118,Z1118⟩,⟨(R u57 Z2097 57),Z5700,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R Z3205 u122 122),(R (R (R Z7407 u16 16) u46 46) u80 80),(R Z3205 u122 122),(R Z3205 u122 122)⟩⟩,⟨⟨Z387,Z4690,Z387,Z387⟩,⟨Z1346,(R Z5206 u87 87),Z1346,Z1346⟩,⟨Z2308,(R Z5865 u120 120),Z2308,Z2308⟩,⟨Z3488,(R (R (R (R Z7485 u16 16) u46 46) u64 64) u80 80),Z3488,Z3488⟩⟩,⟨⟨Z619,(R (R (R Z4799 u78 78) u91 91) u93 93),Z619,Z619⟩,⟨(R u65 Z1692 65),(R Z5325 u91 91),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2665 u123 123),(R Z6626 u64 64),(R Z2665 u123 123),(R Z2665 u123 123)⟩,Z3739⟩,⟨⟨Z913,Z4909,Z913,Z913⟩,⟨Z1924,(R (R Z5492 u91 91) u112 112),Z1924,Z1924⟩,⟨(R u117 (R u103 Z2844 103) 117),(R (R Z7068 u16 16) u80 80),(R u117 (R u103 Z2844 103) 117),(R u117 (R u103 Z2844 103) 117)⟩,(R (R Z3992 u78 78) u91 91)⟩⟩,⟨⟨⟨(R u1 Z192 1),(R (R Z4392 u93 93) u109 109),(R u1 Z192 1),(R u1 Z192 1)⟩,⟨Z1154,(R (R Z5088 u91 91) u93 93),Z1154,Z1154⟩,⟨Z2169,(R Z5784 u120 120),Z2169,Z2169⟩,⟨(R Z3260 u123 123),(R (R Z7427 u16 16) u80 80),(R Z3260 u123 123),(R Z3260 u123 123)⟩⟩,⟨⟨Z459,(R (R Z4734 u78 78) u87 87),Z459,Z459⟩,⟨(R (R Z1441 u91 91) u96 96),(R (R (R Z5227 u87 87) u93 93) u109 109),(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨Z2407,Z6214,Z2407,Z2407⟩,⟨Z3550,Z7586,Z3550,Z3550⟩⟩,⟨⟨Z720,(R (R Z4820 u78 78) u93 93),Z720,Z720⟩,⟨Z1760,(R Z5382 u109 109),Z1760,Z1760⟩,⟨(R u53 Z2724 53),(R Z6710 u64 64),(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3787⟩,⟨⟨Z970,(R (R Z4933 u87 87) u120 120),Z970,Z970⟩,⟨Z1966,(R (R Z5528 u93 93) u120 120),Z1966,Z1966⟩,⟨(R u57 Z2922 57),(R Z7124 u46 46),(R u57 Z2922 57),(R u57 Z2922 57)⟩,(R Z4054 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4170,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u68 Z1016 68),(R Z4974 u93 93),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u103 Z2016 103),(R (R Z5564 u93 93) u109 109),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u57 Z3012 57),(R (R Z7199 u16 16) u80 80),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨Z270,Z4566,Z270,Z270⟩,⟨Z1235,Z5156,Z1235,Z1235⟩,⟨Z2216,(R (R Z5817 u109 109) u112 112),Z2216,Z2216⟩,⟨Z3372,(R (R (R Z7451 u16 16) u30 30) u80 80),Z3372,Z3372⟩⟩,⟨⟨Z532,(R (R Z4761 u78 78) u112 112),Z532,Z532⟩,⟨(R u32 Z1560 32),(R Z5276 u87 87),(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R (R Z6342 u16 16) u80 80),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3620,(R Z7682 u46 46),Z3620,Z3620⟩⟩,⟨⟨(R Z753 u80 80),(R Z4870 u78 78),(R Z753 u80 80),(R Z753 u80 80)⟩,⟨(R u4 Z1825 4),(R (R (R Z5427 u91 91) u93 93) u120 120),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2749 117),(R (R Z6791 u16 16) u80 80),(R u117 Z2749 117),(R u117 Z2749 117)⟩,Z3841⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R (R Z4228 u87 87) u112 112),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R Z1100 u30 30),(R (R Z5029 u109 109) u112 112),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R Z2052 u39 39),(R Z5586 u93 93),(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨(R u121 (R u117 Z3136 117) 121),(R (R Z7304 u16 16) u80 80),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u4 Z340 4),(R Z4646 u109 109),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1319,(R Z5183 u120 120),Z1319,Z1319⟩,⟨Z2247,(R (R Z5843 u112 112) u120 120),Z2247,Z2247⟩,⟨Z3425,(R (R (R Z7470 u16 16) u46 46) u80 80),Z3425,Z3425⟩⟩,⟨⟨(R u68 Z587 68),(R (R (R Z4780 u78 78) u87 87) u120 120),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R (R (R Z1603 u87 87) u93 93) u96 96),(R (R Z5296 u87 87) u112 112),(R (R (R Z1603 u87 87) u93 93) u96 96),(R (R (R Z1603 u87 87) u93 93) u96 96)⟩,⟨(R Z2611 u122 122),Z6486,(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3696,(R Z7791 u46 46),Z3696,Z3696⟩⟩,⟨⟨Z885,(R Z4889 u78 78),Z885,Z885⟩,⟨(R u68 Z1862 68),(R (R Z5474 u91 91) u112 112),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2786 117),(R (R (R Z6942 u16 16) u46 46) u80 80),(R u117 Z2786 117),(R u117 Z2786 117)⟩,Z3884⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R Z4314 u91 91) u93 93),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1122,(R (R Z5059 u87 87) u93 93),Z1122,Z1122⟩,⟨(R u121 Z2119 121),(R (R Z5761 u109 109) u112 112),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3211,(R (R Z7412 u16 16) u80 80),Z3211,Z3211⟩⟩,⟨⟨(R u65 Z415 65),(R Z4695 u120 120),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1363,(R (R Z5212 u87 87) u91 91),Z1363,Z1363⟩,⟨(R Z2320 u46 46),(R (R Z6042 u16 16) u80 80),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3498,(R Z7502 u30 30),Z3498,Z3498⟩⟩,⟨⟨(R (R (R Z649 u78 78) u93 93) u109 109),(R (R (R Z4805 u78 78) u91 91) u109 109),(R (R (R Z649 u78 78) u93 93) u109 109),(R (R (R Z649 u78 78) u93 93) u109 109)⟩,⟨Z1712,(R Z5331 u93 93),Z1712,Z1712⟩,⟨Z2678,Z6646,Z2678,Z2678⟩,Z3759⟩,⟨⟨Z917,Z4915,Z917,Z917⟩,⟨(R Z1948 u46 46),(R Z5498 u91 91),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨Z2878,(R (R (R Z7072 u16 16) u30 30) u80 80),Z2878,Z2878⟩,(R Z4016 u78 78)⟩⟩,⟨⟨⟨(R u65 Z208 65),(R Z4398 u93 93),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1186,(R Z5101 u91 91),Z1186,Z1186⟩,⟨Z2177,(R Z5791 u109 109),Z2177,Z2177⟩,⟨Z3317,(R (R Z7432 u16 16) u80 80),Z3317,Z3317⟩⟩,⟨⟨Z465,(R Z4739 u78 78),Z465,Z465⟩,⟨(R Z1472 u30 30),(R (R (R Z5231 u87 87) u93 93) u120 120),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2414,(R (R Z6236 u16 16) u80 80),Z2414,Z2414⟩,⟨Z3575,(R Z7633 u30 30),Z3575,Z3575⟩⟩,⟨⟨Z724,(R (R Z4825 u78 78) u93 93),Z724,Z724⟩,⟨Z1764,(R (R Z5390 u109 109) u112 112),Z1764,Z1764⟩,⟨(R u53 Z2729 53),(R (R Z6733 u16 16) u80 80),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3801⟩,⟨⟨(R u4 Z980 4),(R Z4948 u120 120),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1970,(R (R Z5544 u93 93) u112 112),Z1970,Z1970⟩,⟨(R u57 Z2929 57),(R Z7159 u46 46),(R u57 Z2929 57),(R u57 Z2929 57)⟩,Z4076⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z4100,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u4 Z989 4),(R Z4957 u91 91),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1975,(R Z5550 u93 93),Z1975,Z1975⟩,⟨(R u121 Z2943 121),(R (R Z7188 u16 16) u80 80),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u65 Z219 65),(R (R Z4406 u93 93) u120 120),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u32 Z1196 32),(R (R Z5111 u93 93) u120 120),(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨(R Z2187 u122 122),(R Z5797 u112 112),(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨Z3327,(R (R Z7438 u16 16) u80 80),Z3327,Z3327⟩⟩,⟨⟨Z490,(R Z4746 u78 78),Z490,Z490⟩,⟨(R (R (R Z1549 u78 78) u93 93) u96 96),(R (R Z5250 u87 87) u109 109),(R (R (R Z1549 u78 78) u93 93) u96 96),(R (R (R Z1549 u78 78) u93 93) u96 96)⟩,⟨Z2446,(R (R (R Z6310 u16 16) u30 30) u80 80),Z2446,Z2446⟩,⟨Z3589,(R Z7649 u30 30),Z3589,Z3589⟩⟩,⟨⟨Z742,(R (R Z4845 u78 78) u120 120),Z742,Z742⟩,⟨Z1789,(R Z5402 u112 112),Z1789,Z1789⟩,⟨(R u117 Z2737 117),(R (R Z6779 u16 16) u80 80),(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3826⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4194 u87 87) u91 91),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u53 Z1038 53),(R Z4995 u112 112),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u103 Z2023 103),(R (R Z5570 u93 93) u112 112),(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R u124 Z3096 124),Z7242,(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨Z281,Z4602,Z281,Z281⟩,⟨(R u57 Z1250 57),Z5164,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2224,(R (R Z5824 u109 109) u120 120),Z2224,Z2224⟩,⟨Z3384,(R (R (R Z7457 u16 16) u46 46) u80 80),Z3384,Z3384⟩⟩,⟨⟨(R Z545 u91 91),(R Z4767 u78 78),(R Z545 u91 91),(R Z545 u91 91)⟩,⟨Z1565,(R (R Z5281 u87 87) u120 120),Z1565,Z1565⟩,⟨Z2575,Z6358,Z2575,Z2575⟩,⟨Z3642,(R Z7708 u46 46),Z3642,Z3642⟩⟩,⟨⟨(R u1 Z814 1),(R (R (R Z4876 u78 78) u109 109) u112 112),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u4 Z1834 4),(R Z5448 u91 91),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2754 53),(R Z6855 u64 64),(R u53 Z2754 53),(R u53 Z2754 53)⟩,Z3873⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R Z4240 u87 87) u120 120),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1108,(R (R Z5038 u112 112) u120 120),Z1108,Z1108⟩,⟨(R (R Z2082 u112 112) u120 120),(R (R Z5680 u109 109) u112 112),(R (R Z2082 u112 112) u120 120),(R (R Z2082 u112 112) u120 120)⟩,⟨(R (R (R Z3181 u30 30) u46 46) u64 64),(R Z7369 u64 64),(R (R (R Z3181 u30 30) u46 46) u64 64),(R (R (R Z3181 u30 30) u46 46) u64 64)⟩⟩,⟨⟨(R u68 Z361 68),(R (R Z4659 u112 112) u120 120),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1328,(R (R Z5194 u87 87) u93 93),Z1328,Z1328⟩,⟨(R Z2268 u60 60),(R Z5852 u112 112),(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨Z3451,(R (R Z7476 u16 16) u80 80),Z3451,Z3451⟩⟩,⟨⟨Z603,(R Z4790 u78 78),Z603,Z603⟩,⟨(R (R u32 (R (R Z1629 u16 16) u30 30) 32) u64 64),(R Z5302 u87 87),(R (R u32 (R (R Z1629 u16 16) u30 30) 32) u64 64),(R (R u32 (R (R Z1629 u16 16) u30 30) 32) u64 64)⟩,⟨Z2639,(R Z6562 u30 30),Z2639,Z2639⟩,⟨Z3727,(R (R Z7829 u46 46) u64 64),Z3727,Z3727⟩⟩,⟨⟨Z897,(R Z4896 u78 78),Z897,Z897⟩,⟨(R u53 Z1888 53),(R (R (R Z5481 u91 91) u109 109) u112 112),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u53 Z2807 53),(R Z6978 u46 46),(R u53 Z2807 53),(R u53 Z2807 53)⟩,(R Z3980 u78 78)⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z4362 u91 91),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1127,(R Z5067 u87 87),Z1127,Z1127⟩,⟨Z2151,(R Z5769 u112 112),Z2151,Z2151⟩,⟨Z3237,(R (R Z7420 u16 16) u80 80),Z3237,Z3237⟩⟩,⟨⟨(R u65 Z427 65),(R Z4715 u120 120),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u32 Z1399 32),(R (R Z5217 u87 87) u91 91),(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨(R (R (R Z2397 u78 78) u109 109) u112 112),Z6142,(R (R (R Z2397 u78 78) u109 109) u112 112),(R (R (R Z2397 u78 78) u109 109) u112 112)⟩,⟨Z3531,Z7536,Z3531,Z3531⟩⟩,⟨⟨(R (R (R Z676 u16 16) u30 30) u46 46),(R (R Z4811 u78 78) u91 91),(R (R (R Z676 u16 16) u30 30) u46 46),(R (R (R Z676 u16 16) u30 30) u46 46)⟩,⟨Z1738,(R (R Z5336 u93 93) u120 120),Z1738,Z1738⟩,⟨(R u124 Z2700 124),(R Z6672 u64 64),(R u124 Z2700 124),(R u124 Z2700 124)⟩,Z3775⟩,⟨⟨Z941,(R (R Z4922 u87 87) u91 91),Z941,Z941⟩,⟨Z1957,(R (R Z5505 u91 91) u120 120),Z1957,Z1957⟩,⟨(R Z2885 u64 64),(R (R Z7079 u16 16) u80 80),(R Z2885 u64 64),(R Z2885 u64 64)⟩,(R Z4028 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4114,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u68 Z1004 68),(R Z4961 u91 91),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u103 Z2008 103),(R Z5554 u93 93),(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R u57 Z2952 57),(R (R (R Z7192 u16 16) u30 30) u80 80),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z249,(R Z4416 u93 93),Z249,Z249⟩,⟨Z1205,(R Z5131 u112 112),Z1205,Z1205⟩,⟨Z2194,Z5802,Z2194,Z2194⟩,⟨Z3341,(R (R Z7442 u16 16) u80 80),Z3341,Z3341⟩⟩,⟨⟨Z500,(R (R Z4751 u78 78) u87 87),Z500,Z500⟩,⟨Z1553,(R Z5268 u87 87),Z1553,Z1553⟩,⟨(R (R Z2475 u46 46) u64 64),(R (R Z6322 u16 16) u80 80),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3595,(R Z7656 u46 46),Z3595,Z3595⟩⟩,⟨⟨Z746,(R (R Z4861 u78 78) u112 112),Z746,Z746⟩,⟨(R u103 Z1802 103),(R (R Z5419 u91 91) u93 93),(R u103 Z1802 103),(R u103 Z1802 103)⟩,⟨(R u117 Z2741 117),(R (R Z6784 u16 16) u80 80),(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3830⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R Z4200 u87 87) u93 93),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u117 Z1059 117),(R Z5017 u120 120),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u103 Z2027 103),(R Z5575 u93 93),(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R u124 (R (R Z3100 u122 122) u123 123) 124),(R (R Z7289 u46 46) u64 64),(R u124 (R (R Z3100 u122 122) u123 123) 124),(R u124 (R (R Z3100 u122 122) u123 123) 124)⟩⟩,⟨⟨(R Z306 u39 39),(R (R Z4624 u109 109) u112 112),(R Z306 u39 39),(R Z306 u39 39)⟩,⟨Z1288,(R Z5171 u109 109),Z1288,Z1288⟩,⟨(R Z2236 u123 123),(R Z5830 u109 109),(R Z2236 u123 123),(R Z2236 u123 123)⟩,⟨Z3412,(R (R Z7462 u16 16) u80 80),Z3412,Z3412⟩⟩,⟨⟨(R u4 Z560 4),(R (R Z4772 u78 78) u87 87),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1569,(R (R Z5287 u87 87) u109 109),Z1569,Z1569⟩,⟨Z2583,Z6402,Z2583,Z2583⟩,⟨Z3651,(R (R Z7740 u30 30) u64 64),Z3651,Z3651⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4881 u78 78) u109 109),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u68 Z1848 68),(R (R Z5465 u91 91) u109 109),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2758 53),(R (R Z6902 u16 16) u80 80),(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z3877⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4254 u91 91),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1115,(R Z5047 u120 120),Z1115,Z1115⟩,⟨(R u57 Z2091 57),(R (R Z5689 u112 112) u120 120),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z3199,(R (R (R Z7401 u16 16) u30 30) u80 80),Z3199,Z3199⟩⟩,⟨⟨(R u68 Z373 68),Z4676,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R Z1338 u122 122),(R Z5202 u87 87),(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨(R u124 Z2282 124),(R Z5858 u120 120),(R u124 Z2282 124),(R u124 Z2282 124)⟩,⟨Z3462,(R (R (R Z7482 u16 16) u64 64) u80 80),Z3462,Z3462⟩⟩,⟨⟨Z609,(R (R Z4795 u78 78) u120 120),Z609,Z609⟩,⟨Z1659,(R (R Z5309 u87 87) u120 120),Z1659,Z1659⟩,⟨(R Z2661 u123 123),(R Z6600 u64 64),(R Z2661 u123 123),(R Z2661 u123 123)⟩,Z3735⟩,⟨⟨Z905,(R Z4904 u87 87),Z905,Z905⟩,⟨(R u117 Z1907 117),(R (R Z5487 u91 91) u109 109),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2819 53),(R (R Z7033 u46 46) u64 64),(R u53 Z2819 53),(R u53 Z2819 53)⟩,(R (R Z3984 u78 78) u87 87)⟩⟩,⟨⟨⟨(R u1 Z181 1),(R Z4382 u93 93),(R u1 Z181 1),(R u1 Z181 1)⟩,⟨Z1150,(R Z5072 u87 87),Z1150,Z1150⟩,⟨Z2164,(R Z5775 u120 120),Z2164,Z2164⟩,⟨Z3257,(R (R (R Z7424 u16 16) u30 30) u80 80),Z3257,Z3257⟩⟩,⟨⟨Z436,Z4730,Z436,Z436⟩,⟨(R Z1418 u60 60),(R (R Z5223 u87 87) u93 93),(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨Z2402,Z6182,Z2402,Z2402⟩,⟨Z3539,(R Z7574 u46 46),Z3539,Z3539⟩⟩,⟨⟨Z717,(R (R Z4817 u78 78) u93 93),Z717,Z717⟩,⟨Z1749,(R Z5374 u109 109),Z1749,Z1749⟩,⟨(R Z2715 u120 120),(R Z6694 u46 46),(R Z2715 u120 120),(R Z2715 u120 120)⟩,Z3782⟩,⟨⟨(R Z967 u91 91),(R (R Z4929 u87 87) u109 109),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1963,(R (R Z5525 u93 93) u112 112),Z1963,Z1963⟩,⟨(R u57 Z2918 57),(R Z7091 u46 46),(R u57 Z2918 57),(R u57 Z2918 57)⟩,(R Z4046 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4122 u87 87),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u68 Z1012 68),(R Z4967 u93 93),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u103 Z2012 103),(R (R Z5560 u93 93) u109 109),(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨(R u57 Z2956 57),(R (R Z7196 u16 16) u80 80),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z257,(R Z4498 u120 120),Z257,Z257⟩,⟨(R (R (R Z1232 u87 87) u96 96) u120 120),(R Z5149 u109 109),(R (R (R Z1232 u87 87) u96 96) u120 120),(R (R (R Z1232 u87 87) u96 96) u120 120)⟩,⟨Z2207,(R Z5812 u120 120),Z2207,Z2207⟩,⟨Z3355,(R (R (R Z7448 u16 16) u30 30) u80 80),Z3355,Z3355⟩⟩,⟨⟨Z515,(R Z4758 u78 78),Z515,Z515⟩,⟨(R u32 Z1557 32),(R Z5272 u87 87),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R (R (R Z6336 u16 16) u46 46) u80 80),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3615,(R Z7669 u46 46),Z3615,Z3615⟩⟩,⟨⟨Z750,(R Z4867 u78 78),Z750,Z750⟩,⟨Z1815,(R (R (R Z5424 u91 91) u93 93) u112 112),Z1815,Z1815⟩,⟨(R u117 Z2745 117),(R (R Z6788 u16 16) u80 80),(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3835⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R Z4221 u87 87) u109 109),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1088,(R Z5025 u120 120),Z1088,Z1088⟩,⟨Z2044,(R Z5580 u93 93),Z2044,Z2044⟩,⟨(R u57 (R u53 Z3116 53) 57),(R (R Z7301 u16 16) u80 80),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R Z328 u87 87),(R (R Z4636 u109 109) u120 120),(R Z328 u87 87),(R Z328 u87 87)⟩,⟨Z1315,(R Z5179 u120 120),Z1315,Z1315⟩,⟨(R Z2241 u123 123),(R (R Z5839 u112 112) u120 120),(R Z2241 u123 123),(R Z2241 u123 123)⟩,⟨Z3418,(R (R (R Z7467 u16 16) u64 64) u80 80),Z3418,Z3418⟩⟩,⟨⟨(R u68 Z580 68),(R (R (R Z4777 u78 78) u87 87) u112 112),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R (R (R (R Z1600 u87 87) u91 91) u93 93) u96 96),(R (R Z5292 u87 87) u112 112),(R (R (R (R Z1600 u87 87) u91 91) u93 93) u96 96),(R (R (R (R Z1600 u87 87) u91 91) u93 93) u96 96)⟩,⟨(R Z2608 u122 122),Z6450,(R Z2608 u122 122),(R Z2608 u122 122)⟩,⟨Z3677,(R (R Z7767 u30 30) u64 64),Z3677,Z3677⟩⟩,⟨⟨Z859,(R (R (R Z4885 u78 78) u112 112) u120 120),Z859,Z859⟩,⟨(R u68 Z1857 68),(R Z5471 u91 91),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2763 53),(R (R (R Z6936 u16 16) u30 30) u80 80),(R u53 Z2763 53),(R u53 Z2763 53)⟩,Z3881⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z4298 u120 120),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1119,Z5056,Z1119,Z1119⟩,⟨(R u57 Z2100 57),(R Z5703 u120 120),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R Z3206 u122 122),(R (R Z7408 u16 16) u80 80),(R Z3206 u122 122),(R Z3206 u122 122)⟩⟩,⟨⟨(R u1 Z389 1),Z4692,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1347,(R Z5207 u87 87),Z1347,Z1347⟩,⟨(R Z2316 u46 46),Z5868,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3489,(R (R Z7486 u16 16) u80 80),Z3489,Z3489⟩⟩,⟨⟨Z621,(R (R Z4801 u78 78) u91 91),Z621,Z621⟩,⟨(R u65 Z1694 65),(R Z5326 u91 91),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2666,Z6634,Z2666,Z2666⟩,Z3741⟩,⟨⟨Z914,Z4911,Z914,Z914⟩,⟨Z1928,(R (R Z5493 u91 91) u112 112),Z1928,Z1928⟩,⟨(R u117 (R u103 Z2846 103) 117),(R (R Z7069 u16 16) u80 80),(R u117 (R u103 Z2846 103) 117),(R u117 (R u103 Z2846 103) 117)⟩,(R (R Z3994 u78 78) u93 93)⟩⟩,⟨⟨⟨(R u65 Z202 65),(R (R Z4393 u93 93) u112 112),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1155,(R Z5096 u91 91),Z1155,Z1155⟩,⟨Z2171,(R Z5785 u120 120),Z2171,Z2171⟩,⟨(R Z3263 u123 123),(R (R Z7428 u16 16) u80 80),(R Z3263 u123 123),(R Z3263 u123 123)⟩⟩,⟨⟨Z461,(R Z4735 u78 78),Z461,Z461⟩,⟨(R Z1469 u30 30),(R (R (R Z5228 u87 87) u93 93) u112 112),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2408,(R Z6218 u46 46),Z2408,Z2408⟩,⟨Z3563,(R (R Z7593 u30 30) u46 46),Z3563,Z3563⟩⟩,⟨⟨Z721,(R (R Z4821 u78 78) u93 93),Z721,Z721⟩,⟨Z1761,(R Z5383 u112 112),Z1761,Z1761⟩,⟨(R u53 Z2725 53),(R (R Z6716 u16 16) u80 80),(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3789⟩,⟨⟨(R u4 Z973 4),(R Z4935 u87 87),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1967,(R Z5530 u93 93),Z1967,Z1967⟩,⟨(R u57 Z2926 57),(R Z7128 u30 30),(R u57 Z2926 57),(R u57 Z2926 57)⟩,(R Z4056 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4174 u120 120),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1018,(R (R Z4975 u93 93) u120 120),Z1018,Z1018⟩,⟨(R u103 Z2018 103),(R (R Z5565 u93 93) u109 109),(R u103 Z2018 103),(R u103 Z2018 103)⟩,⟨(R u57 Z3013 57),(R (R Z7200 u16 16) u80 80),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R Z275 u78 78),(R Z4574 u120 120),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨(R u57 Z1239 57),(R Z5157 u109 109),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2217,(R (R Z5818 u109 109) u112 112),Z2217,Z2217⟩,⟨Z3373,(R (R (R (R Z7452 u16 16) u30 30) u64 64) u80 80),Z3373,Z3373⟩⟩,⟨⟨(R Z540 u91 91),(R Z4762 u78 78),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨(R u32 Z1561 32),(R (R Z5277 u87 87) u109 109),(R u32 Z1561 32),(R u32 Z1561 32)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R (R Z6346 u16 16) u64 64) u80 80),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3633,Z7685,Z3633,Z3633⟩⟩,⟨⟨(R Z754 u80 80),(R Z4871 u78 78),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨(R u4 Z1827 4),(R (R Z5429 u91 91) u93 93),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2750 117),(R (R (R Z6792 u16 16) u64 64) u80 80),(R u117 Z2750 117),(R u117 Z2750 117)⟩,Z3854⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z4230 u87 87),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1103,(R Z5030 u109 109),Z1103,Z1103⟩,⟨(R Z2053 u39 39),(R Z5664 u109 109),(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨(R u121 (R u117 Z3142 117) 121),(R (R Z7305 u16 16) u80 80),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u4 Z341 4),(R Z4647 u109 109),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1320,Z5185,Z1320,Z1320⟩,⟨Z2249,(R Z5845 u112 112),Z2249,Z2249⟩,⟨Z3427,(R (R Z7472 u16 16) u80 80),Z3427,Z3427⟩⟩,⟨⟨(R u68 Z592 68),(R (R Z4782 u78 78) u87 87),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R (R (R Z1604 u87 87) u91 91) u96 96),(R (R Z5297 u87 87) u112 112),(R (R (R Z1604 u87 87) u91 91) u96 96),(R (R (R Z1604 u87 87) u91 91) u96 96)⟩,⟨Z2613,(R Z6490 u64 64),Z2613,Z2613⟩,⟨Z3707,(R Z7795 u64 64),Z3707,Z3707⟩⟩,⟨⟨Z887,(R (R Z4890 u78 78) u120 120),Z887,Z887⟩,⟨(R u68 Z1863 68),(R Z5475 u91 91),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2787 117),(R (R Z6943 u16 16) u80 80),(R u117 Z2787 117),(R u117 Z2787 117)⟩,Z3885⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z4334 u91 91),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1123,(R Z5063 u87 87),Z1123,Z1123⟩,⟨(R u121 Z2123 121),(R (R Z5764 u109 109) u120 120),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R Z3232 u64 64),(R (R (R Z7413 u16 16) u30 30) u80 80),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u65 Z418 65),Z4702,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1364,(R (R Z5213 u87 87) u91 91),Z1364,Z1364⟩,⟨Z2321,(R (R Z6044 u16 16) u80 80),Z2321,Z2321⟩,⟨Z3501,Z7503,Z3501,Z3501⟩⟩,⟨⟨(R (R (R Z650 u78 78) u93 93) u109 109),(R (R (R Z4806 u78 78) u91 91) u112 112),(R (R (R Z650 u78 78) u93 93) u109 109),(R (R (R Z650 u78 78) u93 93) u109 109)⟩,⟨Z1724,(R (R Z5332 u93 93) u109 109),Z1724,Z1724⟩,⟨Z2679,(R Z6650 u64 64),Z2679,Z2679⟩,Z3760⟩,⟨⟨Z928,Z4916,Z928,Z928⟩,⟨Z1951,(R (R Z5499 u91 91) u120 120),Z1951,Z1951⟩,⟨(R Z2880 u64 64),(R (R Z7073 u16 16) u80 80),(R Z2880 u64 64),(R Z2880 u64 64)⟩,(R (R Z4020 u78 78) u109 109)⟩⟩,⟨⟨⟨(R u65 Z212 65),(R Z4400 u93 93),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u32 Z1187 32),(R Z5103 u93 93),(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨Z2180,(R (R Z5792 u109 109) u120 120),Z2180,Z2180⟩,⟨Z3319,(R (R (R Z7433 u16 16) u64 64) u80 80),Z3319,Z3319⟩⟩,⟨⟨Z476,(R Z4741 u78 78),Z476,Z476⟩,⟨Z1473,(R (R Z5233 u87 87) u93 93),Z1473,Z1473⟩,⟨Z2417,(R (R Z6294 u16 16) u80 80),Z2417,Z2417⟩,⟨Z3577,Z7634,Z3577,Z3577⟩⟩,⟨⟨Z725,(R (R Z4841 u78 78) u109 109),Z725,Z725⟩,⟨Z1765,(R Z5391 u109 109),Z1765,Z1765⟩,⟨(R u53 Z2731 53),Z6734,(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3803⟩,⟨⟨(R u4 Z982 4),Z4951,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1971,(R Z5545 u93 93),Z1971,Z1971⟩,⟨(R u121 Z2939 121),(R Z7167 u46 46),(R u121 Z2939 121),(R u121 Z2939 121)⟩,Z4084⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30382 ok30382)
