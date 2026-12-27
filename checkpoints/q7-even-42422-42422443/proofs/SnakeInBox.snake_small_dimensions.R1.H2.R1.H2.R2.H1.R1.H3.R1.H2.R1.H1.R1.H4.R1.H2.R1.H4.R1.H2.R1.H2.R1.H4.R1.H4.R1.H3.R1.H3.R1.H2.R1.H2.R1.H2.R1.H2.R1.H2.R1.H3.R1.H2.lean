import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1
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
private def s32759 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3342661) (lf 90117) (lf 90117)) (node (lf 88859811084653856798556166) (lf 963865985822670894) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 5973352521) (lf 140752723279892) (lf 5973352521) (lf 5973352521)) (node (lf 108807751488355205353373736) (lf 7674566195271317061658) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 1646725) (lf 3473789) (lf 1646725) (lf 1646725)) (node (lf 1062952877964951692) (lf 1035940076964331578) (lf 1062952877964951692) (lf 1062952877964951692)) (node (lf 14027432137) (lf 1130506872374657072) (lf 14027432137) (lf 14027432137)) (node (lf 17114718383) (lf 6936804530807277813808) (lf 17114718383) (lf 17114718383))) (node (node (lf 10403094675) (lf 1135009369739460666) (lf 10403094675) (lf 10403094675)) (node (lf 101716973625493) (lf 139651667968120) (lf 101716973625493) (lf 101716973625493)) (node (lf 66526426882133) (lf 7674485122781442850828) (lf 66526426882133) (lf 66526426882133)) (node (lf 8121147495) (lf 1153049061109858372) (lf 8121147495) (lf 8121147495))) (node (node (lf 14832328853) (lf 1135026961187028999) (lf 14832328853) (lf 14832328853)) (node (lf 1548475) (lf 1135032458745413732) (lf 1548475) (lf 1548475)) (node (lf 17248805073) (lf 1153043559927758862) (lf 17248805073) (lf 17248805073)) (lf 3260681))) (node (node (node (lf 1335429) (lf 3211609) (lf 1335429) (lf 1335429)) (node (lf 3288670245) (lf 9371981913024715604014) (lf 3288670245) (lf 3288670245)) (node (lf 6107521035) (lf 1022407285701640218) (lf 6107521035) (lf 6107521035)) (node (lf 909387) (lf 882809990904578074) (lf 909387) (lf 909387))) (node (node (lf 11476787339) (lf 95666437783598) (lf 11476787339) (lf 11476787339)) (node (lf 105015105872015) (lf 8855419042361449857082) (lf 105015105872015) (lf 105015105872015)) (node (lf 14698569923) (lf 1044959920468590648) (lf 14698569923) (lf 14698569923)) (node (lf 132506789224625) (lf 999903582692818992) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 12147957909) (lf 131955086631024) (lf 12147957909) (lf 12147957909)) (node (lf 16577454265) (lf 125352379449428) (lf 16577454265) (lf 16577454265)) (node (lf 104576584825608357357961242) (lf 1153002877996924942) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 1040507)) (node (node (lf 990895282853200020) (lf 1144039658134208519) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 175925887434800) (lf 1022401787203895308) (lf 175925887434800) (lf 175925887434800)) (node (lf 1153043565163184288) (lf 855787293226008596) (lf 1153043565163184288) (lf 1153043565163184288)) (lf 3211543))) (node (node (node (lf 565253) (lf 3457381) (lf 565253) (lf 565253)) (node (lf 1400875) (lf 1080976072835465268) (lf 1400875) (lf 1400875)) (node (lf 8707800064226900869260) (lf 1022418281220735008) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 2056363) (lf 8191147090228696973344) (lf 2056363) (lf 2056363))) (node (node (lf 3154239499) (lf 837768495797583924) (lf 3154239499) (lf 3154239499)) (node (lf 16174686353) (lf 125358016594004) (lf 16174686353) (lf 16174686353)) (node (lf 1761367) (lf 124809469476958) (lf 1761367) (lf 1761367)) (node (lf 111830139851395718072385586) (lf 1153029269094957112) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 5972893717) (lf 125353251864660) (lf 5972893717) (lf 5972893717)) (node (lf 1515577) (lf 9298140915524447191126) (lf 1515577) (lf 1515577)) (node (lf 14832853197) (lf 7674539167076483022862) (lf 14832853197) (lf 14832853197)) (lf 9445872513899808129212)) (node (node (lf 1288081172219478030) (lf 1144046255808168048) (lf 1288081172219478030) (lf 1288081172219478030)) (node (lf 55531042054213) (lf 1022401787338113038) (lf 55531042054213) (lf 55531042054213)) (node (lf 130307766132901) (lf 8191048005539336503318) (lf 130307766132901) (lf 130307766132901)) (lf 3359023))) (node (node (node (lf 598023) (lf 3391859) (lf 598023) (lf 598023)) (node (lf 11879669901) (lf 9371927873127721943092) (lf 11879669901) (lf 11879669901)) (node (lf 999913480043151502) (lf 1022425978070679588) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 1941709) (lf 8560289137286418513952) (lf 1941709) (lf 1941709))) (node (node (lf 10805715087) (lf 112162668756997) (lf 10805715087) (lf 10805715087)) (node (lf 12550824083) (lf 119860458618970) (lf 12550824083) (lf 12550824083)) (node (lf 135804250415303) (lf 140752723689542) (lf 135804250415303) (lf 135804250415303)) (node (lf 8389599349) (lf 1153040264479834172) (lf 8389599349) (lf 8389599349))) (node (node (lf 6107127827) (lf 1080981567239487574) (lf 6107127827) (lf 6107127827)) (node (lf 11585104749883086422042) (lf 8855473103149164445786) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1827035) (lf 1153018271159943182) (lf 1827035) (lf 1827035)) (lf 17249067261)) (node (node (lf 55528894308389) (lf 963882482120966190) (lf 55528894308389) (lf 55528894308389)) (node (lf 12027736550504451858438) (lf 1022399588717477908) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 135805324288167) (lf 8191183113528157863958) (lf 135805324288167) (lf 135805324288167)) (lf 3440955)))) (node (node (node (node (lf 155655) (lf 3260743) (lf 155655) (lf 155655)) (node (lf 11745435815) (lf 8486484154289517969454) (lf 11745435815) (lf 11745435815)) (node (lf 14027399367) (lf 1022413882503069718) (lf 14027399367) (lf 14027399367)) (node (lf 1080992019110461640) (lf 855774099488931866) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 1384601) (lf 3383707) (lf 1384601) (lf 1384601)) (node (lf 11142328842871013457934) (lf 1144026468021420090) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 16174948553) (lf 1022435874480783408) (lf 16174948553) (lf 16174948553)) (node (lf 13577312605488510992464) (lf 1153022671488221232) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 12013723795) (lf 13691297876) (lf 12013723795) (lf 12013723795)) (node (lf 134702859460773) (lf 1035945568885194836) (lf 134702859460773) (lf 134702859460773)) (node (lf 66526426865689) (lf 6789095450437302304780) (lf 66526426865689) (lf 66526426865689)) (node (lf 17114783975) (lf 1153040265822011472) (lf 17114783975) (lf 17114783975))) (node (node (lf 10805747853) (lf 1035953267547095140) (lf 10805747853) (lf 10805747853)) (node (lf 16980091061) (lf 9298240003512342544486) (lf 16980091061) (lf 16980091061)) (node (lf 17248788697) (lf 1153009475469443092) (lf 17248788697) (lf 17248788697)) (lf 3195149))) (node (node (node (lf 1335431) (lf 3359067) (lf 1335431) (lf 1335431)) (node (lf 7046832169) (lf 1135002771931463726) (lf 7046832169) (lf 7046832169)) (node (lf 13758980235) (lf 1022418280818081818) (lf 13758980235) (lf 13758980235)) (node (lf 109412288176133264657432618) (lf 140750240301082) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 7453250302387237781643) (lf 981880385204600878) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 8781505959783715651726) (lf 8486529196882861523002) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 48933972369477) (lf 1022424880169648188) (lf 48933972369477) (lf 48933972369477)) (node (lf 8892402629997261095088) (lf 1153035865627951152) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 10256777027746147745798) (lf 138552156323845) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 12819259543) (lf 126451891093588) (lf 12819259543) (lf 12819259543)) (node (lf 122610379350227) (lf 6789077437138304417806) (lf 122610379350227) (lf 122610379350227)) (lf 2089211)) (node (node (lf 2214813719) (lf 126452763656294) (lf 2214813719) (lf 2214813719)) (node (lf 1597507) (lf 1022413881831981068) (lf 1597507) (lf 1597507)) (node (lf 843875) (lf 1153029266679037972) (lf 843875) (lf 843875)) (lf 3490079))) (node (node (node (lf 1613957) (lf 3457383) (lf 1613957) (lf 1613957)) (node (lf 3959775267) (lf 1026919677798547508) (lf 3959775267) (lf 3959775267)) (node (lf 14966989003) (lf 1022425977802244128) (lf 14966989003) (lf 14966989003)) (node (lf 7584194661) (lf 8560118000500578123808) (lf 7584194661) (lf 7584194661))) (node (node (lf 1187857) (lf 98965106884660) (lf 1187857) (lf 1187857)) (node (lf 3557187619) (lf 138552156323924) (lf 3557187619) (lf 3557187619)) (node (lf 48934106488855) (lf 1022425980218163268) (lf 48934106488855) (lf 48934106488855)) (node (lf 2007251) (lf 8191345261806441168952) (lf 2007251) (lf 2007251))) (node (node (lf 10268893333) (lf 8926462036) (lf 10268893333) (lf 10268893333)) (node (lf 8120639529) (lf 9298185951520720978006) (lf 8120639529) (lf 8120639529)) (node (lf 16980353243) (lf 6789122473134578204686) (lf 16980353243) (lf 16980353243)) (lf 1720444884832141422)) (node (node (lf 1319065) (lf 139647037456504) (lf 1319065) (lf 1319065)) (node (lf 11953940565910847266820) (lf 1022413881966198798) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 9003074085041039229124) (lf 855771900197208086) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3309873))) (node (node (node (lf 335897) (lf 3375481) (lf 335897) (lf 335897)) (node (lf 11879620749) (lf 9371972909123995729972) (lf 11879620749) (lf 11879620749)) (node (lf 1071978770662473870) (lf 140752723410980) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 7584210991) (lf 1153018272636338212) (lf 7584210991) (lf 7584210991))) (node (node (lf 11879456909) (lf 102263507550266) (lf 11879456909) (lf 11879456909)) (node (lf 33538930286629) (lf 1080989268585611364) (lf 33538930286629) (lf 33538930286629)) (node (lf 122609976631447) (lf 1044959922079203408) (lf 122609976631447) (lf 122609976631447)) (node (lf 8389566565) (lf 1153049060572987452) (lf 8389566565) (lf 8389566565))) (node (node (lf 12550627475) (lf 1135024762768031830) (lf 12550627475) (lf 12550627475)) (node (lf 9224227824150619963546) (lf 1080983765390327898) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 2089183) (lf 1153022669206519822) (lf 2089183) (lf 2089183)) (lf 3162371)) (node (node (lf 11342749859) (lf 1080976072432812078) (lf 11342749859) (lf 11342749859)) (node (lf 15503777987) (lf 1022408384810631188) (lf 15503777987) (lf 15503777987)) (node (lf 9076843046387410583718) (lf 1153024868766679062) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3244349)))) (node (node (node (node (lf 286731) (lf 3244369) (lf 286731) (lf 286731)) (node (lf 15503515811) (lf 9371927869829187059758) (lf 15503515811) (lf 15503515811)) (node (lf 14564270277) (lf 1022424877619511318) (lf 14564270277) (lf 14564270277)) (node (lf 1080992019110232232) (lf 8117360110635189665818) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 1138699) (lf 3506559) (lf 1138699) (lf 1138699)) (node (lf 97318524510351) (lf 102262635135034) (lf 97318524510351) (lf 97318524510351)) (node (lf 6107603027) (lf 140752723509296) (lf 6107603027) (lf 6107603027)) (node (lf 13577312604388730732592) (lf 7674692308155511570480) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 7748434236364146507923) (lf 117661435469910) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9002857885867424759956) (lf 1026940568519524436) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 12691900403601361141784) (lf 6936768482219049484300) (lf 12691900403601361141784) (lf 12691900403601361141784)) (node (lf 2023655) (lf 1153042465382170712) (lf 2023655) (lf 2023655))) (node (node (lf 14832377997) (lf 125353252028516) (lf 14832377997) (lf 14832377997)) (node (lf 17114325179) (lf 9372081023002843512934) (lf 17114325179) (lf 17114325179)) (node (lf 17248788641) (lf 6936768486617095995412) (lf 17248788641) (lf 17248788641)) (lf 3326221))) (node (node (node (lf 1597579) (lf 3539291) (lf 1597579) (lf 1597579)) (node (lf 12416524455) (lf 8412553066105004310580) (lf 12416524455) (lf 12416524455)) (node (lf 14698504387) (lf 1022431474957811738) (lf 14698504387) (lf 14698504387)) (node (lf 1941707) (lf 8560280126788628873242) (lf 1941707) (lf 1941707))) (node (node (lf 147335631970308) (lf 1080959577006932014) (lf 147335631970308) (lf 147335631970308)) (node (lf 7583703057) (lf 9371981919621785370682) (lf 7583703057) (lf 7583703057)) (node (lf 51133264076821) (lf 1022439173821022268) (lf 51133264076821) (lf 51133264076821)) (node (lf 974965) (lf 1153043562209460272) (lf 974965) (lf 974965))) (node (node (lf 963853893275631750) (lf 139651667968005) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 16577454231) (lf 1135039055815114836) (lf 16577454231) (lf 16577454231)) (node (lf 9224371956933029609626) (lf 8117243010447808053262) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 14020088513050675347548)) (node (node (lf 6375612439) (lf 1144040757645852679) (lf 6375612439) (lf 6375612439)) (node (lf 13624713411) (lf 1022431474018287628) (lf 13624713411) (lf 13624713411)) (node (lf 1859747) (lf 1153042460818767892) (lf 1859747) (lf 1859747)) (lf 3260709))) (node (node (node (lf 319495) (lf 3285391) (lf 319495) (lf 319495)) (node (lf 1532075) (lf 1144013269855010868) (lf 1532075) (lf 1532075)) (node (lf 14966988943) (lf 1022439171941974048) (lf 14966988943) (lf 14966988943)) (node (lf 16980517101) (lf 990896382364319776) (lf 16980517101) (lf 16980517101))) (node (node (lf 5435957263) (lf 1035926879402246196) (lf 5435957263) (lf 5435957263)) (node (lf 1482931) (lf 1035945575730430038) (lf 1482931) (lf 1482931)) (node (lf 103367511405016791359471638) (lf 1022439174357893188) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 2023603) (lf 1153049060304551992) (lf 2023603) (lf 2023603))) (node (node (lf 10805780629) (lf 138547525812308) (lf 10805780629) (lf 10805780629)) (node (lf 12416622745) (lf 1080981566367072342) (lf 12416622745) (lf 12416622745)) (node (lf 16980353229) (lf 8117288046444081840142) (lf 16980353229) (lf 16980353229)) (lf 141304358953183)) (node (node (lf 3422855203) (lf 8043591159733843034158) (lf 3422855203) (lf 3422855203)) (node (lf 1026930679425286276) (lf 1022424877082640398) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 9003074083391570215076) (lf 8191075027137100775446) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3375413))) (node (node (node (lf 1106053) (lf 3473785) (lf 1106053) (lf 1106053)) (node (lf 12684927117) (lf 1080962874669400116) (lf 12684927117) (lf 12684927117)) (node (lf 184725470322704) (lf 1022424878693253158) (lf 184725470322704) (lf 184725470322704)) (node (lf 16175194343) (lf 6936768496512700645414) (lf 16175194343) (lf 16175194343))) (node (node (lf 14027202705) (lf 981886982408585274) (lf 14027202705) (lf 14027202705)) (node (lf 93091568025198314593337380) (lf 1080990368097239142) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 135804653068439) (lf 1044959922616074328) (lf 135804653068439) (lf 135804653068439)) (node (lf 7852564533) (lf 140752253861980) (lf 7852564533) (lf 7852564533))) (node (node (lf 14698373275) (lf 1026940570868416602) (lf 14698373275) (lf 14698373275)) (node (lf 4094124085) (lf 1144034160576233562) (lf 4094124085) (lf 4094124085)) (node (lf 17114587351) (lf 140750240202766) (lf 17114587351) (lf 17114587351)) (lf 3293443)) (node (node (lf 125906229436579) (lf 963865983540953134) (lf 125906229436579) (lf 125906229436579)) (node (lf 1646665) (lf 124807321649172) (lf 1646665) (lf 1646665)) (node (lf 66527500755045) (lf 1153040261929697302) (lf 66527500755045) (lf 66527500755045)) (lf 3408193)))) (node (node (node (node (lf 548899) (lf 3424597) (lf 548899) (lf 548899)) (node (lf 2751782949) (lf 9298185929530488422446) (lf 2751782949) (lf 2751782949)) (node (lf 15638143177) (lf 1022438071759241238) (lf 15638143177) (lf 15638143177)) (node (lf 1007725) (lf 8117396139432208695322) (lf 1007725) (lf 1007725))) (node (node (lf 5033385995) (lf 837765197128482862) (lf 5033385995) (lf 5033385995)) (node (lf 105015240155279) (lf 8855401027962940342330) (lf 105015240155279) (lf 105015240155279)) (node (lf 6107586579) (lf 1022424879901212728) (lf 6107586579) (lf 6107586579)) (node (lf 132507057856689) (lf 8560136023695180660784) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 83418980840614172431630340) (lf 119860458741850) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 12819308723) (lf 1135026961187029076) (lf 12819308723) (lf 12819308723)) (node (lf 1794139) (lf 936853185493598220) (lf 1794139) (lf 1794139)) (lf 13872496543863466164280)) (node (node (lf 14832607381) (lf 1135032458745249799) (lf 14832607381) (lf 14832607381)) (node (lf 4094107697) (lf 1144052852273938552) (lf 4094107697) (lf 4094107697)) (node (lf 17248690337) (lf 7969822183543728963604) (lf 17248690337) (lf 17248690337)) (lf 3277077))) (node (node (node (lf 7158066364012550996100) (lf 3318163) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15637749925) (lf 963882482523619380) (lf 15637749925) (lf 15637749925)) (node (lf 114912724033677) (lf 140752723329050) (lf 114912724033677) (lf 114912724033677)) (node (lf 1958059) (lf 6936768493214165762080) (lf 1958059) (lf 1958059))) (node (node (lf 13758505101) (lf 1135002772535476270) (lf 13758505101) (lf 13758505101)) (node (lf 16174686383) (lf 1144016568390189114) (lf 16174686383) (lf 16174686383)) (node (lf 102762974726248130400632900) (lf 124807724646468) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 974931) (lf 1153024871048380472) (lf 974931) (lf 974931))) (node (node (lf 3825410071) (lf 117656670355540) (lf 3825410071) (lf 3825410071)) (node (lf 1107989974287270038) (lf 1144052852273938516) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 68725718605909) (lf 5903651735997144842254) (lf 68725718605909) (lf 68725718605909)) (lf 114852565098911132447113276)) (node (node (lf 6375563279) (lf 1135039056419192944) (lf 6375563279) (lf 6375563279)) (node (lf 14161633475) (lf 1044959917515800588) (lf 14161633475) (lf 14161633475)) (node (lf 107598678076773038304280612) (lf 6789095455934860443670) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3211559))) (node (node (node (lf 1368199) (lf 3457393) (lf 1368199) (lf 1368199)) (node (lf 11745452171) (lf 8412697181293080428596) (lf 11745452171) (lf 11745452171)) (node (lf 14966939791) (lf 1022413883442593828) (lf 14966939791) (lf 14966939791)) (node (lf 15906676941) (lf 1153040262600785952) (lf 15906676941) (lf 15906676941))) (node (node (lf 3288604689) (lf 1135006071070359604) (lf 3288604689) (lf 3288604689)) (node (lf 1532083) (lf 1144031966787518550) (lf 1532083) (lf 1532083)) (node (lf 119311441748119) (lf 1022435875957178438) (lf 119311441748119) (lf 119311441748119)) (node (lf 1859763) (lf 140750240579644) (lf 1859763) (lf 1859763))) (node (node (lf 14563942553) (lf 981902375437156438) (lf 14563942553) (lf 14563942553)) (node (lf 11585104750433446281258) (lf 8486529214475047567450) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 8523604059) (lf 1153011674090078222) (lf 8523604059) (lf 8523604059)) (lf 9445881521099734106334)) (node (node (lf 11476967587) (lf 837765193840148526) (lf 11476967587) (lf 11476967587)) (node (lf 56630687883331) (lf 1022438071222370318) (lf 56630687883331) (lf 56630687883331)) (node (lf 108203214782563847118798886) (lf 6936768487716607623190) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3522869))) (node (node (node (lf 1646727) (lf 3375485) (lf 1646727) (lf 1646727)) (node (lf 1062952877965000868) (lf 112162668970042) (lf 1062952877965000868) (lf 1062952877965000868)) (node (lf 16174948557) (lf 1044959919260631078) (lf 16174948557) (lf 16174948557)) (node (lf 17114718439) (lf 140750240399398) (lf 17114718439) (lf 17114718439))) (node (node (lf 3422724115) (lf 102263507845178) (lf 3422724115) (lf 3422724115)) (node (lf 101716973740181) (lf 131955086524528) (lf 101716973740181) (lf 101716973740181)) (node (lf 9076770979996205891734) (lf 140752723869788) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 16443547829) (lf 8560262135479863541828) (lf 16443547829) (lf 16443547829))) (node (node (lf 12684894363) (lf 1080983766396960858) (lf 12684894363) (lf 12684894363)) (node (lf 1423205656064114740) (lf 9371981942711529554020) (lf 1423205656064114740) (lf 1423205656064114740)) (node (lf 14967087265) (lf 8560262105793049591822) (lf 14967087265) (lf 14967087265)) (lf 3383707)) (node (node (lf 8412526037914533249156) (lf 95665565368366) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 7047028807) (lf 1022435872601735188) (lf 7047028807) (lf 7047028807)) (node (lf 66528037642341) (lf 1153043560464629782) (lf 66528037642341) (lf 66528037642341)) (lf 3178821))))) (node (node (node (node (node (lf 155653) (lf 3162439) (lf 155653) (lf 155653)) (node (lf 10847144904496058220550) (lf 9298122879135705120814) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 7047094345) (lf 1022401787874983958) (lf 7047094345) (lf 7047094345)) (node (lf 132506789404901) (lf 8117288053041151606810) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 1253521) (lf 3506557) (lf 1253521) (lf 1253521)) (node (lf 1433647) (lf 1080976073238118458) (lf 1433647) (lf 1433647)) (node (lf 16174948557) (lf 1022424879364341808) (lf 16174948557) (lf 16174948557)) (node (lf 1958063) (lf 7969822198936891752496) (lf 1958063) (lf 1958063))) (node (node (lf 12013707411) (lf 1144016568860000314) (lf 12013707411) (lf 12013707411)) (node (lf 134702591025317) (lf 1144052857508446332) (lf 134702591025317) (lf 134702591025317)) (node (lf 66526426882121) (lf 1152999579327774732) (lf 66526426882121) (lf 66526426882121)) (node (lf 8121147479) (lf 8191345269503022563398) (lf 8121147479) (lf 8121147479))) (node (node (lf 12684845197) (lf 1135026961925505114) (lf 12684845197) (lf 12684845197)) (node (lf 16980091067) (lf 1144039658134372452) (lf 16980091067) (lf 16980091067)) (node (lf 14966988961) (lf 1153049057485979662) (lf 14966988961) (lf 14966988961)) (lf 3293449))) (node (node (node (lf 1597573) (lf 3227993) (lf 1597573) (lf 1597573)) (node (lf 3825541157) (lf 1080959576134516782) (lf 3825541157) (lf 3825541157)) (node (lf 1679563) (lf 1130493676758532122) (lf 1679563) (lf 1679563)) (node (lf 909355) (lf 936853186433122330) (lf 909355) (lf 909355))) (node (node (lf 13624270987) (lf 95666572001326) (lf 13624270987) (lf 13624270987)) (node (lf 131404458745999) (lf 981886981401952314) (lf 131404458745999) (lf 131404458745999)) (node (lf 14698569875) (lf 140749837197368) (lf 14698569875) (lf 14698569875)) (node (lf 141303419117745) (lf 140750240481328) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 810731505810817156) (lf 131955086647408) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 12416508055) (lf 1135032458745249876) (lf 12416508055) (lf 12416508055)) (node (lf 104576584825608357357895706) (lf 5682272792713718054926) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 1007707)) (node (node (lf 990895282853200012) (lf 1144039658738401380) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 175925887434784) (lf 1022405085738827788) (lf 175925887434784) (lf 175925887434784)) (node (lf 1153043564894748832) (lf 7969840197942238478356) (lf 1153043564894748832) (lf 1153043564894748832)) (lf 3277079))) (node (node (node (lf 1155205) (lf 3359079) (lf 1155205) (lf 1155205)) (node (lf 3154468899) (lf 112162266611764) (lf 3154468899) (lf 3154468899)) (node (lf 8707854109071898132620) (lf 1022420480244023328) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1663147) (lf 1153018272367902752) (lf 1663147) (lf 1663147))) (node (node (lf 96216999387275) (lf 112162266718260) (lf 96216999387275) (lf 96216999387275)) (node (lf 1080961229026295952) (lf 126457528238164) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 48934106587207) (lf 127558584090728) (lf 48934106587207) (lf 48934106587207)) (node (lf 2023669) (lf 1153030368606601272) (lf 2023669) (lf 2023669))) (node (node (lf 3825475609) (lf 125353386082388) (lf 3825475609) (lf 3825475609)) (node (lf 3825639465) (lf 9371927891819419615318) (lf 3825639465) (lf 3825639465)) (node (lf 16980353243) (lf 8191048001141289992206) (lf 16980353243) (lf 16980353243)) (lf 9335178535360133824700)) (node (node (lf 1318945) (lf 138547391594616) (lf 1318945) (lf 1318945)) (node (lf 11953868501719538221060) (lf 1022405085873045518) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 134705812644037) (lf 1153006177068728342) (lf 134705812644037) (lf 134705812644037)) (lf 3440943))) (node (node (node (lf 204817) (lf 3424627) (lf 204817) (lf 204817)) (node (lf 12684976293) (lf 8486529193584326639668) (lf 12684976293) (lf 12684976293)) (node (lf 1071971074081079438) (lf 1022435873675477028) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 1957999) (lf 1153043561135718432) (lf 1957999) (lf 1957999))) (node (node (lf 11879456911) (lf 112162669371450) (lf 11879456911) (lf 11879456911)) (node (lf 1482805) (lf 1135026966556016730) (lf 1482805) (lf 1482805)) (node (lf 119311441649815) (lf 1022435876628267088) (lf 119311441649815) (lf 119311441649815)) (node (lf 8121131109) (lf 8560280145480326545468) (lf 8121131109) (lf 8121131109))) (node (node (lf 3959644171) (lf 1080981567373705302) (lf 3959644171) (lf 3959644171)) (node (lf 105016045559963) (lf 1035947769116541018) (lf 105016045559963) (lf 105016045559963)) (node (lf 17114587355) (lf 8117396132835138928654) (lf 17114587355) (lf 17114587355)) (lf 17249067249)) (node (node (lf 10773132748219717271556) (lf 981896880630480942) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 14430052551) (lf 1022401787740766228) (lf 14430052551) (lf 14430052551)) (node (lf 128108608413863) (lf 8560117995003019984918) (lf 128108608413863) (lf 128108608413863)) (lf 3473723)))) (node (node (node (node (lf 286727) (lf 3293511) (lf 286727) (lf 286727)) (node (lf 15503532199) (lf 8855419035764380090414) (lf 15503532199) (lf 15503532199)) (node (lf 14564270279) (lf 1022418280549646358) (lf 14564270279) (lf 14564270279)) (node (lf 1080992019110461608) (lf 6789149501329412243482) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 1646745) (lf 3408255) (lf 1646745) (lf 1646745)) (node (lf 11142328842871013425166) (lf 981886979388637242) (lf 11142328842871013425166) (lf 11142328842871013425166)) (node (lf 16174948497) (lf 1022438073504071728) (lf 16174948497) (lf 16174948497)) (node (lf 13577312605488510992432) (lf 855787295105056816) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 14161207443) (lf 13690896391) (lf 14161207443) (lf 14161207443)) (node (lf 134702322458773) (lf 1080981565829988436) (lf 134702322458773) (lf 134702322458773)) (node (lf 12691760790363645214744) (lf 6493974566855176880140) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 17114783959) (lf 1153042464845299792) (lf 17114783959) (lf 17114783959))) (node (node (lf 12684894357) (lf 1035953267681312868) (lf 12684894357) (lf 12684894357)) (node (lf 16980091061) (lf 9372026979807314968678) (lf 16980091061) (lf 16980091061)) (node (lf 14832836769) (lf 855774099086278676) (lf 14832836769) (lf 14832836769)) (lf 3244301))) (node (node (node (lf 1597575) (lf 3391835) (lf 1597575) (lf 1597575)) (node (lf 7046897705) (lf 1144009971320422446) (lf 7046897705) (lf 7046897705)) (node (lf 1663171) (lf 1022420479841370138) (lf 1663171) (lf 1663171)) (node (lf 1958125) (lf 1153035864151556122) (lf 1958125) (lf 1958125))) (node (node (lf 1155085) (lf 1026916381478387758) (lf 1155085) (lf 1155085)) (node (lf 1450033) (lf 1026922977675739194) (lf 1450033) (lf 1450033)) (node (lf 48933972369429) (lf 1022425979681292348) (lf 48933972369429) (lf 48933972369429)) (node (lf 9445818464107209818288) (lf 1153040263674527792) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 10268893331) (lf 138552156397692) (lf 10268893331) (lf 10268893331)) (node (lf 12013854871) (lf 1135033558256894036) (lf 12013854871) (lf 12013854871)) (node (lf 122610245066907) (lf 6936651389728249266190) (lf 122610245066907) (lf 122610245066907)) (lf 2056411)) (node (node (lf 2214813711) (lf 126452897874022) (lf 2214813711) (lf 2214813711)) (node (lf 4765294659) (lf 1022418279878557708) (lf 4765294659) (lf 4765294659)) (node (lf 1876195) (lf 8191291198819703324692) (lf 1876195) (lf 1876195)) (lf 3178789))) (node (node (node (lf 1105927) (lf 3309929) (lf 1105927) (lf 1105927)) (node (lf 3959775243) (lf 1080962874132299828) (lf 3959775243) (lf 3959775243)) (node (lf 14027415695) (lf 1022431475360464928) (lf 14027415695) (lf 14027415695)) (node (lf 8389533805) (lf 1153022670414479392) (lf 8389533805) (lf 8389533805))) (node (node (lf 1140973581) (lf 963869285364187188) (lf 1140973581) (lf 1140973581)) (node (lf 3959840803) (lf 139651667968084) (lf 3959840803) (lf 3959840803)) (node (lf 52232641372183) (lf 1022431477776384068) (lf 52232641372183) (lf 52232641372183)) (node (lf 2007219) (lf 8560280143281303289912) (lf 2007219) (lf 2007219))) (node (node (lf 10805780631) (lf 138546787287045) (lf 10805780631) (lf 10805780631)) (node (lf 8120639513) (lf 9371972927815693402198) (lf 8120639513) (lf 8120639513)) (node (lf 16980353229) (lf 855771899660337166) (lf 16980353229) (lf 16980353229)) (lf 1720444884832141406)) (node (node (lf 1319057) (lf 1144052852743716988) (lf 1319057) (lf 1319057)) (node (lf 125907840311491) (lf 1022418280012775438) (lf 125907840311491) (lf 125907840311491)) (node (lf 9003074085041039229092) (lf 7305631311597431685142) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3162419))) (node (node (node (lf 598041) (lf 3408249) (lf 598041) (lf 598041)) (node (lf 15906250917) (lf 8855473082258443518004) (lf 15906250917) (lf 15906250917)) (node (lf 1712209) (lf 1022413883576811558) (lf 1712209) (lf 1712209)) (node (lf 8523735143) (lf 1153022670682914852) (lf 8523735143) (lf 8523735143))) (node (node (lf 14026940557) (lf 963872583764852794) (lf 14026940557) (lf 14026940557)) (node (lf 33538930286613) (lf 125358016757860) (lf 33538930286613) (lf 33538930286613)) (node (lf 118211661586583) (lf 140752723771472) (lf 118211661586583) (lf 118211661586583)) (node (lf 8389566549) (lf 140751448555600) (lf 8389566549) (lf 8389566549))) (node (node (lf 14698111123) (lf 1135024762902249558) (lf 14698111123) (lf 14698111123)) (node (lf 9224218816401005428890) (lf 9298239996915272777818) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 14967070935) (lf 8191201123528620867598) (lf 14967070935) (lf 14967070935)) (lf 3195139)) (node (node (lf 99517145063587) (lf 112161863958574) (lf 99517145063587) (lf 99517145063587)) (node (lf 127008023044291) (lf 1022413882368851988) (lf 127008023044291) (lf 127008023044291)) (node (lf 9076870067985174806694) (lf 999903580947988502) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3277117)))) (node (node (node (node (lf 548875) (lf 3260753) (lf 548875) (lf 548875)) (node (lf 15503581351) (lf 8486529190285791756334) (lf 15503581351) (lf 15503581351)) (node (lf 15638012101) (lf 1022425977131155478) (lf 15638012101) (lf 15638012101)) (node (lf 1080992018976014504) (lf 8191147086930162090010) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 1006739467) (lf 3539327) (lf 1006739467) (lf 1006739467)) (node (lf 105015240155303) (lf 1135009369000935482) (lf 105015240155303) (lf 105015240155303)) (node (lf 6107619411) (lf 140754334122032) (lf 6107619411) (lf 6107619411)) (node (lf 132507192074417) (lf 7969840213335401267248) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 1220629) (lf 117661435084807) (lf 1220629) (lf 1220629)) (node (lf 9002839869819446395028) (lf 1035947767908483156) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14564384969) (lf 7674638245168773726220) (lf 14564384969) (lf 14564384969)) (node (lf 2023639) (lf 1153043565162250332) (lf 2023639) (lf 2023639))) (node (node (lf 14832607393) (lf 125353386246244) (lf 14832607393) (lf 14832607393)) (node (lf 140200551866543) (lf 1135039055815180400) (lf 140200551866543) (lf 140200551866543)) (node (lf 17248755921) (lf 855780696156143636) (lf 17248755921) (lf 17248755921)) (lf 3178773))) (node (node (node (lf 1335443) (lf 3195229) (lf 1335443) (lf 1335443)) (node (lf 15637749927) (lf 8486340042399976734772) (lf 15637749927) (lf 15637749927)) (node (lf 14698504331) (lf 1022435873004388378) (lf 14698504331) (lf 14698504331)) (node (lf 1941675) (lf 1153042461221421082) (lf 1941675) (lf 1941675))) (node (node (lf 1155211) (lf 1080959577141149742) (lf 1155211) (lf 1155211)) (node (lf 11216124826914795094032) (lf 9298239979323086733370) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 48933972254741) (lf 1044959920737026108) (lf 48933972254741) (lf 48933972254741)) (node (lf 958547) (lf 1153049059767681072) (lf 958547) (lf 958547))) (node (node (lf 1253401) (lf 139651668025470) (lf 1253401) (lf 1253401)) (node (lf 16577257623) (lf 1144046255204073556) (lf 16577257623) (lf 16577257623)) (node (lf 9224362949183415074970) (lf 8191029986742780477454) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 14020088513050675347516)) (node (node (lf 6375612431) (lf 1144040758250029158) (lf 6375612431) (lf 6375612431)) (node (lf 14161584323) (lf 1022435872064864268) (lf 14161584323) (lf 14161584323)) (node (lf 1876069) (lf 1153043560330412052) (lf 1876069) (lf 1876069)) (lf 3309861))) (node (node (node (lf 581639) (lf 3375473) (lf 581639) (lf 581639)) (node (lf 1400971) (lf 8043744285419708792884) (lf 1400971) (lf 1400971)) (node (lf 16040730767) (lf 1044959918857977888) (lf 16040730767) (lf 16040730767)) (node (lf 16175177933) (lf 999903581619077152) (lf 16175177933) (lf 16175177933))) (node (node (lf 2214731789) (lf 1080962875541815348) (lf 2214731789) (lf 2214731789)) (node (lf 12550840499) (lf 1080981572004216918) (lf 12550840499) (lf 12550840499)) (node (lf 103367511432038389123694614) (lf 1044959921273897028) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 2056419) (lf 972881985733853244) (lf 2056419) (lf 2056419))) (node (node (lf 12416393365) (lf 139646433132549) (lf 12416393365) (lf 12416393365)) (node (lf 101716906541208) (lf 9372026971011221946454) (lf 101716906541208) (lf 101716906541208)) (node (lf 1826911) (lf 8191075022739054264334) (lf 1826911) (lf 1826911)) (lf 141304358953151)) (node (node (lf 3422871587) (lf 8412526041208705155118) (lf 3422871587) (lf 3422871587)) (node (lf 1026932878448541828) (lf 1022425976594284558) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1892455) (lf 8560009908611962896406) (lf 1892455) (lf 1892455)) (lf 3391797))) (node (node (node (lf 1187975) (lf 3539321) (lf 1187975) (lf 1187975)) (node (lf 15906349221) (lf 9372026952319524274228) (lf 15906349221) (lf 15906349221)) (node (lf 1513271052884049936) (lf 1022425978204897318) (lf 1513271052884049936) (lf 1513271052884049936)) (node (lf 17114734831) (lf 1153018272770555942) (lf 17114734831) (lf 17114734831))) (node (node (lf 1204243) (lf 1026922978548154426) (lf 1204243) (lf 1204243)) (node (lf 93091568025198314593337364) (lf 126457528385638) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 9076798002144061571270) (lf 140752723837016) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 7852433461) (lf 140752388079710) (lf 7852433461) (lf 7852433461))) (node (node (lf 981886983751221386) (lf 1035947769988956250) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 8389107771) (lf 9372081016405773746266) (lf 8389107771) (lf 8389107771)) (node (lf 14967087321) (lf 1153029266276384782) (lf 14967087321) (lf 14967087321)) (lf 3416479)) (node (node (lf 12148088997) (lf 981880382318870574) (lf 12148088997) (lf 12148088997)) (node (lf 4899528773) (lf 1022424877485293588) (lf 4899528773) (lf 4899528773)) (node (lf 66528037642343) (lf 8191345243114743496726) (lf 66528037642343) (lf 66528037642343)) (lf 3440961)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359063) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3288670247) (lf 9371972905825460846638) (lf 3288670247) (lf 3288670247)) (node (lf 8560262142083443769540) (lf 1022439171270885398) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 893003) (lf 8191183115727181119514) (lf 893003) (lf 893003))) (node (node (lf 9597722763) (lf 112161864065070) (lf 9597722763) (lf 9597722763)) (node (lf 131404458762415) (lf 9298122885732774887482) (lf 131404458762415) (lf 131404458762415)) (node (lf 14698602707) (lf 1022431476971077688) (lf 14698602707) (lf 14698602707)) (node (lf 141303419347121) (lf 1153024870511509552) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 10182981059645083369476) (lf 125358016864356) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 12416606359) (lf 1144034160575987796) (lf 12416606359) (lf 12416606359)) (node (lf 52233044189211) (lf 8191291194421656813580) (lf 52233044189211) (lf 52233044189211)) (lf 13872496543863466033208)) (node (node (lf 14832607373) (lf 1135032459483644004) (lf 14832607373) (lf 14832607373)) (node (lf 4094107681) (lf 1022395190134030348) (lf 4094107681) (lf 4094107681)) (node (lf 1153043565163249872) (lf 8117396136133673811988) (lf 1153043565163249872) (lf 1153043565163249872)) (lf 3293461))) (node (node (node (lf 106501) (lf 3514795) (lf 106501) (lf 106501)) (node (lf 12416589993) (lf 981896881033134132) (lf 12416589993) (lf 12416589993)) (node (lf 121509793800333) (lf 1022407286104293408) (lf 121509793800333) (lf 121509793800333)) (node (lf 1859787) (lf 855780696961450016) (lf 1859787) (lf 1859787))) (node (node (lf 1679501) (lf 1135002772669693998) (lf 1679501) (lf 1679501)) (node (lf 132503030849705) (lf 9372080998813587701818) (lf 132503030849705) (lf 132503030849705)) (node (lf 102762974726248130400632852) (lf 124807858864198) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 974899) (lf 140750240546872) (lf 974899) (lf 974899))) (node (node (lf 5972893719) (lf 117656804573268) (lf 5972893719) (lf 5972893719)) (node (lf 1107986675349635222) (lf 8412697199984778100822) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 191321265094740) (lf 6789095451536813932558) (lf 191321265094740) (lf 191321265094740)) (lf 9445872513900345131228)) (node (node (lf 6375530511) (lf 1135039056553410672) (lf 6375530511) (lf 6375530511)) (node (lf 8338874188302428700867) (lf 140752723214348) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 107598678058756990325784612) (lf 855768601662275606) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (lf 3260711))) (node (node (node (lf 1630343) (lf 3482023) (lf 1630343) (lf 1630343)) (node (lf 12550758563) (lf 8486484157588052852788) (lf 12550758563) (lf 12550758563)) (node (lf 14966907023) (lf 1022418281489170468) (lf 14966907023) (lf 14966907023)) (node (lf 1941733) (lf 8191345248612301635616) (lf 1941733) (lf 1941733))) (node (node (lf 5436088337) (lf 1135006071204577332) (lf 5436088337) (lf 5436088337)) (node (lf 1466531) (lf 1026940575498928218) (lf 1466531) (lf 1466531)) (node (lf 122610110881991) (lf 1022438074980466758) (lf 122610110881991) (lf 122610110881991)) (node (lf 1728691) (lf 1153029269363392572) (lf 1728691) (lf 1728691))) (node (node (lf 14564139161) (lf 981902375571374166) (lf 14564139161) (lf 14564139161)) (node (lf 11585104750433446281242) (lf 8855464095949909688410) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 8523604055) (lf 1153012773601722382) (lf 8523604055) (lf 8523604055)) (lf 9445881521099734106302)) (node (node (lf 12013838499) (lf 8043618181331607306286) (lf 12013838499) (lf 12013838499)) (node (lf 12027664485213765386246) (lf 1022439170734014478) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 108203214755541699262988326) (lf 8117360108436166410262) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3277113))) (node (node (node (lf 1187973) (lf 3391869) (lf 1187973) (lf 1187973)) (node (lf 1062946280492531852) (lf 963882482926272570) (lf 1062946280492531852) (lf 1062946280492531852)) (node (lf 1712329) (lf 140752723427366) (lf 1712329) (lf 1712329)) (node (lf 1958119) (lf 8191237165519779430438) (lf 1958119) (lf 1958119))) (node (node (lf 1812127763) (lf 1135009369000722437) (lf 1812127763) (lf 1812127763)) (node (lf 103916265447589) (lf 1135039061183922288) (lf 103916265447589) (lf 103916265447589)) (node (lf 9076798002144061472918) (lf 1044959923018727518) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 138554908639412) (lf 1153040265016705092) (lf 138554908639412) (lf 138554908639412))) (node (node (lf 14832378011) (lf 119855693889626) (lf 14832378011) (lf 14832378011)) (node (lf 12685107381) (lf 1080989262948466788) (lf 12685107381) (lf 12685107381)) (node (lf 14967054545) (lf 1153040261392826382) (lf 14967054545) (lf 14967054545)) (lf 3178761)) (node (node (lf 1368103) (lf 1135002771931168814) (lf 1368103) (lf 1368103)) (node (lf 5436416069) (lf 1022438071625023508) (lf 5436416069) (lf 5436416069)) (node (lf 66527500738633) (lf 6789122479731647971354) (lf 66527500738633) (lf 66527500738633)) (lf 3195205))))) (node (node (node (node (node (lf 548869) (lf 3211591) (lf 548869) (lf 548869)) (node (lf 10847144907794660253702) (lf 9371909855430677545006) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 7047159881) (lf 1022405086409916438) (lf 7047159881) (lf 7047159881)) (node (lf 132506789404873) (lf 8191075029336124031002) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 1384593) (lf 3539325) (lf 1384593) (lf 1384593)) (node (lf 26941189316623) (lf 112162669264954) (lf 26941189316623) (lf 26941189316623)) (node (lf 14027432081) (lf 1022425978875985968) (lf 14027432081) (lf 14027432081)) (node (lf 1974385) (lf 8117396151526836600880) (lf 1974385) (lf 1974385))) (node (node (lf 14161191059) (lf 1144016568994218042) (lf 14161191059) (lf 14161191059)) (node (lf 134702591025301) (lf 981902372551442516) (lf 134702591025301) (lf 134702591025301)) (node (lf 66526426882073) (lf 1153002877862707212) (lf 66526426882073) (lf 66526426882073)) (node (lf 8523800679) (lf 1153042464174211142) (lf 8523800679) (lf 8523800679))) (node (node (lf 14832328845) (lf 1144034161046044762) (lf 14832328845) (lf 14832328845)) (node (lf 16980091067) (lf 9372081021903331885156) (lf 16980091067) (lf 16980091067)) (node (lf 17248805025) (lf 1153003977911222292) (lf 17248805025) (lf 17248805025)) (lf 3326217))) (node (node (node (lf 1138823) (lf 3277145) (lf 1138823) (lf 1138823)) (node (lf 7046766629) (lf 9298239972726016966702) (lf 7046766629) (lf 7046766629)) (node (lf 13758980291) (lf 792718203456716826) (lf 13758980291) (lf 13758980291)) (node (lf 811051) (lf 990896381961666586) (lf 811051) (lf 811051))) (node (node (lf 11476885643) (lf 963865986695086126) (lf 11476885643) (lf 11476885643)) (node (lf 8781505959783715651750) (lf 9298140900131284402234) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 981902380672499858) (lf 140752723574840) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 9445818464107210014928) (lf 1153029268558086192) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 1237015) (lf 13691297912) (lf 1237015) (lf 1237015)) (node (lf 16577405095) (lf 1144039658134208596) (lf 16577405095) (lf 16577405095)) (node (lf 104576584816600607743361050) (lf 5903633721598635327502) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 1007675)) (node (node (lf 990895282450497676) (lf 1080990363332509798) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 175925887369248) (lf 1022407284762116108) (lf 175925887369248) (lf 175925887369248)) (node (lf 1153042465383121056) (lf 1153024868632461332) (lf 1153042465383121056) (lf 1153042465383121056)) (lf 3326231))) (node (node (node (lf 1220741) (lf 3408231) (lf 1220741) (lf 1220741)) (node (lf 3959808043) (lf 1135019268364009524) (lf 3959808043) (lf 3959808043)) (node (lf 8707854107422429315212) (lf 124807321747488) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 9224444023323630321834) (lf 8117396142730743578656) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 11745222795) (lf 112162266734644) (lf 11745222795) (lf 11745222795)) (node (lf 1466419) (lf 131955086458964) (lf 1466419) (lf 1466419)) (node (lf 52232775721031) (lf 17181728958) (lf 52232775721031) (lf 52232775721031)) (node (lf 2056437) (lf 8117540271112959230008) (lf 2056437) (lf 2056437))) (node (node (lf 5972959257) (lf 131950321729620) (lf 5972959257) (lf 5972959257)) (node (lf 8120639541) (lf 8486529212276024311894) (lf 8120639541) (lf 8120639541)) (node (lf 1810651) (lf 1153006176531857422) (lf 1810651) (lf 1810651)) (lf 2089087)) (node (node (lf 270361) (lf 138547525812344) (lf 270361) (lf 270361)) (node (lf 11953940559313576148996) (lf 1022407284896333838) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 134705812644005) (lf 6493974572352735019030) (lf 134705812644005) (lf 134705812644005)) (lf 3457327))) (node (node (node (lf 335889) (lf 3539315) (lf 335889) (lf 335889)) (node (lf 11476967565) (lf 8855464075059188760628) (lf 11476967565) (lf 11476967565)) (node (lf 1071978771065159822) (lf 1022438072698765348) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 7584211047) (lf 1153049058693939232) (lf 7584211047) (lf 7584211047))) (node (node (lf 14026940559) (lf 112162668756999) (lf 14026940559) (lf 14026940559)) (node (lf 31339638579237) (lf 1144034165810774106) (lf 31339638579237) (lf 31339638579237)) (node (lf 135804250415255) (lf 1022438075651555408) (lf 135804250415255) (lf 135804250415255)) (node (lf 8121131093) (lf 1153042463503122492) (lf 8121131093) (lf 8121131093))) (node (node (lf 6107127819) (lf 117656670634070) (lf 6107127819) (lf 6107127819)) (node (lf 9224227824150620029098) (lf 9298194960918998990938) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1827031) (lf 8191183109130111352846) (lf 1827031) (lf 1827031)) (lf 17249050865)) (node (node (lf 88255274414891845003001860) (lf 1026932876904267822) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 15503794375) (lf 1022405086275698708) (lf 15503794375) (lf 15503794375)) (node (lf 9076870068535266394310) (lf 1153022669743390742) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3506491)))) (node (node (node (node (lf 548871) (lf 3342663) (lf 548871) (lf 548871)) (node (lf 11745419427) (lf 981880384332185646) (lf 11745419427) (lf 11745419427)) (node (lf 15638012103) (lf 1022420479572934678) (lf 15638012103) (lf 15638012103)) (node (lf 8855486620552901755048) (lf 6936768489915630878746) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 1646761) (lf 3441023) (lf 1646761) (lf 1646761)) (node (lf 11142328842320922066958) (lf 1026922976333430842) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 1728595) (lf 1022439173015715888) (lf 1728595) (lf 1728595)) (node (lf 13577312605488510795824) (lf 7231970450385677025328) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 12013756563) (lf 13691314260) (lf 12013756563) (lf 12013756563)) (node (lf 6936804533563976614036) (lf 117655797940308) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 103972048106303450790821912) (lf 7674566187574735667212) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 2089207) (lf 1153043564356943952) (lf 2089207) (lf 2089207))) (node (node (lf 14832378005) (lf 1080989263820882020) (lf 14832378005) (lf 14832378005)) (node (lf 2072765) (lf 1135033558257041510) (lf 2072765) (lf 2072765)) (node (lf 17248788689) (lf 1153012774004375572) (lf 17248788689) (lf 17248788689)) (lf 3260685))) (node (node (node (lf 1204363) (lf 3473755) (lf 1204363) (lf 1204363)) (node (lf 11342766245) (lf 918836590645035060) (lf 11342766245) (lf 11342766245)) (node (lf 1794251) (lf 124807321698330) (lf 1794251) (lf 1794251)) (node (lf 1941731) (lf 8117540254620284813338) (lf 1941731) (lf 1941731))) (node (node (lf 1206973497100812292) (lf 1035923580733145134) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 3288719377) (lf 9298185936127558189114) (lf 3288719377) (lf 3288719377)) (node (lf 46734814781461) (lf 1022435875286089788) (lf 46734814781461) (lf 46734814781461)) (node (lf 9445818464106941382832) (lf 8191345257408394657840) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 14429659287) (lf 138552156323847) (lf 14429659287) (lf 14429659287)) (node (lf 12819161239) (lf 1144040757645852756) (lf 12819161239) (lf 12819161239)) (node (lf 9224371956933029675210) (lf 7305586271203111387150) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 2056379)) (node (node (lf 6375612443) (lf 1135033558995271782) (lf 6375612443) (lf 6375612443)) (node (lf 5033730115) (lf 1022424876948422668) (lf 5033730115) (lf 5033730115)) (node (lf 1892579) (lf 1153035863748902932) (lf 1892579) (lf 1892579)) (lf 3195173))) (node (node (node (lf 122887) (lf 3391851) (lf 122887) (lf 122887)) (node (lf 1433771) (lf 98964100251700) (lf 1433771) (lf 1433771)) (node (lf 14966988999) (lf 1022435873407041568) (lf 14966988999) (lf 14966988999)) (node (lf 8389501029) (lf 1153024869437767712) (lf 8389501029) (lf 8389501029))) (node (node (lf 2214731791) (lf 981883683739484212) (lf 2214731791) (lf 2214731791)) (node (lf 3959840787) (lf 981902380201885782) (lf 3959840787) (lf 3959840787)) (node (lf 103367511432038939215151174) (lf 1022435875822960708) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2023651) (lf 1153042463234687032) (lf 2023651) (lf 2023651))) (node (node (lf 12416393367) (lf 138547391594580) (lf 12416393367) (lf 12416393367)) (node (lf 11511308765289616048152) (lf 9298194958719975735382) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 1810637) (lf 7305631307199385174030) (lf 1810637) (lf 1810637)) (lf 1720444884832075870)) (node (node (lf 1335331) (lf 1144052852877934716) (lf 1335331) (lf 1335331)) (node (lf 918844288368394372) (lf 1022420479036063758) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 8707908163813707907236) (lf 7674566193072293806102) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3195187))) (node (node (node (lf 598057) (lf 3424633) (lf 598057) (lf 598057)) (node (lf 12685025421) (lf 1035926878395613236) (lf 12685025421) (lf 12685025421)) (node (lf 184725470322760) (lf 1022418281623388198) (lf 184725470322760) (lf 184725470322760)) (node (lf 7449927727) (lf 1153024869706203172) (lf 7449927727) (lf 7449927727))) (node (node (lf 11879587985) (lf 963872583899070522) (lf 11879587985) (lf 11879587985)) (node (lf 31339638464533) (lf 1135032464114155620) (lf 31339638464533) (lf 31339638464533)) (node (lf 135804653068487) (lf 1022438076188426328) (lf 135804653068487) (lf 135804653068487)) (node (lf 8389566517) (lf 140751985426520) (lf 8389566517) (lf 8389566517))) (node (node (lf 12550627467) (lf 1144031961552699399) (lf 12550627467) (lf 12550627467)) (node (lf 9224227823600260169882) (lf 9372026973210245202010) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 140202699612375) (lf 1153024868229808142) (lf 140202699612375) (lf 140202699612375)) (lf 3227907)) (node (node (lf 12148056227) (lf 1135019267961356334) (lf 12148056227) (lf 12148056227)) (node (lf 15503909063) (lf 1022418280415428628) (lf 15503909063) (lf 15503909063)) (node (lf 1908841) (lf 140750240268310) (lf 1908841) (lf 1908841)) (lf 3350935)))) (node (node (node (node (lf 286739) (lf 3342673) (lf 286739) (lf 286739)) (node (lf 8486285992611741450374) (lf 8855464071760653877294) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 14564335817) (lf 1022431474689376278) (lf 14564335817) (lf 14564335817)) (node (lf 909421) (lf 8560081968405024210970) (lf 909421) (lf 909421))) (node (node (lf 1812045835) (lf 13691314181) (lf 1812045835) (lf 1812045835)) (node (lf 97318524477583) (lf 1144016568389894202) (lf 97318524477583) (lf 97318524477583)) (node (lf 5839151123) (lf 1022420481854636088) (lf 5839151123) (lf 5839151123)) (node (lf 132507191877809) (lf 8117414165925346115632) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 10182836929063844724740) (lf 117661435486294) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 9002857884217955877012) (lf 1080983764853276756) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14564384921) (lf 1153018271025725452) (lf 14564384921) (lf 14564384921)) (node (lf 66527500640313) (lf 1153049062720471132) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 12684796045) (lf 1135032458745249797) (lf 12684796045) (lf 12684796045)) (node (lf 17114325167) (lf 1144046255204139120) (lf 17114325167) (lf 17114325167)) (node (lf 14564335777) (lf 1153018271562596372) (lf 14564335777) (lf 14564335777)) (lf 3195157))) (node (node (node (lf 1597587) (lf 3342685) (lf 1597587) (lf 1597587)) (node (lf 11879653541) (lf 9371783757939645825076) (lf 11879653541) (lf 11879653541)) (node (lf 121510062301381) (lf 1022438072027676698) (lf 121510062301381) (lf 121510062301381)) (node (lf 1958115) (lf 1153043560733065242) (lf 1958115) (lf 1958115))) (node (node (lf 13758472331) (lf 95666438078510) (lf 13758472331) (lf 13758472331)) (node (lf 11879702697) (lf 9372026955618059157562) (lf 11879702697) (lf 11879702697)) (node (lf 51132995510293) (lf 140752723607612) (lf 51132995510293) (lf 51132995510293)) (node (lf 958515) (lf 8117414170323392626744) (lf 958515) (lf 958515))) (node (node (lf 1677910037) (lf 139651667968007) (lf 1677910037) (lf 1677910037)) (node (lf 855785096216887446) (lf 138546787582036) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 9224371956382669815962) (lf 8559964868217642598414) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 14020088513050675216444)) (node (node (lf 1812127759) (lf 131950321795184) (lf 1812127759) (lf 1812127759)) (node (lf 13624729795) (lf 1022438071088152588) (lf 13624729795) (lf 13624729795)) (node (lf 57731139018789) (lf 1153049057888632852) (lf 57731139018789) (lf 57731139018789)) (lf 3326245))) (node (node (node (lf 1171591) (lf 3408241) (lf 1171591) (lf 1171591)) (node (lf 11745452195) (lf 963869284357554228) (lf 11745452195) (lf 11745452195)) (node (lf 14966939847) (lf 140752723378208) (lf 14966939847) (lf 14966939847)) (node (lf 1974509) (lf 140750240350240) (lf 1974509) (lf 1974509))) (node (node (lf 3288473613) (lf 1080962875676033076) (lf 3288473613) (lf 3288473613)) (node (lf 12148170915) (lf 117661435363414) (lf 12148170915) (lf 12148170915)) (node (lf 122610110882003) (lf 140752723673156) (lf 122610110882003) (lf 122610110882003)) (node (lf 2056403) (lf 990896384243367996) (lf 2056403) (lf 2056403))) (node (node (lf 14563877013) (lf 139646903238740) (lf 14563877013) (lf 14563877013)) (node (lf 1531963) (lf 1135024762164019286) (lf 1531963) (lf 1531963)) (node (lf 69825364451415) (lf 8560009904213916385294) (lf 69825364451415) (lf 69825364451415)) (lf 141304358887615)) (node (node (lf 3422904355) (lf 9371756733043346669614) (lf 3422904355) (lf 3422904355)) (node (lf 1026932878649892996) (lf 1022431474152505358) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 57731273252903) (lf 1153009475603660822) (lf 57731273252903) (lf 57731273252903)) (lf 3424565))) (node (node (node (lf 1253511) (lf 3187075) (lf 1253511) (lf 1253511)) (node (lf 15906152589) (lf 1144013269855305780) (lf 15906152589) (lf 15906152589)) (node (lf 1513271052884049936) (lf 1022435873809694758) (lf 1513271052884049936) (lf 1513271052884049936)) (node (lf 1974511) (lf 1153022670817132582) (lf 1974511) (lf 1974511))) (node (node (lf 1543675923) (lf 1026922978682372154) (lf 1543675923) (lf 1543675923)) (node (lf 93091568025198314593222676) (lf 1135033563625783398) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 8191327264458147414166) (lf 1022439175968505948) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16980549861) (lf 140753059168360) (lf 16980549861) (lf 16980549861))) (node (node (lf 10805797013) (lf 1035947770123173978) (lf 10805797013) (lf 10805797013)) (node (lf 68723570860085) (lf 1035953266674679908) (lf 68723570860085) (lf 68723570860085)) (node (lf 14967087313) (lf 1153030365788028942) (lf 14967087313) (lf 14967087313)) (lf 3514795)) (node (node (lf 125906229469349) (lf 1026916379263664174) (lf 125906229469349) (lf 125906229469349)) (node (lf 5436416071) (lf 1022425976996937748) (lf 5436416071) (lf 5436416071)) (node (lf 66527500755017) (lf 8560280124589605617686) (lf 66527500755017) (lf 66527500755017)) (lf 3522881)))) (node (node (node (node (lf 1138821) (lf 3424599) (lf 1138821) (lf 1138821)) (node (lf 3825541159) (lf 8855473078959908634670) (lf 3825541159) (lf 3825541159)) (node (lf 1663051) (lf 1044959918186889238) (lf 1663051) (lf 1663051)) (node (lf 892971) (lf 8117414153830718210074) (lf 892971) (lf 892971))) (node (node (lf 10403029131) (lf 112161863352327) (lf 10403029131) (lf 10403029131)) (node (lf 131403519221903) (lf 9371909862027747311674) (lf 131403519221903) (lf 131403519221903)) (node (lf 14430134467) (lf 1022435875017654328) (lf 14430134467) (lf 14430134467)) (node (lf 141303419314385) (lf 972881984928546864) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 10182981059645284720644) (lf 125358016880740) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 12819308711) (lf 1035953265466703956) (lf 12819308711) (lf 12819308711)) (node (lf 51133398278171) (lf 1153035863212032012) (lf 51133398278171) (lf 51133398278171)) (lf 13872496542763149099064)) (node (node (lf 846764701211852940) (lf 1144039658134208517) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 4094042145) (lf 1022398488668962828) (lf 4094042145) (lf 4094042145)) (node (lf 999920078052524192) (lf 8560117993903508357140) (lf 999920078052524192) (lf 999920078052524192)) (lf 3326229))) (node (node (node (lf 172037) (lf 3391845) (lf 172037) (lf 172037)) (node (lf 15637815465) (lf 1026932877306921012) (lf 15637815465) (lf 15637815465)) (node (lf 8707854109071898132676) (lf 1022408385615937568) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1859755) (lf 7674638256163890004000) (lf 1859755) (lf 1859755))) (node (node (lf 1171471) (lf 1144009971790233646) (lf 1171471) (lf 1171471)) (node (lf 132503030849681) (lf 117661435084884) (lf 132503030849681) (lf 132503030849681)) (node (lf 102762974708232082422267924) (lf 124808529952848) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 811059) (lf 7969876246530466807864) (lf 811059) (lf 811059))) (node (node (lf 2214797333) (lf 119855693643860) (lf 2214797333) (lf 2214797333)) (node (lf 1107989974287171734) (lf 8855419057754612645974) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 191323345494106) (lf 855768601125404686) (lf 191323345494106) (lf 191323345494106)) (lf 9445872513900345131196)) (node (node (lf 1288081172622163990) (lf 1144046255673950320) (lf 1288081172622163990) (lf 1288081172622163990)) (node (lf 1613893) (lf 1022398488803180558) (lf 1613893) (lf 1613893)) (node (lf 107598678076771388835266596) (lf 7305604289999667413014) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3309863))) (node (node (node (lf 139271) (lf 3539313) (lf 139271) (lf 139271)) (node (lf 12550758539) (lf 8855419039062914973748) (lf 12550758539) (lf 12550758539)) (node (lf 16040845455) (lf 1022420480512458788) (lf 16040845455) (lf 16040845455)) (node (lf 16980484301) (lf 8560280130087163756576) (lf 16980484301) (lf 16980484301))) (node (node (lf 5436219409) (lf 1144013270325116980) (lf 5436219409) (lf 5436219409)) (node (lf 1466515) (lf 1035947774753685594) (lf 1466515) (lf 1466515)) (node (lf 135804653084887) (lf 1022439174492110918) (lf 135804653084887) (lf 135804653084887)) (node (lf 9224480056518695862450) (lf 1153030368875036732) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 7969822190145161576596) (lf 1026938371845161046) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 11585104750433446215706) (lf 1026940569861783642) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 1576329145188302934) (lf 6936768483318561112078) (lf 1576329145188302934) (lf 1576329145188302934)) (lf 9408965512754617893054)) (node (node (lf 8338730055520019054755) (lf 8412553062806469427246) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 12027736542807803314182) (lf 1044959917650018318) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 131407277777063) (lf 8191147084731138834454) (lf 131407277777063) (lf 131407277777063)) (lf 3359035))) (node (node (node (lf 1253509) (lf 3416479) (lf 1253509) (lf 1253509)) (node (lf 1062952877965000844) (lf 981896881435787322) (lf 1062952877965000844) (lf 1062952877965000844)) (node (lf 1974481) (lf 1022418282294476848) (lf 1974481) (lf 1974481)) (node (lf 16040911023) (lf 8191345251910836518950) (lf 16040911023) (lf 16040911023))) (node (node (lf 3422773267) (lf 1135009369605242938) (lf 3422773267) (lf 3422773267)) (node (lf 103916265447573) (lf 1144046260438679664) (lf 103916265447573) (lf 103916265447573)) (node (lf 9076798001593970114710) (lf 140753059471464) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2023543) (lf 1153042464039993412) (lf 2023543) (lf 2023543))) (node (node (lf 10403094669) (lf 119855828107354) (lf 10403094669) (lf 10403094669)) (node (lf 12685107381) (lf 9298240002412830916708) (lf 12685107381) (lf 12685107381)) (node (lf 17248805081) (lf 8191345238716696985614) (lf 17248805081) (lf 17248805081)) (lf 3211529)) (node (node (lf 56628003266595) (lf 1144009971320127534) (lf 56628003266595) (lf 56628003266595)) (node (lf 5973286981) (lf 1022439171136667668) (lf 5973286981) (lf 5973286981)) (node (lf 66527500738601) (lf 855771900465643546) (lf 66527500738601) (lf 66527500738601)) (lf 3227973))))) (node (node (node (node (node (lf 90119) (lf 3227975) (lf 90119) (lf 90119)) (node (lf 11342766243) (lf 8412697177994545545262) (lf 11342766243) (lf 11342766243)) (node (lf 13490512069) (lf 1022407285433204758) (lf 13490512069) (lf 13490512069)) (node (lf 132506789404841) (lf 1153009475872096282) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 1646737) (lf 3359103) (lf 1646737) (lf 1646737)) (node (lf 11142328842871013457958) (lf 1135019268766662714) (lf 11142328842871013457958) (lf 11142328842871013457958)) (node (lf 132505178579089) (lf 1022431476434206768) (lf 132505178579089) (lf 132505178579089)) (node (lf 62129454063665) (lf 8191183127821809025072) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 10403111059) (lf 13690896389) (lf 10403111059) (lf 10403111059)) (node (lf 103915996881045) (lf 1026938369496236116) (lf 103915996881045) (lf 103915996881045)) (node (lf 66526426865737) (lf 1153003977374351372) (lf 66526426865737) (lf 66526426865737)) (node (lf 8523800663) (lf 1153043563685855302) (lf 8523800663) (lf 8523800663))) (node (node (lf 14832607387) (lf 1144034161180262490) (lf 14832607387) (lf 14832607387)) (node (lf 1548469) (lf 1080990362460094566) (lf 1548469) (lf 1548469)) (node (lf 14832836817) (lf 855768601528057876) (lf 14832836817) (lf 14832836817)) (lf 3178765))) (node (node (node (lf 1204359) (lf 3342681) (lf 1204359) (lf 1204359)) (node (lf 3825606697) (lf 9372026949020989390894) (lf 3825606697) (lf 3825606697)) (node (lf 14698520779) (lf 1022413882771505178) (lf 14698520779) (lf 14698520779)) (node (lf 614443) (lf 999903581216423962) (lf 614443) (lf 614443))) (node (node (lf 13624369291) (lf 963865986829303854) (lf 13624369291) (lf 13624369291)) (node (lf 8781442908838841073806) (lf 9371927876426256826426) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 51133264076883) (lf 124807321976892) (lf 51133264076883) (lf 51133264076883)) (node (lf 9445818464107210014896) (lf 1153030368069730352) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 5838675991) (lf 13691314296) (lf 5838675991) (lf 5838675991)) (node (lf 16577405079) (lf 1080990361923141716) (lf 16577405079) (lf 16577405079)) (node (lf 104576584825607806998102042) (lf 6493929531958414721038) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 2072827)) (node (node (lf 990895282853150860) (lf 1080990363466727526) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 175925618933792) (lf 1022408384273760268) (lf 175925618933792) (lf 175925618933792)) (node (lf 827491) (lf 936853186030469140) (lf 827491) (lf 827491)) (lf 3359007))) (node (node (node (lf 1351813) (lf 3424615) (lf 1351813) (lf 1351813)) (node (lf 3154468875) (lf 1144026467618766900) (lf 3154468875) (lf 3154468875)) (node (lf 8707854109071898083468) (lf 1022424878290599968) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1941613) (lf 8191183119025716002848) (lf 1941613) (lf 1941613))) (node (node (lf 783705509597364358) (lf 98964972666932) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 3959857203) (lf 13691191380) (lf 3959857203) (lf 3959857203)) (node (lf 52232775720983) (lf 17181925566) (lf 52232775720983) (lf 52232775720983)) (node (lf 2007267) (lf 1153040264211398712) (lf 2007267) (lf 2007267))) (node (node (lf 5973155865) (lf 131950455947348) (lf 5973155865) (lf 5973155865)) (node (lf 66524279119913) (lf 1026938370838528086) (lf 66524279119913) (lf 66524279119913)) (node (lf 14832853197) (lf 6493974567954688507918) (lf 14832853197) (lf 14832853197)) (lf 14093884496544902529118)) (node (node (lf 270353) (lf 139646903238776) (lf 270353) (lf 270353)) (node (lf 97926681115941660810297348) (lf 1022408384407977998) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 128108474179749) (lf 6789122477532624715798) (lf 128108474179749) (lf 128108474179749)) (lf 3522863))) (node (node (node (lf 598033) (lf 3252619) (lf 598033) (lf 598033)) (node (lf 12685025445) (lf 1026919679140855860) (lf 12685025445) (lf 12685025445)) (node (lf 1071978771065127054) (lf 1044959919126413348) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 8523751535) (lf 6936768495413189017636) (lf 8523751535) (lf 8523751535))) (node (node (lf 10805715085) (lf 112162669387834) (lf 10805715085) (lf 10805715085)) (node (lf 29140480991253) (lf 1035953272311824484) (lf 29140480991253) (lf 29140480991253)) (node (lf 122609976631495) (lf 1022439175163199568) (lf 122609976631495) (lf 122609976631495)) (node (lf 8121131061) (lf 1153043563014766652) (lf 8121131061) (lf 8121131061))) (node (node (lf 6107389979) (lf 117656804851798) (lf 6107389979) (lf 6107389979)) (node (lf 9224227824150620029082) (lf 9371981937213971415130) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 17114587351) (lf 8560117990604973473806) (lf 17114587351) (lf 17114587351)) (lf 141304291885296)) (node (node (lf 10773348927598900822020) (lf 1035940076159025198) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 14430036163) (lf 1022407285298987028) (lf 14430036163) (lf 14430036163)) (node (lf 9076870068535266394278) (lf 8191201127926667378710) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3522875)))) (node (node (node (node (lf 155659) (lf 3211601) (lf 155659) (lf 155659)) (node (lf 127005338427555) (lf 9298140893534214635566) (lf 127005338427555) (lf 127005338427555)) (node (lf 14027399365) (lf 124807321665558) (lf 14027399365) (lf 14027399365)) (node (lf 1049465172316979368) (lf 855780696558796826) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 7379454317793767374980) (lf 3473791) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 97318524510375) (lf 1080966172667183162) (lf 97318524510375) (lf 97318524510375)) (node (lf 5839167571) (lf 1044959919931719728) (lf 5839167571) (lf 5839167571)) (node (lf 13577312605488242360368) (lf 7305757426680649449520) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 14161240211) (lf 117661435084805) (lf 14161240211) (lf 14161240211)) (node (lf 9002857885867424759972) (lf 1135024762163740756) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 12691900403601495359512) (lf 1153009474932572172) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 16577781975) (lf 8191345279398627213400) (lf 16577781975) (lf 16577781975))) (node (node (lf 12684894349) (lf 1080989263955099748) (lf 12684894349) (lf 12684894349)) (node (lf 12819325103) (lf 1144040757646000230) (lf 12819325103) (lf 12819325103)) (node (lf 14832771233) (lf 6789194534027151147028) (lf 14832771233) (lf 14832771233)) (lf 3293453))) (node (node (node (lf 1335435) (lf 3490139) (lf 1335435) (lf 1335435)) (node (lf 11879653543) (lf 8043618184630142189620) (lf 11879653543) (lf 11879653543)) (node (lf 1663115) (lf 1022424877887946778) (lf 1663115) (lf 1663115)) (node (lf 2056429) (lf 1153040262198132762) (lf 2056429) (lf 2056429))) (node (node (lf 147335430619140) (lf 1035923580867362862) (lf 147335430619140) (lf 147335430619140)) (node (lf 7583703087) (lf 9371972912422530613306) (lf 7583703087) (lf 7583703087)) (node (lf 51133264076869) (lf 1022438074309378108) (lf 51133264076869) (lf 51133264076869)) (node (lf 9445818463007429755056) (lf 1153042462697816112) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 14429642899) (lf 138552156414076) (lf 14429642899) (lf 14429642899)) (node (lf 16577454247) (lf 131949449314388) (lf 16577454247) (lf 16577454247)) (node (lf 9224371956933029675162) (lf 7674521152677973508110) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 2072701)) (node (node (lf 2214780943) (lf 1144040758115811430) (lf 2214780943) (lf 2214780943)) (node (lf 13356277955) (lf 1022425976460066828) (lf 13356277955) (lf 13356277955)) (node (lf 1859779) (lf 1153040261795479572) (lf 1859779) (lf 1859779)) (lf 3227941))) (node (node (node (lf 188423) (lf 3457387) (lf 188423) (lf 188423)) (node (lf 1400995) (lf 1135006070466052148) (lf 1400995) (lf 1400995)) (node (lf 14027382927) (lf 1022438072430329888) (lf 14027382927) (lf 14027382927)) (node (lf 16175177957) (lf 972881983854805024) (lf 16175177957) (lf 16175177957))) (node (node (lf 3288473615) (lf 1026919680013271092) (lf 3288473615) (lf 3288473615)) (node (lf 11289668610479358230546) (lf 1026938376475672662) (lf 11289668610479358230546) (lf 11289668610479358230546)) (node (lf 103367511432038939215151126) (lf 1022438074846249028) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2023635) (lf 1153043562746331192) (lf 2023635) (lf 2023635))) (node (node (lf 14563877015) (lf 138546787287047) (lf 14563877015) (lf 14563877015)) (node (lf 12416622761) (lf 9371981935014948159574) (lf 12416622761) (lf 12416622761)) (node (lf 2072797) (lf 7674566188674247294990) (lf 2072797) (lf 2072797)) (lf 14093884496544902529118)) (node (node (lf 2617548835) (lf 810743596075876398) (lf 2617548835) (lf 2617548835)) (node (lf 8412634141899923931268) (lf 124807321600014) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 9003056068993060733092) (lf 8117288050842128351254) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3277107))) (node (node (node (lf 79791760605869320014184452) (lf 3449251) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 15906250893) (lf 9371981916323250487348) (lf 15906250893) (lf 15906250893)) (node (lf 184723389874192) (lf 1022420480646676518) (lf 184723389874192) (lf 184723389874192)) (node (lf 8523735087) (lf 140750240383012) (lf 8523735087) (lf 8523735087))) (node (node (lf 14027071633) (lf 981886982274367546) (lf 14027071633) (lf 14027071633)) (node (lf 33538661720085) (lf 1144039663368912996) (lf 33538661720085) (lf 33538661720085)) (node (lf 122609976533143) (lf 1022439175700070488) (lf 122609976533143) (lf 122609976533143)) (node (lf 7852564565) (lf 999920076306759772) (lf 7852564565) (lf 7852564565))) (node (node (lf 14698111115) (lf 1026940570734198874) (lf 14698111115) (lf 14698111115)) (node (lf 1548349) (lf 1135026961187274842) (lf 1548349) (lf 1548349)) (node (lf 17114587355) (lf 999903580411117582) (lf 17114587355) (lf 17114587355)) (lf 3260675)) (node (node (lf 15369281699) (lf 1144026467216113710) (lf 15369281699) (lf 15369281699)) (node (lf 8486466154191170060422) (lf 1022420479438716948) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 62129454243941) (lf 1153029266813255702) (lf 62129454243941) (lf 62129454243941)) (lf 3375425)))) (node (node (node (node (lf 548883) (lf 3391829) (lf 548883) (lf 548883)) (node (lf 1384489) (lf 1026916380605972526) (lf 1384489) (lf 1384489)) (node (lf 15638077641) (lf 1022435872735952918) (lf 15638077641) (lf 15638077641)) (node (lf 893027) (lf 1153018271965249562) (lf 893027) (lf 893027))) (node (node (lf 1812062219) (lf 810743599364210734) (lf 1812062219) (lf 1812062219)) (node (lf 131403519221927) (lf 8412679170193105797178) (lf 131403519221927) (lf 131403519221927)) (node (lf 6107586627) (lf 124807321944120) (lf 6107586627) (lf 6107586627)) (node (lf 132507057856721) (lf 8191201142220318539824) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 10182981044251920580612) (lf 119860458725466) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 9002857885867424645268) (lf 119854821228628) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 119311374549144) (lf 1153024868095590412) (lf 119311374549144) (lf 119311374549144)) (node (lf 13872496543863466164312) (lf 1153049062854688862) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 14832279693) (lf 1135032459349426276) (lf 14832279693) (lf 14832279693)) (node (lf 139650796044462) (lf 9372081028500401651824) (lf 139650796044462) (lf 139650796044462)) (node (lf 17248755873) (lf 7231952420594004721684) (lf 17248755873) (lf 17248755873)) (lf 3227925))) (node (node (node (lf 1597603) (lf 3277151) (lf 1597603) (lf 1597603)) (node (lf 12416524453) (lf 112162266316852) (lf 12416524453) (lf 12416524453)) (node (lf 130306155323589) (lf 1044959918455324698) (lf 130306155323589) (lf 130306155323589)) (node (lf 1958091) (lf 1153049058291286042) (lf 1958091) (lf 1958091))) (node (node (lf 1187981) (lf 95666572296238) (lf 1187981) (lf 1187981)) (node (lf 11879702673) (lf 1135009369001230394) (lf 11879702673) (lf 11879702673)) (node (lf 64327672045589) (lf 140754334220348) (lf 64327672045589) (lf 64327672045589)) (node (lf 974947) (lf 8560136028093227171896) (lf 974947) (lf 974947))) (node (node (lf 2214797335) (lf 139651668041854) (lf 2214797335) (lf 2214797335)) (node (lf 1107989974287270054) (lf 139646433427540) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 1810525) (lf 1153003977508569102) (lf 1810525) (lf 1810525)) (lf 14020088513050138345532)) (node (node (lf 6375563287) (lf 131950456012912) (lf 6375563287) (lf 6375563287)) (node (lf 14161600707) (lf 1022439170599796748) (lf 14161600707) (lf 14161600707)) (node (lf 107598678076773038304280644) (lf 5903651740395191353366) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3162407))) (node (node (node (lf 1237127) (lf 3441009) (lf 1237127) (lf 1237127)) (node (lf 12550791339) (lf 9298122882434240004148) (lf 12550791339) (lf 12550791339)) (node (lf 13624729743) (lf 1022408385884373028) (lf 13624729743) (lf 13624729743)) (node (lf 16980484325) (lf 1153030366995988512) (lf 16980484325) (lf 16980484325))) (node (node (lf 5435957261) (lf 98964972961844) (lf 5435957261) (lf 5435957261)) (node (lf 12148170899) (lf 1135024767532761174) (lf 12148170899) (lf 12148170899)) (node (lf 119311441748167) (lf 1022431477910601798) (lf 119311441748167) (lf 119311441748167)) (node (lf 1859795) (lf 999903583498125372) (lf 1859795) (lf 1859795))) (node (node (lf 12416458905) (lf 139647037456468) (lf 12416458905) (lf 12416458905)) (node (lf 33539064487963) (lf 9372081014206750490710) (lf 33539064487963) (lf 33539064487963)) (node (lf 6376087639) (lf 1153009475066789902) (lf 6376087639) (lf 6376087639)) (lf 141304358756543)) (node (node (lf 11208532131) (lf 918836590242381870) (lf 11208532131) (lf 11208532131)) (node (lf 1630279) (lf 1022435872199081998) (lf 1630279) (lf 1630279)) (node (lf 108203214782563847118798918) (lf 6789194535126662774806) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3473717))) (node (node (node (lf 1384583) (lf 3219847) (lf 1384583) (lf 1384583)) (node (lf 846773498378748044) (lf 9372080995515052818484) (lf 846773498378748044) (lf 846773498378748044)) (node (lf 1712333) (lf 1022438072832983078) (lf 1712333) (lf 1712333)) (node (lf 16175194287) (lf 1153024869840420902) (lf 16175194287) (lf 16175194287))) (node (node (lf 1812111379) (lf 1080966174076698682) (lf 1812111379) (lf 1812111379)) (node (lf 101716973740197) (lf 1144040762880540774) (lf 101716973740197) (lf 101716973740197)) (node (lf 9076798002144061571222) (lf 1044959922884509788) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16980549813) (lf 1153035866970128452) (lf 16980549813) (lf 16980549813))) (node (node (lf 10805797005) (lf 1080983766262743130) (lf 10805797005) (lf 10805797005)) (node (lf 8389107765) (lf 9298194966416557129828) (lf 8389107765) (lf 8389107765)) (node (lf 17248805085) (lf 1153035863346249742) (lf 17248805085) (lf 17248805085)) (lf 3547567)) (node (node (lf 15369412773) (lf 1035923578652622894) (lf 15369412773) (lf 15369412773)) (node (lf 5973286983) (lf 1022431474555158548) (lf 5973286983) (lf 5973286983)) (node (lf 66527500754985) (lf 1153042460952985622) (lf 66527500754985) (lf 66527500754985)) (lf 3547567)))) (node (node (node (node (lf 1204357) (lf 3178841) (lf 1204357) (lf 1204357)) (node (lf 7046766631) (lf 1035923579860729902) (lf 7046766631) (lf 7046766631)) (node (lf 6107521091) (lf 1022405086678351898) (lf 6107521091) (lf 6107521091)) (node (lf 909411) (lf 1153024869035114522) (lf 909411) (lf 909411))) (node (node (lf 10403045515) (lf 112161864081454) (lf 10403045515) (lf 10403045515)) (node (lf 105015105904783) (lf 8412697184591615311930) (lf 105015105904783) (lf 105015105904783)) (node (lf 14430134419) (lf 1022438074040942648) (lf 14430134419) (lf 14430134419)) (node (lf 141303419314353) (lf 990896383438061616) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 12147925139) (lf 126457528508518) (lf 12147925139) (lf 12147925139)) (node (lf 12819308695) (lf 1080989262411497556) (lf 12819308695) (lf 12819308695)) (node (lf 104576584825608357357961290) (lf 1153043559793541132) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 1024123)) (node (node (lf 990879889287708812) (lf 1144039658604183652) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 3825606689) (lf 1022399588180606988) (lf 3825606689) (lf 3825606689)) (node (lf 1153043565163249824) (lf 1153022669609173012) (lf 1153043565163249824) (lf 1153043565163249824)) (lf 3162391))) (node (node (node (lf 303109) (lf 3424613) (lf 303109) (lf 303109)) (node (lf 15637881001) (lf 1035940076561678388) (lf 15637881001) (lf 15637881001)) (node (lf 8117504253868195217548) (lf 1022413883174158368) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 2056395) (lf 8117360113933724549152) (lf 2056395) (lf 2056395))) (node (node (lf 3154255887) (lf 837768495663366196) (lf 3154255887) (lf 3154255887)) (node (lf 16174686377) (lf 119860458373204) (lf 16174686377) (lf 16174686377)) (node (lf 102762974726246480931749908) (lf 124809066823768) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 679987) (lf 8117450199120411656248) (lf 679987) (lf 679987))) (node (node (lf 3825410069) (lf 119855827861588) (lf 3825410069) (lf 3825410069)) (node (lf 1107989973884518550) (lf 981902374564741206) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 191323345494100) (lf 7305604285601620901902) (lf 191323345494100) (lf 191323345494100)) (lf 9445872513900345000124)) (node (node (lf 1288081172622131214) (lf 1144046255204073479) (lf 1288081172622131214) (lf 1288081172622131214)) (node (lf 55531042021443) (lf 1022399588314824718) (lf 55531042021443) (lf 55531042021443)) (node (lf 130307766132933) (lf 7674539171474529533974) (lf 130307766132933) (lf 130307766132933)) (lf 3326247))) (node (node (node (lf 204807) (lf 3359091) (lf 204807) (lf 204807)) (node (lf 11879669925) (lf 9298140896832749518900) (lf 11879669925) (lf 11879669925)) (node (lf 1071978771065159878) (lf 1022424878559035428) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 2072813) (lf 1153042461624074272) (lf 2072813) (lf 2072813))) (node (node (lf 9731956877) (lf 1144013270459334708) (lf 9731956877) (lf 9731956877)) (node (lf 12550824099) (lf 1080983771027472474) (lf 12550824099) (lf 12550824099)) (node (lf 122610110881943) (lf 1044959921408114758) (lf 122610110881943) (lf 122610110881943)) (node (lf 2007157) (lf 1153035866433257532) (lf 2007157) (lf 2007157))) (node (node (lf 1269787) (lf 1035945571099918422) (lf 1269787) (lf 1269787)) (node (lf 94905178115550791936065562) (lf 9371972930014716657754) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 14967070935) (lf 8191147080333092323342) (lf 14967070935) (lf 14967070935)) (lf 141304359002353)) (node (node (lf 1351717) (lf 112161863663662) (lf 1351717) (lf 1351717)) (node (lf 98531217821732469624815622) (lf 140754333843470) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 135805324288199) (lf 1153018271696814102) (lf 135805324288199) (lf 135805324288199)) (lf 3391803))) (node (node (node (lf 1384581) (lf 3441021) (lf 1384581) (lf 1384581)) (node (lf 1062952877562298508) (lf 1026932877709574202) (lf 1062952877562298508) (lf 1062952877562298508)) (node (lf 1712273) (lf 1022420481317765168) (lf 1712273) (lf 1712273)) (node (lf 2089199) (lf 1153043561538371622) (lf 2089199) (lf 2089199))) (node (node (lf 10134659219) (lf 1135009369000722439) (lf 10134659219) (lf 10134659219)) (node (lf 134702859493557) (lf 138552156323960) (lf 134702859493557) (lf 134702859493557)) (node (lf 1777753) (lf 5903597691702104670220) (lf 1777753) (lf 1777753)) (node (lf 8523817079) (lf 1153043563551637572) (lf 8523817079) (lf 8523817079))) (node (node (lf 12684845205) (lf 1135026961791287386) (lf 12684845205) (lf 12684845205)) (node (lf 139100906021045) (lf 9372026978707803340900) (lf 139100906021045) (lf 139100906021045)) (node (lf 14967054497) (lf 1153042460416114702) (lf 14967054497) (lf 14967054497)) (lf 3227913)) (node (node (lf 10846892702916925472774) (lf 8043744282121173909550) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 7047028805) (lf 1044959918052671508) (lf 7047028805) (lf 7047028805)) (node (lf 66528037642281) (lf 7305631313796454940698) (lf 66528037642281) (lf 66528037642281)) (lf 3260741))))))
set_option maxRecDepth 524288 in
private def p32759 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x127c01c40a98c7a02a281bc141008240da054c63b01523eaa83ece4d1d720e7c74d507b8cd6176283cc05500b20a9a83bc05b09e91d3e33687050e9d39e66b882851cf141d633a842308c941ce8378033020e085419f507180ee00a40fc506f80ae016419f506d8cea41ae23c86aaa0d3091433787dd8e3e1f72833c6e90c9a1cce38f8732a0cb094413d50639cda36941768eb8a0c3010c0248483088d3c8679083a28e6b1c7c39a4f2d848a3cb282fc1fb05560a1a7c5c67508fa1aaa3adc3910eb51f763998f8b0fb941762aa8746a0b722143fa83a09f8f1c7c7e38732a06f12cc81b44d789ae1b7282cc2c705e1413602180472099415e02180470572093413d50558c721aaa3e0c8890f81414e10c8c78a06740cc037505180de40cc058504f8cea11f4352504d84a2410a3adc6730eb5412e02180470d4e18e413d50498ce2179a823ced11cd616d476050459e8e1fba821c38104fd210642d8840a0831ca43968299072d40fe33585d68eff219c3bf806ea03711cc80d806ea04301bc81081e2a07b1ba432685a706260c440ef836f0b721ccc81dc83f10de21fa81cc29304291e7e43a879ea04f055c813486190fa218436047818f0201ba81bd035022e20843cac8770f2940d61fe8510a0671e243be50318916023a817c6f110c721bc43186c08fa721f43e9482390ce208a816c80f0f1321dc3c4502b872e0cda814c159204f03b4047502586e207dc46d502381de023a810c7ad0ef91e063c0811710a21e6280fc5111f0701bc7c18824a037406c3bf501d9046406e4338810a0330b0404747af90ce1eba80bc99f1346023a80ac0e5011d404e79083a0a023056c047500f8272051c267500d9e4a1bac30d8730a0030d748008526a0170cfc19b8107029a04c2804c22103c5401e7f885330c8a128c2508253200b093c01c500385c20b7c7db50018fce1fdc4184fff8e521c2433c875a9ffb09240f1481d90de20727fdc5590e99221e3fb87e69093216c42447dd910e1f743a4c7210e921aec1ac4ff98e421c1c3a44ff79e8e21e27fac3731eab1c940b38f2306b6189c7aa4ff38e0a19ac3a34ff18c761b5c2994fef885a19127f6c6830c893fae2f7868a9fd308ec1a94fe788f2118a7f2c42308793f8e209808e9f731cb478d836b1e3a0b7c1708fb89fc33e0c0374f1b8e5a190c12d825d1e353f7e2f1860e9fbb194c35244fb8cce13ea7edc6670e8d3f6632a842d1f993f5e38587589fab1c7c383874a90f71cb42a281710a6214bc32186db06d91dce3b9887a8ef3195424184428a471cbc3b344fb8e4613ec3bc8522905319844144fd384a20e04414c0bb04f91de641487470ef21ac443c87309f5b222441445238e46148c29086211f593f461f68f189f9f3f2c32244fb8e3e221c44587790ee621e441585230a42186c359873089eb13ec36784f49f9b19d43224fcb885e10ac01c4fc98e421cc47e3c7c71f8b1c84382866b0e913f0e2d6867b07da1c3c2f54fc188463e827dfc6eb14993ef61ca875a905f16b42d882148eeb1dd44174fbb90fa20aa7dcc433086200e27dbc429084a00e27a2cf4510553ed605383b9021e00e27d9c3830cbe09e27d8c5ef0bb13ebe423888c9f5b1ae43a34fab8b5e16c401c474d8e421d327d4c54b0cba1d027d3c68b1f4b21ec43e88549f473c7c4294fa18cc23da27cfc6671f3b1c843a44f9b8b561bd432b85ca9f3316ac32d8f688f8f3e2c44347778eee1f1a423c86f108d3e5e1228286909b22343a34629909a18a27cac0e905853e1e3a78f87050d213e314882d10b6213a7c9c0bb04fd1d1e39087469f23056c1a94f8f848a0abc1434f8d90523e2e44488788f8b216c3e24f898e420914146874f1f0f1f1442d888e9f0b03fc0914f8390a21e027c0c0590bba0a5c10a4317808e08b40eb81f8861b0c3436583169eff126c2974f7d820a040c36e4f7b85a60d927bcc71302613dde16883389e331c4478c4f758b0a160c3554f7389aa137436e4f71821e14ac2524f6f808a054c0474f6d86220c3437c82390c1d3dae02c824d049e08527b4c72d04a219127b3c67b1ecb108c32240018026000425983c29ec7004c00084b507853d8602c8231011d13b61268661084e1912273c4ed09ce1b727afc05b081a023a7aec17502f20c527adc189031e0c527acc4170d3a18423d6c8770f59200e43a88029eaf12040474f558d7e14927a9c25104fe06141b54f518e4e195c37a873c9e9f105c0474f4d90f21de43ee885f06b218943604f4b8c2e1874360835910c621bc3f04f378e56158479b4f498d0611a27a3c8890fb93d163b9888a9e871c8433782450e9a3ccc1ae4f4185a60c522e4c5ab0b913cfe38986dc9e7b1cac21385328feb1ddc3fa4f3b82ce0d8279cc7370c3a0d622b5c72b093615ac79bc42d0a593cd6395849b0ad610b429a4f2f8e423cd23efc7211e5e1de443c8f2b0fbe1dcc4458f358e961d3435886150e653cae1ad86b51e553cce4458f3190fa1f7a797c7210fba221c1ad86bb0e953cb616383589e570d7430e87329e531c84414882b0ef21dcc43c888b0e6218543a3484d90fa2132793c6e7068a1c6a792c723092214e428f4f238e46059c1ae4f218fde3c7e44488869e3b14cc36d836a9e3714cc25084a300713c662d6867d042617aa305c70d0eb91826304808d0c15) (ReplayFast.packedGroup 6 0xb6436e511990621dd444388912231448e35d88669e7319bc79c512183be16e288fc67b0e1e0fb42f2511d8832184a88dc62706c144663a6874b0c461aec1b0511786ea216a88ac66f0e99444e3758734a2231bdc39e485f8e1a1a0442f510f8e02218a433c24510cd4436126827ca2171be436e510981a602c2883c4910a41441634083930eb9440e2b4854d15f944060fb8314a1ff0df47bd436786fa0d9a87ec18706d941ee37c907aa1f71cc487cc7c70e95097612e836aa1ef1c3c36e50f588ee108c85dc67b217543ce04d8038a1e3153457d50ef8a02133a876c501097143ae0fb85ca86cf0b4c1b350e98dc21bac59750e78f9621e2872c64304f9438e3138526a1c30b4c18850df8702423a139c2730c89427e247909ea1bb1e543bd50db83ee436632d85d0a1af186c39850d586fe1d0a869c1711f71434621390b4a19f05c486550cd8cbe0e343a150cb884e151c29950c985a61b72863c6611fc94316201822b20353ca637f86e11e51430e32686e90e6143061288f7aa17f13cc2c3845ea17b07b413c50ad892242b2806c427201942ee1f6845ea1730ecc1e650b78e1219e43ac50b58cc202ec2214f299e52147c30d86210e621f1c3a350ad8dd614e443e8f290a3e222c85650b390d23c7c3a550b18fee2042857cf1f0a3e42b631087469d8717b41eb85e49bcb3b0c2648de4a15717b4854c4ff0e2d429e3e38732a14b06a426750a38e663fdc1ad503d8a9640f2850c3c3100201ba84fc5010999427632b86f50e75426e05084629037206c4344e579cb2395c2648dd4a1330d041875097813e031a84ac77310d5424e37185f10e314246169908f84a20daa846c37d06d5422e3be87bd03fd422612b83648fcf1f9c415507b83ee0c3a839c54d0b4921f67dd877310f94146094879f0edd40fe2a7873ea07b197439d503988ee108c22f5027849a1912804c42d2011409621685430a5940362a0852ca01719fc2b48758a013151429650078e1615c47c95001847a18327fec55f093614b27dec24506c13e4e33f875888c318dc2304f898a021c5a7c3c0532111028e02980a29ee300ec8284f538e3e40f27a5c72b200d3cee39290009e731c847c34f2d8e5a3d4a795c71f1e71028602a80a09e3b0b748394889a0de402a43ec71f2019186630c8f4a90ef1c7c795487586e64092437c66f1f1121b63968f1c90cf1c9479d48658b5241ea3a7c7210e9d1d6e394875a90bf1ca47de485b8e4a3cb242cc5a9207d214602c9038909708ec8134843807e3ff241fc03f201120f63308f9280030ff400044d589aa3dc22edc5a90bb50d76392835c8b6f169c2db4115807a04522ebc5a90bad079e01f81e683cb00fc0f241e3807e078a1e2c04107890f0e02083c2878f01041e340af807602ba056c03b015902c601d80b08253013c0944119807a0462100c0510401080e028820283ff01440ff411d807a04721e4c041079108160288204823700f408d4117807a045a1eec05307b90f7e02983de87b7014c1ed43e180a60f823a5c7210e9517662d485d8902f21f440b483b90fa20f23e5c8890f95206e44488429027222440d47a791121e9a00dc85100351ffe42887fe8f7721443dd47b190a21ec23c6c8510f1920264288812900f2144404476d90ce1db23fec8670ff91e5e43387968fef219c40347d98fee1f623d4c83b0f5120e642d8858906b21bc43647d590de1f5240cc86f103120ce437883e8fdb1fb441a48018fda2002413c7ed104d20563f68814901b1fb440647fb9072212a3e4c8390f911ef641c87bc8f6720e43d9478390ee1e0a3b5c8770ed51f3e43b88328f9b21dc3fd478590ea1e123b4c8750ed11ede43a87b68d83219436047cb90be1b02167c7cf059d1e163e582ce8f071f34167406f8f0a01ba3bec78300dd1dee3be806e8edf1dec037401b8ede006a3b8c77100351db63b6801a8ed71dac00d45bd83be16f23f3c7e70fee224c3a34fb18cca16a47d8482b8ab2059c1ad86bf0e420d7431386bb0c461d1c445887d1056149a1acc72506b10d86392836086b71c941ad435f8e4a0d7a398c71f0e611ce638f87388e6f1c7c39b45278e46149a28fc7230a3d148639185208a4b1c8c29245b98b4e16e22ddc5a70b7516f62d385bca09316b4824507588f241d2836c65320d93f4e3308fd2a0c3194c8304fd78e523f5a7bcc0571ef13e061178f809f0b01147c24fb384a23eca7d4c7271f513dfe3958f7e9ef71cb47bd4f59847e3d6210ac05904290fbe02d83ee8eb31ca43ac475d8e521d72305c7290c1514c639585308a5f1cac297436d8e5a0db229ac72b0a6914b6395852c8a671cac299473f8e4e1cfa0eec5b103b90eee2d783ba8bd716b42f5413180ae04c2063c055018d048e02281228b9716ac2e545cf8b56173a2f4c5ad0bd1179e2d685e68bcb16b42f241f9808e07e21e7c049079d0f3602483cc87a701241e943d180920f421eac04907a90d96396836486cf1cb41b343698e5a0da21b5c72d06d517362d585cc8ba316ac2e847438e4e1d0a3a0c7270e811cf6393873c8e771c9c39d5071808e41c282bc65520ad3fc63958ff0905f016441747698ed2006a844c0dd01470fd480d40a1818e02840518644a10f28a41578b92a10b0fbc2d783b70db9420e36e81110151097631e825d04b6420636e907f893a)) (q (ReplayFast.packedGroup 6 0x477a5f8cbf1096632e2943cb210bde2ca2942cac7158617c45604a718bde29c2941ca650be229aa614c5ab0b5a08fc307808b06a530862d585b119dd2f8e6148c2105da2f8a940c5b5188d49fe3ff87a2a4fb014c0278c12a4f7053493c4b098b5616b458485f1160d49e636686d709f2113427b5277896a292293accfd24e733cc38a8ca4a4e30d1451e526f8b5616c411c81f8a4db33542598cf2a4d7311c2598c4ca4d30b0435552678b5616bc1e852658b5a16bc26d83eea4c70a141595261857e08fc3535255808a495292fc40f07a14976650839f191d496e0ad808f047608dc13d5259842a0cea92bc7b70edd33be11b81f899bb3154652839f1921306e66e8cef0992306a92ac101013a3eaa929c38d24a31bd43a1524f82de05ac01c524d8cce1bfc7ce50eb8df243aa7efc40d1fbd48e602792391a6d3e0e7c1850aa4970fdc1d584b307be14344038824a493196c2e45247823249163ce88270a153f7e1198fde80c30ebc1e8405f801a017c030850b078e490e3ff8824a483053c91fc4e3247b102c28b523b885a119214bc297058548e60288d5b065a35c2195cf7906553e160a48f8485bf08bc11e85e884b70b7c12d8364a46f174411c85c8a46b19641e585d0a467198413f51f38dc647ca074c0e901e21102918c0e1212d48be21385410a6148b60af922b8926149a914c3910c1547968f28868a44f19342f890988d5f19441bf91108d5b1abc31586aca44b194c24186a4a447052c0985221910220e4344521f87da1c3c279505d8e0e41727dcc52b1f71487632d827ca43717e438b4f678b5a3d9a90cc3732145485e1de85b6a24b1cb489252158abe3dfa909c55f201948467ce862306b112ae3ea883510c60bcc255871aa41f1c6441a8856a0b30d1482c520d85b20d92905c6030ce21a927ebc6731fad48268a88f9ca40f15a485b5205868a0b1c430886b0e31480e2b18758a08b41141d052018e521c348ffc2d10db947f638886dca3bf199c37f85f923be3e727f2c4771fc94266447888d108220d42dc871903be42628f0c2ab23c147a68f4888ea3f7157c27951f983ee196c13c51f78d1616e441dc83b10a945a68b4888ca3eb17e42dc91f10e3147ce2fc85b6a3e320ec4355121908244828f7cf1f1f3947b616b811f062147ae140827d03da094c01c51e990721a2a8f3c1251eed479678f8746a3c71bb41ba8732a3c3077c13c45bd877a16f2875c65b21d5477e7d18688a3bb11dc1e651db85da078a8ecc10b02121b728dac4230d0646d28ebc0d1015a1e2c3fb83daa32b053c8ca51d5896603d408c51d38c5618dc2204447888e18c421f51d187e60eac08b91b30785473e32d85ca901b204423742018baa08041f0880d0f7d3d961e883cd0cb23d922dfc03b01ae1dba21bc413089619142df8437079d177e2ef84e107dd4736069803b009e03d43c051cb8c66190c22151c982ae03847f14001800202b28e3c30102454716327860ea38716242c386aaa3831be42e847a5901a1e928dfc4b307560f0a233c11305da12cc1898a4888c3118423347c98cf21d72159c77d0f920aca8cdd19b0f5546f61e191bb90021e4289dc089227546e68d98116a1a3151c86851b78c5618dc22151b58cc2409a8d9c8010f3946c63f783a2a35f1a1c78b4fa78c963e9a8d6c3f90efd46ae04682c2a353192c37683770e65469e388867d0426179a8d2c6310c8609e2368c65f067b1bdc3a14335867a1b4419a511d847e44728d1c14101ea132409451a18846110a8cfc66108894676015808ea3371edc1005199821a1b728cbc1db03f13df611c80331efa0c2c3cdc5c503f11e3e035806700da078c3d9879b0f1e460e8c18114a32b138c0985193a2fe078a8c8c32706361b728c7c5e30c210cae19586dca31b1ecc3c7518ba27e045a8c4c5c707a1461e07b8116a30b1e5408b5183801e02b28c0c7b70f5545fe3d9879aa2fb073c101517b85da04543cc878d0f6202b400881e4a2f3170c1e847499e3e3d1c3a446bd8db21b3419d46b78d6e1af48bbcf9d22eb3ccc1ac5173846a07e27d3cfa70e6145167e591449fc701247f151719fc201bc3d1880d0252005c1ed516f8b8e0f528b6c42322d7153485a4817902e21aa8b4c8350e313ca62aa8f28949b1bbc37886e31499459e30a8f9ca2cb1aec1ac447186420c7482442fd82a60bf41a9446d88da019c2384c7599b231d42ea8cf0a2c712c408b516181c60a6482080a0a2bf457c53a86f3166d457e37286e714a145763828fc51f5e21628adc111007145662a6843ca2af091414451558136031a8a9c7051f8a424c8a8c8351119453e2b28464a29b073c0f150f18a8a43c279fc72d05b23cfa1b4c25106d1452e365836a86db0b641b651498cf608442f55147822a1e543d051458cf61912878d0f10a9a2b7a8a1c25721fd45063708734a27f1e343cc513d858e0dc41ad513b81060b0a878c54f21e10db61c7825706d944e637f874aa1fb0b641c790fca207084c19f50f1a20643c2145c1fb051544de06b902d88ea40b40565103a206153457e9137215a15943838ad2a26f153456251038e8a440a89ac107026144ce16c8391225d44c60af90dea1fb095c87e9088a25f09441c08364a25b2244441874d0e9618543588730a257059c89351298c720db2893c37310ed0bd60ef82f4a24b) (ReplayFast.packedGroup 6 0x1e8c40383da85bb0c94740822b1d32088c733821d1ce231fc64082dd1efa0cbc74542dd864a3a041158e990446399c10e8e7100d2085c0798033006a31fc6408d9123123a342ee81f90f3616cc2e0834705ba139c7b58e8f230a4dc43084f6b805a009c00f8033006a177c840935c89cf0c94740803305ba08ac74c83331bb201b40168027003e00d463f8c811d261784747935d20fe1c4c27384f68bc312cc1d591a324fe0f1a1a3c035064a3a041118e6704563a648c48e8d1b22087473883331bb201a42e985e31d1e1784749935709920d1c92545e1864a3a041118e6704563a6410e8e710066085c2ee85e10f360ccc6ec8c7f19023dac28b81591c724da41998dd9021a4d9a7b5c3251d0208ac74c82231cce00cc10b81f90b821e6c10e8e71066637640168027003e31fc640907f1ed61b7413e810d1c1a06a471c937382b24c022eec035064a3a041118e6704563a648c48e8d1b22087473883331bb201a410b80f305c60b5c1888f6d0df2178c2ee86131d1e19549ab8e9326e3470c9798e94a3fb00cc10a82dd23f93dae7b585e126df0b7436e51858bba085433b86108a1b14348c28820a6db171c3075357899201a48ea879310064d5a921d2430a154dae0da8d5ca6d31b740879367835238329b2c15b26494d5e03683ab07b50c961928e6704324d5a9b1c43b26bf4a9c68845c588260f42192c3331bb201a407980350b8a1c4419287131ce2087c74c935b1d264d7474784c902521e843ca87cd26be0b8c1808d9123aa4d868c48e8ca6bf01b410b803303f216cc2e38e8d07560f1c2598d9102a64c929aec40d07dd17162e28e99043e4d5e738831d1d15492692481f88b8b4d5c2e2535b82b64d629abcc7f19023df46c8803505c64c741a8849f021e46247068e8d26ae3a4c9acc4190a2d4d5e1998dd900d203cc8ea87930f3e04a48d184c71d1e4d560da934f9d2e116c6ae45c598fe320416e83331bb2085c01981f90b8a1b740878e0d269e055c9a8c1a91c714d3e10b83528667085c63f8c8106663a0419183271ce2087c10c8e99269a399a199d34f18fe320410e8223045639c47338e9906664d429a9c027003e103c8115351a5da47629a7d34f1d020874738832d1d154d3e9a88e99269e085c63f8c8106461c44738934d0432399a9a7d34f1d324d4610f822b1ce20c8c740534f85c603fc6c8806d00d2019410b80f318fe32049a791d90df218243078685082e10642098e911d263a3425981190f322024239534f81fe0424361832706214d36085803323b24c743cd534b81ca4d266ae9347835e06ac6ec81071c194d1625983cd1d19442e168910a875300d41d4813109820f6a1d7c3af080e0f329a1c1771c194d062c28e9aa67f142c41087890f2a4cec6c892e1022e383400781771a224cf606b80aca67706240ba8d111c1a4ce606b92a68ae31c2c2b892fea647204440787f70f124c8c99bc3f507b54cd611f808ea66706ec6ae5331a3b204c2198c32906621b72997c4cb07b54cb607f8130a6570c8418c86dca65308e47af53278b2e3a6a992c23f06a54c8e00980aca35b014c8d65321803e009c047531f803a0094047531d86060bdc36e531b87ea11ba94ac78925294c661d883cea307204440787970f12460a98bc43b07994c5617b81f8a62708fc307531182460be418286dca61f19ec2f3530d827a461a985c4df2605462620991888f0300f43c05309807a05042008780a60f0eac2ea83dca60b024c05652698caa49a2981c14f22694c0602180e7011d40b61fd80d1012640b2229c44b08a6191297fc67f0eb94bf6230842308be46dc97dc68322a94be61b8885aa5ef1b8439951058ae24412368c3890da10a76148829d0c894bd607b92f3896a4742978c4b30f26045a8c6c0af231a4532977c0f705da04528c7c0890116463a976c5c5062d4bae0a784df02614ba60e7805120414b9e02883f90baa1df43de8202a5cb021c04283d125c700dc0fc52e181ee4b7e0a084b1248b491408b52dd89d2042c09852db8432073c0f252d9847e08dc2e54005900e3f8400283daa5af194c2224f4f81e23d3a96ac04107fa3f82653c6f70dea07e264bcc97194d4b4e2648c1ca5a34b4463f839f19294b461cd839d18f9325e1cd8c96a59f027c7d552c78c7a4b1a966c05700b21af2965cbef18b632541778beca59303345ea52c784fe4a9413e52c597ca050462652c38cbe1b1c1c692c18a9e1d0a95fc5f316394af606b80b0a577105422f52b985d604fc08a52a18b5a4a8457c8af38bde2bca950c5f90be22bc294ec5ab0b5a298c53385f314c9414e94e8cd307f633a2633d2a120a6319a95bc115002a078a95ac2ef22994ace34f8608a563051409e8bf8a55f18f495586d70db216ac3638059062e3eac188832302214ab606f9154a557011c021827ea553034c953c09501594a962d585b122e529c606e80cf17a929b65388a6ca5470bbc5244befa5462fbc1748be6a5470bac1768c5ca543089410f8c56a53f010401f8c5ea53b100c1ff8ccaa537073c810529981a6036c5d852978efe1dec3c592958f2a460a584cb0916194a4e071829905854a4631a863b08bd4a3e1808c20a51b01440268bc6a4c71a1c9314c6b98d6323c10d8c7898d708a410f8c6aa4cb102c932528b97ea13245f05289811602341a951df8c92))) (q (q (ReplayFast.packedGroup 6 0xf40348027003e04cc74684112602023c68880c9012a46b43c580ac8267014c0838e0d080600f403481331a22025406b9033267904ce0838e0d25ea4d32095cd91026601ac09e8135028238e46ec8e93020e38340958d11012a0ccc746923f1d1e0eac16e8e91090f10547b54333882204bc28b42dda67a1e2c3fe83c3096a0b72095cd91026a376409f8e8102823a4c09e8e3900d604cc0728e99004e4c0420584111d1e3a341d5812b100a1f341e184b5269904ae98383231ce103966c8802701ca04ac09e81411c720c94749412b81ca04ac7338d91004e007c1998e9308320c9471c8487011e037c9a44487804e0c9471c814f02b6376474082ed0bc23a3c07981150f261e7c09484cb20fa15f474b433381ca364403480f3006a09dc08b87930f321edc3ff848706663a341fe91bf07920f0c74785b3003210347ef860f1ce2174c10144879b2245ec072803504ee121c079806909b63a4498480db1c72170c20684131d1e474474645c383924c8226dc12b01ca36448bd803504ee121c07981170f3201a420b932109b63a3496a869704f209342e185d10c261a747c545c39efa170c3d24697882e196c34b86129efb1b2c364814b02ee04423d2ce390342033484b8d5c8b8700b40c88e39019a031c6ae44db806a0f32243c06901e6032407593091d210cce079803504ee045c3ce882722f601a401384391d224c2420080d10192036c6ae850b1fc638e40a58dd9098e132474b845b1d1d09de25984b11d1a3a54209931681cb36448bd8d110666039426d8e9302821e9407981170f3201a401a848704ee4c2496a8e911d1a170c9ab4277a6423a4c06980d7019638e474882771ab91e9603480f307e2105c2e08780890f03cc0a081170f3245ec034803501924c2496a8e911d1a170c3098487079d136e8bd806901e6009c00f8035083245e474691d71bb204d43d2808f0a2e03243c083f307f63a3c74884db1ef91e9609a806902b21e9471c8e8f07e647328ebc41922f601a40798027003e053c04780c923ae1e041f992411d1d475e0838e0d012a007c20c8027029e023c035813d027e38e47408f6b01c24d6c7488d5d0982138c74783ab23ad03966c88c7f1902039409a8141027e37647498e8124964762072cd11066636440798027003e045c07280c901a6035c0658e391d22357420b8f6b011e3a4c13bc14b269e37643c9879f2345039668883331b2204ac733917b01e601a43c083f1022e1e643d8878d004e007c01a8c7f190202b40088013012a024c7068d5d020e043c0868dd90dba09dc74985df1d1e47441fa8e8d1d220394047815b1d020bb40f285b326af184c23c83ce84ef03cc0348117261209dc748934f889e3a3a199d17b1b2200f4034803506663a4c0a084b309623a3474a8413079a10d474880d7080246163bf880ca2f7013c8c28dd88667364401a841906663a5425a8e8d22f20f442d984190256399c6c8806901e631fc640934f1bb204d49ab815902b638e474080d322f54d5e6408c7f083200b4013801f0066145c83f871326dd4d3e0a7927fa3b2139428b433388320ccc6ec8107029e383428b858b09be38e40d68e968667162c71c857303623a5a192c41926e50a06259934508763a3213bc3f70665057613b8633050104ae6c8812b1c72057401a91891d1a12cc25a8e9305bb162c74a415d9b2205746ec927f230a04ac71c814b05ba01a4079801f064a1e0474680c91ebe4744747534d83223a5293fcc7f1902050409f8e931d024d34925c4e526b5461601a805300a23a3c738812f081a178c1f74f6d80a61e02095c03526c205746ec8027003e46147b68e91082e04ac047426584ca19127b6c2dd02ba37640838e0d1b22036c87b8e93029e10647b650f781b604f403480f321ed46166c8815d1bb2041c706813d05ba01a40798087010603247b68e9321ef12cc840c78100a601340d6934f1d1d3db66c8813d02ba376463f8c8105ba04246c8803d00d200cc92085171d1e1304272805323b24d343b7879b1eda200c2e983e085bb05746ec83f1064a3a341fe83fb1d263a440a7847f2641057616e8e8f081a0c94746815d07fa0fec7498e91089a3df674b8f6b036238e27b5c15901de4c820aec2dd1d1e10346c88135009e00f4034802702ba3dac04180c90efe1e2c2f08e392602038468893051ab93dae00f8f5f0f4b056471c85e183623a5c22d934882bb0b7474783251d1a3644092801f1d2612cc2f087a51ebe07240ae47a5896604d4027806901e603243c045e1826a013c03480f30f02007c0648f5f02ae38e406d85dd819a3a442278d5c8b83035c748433389921e4c197c80307b50b7616e83f3064a3a3216ecd91026a013c01e806905ba3a4c20c83251d1a0eac19784cb1d2e17040378801066616cc1e384b50ae63a52199c033066607e22e0c027003e032404781591c72139e06d80cd1d220d1e2288d5c865f0eac197433385ae364416e8e93064a3a341d58419026a03cc63f8c8106663db42e986130caa19c41a384cb1d2e15ec2be86aa868f04a43d283de86670b5c20c802d004e007c019935b0606183c83f90f6864b00d48c442dd806600d49b091a30f421e5409a85e123aa16cc17181f880d30ccc6ec83251d0208ac74c82dd081a3a3c20c8e930992104c74683ab00da01a4197c0f30252) (ReplayFast.packedGroup 6 0x224046812b09820ccc09d8806866704ac072808d0982022419988078a2e3a4a3fcd30f07dd1a5e0879198866704ac02780690992131c7478e9705ba116c2268d5d1d2210041998e0d0202364401e877f0f164d1c34b8e38868f024c1a343338256131c74b84c91d1e116c9b5412b82560ccc71c85991d351e96072808d006a12cc25893451ed63a321a3c0cb015904ae1998e391d2204ac09d93271d2504ae3d28d9102563a340808e0d01ca0214046802d006a31fc64081b5036e357474b8e8b018e11743fc412b868e013c03480f30256177a3ddc3ab266d1e9601e804f01ca01a401a87a50f620d1c0958fe11d1a100c74c8233047208fc7388e671d02073c17681e50b6617121a3c3331c72035c68893430f4a201c3dd80d11aba03940428069005a0d1c0638e8b1d1e0a0c15093371ce200640ff47a58f461e923fcc29f1ec91e9607981288d2f05dc9828d108667013c03480f3006a04dc0d48e0d021e04340808d91007a0ccc74880db026641422efc7a30251170e0e781fe825701041fd8fe081cb039408080ff1c1a3764095935089b7105404744878816023a099c3f108060fd474c8e8f18fe32041fd84011d1a121c749412b81ca054409581332641121e8bc85df0db904ce0808e0d01fe3764070936a825704ac74880e500660fc40998e930832102c2088e991d1e3a341d5811f26761e2c3fe85c3078904ce07280ff1bb2040470681331d1e0d1e0db93548267039407f8dd9027604ac74880f309921a5c3c3933a825703940a880ff1bb2009c00f848701de4d4c749808f1d1a04ec1f8841708123a6474784c9075604cc3fc812b095e063474a413381ca03fc6ec80f30d2d04ae0728033078e16cc2da8e67023e07e2072c3470f4a052c0998e931b2220342598e8d01ca014c0268e8f1aba101c070932081cb36441a381071c1a1e940998e93101a12c474a812b01ca3a64202806909b600f43bd878903224d7a406c3470f4a052c26d80e51d3204cc74984050256364403480f3004e007c3c0811700a6013400687991d1e35743ff80e1011e101c1e18e8c8f4b136c1a380e51d3204cc749812b1b2238e40838e0d080a01a40799081020e38342588e951d3606b42bb8e968d3b025405685e18f22170640a846e89b70d1c0998e931b2200d426d84b309623a3474a85c11c72036c0698e911a22103c14045c182964d4c0c885c089b7136c74780c9068e039474c81331d2610140958d9101e6009c00f85e1011e05340a58e811c721c5406d80cd0a1a3a446ae84c508a23a5a2f0c4db1d1e03940998e9302561a7474885e101b6131471c93411d2d1a7626d8e8f01ca3a640998e93080a04ac6c880f3081e3a341d592f110060f6c0998e9309b63a3c2628e9708a2357406685831c71178674c8e93080a3a4406d80d71c7234440c8933f1d29136e0998e931b2200d426d8435896612c47468e95080e0ebc14084350b83170468844db82563644079811701920d1c0728e9902663a4c202812b004e007c3ce882709b63a34203808f029a3a042eec7150a21136e1a381071c1a039474c81331d2610146c884db1c7243dc2ee44db8f3a209c3cc87ff10120d1c06480e51d3204cc74984050256052c99084091d2240d41e485f908d90d1e0728e9902663a4c202812b1b2201a40798dd9009e0d1c74684b30f02136c26384c91d2e0b7474744db822e1e7441384050a150d1e6ec804f01ca3a640998e93080a04ac6c8803d00d21e942f08e390d3a136c1a3469d880a3df43d2804f101a1a727bec7a5009e00f403480f3081e3a4406d9050901b12c474a8405007a01a401a9345050210d46888e9101a616fc8d68fe110061e2c4088825015a11d428780130be60f7a34ec4b11d2a10143d2804f00d203cc01a8e8f080e0ebc14084351a221a7474847a5809e00f403484c709923a5c74782dd089a1dfc4068e908bc3039474c81331d2610140958d9101e6009c2f08e8f080e1e94688819126023a540ab84b11d021c5428647a58bc23a3c2038dd9009e039474c81331d2610140958d91007a01a43d28e8102ae4c8406480e10ef635743c493048f4b3a3c203840500d203cc01a87150a1a4d143d284b11d223dae21a8e948f4b013c34ec5bf0d2f1e7c09445e19bb2013c0728e9902663a4c202812b1b2201a4079803523461e843cf8795022e12c474a81911a2216fc748840f086a4d1221cc4390799170e2d985b503f2399a26dc0db1f050b76226845b1d2203446ae4133826638e416e8e8f0816170c6ec814f2642136c9a445c38bc23a3a26dc0df1c72116c74b81b11bb2041c0ce42dd826638e416e8e91082a136c6ec814f26964c8226dc1331c720b741a3ce91066706c49a383471d2d0b7609580e51d32364401e8069026638e406d83f900a603cc7f08799022a0b8c16e8dd90ede1edc0d481b1268e383474b8d5d1d1605a4199839705060a8473885d504090cce3ab8f9120f90b760998e39020e38340d081ad0ae63a5a099c1330afe3a5a099c2dd1d1e04cc6ec804f01ca3a642438e9108060564095806909960ccc2088e8d07560f6c40185bf1a2206dc9a14333804e007c04780e126650b760998dd902b2009c00f840b011e03846ae857f03763a5a099c159004e007c0998e8f0816072c0474133820e38340728e99090e3a440ac812b1b22)) (q (ReplayFast.packedGroup 6 0x1c0484951d78822145a888c65922213d3e11c8f4e9d1708e4745479b84721e6a8e6c2372629471e0a4932ca20b1c2c882514d843245328ddc64923e5468e32b9252a33b18b4963519982a6471a8c9c64f241545263889148a04b158481248658e0a219242cc70510b12146117885089ab0ecc26a475b8e1a1d6a06fc0df25f545ee026923880c3101c03047c98e121f2286dc6f921b545e634b80a702e545c61b882af208945be0d781b11ac9458e1bb82af20b646a2640c39124190b5e16b8c80a0073edc801816906d541663739058a22315449295005828249127a5c0bb0b56109c7a584450c8a05ac0b783cb2009411682292f8a21b0ae488650f7910e221439a50c99e8e0d62840c6f903ee20f491a8253049e00e416b811f062940d61c68549087140ce1c49110a0470ebc2f250118c2a18748bb4fe38e2217aa7c5c23b20213df620b86a1047a184a7b5c40101ba1dba7b2c4150a2d3d3e209936c8bbf035c1e491bb0161000e02984c922e2001400185de9d33023404386831d2f19d41614e9580da019405891bb07893a4e02c821100713a4631884649d1f1a0c2314e8d882645ba745c5c703f1122e241848b233a0f32740c0f70282458a738c1470efd399e32a86a88bbb051c2ee4e3980821ff43bf800d0785383607190969bb318e432184689b231e241a3429f853e19126aec62b0c7209e2688c23d1e9d320616a803898ff19d421186530c8929560a59022904b0fec257880da4860f0a403c72d21911fe61bb834520ce425484947bba1be3da43d2c16d02d23eaa2e7c2110bcd15b6329842320ea0a7614e850d81c60282273cfa50d19137e157868a887f19a414444398cae494221bd12f0cbe1b2c3a144358c661d0a16ec43f08861964030428185b2422213bc49b0ada14b2116c653047a1a847f1843c840319c42f2412b87564cba08cc4ef02610396991931a80d73f84412850e80d30f341d783b108bd0066072808d0112006426088070256376407f8d91020e3834072808d006a01ac03487a509623a4474a82811a22042606b869c80d70fdc0848e8e80d304ac6ec801902323a3c2628e9700d6014c07f8d9101e601a43c084e7268238e208cc11901ca01ac0958dd901fe364403480f3022e1e043ce8051104e39c4288823104663a0438a8e98823303940468035003213041f785d300d604ac6ec80ff1b22021403480f3005a046474880d11aba031c1058117050639c43c987b7040904662278d5d0256376416e8e97020e06e4706401980d604ac6ec80ff1b22039407980191d1e042408c8e99047208fc1008e671d023a4c176924701ca046474c82331ce2014400c8e8f04023a4c084806b0256376407f8d91007a041c7068069006a10d413b877b1a2204ce3c492a682330064747810900d604ac6ec80ff1b2200f40838e0d01ca023403480f3006a046474981331d1a10dc11b822d1d0239c438a80510a1a10d49a284b10ef63a543c49362886f04cc74681191d260064747810900d604ac6ec80ff1b2200f40838e0d01ca023403480351cce10dc21a934509623a5421d8d11254e1e2c3cb877f25de014474082311ce110de08c8e9300323a3c084806b0256376407f8d9101e64912099c13302323a4c74d80191d1e04ac6ec84ef1d2e042407f8d91020e38340d68e390b224b8474a413382323a4c0958dd901fe364425983bd0bda006474780e5011a00d409987f90d862c3438a8e81046e399c2e783338b6a2c1a099c1191d2604ac6ec80ff1b220394118822d1d02399c186871505da295208cc01904023a3a084c12b1bb2042408580e5011a00d40998e9102323a641ff91dd1d19046601a812b1bb2042c08481331d2201ac07f8d9101ca01a40798233047208fc7388e671d020bb41008e930f4a04643cc87b12299080609592411bb100660958dd901ca0224046803518fe320400c83f707e60fe47498e8d1d3245e493f40198256376407f8d9101ca080473882311d0208b473382ed00d6041c706808d00d200d497787930f32200c3d883db00320eac26f81e4840303940428069005a0ccc6ae80c7050608047338239087108061998d5d01ca10dc2288e9104023a04035812b1bb203fc6c8808d01e600d417681150f261e6440187b10f764b6c26fce8d0b660f4221bc2011d0201ac0958dd901fe36440838e0d01ca137c11c8e6725de039426f82391cce04ac6ec80ff1b22080474082ed06663574042802d018e1a0c1eb808d006a31fc64087930f32200c3d883db25b60eac2d98e8d1d160f3c14f8423086e117a26fc3331aba0394042802d018e0a0c03484399d3217541f0880b0f7a0812100c3331aba00b40728085018e0a0c0348237047e399c74c81cf04010cce0958dd900a601ac07f8d91007a01a4079833300320f6c40288030f2a1dbc06680d11c723a4408b87a50b2a3a4a199c12b1bb203fc6c880e506660f842ea8e99047208fc7338e8105da01ac0958dd901fe364403480f323260452199c12b1bb2041c706809700a601ac07f8d91007a0394046806901e600d440288030ed61dbc1d580d101963a3474884391a2101ae0958dd901fe36440838e0d01ca0224042808d00d200b40358141027e3a4c7408231247e08dc11f8e711d1e399c74c81cf0a2e130426f8e97066606e46ae4333818e0a0c100412b81ca) (q (ReplayFast.packedGroup 6 0x20c61c384a102de22ec45c88309baf0e1c250816f137626e4418d24f05ae1d460f691a502ba14b40be86c90629043623b91a0803304343b08763070e094c6eb87510682448c02381df24a600640b98e9d00620094059864723d5094e1c388290c86094c418811f02e51d466eb875115c5375e86d90eb23f2104c12983cd105b00d40b94751a3ea043c3f892530741043e7dd8f311eaa2a1a086c36f0ec2057c3b187510482190c1298173020e0434080830310622b8c087849106820e646c7912323da077c3618e9d0676185430d81fb0a4a20b43e2828713d920c68b5859921810c0e37c9100821f12443a8825302e6043c083863d06de057c3b1876123ea38fc2b492ff0c36149441887f5074e48046eb8ddb060606140ae4e3f8ec21d8c8fa91f71c7e4de497f4e3f8eae15dc2c28e508ea30dbc3b1876123f21d441a083990736448c0ef882915c6363c74e864704fa06140bb8e3e9b1f4dec6c7512382ba05f41864d8f8dca2a1c57689ed15f619a42fc883b0d1612bc42b8855106a3cc489187168ea30dbc8fc87630ec21ca49bb827d04f202ec05b80b3030a05f40bb909702e6041c08791f525ca1d5c2be87511ca2363c645931ca3eb47d49bdcaed26f3192457d53778ec61d8432386610ad24bfa728c39d1ca14bfe1b791f51d3a077c0ae80b7016606140bb909702e6041c972cd51073a376a74ec6e524a62bb44f68e9d15f5494e4f682af15f547de5be82af143147d63728aed13da2bec33482af0bf220ec34584af10ae20d438e516f87020a027dac70f209136768b68d9d0ec61d945814ebd82fa09fa72dc301247e07747da4e4783da09fa6ced1331b39379e0be830102b9373e06a80b09ad7366c25884b51d7935466a88dcf0376396a695c39b1ad6379c0d98d2a9ad706c40d78d6a9bc337847234d99839605d416181f30619365e6cb84af1b31391e7238dc7037635226f0d16f1bc206cc69450c18a9a02ec0d34ead86f64302693c1b31a4d376e75681b11bb5457e2b492fe9d9717cc3454eb788ee1192743ce871abe0c7c0d78ddc9baf3a1c0d88dd697132e4c5be85f117113a7e2fc8b8c9d0b1b3c29a4d9d8ece36748b68afc9b3b3674741c54f0da138ee32491f49b3b0e0c1408d9c9b1f3a1474184b11b1d36762a782510706197c21c87430d960dac74f82ab22763fa40b4812322be2bbc8fb8235047a3adc13f8177160217e46ce8ecb073639726cec5f91c76215c41991bb096a4dd46ce51f79f2a494a75bc23d1d6e17e45804eb7a6ea3ada8afc83d046a09a416192e501e2111a41dc6490bf220ec8dd4e9f870610e47d981df1fa62bbc74f82af13dd3a7e324915f160227bc74ec5f90cd247da41dc83b0d1538ee3248b010bf21a2c33489ee87630ec43224435886a0daa612c6690d1507c60f8803885030e3c140484f8e4630944274d939c7616440ba8e9f1b2638ec25885971d394dd65808345148d4dce530834516e14dc674f8d9309623a729b7c7030a021c6a9b6c15502454dae2fc8ec487d7016c1f58038909f213c292509b8c7218f4321909aa6d3053c09851038e22440a991d3230a593b162f98b789d7f029c04e84429b373b146cd84b31d7d4d9e2488524902f205c38b43b98772129291bd2370c22172219ac517029e056c19a5363a41a18e4305481b8e0219942f985d910361c629b0c447088601247db535f8e4612444304b0d8dfe1c1c58653578ab63f529aac5590e9544862fc86e30c9247a492682ab111e448413c5353847e103430953518caa1aaa82fc6710d52417c82450bd849e42f29a7c2d103da4d0a9a6c14d02614d2e1098711234e0cdc9a4c5ed06821c629a3c2af23d14d162fc84dea687095410681dca683193437485b8a67f1514999533b8dfe1b843f887ef0ee63c7c8b3873289bf19a426f53378caa153424180bb107a110c0f68fb6a6671284927852f0a62128c2198038a65f08440ee44a1894210c4296519f884e02ec8cf532d84ae0b4c107932783da0772991c6d70c894c5e16990de8b7b120c05d91cb088e16f441e53158cc202ec13e815d034e472c0f981211eaf12147ab5311886210cc9278039023e0682983d3070db614b2983c5310a5a1b24250830f03da493a97dd1e90dfe0e6495f52f18cea158423252ef8caa4b9e1288278a5ab0c34963c269034d4afe2fc92b5a2d24932957d289047e184a8f4c6670c9249342fc91e8a19321e431190c8a4ff093432a86449e7715640b3874d0e96188c31086b91e753fae1578feaa2db11dc8b650d38a8a434a909c49b2425498616c836aa2e71984919917304f9494e89d82c30246072c0d3520fa41e1a2a928d1512499429e8538f9ca0631224818524b8ab22c52923d1e31fee445a922c5f9257d45e616c90dea28b16b48a2425d8e5a097231fc63f22f1000e1fb800289170124245480d87fa2032072c0d701c9463610c918ca487087c973523f82a64c42002c053000947f631692aea10b016c842504586e24112840c3872101177e1fd85de89bf192c26f4fb9905e47f2294c5291f711ade30f86b68fcf15643f345dd880a177252ac05714a910de1c68436a47304fc977523587fe4c1a885c5ab2215482e10c92b4a3e7195493051dd827a045a8e4c23f239146fe1fb91bea3ab04ec8ea51db8446476a878c55321e121f629c887ca127) (ReplayFast.packedGroup 6 0x643eb8b00a04b1ef43b84fef82be380a7c4c2db2685380e2168e029d9310cc21882d7007207b41874ebf8a9e1d9a6e9c4271ba53a7615c86530d52398605d90b52396111c13d84252311396e122835c9b370e1c05d91cb10511f5e8b680190fae366c3b28afc9c8b1954733858109124ccc1e681ef0b99378624d86dc9bb73eb47a38f549b3b0e1c37c90db21d607dc181907b25b2104c0ae80b71edd366e00c8b028faf006434287670a9e45b43eb4d998dca36723ebcd9b003239146cc86850ece0dc416383450d0a0e348d18ddb1bc21f5c5774d999b3200645234e518d0610b42b0933304aa4c8a722cd991b360064523834522e227ba718c1ab074917a638885e89c2b469c5b348738dca4dba3ecc6e50fb11f5e37287d705e612c425a8e150e391f5e37287d68fb31f5441a82f309621c723ebc7d70fb2210443991bb095e1c72716c6831fdd387638187189bc30d141b88eb51dc637843044e1b86e2416270cc3d1088d383e1098336897b47041de84bc9c171c44109833a9c0715842984de1a34e4d4c78c4ddb8bda469c9b54dd388ee1584341845e897b1b942e583130bda044c25e4d9d8e063e2240bc08b0112184a25ec8170979150e2a187430d9240926cdcd9d003245b45444d9980321a1474187669b2f07ec6c7c341066d02962a680bb04ee0292695c5ed21d5043e16a810e804b19fc75b40199b3a00643b080251c2634aa255c6e5095534ae69591ec9ad704c419d4d2b8ec61d846b5815f02ce363c1a28e0f1a55363e7078a5e9ad71d846b583451aa935ae3b187611aaa0dc489e8f470fde0e846b582af0c1535ae8b689ec9aab45b45224d2b96d645c45074d098a8a15aa012d16d15fd00666ce8025003121762b19332804b384c01247c3a102094a3bbc3870cc2153405d883d2556068c0d281f703da166408f916b088e10947db807907a1182e8b68afa84ef0e1c0e481212181029e6b58d971b3500963b08763014e00948fa8afe804b00943b08afe814f1d8c05391f50ec22bec386915f014e0b4438683870ec644ec3ab860b0a8a14c46b1852f0c62190c36484a325560c3c13b81ed06760164999460b8eaa1d5c3b087290e1a1d8c05391f504a63944372838723da0aac1718ae30922059c6c789ed1d3a19a40ef860b061a044c69585910b1a065c68491f708ca02f48ab87c30eee206442e84bb0e2a1a2a684cae302ce394474e8e1b1bf6494c68481b101c6031c6dc8091065a46347054d2b9c3a38641cd8e030b2e072c71682c30e2a08f4718460b84760b0c07192e4814f00943b08763014e2bea012c2d10e1a0e1c3b1913b0a9a02ec012906f014a182c2c285810ace44d4860916b1eee0c1431d85630c7d02963308639236e48cc9558d54804b02ec2a682d10e1a0e1c3b1913b0e521d5c695907b1b324b54022811f004a05cc21384a1233e497c8b540258cc200940528ebf246635560f98f569a5702ec2a682d1070e08ec18e82c300f601cc0e580f1218245ac8e5811f0c76396a053c70d22be1ca438682531c1a0b441c3876322761d843ab8755014e15140b584a11bb6358c6cc827706763784695822f0586021c3098e611aaa06ec6e9427785a20e1c02b832d026209dc318864325564c9c9994d6385a208ec18e82c300f601cc999810f849e4c9a053ce511c1a1b941c382ab15c612446c789ed1d3a19a40ef8d630682366418681130302047c0b980a708ca11ac7be868d10ae215440c810f09760e6c38a8e5c9ac7394457182ab1b1e3a740ef838725ca0b0c1a78d99061a06047228d6303663b22972c0b701e2494e7288e9d03be11948fbc6310c8609fa8fac3870a9a02ec0d185990396472c16181f324653ade2118eb6a3db1d848f5d16d150d448e1d98e3e876316ac32d90db076238fa14fc423053e3ada00cce1300314406223840705b943be88f8a9a9d43011c021815c9c2b47c48dd4e138ad21d4e34083950c1500666ce80190ea5384605c80b5018d383e2b18d938a8a22ee2168530909f158c9174831a382364c2e547538ec20e1c3a88aff070e1d443b088310ea627b2418c3870ea21d8c3b08afa8ea3153405d88290ea2068a3a9c8310ea60e1c3b088bb109e158c2a285310c62190c955892f1bad22ee2d586f921b643ac20990b92401213e33482450ec21d8c7288ae30922363c0b385691c1e38444278e130eaa163420e855708be2bb456b83ed0bf2182470a4753870e1d8475088bb11721d4c4f64ea1870e1d8c3b082af137626e43a98afa9baf0e1c2b185450a624ccc0f691a490630e1c3b088fd12022a1c3a9c54d01764c5441487518b32472a00ccd9d0031094e86d90eb22160ecc6c9401980321d844e189c5070e094c2b1854526660b543a842538ec2094c57f443f8e0643ba00cc0190ac61514250815f0ec21d8c1c38dd7106219a41578e87150e10fc12283410ea60d7489187e303ee20e47288ddb0d153a1e1c385450176109c8cf815d22d607dc24083d0887f12843728a87087e38fe86d90eb1b27104c1e6443f9ca210fa3a9c3870ac6151425083410736448c6c9804703da1d4c92782d100ae016419d443f848a0abc21f8e3e9ca31924576443f855e1f8c7a387c50fde10fc1d380bd03663a1c7504e3f848a19a40af83610d76483c6edc5ed0bf217cc4cd899716ee493c38686790b9d))))) (q (q (q (ReplayFast.packedGroup 6 0x643e1837316d221e45198bf11421320638b84af0b6d2fc615c8d9a96d326144c3906721022d7a519c3731e8e396c0af87769447006445787c28eef153405d91cb0eed1706001876315ca006437587c306e6000c3b188b30b81282e2d4910e8f8745b43e149e7884619d4329845f20ea01847088440936f1e5c40847c380061d8c00c88b30f862a2457286eb148e0ddc39a88791f5a0b6486f815f136d220e0a68fe88f870064001876311662a24572872d126e24cc1688ead262e057c4db87751106430c577875506421f0a4dbc655092224dc4998525083a19d43dd49b5a1d61a7c6ce496186ee291a45bcf8d218522ce29c8ae4914b0dcc2e0484f8cf617923aac38720f51d460ef82ab04f51ca60218045033d173e29c9106894714e49b3448585a642321d8c55715390a5e5f88cbe841f04fc25d400380321cbc3b38019041e000c1b986eb07620a5c2b188a516d10a5e1d883730dd60a5c39a88791e8e00145b484850ea6288a242c373090a396a14bc9b7136a14e457c829716d10ec62b483b0890b057c6c943b1915e1d4c1d888b31162282c14b89e887630dcc37583b10e6a21e47a38e5b02be4be445787531b2612121d8c70d22be14dc12288af06e61d541d888791e8e4be472d835902be0b143a98485094214bc42785310d92128c4918921148210cc01c83871bae07b46b1830e890b2b7c52e83870ea10ec645787530e1a0dcc394871f25ee419c323861707621f8441a8537090a0d1416387d910e612ac2f6870111e212842e78427242648bc991896312c232022e7c92312422bc42e79332890b22dc25089e7084e45ac8cf848500920a5c03b88d505863a1a4f3c923124229043e18ae887630dcc833853725f2396c0af870d0e5222dc42785310c860ec245bc97712f229743e18b5a915f0dcc456c6eb114b14e42e0c5c10e691d468fa87508007006410780030ad234ac3a986eb06e6192c39988850fea21e47a38881114a22d445b8a0d052e27aa452c7c51c61227e3c592a690bb45b457045c1800a21e22aec717095246ea001c70d0006457a002cf471f5a0dcc519400380321ca4107870d072a34ac3aa87570dd60dcc3258733110a1fd443c8f4710fe20d444087c50e5e38c40018837000a15142ae8d990b82484c4528296800b0e54002483780b2016c2f547bf8c8609ea2e0c5ad1136227c4f093330936093c16d8211265e1b7408781ef0df5001644087c510f23d1c44287f51c6200122aec8810f8a21e47a388850fea38c41ca870d0bda179c02c8211000a2174024919f113500168b689e28007083c00c83730dd6192c39988810f8a21e47a388850fea38c41ca8d2b0eae17043df83730dd6192c399888110f21e9c43f88351072212433285f30e0247b42eb8fa70d12366438b834906960ac41cf846b07ee0f5c0018005106e15740df80bd08c117061b986eb0c961ccc44087c510f23d1c44287f51c6221fc41c88490e3e17043dfca09115a22bc14b89e68b8320d42d486650be61c048f686810bae1a2c344871706920fdc15884a710c60b2c0ff85c10f7d38c615786691cb638c48ab4ecb8cca3b2a929c5f31b313d2e6ed88789a571bac1b9864b14b71ccc43c8f471f5a28ce29c8f5493a345b457c420f841e44cc8b68a8291e345b456f43b194820ec4574420f841e44cc476d16d150923060b893168e1706b40d5851f0c4e0a2225ec15f262d0a2e1c090d2841f006432586eb1e96083c1a08345051644cc385888125ee1cc41b783990a6e23042b184a10ac6403436d848d0d9212f2460c8f113ae384c33080bb0bf2276c33493451076215c1de8833088a4d040ef91f68e171c2c2b1900d0db612343648541094212f633084270a82467c8b588ed009212043818501052e0f4446081f709791c2e41c8a2f1c26276c9a284df1a562a7a340c6650be61c042ec428b868a0d04340864b0dd629f42b1828b11024bdc398836f0a6e238c4738a2d26664c1c3a9810f03da081c8fb8f9523490a2e38588390f8a192c1578669268a137c34685ed0be611ac5198679051521ee1be90d28d031a042b1839110f50a2e14580bd24751a06325825124a6220441c8849068a1a041c885691d5a1f2452d468184a2192c33285f30e02176426f868b03f60aac4e8868107260a924e8c9d125ab0e44756420fa2da083a476d21311da23ac14b4c81849e493a4ebc8ef145e420454f420f9e9600646408569041e1c2e3a989d6841f083c43987290dd60abc334916314f628b4385825314fe17e441d871d095e3e9a640c5690c961bac128925310fe221441a87f523da32041c887530f92279a92fc65b0b99320612882af19020e82929d2f719030dbc640420f8c961bac438886b10721dcc39891a90a6e238c53e88e7145a4ccc250810f1c7e07ec53f881b268a2a0410789d6a45303dc08a4a33955243ac51944bf807a010425f43c590221ff41e2428b8cf21c2414585e6a3db17cc38087189e9745b47a58018a2530b641c89129245147061c893629e973d2c8998e13145a275c1a29162a0b30d141d04f4b870e384c375864b0a721cc444088390b96275c9a284df1a5629fa2e5c25119010a5e213872b0a9a198405d919f216a16042428481201a4ccc25083d10d921b6c12781ef1e9609ec2e581dd047a0a5a3ebc581090212841e84019a2da) (ReplayFast.packedGroup 6 0x4a6e3288653150d3a5e10c929a8a1b038c74b850ca487073c92153df9d5636542598ea4a7bb138423053438ca64d0a9edc54d16053c6e2a7874090db21b42a48f1aa7b3168c0c6859a9fbb11e433a8fdc9fdb095c7f6503ba68240ec861506b8ca641aa9e2c0f50f014e3e12682b9070e47e26aec2bf1ab9079610c81e4a5e316ac9c744ed8e5613b2716c72b1c59473623e92f09d0f194c74351c980aa47220edc1db239921b62a4838502e20dac36593c510d9119e1a08466a44f1ba491350998dc64262974c03f25d14f5e0428612a7ab0e3473051f1a3e2424a9e9c37114a14f4629c8ade96d31c245b453cf8906110c22391b7084a171491253cd8ac64032532c5f30be229922e0c6570b814f2e57d85f915d94f2630185cc9b5312bc6d453c78abe126c216856b243e161c85d4f6b8ed23daa9e2c6310e853f5e3b185671fad4f0e1228358a78345b45814741871a197c3a053a58e1e4e929dfc6510eca4ef62a78740a77719443b28740a7730dc4178511b9e623eec88d53b78cea118a9dac72b0b5a19f427652178d5210f42f69216a2cf21ac43487731e3e459a7e7c6751f9d446e88d8526a76710b42b085348e7f1bdc39f539fa73e1f829d8d1211491486e371921aa75f20d43604a338e4e28ca9d6c65f20653cee4158f331e754eae2ad8b40a753093433b82b905491f9644388930fca1dd424985550e8e1884293519b8c860a9a0f2c1cf233607929d3c15f0a5d4e961f684fca74703743bd53a1849a0a9a9b6cf6502b6167a7b2c59f1eca168212fc25f04d619127b5c68b0d123dac38b50f582024db2214c56521e902d605a8429088513461eb84d0a72f17e46cc8ad8a43b094490e48598be621621abc77321ae0d5c39a41f18c9e1be40f85387a022429a30fc4910c3d28ce3418a32a5b31b9496c51ef804e4e5a742c56f085a3a1481348618ce24e1a30fc53910c2185c30f91ef0e614e7e3ea82f0a73b19c4761539b87d617aa9ccc64b0e614e5e03a81229edf08ec7b750e78b4e439c86143bb87ce0eea9cac5370a6547ce02480430889357611b8d5d23e54e4e32886f50b914e1e3279386a723057c86548618e3e2184431888b10fe459a7edc6ff1fb54e3e2d6860919f9213e388884ea71b19c43888ec2a14b156c852538b858e1bfc8bbc66f048a45da172c2e50b710cf61c5833c817f02fc146455d8bf2169c37f87210dca223c4468841106a15744315389825e00e29c3c6030d4d4e160b385391e461f944438775110a1ce430d84a2a7071b94284871b028604e40de53818c7209f29bfc2c70c494df632a827aa2cf459c39852119e3e3d1c908443382de10cc29a537b8be22192855d11f2156487a9bcc65504f9435e7dd877321ae128a761c7030a02123c40e8835099a3b0c6cc519f8a8e467a42dc37510b539961cd8e590e2a39929bbcee11dd21c5475c53758a0239620f8c5c103e14dce29681870a694dbe3218532a6d71bfc9935367808e011418a5363885a14d279ac15f1e69172633885c8a047124477e45c98c06408c2e45353859a0b2c3b487ab03c53bf60b38559223214826d8cdb11e2212cc77e534388f21aa2312c7210c494cbe2aa90aca64f19bc7ce532390f23c7c926531582e2437a97fc373070e3b62972c1670ab2426a96cc5f9237612bc38b51efa3de21e2957c72b0cee13b284dc3730fbd1fce20e847918fe3ad421e80b900c2426a35bc6ff0e421ada360c7e10fe5189631286c110c6221c3f9c88d24211ade1a282c706e21fcc25586258c4a1ada3f9c371068a1f843f9888d227a0e8c0d69138a1ef0df4140485ba1ee216a93fcd6d036639328facee11db6479e2598da4a357156485651a18cee49fa8b8c1b91ad941b62b6906ca21f194c02480431d0d42360b88366a0eb17cc1578fa6a0bf021c8d550278ade3e4a7c6c8351b313c6e0b88f1a9dc73b9c6b681bb1bd1279e23c89e69d3b123c3818835103a140474e4ed5870e398274ece9d10e53ad6329847923413a761a091e7099d3a1e23c84230881398615c8829849a20a26c9c1251b25391623c84232169375e1c382d304a21eec41e81ed2005364e1a08f769ac70e141404d2b9d6a4abc7714c25849a20f25f8c2d102420d441884b698cf21792519c65f2586409a511c2af184927563fa8e308d1b0abc3464831868a45c2346c6690d19170602480470ba107c60f88830803317b488f4003800617043ec801900061d8c58040198b82000c00c87d98906434200cc5c10a8a0064701443f891e10fa37ec2d10ea900662e08003003219dc2a2872b0caa415c12682b920f2394200cc15f00321bf400187630fb20d041b989ef26ea396c1c382d1110e41ec442906715dd1f6600187630b821bf41aa839702be151400c83730dd61f6439a88791e8e396c76a913d070e27523ecc5c10a8a006437e83730e56000c3b18933126e27bc72d87e1110e3d1c41a88850fde21cc83383a115b22bbc155855f1ffa1c4c12984a10c6e291c72282c70bda1f6237ec00308fa1bf23e1c54502e2380a37ec5c121a217040018763151224cc49b828a8b83000c3b18a2316e2170424180190f861534519937314c21bf450886771d391bf6163865306e61c7c122924725f2411430a86170fc61f8415584ab0f8a398437e870120be2d9a519c5c10a9a000c3b18a230906)) (q (ReplayFast.packedGroup 6 0x1be405f828d000626744d085d30d361b2c14182131e320e3c557837303d6071c0e281e51c160c249208349070e39dc77082050a0e495a0f2c2e30d921b1c36286c305fe4c7473681e51ced0c261718eb91cea0c240f28e6a83d71be434d828d071e2abc1b980bf0dbe1b2c1d283a305560d0470581eb0e662bbc32380bb049a0e1c13e41eb8df21a6c146838f155e0dcc05f91a70bda3c64109867d0006267c36486c310fe21e441a80051b322d7c5a584ef025a04bc219939b04aa3e240f582a706123d7c0708e4c89731b2c3618e0e851b1be41468ead155d0a3600192ff0d35082688192411e31075634c8644817f075405f8209155a0a0c0fec3970df21a6c37f932711161dcc1c381fd06e645b453f41fd8d361b7c39a828d1db1075634d80bf0dfe0824993888d106a1b7c37c837d1b2646ac5ac8adb12e225bc6c5931704a22d6c0b4933681f314e486b40bf955a1be434d80bf155e0dcc104824500060a0c36f86c901f207549c28b5e83ab15141cb8ef081f314dc29c8f3716bd02fe55686f91346267c34d80bf0a7203e205fcaad0df2000c1048b790d361b7c36386c50c3e2dfc05f8501169619d42b2906d15dd02fe37c8aad1346267c05f80f990f62d7a05fc6df155a1be45bc87010d36082430f8b7f1bae21fc41a871b0922206425d813f0e2e12e41ff871f141617dc44087c501f20d54336899d13420b8c08a87930f321e147f081fd03aa02fa6ebc9a3133e1cd4577865506de02960528dd69b271b2c98a4d8b8cda1c047ce888b0ee6223c41c864b0be647b43998b7d87321a2a556c74513b92aa636586c906fa05c41b586430a69286e2a680bb0cc24f3a50cc6732405187e336907484131be430f820914362776001899b8d86402a104c61f04121f5e001885e84131f5c33b82088faf187c00186f916f21f5c34d8b7f0c1217cc8a18aaf06e624761c38ee88413187c37c80030fae4ea432a82b904121a9c35584170c1d1f5e30f838f0d361be41ca8aaf0fae192c4cd8b7e8faf1a6c1b986f90dbe1b1c3998879000a2d7c4d18b4915dd187e4ee87d7071e1bfc34d86f90d9228643358fc511160d5c53f91ab13ae2a7a1abc7731e621bfc34d86df10ee0d5c30f48778d360dcc34d86ff0df21b7c36490a70e6a21dc323864b0a6e057c5548adb123a246c574852f0a664d3c1c3867705723dd49884aa9a1963b545ad4a198d922a041b98f3b16b22ab44458f310ee6449c9c88ae68faf27743eb8a190dfe1be4364914315522a7c7e2888d14fe484c8068a970aa6133e2478501099d0c2e18590c08faf1be450c8aad0d361d1437c86f70fae2b6c1c38ed50ece0dcc76c47d78df21b2c361906f0fae484c2af891b269e4cfa3ebc69b11161dcc79886c916fa1f5c8654b7d911a1bfc37c8acf091e14042ad84ce96930e1c9fa4aad8dfe1b247e2874b16b2154c8044a198dfe46ac34d43578a720d5a4f2c5612011277637c86c90d3627744f28559140d279637c869b0d9227742a9900d13c9277637f90ad140e27944ebc561201913b62768a9e93373b5457744cf8dbe1b0c40e8835099e364c38d49998006402a4cac7670b3523d63648f368d371be437b916d15d90a3629b94010df21bdc36486c50ece1a6c846828d0c46185433788f506e64bdc43c8f1f1e8e44e41ae8553274d23d629b8a7f11ea23cc72889dc8d37500437b87670a6e14e437c8e4515b50a36a0086f70ece0a3429c86ff0df20b8c7ce888b1e621dcc34d897115b6120c75689d70eee1f5e0af91268d370a3437f8f9d11161dcc798888d103a1b7c29b86f90d92423434d8373224e4e1c0af86bf0a5e432c90a857d0b0a2b3c28090a51c9d1a6e53f88f511e61f5a146c6f70df21bfc361828d1692156c3a38e9d11190a3637b86f9250e2df4365869b051a2ab234dc53721fe0df484486330c72190c5768483088638442b28eb6851b1bdc37c928716fa266c4ca899713321bfc36f8f9d111e22343e28849106a1a6c6c5828d06820d44182834f0e321c6c81882290a0e14242588da701ba406a146c6f70df2266c4cb86cb0d860cdc19c81fb025e4d0c50c8245051a02f432a8387217a11f433a8fcb229d4d0e36186cb066e07ec37b86f90dbe19dc9a58b770bb217b49a18aec9b171bdc37c899b132e14dc36f86cb0d86362c19b833903f604b47cb8a190cee08249a5903116ee17642f68e669b171b7c1a083050e3613fc9b8469b8dfe3e7444987f5111a20d444787c50dee1be44ca899905c61b7c36486c70d8a1b0c15586a30d36500c1a08305263a1c6438d83a7080a14242588da71b160ae450c8f9701b63a5aa01c2ab0dfe3e7444787c50dee1be44cd89970d961b1c36286c3066e0ce40fd812f1f2e2864147820d1f9d4b66447888d108220d496c51698dfe45a47ed5287a8021bdc597c6850ecd2c9e58f8b2f0be22c9a922d245250d2c8e5988b350bf22c8aa00c6c322bd4ffe24981670a4d4ff63a28002970317cc2f78b80a5b31bfc96c53fb8a9e468a9fcc7611e354fde33f845e9ca3194c72847d78a8243448cf90810fad4fd605284ec950345b45404ff98cce3fe29f9c40b07dd4fc67909138a7df027c0b953ed8aca471a99ac41726694fae6c081af1bf14fa61a286e70e314f9e3a6887d11154f960ac808f0816105423053e38cce3fea9f0cf1f264d) (q (ReplayFast.packedGroup 6 0xd5e29a85790a65082605f83570c9a12ec36f842f0412223c44588410ee6419c861836f0b7a2862104c42f06ae12e4104891d152215647fd86210ee9247621784b90ab224724a1d3a507da42ec8a4812f1f9524761ab84b91fe610bc88a8ffb0c421dd44fc830916511dd629c8f250eea44b2217c8b7097208245518357017e10bc445877320ce250c570442f86fa12ec23e8675085e0a04506474da23e2d8a217c97b0d921b0c993866f1f8a1d343838b630aa62cfc85d93a507da10bc215812f1d2617aa39cc561155112e6104891d138e272455c84b910f62dc225cc209123a2ae44e489c7166e02fc1ab864d0dbe14e425c873906de029458044b9923a082455c8357166e12ec36388791f5a19d432a93171ed2128e0af841d0945082648e80bf06ae193436f8373116e082459b8a5b16e108261ab8373017e193436f906920ce21e478f8f47053e154c1048f3b14190a7e3a6874b0c464592104c35706e6082479d8b16841312ec33b8357017e0dcc83388811082193436f8fc70d8e1b1451591a71fa217b42db82090972194c14f44b995c21f5c56a42098d96440c25c8209238e0bfc76984b31b4128ae79d8b62943314e456345bd8a9a16f24d0c7631431247648e84ba86af1bdc25d83571732247636187f38ec6402a2b6c48320e50d5e25d86f715fe15b41ab8ab68e9f0ef4743456d8dee26842b6887716dd15b637b891d0ada2d542ad87070e96222c7dd8b35091e12ec4d086530df21b1c3628167220e149c29b87f28adb268437b891d145228ac5b7855902ce15b43a78429171915b637b8b35092212ec32980bf0dbe1b1c362888f111621047dd91070a4e14dc30d841d0cea11e490b85650ad928ae90989a0940f03d409a9146923b24744d0c6f715fd267636386c518fd21763d887da897722dc25d885c933721e478f874c92870dbc4bd897d06e6029455148b78d92279243bc6c913ad1a6633393e6897712ec05f86f70d8e1b0c34c8b930c92199c43b8b5520ba223c57f87c5107222dc5c6867b123a28a48438a230bda179c7e081fb1f2e2ada48ec6c70d8a46d245bc0bf0c921bdc36386c51fd646d45144877817e1bdc34c8b9309761d143b386f90aca21dc57f84290c12156478b48778bda17bc88f8b8c8d3312ec05f86990a72430c43c8f1f10ee3fec3338af890ef21dc25d8429116e19ac3338b86916f12ec05f86990a72430c43c8f1f1ff521de25d86990fae02fc29c90c310f23c7c9f18b508faf1c1c997469b961a10a45944699a2da2b1a0f2c67b0df21b243618565243e0fb428981e48c3f199c3a644bb8d361a6421184bb0cfe187c05f86f90d8e1b0c805856908ee117c03080030fae14dc3308fe48faf430c43c8fad1e8e1f5c7fa8a908faf19fc7e0469b8d3212ec36486c32016000c9e68b168c3f1bdc30f8b348d332b1c30fc003133612ee58084bb157227244e384ed86fa029225dc6f717322cdc5ca80bf06e6419c4408879110a1f147a380050fea38c45b88a2b09764ed458044bb972a1bdc5cc80bf06e62cdc00186f9171e18242f7891c88670e1c105c54d1dc907f629c88b6817f07f443c80bf0df2082c590869b0d922e0c96a8aab08661f5c50b443386e63d1c5c182451cb6057c25d8f2316b907f605f86f904162e0c34d81fd06e64b54555420b8df202fc4c8899304162aac1be843284171be405f869b0dbe0dcc79d8b5d09da285c30f888b0ee6082a30fd3571f8a2d1c7e88b7484171be405f8b210d361b7c363820b0e6913b6834864b16f61f645754433814a2baa105c9930a722bac5a48b5c83fb1be405f8b210d361b7c364873515d614e49e68b5c817f1be405f8433151a07f496a8b2483fb02fc37c81fd13ea19bc37f8433151a082c4a189410d361b7c853836f014a2b02219c20b017e1be40fe89f50d361b7c2198b2506e641a2219c433017e1be42768167162113b6219815f0d9212ee2b79362886702fc37c869b03fa27d410583a586e6396c7fb92f684171be405f869b1582192c58f864703fa27d436f86c9041621e41d28a8d06e61cd429b8433164a1d8c05d93ce886714dc1b98ac10dfe4c9c4458f31224e057c79e882b16210e9637c80bf0d362b043258b1f06af1b1c362825118fd082e78f820b151a4b549b58b2484173d1c560861d06e6396c9c88f23162107f605f86f903fa2c941ca940083fb1be434d80bf0dbe1b1c87b8a8d06e607f4588820b25ee3f1c43c8b1d1e3e3c649ab83ed160d082e3258b1f255e2b020fec69b017e1be487b92e5151907ae36f86c9215507962f585e50416184a05fc6c913ca07ac34d81e50dfe46ac05f86f9140e07943a281fc83d71a6c0f286ff0df21b2c1be9315235625bc4b88adb014b198405240bf817e07ac184c38f05020bfc25c41eb817e19f40f286ff0d361be436381eb06ae0dcc97b861506123e721abc3a514fd0c2634d81e50df202fc0f5867d0dfe1b1c4458f3106120d5c1d2d1ab09d90d5e0f2835711150c2634d81e50dfe1be453f91ab10ed07ae8d385ed0dfe1b2443f88351b3246ac7e889e51675079605f81e503d6000c85b428d881a08e430941eb8ad2079637c869b0d9207943f887ef15de07ac0af931721962abc0028b5e83d71b7c3b98f31224e2abc6c980f916bd079637c80bf051a1b140f2839704a22bbc3308f6683cb) (ReplayFast.packedGroup 6 0x129c257861b10c616ec0e9914d0f561ed43c287ed01fa149c29e45338a6e058c05786f7150e120c47a8aa50a66182e10486ff26a914ce37b8163015e2a1c05f820902360c3437f86df0d86223430585ed0be214ca305c88d106a223c4208717095e16ec0ef8387017647dc8b544ed956626e44dd887b16d5133e2768afa821b120c32986f90d8e1b1463f810d08463f9412b8e1100c24eda186d2d91fb5058e057811b0d92058c267830d041202fc32686ff0dbe17c47f9888f111a210441a8c8121f50c361868a808b7b0f9c22f44cf82c6046c10486ff215a02fc32680af0dbe43ec3a5888f111a222c42088350ee6320483385f106de2a044ba8973014a2b720b1c1630236082437f90ad017e193405786df21f61d2c447888b25b221043b9906706de0ed436f80bf04121bfc08d864d21f61d2c4478841111a20d464085ed25b2058c85686c70d8a1b0c26793d1122e2464824931704a2195410881691f9d133e36f80bf04121bfc08d864d21f61d2c447884111161dcc833836f25b2058c85685bd12ee25e405243b594fa16f4550430d8a8a02d20b1c209017e193437f86df0d9243ec29b8f36816b05c49b78484815f082437f80bf015e0c3430582090dfe046c37b80af076a20743a28355016a0e5c2678f1907ae427c41980bf234e17b437c80610426174c141883505c61b7c36591390e321c5c445834106923eec7988e0b0eee13bc3b5884302c63cec57148438b7639ec1028771a30245320b1c5d30e42169c02083bf095e12a443182cd05963cec4c081630ee215343de82051cf91dae1ae835b0c3a189c35f85b70a4e01041df89810ed5182e10486ff02361bdc1da881d0e8a0d5405a8397099e3c641eb909f278e4ed456b44cf8e8a0d5405a8397099e082408d86c90dee02bc1da88350dbe1bfc05f85f10e2e13fc423866b0bae0f5c6cc874b11163cc4361860b0eee20fe2b284f28ed70d743b5835a8eef20ac5a0460b87ae1bdc3058dd315ad1dae30e824b26a616e2305c6c90d8647ea267c2090dee1b2405786ff0e96222c798882b0c1502d637b8209023602bc1da86ff099e1dac41f80b50eee2d349098af4907f082437f86f70eee1f9c5b24777906a211c10480bf0d961b0c9bd8d9721251dae10486ff099e046c1da88350ed602d410486c90dee1bfc05783b5106a1f9c3bb815f27662d043c3c56503d51dde7a18a03141e157c1c38ed68ed7082437f86df0d964d2a267c209015e0ed441a866b04121bfc37b86df0d961b2479d84cf2696182e4f28b64899f19bc4f28a0e876b223489c430b8aca13da123c42d239902be10480bf0dee1b7c1b980af25f6182a05ac4cf041102be3a2820906aa0dbc05a80af0caa1be42418e610a9a02ec50d83971dde472c13f8585061502d632a836f06aa1d1437c86c30a6e091c2418e610176286c86880b51b360e5c8db84470eee0afc34f806102e6179478e4247841202be89c88910f52223441a888b06e61bdc49689291f761a141aa820902361bfc3a280bf0b4e0b8c36f86c90d8e1b144f2847d15c6059c248935f2706149c16682cb083a107c210876b23421db43b4880f072e1e2c3c9846d015e04547118d1902fa369a08dc2090dfe02fc123811b06e60c3208dc209048e02fc326811b0dbe0ed41b78787151e44e444788410b7a29e23d9c9e515151e1e3268fdb0cce17e4447888b108220e43b991bb26821a2434590c3077a077c23582ab0a6e29e48d2866108790ed610480bf0dfe0c3687c9066848f1bdc08d8a930412252c4a786ff017e1be417186df048e2cc45918fdb0c9214d48f492bf23be223c44581470802089c06e88411e621df42dc87b310860e6441f82cb06b1091e37b820902362a4c37f80bf0df2195412389fb0e96223441a830d0f0e2cac2f882090dfe1d1436f86cb0d860ed23c3c6f70df202fc104811b1526195412389fb061a1bfc3a5888d106a1b0c82485ed0dfe1d1436f86cb076b0e5c6c78718861b1bfc3a5888f109209140fd937b10de3ce459580bd055619c423e86a91fbe118c2118ac8848f1bdc10486ff017e0c3410982471656211c335884c861b093437b820902362a4c9a782b90d8a1b1c8d086770caa25444a686ff0dbe1b2c36182a7017a112c35491390bda223444888350f521c641a0833b024a07040df816703862c641c385452621091e0fd821326f62caa08dc11b048e0dec37b8951129a0292123c6f71592046e3659315017e1b7c10484bb11161dcc83392fb111a20d444788410236090e1be82090dfe02fc36f8b15262e094432a816902da090c38c93410682077c75e830c8487195449f893d041202fc36386c30bda17c4589867120923da42f28211076a00e208dc0bf0dbe082425d888b0ee6419c97d888f1082193408d837d04a220f42de8047128e029208dc0bf0c9a082425d888b0ee61b7c83392fb123a0df42d382e30d8e1b14562931704a2195414089df023610747e6411b82be2b1448589071f761c8431485270486091c249849709321dac3b48abd101e1e4c3c3811b015e11b423e85651a3605f46d5491d8d8a198c335866f123a24244868ac51586277c98b82510caa4cb40b49144923b1b1c7e045358dfe3f6c8a8921a8a672a0455986711d8643ba25dd139041112e61b99066885f108c33a84830ca6117c2a680611fc9)))) (q (q (ReplayFast.packedGroup 6 0x19b40ff85250f72059c0b08782818702e404c86f7160502e623c90d1133a190c31c865300c2026410480bf0dee1b7c0868b73130e19340e985b71066210443f88712186366429b80031686120c061844320d602e41168515039215b20e9c99d0c86194c1de848322b10436086855303a5043623c899d0c86194c03080bf0dbe0a44326810d0a690a4623c8491133a190c31c865300c2026410486f70d8e1b1400192250d5641b411e856516ae14043818d9910d2204c26683d708c60a44286410d9102210408685b6854f2aec29a8aa680c302fc0308209013202d42f88af68187000c912406185fe018433d80bf0412030c2fc809916660a9c5b6853510f23eb429c80030d8e0c1455a837308650c1698b84a31f41018617f85ed0df21b0c33884830bca01842a690c685ff02fc10485f101322cb42fc8b8b0bda000c7ee42a7841202fc2f885f901320a9c3ec8b8a854f1b24865815f0132082405f85f90d8617b415385e50ce219f451380c30c9a1b2486783a515690a9e37c8061233d07f6381909e81871bdc05f8209013217e45cb85ed0be22e443388b3903fa030a12cc5451ff907f605f80990dee08242fc847d172d030e32a80030d4902d604c8209017e1bdc36180b503fa2b2c58180c304b207f404c80c315b22b2c10480b5151202fc37b8b030c9a469c2f683731b32425497b4259951219341b9839706ce4bda061c09903fa0ed45728acb041202d454480bf0dee2c0c3268933126e000c1b992f7110221fc42088350976030c4f78f350749030e05f864d04121b7c36586c3234e17b42db934103be3e240618e0b06820bfc18291e70e39030e8d386071e3210341098671025a04bc047939b057a030c12c82a6897702fc04c86f703fa2c0c3268209016a2a241b992f7110220e457e85f909be3f444f743b583fa026405a8a890dee2c0c56580bf0a6a059c43c8fad07690d9e56c848f0e06140443f881d106a4e5c6cc887315fa17b41a086710bca12ec7bb41fd83fa0d7604c89dc83fb02d453c80bf03fa193433c82090d860d7455f856324061f243b18ac50bf20dcc97b88811072137c1ca89de86bb1b0c33c883706ce21e41ae89090aa6155c2998abc86cf02d453c80bf097207f21aec0b514f202fc0fe864d0dbe3d1c7d6816706ba189c29386bf24310d760b3837306b907f604c86f70d8607f205ac0990dee1b0c05a8b0303fb266456440b581321b240fe80b504870e44a0040b58a6e2b2c05a88b283fb4c5c121809906ce057c1218099159602fc0fe83b5813224cc49b8acb0b9e154c2ab853315b10d9e0b88ae4848702fc1da824307221f242a990c310f23eb41b385ce84870e441da8679041202fc36187c90aa6430c43f8ec3211a090a1dac3b511822afa1dac0bf07221f242a990c310f23eb41da836782be0d9a1dac521092615c455e42438ace2b3204cc8b7013107ae37f84d0813302642ac80990aa6082437f80bf0dee1b7c36486c303d625fc4c1855b168214cc25e8b6483d707ac337866b0d8e1b141218a09236a2b72121c0990ab607ac331866f0aa61b0c41b824313fe22a429942438d8e1b147e891b5159907ae10482430132156c36f80bf099e19342a986ff0df23e74853888f111a222c1b78373108220d43b990c3076a320414085f103d6147c50441eb8d8e07ac33d8fc1159914d629c90c28a671b240f2847d1285147e32682830aa61bfc993888f111a222c42088350ee6430c96c8c810be22b744f38b6089db0dcc85344d1a4a2486a267d32325f6419a25dc12509a110be29b90c28487082404c86ff017e10bc25d88b7099e0dcc2769347264e223c4468841106a156412144ed8ab227ca267c8b7097602fc217864d0412026437f86df20ce21fc43c88351e3e4c9c4f9855513e21e1c7e389f68487090c54544bb916e02642a982090dfe02fc36f86c90d86129c7e884bb097b17c48ae8fc507ae22342798835215112ee2ac8b12894f15642ad8b04885f10bc10480990aa602fc37b86c90d8615642ad8b19161e3cdc21693c70d062cac2f8915d07ae42fa217c2090132154c37f80bf0dee27ec9a393271662223441a85590ab62c64587842d0f0e11f433a845f16560f5c2f8915c861b19d422f41d38df210ba0b1c83916f9046e2fe8223268104361de915881fb3eb485740af84264ea204cc30d0132074c0868163015e082408d86f90dee1b7c3058491111a222c40c8fbb0a3e2a1c94d841d09061534217843d0aca0ef48768a9a8133046c0e98491021a058c05782090dfe02fc37b86df061a23fc47d8ab31fb6192433385f90a6a15748b4888f111a222c2848841107220d47dd91bb0b72441c28f83bf0446074404c80fd1ed50c3625d811b03a604344458fbb097a441a0e9c163015e082408d80bf0dee0c340e98ab3154a14d42808a9b24262a1a0e9c4bb21ee074a186c30d02c602bc37b8aa510ee2a1a186c37b02c61bdc39c8ae30dee260c32a8251255602920e9c6f7017e082408d816303a602bc9a384ec83a7223441a8a25141e17e46cc89ed2426280a086c163017e082408d830d0dee04344dd89b9015e133c559410d84121bfc3a586df05c602fc104811b015e058c446888f108221244458fbb03a614cc41a85370dfe1bdc361810d15ea1e1c9ce8ad683a720d437f87210b4e17c49bd87171902) (ReplayFast.packedGroup 6 0xdcc3dd8aae8ee316b43a7c0030e9d1dae4d985f113911d3e59685f1166d1d1e82d90668e7f1e941b547398b5616b45c28b910be22e6235ec6cd0db216b42d8833910a21af238fd28118751be631e862d04f60ae41cb46f78c7a18b413d82b9057e20ba331c0ff01363eaa314c5b10b5e198a2aec55d0c524b0c3b346b997d612cc64146b398d232941768c008cfb08cc417467980062ce2314d2f10b5a18a2331d24f1fe1194e92e8c528c5318a42fc85ef171d18a62d585ad1d8a2e0a305c6871921181e36c86c7062616ac2d68cfd18d2329460082ed0a6517ae3dd83968bb71b3436c8299052a0cda2ecc27d031216ee9688c4318820e6461f42a9865a0aa22dbcca5073631522b8c37d061d15b60018b328acf003c8ee455d8b562dfc2d68b8b13a217c4961876725e115060598faa8a7b041c9674535882e0822299ca7514d217c4537451f882a4052268c62b1d2113362098068897b4f8443444bb86e61cda25cc4931e5112a636186c9078110ce219805b00aa239c23b8460894735fc6fb81af1cbd121e33a805b00aa108c7f344798cf21c2441b444980ea01e428b443380ea01e42b28516885f19d431884490d4910a620592ba82c7107c370864b0cce1bfc92692b502c6223a20fc64b26464bda1f3c04726510f0602b805b09f9090e3e18242877f150423b8446848715141218ab50ad6156c54c42438f8619fc54793fd1d0a090c4f243b58a8a380a1d6c41f0a4d0e9602d848686cf190c31991f286c3197c3a142038cde080a1aec65f070609448a58742861306ac6b743058aaa124c3f2911b06c2222c311874685ff3f147d78864859f1f5436042a788120fba148c48f0e0e1892121c6cf0a561d62116c2111fc5083e1c5873e841316b42d5860e84071f7410186b522e9080e7ce86b10fb90796325873283a70b1c88b83750dda4e7a0e8cde9035e35b20dfc09d0071046e3958de0821b1afc35c86b306e60316808938721921cca061c01b008e011418940c18bd60a342f340bf8cb63672030c0511d2d006e00d835d00c10266435877309710186061801b0d921b0c030900b0ec6279458a4061841202fc060864d00c20dcc97b888110724d1406186c9013227944f940618186018436487b28187030c03086c70d8a03144ec91b514f1031606180bf0182193400d82090d8e1b1433f856906e64bdc43c8f471e46090406284230cc21912062c75313bd030e03080c322da29e2061c0bf0182193410481670749030600d86c30fe61bdc04c89fb00c22a4c12287251296253c10480bf0b4e1be417186df0d922cc45918649055e19a4511883b10ae215442988331e6218a43e085b9075a455c14380c1043227949a9886716310266709801a80c3090c00dc09900362b2c05f86f71672193403086df01760e1c06288811082030c2db874f166503161c3895712aa419c1b980a51529030e42088392682137c0ef8c2513f902e61a09092816b1954886401b8132006c37b93c0803702fc00d853520ce430c1b780990dee02d44598987130a0dcc05282a6816b1b2405f81d3003702e4030820910fe20d46cc801b021a082406186b9003602d4030887f106a366443c8fad017203140df86c913ae19a4310811b0a4a0744310852502be19a404c8167085228841b68ab083a302645a78a0502ce0c2454e411b8132046c5a140c58412030c35c801b016a018443f88351b3220644408839108202e405f86df037e0744062864d0d161a2406e9341044216dc1e0803f23090746284820f0e3906fe04c86c90a6e14e408d8f371685046e04c921303ca2d9a062c099136207944b640c3803602d405f864d00c21b7c44088410b6e0f049a0803f041221fc41a8d991072026464087170e32142408d80c501863e9c34480dd08de06fc408896d0efd06fe2378811085226c43bf40c5841221fc41a80610036366405c809916a61e1c5c540c38172220442080bf0c9a018436f85b70036082443f88350e321c5c38f8c810952439c0618341096613fc05a934103be366408686690172026437b86cb018a2d3c5028e0b0426471c3b38d8c818b19a433180990d921b0c0f284230aca11dc4d989af1442117c23284f71f120f9c0629388821b02645a981e51715030e05f806126820744104811b05c61dc4101401b816a02fc32680610dbe220442085b7077e4d0401f820910fe20d46cc88791f5a1c7c05c809905c61c0464087170952439c0e880c30c4219944df8b5324262db4292816502ce058400d82ce81871b7c05f820910fe20d40308881108219343808c810b6e1c5c28484ff0782366441c88490172026436486c30bae0f5c0618689107e2d4a061c2090e02018444088490bae0f5c2ec887f106a1b7c38b84ff017e2104849811b268221e43d3809905c61b2436192e901a2037406d8fa716a613cc27c8553024a06fa05ac0bf0c9a018436f8881108216dc1e0934110fe20d441c88490172026410482e315fa02d457b87010cca3ec438b868b0d12086428480dd25d102e610480990172043405f80c300c21b241168d0915b108b66cc886b0ee6074e2178f36821b030c38f80b900c2026410480bf05c61b7c36486c31166430c440887f10f2210442488351f5a4d046cc80b515ca2b6457b84910e02424c50587170236074427f856509e60f5c2eb85db0c42)) (q (ReplayFast.packedGroup 6 0xb8c9528c5f05da23d2454c8a919a61c5446fcccd0b2e3352454c5ab0b5a4acc66a4871843a21c462f81cf1152320c46f87b703fd237e46f8c470f5621c462f81cf229a476c47ac2e917e6062c65448df8736034c654826d175922de14c915490e321c464188a981b203541cc8c47175a21de0c78ca890e3099c1348ca9175a0e6c06b8c4719aa1664665486f847a1a7c3064867873e320a432c21d03fd19f631686c725810aa631a863d055219f2429c0cd01b22f22426c5f10bde27423fcc7f9035206ac5df48438d163e940f2483b97da0e7c5f548138c7a18b413c47f9980a06d45e147f3808a16c42d7809f020200e23f2cc49187a175462947dd87fe101466647c198be4b6c6384777999216d46304771975a2ecc2598b9c8e7f49ac5f246f98e3e314a35cc6b919111a9e31e86d90e7d19e620c85d88a6b18d431686a70d56337411f85348bb308f410444dba586136a2aec3452089136e3b886790aba136c67e455d8ee21be42ec855d0b5616b411f8c290c1e14d43bb84190f8209a495987dd0fb22ce23eec6d90d8e065c7ad85a48f8308fc29a86350c5a19e435547b586e22aea3b8c6f90bb2136c2ae87b50ee11eee1bb837314691ed62d585ad0f7608fc614860f00f21ed23ddc6350c5a1eec11d847d0d511eee0a9863d0db20bf41a98cb306e61ed4482817d06d51ed602180b3023e3eaa3bbc5ab0b5a08fc3f947718eee1ed41b784db0bb20d043b88cfc8f6b1be402184db0aba18d436c862d0d8e32cc1bb83730f6a0c5413486a70d52323c2cc839d18a51ed631a863b0db218b451a88df0f751dde2ec823f0df20d042d585ad0eee0dbc307853508321dc40c7819b0b491dc62d585ad00061dc23bbc5d90df2136c2ae823f068218d436c85ab0c5a16b43638c290a6a0c540ef82690d56000c5928b2d0f822cda37cc5d90c7a18b42d686f90f6a0d3c3ee830105f609f43bb8f4f0fc91dde3fc85d90df21ed43ee82fb03be0d0426d85ad19660dcc3bb8a810f822ae23f2c5ab0b5a1f9430747f98bb21be43da87dd05f6157405a84db0b5a204c7a787f890270e5c66147f98df216ac2ec87b5069e1f742ae82fb0c5a18f413e8351139a181c18085ad0fcb14d495984190fc91fce209860e8ee32c945968b370ee2419a3f2c63b0c5a11043ec8aca8fbb1be43da863d0c5a0e1c13f47d9a4da30023dac5d90aba1b3431e86d90c5a308413d86f70ef33fa415c814d072e0cfa37cc63d0c5a1be402390428df31be40e185d909b618f42d5862d0ef20dec98b827f03be0c043da87a48f8347c49a047b5934627340d3853720751de61c0919c8ee3425484946f987021be436c863d06d6157431d862d02f64aac3d28779126d1be636c863d06d6176426d862d18a609fc2d585ad008e1e9403c93128bb31be43b885d90db21b1c3da83130f821f6405d8a468fb3176437c87710b76337496687b50f82060c021819b0c522f8c1c080031636059c54a47c98e021fe23e0c5d90ee21ee631e862d04f51ed62dd863d0c5a1e9e0ca827a8f0f300c5e081af183d1e1611982148f071b5c31e86d90c5a16c42d7827b032a02cc0c1915a8ee31be426d855d0f061dc4629869f18a91dc63b8839b19421a7c6524783870215742ec87b48ed708bc41746f98aba16b42d8876b0df208bc15c82148ee332cc34f8cb48df31764966855d0d9a18d431d863d0db218b419b86f90ee20e5c95587ba8ee3157415c876a8df3063c0bc91790df11dae31685d90c7a09e42ec863d0c5a063c13d474f8446089c62c45d989b615742ec92a524de1d3a2ecc047259a157436686350c761b6431685d9046a0ae441785eb066d176636c86c7070e0c4431e862d0bb11d3e92e8c530e7318d431686a70b321aa2303c047046a40622a0c5ad0b5e138c1f7453398ae16d463844db8bda157429984db0c5a18d43c245338ed6136c2d58b830bda14cc3c192748a6716ac26d855d0bda1dac35e814f0a66150416090168a8316ac31a862d082a1e0c3524533857e157226dc55d0f0e0afc2d68533171e15742f6876b0f4e1e1c39c92cd0d7a150431a862d0ee21a94303927301e2052426d45418b5a1e9c31a863b0db218b4133854106e61eec54045418b5a1d3c65a45338ed61e1c35e85ad0f4e4b342f6855d0c6a1b6431686c70a664a94133823506220524818874f0d4914ce2a085ad0e721dac36c85ab0d8e1ee41878c5d06ee14ca3dcc76b0f0e15743da876b0b5a1e9c96687b88a831dac96685410b5a1e9c3dcc6350c761b6431687ba8a83077c39c876b0f0e17c435e92cd0aba2ae41b985410f6b1b3436c82b9057e09b441786f9066d15060ef85ad0f4e18f436c85ab0c5a1b1c1878c950a662fbc07f854104fd1e1e3c3855c8f4f26bc2f889c68f0f17b431686350ee21a9a3b5c5ed0aba18d431685ad0ed61a9c3a785ed0c5a157431a876b0f0b1a9c2d587828ed71ce43c287870b5a1dac2ae85ed0c5a18d4352823b0f6a1e9c65a47b584ce31a42da8cd50f67103c93347a78aba17b431686350d4a1b642d585ad0d8e0dbc1bb853306a24d9c81847878aba17b431686350f0a1a942d585ad16f21e1c67085d518f60c7466247878b56268c4cf80f104761b3436c86d30b5a1b1c20490171f1649ec84247858b561dc43c1c00316491dde2d589a3133e18d431d86d90c5a) (q (ReplayFast.packedGroup 6 0x15dc66a400b81d6326408982270446320c47d8c5e801317ac66580eb193204fc0048c1101ea00545d681bf022a002c06e86bd190506fe0758c9905da0bac62f8271195100560048c1101ea013c2f58ccb01d6326409f80d70016045417182ed18be49bc8298f70801703d40278ccb01d6326409f803d0b5a16bc3c987990f3e3f841f883f519920fbc2608128801317ac66580eb193204fc01e860d00161e640f1800917a201343bd87ad002a317c17692b6813b16c42d78043037d00562f58ccb03c600f430680eb193204fc0048bd1009a1dec3c4800b0f32015c2d885af008e0054171811501e603dc01c8c2f013a0d1c5d6401581d6044c47d8c83009a326409f803d0b560c5c9378c7124c6334a004c5eb1996078c00587990c1a015c0758c99027e00f42d585db1906002462f80470a7a30bc07b811505c60bac18b926f195231c466982710d462eb43c4886e8013002c3cc85eb1996078c30680eb193204fc01e82ed022a002400a90208bb703ac64c811311f6317c91c8c2f0bb638320f1c0eb193204fc06480dd01a2035c06d8c8317a22eb462381e3013631c414a80c6801717ac66587b100160374068887119062f44638869f845e0a54417400b8bd6332c30680eb193204fc01e86350c5a3f840298051009a33246388bd100160234205840d105e333466982950e2a320c354868713a1002e01e85eb199618340758c99027e3f840298cc90016002400387b10f1a044c2d685af07de15042608ccd200a12c466791db015a317c5d688fb0322066c2dd460d87e210041fa88ff199917ae07581130db21b1c2f58387062117ae0758c990bd6311c433869f185e03dc0758c99027e183408a87990f62044c47d8c5f0b5a16c465c8851229a31c2306c69f185e03ac64c860d027e044c01e86cd0dae1b6436985ab0d8e0bb41758c5f1952011c47d926f20e20c5c1388c8319a631c45d680d500a24a9c3c5877f235a2414664844f21051a7e07581130db21b1c3b7869f06261e848ce469f8d3e311c3b780eb022618f431688fb02f209f23d0c69f11511dbe34f8177188d1a7e34f80d3019a2eb45e8804300aa114429e8cd10362304234fc0eb193204fc01e85ad0b620e6c1cf8ca91972320c133818310a2317c5d68c7105da073c3c780608c1b16ac2d682170456089c6698c830d42105c30640eb99aa03ac641885d188e036409e869f0f4216b47ac85930b1a334c6668ccf04521f7425893c50ede304242ec7a10bd7166466a40eb81d617ac3ca885d175a010c04e82690306317c65482ef02ee311c09e811501e603d47d58057182121762f5878911be21749828bd090bb237c42e80eb0bd624fc47a8c47027a4a5247ac6d90d8e055c7ae8fe891bf21743d085eb0f2a1b3436b806301a6032c08a8c4717a203cc07a815708a230440988595089e13ca42ec0eb05c6308462f82ef1952217406988a982f2311a42ec2e30f4217ac3c480ad01262f442288cd110ba3fa243bc299212d21760a68157182206c462340eb90ba03ac62385eb185e03dc3d08795022a05042ca8ccc90df0354953485d81d6311c1718c2118be0bbc65487a1185e17ac3ca8193199e16547408ccc81d730bc0758bad0bd61e2495440eb985e2174075887701ee17ac3ca811505c60bbc6108c5e81d7055c3d080eb008617ac3d68141026a333460884151ec22954638823711ea317a42ecc47185e24746238c2f0f4211440d68cd08f4322a4641886f18e200f402885eb0f5a21c410d88df188e04f4665885d0f42406a48ec1ab17a1237e2f587ad10de31c443887950f1202c45d68177185e06446678e8111bd22a62f587ad10de31c44388789123a2f444549305175922a648e8bd11152060c617818f0356311a454c26918be21bc63885eb0f5a22a248ec5eb0f5a21bc63888710f2a015449f8c5f123a311c09e894b0086026c7d580f304da32a41778114929721bc63885eb0f5a21c449f891d188e1e248848bac927f01542f58789008e308413482e3175a4a549538135185e14f4608491d8bd61eb44378c7118be23d44548bad0bd61eb44378c7110e21e240bc92a7185d23d60c788a9a41632a2438cccb01ba035c06d8c83175a311c0c782691952482c62f485d87e221722f5c5eb10df0c7465c485d8b5616b498990528f4316ac2d686850d0e182466945eb8bd61dbe18f8cb88bd731c402887a1007a1b3436c8c11067e04d407a81290bd6320c10d885d19a221bc3b78bd1035e311a437c76f188e03643bd84511996116c49f485d898216b42d784c7099633349f98cc88edf15fc2c18ccd199610049d145eb8c6a18ec36c862d0ede2f4402a80e30532031c84b801d185e06dc66885690bd51dbe0d781bb188e33442c28cd48d47014410f877a8d3f01440278c71064630420f1c8a90d3e317c0e7821d11ea0d3442e81e28d3f1dbc141821d00a208d413492a5175a0b8c1a687db19aa00ec07682c30d3e1a8c665905301ae3f823b7ccd50ede050c0a38c470b2e33323b7c87110de0874028891d04d22eb401d877b0ede1e243db81ff002202b248ec05118be4a7c0e7908a90df16ac2d683f119aa21bc48e8c1119a6414c1fc8cc9089a113c66881bb17a124fe1fa8cc8923b16ac2d683f1120a21bc669490587e21f741fc88ff8a82332247dc6d90d8e099c18892a491eb) (ReplayFast.packedGroup 6 0x13f21edcc4b0b2e33aa185c6cd0dae0c2c19780d50196019400483db0a8219f435e8663180a160c2c7830708ce306235ec5ad189a2f5c64485830c161a7c1838c7515a119f600483bd0c7618b4222858f0b1a3152331c0d5019601942d68663178630fc624860b0d3e13243f28ad08cc700242c185990b1e0c1c2338cf88a830f6c19780d700ca00241de86350c7618b42208c4b182a335c67184c90a8215e422f454199c600246728467895e2af21edc32f0196035c00485ad0b5e002c9ae8c1517aa338c674845b19ce131c0db8c3101d62fdc2598b08865f01945d1832f175e119c5d880d107b62e6a233c59508110f6e1978baf07b601945d184670b2e2eea233c009077a2edc5cf86cd0dae16b42d78bb309ee131c9ae8bb9036e2e84075877116110f6e0328ba30b060f6a204d27900150f6e22d8bb101a22e6a197cb9f0d9a1b5c1eb83db0812154c27e8553173a01945d180090d9a18d431d86d7065e165c2c587590a5a2ed426d84b5094d0cbe26580090756018c03383bd0ee22ecc285832f103d10261ed800907562e7c0328ba300c60ef45db857f0ee22ecc264880c87b72e7c0328ba307b6132c2648409176d0f6e00483ab173e0f6c5d880d1173603ac5d08467036e2eda233c0651746018c004818d176a2094204c57f17650f6e0328ba307b62e6c0ba867d17410f6e0328ba3173e03ac5d081b70cc5019606980cd00ca4a645cd83db173e11440d88bb687b7034c03288532532182c5dc80cd17361a7c5d3844f175e175420480550a7a0f6a204c0090b5616b402389890b6a2e921edc0d300ca2e8403280d3019a2e6c94c8451035a2eda032c0db00ca214c3ee80c9116e32f2032c7ff081218d431d84690af6010c3ff88530b5609a40668bc50812019402b8bd30012182c5ee85b500ce032436c86c717ae11ec1ed8bc7045e0c8c0478bcb0292119c5de43db80120eac2da9235100a1eb43e692db078e0b8c2598f85177901960668bd308f603345df80090756214c3058bdd0b6a019c06485ab0b5a01945eb927909920f6c5a2895d100a17543e68bc7078e08bc25986bd011e054c5de4065819a00244298065019215045e392350baa202c3de917c8a8301647c586bc88130024429860b019a1ffc5ee8269178a16d436686d70016102422688710a82161c27b4541819a214c3ff80090c162f741348bc50b6a002c204844d10e215045eb8bdd001224fc2598197177924fe2d585ad08fa491458f487197b600242d58bd90ad621c404e854117822f5c28d84af162121c65ed81b1177d1ffe227885310e20614004805524aa1b5c228809d0086026c7d580f30d3e182c2d58269019a1b342d684fd127e253c3ff8be117fa2f9c5f48bf50b6a17542658b44929f30640d88cf48fff018c0338009096a045c3c9879910061ffc1e48009077a1ddc91a8532927f30740d8893e90e3214c04d845110e203240d68c2d12970a64063487190a60324438460b882e182a438c0c705323302429c0d910a621c406d8c87129606c42288c8c9297302404e8451184e06b4646493f97ba114467d45678f121e542b380ac923b034c9868905a27e4a9a47fc3f51fc123ee1fc8fe091eb31ac1348c6690ef038c43b471581ee1e02004c0090e2a16ac2d7854d07a5237e26084c9238e3052454c5ab0b5a17e42f9898a837f015c0df47b3880211bc80e850a8e2b00243d9871490e303640698ba890df051409b8c1690cf13247c1485d80a6014463945e18bc2336a417c56909b5208e9fe8766902b050c64e47f3842e20bc63347dd81b64b223e0c63b0c6a118a38ac71500111e8667892d319bd1e46643839f19351d5e2d6929d0eae21342fc8a6a8edf21dc62247578b5a29b494e47158c7616ac2d790b507a51a8e31a85ab0c5a16b430485d90d551a863c680ac8cfb06e4331c583176d182e2d585ad0c1518361fb8e708c171a8480045e199da132460c45db8c9a1ba47e3450f99fa182c675430798360c1c26284c718250c1e66c84cb182d078e0a59134813b015c083809c802b166467c400980122fcc1838c2f002a05d46234015802a33440f181b317a100561838c2f03c62f4400a857f2616311c0d78c10860f005418381e317a206e466843078afa33520f1c307182201540048bf30fe6078a183c307199601540048bf3002a011407f8fab0122026c5d680d7015a1e4440a931b19920d5e2058540860f00542c98cd483c730bc1ab81a9188d00561ab8c4703c630bc00a81ad035633442288bd083c700541ab8c4700122fcc0758bd1036633442c08cd4802b33341ab8c4700122fcc665840101b6005461780eb02fa2f445d685e1068d00561ab8c47002a00245f980450bb500560af8357002a16942ce8553188e332c06d8ccd08020514667800917e62eb40d18095015a078c3c58791182232e43d78823102a3e148e3832d0eae11d4171830709821f0426d861f0a1e4b642854357802a333c0048bf30c761b5c31e86d90c5a06240ba818b06ae11146178ca90cfa0dac2f58cd50b0a334428d837314f917ae5718167150d176e0f181ab18222f4402b8662802b00245f9818d188e060461781ad002a33421f8c6cd0dae015c02d84f8854f015487941e380122fcc0d481af185e03ac5e841bf81fe3eaa075c0550fe5002e2d685af054d00260058008802b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x11c024807f0b9a436c2f6835311a60d146cf871919463b0473582e7077d1dc6126833301861ca437086ff0cce192c3b892ab06de429a3b8c33301861ca437086610cb6133c48d476f8e52030c19980470092415c4a281630bda17e492f89408e53030c4a486eb0086011c126905713a2192c3948733124a0dbc9194729a0ae2744199807d00f601fc04088791e3e02e430f46b98dfe4afa061c0c30666010c0238049138624ac12690570cc209ec4dc82ab0d72236486d91e9132d1ae6199874520ae1d9c4e1894d00fa01ec03f808105c60d141a980b90d711c76027905086db0db416c8fd104261c4444446f98b4e40ba377d05713191b5632587368d7b06e40da8dd08cc7354c0db8d248727198413d433386660e1c331807f00fa01ec04083930172271c4aa88dd06a60d1435cc0450092367c7608ecf096a12cc76685731d8d0cce33183330726240c2a088dd06e223744e3807d00fe0d4c1a28eb88cc70e4c2b7c00312a9029e1a280a687270ccc1c9801f003a1d4c2b7817287270e4c42f44ad91e6170447e43938ea616142bb872886670e4c19943bf90d212b43e543938e1a0b64140839300fa007c03f837d06a60ce48828130866701f403f8955138e0db414090fd1ac60df40b889cb000623741a989850a720d14766430ba12a1c7212bc71300360b4408d40b98616023c05c83330aa61d4c499855b04ae2442199c04300920efa12bcd0901730c2c04785530ea64c7c99083330172198c2ac89550ab2154c3a989cb0dd614e412b836d114a240a12bc25702e519f63258fc88cc70c2c0479321263e358c0b983330172011402485530ea61564481895502ce38846c384b51c4a152c49945c18dea170205cc5530ea626142ad8959018602e2265c38b0a81030e1c684ca81731d4c4c28fd112e619ac382804912fe25ec370825711de10247e288cd111a0b4406190db0171095e12b8381241910261638375270d0cce185808f0aa61d4c1c78333081223bc4c2855b12b23f444b987050cd6198c4bf83731f3a222c3b9897b0dc21cd40f289170a6e41844bb46638e261c9c49e897b0d6e3f14466888d05a2442c06180b9906a02e44b7454180360b449b344098616023c2ac84088997093432f92aa88cf14e41b98f9d0f8e444a204c5530ea6010c024893308ee15342234333871e0c2c04785530ea61b2436a86db0dae0ccc204846712061a0c4aa84cb11ba4d9c1b78a33115a272a265c00302ce44f44998887207a41b444289cb235226f2233c30b011e1564204c6c9071e011c02485530ea623bc4c2855b12b23f444b9840921b225ba204c705127a1bbc204834122a625ea204c6db091a030c466837126fd0cce185808f0c6218dc32186d70086011c199916104f50cce185808f0aa61d4c19985590846245a199c6370aa63adc499430b8aa61d4c02a805b06163d2421189368617016c78c805500ae154c3418f49085a108c6ec90790c620aac185871309fa42e42a984a900b60154230855908fa48dc4bc897d23d225c2185c55b0ab2256a095d1db22fe48e2064c70d2015018e03280090dae1b642d586c70616018c6028191031205dc0c78c1917c2044460684b5054e2efc06780c9181230741348c071eb616d495140c980c603440678c150c163022031c30b00ca0324031818902560ccc62580d1178622dc62243db947614e451b433380ca0c2c0318189025605f460f87f90b5609a400483bd0312182c37c86d902fa18f40ca836b188618b436381970e8616b434f82a7089e1f9408f8a8114c60dd45bb412b8616018c03281890db2065436685ab187e033c5e182a7023e204c94783170675018e185806500c6019c004833302ee060c0c28be5189e03d425a81170f26200c1ed8c3f019e03745e18c4b089e1144624812b18a10f6e0328c4317ca0c2c00483bd0db216ac363826908ce30ec18a84cb17850cce18580650dae1b6408882a70cc61b5c36c811106660c2c1ed80d10b2a10221edc2a7177a0f6c1348bc90b2a29c21edc009054e06445ec84b5031e2f3402186d90b6216bc3638f5b0d722f12199c30b0086002436b86d90b6216bc36383db04d2119c2a081110cfa063c7ad833317ae2ef45e68bc509661ae617788c9016600e2199c6d906160f6c23385410cfa063c0c886c70b5609a47ad800901a21024305833319e22fe46318cad19da16d41779276881306d46184333861616ac134800924f2002c305840917f62f9c9458bff095e0cca204c009077a16ac259840919be32ac63087772545102607a84088cfb0194331c7f9183d15062d5826900120ef436380650db205dc0c18c4d17ca30ec5e18c43062a12cc265c2ef01a22924625860b0df1119e185806501921b5c36c82a7022205dc3b743db80ca0f6c61f8c4d17ca033c06e80f51786312c2278c490813132423343db86161b5c36c817702220a9c1ed84cb17ae132420444cb898203440678c871912002c2648c8488132f245e9840914e10f6e03383db019e2ef407a846717ad0a9e02185b10b5e0a9a233c067001212cc80243db80120ef46448beb0d720cbe07a900486170cbc06a80cb01ae019400483bd0c7618b42d6830b08ce0f6c2ca800b0b0e15ec6028bc3187e3124628860b0d3e132c3f2844515a10f6e06b806507b5119e1ed86cd0dae16542bd8bc3089e) (ReplayFast.packedGroup 6 0x1bac58b40718dc21bb47df4049872a02ba023c01b0ae1011672a839f1d75010e0bd8179020e078c918809f050215ac0b9402382ba09f40ec81f8804301041fd90a0803f1d8c064401d877e01c400e893300e2008405c88bd050e272c00f89bd235221e47a392f90dde240a00ec0b9003a22d401182af00850076010804300460aac14380b900fa01fc157834506a622e41bb91a910f222147a387f5084e226416380b900f6007406383a306b606b40d585691ac9010e01182ab003e010c023815d008a008400f828713721bb405c88b10086011c923885b0c8e14dc13d8367124101161c088f680470a1c01180b900f619fc00e80c70ad23adc4954023804202e403d807f003e0b0c038807d06a6008c4e883451d12000c4a2402380420ddc05c91a9110a1fd401190591169008e01091a910f23d1c97c916300420d1489988f8804301c446e8569004600847c9402380e2000c463402180e21c3446e401f803e443c461401f850e01c405c807d00f601fc0408353003e22f44e589c7068a0ddc02285ed0042008c80b4045850e01c44e58377138e0d143768049133e07c40224049850e01c44e58377068a02e445e8023a0ce21e432a8f4725f2240c01182ab0e8d01160388287138e272c0228049135e1c044aa8719000621ac7608d9f0ee612d439a40238086011c8324021808e0124061401f80fe01f41a982e70046007c1998990803f02e403e801f0042011c024807f0c9e07c42e882150d861b2c19d8fd702610cce05c8023116a0ddc32a906710f23d1c97c904d11f1008e03f8081004616cc199860f07171d8c903433380460d1402380490ec6411a011c0470092008c06180230ce61d8c912891a80470d1403f80810ec63f5c01192070c1d008e0228d9f00923b0403e801f004602040f8851707de3b1c25981311bca24e2173c28713860d1405c88b90caa196447e876305ce412c155904485cf0a1c4e180b91172196447e92f90fc21d8c2f682e7200e25a2173c8350dce0d1470e428780e23c6c3b0856e80e30e2c1738071050e132c25e4287817201ec03f828705860e2c0238fb280e30b9c05c807b00fe0a1c161838b066601c40239347099e3ecc25644cf86660b9c9a3838b0b8220c426588ce85cf01fc143808107161704309833313a2264426789a905ce4c9c383911f12c90b9e1c580b900f601fc14382c3008e0b9c7d988f885cf0a1c199838b11163cc497c82e711ad133e324866f1fd63e8c7e244bd8dfe0e2c2e0828706660114021898d11ee234c2d386e3058e0e24993836f11163cc47de894502be4d7c0d2854912ed0e2e038828713720ccc15784bd099e01c44e1807d00fe3a841c588fd06f623641a983451d11133e14380b900f601fc16144bd850e1d143b3446780363d021c4c2c722ed0a1e199866f00e2119c25e86510a82133c75092ab0556090412888f9095a22fc1c486ff0bda17c41a293271502223c44687c5106a0a1c0fd8fb511d621cc47444cf80e20ccc23384bd0eca119c75082ab066619bc03884bd0a82133c46b86ff264e223c3e28f9703f601f47f483550ca21d1405c873d0d861b2c81544cf85560ccc33782c7208a0dc497c834522ee1f8c38387050f8a25944d48f9703f63f0a25ec9c31d42195415592ab0a82094446c855d11f9119e038838d138619541b7833300e2010c02386ff071623f4128837b04f6236499382ab068a404a1c5c6ff06de0ccc0389177058e0e1c46c4389866601c447c84ad117e1bfc3718345097a1c62199c3330a8201c405c88b907160cca173c0b900f601fc1c482e6866702e419988b100e222e423387651f52226a233c0b900e222e41c280b911421ca445a4333817201ec03f8685058601c445c838d1d4101c6038868508ce1bbc233842300e2119c199866709ce0dbc0f288811072192c267866100860124220846b0d19139e330864b0086011c024815d23ee0aac22284410a6e11ac2739398899f119c19980710cce02e40248899099e22ac86d88b5112e1bfc20444cf8172119c1998071099e22d2199c6df0dd61ba419989408ddf02e403d8043008e01fc3308251058609ea233c74900e2192c33389250dfe4934853888b06de1bbc23347498dc21bac4a446ef80e21dcc8d4454786e6080a233c54111850b9e1618ea080e301c4173910f12110efe1c385408407091410142e780e225120f8c64f0a8d01c623386ef017201c445a88f90cde09141b9874910f2249488982e7077d01c603881f10a8101c6394807106ee0dcc45f47298172226435b889683e302e41b7807111321adc1c3889680e31bfc3758071003e0074011866f264e429c445864d0ee6444c29b906111c6246c35b81f111851bbe377837b0a811bbe16c804300921bbc39488791e3e4c9c37f8e8712491ca602180470e520dbc1bb88c304a248ca394d1130a6e14e48309315122d1bbe05c804300923a1c44d46598caa4132233c0b9116219bc03d804900fe274437f89210586467c7e9897708ce23da2a3c04700924f22213c3811d410efe29c897a8667011c02486590ba10b9e0218049084e151c96b40c38c9e173205cd0570ee202e433089208173415c3b883330e8a030c3978767049a1dbc39486e10dfe1c8403e807b00fe0204955836f05ce1bbc309906710f23c7c05c91a71fe62692173c07d008a)) (q (ReplayFast.packedGroup 6 0x1754753494d8d0e3bd249ec9bf129a06ac49e494d9a8206a469743c7878e38ca0ffc1ff129927266ca8db50d0e36b24e3cf0b1d5e1a1c78a49c39d5e365425a8ea49287250c4e18d45035e370a4e1c1ab035234da4dfcdcd1a9e06d4700495992b2385a21ec62d0c7610f2222c62d0c761112088c6d90dae044216bc2d7062126f614982c293731d4c92c49b1811a26c24dac0870106145a4d8c0890a2d23de11e88f6935f49943e049a98c5a18f413f49a58c5a18f413e49a38c6243924cfc62b270109ce2fc85f315cd098e1318272933b19842214999a6424c7c0b949978f96118a132c27504c91efe31887be93231a1453285f914c509b60cf826d0341261e3259221130d26265c08e9f16ed1c5609e8714930f1bb40f2402f805e261a4bbd249232e25da4a4c949131126363e5845e929303644a449899292037406a8d0c905b00c44164987806605ca088c1110f5926163a992ac930306cc691497f88ca118421583ee92f706a40d88e2692ef16c436e497580620fba4b9c0511ee125c60b6803892df0164117808e92db378c0d78d6692d344d470b49659c8635840d78dde92b3390c0d48dde92ab35c472a81af1bd9254606b80cb1aed253e68e93051aed23de02a88f6929b390c74d839b1d1125264a480d301b6344a4a4cd0b01ae38f24a2c9451292252e06b80d119fd252668680cb1a9d251606980db019a34024a1ce071aae06d46ea4941835e06c46af46919a8e37140dd8e408d1f07240e5808e8c2b1a4430a868e9087192c3708842927f06dc75841ff855641f41ce83991c9507360e681fe927b06bc6df493984423dc2495c059125524ce07a81288ee3013c3b8492b85ae00e40eb831491f7014c47d40b98f2a02e245fc3fb075622fa220c62d0c761102492ce7504363a22490c093117d030e8d980c286171b841bb834506164bda35ec6630d7a06a40d68d328cc7248435e8662924334e46db81bb1c09003e81b84b3001e005c45f491b827e1e0248bc223044e39a2003c3fb000d24460b38fad1e8e438c7914909803616b438891fe83e3055c07781f0920709342d5865b0c8902b61fd80d708de204440787fd0f123d8c05648ff805a031a3e3c03d252d097e0eb8f8100b2104c2e3825f0f8e4c6247ed1d924450cfe16383710dda0cfa47cc01b21a91af60d586bc91ef038c04748f3884619ec23148ef80b208cc04748eb88fe11ec04748e98c6218ac02a805b08d1238e70b8e2b0d0e38da0ecc2ef03b110d66e081af1a850dfe00d82d306fe10d246ec67524751f7e7f787de89773d2c25d48d99bf20c7c767483388fa168a1acc2c706e20d62379c2291f051abe3b286ae89871c0c42388351416175c26187168b731b8c41988350b721c640ef8341061d0a4637982c70521235e2b0889a91a720dc4d548cf9f3a3ccc89e48cd949a299c3798b20919308ec11b815c918f00ec06a8fe0884f0dd421348c381b61c6c38b8313218922fe8de933c8a43156429048ab85a20c3a39bc235061d147e1b98736825f447c7e1823304220fb4388867b106e22ac27993a5025e053c3e5851f08d122f602890250b8522e61bd931704a20b4c181865b03ee3af239bc64b0e6e22d64408879110a1f147a389d48d6b0dcc7ce888b1e621dcc39a86b51e551dbe1be876e9163466c74744bf892212fa456c37706e628b20dfd20b05de1ec43cc8012803b00740df451f803a147a29ec01d0a791e9600e87a48d4f00743534783803a1e0a314c01d0c510e9600e83a4915700744a1487b803a21ea052c01d0149229600e93e490db007443648a1803a3f3a145c01d0515226e00e933e9133007476443eb803a0faa44bc01d1ead21c600e933290cf0074869485b803a4c1a429c01d14a9212e00e90029027007484042d7803a0b5a405c01d1f15201e00e8d10900b007492d4529803a14a23ffc01d2289097600e825c8fcb007483f47e3803a420a054c01d01511f7600e884a8f9700747e547c7803a3eda3d6c01d1f551e6e00e8f608eef00747af4039803a00e2047c01d011d1dc609d88668edf007435386c48c1b266c0f2443980a610e22b3c0d30acd0c16029860c80c31c1c182403f807e01823a4c72d1fd903e637580f88d731b8c35c474780363d72009c13500251ca607b92b8808f0b4c02346fb81c6252a1b6c38f06d9170e10c85c2875b125c1d643bb893a0eea377c01b17e11ba600d90e08d8b006c403467f80364802187c01b061d0c5600d83148623006c188467380361bea32cc01b0f35195e36286c70d921b0c91f463f8036489a307c01b2131174632789b48b93006c7a945c180363d6a2b8c2c7277115be32785c88a830e1c6f344e78dc638ea267c6e325f5132e37f92b4891718ec31f44898912122a010c01d083208f4814401381ea0452003ce390f1602b40038013004112f696e832a895b006c976443981b623fa213c7731e620b1c8f1861d06b10cfe38380c4866f0cfc19b810b26990f1e6fb81b51afd0efe1c2843886cf18ac318846286b712d407a813523a10cce32b833c862705140a1871a85cf11dc81c846101be46da095c1cf02550a1e00d8312842b053496e919083e3007499a41d98b6a12cc52440c387560fcc1e340b987f6010406d81430ef502be1d584b5078502061a2811c80ff05548eb407d810e0214308407b8dc2) (ReplayFast.packedGroup 6 0x2e435286b28173099c351840d0171001e1338b1f000d143e152854f0ca6143a3d6c0030a662ffc5dc891d186d14ce2d585ad0a65194e31a863d0c5a0e1c13d926f168a1aa43b387450b5616b432980030a674914299450f8c6a16ac31685ad0d56143c253c60912ee1ee2152c54d0a9e2c840cd8197030a0a9436c85b104d20c5435385ad0166044444192cb148a2d9442888ad094d0a960cd8197030a18f431680b3016e09e43d6811123fa16ec31a863d063e0a9447f8b66800f1fe400483bd0fb2001a58bc1b317b917061398ae8894f2c5c6218065094d14ce2d585ad164d0136004804119e22f740268f8280bf002402083bd1f060144299805e800f00246758bbb1632001a287c6350b5618b42d686ab0c12143c93a89d08a6714cc63c4307860e24520ecc0090db216ac13481890b8231940ec8bfa96eb12bc6794771895e1dc25a4cb4900112dae5b5822b043e31b25b5cca1043a31e25b3cc45179e06ac6164b65992e31125a5cb4b18a92d7600483f307f6335a5accac527a22bea5a8c13d02862fb205ccb31001231546758c69180230e46528223017248e2598cb310d3e21725a7d293192d2d36625873f000d25de00483bd0d9a1b5c36985ab0d8e08dc17d8976969732441ce8cb4969312bc25a8bf8968f019462580dd187d2d1631e862d184209ea59dcc43185606a46064b1998d2086463d4b1798860514656486f98d200fc63d44a798ba00fc637429780120ef46608297094d1d3e58b874f0442316a006c00900a6003466d8cd7104a336209dc86f0275205658c881518992cc6029804d17a52c8e1c3926e964300241fd83fd19c51fe636686d300b21a7c19187f8963f4ac4962473f80120ef439f4b19828e05146204b178e9e31f2589c2fb04f504ee626813b18092c3e110821b18ad22c634188b092bf17544af4b0780f201dc1044b05960a310409c8c04960b04dc0a18c0a953b464c57b4693a3aa46cc8df429d88b219d4228829d0d55075634981d4924b2a744924af99b0a06bc69049ff93fe2be46a481b51b8d2be60d581a91a5125b64b68e4887bb0fd41ee90b108e52bde35691c50d55118e4cf89a308c52bce37f92090e350f161fd83c508e91d5e10f88fa8d674bc4359875695cf273448d8d0e957739e47514ab98c6641523c2c5e30f092ade0a3813f1b452ace36186c909ed135e27084d6956303d438e4aaf8d0e11d254dca9b0bc601f2528c46f08020fec2018ef8944b09a411781dc92df09447d981dd20be44ec4b74a138796474a4fec00314a119169618644931b17cc2fc8a128c8b094432f899f1346191245ed28313a1008e330802290370d1437f8a248fa71bfc1a282c7242246c238bc0031635181601b83ee8b53000c4fe43e991d62632108c711109e4c3c1f482108adb000c56544998ca21d9439d44979e2636cc25a8efe87cb1d942b6435f93122e22178c60507c9092e3708716849317cc38085a90e4a1b9c1a282c727d22ab440d886b092e126479887d306be0bc4125824911792ab6373920495573b846f484c71dcd2aa6201918480c30b1c03043e587ca213a33bc67705724d4231bc6310c6e1a92217c42f276d25364a68ea294db29b47294aa594de37f2551c03d21ba1ca254ec21d044e39ca48dc9cd0196355a067c227019e246a54dc40d231e23ba220c009077a110254cc6e9105a0b5a549c8c902ba0c041a94097812a025c6814a75882623ba538c2d1062129b6536897b92f636ea537c1b71b9129b60d48dea94d707a40ee4a698bf2183a1e9c3d507a602349714a67896a36ba532c22b2359298e019812294b73c446fb84c91e09021e04393d694ab006c8ff4a4f8dfe479438c4a3f948617c451f4a4d873642cc38d4a358e563f62519c41d0a4d28ae32a8fcc944f18c431b86aa944b3c8499349fba7ba27ea510d27115d5286e31a862d0d461a92504c009077a02ec2224a058dfe0b1c9d78f269407056c7f449ff9b7234ec0d78dfa882b106420a86ac87ff00241ff83f319bd27c637386e5149d0b062ac8774857b015402d84608423084401c42bb85760af404742bf857e0b04047477590fa1dd444586211ff5110e60e81b119f504ae5d58ba1173a2e940958ba6884b109422143098612389a212c4251c3113ee32584fa93af35444ff8df3035e35f24c0c1b91a951af66b88ded036a38a2331c6631a9a372c0da8dfe8cc7198c69f81af1b79198e0d581a91a5910d635e8663086a06c44c049bd88464fda4d7c9d713e24faa003c0d7000d1836333860c866f1b6c19b40a5870e0292117c22f13791af60af86bc815f0fcc057494b935e1192012c569004924ce09a89328a7b036c4a5442b80aa14f21ddc42b0775216e1c3885a8c7f1c0431f44098dda102244cc01b1131212e321884a93ff06c40d98d30929b25347754045808a3a8a4fdc46109ae119631d863508c9272e78089cb1d4927de06b8904856f3c348d78eb084e709cc4fb42b5856e0ad404749d593aa381c6ea81b71cc527564ea81a9035a37e24fbcaf315d527c60d981b11a6d279e1cc8ed093bb060c0ff49d981a203746b049d79baa398c0dd8d569283035406b8ea88d230abc34889411a4e37724eacdc3036238d20e8c1d11c99273606680d31a05272e3438ef6937f26fc75947f98d8e1b6436b87e28f0f1fe43c349bf9ce6))) (q (q (ReplayFast.packedGroup 6 0xf0a006cb470bda001c0048b2109b602a42578145015e471c260800d054d02a6644839d073e32b40548c9c815f1b5c36684f902762c8426d80af000e00241de843d0b5616b417e40af89b649f45a382a7168e001c00483bd087a136c02080eb0756044446f83dd18120a5c051409d813a18b431a800b0d52003c05786350b62070411040af9692002436686d709f202bc5fc8cd906b6305a057c00700120ef421e82210f8221dc65d8111181d0276590800f00161a1414380090b5616b49598b47013a31245f28c4b015e067e3e6880f08e902762d685ab050e4acc0078b49163e001c005859d16421d8c0cf809c85fb32241ce8ac905532b042ed8ac2854f0024020850b1f06207c40180eb075620941ef8c87052f086c17f419f8c6a16c40cf81c1820e10ac4cb419f968e17b400384db0342067c13887c1054e03cc1c38c2901d620ec3a78f6c813b17b45a48b1f000e00241de843d0c52154c26d86cd0dae13e4586809d02be1e943e0874b017a4fbc44880f30f520704075811125e62fe2088c4c9157903ae0038009077a10f42d6915d15850276003819f0222026c3c3400f801611f40038c4f001618d4316859d001e00fc045840d0d5202740758c19023303fc08c40eb800e0a5a04ec007189e088422d8bd9035e30640838118807f1b3436c86d30b5a1b1c2b29084801f001c6278ced028a00241fe8065050e002c02083bd0c6a18b466d800f013a05247c282e3007e33dc354841b0576181c3b58c65248631da01fc065000e16ac2d692b319160e7c64f928f0646319401f8c76813b001c60c81a9186a013607587c0801f00240038cdb0756339467683fd050e002c34286350c5a2fec259804d0d52003c110842b013a2f644908bb48443001c136404d800e33b40048bfb0966336c0298ce5189e05141fe80410b5616b49598c8b001e0134215809d134a0aa45918b0f1f0d01360038bfb189e01940d08c3516461c541108c64801f001c676800909660ff460c85e1065d002e143800700121b3431d86d70b5616b4304800f060e129c2c0852d05fa002c22784c109ee11dc0a4846511d6314c678821700ca0ff4257814500990bf614384a70b020c1c0038a090c761b5c003852d0b5a16ac304800908ca33c425782fc894f0c1c2d685ab0c12001c00483bd087a129c1eb84f308ca314c67884af15922b045618ac5158e1b8432687010cca175c42288470ee6215c399839d1d9513ce00386d71e6d129e0038009077a10f418385ad0b561824314844108cb16ac2d6835f0a664a8429c8ada888300241de905318a633c46748cdf00ca12bc1d583c30f9a203c5284307850e001c2d685ab0c1233dc4118532854b001c314400f8b5a16ac304828700122c7c11e800f169214cc67882a50b0233ec1838cdf075613144064307889e2c5a17eccfb0dae33c436684f319be131455e42a5800e08f45a4853300120ef421e859d15922b1c5628163105d0a5e0d481af186a03ac5ec4287800e169423e812a847b16b42d58609000e00246768cf717f612cc299412b801206645ba812a8333001c67c40b980ae016c58383f1122a1e842d580b90169065e02a805b0f81001e003805b00ae1b3436b854d032e0f042248306832f15340038b0700b6015c03c85ab0aee15cc2ba8a1b07e202d448a87a1017322a49508992816b0fc4583805b00ae16ac2d68963131e269c42687a0815308fc17e400f8e7e14cc6294007816a003c00380a90c1616342c3858f0c5a413c31686c70e7a00242d585ad0b6231546798cb519fa01941fe81450b6e33141af928f10a20ddc43740b58332003e05480070b1a182c007862d209d02a600380a90b1a163c0cc8b4a8153001c2c6858f0a6a003e2c3858d050d001e00784410c6a001c2c485ab0c5a16b405486790d4a33f495085c08153003c31a80070b12162c31691c3169633742d685ab094d003e0cb80070b1218d4316819b001e09a436c83150cf21a9450186b2801f001c2c4819b0b162d2a003c6350c5a151400385910af2064c0c681910392072c35389a5050e1a9411e86350d9a1d6426d86d70b5616b43048777016a13cc1cb8296800f003c003818103320a94590850f017220548ce811f01521a7c5b5846518962e8c61e80d712e5119615280070332060400780b91642177c23285770bb1177e2d885af233a26a408f8235007202a40488b4f07361a1464d91371755176661581ad1961119623285a28a1f16ac2d692b30b4602e4232d3ed0b6e2cea05cd28f1351003e0038199054a2692003c54f054a001c353819d134a2c7c59080090172143c2bb84650ec6467405a85d905c61dac7068c4b189a2e8c5f2873f18a62514946800f0f8e17f42ef45d9816a38341cb8cc103662f3a232c6cd0c6a1d9c3ae887708c9143e31a862d0d4a0a1e00483bd0fb204ae29992f0817316ac2d686090bb2103405a8e0d0f81001e2878267030e0a942a785ab0b5a001c2bb92b301720a1c3b18b1f00121b6486f82b90dee04ac3f98b4d072e194a143c2670b5a16ac95986cd0c6a16c43b387450eba21445b58b1f001204ac3d68b4c8173143c2a782a5030e001c2bb80b90ec60a1a329ccc1035a30b2143c7f90d9a1b6486f83870ef102e611d86cd0c6a1b5c36c86d30d8e1d9c3ae831f25261f8a003c2670c6a1b643168007050e) (ReplayFast.packedGroup 6 0x15942e78ad90e164dd458043e58a9a2b2a1efc6670ab24f9a1eeca79150a140453d429da12e26ba000c0010539075600081d4878b000426b433180020cc21e1c00114690f060008a2a86b7000452a435780024cc2132c00104c9098e0008262866f000447e425f8002097a195c001097908560008214861300043a442578002095a08dc00102350c1e000850c85ff000445042fd80023f0215dc00123690a9e0008e2c854b00048d0429780021b12143c0010d2d09b60008452847b000498e422180024caa104c0010655076600091248383000433f419f80023cfa0ccc00122c1028600080a0832f00047b9413b80023da2095c0010db902662a9853721e24e6443c8f1f1fb644547f98099141904669cc88791e3e3f6c7fc8b3e82231b843758b3681570dcc25d4081810202aa075cb6d0aae2d4a05cd14122262b1a05ac7190de61c6a057c701069217dc38c40ab96ae155c5b940658e96445489c8064815344e4514409d8cce266c36a409986da2d8a048c55909f502062ac93aa803b29b400e897b154901963838a0080c7018c03289811bf901960d681b31a79018e1848e5280bf100c557404d86e21f4a020c42f08c100fe3b083e4803b06b453740178156246a00ac3711409003e3348f8e801b1b3c19b400b8dc227c2004c70d1371001e09e80808003000400580070afe165415e40078002003c00b4001801618d4316803f003a0004003803f0c52002c004862d0d8e003400a84af1692062c0ba87430d4e018a00ac03f00bd00360038001007e18a40058009001a33c425792c30082062c0ba8014801b001c000803f0c52002c00485ab0b5a1b1c3048499009a062c0ba86a7001a12bc031cc33195a17ac1b9853914f9013600080070d8e16b42d5860909322d24020c03f0d9a1b5c36c85ab0b5a2b0c5608ac715921c0437187c9146e17243b7834114f2026438c40158d4e003653c8ac9157e0dcc0b38c2a80030134003803f0016002467683fd000233dc00686850e72018c5da804102ea30d404a91370029018e0058007031e0764657400d800e000467b800b0c5a1b1c11e853303161d0c4118cf8800300240038ced07fa002c2d585ad0c1200343428ce500c62ed406b84751022203c3fe87890001018e2d68009000e33b41fe800b0b5e06240bb8bfb186a12cc07b900509824d7466d84c519ea16140cc403f8016001c00483bd087a16642ca8483025500762cb8595007e1a9400e404d8016165c0cc4041800e33b40048bfb0966017a00ac01519c900fe2d685ab0c12002c2cb85950832286a000c001267a2fec04a81751869003600585990331002e36686d700160034007857b007d003e0208483001d01060268007160e016c02c805700120ef43668635017202d422288f5008214cc45484af18ea234a020c3ff00c600240208cf1183a1dc466f404d87e22c1c02d805900ae001c2d68cf718ee336c2f0895e807f0f042244017800e00241de843d001f016c02b8b0707e224543d080590b5a249c48f805f0a0231d2006c19700174b0c006800b001e11f40038009077a18b47f285930af618ec36b80070a5a005a00ec03f25e1003e005800d0b260662006c00b000e002402083bd0c6a18b42d685af087a00340079053003a49949f9840b06ae13cc28a8063129601346298c4b180a1194237804f0d52181c15d881101c61fcc3bf880b160901360038009077a10f431a862d0886119415f86a8807f16b42d5827315d22134578401d8c7618d422f800f0c6a18b4005857d0d4a00340038009077a10f4152801788ca4bc2007c0090016010431a863b0b5618b42d686790c1210643558b470d0a4c4c104857d042e08cc0078c4b187a0fec23a805110221dfc582835708bd003e00585ad0b5619e420c820904724c4c00783570f0616ea007c00b083208241198239042e022431a85ad0b56182431686790d5615f49898685001a21745ae86d7168e0024366851709fa16ec00784b51076065400e80910f22002402084751022203c3bf878902864cf45d5400f8b7618f431687a7168e00240208b51107601bc3c08801002e0f0a006c0070016313c0068cf525220d5c0d88c18801b001c2be8cf88017002c23e800f050e002c3b184db000e00241de86350c5a10f42ce800d007e1034354804d015201946268c53095e017a032c00900ca12bc04e40a9807e022c08c409d982e06bc0d48cbf17ae21dc619406587ae001c00483bd087a017c075404d8c5a18d4003859d007e10343548009077a10f45a4845b00ca013402f8c5280cb001c01f808b09de44d4136404d800e00241de843d009a017e2d585ad2509013660e81af17b900360038009077a10f4007828700161d8c34286350b5618b404e800d0d52106c02f804d189a314c38f84af15810136005809d0c5a18d414386850ec6003c00686a900120ef420d805f00ca01342578ce319e2336463183ab0b6a0f1202fd2a50242181a026c06500120ef4143800b0d0a1d8c007809d001a106c31686350d522c8436686d7009a05247c282bb0c0e1dbc3b58c67238e13041cb81c500be32fa026c06500120ef420d8b210d9a1b5c09d84f908822c2402680a9182e06a461940a99662002402087870d3e038c7b78b6b2036237c66b400d964200242d585ad25662d1c0068c4d1892312c25783ab033e)) (q (ReplayFast.packedGroup 6 0x74c520834510e62b120e9c54f077e2ba42d38707124621b456f8555070a1d2c4468721092627443718863058a23e41bf864702da05a430785ed0be2084457841c183823a0c09d81d30496290452187071f3e223441a820104aa17e411242559b3228da125c1d30276290c1008765093228dc84e86c3147a156c89c824b111a28fc7c6424ba2724e744464225a34628f2100c5370a9228dc51d848f1df9074e09d870706e20b1c90887ef0d8220d43ea829112162b1c00a86e7068a4fa40268e1b0a0a140c31283a105e6036411284950f01070609d855b0e0e2a1489c888d106a074c0e08a2c83a72a141ee8f2683832a142a7801b066612641ee8a7f03d62a0a09dc0bf15ae153c09d86d1147104ee05f8ad703822b543b28ad302762b64926888d106a1f542a786ff0dce0d149f486b90bda2b3c7cd83bf03be15c453d41c1817e3c6c56b413b817e4fe456b40bf822229ec1b98ad503a604ec0888a7b016a2b6439780bf25ee21e40e08753091a154c2b189111599074e09d81110e5e19343258acf15a64e3c05f413b82762b4c325811114f628e405a8ad90ad2491c3a989e0827702d456c8763201602d43868ad8822302d48998ad8816b02d4569811114f6074c100860d0d621bb409d4111816a2b4c32583731e762b342a281110d621aec7f790a2822302d456986670c960444276413b827628e2101c6ff14d2493205ac0b514f60dcc05a8a7b0e5e02fc79d8acd0a8a1f7c48a8553113609541e140b5816a2b3c0e985db20ce2b4443c836d1e3e278488a82018ab21f0c56641d3922a0dbc4338acd0ab20a044f0866f27ce2af205ac0b506ee22e451c40b595aa1bfc3708913122a243c99d88b905160e0451c8acd05020d149aa8559235627841d183a1111a19bc15681c5106a2bcc5278405016904ee48a887b157a46ac566411981221672088c6eb1579038e20e83c0817f29ec4f08ad7017e2b3c56a864d06e6091497b8203110221e456c88391e8e1c349a28ad31e46268456640bf93c229ec56a80e3017e157451c40bf95aa29ec56b837321d617b405f8ad10c062b4c3348842817f43ac86d84130bda0b4456a8ad714f60dcc48a866d10862b4c3aa80bf06a20afa071cad714f62b544f082ab055e2b4c07185ed0c062b44380811106820d1437e8a3882231b841b989150e3221ac7988427278628e416280be81c70dcc39290eb14720b1c1a292f9248e074c3f0861703be473c92f86c3157a0ebc25582010e022b4204cc2d501310276388930e80cb0d14579402f805e213450e85f9143d00be50b898d142900760b3909a8003032400080910ae6161c2a68545136a00bc00e90fd1cc614dc03280e3013a057c27d807b023102767318e351de606a404e839b11b1038e73184ff0a6e274487486ff01c6061c5268ee681c7274437f90e909fe27547799241065a459c78c8f071cfe092c2ea8af080cb14dc54483731dce02e40c3887f10f238d440e8ddb03522c6c5a1843f16e100be4da802f085e0a72017c53721fa03ac017855b0ab2199c59f86ff07e100be0758111273221e47d68f47005e0dcc7aa8ae4805f0ec4553401d9cc60a7498193691c6a23fc0d58d80800314dc342801d0a9a151401785530aea038c09d82d900020ddc19a806511161dcc221887d157a12e4563444380f61cc4220c22d117228ea19ac11115ca2c04565887d126224d456c886b0e0614040eccf0911863962000c72d0aea153434286550702437c796904f00023b7c0c28e8d1ada345c8168eda82770e5c09d8eed06e60f7209dc0b910f23c7c0328a891bb62b92071c02f0aea19da017c833003b15cc2c38545003a43f439782d9136219d421784410a2e056c017865521be44bc09d816901c60ee48c987110ce60762017ca270d5a19d41868a9d15ee3f7c388833a803b15142c385730cee0e5c4da867508820cd400e802f212e11842688785209d110620c86370851018e4da829c803b0e5c00e806311fe4da2217c9b524824da447f8460853b0a744ea40eb885e03aa21ecde91dce06c4726442f8ab2156c59e41999de639540d88dec81c719d4217819901c618c40638975061910be33a897e8857195409d441b8f9616f401c43ff86ee28ea1f8c6b514f908b63268ada813307b4187409181220264116874500060322116c54d0a9e2b2204cc0910e8a153429b822d0aee1d4c1ff83f10e8a000c04c43ffa382061c89443f180062b121f2c37d0dd108b60648090813329e428f89de8123153c2a280910132153457140999d7e02442a2854d15be08b404885450a6e199c04c83f10d621bac35a8a8a813314dc2a2807b273221e478f88811072192c33380991ff20f921f8d39910f23c7c44088390c96199c7fc861f0aa60f962d1846b0d1217b49cc88791e3e493433e874d167d08b604885450a9a2b92055c67b2176487c1f6822d093e1f2a048cebf0a9a153c29b83e501560fc404884910ab23bf434c8a828123024456243f1950e408c564409194f2059c04840ab87ca15342a7853716062bf4544864b01550f962a6854f0a6e0f9487e82d907e22b244f684910ab244544458fbb226214821f8c55907e22b144f4866f27cd0fc62ac913109f50f962a6854f0a6e0f9424890fd16062bf44f786eb0c964e6433482af110221e43e288391f5a1a3423585a30aa6) (q (ReplayFast.packedGroup 6 0x6440c681931c2e34546ca8e9b12823a8c4828729020f0c7c74440a3808a041c70b80a30af224fa051c0a3020e0534755813d1b2a3aa42008e17031234544a0869c827b3abc0838e17029e12c409e8eaa829f041c70b80fb01463aa40a68eab0b36100480284c91d4e116c0da8d60829b041c70b813d8afe24fa083c10702ea3652083c13d1ac2053409a80f5020d04f60a680a31d5205dc68a81751282365409a80f5027a3a9c1fa846f136e045a09ec17708ae04f47528407014605ec16e83ae829b04f475280a302ea36540bd8eaf09623aac2bf8411029a05dc918868300d2108c16e82e6829b05ec0ba8d951d5e12c4755857f1d6206ec6b0413d877a05d409e93df0b16270a09ec1751b2a04d40518ea902ee34544a080ad1d5e15e42c58eb105363aaa083c107022b462c1a3410782ee3452051c5831d62028c0dd844f1ac1028e2c18eb10b2a3aac2c78eaf1d4e0fdc0518d95036e05d470b40a3898e12c4197409b9d5e3aac257806b9d4a324c0118e4302a201ac6ef80ff1ef23e141ad818b09d212749ec8ea3081e214c18f808387a207d4455406b8046390c0ba8e17036e159475840459c86008e0518d150136070c022895912ca377c0d88eb108a23aa403581b3009e3a8c09e80231ee204048cc8e690432053a011c083008a377c6ca80f50146026c0e1896503623ac44ac84511d5201ac0d98ea3027a085c0838eaf030e008c0a691dc8047365407a8023029a0452011c21700463acc10f814f863a39ca011ce9b1b2a0bbc73482e326ca4f7c2e380231d19041e0228ddf1b2a028c68a809b038625940d88eb108a23aa403581b3020e12c4755814d00260b8c7c8414d8f32202423741078ace203c23740a3808a377c0d88eb1038625947518c9301be4ab422c82a11ce6020c10c82651cd1020e0228ddf038625644b281b11d62020c2288ea900d606cc027813d2309026e0e1804512b207fc04d81831a29026e0228ddf03623ac40e1896512b207fc0bf8d951d121144754806b0366013c09e8f710686460c2374083807a00ec6ca817d1a2901ae1fa845b1d4d01160a780451d6206b470b8ea3063e070c0ff81870b3d01160a78eab008a130427484f109de3a9c0358e170106365401e80a307ee014c09e81c31926026c7c184b11d5e15d404886ad030e04b41ad932503fd028e06d80cd1d5211446b0409b808a13a40838c9301363a24492822b122e3acc256812d0411026e649814d042a0c8c00d8e73043e4c9475940839926026a035c14f008a13bc75384f109d213046498ea3063e3a24041806b1b2a026e1ad8f8480d706ac6b08eab027a01ac0b94083865a2492035c0db007a0fdc029843900d61e641a29228808b01147548451029e3aac0228ea90136471c0838131029a36548bd8d61019a06ac70b8ea3065a2494041409b87ee113475340839d1200f409e81c31fc21e640ff81871d5e12c4003901e808b471c0838131029a053c755813d0386100404d8031008a45ec6b081ab1c2e3a8c19689250399011606d814d238e365401e8083027a070c063845b01460cb402240a39d4e014c78c82831d561004044808b1ce624943be80a30f7a1a141028611137d026e751814f1d56100406d8107026205348e38d95007a020c02b813d03860cb4739892500a21df43bf87bd0f16026c6b081ab1c2e07364ee80db1b2a00f43bf878b068e345204dc1cd0136027c68a92a71c2d0736063803905060732083c14f027a070c07f81071b2a385c01e81ab1ac23a8c0d9845108b63aa4753831f065a24942d280910d0a028a0a7c13d0286053c7518e8926164bac70b80ff065a06ac6ca8e73124a358402881b3007a324c22e845108b611647548ea707ea10e455187991d3648e41318e688367036c0b9c4511d51053e7518143029e3ac40d981ad1ac2385c0839135232a13640b992ad030a15ac1c793ee82e73a9c2608eb1036635840d68e17013e070c68a81ff06c605cc9b9844b01ca3aa20a1c31f1d4504f66498145028604dc09e8eab1d12377c6ca80ff238e0c9c18d865709b204aa14dc4c70f65096e0e7825b23b6365212dc1951d360ba48a641ef92a24af44a740e985fa0e040748fd304b6094441e81ef006e02ec14d91d31d320f4214dcfd305360e04128883d046a03c434a82c282d30b840b490de81d345e405d838104a245cc4258f99107a3f4c11a86610e5a0aec0b4816d01d200e434a8a1281d3212c89d82c3024603b4074819d079625c2189c75f206502fe2ab80be85e72ce47f98b2a85ab015c4a142ad8962142a148c373116a0792145c31306960e8a139c55b10e6454489c425584aa1bfc139834506e20e2416386e7242203143e887ef141e386c1d08661017609343a8427394be15341b9841f1c8a297212ac65d0aa2468c05d838d04aa29641398eb514b909ce89091df08d6472a12ac55123461bfc1a286b706e20e244f98b1127aa1ae458a424b80ae41da112c1670922156488d42119506248c4368ade838307040e982110402358c56389df268e2b02108c13b0e0e074c7cf888d106a223c41c81c1070a153c1df82d91ac6197c12890df0da205b40b4821115d6288443942118c9244844f58a230bda09cc427805b042108062a783be83a7070409d81d30a9e0e149dd41d38e0e248c4368adf0aaa1d2c446883513a2) (ReplayFast.packedGroup 6 0x20d40b98523135905ce0b9833d27d223420b9c765134e17e48d1898a829f14e449d414d80b6015c24d871309f9050e0018956827b0d144ff413980b601643388fe2825f016c02a80570cc504a60d190f5034d047688f8fc304661c3c33d8837229204bc24f851507d102ae88f8fc30466092c09688eb0155044e89190da820f041c8b688ac820f47ac1b88d5481f71eec3da40df8f7629da06ac8ad1489030e1c293bc814745b4521409b80e21cca04bc22704561a2a014c5a50b42065c9ad401780ae00a46b68097002e04746904017812e005c0148d6d00b635d402b8d3701ea250c4aa818706c635fc2198d7b09920fdc96f409780b635d40148d6d02f2351402b8d37031634840c980971afd005e0148d6d00b635d402b8d37002e062c0c981791a4235fc6a28097836e36042c1857f1aee35ec1fa84c925c1005e02b835500ea01cc03b8079128626bc4aa89990a56005c6b4807500ee2f7c190835b06a500a60518373012e026c6ab802902ee4c5c05d88e68147026c6ab8029012e064410780bb125d025e04d8d57005205dc0c48d2103220dbc00b8d6900b2356c02b8d37037e35648388741012e028c43a890081470da418c90de812f00a405d8377118900a604d8d57005205d46a280971a06005c6b480591ab6028c1718301231a3562051d1ef00530dbc02d8d7500b2356c02b8d37005234840df8d590146030c8388e8b1ea2360c2ea85e911a20ddc4d640c3805601e41e88d2100ae34dc02c8d5b037e356400b8d6905ee0dbc18140a38136355c05182e30185028e02b8d3700b2356c0df8d59014641c2061c05b1aea35cc02b8d371a06004c3cc878d03de16543498d7a814735cc02b8d37026a03d404d8d5700b635d42d980a3096a12cc6bf858b1af5028e06181168137016c6ba80571a6e04dc04d80a31ab241c42d980d51a06273406f8d7307563a5402d8d751ae60fcc02b8d37026e45ec7b840df80b635d402c8d5b22f6171c6c1821f07f23dc206ac0a31ab209a41ce80228147028c690809b23dd028e02c8d5b00ae06fc69b409b80b2356c02b8d370136348405189cd01b2008c13481bf1ab1028e17180571a6e026c69080130f321e343ca803d026e0dbc00b8d6900b635d402c8d5b22f61d5c6c180a31ab20bdc06a877b060601646ad821b004609a46818f7d03dd035602d8d7500560fcc08940a385c6015c69b809b1a42004c3cc87b100b245346ad409b85c6005c6b480591ab60c046ac80a30136340c8a687af0f1602c204dc0570386026a051c1c300ae273404dc17d1285005e02b8d37020e035400b80a31a41005e09e8d030076041c02d8d7500ea00ac03b81291aae005c04d83f907e60fd46c18d731aee46242e28d590b66122406f409b820e016402b8d5b1a6e04e404d80fb073635140bf8d6c8253340c083805900ae356c10e8d37027245ec0ba8d45036e03ec6c081290f3e160c2bf8d771af610042df413d831206540a18d5681ab04f46ac80d504e209a46b68399004503561718029027a3564083805900ae356c10e8d370272016c6ba917b1a0600ec0a68d2112660bac3d18d6d04ce008c06a88c711f60fcc6c18e8b1ae5053617191ee82870e6c6b6413d80ae0bb41748d211ada062c08ec17f1285044e8c48d72820f015c69b805b1aea13246bd84c10891037e02c8d5b039e015c69b807300ee037c69091ef05c64b6c3d587af0f6e1e2c4328dcf05060b0c01140df85da028e50389328137087438e406b82aa471c07f8f851ef213641ad4069863e07fa022c40d0f0a178c30240238146377c01180451d56051c0a18e88808b3a8c01180a31bbe0ca403491c7008901a601180a31bbe324c27284d90256006c7c280459b2a04fc0834023808a008c75585950afe028c6ef806b09c601a470b804308c101a60518ddf00463aac03584e31d4e136428984e5098215fc75885951d5204f47578c931d4606e41948d610256038400d8f851b2a4bd475280e51a2a037c97e806880d7008c755857f1d62165475480a31bbe04f475780571926078c70b851b00d6365401e92230066042c4388ea306620cb418f801b1ce6249474480c900a2026c17582ed1d3639a40c786591a2a3acc4a08aa88137294c2ad8a6080d7028c8e38dde8047028c6ef80231b2a471c09e80231b2a011427f809b0982044c08e850b07fa01aa08ec13d02ea026c7578e171d62146c41087cf0a75044e0518ddf0046365402281751c2e13fc09e91c70b06130404d8ea9080206242858d151042250409940238046028c0a18dde804704f475784b11d12008c7408e17008a047417581791d35008e0228e890046345409e8eaf09621e7441385dd1d661e643d880a31bbe052c0738113082e053a089c1130f322024754840108dd044e74480231a2a039c0518ddf029604f475784b10f3a209c2ee8eb30f321ec43c987b7022613fc03382ad0982078c70b814d1d52166c4ec845b255a3a9c911818f05064bd40198a711d4a3a2c53a8e690b8639ca0a6c0e70146377c0a5841710a623bc11c8e7304b639a2011c13d1d5e12c43ce88270bba1e643d8814d1d66028c6ef80231c86105c0a580ef029f214c47782391ce639a4176914c829b1e7441387990f1a13fc09e8eaf0146377c75485a50802052c1569339098225a209ec0a31bbe008c721858f02f6))))) (q (q (q (ReplayFast.packedGroup 6 0x1c9c0888ac312123c6470583d709d6049455e855b09a5044656380b91582242c4838685002a28dc7e2888b1e62044412b882b03c9044634281d2818b1b8c37f8721018a1b043128ac9091a1c9c1ad89090e262b0c55e866b0be2130a00ac6e30dfe0dc41638014809b02e45608685120e242c36f801b146e0dc41638ac70dfe00561a2804d002a0e24908811d028a1fbc43481e107424fa406c85fb056502e605c86df00361bd451b8ac9158e0dc408840b981722b0c388856e817302e40f28fc511163cc43b9816122562b220b0c88b1e6222343ea864f0e4e073451b835925f209044ef90cd05720a9456381cf02c102e605c888b03ea07c456441f586e604347e28ac30e2215bc36f801b146e2b1c16386ff0c4902e67988773206a2b241b99127084e057c51b81131c7e10c49ca80b883e307c47e28ac283e31c449c941efa5ca07968b68abe839f077c70d411d858e0dc41678570814b029400b40ab87da159408e80ab09e904762b2811c80df1fb403741cd8eca4eb208ec3ed023901c603881e4837f09441c19260823315dc2c685910b120462074c51d1559005e00b80e88377005c20d41b9802e07c20d9c0171531068600b82be833b005c15a419b802e4d820cac01705ad063600b868e8307005c475417f802e235a010c0170041029600b80a482e7005c4524171802e0bfa0b2c0170ba1053e00b889a829b005c44c4143802e225a097c01710e102d600b8866814f005c42d408f802e204a03cc017101501de00b930080eb005c1924073802e201a02dc0171009016600b852880af005c3ff4055802e0972025c0170fc9010600b87dc8073005c3e5402b802e00e2013c08f002f012c00b804100aa015c0138059127625ac015814d02ca163c1e3814f0a7248bc05a4059802e010402a805700b2065402a8041002e016c02b84f50b2a10d2013c041004e3c6c02cc5930b02092a013c04b002e0104013802b80aa015c2cc85810869009e03c80750a2e259c49d854f004e00ac03b93ad213a048c05388ca8097053400b80410096163c0b2404b829a005c03a802700960164091812f008216643a0404b808211dc0a68143002e05942ca8599125e01cc025416580aa015c21a414d802e01042c0818c8287005c1da412f871a0682088c2c70dfe031202cc8e90679005e02c81730a6e005c020805b00ae044427a814308ee0702088c593025d016600b817300b2010423b892f02fe02d60a18919029a02d202cc173008201640b88477125e01ce0bf891880b3005c03984c102861d1402d805900aa23a46ec89e5054e1b6c3678397111101ce03a807300ee01e44cc40178ac205cc02085810a6e01d4039807700f226643a081650aca005c088896a802f01042c085830af600ac03c83cd00b6015402b80171cae06bc6f881831bdd053e4ad814f12d505ce0b980410b0605cc0cd804100aa015c2c084a2833715d4020417382e6015c02a89d70082015402b858d135d05ce0a1804100b600ac02b807902ea05ec2ca84f50b3205cc23b83cd1b6224ea0b9c05b00ae156c6f98f0309923c3a097c12f11d21cea0a1c173028605cc02085810ea605cc02085990b021d8c039805500ae01dc1618003128e1a444514173819205ca0c6c583031906562c18942831b015416a417f8a722432097c07500f215ec0974173926e059623b8040814f0d4c053416184f2066c3df404b80b6015c52d404182c245b449b804b02c201040b2916d02fe06340b98918831b0f7c486417f82fe153c497417f8e8224ba0b9c561057905960b28f1b137505964e082bd0ac215944bc89630fae251a0b0c56905790106020805500b6154c230412f8952145a020c041057a15a40b9404180961a1415e848700aa016c02085ed124e44e4486888d106a3664097413d84d2067209cc2ab20b1029e1e880a68097012c0b0813913a21d944e241398096058415e8139031a154c7f9888b1f76223441a85850aee01d402d805500ae01dc2b0856506ce05944dd898312d64edc20e86432456057c0b38901090a0d4c09e88da82cb0cf43b288d5068a424c8d1898e82c301dc09c85d3057a063403c86850c22012c2a98ff3111e210444687050e4216142bb807500b601542b0856506ce05844be8967138a124c19e80a306a6468c4c986490bde1be437882e502fd058615e856500ee04e42e9818d00f21a14308804b0aa63fcc4468835111e20e442485850afa15dc42c86810be6058476586150c9205944b591a312b905961fa80571b320594068846f101e1f3c29f8e5d035e37d20b0c05b00b2015415588b102c236640b282851145059602a80571a6a13246bc4161855e229a025c18d0e5e1d1459782bd009604be2b28963090e2452025c2bd0ac20af409c818d0aa6012c20e8ff31116016c02a93b70329012e15e8139031a154c7f9888b1f762234390858500b601548b68923124e4edc370864312322254025805500ae124c915815f025e05940b38161127a0f64236881111ce282c3b682c9090a23120cac97910fa251a0c6c2bd0ad2050a0bfc05500ae25b20b9c487126d04e60b9813902fd060e257890c82ff121c48f4173857a016c02a817308f205fc479893682ff0af40bf805b00aa23cc2b281c1125d05fe23c852282e715dc2a9805b00aa269c4d5856906ce26cc37f8fdb111a) (ReplayFast.packedGroup 6 0xba024c3170d961b0c0248ca7005633bc04480bd877635aa024c6cb006e07a40244057801e021c1c680b906c21b2c36184372346197c04580b3016e09440b4803f0d0a1c9c05e8fb3062e027402b828d229102f689d8a251f2a08bc7f482df06760fac09840b9801e022c0c281be812f441c00f408b801e05a401f8685010e0e3439386452276048c82f82510cbe09fc11a802701da153c0d340879ac6003a032c65f001e005c2b680c2809b15f423040498d860124045928907c635aa024c02707de04b428a85651565003e9fc8049001e0e3432f854f0e82150c38b4049801e00fc342838d0cbe01242a7874123461d8400189fd164a025c59b89530b4e17e441883450b520934695804d165a469c78c8087102e0f9c206819d04f10136418872304921c040744049871a197c9fc8a9500064ef2007c00f11da003c051804906e245b479d8ae0801f003c024c38d0171003e01f8049007e0e3432f86e527f602f400783450996003c35b803f0be62a042f6865f071a03149fd86e50cce0194280911f152d003e32f838d007e153c1b080c50d961b0c9fd86ff0cce28c47ce888f0f8a01342f68991234e274c00781fb0139013633386ff14623e7444887a90dca1d142658341009a15643f38167024a0e6c0de40c58dca1bfc33393470bf23e740f591df099647a4890888d25b21424283846b06920ac4321824d103212fc8c2916b113902f637286ff0cce02f432493470bf2031451789db068a093427391e1241d031635b8255147502f654f86b714b100fe1c6803f0173197c2a1404d86760ce418b8397049a0a4c13c403f8a9e1d0401f80b9009a492c2a78741007e1b4405c89d10ab2297435b916d042101368b680b913a2153c3a0803f2272223441a854f0e8200fc05c89d10dfe1d848d186d1009a290457493e90be217b488f8af081730e349df40af869e07cc4554097a7a62a5202ac71306b501360e08afc8093007c2a58049009a01543688097139e093432e9111071a4ec204bd3472222292202ac6d10145013600f8667009a2a441b8805513f20e24382869a80ab0dc4171824d00aa2ca438288cf02be152c05d9111071a45cc0d181a5006607240914055a76a3cec0f2404d868a1b9c26585f30bda1ae400f804d234e0154418911113e901568888a8c809b007c8888b1c8093152c32e88f9002d007e0248a79002a2b241c182510cbe007c5658019009a2b048908ac6809b012453c801504022b22024c01f0189005600c8015146e0ddc00f8acb083e2b1a00ac01f1596005453c88c10032007c565801514f20df414089df055e07942ac86671ff6223440e88930fea012455e870709260134447883909be192c3468403120e242c02a81c7230a17fc56340558032007c565801514f20df414089df055e07942ac86671ff6223440e88930fea012455e870709260134447883909be192c346840308d60b4c342890712160e9c1a0809707ca0c3c8c28ead262e05d40be81f30a7a4a4c4a4404d838a403c1d34049803e2b2c00a8a7906fa0a044ef80190cce07947fd888f1072192c346846b11163eec3e28559055e0b4c00d872d0e5e1a14389819f00aa12340af84fb0a4e14dc3138289017a15944fd8994803f1c348af8ac701921d8456486e100320e441ca89df052229e200ccac5003e0064561804913be19b4483890b15961c140268ac9002a3e7453c888d1116224c41a8fbb0fea02e451b83770dda3f1c16c861b158e01949f4881b051602bc0e385f51f061f0c86f855b022102e600c804913be2b2c0268ac9002a29e4561866d0e0a3e7416988b906f62b0431f8ac6809b2b2c00c8ac3158a2b1c00a8a791f8a223441a804d146e0d148498ac107061bd43b2903e809b2b1405c8aca80930124565801522de29e2024cac50ec6217a00ccac5009a046c565801514f200641b689de8033046c5658ac70dfe012451b9327111a20d400c93e882373f5c024ca37158e046c56587090caa012456093930c062b245b483af0b9a0d141bb87630c063ffc430847104ce3ae2024c11b15961c245638abd0e0628dc02489df0ec61d6c53c8725058e4be43f086f9092626840f2411b946e07045648abd067e29e4338842b083a0b642ad935711163eec98a90df022348b40f2404d958a0134564865102220c4c5654111809a2b2405cc0150d5e29e2026c0b914f20134062c015159501367eb804c8173006c026870f0ade2b0456380b91fae2b2a05cc70f00360b4c08d81e50c9a1bfc2ac837d0e960064307404d809a02e45658015118229e205cc7091342013655e81e507162b2c2ab8671002a3f5453c888b1f7610ac98b841d2459005602680150bda044456191a7018a277c56485470c96193405c4111809a005456385f10be602e656080b91589031602680150bda447c0e0404d958e1bfc4468fc5264e493456189df009a0dcc7e881d31591005656386ff106a4fa451b80c501722b040888ac906e6193400a854713bd044656388350dfe4fa451b81cd018b2b1c56281631d062b22026c7e1111a0a7c7e28ac304263f0c2ad8abc802b242c483868501722b045638015146e0b4437186ff009a20d438c8341018a2b2415481ef0b921c44705872b04ae04841ab40c5958e02e456086e30dfe20d438c8341103a242c4838685002a28dc06286bf05a2)) (q (ReplayFast.packedGroup 6 0x461476d83f508063b7477491c907ce3ae40088e6c80a339340038de903a206c42288ee6805300a4034802900a23b7c0038de9036e160c773405180a200a42bf8007010501460288ee10802345c06b806b0d3a387a041cee70052046c6f4406b82ea00a2034c1751c3d014e0bb8e1e80a30624014c0071bd2393402980291dc201440038de91c9a04dc027810102fa345c06981d11db2114443b8edf004610041cf8eb9233224e473640299c9a001c6f4805300523b6c20880510ae605540be84d50252145c0288101000e13742af829727de0742014ce4d000e37a403480510af63b7c2b983fb1c9a00b40038de9026e013c65b8d17034604a400d81d11db221dc011839f1d720be40148ee904523dc2034c17d00a706a470f4051800e10f2021c1b11dcd00ee20580df27e500b606d803b1dbd001e0168e4d000e3b9c93f81ad1db2387c43b80688077036406980cd1d36345c0b08d6c805b00b40ba8e1f00763b840218edf080206240848d16805b369401d8ee100863b7c2008007005a13042cd80511c3e03dc80291f50a9a064468b80d7113e010c76f803b1dc210041d78edd00a6050401e814b0fee1e5c3bf83a9245203a41e682e32511014601d8007008605ec2cd404380763b842c78ee50086387c0ba8da5096211dc00f4043800e163c016815f1efe3b94773851b00763b840218da500a207942c78ee500763b8465b84af1db6103c85c809280a3001c773803b1dc200b42c78ee5008636940af8f7f0a36052c65b814309023e140f284af01263b6c1d9834f0105010e0af8f7f008500b601d8ee1000e3b9c0f18e1f2446471c0858da5005a163c772852f008712c405e402d83c6387c0038ee722e23b640f19223005a001c01d8ee11dbe10042cd91c71b4a050401e8e1f063e0cb437d80431cee008c02880dd03221dec0998d168077162c77280071dce00ec0f18e1f0a36052c91191c70216369429781e5096a475c76d403b8b2a3b7c0a584c10a26138c76e83f50076010401180dd012a039c03b879b047e39dc77486870baa11cc85883e080773b6475c84e31dba144c26085951dbe052c65b806b1b4a04fc04a803b00ed02560728d168077085c0428cb700d6369401e80e51a2e00ec06e80d11d3622dc6b6403b87ea014c8c24007800e15fc01d40439d720874113822b044603a473b8e9b1dd239b40798eda8077001c01d80431a2e035c04a4043807603140218edc818b116c6b6805d81a20652021c05d1db6001c0628eb9008606440c48e1f1b4a3b84772814725e902562c18ede80bb001c0628eb9008600ec0c881891c3e369407b8ee11dca12c402e8e9b1d021e74413814b0b063b7c06885dd1ada3ba420988f680bb369402e8067019e037408e407388a23b7a01dcee1000e00ec68b8189000e06447728da50962010c70f8da501ee031475c814700e63b7402983f70f02089c1118e9b04d239b2039c0431c3e03dc00380e7018a3ae40a3814b08b606748bd8781042e08ac3bb8ee88077031475c8ee1028e010c70f80731dba13bc0ce91c71b4a113476f811100763ae4770814723ea04c422d80e91ada36443bd40738086387c01d80c51d723b840398305113d024e0a491c680e7010c70f8095018a3ae4003814b044e08ac07f80e91d363ba40a280731dbd010e062800703c64c2c0ba84c109de3b846d28edd02ee345c021817b1ada3b9404980cb09623b841fb80531b4a00f475c8ab70b063e0c76f80e9028b3b6c8fa88be800f03140a28edd08b6051476e81a51dc206747268565024a45ec8e38006834b051476e930b1c3e39340d5819f88b635b20a2ce4d028a4c2c70f80c51d7206ac9758d6d1db200b437d839f004505162b291c71dc20fdc72680530aca049400380c5863e3b62003cda51c9a3b840a28007096247d477280e9018a10ec7b88d1681d33ae411180e8818b3b846d2800709623b948fa8eb9007a39340a28fe10efa1f6c3fd8ed906520c440cf834d20c60f4c74685b31dd20314300419f868a14042a7800114ad001e726803d1d7205140cf8fe1203e1e64003419f9d72087473b832d1db103a60748e6c829301547c240ff829203fc65b821d0456088c73b8ee91cda12b4195419d880206562268ede82c706dc7734161996e0984137826c81d33ae465b821d044e08ac73b8e9b01d23ba2098c05322f604b622d8edc824b036c066811d9dbe11446b6411b82ea06dc70f410582f6387a079c10501e63ae418e8ed8820b12b411a8cb701fe04040828fb9052a0a4c35e40f380423b840a3834107fa03cc016803503ae0ef411a8da5032a47d40fc85b323720f22088c9f7230d03ee570853915fd03a68c4803504bd037e3878516818b1a1404840c3896a02f628d81e48023013c11182ed0f8e004c3c7879900221a8205ccd071a0606bc68740b7857209349be40b381f6037a051c00f1605022e2ab93fe81131b9437386e31491021e25882f480cb081c5354057849e391a007ce83001d012602584fc807f0c74455400fa7f200fc007801702d21a141c6865f010e022c05b80b301720d848d184370d861b2c02492e712de417c89d822f1fd200ac1ea80bc809b2644051404980ae003c043838d01720d841ae808b016e425c00b86c90d86468c3a080b300ca05a41e980490112164c0264089907e0702017c685055e) (q (ReplayFast.packedGroup 6 0x3d622380b3017a38d445680f482170dac31c8643085104262cb8028820f298c0a7402b80560202082c62f0c8209e2080ca1915c1009e20c815b004d035609782db03da469418a85410a61003e00780d480c7003c031404d801e013207dc00f01f502ce00780b281ff003c08340fd801e0bca040c00f010102a600780a88017003c00540f7801e262207ac00f0bd503ce00793ca81d3003c49640e7801e2bfa072c00f16dd03860078b7281bf003c57d40dd801e2b8a06dc00f148903660078a8681a7003c57a40d1801e24a2067c00f15d903360078b34812b003c04a404385b6010a065c025200d030600780c0818b05b486f40c18d0a025205fce15142101960328db114ce3bea05ec55b00b902b6809874a809f15640274095804a1d9a049c387000d01860b3806081234c0c2cf408f9f8a02ac5b0408986e61b8439286191e9a4bda041ce030b3a48c491d405784ee198405d814300ae066a012c7450006009400f4077811e297202fc003003d016631c862b162609f201dc68520bd00e60af909a806f42d405d87be8003017c000841505a611f455c836b0d5a289c00d872d006e0c449ad8197078a0c3201bc1550302145c0cb85a08003000416980370302423a01bc2d300be1cb400d847d0b42065c0009091020200e401b803b00b2129201dc00100be0b4c396801b08fa16840cb9091007200dc03b82511ef601cc0aa812b010600ec9db408382aa4d6431b4039820200e4169847d00ee09447bd80730e5a006c0cb8155136a0e949db405f88fa017a000c2d3062a04f475682d306220c7c43b8315135e0004963403f8e5a0154169836b1ef600fc0ee816d009501de11d873680a70d3c1a88026804b11dc2b489bd004a108c064898500a64402039d04125260a6432a830680db1984212404d96b23c4a022c039061100be29c801e802300441289260802305dc008402b80ce02fc5724011a43a0944008937900561c44304402b8b9609449bc80450ece008c0038011005648741aa806d07323b3c14087130e2200bc12180ea802300ac2e5815d04a24de4022899f243a01cc008804d062e0304304876700da00a2026c29702ba07b498b80730b9609449bc8045010500461289379133e48740ae872d0bda013406085e5062e075c00d9317052e0a1c1db8010809b01cc2e5825126f2011490e815d00ee013498b81ed052e020e090818102ea05b402587671ec901de2e5804504a24de490e806306bd01ce1289379243a05744cf802b0dd20c5c06086090b960114039876700da001a039c15d243a267c128937900561ba418b80c10b9601141af804d00c70ddc3b380068057094490e815d03b60dac1b288c91346267c396832100c6055c14083532462006c0f6823d050e05b401583b708d1018e90e825126f2172c464815d03b60d941b5831f008a1d9c01683210e5a0a040398f9103da08f40b6804b00c501ce04881a6809b013445e406d93ce008a035c2d1062901a604885a480cb01946d840678ab604ea032c4b11b51017e2d280010b4501768b6813a80a71d8c08c40518b0e163c04840018ad20004028854f27b500062bc8577000101462bc857700a200062b2800080a3151402981e50af215cc2a785770aa615945a087070e96223441a8b6f00a2366443985ed1cc9014638385450a9e2dbc3a580510a0222340c38e59103a38bc0d4843e80a715e42a785770aca000402986ff0e0e2d52029c5650af215dc2b9809100021a142a7854d0aea14dc2a9813b003e124c494892d15fe03f4372850110d20762027c775003d00ee270803a808b1cb43224043849e019201ec089119900b60a98a92802305b40154007800e37a401680111c9a0494021401180223b840038de9007a2aac2648edd033e004477080071bd200f42648edd15560174016403d805a001c6f4803d1ada032c0da80531a2d00f6016806700223b840038de90052369407a803d02f64b7c772403d805a019c0088ee1005236940038de91c3e06dc773803d03224b84772403d805a345c06b8072805b0044770802d1dba0fdc0148da5008a001c6f48135007a013c72681a91c3e074476c8877004601a4558404f80223b840148da5008a013c2588ee5020a004477080291b4a011402784b11dca15e400381631bd100b602280290022013c8fa8ee1005a3692027c0071bd200a46d280f5026a045c3c9879f126501160088ee1000e37a40148da501ea013c55584c91dba01440229309032901160038de90052369407a813500a2045c3ce88270f3220240088ee109923b7455584c1196e01b4288805f1c9a01ac75c9377044e087474d8e7708aa011454d828f03a901ae036821700d63ba42ff858308ea3b7a035c157000e37a40148da501ea04d4206845b00ee35b408a8d1680bf070c0088ee1000e37a42648edd1556116c0e8405180223b840038de909923b740148da523ea00b6258820b075d00460088e4d005a001c6f480291b4a04d401e804f03a206a470f8ed900a221dc76f802300d201ac1cf877f1fc23ae4408879900260b8c9b2805f1dd101ae0088e4d000e37a40288edf03623b9c0e883f5025901a610d82271cee0c7475c4011800e37a40148da5026a00f402781590b2a15fc2c58edf1dce3b9477181b701c2387c76c923102ee21dc1508d17004639dc06b80ad0436) (ReplayFast.packedGroup 6 0x19d4001403f8caa000a01ec685058500e623e8002806f01fc701809f048d00461c08010806b00041bc403187fe0372014c3db01b5009e1bd803e803322cc05140058002176a001c003000a00945994005800a000c01380011e762a3c0528018800b001468488f0800b23c4002800300522cca002c0031616000c0138001012a001c00c8005151e0cfc1c38a4a800b0dec00b4003806e00d400280250006009c01c8a5d26ae0cfc4458aa10ee600c201cc025004e000c3eb8034806f009c04a8001012500160128003000a00d401385450ab6158401c88ba806b00d402e4005a2da1f0c5414003804e000c0028b6c80071f0c01b80270002000c049403794e600d45a980370e06274201bc027006a2d4c2478ab5058e02244e840359a12032c01a8b6d019600d40138005800202b443c8005156a000c1c08006806b009c00086eb1a120b0401a888b1e621dcc889873320ce00c49e8861d16b62a841ac8076806b34240474031804e000488980a527a100ae1b887e680531c340414027a2da037a010caf91b11003e00091408013072c01080290afe165c2c5859502b2003c03c8513082200247f4806b03da09a409784470056125c00f400f8b2e0084003802701fe003c0e58021005215fc2cb858b0b2a05647798035031a1e6c11f8d5d021e2534018812f01d500d677985130832105406a894d01d500c60e5851300a5003e01380210052165c2ca83970cee0934018800f23f2447401a400f8042009c0148397006220a42cb800f000d00d6010802700520e5c01888290b2e165433b8321039615fc2c5801b069e014c06a85130822002401a82a30852122c02a80eb009900d60e5857f02e500c60e5857f047601cc0b94027804215fc396801104a203b403c85132512002487b806b02d2417c0f6826b02e100860ac8021070e3fa2010c159004e0e1c1188237010a00a401085970b2a1ab42c58059070200dc01886330c8209340508397129a2aec4f44031846e00a40108381031e162c021857f025e062c2ca803702f20164042808d00ae0dbc02d86470cb6165c2ca86ad0afe00f40188035037601b401582b71c6a059c56f403d8b2e16542bf858b079e1ab402a803d15fa037c7e38af080b30214046805880af008402b808d010a08c438885e700b318ac31c818f00b5009e1c383528043165c2c585950832008411f936500ea009c17d87bf00b249a44ce807d0c261c4432d827b0c82094a02bc18d070e4a2202ac9c913960adc4e380c311c5003e007837100d9012e0008006802b22144498f2e8003000405b80a5016a0ddc1b7828105b2031400a8441017e079403d803f00ae278a01fc2510e5a015401f81ed0095015e45c82d902d2029457080af26d62234445881d106a1dcc398805715b6019c0fe8d990c7e0f5c2f6884f15b902fe05a80b7014a0ffc00ac0b7000202940274001816e0dbc2e580a5050245e40af8961016a000401788b904a21cb45808aef002a27bc861849101f221e442a8fad268a14940718afc816b02dc1b780b4816f0dcc8b6806e815b14e488940a7884e222c1ba829f1fee3cba041c095204d01fe2b0847d0cea237404189b5018d015e29b8057027501be54280d9004a2a24053806d04ae04ec9ab888b0ee622342ad82d100fe2a0c0378a7f20ce0dbc31f8a81271a007a037c0251512029c03682570276156c03f8a83016e43aa036c025151201b406c80a70a3223844728a2d115a342409d87070ab64d5c446888b112620d43b987f50e6a2a141a28f2727d20a2c9f88273015a101429d8229038e01ba036c06d01b102de2f68603150200945448ff3111a20d46cc801e814f29f406c8025009e2a2203fc01f004a2a2403f813b1ff2223441a80a71502494c54240a7804a2a2406c807f02761f5c53e86eb1ff2222c3b993990a6e3cdc367888d0ab619ec7618a8480ff036403f85370a7215ac53e407f81b21bac9cc88791e3e009454480ab15023fcc2ac8d0914f901b6375801e804b00940644033804a402a000c07f14c20df48b78a1100022db415788b9015e079400180330046417c1618f9501e201b4572400180fe29841be82d301c211f498b81690caa1c5c00080330e8e05dc0f6819b15c901fe03f838101c20ddc38b800680ff03841bb86ed154e01fc30e8623048a029c5b691a910fe221441a87f516e202541a291ed017e17b41858987074613fc23581c300d1029e553807f048a284430e80e106ee2dc497b887f0faa386c0ef80b701762b9203fcaa700fe077c1ac87e10faa386c5b8407f954e03841bb86ed06b2221c7a388850fde46a45b6873500fe14dc3218ae5090642d203fc0e106ee2b9405d8b7102720e4a019c00700fe038429b803306e60ddc0c08aa714c2119c45c800103be2d7c5b6903b0bf22dc203fc0e1032605ec003803386e60ddc553931714c10006003800106e62a9a004c189001200a62cb80c88013002403f85970b1616542bf8151031605d428b923d0832471c08f8447005204ec00f80a700660d0406b827301cd035e1b9931704e62a12053c0a306e64c5c5444033806603442ad8f0d1a3e38d46fc8f171e0e035c95380e704e6049c532878a80670dcc3eb931714fa05340534009831605d42c585950b2e15fc0a88109020e048c8e3807f0066040c4d8851706a6042c07a90b70011)))) (q (q (ReplayFast.packedGroup 5 0x7c0068009019e079c0fb907b0226308c1108e0880130b44004400d85a2007c4168e3f019e002610180fa800700244f286cf0d9215842a284a1076a05bc0b5842d04b21f0c001872b0182003c0cc817502f2001c07f892b001900264f286cf00661b6c364842d04b205fc2a287c300060ed42b0872b01820e5c106800f06764db40088008801f0cdc0484003885a1cac2a2825900ae000a004c0090b35002e012800b118222e412883811ef64c5c0b4800f002e0d0418f8013017606140be817708ce07b413a8019008a4ab200cc01f0182128c01089af01f6006425b8553009601ac8b4401384a20e040058f7b002e0c7c1718355001e030400380350fd61e343f48797262e23240098877004e03b4140803c802700b40118dcf1a0a004c683401787020a0400b402795ce02c405c40178016011c0f9931711820e040b681b302fa04840ba800f0182009c0c180690a2e48f44da803b018e118a007c00b04a20e040b4872d007e003c04c805a801f0e040058251262e05b44608f7b003605a43968221004e0ee4039400b804a1f0c01780170016003c0278ae0801f005c02080e5019a124416c90df02be15642908f450071002e01487c3005e005c128872d0dfe002c06e801f09220b6486f815f26aa15644458fbb146601ca005c00b0f86005c1c0801f0502005c01786ff00520e048d580311476278c99d8345264e19bc1d0888d11162bcc15587d50ee60154043800e805f010c00b83810002017c0034029870200940178063002e1f0c024917902be039c926888b1f7600a406e8559012d01260128043802e028a017c02f002e036a017c3810182012a014c01700521b8437380da805300bc00b8345005100be0128017070200bc51d806301b900be0218667002e01242f685f3005e007c0698af30a02447c09d40498cce15645274043804a005c1c08a4700c6028a01cc0170071010608080e680730b641c08281262a44e401c804f222a283201cd11501510046024815701de00240dc803900f20d0423d8477030601043cd8237069e00940218011013a0e5c34193a1049a113c22584f500a204140038903016602f4025807a80a3070c1b7818b031e09ec32d83a30fe21fbc3b98f1f07aa01c4032808101f9010e021817e809300e402880790b3e056c7b28183046e11fc19089af053a2754227809f1f12012203dc0f71e2d01e6060803880ef000420f4037998e094a001c037000501a6342806880c71a1403140518d0a014203ac2f1000501ce1e0800280db0684001406b8d0a03ca02ed38f0005016e0b8800280b305940014057854a000a02ad2ef0005014e7338002809b) (ReplayFast.packedGroup 3 0x2c037870701ce004c06d91390006222c06e8fbb011618840044013801601bc007813b00c2000c06e400d870e0304003800d003d003e00180dd001e039c37f801301b6002c004c01f092201bc3f38efd06de0022009c00301ba039c37f800f00560046005806e801f19ac05580d2801b00041b780e70dfe1b9492684cf05a22234067883521d64d2483d400980de059c00f849101d2034428c87450ab2446429383ad0c3618842108ffb111a222c16886ef015e08940c186bb05960b343b487ab00120134073800d019e16e42f685f100a6034c03a806c801b0b8c2d9805d03ee01640f383971cdd0026168801b05c6)) (q (ReplayFast.packedGroup 2 0x419c006800314762b6c168838700b2001a002c00f0aa6000c037800900ce156400086831fa22b743358705000a102456d8a3b21b607dc8758387012622ac7ac84cc801f01bc004801d00de00240538001002a221c14f888b0ee6419c00680031476017456d400d80120004325800d01350026007813b0ab6) (q (ReplayFast.packedGroup 1 0x1d141cb806f001200040868f3b000e04ec389800313c62b842a3938b0dfe01dc044822d14760b1402c8036800f01bc00480011e760cfc9ab888b0ee6) (ReplayFast.packedGroup 0 0x45b40018001004a028a001c011004a00040018ae5115e007a000c00b000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32759 : (runProg 6 (evenMask 217) (s32759,get4 s32759 0) p32759).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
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
  have Z193 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z295 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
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
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z613 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z614 := (m.upC 12 0 [14, 4, 44] (by decide))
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
  have Z705 := (m.sepC 14 (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z709 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z712 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z718 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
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
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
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
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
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
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2739 := (m.upC 52 1 [53, 60] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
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
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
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
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3926 := (m.poolC true [37] [1, 2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4207 := (m.poolC true [22, 37] [2] 0 0 (by decide))
  have Z4208 := (m.poolC true [22, 37] [2] 0 1 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4216 := (m.poolC true [22, 41] [2] 0 1 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [2] 0 1 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 61] [2] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4473 := (m.poolC true [37, 41] [1] 0 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4475 := (m.poolC true [37, 41] [2] 0 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4477 := (m.poolC true [37, 42] [1] 0 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4479 := (m.poolC true [37, 42] [2] 0 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4507 := (m.poolC true [37, 61] [2] 0 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 61] [2] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 61] [2] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 61] [2] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [1] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [22, 37, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [22, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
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
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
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
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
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
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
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
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 23] [48] 0 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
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
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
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
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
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
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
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
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h31 h32 h38 h64 h78 h86 h91 h96 h103 h106 h112 h124
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u22 := (R u86 Z1076 86)
  have u27 := (R u91 Z1341 91)
  have u39 := (R u103 Z1977 103)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s32759 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3641,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z940,(R Z5282 u124 124),Z940,Z940⟩,⟨(R u4 Z1836 4),(R Z6166 u64 64),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2692,Z7301,Z2692,Z2692⟩⟩,⟨⟨(R u68 Z167 68),Z3877,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u86 Z1128 86),(R Z5527 u38 38),(R u86 Z1128 86),(R u86 Z1128 86)⟩,⟨(R u112 Z2067 112),Z6456,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u117 Z2847 117),Z7633,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u65 Z418 65),Z4416,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1328,(R (R Z5706 u38 38) u124 124),Z1328,Z1328⟩,⟨Z2245,Z6725,Z2245,Z2245⟩,⟨(R u57 Z3001 57),(R Z7817 u64 64),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u78 Z685 78),Z4643,(R u78 Z685 78),(R u78 Z685 78)⟩,⟨(R u86 (R u78 Z1534 78) 86),(R Z5860 u124 124),(R u86 (R u78 Z1534 78) 86),(R u86 (R u78 Z1534 78) 86)⟩,⟨(R u112 Z2488 112),(R Z7035 u64 64),(R u112 Z2488 112),(R u112 Z2488 112)⟩,Z3355⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3726,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u4 Z982 4),Z5306,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u53 Z1891 53),Z6238,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u53 Z2728 53),(R Z7362 u31 31),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u65 Z213 65),(R Z4214 u106 106),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1172,Z5562,Z1172,Z1172⟩,⟨(R u121 Z2126 121),Z6526,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z2904,(R Z7657 u31 31),Z2904,Z2904⟩⟩,⟨⟨(R u78 Z478 78),(R Z4498 u38 38),(R u78 Z478 78),(R u78 Z478 78)⟩,⟨(R u91 Z1374 91),(R (R Z5776 u106 106) u124 124),(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨Z2318,(R Z6900 u64 64),Z2318,Z2318⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨(R u78 Z701 78),Z4691,(R u78 Z701 78),(R u78 Z701 78)⟩,⟨(R (R u32 (R Z1628 u31 31) 32) u64 64),Z5966,(R (R u32 (R Z1628 u31 31) 32) u64 64),(R (R u32 (R Z1628 u31 31) 32) u64 64)⟩,⟨(R u112 Z2504 112),(R Z7128 u31 31),(R u112 Z2504 112),(R u112 Z2504 112)⟩,Z3424⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3780,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1023,(R Z5359 u38 38),Z1023,Z1023⟩,⟨Z1973,Z6306,Z1973,Z1973⟩,⟨(R u117 Z2750 117),Z7431,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u15 Z295 15),Z4260,(R u15 Z295 15),(R u15 Z295 15)⟩,⟨(R u86 Z1224 86),(R (R Z5666 u38 38) u106 106),(R u86 Z1224 86),(R u86 Z1224 86)⟩,⟨Z2189,(R Z6590 u31 31),Z2189,Z2189⟩,⟨(R u57 Z2929 57),(R Z7711 u64 64),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4566 u106 106),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1394,Z5794,Z1394,Z1394⟩,⟨(R u112 Z2376 112),Z6926,(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3208⟩,⟨⟨(R (R u15 Z731 15) u31 31),Z4720,(R (R u15 Z731 15) u31 31),(R (R u15 Z731 15) u31 31)⟩,⟨Z1726,Z6038,Z1726,Z1726⟩,⟨Z2599,Z7185,Z2599,Z2599⟩,Z3536⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3835,(R u4 Z147 4),(R u4 Z147 4)⟩,⟨(R u86 Z1105 86),Z5396,(R u86 Z1105 86),(R u86 Z1105 86)⟩,⟨(R u103 Z2025 103),Z6374,(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R u117 (R u86 Z2789 86) 117),Z7486,(R u117 (R u86 Z2789 86) 117),(R u117 (R u86 Z2789 86) 117)⟩⟩,⟨⟨(R u68 Z365 68),(R Z4373 u38 38),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u121 Z1280 121),(R (R Z5684 u38 38) u124 124),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2223,(R Z6650 u64 64),Z2223,Z2223⟩,⟨(R u57 Z2947 57),(R Z7762 u64 64),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u15 Z612 15),Z4606,(R u15 Z612 15),(R u15 Z612 15)⟩,⟨(R Z1473 u31 31),Z5828,(R Z1473 u31 31),(R Z1473 u31 31)⟩,⟨(R u112 (R u103 Z2429 103) 112),(R Z6981 u64 64),(R u112 (R u103 Z2429 103) 112),(R u112 (R u103 Z2429 103) 112)⟩,(R u112 Z3293 112)⟩,⟨⟨Z879,(R Z5249 u38 38),Z879,Z879⟩,⟨(R Z1790 u39 39),Z6102,(R Z1790 u39 39),(R Z1790 u39 39)⟩,⟨Z2648,Z7245,Z2648,Z2648⟩,Z3593⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3647,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u91 Z948 91),Z5287,(R u91 Z948 91),(R u91 Z948 91)⟩,⟨(R u68 Z1851 68),Z6186,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R Z2713 u124 124),(R Z7311 u31 31),(R Z2713 u124 124),(R Z2713 u124 124)⟩⟩,⟨⟨(R u68 Z171 68),Z3881,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R Z1153 u31 31),(R Z5531 u38 38),(R Z1153 u31 31),(R Z1153 u31 31)⟩,⟨(R u112 Z2073 112),Z6474,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R Z2880 u64 64),(R Z7642 u64 64),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4474 u38 38) u106 106),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1332,(R Z5756 u106 106),Z1332,Z1332⟩,⟨Z2258,Z6768,Z2258,Z2258⟩,⟨(R u121 Z3036 121),(R Z7836 u64 64),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u78 Z689 78),Z4674,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R u86 Z1544 86),Z5864,(R u86 Z1544 86),(R u86 Z1544 86)⟩,⟨(R u112 Z2492 112),(R Z7081 u64 64),(R u112 Z2492 112),(R u112 Z2492 112)⟩,Z3373⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3733,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u4 Z989 4),(R Z5310 u124 124),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u117 Z1907 117),Z6250,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2736 53),(R (R Z7369 u31 31) u64 64),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨Z225,Z4222,Z225,Z225⟩,⟨Z1179,Z5572,Z1179,Z1179⟩,⟨Z2138,Z6538,Z2138,Z2138⟩,⟨Z2908,(R Z7677 u64 64),Z2908,Z2908⟩⟩,⟨⟨(R Z517 u27 27),(R Z4505 u38 38),(R Z517 u27 27),(R Z517 u27 27)⟩,⟨(R u91 Z1379 91),(R (R Z5780 u106 106) u124 124),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2322,Z6906,Z2322,Z2322⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨(R u15 Z706 15),(R Z4698 u124 124),(R u15 Z706 15),(R u15 Z706 15)⟩,⟨Z1659,Z5982,Z1659,Z1659⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z7151 u64 64),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3465⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3789,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u53 Z1041 53),(R Z5376 u106 106),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u103 Z2005 103),Z6322,(R u103 Z2005 103),(R u103 Z2005 103)⟩,⟨(R u53 Z2754 53),Z7442,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨Z334,(R Z4276 u106 106),Z334,Z334⟩,⟨(R u57 Z1244 57),(R (R Z5670 u38 38) u106 106),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2198,Z6602,Z2198,Z2198⟩,⟨(R u121 Z2933 121),Z7727,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u68 Z574 68),(R (R Z4578 u106 106) u124 124),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u32 Z1412 32),Z5805,(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨(R u78 Z2384 78),Z6935,(R u78 Z2384 78),(R u78 Z2384 78)⟩,(R (R Z3233 u31 31) u64 64)⟩,⟨⟨(R u112 (R u78 Z797 78) 112),(R Z4728 u124 124),(R u112 (R u78 Z797 78) 112),(R u112 (R u78 Z797 78) 112)⟩,⟨(R Z1738 u38 38),Z6054,(R Z1738 u38 38),(R Z1738 u38 38)⟩,⟨Z2607,(R Z7193 u31 31),Z2607,Z2607⟩,Z3550⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3858,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R u86 Z1114 86),Z5407,(R u86 Z1114 86),(R u86 Z1114 86)⟩,⟨(R u103 Z2029 103),(R Z6398 u64 64),(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u53 Z2810 53),(R Z7511 u64 64),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4382 u106 106),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1299,(R Z5694 u38 38),Z1299,Z1299⟩,⟨Z2228,Z6666,Z2228,Z2228⟩,⟨(R u57 Z2951 57),(R Z7768 u64 64),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u78 Z631 78),Z4614,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1497,(R Z5832 u124 124),Z1497,Z1497⟩,⟨(R u112 (R u103 Z2435 103) 112),(R Z6991 u64 64),(R u112 (R u103 Z2435 103) 112),(R u112 (R u103 Z2435 103) 112)⟩,Z3317⟩,⟨⟨(R u86 Z891 86),(R Z5254 u38 38),(R u86 Z891 86),(R u86 Z891 86)⟩,⟨(R u103 Z1803 103),Z6118,(R u103 Z1803 103),(R u103 Z1803 103)⟩,⟨Z2663,(R Z7256 u64 64),Z2663,Z2663⟩,Z3601⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3691,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u91 Z958 91),Z5291,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u68 Z1859 68),Z6202,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R Z2717 u124 124),Z7339,(R Z2717 u124 124),(R Z2717 u124 124)⟩⟩,⟨⟨Z175,Z3885,Z175,Z175⟩,⟨Z1158,(R (R Z5548 u106 106) u124 124),Z1158,Z1158⟩,⟨(R u57 Z2089 57),(R Z6490 u64 64),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R Z2885 u64 64),Z7646,(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨Z436,(R Z4478 u38 38),Z436,Z436⟩,⟨Z1337,(R Z5762 u106 106),Z1337,Z1337⟩,⟨(R Z2268 u48 48),Z6819,(R Z2268 u48 48),(R Z2268 u48 48)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z7845 u64 64),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u78 Z693 78),(R Z4682 u124 124),(R u78 Z693 78),(R u78 Z693 78)⟩,⟨(R u91 Z1592 91),Z5868,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u112 Z2496 112),Z7108,(R u112 Z2496 112),(R u112 Z2496 112)⟩,Z3380⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3741,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u68 Z1004 68),Z5334,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u117 Z1914 117),Z6270,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2740 117),Z7393,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R (R (R Z254 u14 14) u22 22) u38 38),Z4238,(R (R (R Z254 u14 14) u22 22) u38 38),(R (R (R Z254 u14 14) u22 22) u38 38)⟩,⟨(R u32 Z1202 32),Z5580,(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2149,Z6558,Z2149,Z2149⟩,⟨(R u57 Z2914 57),(R Z7686 u64 64),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R Z541 u79 79),(R Z4509 u38 38),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R u91 Z1386 91),(R Z5784 u106 106),(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨Z2345,Z6913,Z2345,Z2345⟩,(R Z3179 u64 64)⟩,⟨⟨(R u15 Z712 15),Z4707,(R u15 Z712 15),(R u15 Z712 15)⟩,⟨(R u65 Z1692 65),Z6006,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7169 u64 64),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3493⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3823,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u117 (R u86 Z1058 86) 117),(R Z5381 u106 106),(R u117 (R u86 Z1058 86) 117),(R u117 (R u86 Z1058 86) 117)⟩,⟨(R u103 Z2012 103),Z6338,(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨(R u117 Z2781 117),(R Z7457 u31 31),(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u4 Z341 4),Z4296,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u121 (R u91 Z1265 91) 121),(R Z5675 u38 38),(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨Z2213,Z6618,Z2213,Z2213⟩,⟨(R u121 Z2938 121),(R Z7732 u64 64),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u68 Z583 68),(R Z4584 u106 106),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u91 Z1423 91),(R Z5811 u124 124),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u78 Z2394 78),Z6942,(R u78 Z2394 78),(R u78 Z2394 78)⟩,Z3243⟩,⟨⟨(R u1 Z819 1),Z5200,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R Z1762 u106 106),Z6070,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2611,Z7199,Z2611,Z2611⟩,Z3563⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3862,(R u68 Z159 68),(R u68 Z159 68)⟩,⟨(R u86 Z1119 86),(R Z5412 u124 124),(R u86 Z1119 86),(R u86 Z1119 86)⟩,⟨(R (R (R Z2054 u38 38) u39 39) u48 48),Z6418,(R (R (R Z2054 u38 38) u39 39) u48 48),(R (R (R Z2054 u38 38) u39 39) u48 48)⟩,⟨(R u117 Z2833 117),Z7568,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u68 Z379 68),Z4392,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1310,(R Z5698 u38 38),Z1310,Z1310⟩,⟨Z2234,Z6682,Z2234,Z2234⟩,⟨(R u57 Z2955 57),(R (R Z7793 u31 31) u64 64),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u78 Z635 78),Z4628,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R u32 Z1501 32),(R Z5836 u124 124),(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨(R u103 Z2444 103),(R (R Z7008 u31 31) u64 64),(R u103 Z2444 103),(R u103 Z2444 103)⟩,Z3325⟩,⟨⟨Z899,(R Z5268 u106 106),Z899,Z899⟩,⟨Z1818,(R Z6134 u31 31),Z1818,Z1818⟩,⟨Z2668,(R Z7286 u64 64),Z2668,Z2668⟩,Z3615⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3710,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u4 Z973 4),Z5301,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u68 Z1864 68),Z6218,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2723 53),Z7349,(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨(R u1 Z193 1),Z4198,(R u1 Z193 1),(R u1 Z193 1)⟩,⟨Z1163,Z5555,Z1163,Z1163⟩,⟨(R u57 Z2102 57),Z6502,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z2898,Z7650,Z2898,Z2898⟩⟩,⟨⟨Z464,(R Z4484 u38 38),Z464,Z464⟩,⟨(R u91 Z1368 91),(R Z5766 u106 106),(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨Z2295,(R Z6850 u31 31),Z2295,Z2295⟩,(R Z3074 u64 64)⟩,⟨⟨(R u78 Z697 78),Z4687,(R u78 Z697 78),(R u78 Z697 78)⟩,⟨(R u32 Z1617 32),(R Z5872 u124 124),(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨(R u112 Z2500 112),Z7123,(R u112 Z2500 112),(R u112 Z2500 112)⟩,Z3417⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3756,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u68 Z1012 68),(R Z5354 u38 38),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1963,(R Z6290 u64 64),Z1963,Z1963⟩,⟨(R u117 Z2745 117),Z7424,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u78 Z269 78),Z4246,(R u78 Z269 78),(R u78 Z269 78)⟩,⟨(R u86 Z1212 86),(R Z5585 u124 124),(R u86 Z1212 86),(R u86 Z1212 86)⟩,⟨Z2157,(R Z6570 u31 31),Z2157,Z2157⟩,⟨(R u57 Z2921 57),(R Z7696 u64 64),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4554 u106 106),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u91 Z1390 91),(R Z5788 u106 106),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2354,Z6917,Z2354,Z2354⟩,Z3183⟩,⟨⟨(R u15 Z720 15),Z4714,(R u15 Z720 15),(R u15 Z720 15)⟩,⟨(R u65 Z1703 65),Z6022,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2582,Z7177,Z2582,Z2582⟩,Z3500⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3829,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u117 Z1065 117),Z5391,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u103 Z2018 103),Z6354,(R u103 Z2018 103),(R u103 Z2018 103)⟩,⟨(R u117 Z2785 117),(R Z7482 u64 64),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u4 Z351 4),Z4306,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R Z5679 u38 38),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2219,Z6634,Z2219,Z2219⟩,⟨(R u121 Z2943 121),(R (R Z7740 u31 31) u64 64),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u68 Z590 68),Z4590,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R Z1469 u31 31),Z5823,(R Z1469 u31 31),(R Z1469 u31 31)⟩,⟨(R u15 Z2417 15),(R Z6958 u64 64),(R u15 Z2417 15),(R u15 Z2417 15)⟩,Z3258⟩,⟨⟨(R u65 Z843 65),(R Z5225 u106 106),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1779,Z6086,Z1779,Z1779⟩,⟨Z2635,Z7228,Z2635,Z2635⟩,Z3570⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3873,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u86 Z1124 86),(R (R Z5522 u38 38) u106 106),(R u86 Z1124 86),(R u86 Z1124 86)⟩,⟨(R u103 Z2059 103),Z6442,(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨(R u117 Z2843 117),(R (R Z7604 u31 31) u64 64),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u1 Z395 1),(R Z4410 u124 124),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1317,(R (R Z5702 u38 38) u124 124),Z1317,Z1317⟩,⟨Z2239,(R Z6698 u64 64),Z2239,Z2239⟩,⟨(R u121 Z2981 121),Z7810,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u78 Z681 78),Z4636,(R u78 Z681 78),(R u78 Z681 78)⟩,⟨(R (R Z1525 u14 14) u22 22),Z5856,(R (R Z1525 u14 14) u22 22),(R (R Z1525 u14 14) u22 22)⟩,⟨(R u112 Z2484 112),Z7029,(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3341⟩,⟨⟨Z914,(R (R Z5274 u106 106) u124 124),Z914,Z914⟩,⟨(R u4 Z1828 4),Z6150,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2677,(R Z7291 u64 64),Z2677,Z2677⟩,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3642,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z941 u27 27),Z5283,(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R u4 Z1837 4),Z6170,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2693,Z7303,Z2693,Z2693⟩⟩,⟨⟨(R u68 Z168 68),Z3878,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1129,(R Z5528 u38 38),Z1129,Z1129⟩,⟨(R u112 Z2070 112),Z6462,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u117 (R u103 Z2848 103) 117),Z7638,(R u117 (R u103 Z2848 103) 117),(R u117 (R u103 Z2848 103) 117)⟩⟩,⟨⟨(R u65 Z421 65),Z4418,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1329,(R Z5707 u38 38),Z1329,Z1329⟩,⟨Z2250,(R Z6730 u64 64),Z2250,Z2250⟩,⟨(R u57 Z3002 57),Z7827,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u78 Z686 78),Z4644,(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R u86 Z1535 86),(R Z5861 u124 124),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u112 Z2489 112),(R Z7036 u64 64),(R u112 Z2489 112),(R u112 Z2489 112)⟩,Z3357⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3727,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u4 Z984 4),(R Z5307 u124 124),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u117 (R u103 Z1900 103) 117),Z6240,(R u117 (R u103 Z1900 103) 117),(R u117 (R u103 Z1900 103) 117)⟩,⟨(R u53 Z2729 53),(R Z7364 u31 31),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u65 Z214 65),(R Z4216 u106 106),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1175,(R Z5563 u124 124),Z1175,Z1175⟩,⟨(R u121 Z2128 121),(R Z6529 u64 64),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z2905,(R (R Z7659 u31 31) u64 64),Z2905,Z2905⟩⟩,⟨⟨(R Z490 u106 106),(R Z4500 u38 38),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R u91 Z1375 91),(R Z5777 u106 106),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2319,Z6901,Z2319,Z2319⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨(R u78 Z702 78),Z4692,(R u78 Z702 78),(R u78 Z702 78)⟩,⟨(R (R u32 (R Z1629 u31 31) 32) u64 64),Z5970,(R (R u32 (R Z1629 u31 31) 32) u64 64),(R (R u32 (R Z1629 u31 31) 32) u64 64)⟩,⟨(R u112 Z2505 112),Z7132,(R u112 Z2505 112),(R u112 Z2505 112)⟩,Z3427⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3784,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u53 Z1036 53),(R (R Z5360 u38 38) u124 124),(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨Z1974,Z6310,Z1974,Z1974⟩,⟨(R u117 Z2751 117),(R Z7433 u64 64),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z310,(R Z4266 u38 38),Z310,Z310⟩,⟨(R Z1233 u96 96),(R (R Z5667 u38 38) u106 106),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨Z2191,(R Z6594 u31 31),Z2191,Z2191⟩,⟨(R u121 Z2930 121),(R Z7717 u64 64),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u4 Z563 4),(R Z4568 u106 106),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u32 Z1405 32),Z5795,(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨(R u112 Z2377 112),Z6929,(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3209⟩,⟨⟨Z758,(R Z4722 u124 124),Z758,Z758⟩,⟨(R Z1734 u38 38),Z6042,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2600,(R Z7187 u64 64),Z2600,Z2600⟩,Z3539⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3837,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u86 Z1107 86),Z5403,(R u86 Z1107 86),(R u86 Z1107 86)⟩,⟨(R u103 Z2026 103),Z6382,(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨Z2806,(R Z7487 u64 64),Z2806,Z2806⟩⟩,⟨⟨(R u68 Z366 68),(R Z4374 u38 38),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1288,(R Z5685 u38 38),Z1288,Z1288⟩,⟨Z2224,Z6654,Z2224,Z2224⟩,⟨(R u57 Z2948 57),Z7764,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u15 Z613 15),Z4608,(R u15 Z613 15),(R u15 Z613 15)⟩,⟨Z1476,(R Z5829 u124 124),Z1476,Z1476⟩,⟨(R u112 Z2430 112),Z6988,(R u112 Z2430 112),(R u112 Z2430 112)⟩,(R u112 Z3298 112)⟩,⟨⟨(R Z885 u22 22),(R Z5250 u38 38),(R Z885 u22 22),(R Z885 u22 22)⟩,⟨(R u103 Z1796 103),Z6106,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨Z2649,Z7246,Z2649,Z2649⟩,Z3594⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3649,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u91 Z952 91),Z5288,(R u91 Z952 91),(R u91 Z952 91)⟩,⟨(R u68 Z1853 68),Z6190,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R Z2714 u124 124),Z7321,(R Z2714 u124 124),(R Z2714 u124 124)⟩⟩,⟨⟨(R u68 Z172 68),Z3882,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R Z1154 u31 31),(R Z5543 u106 106),(R Z1154 u31 31),(R Z1154 u31 31)⟩,⟨(R u112 Z2076 112),Z6478,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R Z2881 u64 64),(R Z7643 u31 31),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4475 u38 38) u106 106),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1334,(R Z5757 u106 106),Z1334,Z1334⟩,⟨(R Z2264 u48 48),Z6781,(R Z2264 u48 48),(R Z2264 u48 48)⟩,⟨(R u121 Z3037 121),(R Z7839 u64 64),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u78 Z690 78),Z4676,(R u78 Z690 78),(R u78 Z690 78)⟩,⟨(R u78 Z1545 78),Z5865,(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨(R u112 Z2493 112),(R Z7086 u31 31),(R u112 Z2493 112),(R u112 Z2493 112)⟩,Z3375⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3735,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u4 Z990 4),(R Z5311 u124 124),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u117 (R u103 Z1909 103) 117),Z6254,(R u117 (R u103 Z1909 103) 117),(R u117 (R u103 Z1909 103) 117)⟩,⟨(R u117 Z2737 117),(R Z7387 u64 64),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨Z228,Z4230,Z228,Z228⟩,⟨Z1182,(R Z5574 u124 124),Z1182,Z1182⟩,⟨Z2140,Z6542,Z2140,Z2140⟩,⟨Z2909,(R Z7681 u64 64),Z2909,Z2909⟩⟩,⟨⟨(R u91 Z522 91),(R Z4506 u38 38),(R u91 Z522 91),(R u91 Z522 91)⟩,⟨(R u91 Z1381 91),(R Z5781 u106 106),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2334,Z6907,Z2334,Z2334⟩,(R u121 (R u117 Z3148 117) 121)⟩,⟨⟨(R u15 Z707 15),(R Z4700 u124 124),(R u15 Z707 15),(R u15 Z707 15)⟩,⟨(R u1 Z1663 1),Z5986,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z7160,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3488⟩⟩,⟨⟨⟨Z88,Z3799,Z88,Z88⟩,⟨(R u53 Z1043 53),(R Z5378 u106 106),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u103 Z2007 103),Z6326,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R u53 Z2755 53),(R Z7443 u64 64),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u4 Z335 4),Z4280,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u57 Z1253 57),(R (R Z5671 u38 38) u106 106),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2207,Z6606,Z2207,Z2207⟩,⟨(R u121 Z2934 121),Z7728,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u68 Z577 68),(R Z4581 u106 106),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u32 Z1413 32),Z5806,(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨(R u112 Z2388 112),(R Z6937 u31 31),(R u112 Z2388 112),(R u112 Z2388 112)⟩,(R (R Z3234 u31 31) u64 64)⟩,⟨⟨(R u112 (R u78 Z799 78) 112),Z4730,(R u112 (R u78 Z799 78) 112),(R u112 (R u78 Z799 78) 112)⟩,⟨Z1744,Z6058,Z1744,Z1744⟩,⟨Z2608,Z7195,Z2608,Z2608⟩,Z3553⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3859,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R u86 Z1115 86),Z5408,(R u86 Z1115 86),(R u86 Z1115 86)⟩,⟨Z2030,Z6402,Z2030,Z2030⟩,⟨(R u53 Z2817 53),(R Z7521 u64 64),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u68 Z373 68),Z4386,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1300,(R (R Z5695 u38 38) u124 124),Z1300,Z1300⟩,⟨Z2230,(R Z6670 u64 64),Z2230,Z2230⟩,⟨(R u57 Z2952 57),(R (R Z7786 u31 31) u64 64),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u78 Z632 78),Z4616,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1498,Z5833,Z1498,Z1498⟩,⟨(R u103 Z2438 103),Z6998,(R u103 Z2438 103),(R u103 Z2438 103)⟩,Z3319⟩,⟨⟨Z892,(R (R Z5255 u38 38) u124 124),Z892,Z892⟩,⟨Z1805,Z6122,Z1805,Z1805⟩,⟨Z2665,(R Z7262 u31 31),Z2665,Z2665⟩,Z3602⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3692,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u91 Z961 91),Z5298,(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R u68 Z1860 68),Z6206,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R Z2718 u124 124),Z7340,(R Z2718 u124 124),(R Z2718 u124 124)⟩⟩,⟨⟨(R u1 Z176 1),Z3886,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1160,(R Z5549 u106 106),Z1160,Z1160⟩,⟨(R u57 Z2095 57),(R Z6492 u64 64),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2892,Z7647,Z2892,Z2892⟩⟩,⟨⟨Z440,(R Z4479 u38 38),Z440,Z440⟩,⟨Z1338,(R Z5763 u106 106),Z1338,Z1338⟩,⟨(R u112 Z2273 112),Z6823,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z7850 u64 64),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u78 Z694 78),(R Z4684 u124 124),(R u78 Z694 78),(R u78 Z694 78)⟩,⟨Z1594,(R Z5869 u124 124),Z1594,Z1594⟩,⟨(R u112 Z2497 112),(R Z7109 u31 31),(R u112 Z2497 112),(R u112 Z2497 112)⟩,Z3412⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3743,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u68 Z1006 68),Z5335,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u117 Z1917 117),Z6274,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 Z2741 117),(R Z7394 u64 64),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u86 (R u78 Z262 78) 86),Z4240,(R u86 (R u78 Z262 78) 86),(R u86 (R u78 Z262 78) 86)⟩,⟨(R Z1205 u22 22),Z5582,(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨Z2151,Z6562,Z2151,Z2151⟩,⟨(R u57 Z2917 57),(R Z7687 u64 64),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z546,(R Z4510 u38 38),Z546,Z546⟩,⟨(R u91 Z1387 91),(R Z5785 u106 106),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2346,Z6914,Z2346,Z2346⟩,(R Z3180 u64 64)⟩,⟨⟨(R u15 Z714 15),Z4708,(R u15 Z714 15),(R u15 Z714 15)⟩,⟨(R u65 Z1694 65),Z6010,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2560,(R Z7171 u64 64),Z2560,Z2560⟩,Z3495⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3826,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u117 (R u86 Z1059 86) 117),Z5382,(R u117 (R u86 Z1059 86) 117),(R u117 (R u86 Z1059 86) 117)⟩,⟨(R u103 Z2013 103),Z6342,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u117 Z2782 117),(R Z7458 u31 31),(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u4 Z345 4),Z4298,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u121 Z1268 121),(R Z5676 u38 38),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2215,Z6622,Z2215,Z2215⟩,⟨(R u121 Z2939 121),(R Z7736 u31 31),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u68 Z586 68),(R Z4585 u106 106),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R (R Z1446 u96 96) u124 124),Z5813,(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨Z2401,Z6943,Z2401,Z2401⟩,Z3244⟩,⟨⟨(R u1 Z825 1),Z5202,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R Z1763 u106 106),Z6074,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2613,Z7200,Z2613,Z2613⟩,Z3564⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3864,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u86 Z1120 86),Z5414,(R u86 Z1120 86),(R u86 Z1120 86)⟩,⟨(R (R Z2055 u39 39) u48 48),Z6422,(R (R Z2055 u39 39) u48 48),(R (R Z2055 u39 39) u48 48)⟩,⟨(R u117 Z2834 117),(R Z7577 u64 64),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨Z387,Z4398,Z387,Z387⟩,⟨Z1311,(R (R Z5699 u38 38) u124 124),Z1311,Z1311⟩,⟨Z2236,(R Z6686 u64 64),Z2236,Z2236⟩,⟨(R u57 Z2956 57),(R (R Z7795 u31 31) u64 64),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R Z651 u79 79),Z4630,(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R u32 Z1504 32),Z5837,(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R u112 Z2481 112),(R Z7015 u64 64),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3331⟩,⟨⟨(R u86 Z901 86),(R Z5269 u106 106),(R u86 Z901 86),(R u86 Z901 86)⟩,⟨(R u4 Z1822 4),Z6138,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2671,Z7287,Z2671,Z2671⟩,Z3616⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3716,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u4 Z976 4),Z5302,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1865,Z6222,Z1865,Z1865⟩,⟨(R u53 Z2724 53),Z7350,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u65 Z202 65),(R Z4206 u38 38),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1164,Z5557,Z1164,Z1164⟩,⟨(R u121 Z2121 121),Z6510,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z2900,(R Z7651 u64 64),Z2900,Z2900⟩⟩,⟨⟨(R Z465 u14 14),(R Z4490 u38 38),(R Z465 u14 14),(R Z465 u14 14)⟩,⟨(R u91 Z1370 91),(R Z5767 u106 106),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨Z2299,Z6871,Z2299,Z2299⟩,(R Z3075 u64 64)⟩,⟨⟨(R u78 Z698 78),Z4688,(R u78 Z698 78),(R u78 Z698 78)⟩,⟨(R u32 Z1618 32),Z5954,(R u32 Z1618 32),(R u32 Z1618 32)⟩,⟨(R u112 Z2501 112),Z7124,(R u112 Z2501 112),(R u112 Z2501 112)⟩,Z3418⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3763,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z1013 68),(R Z5355 u38 38),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1968,Z6294,Z1968,Z1968⟩,⟨(R u117 Z2747 117),(R Z7425 u31 31),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u86 (R u78 Z274 78) 86),Z4248,(R u86 (R u78 Z274 78) 86),(R u86 (R u78 Z274 78) 86)⟩,⟨Z1215,Z5586,Z1215,Z1215⟩,⟨Z2159,(R Z6574 u31 31),Z2159,Z2159⟩,⟨(R u57 Z2922 57),(R (R Z7704 u31 31) u64 64),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4556 u106 106),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u91 Z1391 91),Z5790,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R (R (R Z2370 u14 14) u38 38) u48 48),Z6921,(R (R (R Z2370 u14 14) u38 38) u48 48),(R (R (R Z2370 u14 14) u38 38) u48 48)⟩,Z3205⟩,⟨⟨(R u15 Z723 15),Z4716,(R u15 Z723 15),(R u15 Z723 15)⟩,⟨Z1706,(R Z6026 u64 64),Z1706,Z1706⟩,⟨Z2584,(R Z7179 u31 31),Z2584,Z2584⟩,Z3503⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3830,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u117 Z1067 117),Z5392,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u103 Z2021 103),Z6358,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u117 (R u86 Z2786 86) 117),Z7483,(R u117 (R u86 Z2786 86) 117),(R u117 (R u86 Z2786 86) 117)⟩⟩,⟨⟨(R u4 Z352 4),Z4308,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R Z5681 u38 38),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2220,Z6638,Z2220,Z2220⟩,⟨(R u121 Z2944 121),(R Z7747 u64 64),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u68 Z592 68),Z4592,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R Z1470 u31 31),Z5824,(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨(R u15 Z2420 15),(R Z6970 u64 64),(R u15 Z2420 15),(R u15 Z2420 15)⟩,Z3259⟩,⟨⟨(R u65 Z845 65),Z5227,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1787 u39 39),Z6090,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2637,Z7234,Z2637,Z2637⟩,Z3585⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3874,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u86 Z1125 86),(R Z5523 u38 38),(R u86 Z1125 86),(R u86 Z1125 86)⟩,⟨(R u112 (R u103 Z2061 103) 112),(R Z6446 u64 64),(R u112 (R u103 Z2061 103) 112),(R u112 (R u103 Z2061 103) 112)⟩,⟨(R u117 (R u103 Z2844 103) 117),Z7609,(R u117 (R u103 Z2844 103) 117),(R u117 (R u103 Z2844 103) 117)⟩⟩,⟨⟨(R u1 Z398 1),Z4413,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1325,(R Z5703 u38 38),Z1325,Z1325⟩,⟨Z2240,Z6702,Z2240,Z2240⟩,⟨(R (R Z2998 u106 106) u124 124),(R Z7811 u64 64),(R (R Z2998 u106 106) u124 124),(R (R Z2998 u106 106) u124 124)⟩⟩,⟨⟨(R u78 Z682 78),(R Z4638 u124 124),(R u78 Z682 78),(R u78 Z682 78)⟩,⟨(R u86 Z1531 86),(R Z5857 u124 124),(R u86 Z1531 86),(R u86 Z1531 86)⟩,⟨(R u112 Z2485 112),(R Z7030 u64 64),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3351⟩,⟨⟨Z917,(R Z5275 u106 106),Z917,Z917⟩,⟨(R u4 Z1831 4),Z6154,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2680,Z7296,Z2680,Z2680⟩,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3644,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z942 u27 27),Z5284,(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R u4 Z1838 4),Z6174,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2698,Z7304,Z2698,Z2698⟩⟩,⟨⟨(R u68 Z169 68),Z3879,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1135,(R (R Z5529 u38 38) u124 124),Z1135,Z1135⟩,⟨(R u112 Z2071 112),Z6466,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2859,Z7639,Z2859,Z2859⟩⟩,⟨⟨(R u65 Z422 65),Z4420,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1330,(R Z5753 u106 106),Z1330,Z1330⟩,⟨Z2252,(R Z6747 u64 64),Z2252,Z2252⟩,⟨(R u57 Z3010 57),(R Z7829 u64 64),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u78 Z687 78),Z4646,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R u78 Z1536 78),Z5862,(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨(R u112 Z2490 112),(R Z7052 u64 64),(R u112 Z2490 112),(R u112 Z2490 112)⟩,Z3359⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3729,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u4 Z986 4),Z5308,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u117 Z1903 117),Z6245,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2732 53),(R Z7366 u31 31),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u65 Z218 65),Z4218,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1177,Z5564,Z1177,Z1177⟩,⟨(R Z2131 u106 106),(R Z6530 u64 64),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z2906,(R Z7666 u64 64),Z2906,Z2906⟩⟩,⟨⟨Z493,(R (R Z4502 u38 38) u124 124),Z493,Z493⟩,⟨(R u91 Z1376 91),(R Z5778 u106 106),(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨Z2320,Z6902,Z2320,Z2320⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨(R u78 Z703 78),Z4694,(R u78 Z703 78),(R u78 Z703 78)⟩,⟨(R (R u32 (R Z1630 u31 31) 32) u64 64),Z5974,(R (R u32 (R Z1630 u31 31) 32) u64 64),(R (R u32 (R Z1630 u31 31) 32) u64 64)⟩,⟨(R u112 Z2506 112),(R Z7136 u64 64),(R u112 Z2506 112),(R u112 Z2506 112)⟩,Z3430⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3786,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u53 Z1038 53),(R Z5361 u38 38),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1975,(R Z6314 u31 31),Z1975,Z1975⟩,⟨(R u117 Z2752 117),Z7440,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u103 Z323 103),(R Z4268 u38 38),(R u103 Z323 103),(R u103 Z323 103)⟩,⟨Z1235,(R (R Z5668 u38 38) u106 106),Z1235,Z1235⟩,⟨Z2194,(R (R Z6598 u31 31) u64 64),Z2194,Z2194⟩,⟨(R u121 Z2931 121),Z7723,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u4 Z564 4),(R Z4574 u106 106),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u32 Z1407 32),Z5802,(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨(R u112 (R u78 Z2378 78) 112),(R Z6931 u64 64),(R u112 (R u78 Z2378 78) 112),(R u112 (R u78 Z2378 78) 112)⟩,Z3211⟩,⟨⟨(R u32 (R u15 Z764 15) 32),(R Z4724 u124 124),(R u32 (R u15 Z764 15) 32),(R u32 (R u15 Z764 15) 32)⟩,⟨(R Z1735 u38 38),Z6046,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2601,Z7190,Z2601,Z2601⟩,Z3540⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3841,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u86 Z1108 86),Z5404,(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨(R u103 Z2027 103),Z6386,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R u53 Z2807 53),(R Z7488 u64 64),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u68 Z367 68),(R Z4375 u38 38),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1290,(R Z5686 u38 38),Z1290,Z1290⟩,⟨Z2225,Z6658,Z2225,Z2225⟩,⟨(R u57 Z2949 57),(R Z7765 u64 64),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u15 Z614 15),(R Z4610 u124 124),(R u15 Z614 15),(R u15 Z614 15)⟩,⟨Z1495,Z5830,Z1495,Z1495⟩,⟨(R u112 (R u103 Z2432 103) 112),Z6989,(R u112 (R u103 Z2432 103) 112),(R u112 (R u103 Z2432 103) 112)⟩,(R u112 Z3304 112)⟩,⟨⟨Z888,(R Z5252 u38 38),Z888,Z888⟩,⟨(R u103 Z1797 103),Z6110,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨Z2660,(R Z7247 u64 64),Z2660,Z2660⟩,Z3595⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3651,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u91 Z954 91),(R Z5289 u124 124),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R u68 Z1854 68),Z6194,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2715,Z7333,Z2715,Z2715⟩⟩,⟨⟨(R u68 Z173 68),Z3883,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R Z1155 u31 31),(R Z5545 u106 106),(R Z1155 u31 31),(R Z1155 u31 31)⟩,⟨Z2083,Z6482,Z2083,Z2083⟩,⟨(R Z2883 u64 64),Z7644,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4476 u38 38) u106 106),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1335,(R (R Z5758 u106 106) u124 124),Z1335,Z1335⟩,⟨Z2266,Z6787,Z2266,Z2266⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z7841 u64 64),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u78 Z691 78),Z4678,(R u78 Z691 78),(R u78 Z691 78)⟩,⟨(R u86 (R u78 Z1546 78) 86),(R Z5866 u124 124),(R u86 (R u78 Z1546 78) 86),(R u86 (R u78 Z1546 78) 86)⟩,⟨(R u112 Z2494 112),(R Z7106 u64 64),(R u112 Z2494 112),(R u112 Z2494 112)⟩,Z3376⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3738,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u68 Z999 68),(R Z5328 u38 38),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u117 (R u103 Z1911 103) 117),(R Z6258 u31 31),(R u117 (R u103 Z1911 103) 117),(R u117 (R u103 Z1911 103) 117)⟩,⟨(R u117 Z2738 117),Z7388,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R (R Z250 u14 14) u38 38),Z4234,(R (R Z250 u14 14) u38 38),(R (R Z250 u14 14) u38 38)⟩,⟨(R u32 Z1190 32),Z5575,(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨Z2145,Z6550,Z2145,Z2145⟩,⟨Z2910,Z7682,Z2910,Z2910⟩⟩,⟨⟨(R u91 Z529 91),(R Z4507 u38 38),(R u91 Z529 91),(R u91 Z529 91)⟩,⟨(R u91 Z1384 91),(R Z5782 u106 106),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2342,Z6910,Z2342,Z2342⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨(R u15 Z709 15),Z4704,(R u15 Z709 15),(R u15 Z709 15)⟩,⟨(R u1 Z1666 1),Z5998,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z7162 u64 64),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3489⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3803,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u117 (R u86 Z1053 86) 117),(R (R Z5379 u106 106) u124 124),(R u117 (R u86 Z1053 86) 117),(R u117 (R u86 Z1053 86) 117)⟩,⟨(R u103 Z2008 103),Z6330,(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R u53 Z2758 53),(R Z7452 u64 64),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u4 Z339 4),Z4282,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u57 Z1254 57),(R Z5672 u38 38),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2210,Z6610,Z2210,Z2210⟩,⟨(R u121 Z2936 121),(R Z7729 u64 64),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4582 u106 106),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R Z1418 u27 27),Z5809,(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨(R u112 (R u78 Z2389 78) 112),Z6939,(R u112 (R u78 Z2389 78) 112),(R u112 (R u78 Z2389 78) 112)⟩,(R (R Z3235 u31 31) u64 64)⟩,⟨⟨Z811,Z4732,Z811,Z811⟩,⟨(R Z1760 u106 106),Z6062,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2609,Z7196,Z2609,Z2609⟩,Z3555⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3860,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u86 Z1116 86),(R Z5409 u124 124),(R u86 Z1116 86),(R u86 Z1116 86)⟩,⟨(R (R (R Z2051 u38 38) u39 39) u48 48),Z6406,(R (R (R Z2051 u38 38) u39 39) u48 48),(R (R (R Z2051 u38 38) u39 39) u48 48)⟩,⟨(R u53 Z2819 53),(R Z7530 u64 64),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u68 Z377 68),Z4388,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1302,(R Z5696 u38 38),Z1302,Z1302⟩,⟨Z2232,Z6674,Z2232,Z2232⟩,⟨(R u57 Z2953 57),(R (R Z7790 u31 31) u64 64),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u78 Z633 78),Z4619,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨Z1499,Z5834,Z1499,Z1499⟩,⟨Z2439,(R Z7000 u64 64),Z2439,Z2439⟩,Z3321⟩,⟨⟨(R u86 Z895 86),(R Z5256 u38 38),(R u86 Z895 86),(R u86 Z895 86)⟩,⟨(R u103 Z1808 103),Z6126,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2666,(R (R Z7264 u31 31) u64 64),Z2666,Z2666⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3696,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z966,Z5299,Z966,Z966⟩,⟨(R u68 Z1862 68),Z6210,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2721 53),Z7341,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u1 Z180 1),(R Z3926 u38 38),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1161,(R Z5550 u106 106),Z1161,Z1161⟩,⟨(R u57 Z2099 57),Z6494,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z2895,Z7648,Z2895,Z2895⟩⟩,⟨⟨(R Z461 u14 14),(R Z4480 u38 38),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1339,(R Z5764 u106 106),Z1339,Z1339⟩,⟨(R u112 Z2275 112),(R Z6828 u64 64),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3072,(R Z7851 u64 64),Z3072,Z3072⟩⟩,⟨⟨(R u78 Z695 78),Z4685,(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R u91 Z1597 91),(R Z5870 u124 124),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u112 Z2498 112),(R Z7117 u64 64),(R u112 Z2498 112),(R u112 Z2498 112)⟩,Z3413⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3749,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u68 Z1008 68),Z5339,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1961,Z6278,Z1961,Z1961⟩,⟨(R u117 Z2742 117),(R Z7396 u64 64),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u78 Z263 78),(R Z4242 u124 124),(R u78 Z263 78),(R u78 Z263 78)⟩,⟨(R u86 Z1209 86),Z5583,(R u86 Z1209 86),(R u86 Z1209 86)⟩,⟨Z2154,(R Z6566 u64 64),Z2154,Z2154⟩,⟨(R u57 Z2918 57),Z7693,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4511 u38 38),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u91 Z1388 91),(R (R Z5786 u106 106) u124 124),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2347,Z6915,Z2347,Z2347⟩,(R Z3181 u64 64)⟩,⟨⟨(R u15 Z716 15),(R Z4710 u124 124),(R u15 Z716 15),(R u15 Z716 15)⟩,⟨(R u65 Z1698 65),Z6014,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2576,(R Z7172 u64 64),Z2576,Z2576⟩,Z3496⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3827,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u117 Z1062 117),(R Z5387 u124 124),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u103 Z2014 103),(R Z6346 u64 64),(R u103 Z2014 103),(R u103 Z2014 103)⟩,⟨(R u117 (R u86 Z2783 86) 117),(R (R Z7460 u31 31) u64 64),(R u117 (R u86 Z2783 86) 117),(R u117 (R u86 Z2783 86) 117)⟩⟩,⟨⟨(R u4 Z346 4),Z4300,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u121 Z1270 121),(R (R Z5677 u38 38) u124 124),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2216,(R Z6626 u64 64),Z2216,Z2216⟩,⟨(R u121 Z2940 121),(R Z7737 u31 31),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u68 Z587 68),(R Z4586 u106 106),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1447,(R Z5814 u124 124),Z1447,Z1447⟩,⟨Z2413,Z6944,Z2413,Z2413⟩,Z3246⟩,⟨⟨(R u1 Z828 1),Z5207,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R Z1764 u106 106),Z6078,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2623,(R Z7201 u64 64),Z2623,Z2623⟩,Z3566⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3866,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u86 Z1121 86),(R Z5416 u124 124),(R u86 Z1121 86),(R u86 Z1121 86)⟩,⟨(R (R Z2056 u38 38) u48 48),Z6430,(R (R Z2056 u38 38) u48 48),(R (R Z2056 u38 38) u48 48)⟩,⟨(R u117 (R u103 Z2835 103) 117),(R Z7587 u64 64),(R u117 (R u103 Z2835 103) 117),(R u117 (R u103 Z2835 103) 117)⟩⟩,⟨⟨(R u1 Z389 1),Z4400,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1314,(R Z5700 u38 38),Z1314,Z1314⟩,⟨Z2237,Z6690,Z2237,Z2237⟩,⟨(R u121 Z2977 121),(R (R Z7796 u31 31) u64 64),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u78 Z679 78),Z4632,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1507,(R Z5854 u124 124),Z1507,Z1507⟩,⟨(R u112 Z2482 112),(R Z7021 u64 64),(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3337⟩,⟨⟨Z905,(R Z5271 u106 106),Z905,Z905⟩,⟨(R u4 Z1825 4),Z6142,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2674,Z7288,Z2674,Z2674⟩,Z3619⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3719,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u4 Z978 4),Z5303,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1871,Z6226,Z1871,Z1871⟩,⟨(R u53 Z2725 53),Z7358,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u65 Z206 65),(R Z4207 u38 38),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1165,Z5558,Z1165,Z1165⟩,⟨(R u121 Z2123 121),Z6514,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z2902,(R Z7655 u31 31),Z2902,Z2902⟩⟩,⟨⟨(R Z466 u14 14),(R Z4492 u38 38),(R Z466 u14 14),(R Z466 u14 14)⟩,⟨(R u91 Z1372 91),(R Z5774 u106 106),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨Z2302,(R Z6873 u64 64),Z2302,Z2302⟩,(R Z3078 u64 64)⟩,⟨⟨(R u78 Z699 78),Z4689,(R u78 Z699 78),(R u78 Z699 78)⟩,⟨(R u32 Z1620 32),Z5958,(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨(R u112 Z2502 112),Z7126,(R u112 Z2502 112),(R u112 Z2502 112)⟩,Z3420⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3776,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u68 Z1015 68),(R Z5357 u38 38),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1971,Z6298,Z1971,Z1971⟩,⟨(R u117 Z2748 117),Z7428,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z281,Z4250,Z281,Z281⟩,⟨Z1218,(R (R Z5663 u38 38) u106 106),Z1218,Z1218⟩,⟨Z2160,(R Z6578 u31 31),Z2160,Z2160⟩,⟨(R u57 Z2927 57),Z7707,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u4 Z557 4),(R Z4558 u106 106),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u91 Z1392 91),Z5792,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R (R (R Z2372 u14 14) u38 38) u48 48),(R Z6923 u31 31),(R (R (R Z2372 u14 14) u38 38) u48 48),(R (R (R Z2372 u14 14) u38 38) u48 48)⟩,Z3206⟩,⟨⟨(R (R u15 Z728 15) u31 31),Z4718,(R (R u15 Z728 15) u31 31),(R (R u15 Z728 15) u31 31)⟩,⟨Z1712,Z6030,Z1712,Z1712⟩,⟨Z2585,Z7181,Z2585,Z2585⟩,Z3505⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3832,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨(R u117 Z1069 117),Z5393,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u103 Z2023 103),Z6362,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R u117 Z2787 117),Z7484,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u4 Z353 4),Z4310,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R Z5682 u38 38),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2221,Z6642,Z2221,Z2221⟩,⟨(R u121 Z2945 121),(R Z7753 u64 64),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z595,Z4600,Z595,Z595⟩,⟨(R Z1471 u31 31),(R Z5825 u124 124),(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨(R (R Z2422 u39 39) u48 48),Z6972,(R (R Z2422 u39 39) u48 48),(R (R Z2422 u39 39) u48 48)⟩,Z3263⟩,⟨⟨Z859,Z5229,Z859,Z859⟩,⟨(R Z1788 u39 39),Z6094,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2646,Z7235,Z2646,Z2646⟩,Z3589⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3875,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u86 Z1126 86),(R Z5524 u38 38),(R u86 Z1126 86),(R u86 Z1126 86)⟩,⟨(R u112 (R u103 Z2064 103) 112),Z6450,(R u112 (R u103 Z2064 103) 112),(R u112 (R u103 Z2064 103) 112)⟩,⟨(R u117 Z2845 117),Z7627,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u1 Z404 1),Z4414,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1326,(R Z5704 u38 38),Z1326,Z1326⟩,⟨Z2241,(R Z6710 u64 64),Z2241,Z2241⟩,⟨Z2999,(R Z7814 u64 64),Z2999,Z2999⟩⟩,⟨⟨(R u78 Z683 78),(R Z4640 u124 124),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u78 Z1532 78),Z5858,(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨(R u112 Z2486 112),Z7031,(R u112 Z2486 112),(R u112 Z2486 112)⟩,Z3352⟩,⟨⟨Z930,(R Z5276 u106 106),Z930,Z930⟩,⟨(R u4 Z1833 4),Z6158,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2681,(R Z7298 u31 31),Z2681,Z2681⟩,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3645,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u91 Z945 91),Z5286,(R u91 Z945 91),(R u91 Z945 91)⟩,⟨(R u68 Z1848 68),Z6178,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2699,(R Z7306 u64 64),Z2699,Z2699⟩⟩,⟨⟨(R u68 Z170 68),Z3880,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R Z1151 u31 31),(R Z5530 u38 38),(R Z1151 u31 31),(R Z1151 u31 31)⟩,⟨Z2072,Z6470,Z2072,Z2072⟩,⟨Z2878,Z7640,Z2878,Z2878⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4473 u38 38) u106 106),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1331,(R Z5755 u106 106),Z1331,Z1331⟩,⟨Z2256,(R Z6763 u64 64),Z2256,Z2256⟩,⟨(R u57 Z3011 57),(R Z7831 u64 64),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u78 Z688 78),Z4648,(R u78 Z688 78),(R u78 Z688 78)⟩,⟨(R u86 (R u78 Z1543 78) 86),(R Z5863 u124 124),(R u86 (R u78 Z1543 78) 86),(R u86 (R u78 Z1543 78) 86)⟩,⟨(R u112 Z2491 112),(R Z7059 u31 31),(R u112 Z2491 112),(R u112 Z2491 112)⟩,Z3372⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3732,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u4 Z987 4),Z5309,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u117 Z1905 117),Z6246,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u53 Z2735 53),(R Z7367 u31 31),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u65 Z219 65),Z4220,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1178,Z5565,Z1178,Z1178⟩,⟨Z2137,(R Z6534 u31 31),Z2137,Z2137⟩,⟨Z2907,(R Z7672 u64 64),Z2907,Z2907⟩⟩,⟨⟨(R u15 Z500 15),(R (R Z4504 u38 38) u124 124),(R u15 Z500 15),(R u15 Z500 15)⟩,⟨(R u91 Z1377 91),(R Z5779 u106 106),(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨Z2321,Z6905,Z2321,Z2321⟩,(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨(R u78 Z704 78),Z4696,(R u78 Z704 78),(R u78 Z704 78)⟩,⟨(R (R u32 (R Z1631 u31 31) 32) u64 64),Z5978,(R (R u32 (R Z1631 u31 31) 32) u64 64),(R (R u32 (R Z1631 u31 31) 32) u64 64)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z7139 u31 31),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3460⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3787,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u53 Z1039 53),(R Z5362 u38 38),(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨Z1976,Z6318,Z1976,Z1976⟩,⟨Z2753,Z7441,Z2753,Z2753⟩⟩,⟨⟨(R Z328 u79 79),(R Z4274 u106 106),(R Z328 u79 79),(R Z328 u79 79)⟩,⟨(R u57 Z1242 57),(R (R (R Z5669 u38 38) u106 106) u124 124),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2196,(R (R Z6600 u31 31) u64 64),Z2196,Z2196⟩,⟨(R u121 Z2932 121),(R Z7726 u64 64),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u4 Z566 4),(R Z4576 u106 106),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1409,(R Z5804 u124 124),Z1409,Z1409⟩,⟨(R u78 Z2383 78),Z6934,(R u78 Z2383 78),(R u78 Z2383 78)⟩,(R Z3232 u64 64)⟩,⟨⟨(R u32 (R u15 Z766 15) 32),(R Z4726 u124 124),(R u32 (R u15 Z766 15) 32),(R u32 (R u15 Z766 15) 32)⟩,⟨Z1736,Z6050,Z1736,Z1736⟩,⟨Z2602,Z7191,Z2602,Z2602⟩,Z3543⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3854,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u86 Z1113 86),(R Z5405 u124 124),(R u86 Z1113 86),(R u86 Z1113 86)⟩,⟨(R u103 Z2028 103),Z6394,(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨(R u53 Z2808 53),Z7502,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u68 Z371 68),(R Z4376 u38 38),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1296,(R Z5693 u38 38),Z1296,Z1296⟩,⟨Z2226,Z6662,Z2226,Z2226⟩,⟨(R u57 Z2950 57),(R Z7767 u64 64),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u15 Z615 15),(R Z4612 u124 124),(R u15 Z615 15),(R u15 Z615 15)⟩,⟨Z1496,Z5831,Z1496,Z1496⟩,⟨(R u112 Z2433 112),Z6990,(R u112 Z2433 112),(R u112 Z2433 112)⟩,(R (R Z3312 u96 96) u124 124)⟩,⟨⟨(R Z889 u22 22),(R Z5253 u38 38),(R Z889 u22 22),(R Z889 u22 22)⟩,⟨(R u103 Z1802 103),Z6114,(R u103 Z1802 103),(R u103 Z1802 103)⟩,⟨Z2661,Z7254,Z2661,Z2661⟩,Z3596⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3690,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z956,Z5290,Z956,Z956⟩,⟨(R u68 Z1857 68),(R Z6198 u31 31),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R Z2716 u124 124),(R Z7334 u31 31),(R Z2716 u124 124),(R Z2716 u124 124)⟩⟩,⟨⟨(R u68 Z174 68),Z3884,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1156,(R Z5547 u106 106),Z1156,Z1156⟩,⟨(R u57 Z2086 57),Z6486,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R Z2884 u64 64),Z7645,(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4477 u38 38),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1336,(R Z5759 u106 106),Z1336,Z1336⟩,⟨(R Z2267 u48 48),(R Z6792 u64 64),(R Z2267 u48 48),(R Z2267 u48 48)⟩,⟨(R u121 Z3039 121),Z7843,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u78 Z692 78),Z4680,(R u78 Z692 78),(R u78 Z692 78)⟩,⟨(R u91 Z1590 91),(R Z5867 u124 124),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u112 Z2495 112),Z7107,(R u112 Z2495 112),(R u112 Z2495 112)⟩,Z3378⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3739,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u68 Z1002 68),Z5332,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u117 (R u103 Z1913 103) 117),Z6262,(R u117 (R u103 Z1913 103) 117),(R u117 (R u103 Z1913 103) 117)⟩,⟨(R u117 Z2739 117),(R Z7391 u64 64),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R (R (R Z253 u14 14) u22 22) u38 38),Z4236,(R (R (R Z253 u14 14) u22 22) u38 38),(R (R (R Z253 u14 14) u22 22) u38 38)⟩,⟨(R u32 Z1191 32),Z5576,(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z2147,Z6554,Z2147,Z2147⟩,⟨Z2911,(R Z7684 u64 64),Z2911,Z2911⟩⟩,⟨⟨(R u91 Z535 91),(R Z4508 u38 38),(R u91 Z535 91),(R u91 Z535 91)⟩,⟨(R u91 Z1385 91),(R (R Z5783 u106 106) u124 124),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2344,Z6911,Z2344,Z2344⟩,Z3158⟩,⟨⟨(R u15 Z710 15),Z4706,(R u15 Z710 15),(R u15 Z710 15)⟩,⟨(R u65 Z1689 65),Z6002,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z7166 u64 64),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3491⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3806,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u117 (R u86 Z1056 86) 117),(R Z5380 u106 106),(R u117 (R u86 Z1056 86) 117),(R u117 (R u86 Z1056 86) 117)⟩,⟨(R u103 Z2010 103),Z6334,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u117 Z2780 117),(R Z7456 u31 31),(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u4 Z340 4),Z4290,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R Z1256 u27 27),(R Z5674 u38 38),(R Z1256 u27 27),(R Z1256 u27 27)⟩,⟨Z2212,Z6614,Z2212,Z2212⟩,⟨(R u121 Z2937 121),(R Z7731 u64 64),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4583 u106 106),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u91 Z1422 91),Z5810,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u112 (R u78 Z2390 78) 112),Z6940,(R u112 (R u78 Z2390 78) 112),(R u112 (R u78 Z2390 78) 112)⟩,(R Z3237 u31 31)⟩,⟨⟨(R u1 Z814 1),(R Z5198 u106 106),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1761,(R Z6066 u31 31),Z1761,Z1761⟩,⟨Z2610,Z7198,Z2610,Z2610⟩,Z3559⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3861,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u86 Z1118 86),Z5411,(R u86 Z1118 86),(R u86 Z1118 86)⟩,⟨(R (R (R Z2052 u38 38) u39 39) u48 48),Z6410,(R (R (R Z2052 u38 38) u39 39) u48 48),(R (R (R Z2052 u38 38) u39 39) u48 48)⟩,⟨(R u53 Z2821 53),(R (R Z7538 u31 31) u64 64),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u68 Z378 68),Z4390,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1305,(R Z5697 u38 38),Z1305,Z1305⟩,⟨Z2233,Z6678,Z2233,Z2233⟩,⟨(R u57 Z2954 57),(R Z7791 u31 31),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u78 Z634 78),Z4626,(R u78 Z634 78),(R u78 Z634 78)⟩,⟨Z1500,(R Z5835 u124 124),Z1500,Z1500⟩,⟨(R u103 Z2441 103),(R Z7006 u31 31),(R u103 Z2441 103),(R u103 Z2441 103)⟩,Z3323⟩,⟨⟨(R u86 Z897 86),(R Z5257 u38 38),(R u86 Z897 86),(R u86 Z897 86)⟩,⟨Z1815,Z6130,Z1815,Z1815⟩,⟨Z2667,(R Z7271 u64 64),Z2667,Z2667⟩,Z3614⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3708,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z970,(R Z5300 u124 124),Z970,Z970⟩,⟨(R u68 Z1863 68),Z6214,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2722 53),(R Z7342 u64 64),(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u1 Z186 1),Z4190,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1162,Z5553,Z1162,Z1162⟩,⟨(R u57 Z2100 57),(R Z6498 u31 31),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z2897,Z7649,Z2897,Z2897⟩⟩,⟨⟨(R Z462 u14 14),(R Z4482 u38 38),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1340,(R (R Z5765 u106 106) u124 124),Z1340,Z1340⟩,⟨(R (R Z2292 u106 106) u124 124),(R Z6847 u64 64),(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,⟨(R Z3073 u64 64),(R Z7852 u64 64),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u78 Z696 78),Z4686,(R u78 Z696 78),(R u78 Z696 78)⟩,⟨(R (R Z1603 u79 79) u96 96),Z5871,(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,⟨(R u112 Z2499 112),Z7120,(R u112 Z2499 112),(R u112 Z2499 112)⟩,Z3415⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3754,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u68 Z1010 68),(R (R Z5353 u38 38) u106 106),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1962,Z6286,Z1962,Z1962⟩,⟨(R u117 Z2744 117),(R Z7397 u64 64),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u86 (R u78 Z268 78) 86),(R Z4244 u124 124),(R u86 (R u78 Z268 78) 86),(R u86 (R u78 Z268 78) 86)⟩,⟨(R u86 Z1211 86),(R Z5584 u124 124),(R u86 Z1211 86),(R u86 Z1211 86)⟩,⟨Z2155,(R Z6568 u64 64),Z2155,Z2155⟩,⟨(R u57 Z2920 57),Z7695,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u4 Z551 4),(R Z4512 u38 38),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u91 Z1389 91),(R (R Z5787 u106 106) u124 124),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2348,(R Z6916 u64 64),Z2348,Z2348⟩,(R Z3182 u64 64)⟩,⟨⟨(R u15 Z718 15),(R Z4712 u124 124),(R u15 Z718 15),(R u15 Z718 15)⟩,⟨(R u65 Z1700 65),Z6018,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2581,Z7173,Z2581,Z2581⟩,Z3498⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3828,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u117 Z1064 117),Z5388,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u103 Z2016 103),Z6350,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u117 Z2784 117),(R Z7473 u64 64),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4302 u124 124),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u121 Z1271 121),(R Z5678 u38 38),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2217,Z6630,Z2217,Z2217⟩,⟨(R u121 Z2942 121),(R Z7738 u31 31),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u68 Z589 68),(R Z4588 u106 106),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1453,Z5816,Z1453,Z1453⟩,⟨(R u15 Z2414 15),(R Z6945 u64 64),(R u15 Z2414 15),(R u15 Z2414 15)⟩,Z3247⟩,⟨⟨(R u65 Z840 65),(R Z5223 u38 38),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1765,Z6082,Z1765,Z1765⟩,⟨Z2634,Z7227,Z2634,Z2634⟩,Z3568⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3868,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u86 Z1123 86),Z5417,(R u86 Z1123 86),(R u86 Z1123 86)⟩,⟨(R u112 (R u103 Z2058 103) 112),Z6434,(R u112 (R u103 Z2058 103) 112),(R u112 (R u103 Z2058 103) 112)⟩,⟨(R u117 Z2836 117),(R Z7596 u64 64),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u1 Z392 1),Z4406,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1316,(R Z5701 u38 38),Z1316,Z1316⟩,⟨Z2238,Z6694,Z2238,Z2238⟩,⟨(R u121 Z2979 121),(R Z7807 u64 64),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u78 Z680 78),Z4634,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R u32 Z1513 32),Z5855,(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨(R u112 Z2483 112),(R Z7026 u64 64),(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3339⟩,⟨⟨(R u86 Z908 86),(R Z5272 u106 106),(R u86 Z908 86),(R u86 Z908 86)⟩,⟨(R u4 Z1827 4),Z6146,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2675,(R Z7289 u64 64),Z2675,Z2675⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3725,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u4 Z980 4),(R Z5304 u124 124),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u53 Z1888 53),Z6234,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u53 Z2726 53),(R Z7361 u64 64),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u65 Z212 65),(R Z4208 u38 38),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1169,Z5560,Z1169,Z1169⟩,⟨(R u121 Z2125 121),Z6518,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z2903,(R Z7656 u31 31),Z2903,Z2903⟩⟩,⟨⟨(R u78 Z472 78),(R Z4496 u38 38),(R u78 Z472 78),(R u78 Z472 78)⟩,⟨(R u91 Z1373 91),(R Z5775 u106 106),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨Z2316,(R Z6882 u64 64),Z2316,Z2316⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨(R u78 Z700 78),Z4690,(R u78 Z700 78),(R u78 Z700 78)⟩,⟨(R u32 Z1623 32),Z5962,(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨(R u112 Z2503 112),(R Z7127 u64 64),(R u112 Z2503 112),(R u112 Z2503 112)⟩,Z3422⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3778,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u68 Z1016 68),(R Z5358 u38 38),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1972,Z6302,Z1972,Z1972⟩,⟨(R u117 Z2749 117),Z7430,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u15 Z289 15),Z4258,(R u15 Z289 15),(R u15 Z289 15)⟩,⟨(R u86 Z1221 86),(R (R Z5664 u38 38) u106 106),(R u86 Z1221 86),(R u86 Z1221 86)⟩,⟨Z2161,(R Z6582 u31 31),Z2161,Z2161⟩,⟨(R u57 Z2928 57),Z7708,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4560 u106 106),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u91 Z1393 91),(R Z5793 u124 124),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R (R (R Z2374 u14 14) u38 38) u48 48),Z6925,(R (R (R Z2374 u14 14) u38 38) u48 48),(R (R (R Z2374 u14 14) u38 38) u48 48)⟩,Z3207⟩,⟨⟨(R (R u15 Z730 15) u31 31),Z4719,(R (R u15 Z730 15) u31 31),(R (R u15 Z730 15) u31 31)⟩,⟨Z1720,Z6034,Z1720,Z1720⟩,⟨Z2598,Z7182,Z2598,Z2598⟩,Z3506⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3833,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨(R u86 Z1103 86),Z5395,(R u86 Z1103 86),(R u86 Z1103 86)⟩,⟨(R u103 Z2024 103),Z6370,(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R u117 (R u86 Z2788 86) 117),(R Z7485 u64 64),(R u117 (R u86 Z2788 86) 117),(R u117 (R u86 Z2788 86) 117)⟩⟩,⟨⟨(R u68 Z361 68),Z4312,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u121 Z1279 121),(R Z5683 u38 38),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2222,Z6646,Z2222,Z2222⟩,⟨Z2946,(R Z7758 u64 64),Z2946,Z2946⟩⟩,⟨⟨Z599,Z4604,Z599,Z599⟩,⟨Z1472,Z5827,Z1472,Z1472⟩,⟨(R u112 Z2428 112),Z6979,(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3292⟩,⟨⟨Z864,(R (R Z5248 u38 38) u106 106),Z864,Z864⟩,⟨Z1789,(R Z6100 u64 64),Z1789,Z1789⟩,⟨Z2647,(R Z7237 u64 64),Z2647,Z2647⟩,Z3591⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3876,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u86 Z1127 86),(R Z5526 u38 38),(R u86 Z1127 86),(R u86 Z1127 86)⟩,⟨(R u112 (R u103 Z2065 103) 112),Z6454,(R u112 (R u103 Z2065 103) 112),(R u112 (R u103 Z2065 103) 112)⟩,⟨(R u117 (R u103 Z2846 103) 117),(R Z7631 u64 64),(R u117 (R u103 Z2846 103) 117),(R u117 (R u103 Z2846 103) 117)⟩⟩,⟨⟨(R u65 Z415 65),Z4415,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1327,(R (R Z5705 u38 38) u124 124),Z1327,Z1327⟩,⟨Z2242,Z6716,Z2242,Z2242⟩,⟨(R u57 Z3000 57),(R Z7816 u64 64),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u78 Z684 78),Z4642,(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z1533,Z5859,Z1533,Z1533⟩,⟨(R u112 Z2487 112),(R Z7033 u64 64),(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3353⟩,⟨⟨(R Z938 u27 27),Z5277,(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u4 Z1834 4),Z6162,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2684,Z7300,Z2684,Z2684⟩,Z3637⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32759 ok32759)
