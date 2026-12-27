import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1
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
private def s19162 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1035923580129165358) (lf 155653) (lf 155653)) (node (lf 105015105872015) (lf 6789122473134578204686) (lf 105015105872015) (lf 105015105872015)) (lf 14564335777) (lf 3211569)) (node (node (lf 13624270987) (lf 1080963974449463350) (lf 13624270987) (lf 13624270987)) (node (lf 1414197357163397146) (lf 1153018271696814102) (lf 1414197357163397146) (lf 1414197357163397146)) (lf 1007725) (lf 3359083)) (node (node (lf 12416393365) (lf 126452159676518) (lf 12416393365) (lf 12416393365)) (node (lf 12249124504285399777292) (lf 936853186835775520) (lf 12249124504285399777292) (lf 12249124504285399777292)) (lf 132506789224625) (lf 8926462004)) (node (node (lf 56628540203047) (lf 138003474792540) (lf 56628540203047) (lf 56628540203047)) (node (lf 8191327264458147414166) (lf 999913479236993104) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 13872496543863466164280) (lf 125352379449351))) (node (node (node (lf 1597575) (lf 119852807700532) (lf 1597575) (lf 1597575)) (node (lf 3691421747) (lf 999903580411117582) (lf 3691421747) (lf 3691421747)) (lf 1876069) (lf 3440955)) (node (node (lf 5435957261) (lf 1144034160575987770) (lf 5435957261) (lf 5435957261)) (node (lf 14161584323) (lf 1153030366324899862) (lf 14161584323) (lf 14161584323)) (lf 1958115) (lf 3473785)) (node (node (lf 14832328853) (lf 140752723214348) (lf 14832328853) (lf 14832328853)) (node (lf 1712209) (lf 1153022670682914852) (lf 1712209) (lf 1712209)) (lf 111830139851395718072385586) (lf 100063611633669)) (node (node (lf 3825541159) (lf 1130524466708447312) (lf 3825541159) (lf 3825541159)) (node (lf 104576584825608357357961242) (lf 8191345275000580702288) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 14093884496544902529118) (lf 1144046255673950320))) (node (node (node (lf 122887) (lf 131949449314356) (lf 122887) (lf 122887)) (node (lf 11437512781245968695334) (lf 1153018271562596372) (lf 11437512781245968695334) (lf 11437512781245968695334)) (lf 108203214782563847118798918) (lf 3490125)) (node (node (lf 10403094675) (lf 9371927891819419615318) (lf 10403094675) (lf 10403094675)) (node (lf 8486466154191170060422) (lf 1153009475872096282) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 1974509) (lf 3506559)) (node (node (lf 6375612443) (lf 1022435872735952918) (lf 6375612443) (lf 6375612443)) (node (lf 14698569875) (lf 972881984928546864) (lf 14698569875) (lf 14698569875)) (lf 8389599349) (lf 139646432919559)) (node (node (lf 15637815465) (lf 7231799293808627335180) (lf 15637815465) (lf 15637815465)) (lf 69825364451415) (lf 3547567) (lf 95665565106222))) (node (node (node (lf 1187973) (lf 963870383869182006) (lf 1187973) (lf 1187973)) (node (lf 3825655861) (lf 855768601662275606) (lf 3825655861) (lf 3825655861)) (lf 66527500738633) (lf 3473755)) (node (node (lf 7896026202252887867526) (lf 1035947769116541018) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 14564335817) (lf 8191345245313766752282) (lf 14564335817) (lf 14564335817)) (lf 17114718383) (lf 95666438078510)) (node (node (lf 2885984291) (lf 1022424878693253158) (lf 2885984291) (lf 2885984291)) (node (lf 52232775721031) (lf 999903583229689912) (lf 52232775721031) (lf 52232775721031)) (lf 8523800663) (lf 1035947769988956250)) (node (node (lf 1941669) (lf 1153042460281896972) (lf 1941669) (lf 1941669)) (lf 14967087313) (lf 3277077) (lf 8043744282121173909550)))) (node (node (node (node (lf 286727) (lf 1144009971320422446) (lf 286727) (lf 286727)) (node (lf 7583703087) (lf 1153009475066789902) (lf 7583703087) (lf 7583703087)) (lf 999920078052524192) (lf 3391797)) (node (node (lf 1155085) (lf 1144014369366966326) (lf 1155085) (lf 1155085)) (node (lf 12819284142) (lf 1153022669743390742) (lf 12819284142) (lf 12819284142)) (lf 909387) (lf 3441009)) (node (node (lf 14564139161) (lf 1144046255204171888) (lf 14564139161) (lf 14564139161)) (node (lf 14966988999) (lf 7674728328156437577760) (lf 14966988999) (lf 14966988999)) (lf 8892402629997261095088) (lf 9060712500)) (node (node (lf 100616656707747) (lf 1022431477776384068) (lf 100616656707747) (lf 100616656707747)) (node (lf 9076798001593970114710) (lf 999920076306759772) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 1040507) (lf 1144039658604183652))) (node (node (node (lf 1335443) (lf 8321974324) (lf 1335443) (lf 1335443)) (node (lf 12282388643) (lf 1153030365788028942) (lf 12282388643) (lf 12282388643)) (lf 107598678076773038304280612) (lf 3350935)) (node (node (lf 9731956877) (lf 1144040757645852730) (lf 9731956877) (lf 9731956877)) (node (lf 598085) (lf 8117540252421261557782) (lf 598085) (lf 598085)) (lf 1859787) (lf 3375485)) (node (node (lf 10805747853) (lf 140752723230734) (lf 10805747853) (lf 10805747853)) (node (lf 1974481) (lf 1153018272770555942) (lf 1974481) (lf 1974481)) (lf 2007219) (lf 1144014369836744758)) (node (node (lf 7046766629) (lf 1130524467245318232) (lf 7046766629) (lf 7046766629)) (node (lf 122610245066907) (lf 1153042465382170712) (lf 122610245066907) (lf 122610245066907)) (lf 141304358953151) (lf 9060712568))) (node (node (node (lf 1171591) (lf 139646433427508) (lf 1171591) (lf 1171591)) (node (lf 105015777091735) (lf 8117396136133673811988) (lf 105015777091735) (lf 105015777091735)) (lf 135805189808295) (lf 3375445)) (node (node (lf 7748434236364146507923) (lf 8855473100950141190230) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 5973286983) (lf 855785094605373466) (lf 5973286983) (lf 5973286983)) (lf 7584210991) (lf 819750798753185838)) (node (node (lf 1812127759) (lf 792718203456716826) (lf 1812127759) (lf 1812127759)) (node (lf 5570600981) (lf 1153029268558086192) (lf 5570600981) (lf 5570600981)) (lf 8389566565) (lf 1026938371710943318)) (node (node (lf 3959775267) (lf 7674566187574735667212) (lf 3959775267) (lf 3959775267)) (lf 1576329145188302934) (lf 3227913) (lf 7896026214343152943150))) (node (node (node (lf 1253521) (lf 8855419040162426601526) (lf 1253521) (lf 1253521)) (node (lf 8120639529) (lf 8559982887014198624278) (lf 8120639529) (lf 8120639529)) (lf 132506789404873) (lf 3318163)) (node (node (lf 1677910037) (lf 1080983765658763354) (lf 1677910037) (lf 1677910037)) (node (lf 745547) (lf 1153049058291286042) (lf 745547) (lf 745547)) (lf 62129856716849) (lf 100059182432261)) (node (node (lf 12013838499) (lf 990888681689284656) (lf 12013838499) (lf 12013838499)) (node (lf 103367511432038939215151174) (lf 1153029269094957112) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 7986667575) (lf 119855693889626)) (node (node (lf 26941189349415) (lf 6789077437138304417806) (lf 26941189349415) (lf 26941189349415)) (lf 17248805081) (lf 3277079) (lf 8412697177994545545262)))) (node (node (node (node (lf 548883) (lf 981884780365135924) (lf 548883) (lf 548883)) (node (lf 11879702697) (lf 8117360104038119899150) (lf 11879702697) (lf 11879702697)) (lf 1153042465383121056) (lf 3408183)) (node (node (lf 783705509597364358) (lf 117655797940282) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 139650796011694) (lf 990896381693231126) (lf 139650796011694) (lf 139650796011694)) (lf 1007659) (lf 3391859)) (node (node (lf 14698111115) (lf 1022401787203895308) (lf 14698111115) (lf 14698111115)) (node (lf 14966907023) (lf 1153035864554209312) (lf 14966907023) (lf 14966907023)) (lf 974965) (lf 100064484081718)) (node (node (lf 127005875298467) (lf 1044959921273897028) (lf 127005875298467) (lf 127005875298467)) (node (lf 8120901705) (lf 8560181070686570725444) (lf 8120901705) (lf 8120901705)) (lf 2056411) (lf 126452763656294))) (node (node (node (lf 106501) (lf 1035947767908483124) (lf 106501) (lf 106501)) (node (lf 31339638464533) (lf 1153042460416114702) (lf 31339638464533) (lf 31339638464533)) (lf 128108474179749) (lf 3473729)) (node (node (lf 14026940557) (lf 8322482234) (lf 14026940557) (lf 14026940557)) (node (lf 1026930679425286276) (lf 8560289131788860375062) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 1941613) (lf 3473789)) (node (node (lf 14832377997) (lf 1022424877485293588) (lf 14832377997) (lf 14832377997)) (node (lf 1728595) (lf 1153042462026727462) (lf 1728595) (lf 1728595)) (lf 2023603) (lf 131950455947322)) (node (node (lf 11342766245) (lf 1022439175968505948) (lf 11342766245) (lf 11342766245)) (lf 9224371956382669815962) (lf 9445881521099734106302) (lf 139646433460229))) (node (node (node (lf 598033) (lf 1026920777309962294) (lf 598033) (lf 598033)) (node (lf 105015642742935) (lf 1153029266679037972) (lf 105015642742935) (lf 105015642742935)) (lf 9076870067985174806694) (lf 3359063)) (node (node (lf 83572884127876) (lf 1080981566635507798) (lf 83572884127876) (lf 83572884127876)) (node (lf 5973352521) (lf 882809990904578074) (lf 5973352521) (lf 5973352521)) (lf 16175194343) (lf 963865986829303854)) (node (node (lf 1288081172622131214) (lf 1022438072027676698) (lf 1288081172622131214) (lf 1288081172622131214)) (node (lf 6241689621) (lf 1153040263674527792) (lf 6241689621) (lf 6241689621)) (lf 7852564533) (lf 1035945571099918422)) (node (node (lf 1400995) (lf 855785093665849356) (lf 1400995) (lf 1400995)) (lf 1827031) (lf 3178765) (lf 963865983540740142))) (node (node (node (lf 1646745) (lf 8486529194683838267446) (lf 1646745) (lf 1646745)) (node (lf 12416630952) (lf 855771900197208086) (lf 12416630952) (lf 12416630952)) (lf 1080992019110461640) (lf 3424613)) (node (node (lf 3825410069) (lf 1144034160576266330) (lf 3825410069) (lf 3825410069)) (node (lf 14698504387) (lf 855780696961450016) (lf 14698504387) (lf 14698504387)) (lf 13577312605488510795824) (lf 8925954100)) (node (node (lf 55528894308389) (lf 104465953480760) (lf 55528894308389) (lf 55528894308389)) (node (lf 122610110881991) (lf 8191345261806441168952) (lf 122610110881991) (lf 122610110881991)) (lf 16577781975) (lf 1144034160575987717)) (node (node (lf 11142328842871013457934) (lf 1153003977508569102) (lf 11142328842871013457934) (lf 11142328842871013457934)) (lf 17248805025) (lf 3227941) (lf 981880384600621102)))) (node (node (node (node (lf 1597573) (lf 100063611633716) (lf 1597573) (lf 1597573)) (node (lf 16174686377) (lf 8117396132835138928654) (lf 16174686377) (lf 16174686377)) (lf 1876195) (lf 3178809)) (node (node (lf 3288473615) (lf 1035947767908483130) (lf 3288473615) (lf 3288473615)) (node (lf 21475229728) (lf 7969876227838769135638) (lf 21475229728) (lf 21475229728)) (lf 1941731) (lf 3375481)) (node (node (lf 1319067) (lf 1022418279878557708) (lf 1319067) (lf 1319067)) (node (lf 1071971074081079438) (lf 1153043561135718432) (lf 1071971074081079438) (lf 1071971074081079438)) (lf 974931) (lf 981884780365135879)) (node (node (lf 8486322021408760414342) (lf 1022439174492110918) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 14564384921) (lf 8191345268403510935620) (lf 14564384921) (lf 14564384921)) (lf 1711436586065690716) (lf 1144040758115811430))) (node (node (node (lf 1155205) (lf 1144034160575987764) (lf 1155205) (lf 1155205)) (node (lf 1499191) (lf 7969669061156398088212) (lf 1499191) (lf 1499191)) (lf 8707908163813707907236) (lf 3342663)) (node (node (lf 1543675923) (lf 8486484176279750525014) (lf 1543675923) (lf 1543675923)) (node (lf 12027664485213765386246) (lf 6789122479731647971354) (lf 12027664485213765386246) (lf 12027664485213765386246)) (lf 8389501029) (lf 3383707)) (node (node (lf 1810573) (lf 140752723279892) (lf 1810573) (lf 1810573)) (node (lf 14698602707) (lf 8117396151526836600880) (lf 14698602707) (lf 14698602707)) (lf 1859763) (lf 8926494778)) (node (node (lf 11879653541) (lf 1044959923018727518) (lf 11879653541) (lf 11879653541)) (lf 8389369947) (lf 17249067249) (lf 95661404356654))) (node (node (node (lf 1187975) (lf 100063880101942) (lf 1187975) (lf 1187975)) (node (lf 9076653869361651925142) (lf 1153042460818767892) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 66528037642343) (lf 3277145)) (node (node (lf 118209782161559) (lf 1144031961553010774) (lf 118209782161559) (lf 118209782161559)) (node (lf 14564270279) (lf 140750240301082) (lf 14564270279) (lf 14564270279)) (lf 17114718439) (lf 1035923580733145134)) (node (node (lf 1319065) (lf 1022431475360464928) (lf 1319065) (lf 1319065)) (node (lf 12544308438262711091220) (lf 1153049059767681072) (lf 12544308438262711091220) (lf 12544308438262711091220)) (lf 8121147495) (lf 117656804884566)) (node (node (lf 11879620749) (lf 1153029266142167052) (lf 11879620749) (lf 11879620749)) (lf 140202699612375) (lf 3293453) (lf 1080959575597203502))) (node (node (node (lf 2885787659) (lf 9371972910223507357750) (lf 2885787659) (lf 2885787659)) (node (lf 12416516248) (lf 6789194535126662774806) (lf 12416516248) (lf 12416516248)) (lf 1080992019110232232) (lf 3359079)) (node (node (lf 10268893333) (lf 125352648048740) (lf 10268893333) (lf 10268893333)) (node (lf 5436383245) (lf 855785095008026656) (lf 5436383245) (lf 5436383245)) (lf 141303419347177) (lf 126452763508788)) (node (node (lf 11342749859) (lf 1130524465097834552) (lf 11342749859) (lf 11342749859)) (node (lf 122609976533143) (lf 1153049060304551992) (lf 122609976533143) (lf 122609976533143)) (lf 66528440164409) (lf 1035953267681312868)) (node (node (lf 97318524477583) (lf 8117261024846317568014) (lf 97318524477583) (lf 97318524477583)) (lf 17248788689) (lf 3211559) (lf 1026916380605972526))))) (node (node (node (node (node (lf 548869) (lf 1080959576134516782) (lf 548869) (lf 548869)) (node (lf 8781505959783715651750) (lf 855771899660337166) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 17248755873) (lf 3244337)) (node (node (lf 11476885643) (lf 9372026953419035902006) (lf 11476885643) (lf 11476885643)) (node (lf 11585104749883086422042) (lf 855785094336938006) (lf 11585104749883086422042) (lf 11585104749883086422042)) (lf 893003) (lf 3457387)) (node (node (lf 14563877013) (lf 1144040757646032998) (lf 14563877013) (lf 14563877013)) (node (lf 12249124504285802430476) (lf 990896382364319776) (lf 12249124504285802430476) (lf 12249124504285802430476)) (lf 141303419117745) (lf 8053489671)) (node (node (lf 88858040197222780681601030) (lf 124809469476958) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 9076798002144061571222) (lf 140751448555600) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 13872496543863466033208) (lf 125353386246244))) (node (node (node (lf 1204363) (lf 126450682773556) (lf 1204363) (lf 1204363)) (node (lf 3959857203) (lf 140750240202766) (lf 3959857203) (lf 3959857203)) (lf 59930430971941) (lf 3473723)) (node (node (lf 3288604689) (lf 125352647884858) (lf 3288604689) (lf 3288604689)) (node (lf 13624729795) (lf 8117504223624242528278) (lf 13624729795) (lf 13624729795)) (lf 2056431) (lf 3539321)) (node (node (lf 1269901) (lf 1022424877082640398) (lf 1269901) (lf 1269901)) (node (lf 7583965257) (lf 8117504231320823922724) (lf 7583965257) (lf 7583965257)) (lf 2023669) (lf 100064484589622)) (node (node (lf 7046766631) (lf 1044959922079203408) (lf 7046766631) (lf 7046766631)) (node (lf 104576584825608357357895706) (lf 8560280156475442823248) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 1720444884832141422) (lf 1144046255808168048))) (node (node (node (lf 188423) (lf 131949717749812) (lf 188423) (lf 188423)) (node (lf 11437512781245968695318) (lf 855785094202720276) (lf 11437512781245968695318) (lf 11437512781245968695318)) (lf 108203214782563847118798886) (lf 3211601)) (node (node (lf 10403111059) (lf 8855464093750886432854) (lf 10403111059) (lf 10403111059)) (node (lf 1646665) (lf 6789194537325686030362) (lf 1646665) (lf 1646665)) (lf 1941733) (lf 3539327)) (node (node (lf 2214780943) (lf 1022438071759241238) (lf 2214780943) (lf 2214780943)) (node (lf 6241853523) (lf 990896383438061616) (lf 6241853523) (lf 6241853523)) (lf 8121131109) (lf 139647037456442)) (node (node (lf 15637881001) (lf 7674521151578461880332) (lf 15637881001) (lf 15637881001)) (lf 6376087639) (lf 3383707) (lf 95665833541678))) (node (node (node (lf 1253509) (lf 963870384137617462) (lf 1253509) (lf 1253509)) (node (lf 66524279136309) (lf 7674539171474529533974) (lf 66524279136309) (lf 66524279136309)) (lf 66528037642313) (lf 3490139)) (node (node (lf 963870386017198214) (lf 1035947769384976474) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 15638077641) (lf 1153042461221421082) (lf 15638077641) (lf 15638077641)) (lf 1958063) (lf 95666438111278)) (node (node (lf 2886000675) (lf 1022438072832983078) (lf 2886000675) (lf 2886000675)) (node (lf 52232775720983) (lf 140750240546872) (lf 52232775720983) (lf 52232775720983)) (lf 8523800631) (lf 1035947770123173978)) (node (node (lf 1941645) (lf 1153002877996924942) (lf 1941645) (lf 1941645)) (lf 17248805085) (lf 3293461) (lf 8855401021365870575662)))) (node (node (node (node (lf 155659) (lf 1144009971320455214) (lf 155659) (lf 155659)) (node (lf 7583703081) (lf 1153011674090078222) (lf 7583703081) (lf 7583703081)) (lf 1153043565163249824) (lf 3424565)) (node (node (lf 1206973497100812292) (lf 981902372551442490) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 139650796011694) (lf 882809990636142614) (lf 139650796011694) (lf 139650796011694)) (lf 909355) (lf 3457393)) (node (node (lf 1269787) (lf 139646433460344) (lf 1269787) (lf 1269787)) (node (lf 14027382927) (lf 8117450185926272122912) (lf 14027382927) (lf 14027382927)) (lf 9445818464107209818288) (lf 139646432870405)) (node (node (lf 127005875314855) (lf 1022435875822960708) (lf 127005875314855) (lf 127005875314855)) (node (lf 1777753) (lf 140752253861980) (lf 1777753) (lf 1777753)) (lf 1007707) (lf 1144039658738401380))) (node (node (node (lf 1597587) (lf 139646432919604) (lf 1597587) (lf 1597587)) (node (lf 12282388627) (lf 1153035863346249742) (lf 12282388627) (lf 12282388627)) (lf 107598678076771388835266596) (lf 3375425)) (node (node (lf 10805715087) (lf 131949449314362) (lf 10805715087) (lf 10805715087)) (node (lf 6778593349) (lf 1153040261929697302) (lf 6778593349) (lf 6778593349)) (lf 1859755) (lf 3391869)) (node (node (lf 1319061) (lf 140754333843470) (lf 1319061) (lf 1319061)) (node (lf 1712273) (lf 1153022670817132582) (lf 1712273) (lf 1712273)) (lf 2056439) (lf 117656670355514)) (node (node (lf 3825606697) (lf 1022439175700070488) (lf 3825606697) (lf 3825606697)) (node (lf 9224371956933029675210) (lf 1153043564893814872) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 141304358887615) (lf 139646433427461))) (node (node (node (lf 1237127) (lf 139646433460276) (lf 1237127) (lf 1237127)) (node (lf 135802505339063) (lf 1153022669609173012) (lf 135802505339063) (lf 135802505339063)) (lf 9076870068535266394310) (lf 3424597)) (node (node (lf 1220629) (lf 1035945570093285462) (lf 1220629) (lf 1220629)) (node (lf 7047028807) (lf 8117396139432208695322) (lf 7047028807) (lf 7047028807)) (lf 8523735143) (lf 95666437570606)) (node (node (lf 6375563287) (lf 124807321698330) (lf 6375563287) (lf 6375563287)) (node (lf 6241853509) (lf 1153030368069730352) (lf 6241853509) (lf 6241853509)) (lf 1024117) (lf 1026938369496236039)) (node (node (lf 3959775243) (lf 8117288045344570212364) (lf 3959775243) (lf 3959775243)) (lf 14967070935) (lf 3260681) (lf 8043600166933097791534))) (node (node (node (lf 1384593) (lf 981884782378696758) (lf 1384593) (lf 1384593)) (node (lf 8120639513) (lf 1153006177068728342) (lf 8120639513) (lf 8120639513)) (lf 132506789404841) (lf 3514795)) (node (node (lf 2214797335) (lf 9372026973210245202010) (lf 2214797335) (lf 2214797335)) (node (lf 1663171) (lf 8191093047033168429088) (lf 1663171) (lf 1663171)) (lf 62129454063665) (lf 100064484048948)) (node (node (lf 12013854883) (lf 999895880944042032) (lf 12013854883) (lf 12013854883)) (node (lf 103367511432038939215151126) (lf 8117504242315940200504) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 17114783975) (lf 119855828107354)) (node (node (lf 26941189316623) (lf 855766402102116366) (lf 26941189316623) (lf 26941189316623)) (lf 14967054497) (lf 3359007) (lf 8486484154289517969454)))) (node (node (node (node (lf 1138821) (lf 1026920777309929524) (lf 1138821) (lf 1138821)) (node (lf 16174686383) (lf 8191147080333092323342) (lf 16174686383) (lf 16174686383)) (lf 827491) (lf 3424567)) (node (node (lf 1187857) (lf 117656066375738) (lf 1187857) (lf 1187857)) (node (lf 3825606689) (lf 999903580947988502) (lf 3825606689) (lf 3825606689)) (lf 614443) (lf 3424627)) (node (node (lf 119857170497674) (lf 1022407284762116108) (lf 119857170497674) (lf 119857170497674)) (node (lf 16040845455) (lf 1153040262600785952) (lf 16040845455) (lf 16040845455)) (lf 958547) (lf 100064618299446)) (node (node (lf 127005875364007) (lf 140752723673156) (lf 127005875364007) (lf 127005875364007)) (node (lf 8120901657) (lf 8191291225207982391364) (lf 8120901657) (lf 8120901657)) (lf 14020088513050675347548) (lf 126452897874022))) (node (node (node (lf 172037) (lf 1080983764853276724) (lf 172037) (lf 172037)) (node (lf 11363716797751741530148) (lf 1153043559927758862) (lf 11363716797751741530148) (lf 11363716797751741530148)) (lf 134705543946405) (lf 3522881)) (node (node (lf 11879587985) (lf 139646433427514) (lf 11879587985) (lf 11879587985)) (node (lf 125357547602052) (lf 1153043560464629782) (lf 125357547602052) (lf 125357547602052)) (lf 7584194661) (lf 3506557)) (node (node (lf 1810593) (lf 1022435872601735188) (lf 1810593) (lf 1810593)) (node (lf 712787) (lf 1153049059096592422) (lf 712787) (lf 712787)) (lf 2056419) (lf 8053538821)) (node (node (lf 11879653543) (lf 1044959922884509788) (lf 11879653543) (lf 11879653543)) (lf 1810525) (lf 9445881521099733975230) (lf 139646903238780))) (node (node (node (lf 598041) (lf 1035927976698921014) (lf 598041) (lf 598041)) (node (lf 135801968320663) (lf 8117504222524730900500) (lf 135801968320663) (lf 135801968320663)) (lf 1908841) (lf 3408215)) (node (node (lf 1237015) (lf 9372026971011221946454) (lf 1237015) (lf 1237015)) (node (lf 7047094345) (lf 972881983452151834) (lf 7047094345) (lf 7047094345)) (lf 17114734831) (lf 981880382318559237)) (node (node (lf 1318945) (lf 828750299010629664) (lf 1318945) (lf 1318945)) (node (lf 12544308438262711205956) (lf 8191345257408394657840) (lf 12544308438262711205956) (lf 12544308438262711205956)) (lf 958517) (lf 1080981567373705302)) (node (node (lf 11745452195) (lf 999903580276899852) (lf 11745452195) (lf 11745452195)) (lf 17114587351) (lf 3195149) (lf 981880382318657582))) (node (node (node (lf 1646761) (lf 8855464076158700388406) (lf 1646761) (lf 1646761)) (node (lf 12416630936) (lf 8117288050842128351254) (lf 12416630936) (lf 12416630936)) (lf 1080992019110461608) (lf 3457381)) (node (node (lf 5972893717) (lf 1035953266674679908) (lf 5972893717) (lf 5972893717)) (node (lf 14698504331) (lf 8117360113933724549152) (lf 14698504331) (lf 14698504331)) (lf 141303419363561) (lf 117656670355508)) (node (node (lf 10773132748219717271556) (lf 1022424879901212728) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 122610110881943) (lf 8560280143281303289912) (lf 122610110881943) (lf 122610110881943)) (lf 16577781943) (lf 1144034161046044762)) (node (node (lf 11142328842871013425166) (lf 5903651735997144842254) (lf 11142328842871013425166) (lf 11142328842871013425166)) (lf 14832836817) (lf 3260709) (lf 9371927869829187059758)))) (node (node (node (node (lf 1138823) (lf 100063880069172) (lf 1138823) (lf 1138823)) (node (lf 16174686353) (lf 8191183109130111352846) (lf 16174686353) (lf 16174686353)) (lf 1892579) (lf 3277113)) (node (node (lf 5435957263) (lf 1080983764853276730) (lf 5435957263) (lf 5435957263)) (node (lf 175925618933792) (lf 8117450180428713984022) (lf 175925618933792) (lf 175925618933792)) (lf 2056429) (lf 3408249)) (node (node (lf 14832378011) (lf 1022424876948422668) (lf 14832378011) (lf 14832378011)) (node (lf 1071978771065159822) (lf 1153049058693939232) (lf 1071978771065159822) (lf 1071978771065159822)) (lf 974899) (lf 1035927978913873974)) (node (node (lf 1384489) (lf 1044959921408114758) (lf 1384489) (lf 1384489)) (node (lf 119311374549144) (lf 1153042464039993412) (lf 119311374549144) (lf 119311374549144)) (lf 14020088513050675347548) (lf 131950321827952))) (node (node (node (lf 1220741) (lf 125352379449396) (lf 1220741) (lf 1220741)) (node (lf 31339772796967) (lf 8191075026037589147668) (lf 31339772796967) (lf 31339772796967)) (lf 9003056068993060733092) (lf 3375437)) (node (node (lf 1812111379) (lf 8855419057754612645974) (lf 1812111379) (lf 1812111379)) (node (lf 15503794375) (lf 855771900465643546) (lf 15503794375) (lf 15503794375)) (lf 893029) (lf 3408255)) (node (node (lf 990879889287708812) (lf 792716004433461270) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 14430134467) (lf 8191183127821809025072) (lf 14430134467) (lf 14430134467)) (lf 1728691) (lf 9060712506)) (node (node (lf 12416524453) (lf 140753059471464) (lf 12416524453) (lf 12416524453)) (lf 1024093) (lf 17249059056) (lf 981880382318608430))) (node (node (node (lf 1253511) (lf 8043744286519220420662) (lf 1253511) (lf 1253511)) (node (lf 9076626847213796245654) (lf 5903651740395191353366) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 62129454243913) (lf 3359067)) (node (node (lf 118209782145171) (lf 1026940569861783642) (lf 118209782145171) (lf 118209782145171)) (node (lf 15638012103) (lf 8191291202118238208026) (lf 15638012103) (lf 15638012103)) (lf 1958119) (lf 1035923580867362862)) (node (node (lf 1319057) (lf 1022438072430329888) (lf 1319057) (lf 1319057)) (node (lf 1761367) (lf 936853188446388280) (lf 1761367) (lf 1761367)) (lf 8121147479) (lf 1144031962022789206)) (node (node (lf 1450125) (lf 8191291194421656813580) (lf 1450125) (lf 1450125)) (lf 17114587355) (lf 3326221) (lf 95665565155374))) (node (node (node (lf 9597722763) (lf 1035927977907241014) (lf 9597722763) (lf 9597722763)) (node (lf 32439015923739) (lf 855780696290361366) (lf 32439015923739) (lf 32439015923739)) (lf 1080992018976014504) (lf 3408231)) (node (node (lf 10805780631) (lf 1144039658134405220) (lf 10805780631) (lf 10805780631)) (node (lf 6241787917) (lf 8117396142730743578656) (lf 6241787917) (lf 6241787917)) (lf 141303419347121) (lf 126452897726516)) (node (node (lf 15369281699) (lf 140749837197368) (lf 15369281699) (lf 15369281699)) (node (lf 135804653068439) (lf 891820491110137924) (lf 135804653068439) (lf 135804653068439)) (lf 66528305946681) (lf 1080989263820882020)) (node (node (lf 105015240155279) (lf 8191048001141289992206) (lf 105015240155279) (lf 105015240155279)) (lf 14832771233) (lf 3309863) (lf 1026916380874407982))))) (node (node (node (node (node (lf 90119) (lf 1080959576402952238) (lf 90119) (lf 90119)) (node (lf 8781442908838841073806) (lf 8117288046444081840142) (lf 8781442908838841073806) (lf 8781442908838841073806)) (lf 17248690337) (lf 3309873)) (node (node (lf 13624369291) (lf 100063880609846) (lf 13624369291) (lf 13624369291)) (node (lf 11585104749883086422042) (lf 8117396137233185439766) (lf 11585104749883086422042) (lf 11585104749883086422042)) (lf 892971) (lf 3285391)) (node (node (lf 12416458905) (lf 131949717815408) (lf 12416458905) (lf 12416458905)) (node (lf 14966989003) (lf 999903581619077152) (lf 14966989003) (lf 14966989003)) (lf 9445818464107210014928) (lf 9060679732)) (node (node (lf 88859811084653856798556166) (lf 138003609010270) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 9076770979996205891734) (lf 999917877283504216) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 13872496542763149099064) (lf 125353252061284))) (node (node (node (lf 1335435) (lf 131948912001076) (lf 1335435) (lf 1335435)) (node (lf 3959873587) (lf 1153029266276384782) (lf 3959873587) (lf 3959873587)) (lf 57731139018789) (lf 3506491)) (node (node (lf 5436088337) (lf 126451891093562) (lf 5436088337) (lf 5436088337)) (node (lf 14161600707) (lf 8191291199919214952470) (lf 14161600707) (lf 14161600707)) (lf 1958091) (lf 3187075)) (node (node (lf 14832328845) (lf 1022438071222370318) (lf 14832328845) (lf 14832328845)) (node (lf 1513271052884049936) (lf 8560280132286187012132) (lf 1513271052884049936) (lf 1513271052884049936)) (lf 2007267) (lf 100064484622390)) (node (node (lf 3288670245) (lf 140752723771472) (lf 3288670245) (lf 3288670245)) (node (lf 104576584816600607743361050) (lf 1153042464845299792) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 1720444884832141406) (lf 8322482181))) (node (node (node (lf 319495) (lf 1144046255204073524) (lf 319495) (lf 319495)) (node (lf 11437512781245968597014) (lf 7231952420594004721684) (lf 11437512781245968597014) (lf 11437512781245968597014)) (lf 131407277777063) (lf 3244369)) (node (node (lf 12013723795) (lf 1026938370838528086) (lf 12013723795) (lf 12013723795)) (node (lf 4899528773) (lf 8191147086930162090010) (lf 4899528773) (lf 4899528773)) (lf 7584211047) (lf 95666437521454)) (node (node (lf 6375612439) (lf 1022439171270885398) (lf 6375612439) (lf 6375612439)) (node (lf 5973368853) (lf 999903582692818992) (lf 5973368853) (lf 5973368853)) (lf 991349) (lf 981902375437156438)) (node (node (lf 1400875) (lf 8117243009348296425484) (lf 1400875) (lf 1400875)) (lf 8523604059) (lf 3178761) (lf 1144009971319865390))) (node (node (node (lf 1384581) (lf 8412697182392592056374) (lf 1384581) (lf 1384581)) (node (lf 8120639543) (lf 8117261029244364079126) (lf 8120639543) (lf 8120639543)) (lf 66528037642281) (lf 3539291)) (node (node (lf 963870385950048390) (lf 9371981937213971415130) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 15638143177) (lf 8560289133987883630618) (lf 15638143177) (lf 15638143177)) (lf 1974385) (lf 95666572329006)) (node (node (lf 3422871587) (lf 828759095103651888) (lf 3422871587) (lf 3422871587)) (node (lf 48934106488855) (lf 7969876246530466807864) (lf 48934106488855) (lf 48934106488855)) (lf 7986798679) (lf 1080983766396960858)) (node (node (lf 1062946280492531852) (lf 5682272792713718054926) (lf 1062946280492531852) (lf 1062946280492531852)) (lf 14967087265) (lf 3162391) (lf 963865985822670894)))) (node (node (node (node (lf 286731) (lf 100059450884148) (lf 286731) (lf 286731)) (node (lf 7583703057) (lf 1153012773601722382) (lf 7583703057) (lf 7583703057)) (lf 1153043565163184288) (lf 3522869)) (node (node (lf 1171471) (lf 1035945568885194810) (lf 1171471) (lf 1171471)) (node (lf 17047216310) (lf 936853186164686870) (lf 17047216310) (lf 17047216310)) (lf 811083) (lf 3482023)) (node (node (lf 6107389979) (lf 124807724097604) (lf 6107389979) (lf 6107389979)) (node (lf 14966988943) (lf 1153030366995988512) (lf 14966988943) (lf 14966988943)) (lf 9445818464106941382832) (lf 139646903238708)) (node (node (lf 100617059360931) (lf 1022438074846249028) (lf 100617059360931) (lf 100617059360931)) (node (lf 8120901719) (lf 140752388079710) (lf 8120901719) (lf 8120901719)) (lf 1007675) (lf 1080990363332509798))) (node (node (node (lf 1597603) (lf 981902372551442484) (lf 1597603) (lf 1597603)) (node (lf 31339638579221) (lf 1153040261392826382) (lf 31339638579221) (lf 31339638579221)) (lf 130307766132901) (lf 3408193)) (node (node (lf 11879456911) (lf 131949717749818) (lf 11879456911) (lf 11879456911)) (node (lf 827461) (lf 8191345243114743496726) (lf 827461) (lf 827461)) (lf 1663147) (lf 3416479)) (node (node (lf 14832378005) (lf 1022413882368851988) (lf 14832378005) (lf 14832378005)) (node (lf 16174948553) (lf 999903582021730342) (lf 16174948553) (lf 16174948553)) (lf 2023651) (lf 119855693643834)) (node (node (lf 7046832169) (lf 1044959922616074328) (lf 7046832169) (lf 7046832169)) (node (lf 9224371956933029675162) (lf 1153043565162250332) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 141304358756543) (lf 139646903238776))) (node (node (node (lf 1368199) (lf 963870381587251254) (lf 1368199) (lf 1368199)) (node (lf 101717107859607) (lf 999903580813770772) (lf 101717107859607) (lf 101717107859607)) (lf 9076870068535266394278) (lf 3473749)) (node (node (lf 3556974613) (lf 9371981935014948159574) (lf 3556974613) (lf 3556974613)) (node (lf 5436416069) (lf 8191183115727181119514) (lf 5436416069) (lf 5436416069)) (lf 7449927727) (lf 95666571788334)) (node (node (lf 6375563279) (lf 138001461231642) (lf 6375563279) (lf 6375563279)) (node (lf 6241853461) (lf 1153035865627951152) (lf 6241853461) (lf 6241853461)) (lf 8389566517) (lf 1026938371845161046)) (node (node (lf 10994520702000933650442) (lf 6789194529629104635916) (lf 10994520702000933650442) (lf 10994520702000933650442)) (lf 1827035) (lf 3293449) (lf 8486322024702932336686))) (node (node (node (lf 1646737) (lf 981884782647132214) (lf 1646737) (lf 1646737)) (node (lf 94300641405253634983526424) (lf 6493974572352735019030) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (lf 132506789388489) (lf 3375461)) (node (node (lf 3825410071) (lf 119855089909850) (lf 3825410071) (lf 3825410071)) (node (lf 1794251) (lf 8191102054232423186464) (lf 1794251) (lf 1794251)) (lf 13577312605488510992464) (lf 100059182432263)) (node (node (lf 8338730055520019054755) (lf 140752723509296) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 103367511405016791359471638) (lf 8117540271112959230008) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 17114783959) (lf 119855693922394)) (node (node (lf 61026184060967) (lf 8117243010447808053262) (lf 61026184060967) (lf 61026184060967)) (lf 17248805073) (lf 3178789) (lf 8855419035764380090414)))) (node (node (node (node (lf 1204357) (lf 1035927976698888244) (lf 1204357) (lf 1204357)) (node (lf 132503030849705) (lf 1153018271159943182) (lf 132503030849705) (lf 132503030849705)) (lf 843875) (lf 3473719)) (node (node (lf 1140973581) (lf 1144031961552699450) (lf 1140973581) (lf 1140973581)) (node (lf 21475295280) (lf 140750240268310) (lf 21475295280) (lf 21475295280)) (lf 109412288176133264657432618) (lf 3539315)) (node (node (lf 10805797013) (lf 1022408384273760268) (lf 10805797013) (lf 10805797013)) (node (lf 1071978771065159878) (lf 8191345248612301635616) (lf 1071978771065159878) (lf 1071978771065159878)) (lf 958515) (lf 963870384741597238)) (node (node (lf 6715398561535624495238) (lf 1022435875957178438) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 12691900403601495359512) (lf 1153035866970128452) (lf 12691900403601495359512) (lf 12691900403601495359512)) (lf 1711436586065756268) (lf 126452159528965))) (node (node (node (lf 303109) (lf 119854821228596) (lf 303109) (lf 303109)) (node (lf 11363716797751741530132) (lf 1153049057485979662) (lf 11363716797751741530132) (lf 11363716797751741530132)) (lf 9003074085041039229124) (lf 3547567)) (node (node (lf 14027202705) (lf 139646433460282) (lf 14027202705) (lf 14027202705)) (node (lf 125357748953220) (lf 1153049058022850582) (lf 125357748953220) (lf 125357748953220)) (lf 8389533805) (lf 3539325)) (node (node (lf 1220749) (lf 1022438071625023508) (lf 1220749) (lf 1220749)) (node (lf 745555) (lf 855785096081768496) (lf 745555) (lf 745555)) (lf 2056371) (lf 8926462010)) (node (node (lf 12416524455) (lf 1130531064583618652) (lf 12416524455) (lf 12416524455)) (lf 761947) (lf 9445881521099197104318) (lf 139646433460231))) (node (node (node (lf 598057) (lf 1080963973643714614) (lf 598057) (lf 598057)) (node (lf 7010591510958326464662) (lf 1153040261795479572) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 62129454243941) (lf 3424599)) (node (node (lf 5838921751) (lf 117656066654294) (lf 5838921751) (lf 5838921751)) (node (lf 7047159881) (lf 990896381961666586) (lf 7047159881) (lf 7047159881)) (lf 1974511) (lf 981880382318559239)) (node (node (lf 270361) (lf 138001461280800) (lf 270361) (lf 270361)) (node (lf 12544308438262711205908) (lf 1153042462697816112) (lf 12544308438262711205908) (lf 12544308438262711205908)) (lf 2023543) (lf 117656670634070)) (node (node (lf 1400997) (lf 140750240186380) (lf 1400997) (lf 1400997)) (lf 2089183) (lf 3244301) (lf 1026916379263451182))) (node (node (node (lf 7379454317793767374980) (lf 1026920778652483638) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 101717040758936) (lf 8191075027137100775446) (lf 101717040758936) (lf 101717040758936)) (lf 8855486620552901755048) (lf 3506533)) (node (node (lf 3825475609) (lf 1035953266943115364) (lf 3825475609) (lf 3825475609)) (node (lf 5436432397) (lf 8191147090228696973344) (lf 5436432397) (lf 5436432397)) (lf 141303419363505) (lf 125353251864628)) (node (node (lf 10773348921001831055364) (lf 990893079735795768) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 119311441649815) (lf 1153042463234687032) (lf 119311441649815) (lf 119311441649815)) (lf 16577650871) (lf 1144034160575987719)) (node (node (lf 97318524510351) (lf 6493947546356924235790) (lf 97318524510351) (lf 97318524510351)) (lf 17248788697) (lf 3309861) (lf 8486529190285791756334)))) (node (node (node (node (lf 1204359) (lf 1144014369366392884) (lf 1204359) (lf 1204359)) (node (lf 1080961229026295952) (lf 1153022669206519822) (lf 1080961229026295952) (lf 1080961229026295952)) (lf 1859779) (lf 3359035)) (node (node (lf 2214731789) (lf 119854821228602) (lf 2214731789) (lf 2214731789)) (node (lf 13356277955) (lf 8560172038198548529174) (lf 13356277955) (lf 13356277955)) (lf 1941707) (lf 3424633)) (node (node (lf 10403094669) (lf 1022431474018287628) (lf 10403094669) (lf 10403094669)) (node (lf 1071978771065127054) (lf 1153018272636338212) (lf 1071978771065127054) (lf 1071978771065127054)) (lf 811059) (lf 1080963975053443126)) (node (node (lf 2751782949) (lf 1022435876628267088) (lf 2751782949) (lf 2751782949)) (node (lf 52233044189211) (lf 1153042464174211142) (lf 52233044189211) (lf 52233044189211)) (lf 1711436585663037532) (lf 131949717749767))) (node (node (node (lf 1351813) (lf 125352647884852) (lf 1351813) (lf 1351813)) (node (lf 31339772698647) (lf 1153009475469443092) (lf 31339772698647) (lf 31339772698647)) (lf 9003074083391570215076) (lf 3440973)) (node (node (lf 1812127763) (lf 981902374564741206) (lf 1812127763) (lf 1812127763)) (node (lf 14430036163) (lf 8117288053041151606810) (lf 14430036163) (lf 14430036163)) (lf 1024109) (lf 3441023)) (node (node (lf 2214813719) (lf 1022424877619511318) (lf 2214813719) (lf 2214813719)) (node (lf 14430134419) (lf 1153022671488221232) (lf 14430134419) (lf 14430134419)) (lf 9224480056518695862450) (lf 139646432919557)) (node (node (lf 15637749925) (lf 1152999579327774732) (lf 15637749925) (lf 15637749925)) (lf 1810651) (lf 3416479) (lf 1026916379263402030))) (node (node (node (lf 1384583) (lf 8412679167994082541622) (lf 1384583) (lf 1384583)) (node (lf 9076653869361651826838) (lf 6493947550754970746902) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 66528037642341) (lf 3391835)) (node (node (lf 819738705199775878) (lf 9371972930014716657754) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 14564270277) (lf 1153035864151556122) (lf 14564270277) (lf 14564270277)) (lf 16040911023) (lf 1080959577006932014)) (node (node (lf 1335331) (lf 1130524463487221792) (lf 1335331) (lf 1335331)) (node (lf 48934106587207) (lf 972881985465417784) (lf 48934106587207) (lf 48934106587207)) (lf 8121147447) (lf 1144031962157006934)) (node (node (lf 1941681) (lf 1153035863212032012) (lf 1941681) (lf 1941681)) (lf 17114587351) (lf 3178773) (lf 95665833590830))) (node (node (node (lf 10403045515) (lf 1035927978175676470) (lf 10403045515) (lf 10403045515)) (node (lf 1414197357163462698) (lf 8117360108436166410262) (lf 1414197357163462698) (lf 1414197357163462698)) (lf 909421) (lf 3424615)) (node (node (lf 12416393367) (lf 1080990362460094566) (lf 12416393367) (lf 12416393367)) (node (lf 6241689613) (lf 8191183119025716002848) (lf 6241689613) (lf 6241689613)) (lf 132507057660081) (lf 131950321729588)) (node (node (lf 1026913085091496068) (lf 140752723574840) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 135804116066455) (lf 972885284402954308) (lf 135804116066455) (lf 135804116066455)) (lf 66527500640313) (lf 1080989263955099748)) (node (node (lf 131403519221903) (lf 1153006176531857422) (lf 131403519221903) (lf 131403519221903)) (lf 17248788641) (lf 3162411) (lf 8855473078959908634670))))) (node (node (node (node (node (lf 155655) (lf 95665834098734) (lf 155655) (lf 155655)) (node (lf 1450033) (lf 8191075022739054264334) (lf 1450033) (lf 1450033)) (lf 1153043565163249872) (lf 3375413)) (node (node (lf 7453250302387237781643) (lf 1144014369366933558) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 140200551833775) (lf 8191183113528157863958) (lf 140200551833775) (lf 140200551833775)) (lf 909411) (lf 3408241)) (node (node (lf 14563942553) (lf 1144046255204139120) (lf 14563942553) (lf 14563942553)) (node (lf 14027415695) (lf 140750240350240) (lf 14027415695) (lf 14027415695)) (lf 9445818464107210014896) (lf 8926494772)) (node (node (lf 88859811120685952419553286) (lf 1022425980218163268) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 9076798002144061472918) (lf 140751985426520) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 1024123) (lf 125353386279012))) (node (node (node (lf 1597579) (lf 8053538868) (lf 1597579) (lf 1597579)) (node (lf 3691405347) (lf 8117459183229922230286) (lf 3691405347) (lf 3691405347)) (lf 107598678076773038304280644) (lf 3522875)) (node (node (lf 5436219409) (lf 126452159529018) (lf 5436219409) (lf 5436219409)) (node (lf 1613893) (lf 1153035863883120662) (lf 1613893) (lf 1613893)) (lf 1958059) (lf 3219847)) (node (node (lf 1810587) (lf 1130524462279262222) (lf 1810587) (lf 1810587)) (node (lf 1712329) (lf 1153042461892509732) (lf 1712329) (lf 1712329)) (lf 2007251) (lf 100064618840118)) (node (node (lf 3825541157) (lf 1022438076188426328) (lf 3825541157) (lf 3825541157)) (node (lf 104576584825607806998102042) (lf 8560280160873489334360) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 1720444884832075870) (lf 8926494840))) (node (node (node (lf 581639) (lf 8322482228) (lf 581639) (lf 581639)) (node (lf 105015777091751) (lf 7969822183543728963604) (lf 105015777091751) (lf 105015777091751)) (lf 128108608413863) (lf 3342673)) (node (node (lf 14161207443) (lf 9371972927815693402198) (lf 14161207443) (lf 14161207443)) (node (lf 5436416071) (lf 1153018271965249562) (lf 5436416071) (lf 5436416071)) (lf 8523751535) (lf 95666571739182)) (node (node (lf 6375612431) (lf 1044959918186889238) (lf 6375612431) (lf 6375612431)) (node (lf 6241804309) (lf 140750240481328) (lf 6241804309) (lf 6241804309)) (lf 8121131061) (lf 981902375571374166)) (node (node (lf 3959808043) (lf 7231844329804901122060) (lf 3959808043) (lf 3959808043)) (lf 8523604055) (lf 3211529) (lf 819750793585803310))) (node (node (node (lf 1646725) (lf 8486484158687564480566) (lf 1646725) (lf 1646725)) (node (lf 8120639541) (lf 8191048005539336503318) (lf 8120639541) (lf 8120639541)) (lf 132506789404901) (lf 3277151)) (node (node (lf 1253401) (lf 1080983765390327898) (lf 1253401) (lf 1253401)) (node (lf 1663051) (lf 1153043560733065242) (lf 1663051) (lf 1663051)) (lf 62129856913489) (lf 1144009971790233646)) (node (node (lf 11208532131) (lf 1022424879364341808) (lf 11208532131) (lf 11208532131)) (node (lf 52232641372183) (lf 8117450199120411656248) (lf 52232641372183) (lf 52232641372183)) (lf 7986798647) (lf 119854821228549)) (node (node (lf 1433647) (lf 5903633721598635327502) (lf 1433647) (lf 1433647)) (lf 14967054545) (lf 3211543) (lf 963865986091106350)))) (node (node (node (node (lf 286739) (lf 963870381587218484) (lf 286739) (lf 286739)) (node (lf 11216124826914795094032) (lf 6789194530728616263694) (lf 11216124826914795094032) (lf 11216124826914795094032)) (lf 1153043564894748832) (lf 3359031)) (node (node (lf 11745239183) (lf 1080981565829988410) (lf 11745239183) (lf 11745239183)) (node (lf 17047216302) (lf 972881983183716374) (lf 17047216302) (lf 17047216302)) (lf 811051) (lf 3359091)) (node (node (lf 14698111123) (lf 1022398488668962828) (lf 14698111123) (lf 14698111123)) (node (lf 14966939791) (lf 8117504229121800667168) (lf 14966939791) (lf 14966939791)) (lf 9445818463007429755056) (lf 139646432870407)) (node (node (lf 127005338427555) (lf 1022439174357893188) (lf 127005338427555) (lf 127005338427555)) (node (lf 66526426882073) (lf 140753059168360) (lf 66526426882073) (lf 66526426882073)) (lf 2089211) (lf 1080990363466727526))) (node (node (node (lf 7158066364012550996100) (lf 117655797940276) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 29140480991253) (lf 8191345238716696985614) (lf 29140480991253) (lf 29140480991253)) (lf 134705812644037) (lf 3440961)) (node (node (lf 14026940559) (lf 1144046255204073530) (lf 14026940559) (lf 14026940559)) (node (lf 109964384813188) (lf 1153042460952985622) (lf 109964384813188) (lf 109964384813188)) (lf 9224444023323630321834) (lf 3441021)) (node (node (lf 1319053) (lf 1022418280415428628) (lf 1319053) (lf 1319053)) (node (lf 16174948497) (lf 140750240399398) (lf 16174948497) (lf 16174948497)) (lf 2023635) (lf 131950321729594)) (node (node (lf 7046897705) (lf 140752723837016) (lf 7046897705) (lf 7046897705)) (lf 9224371956933029609626) (lf 9445881521099734106334) (lf 139647037456504))) (node (node (node (lf 1630343) (lf 981884780365168694) (lf 1630343) (lf 1630343)) (node (lf 100617327796375) (lf 8191237155624174780436) (lf 100617327796375) (lf 100617327796375)) (lf 8781695141208057757862) (lf 3490133)) (node (node (lf 10182836929063844724740) (lf 1080981566367072342) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 7047028805) (lf 1153022670011826202) (lf 7047028805) (lf 7047028805)) (lf 8523735087) (lf 963865986695086126)) (node (node (lf 6375530511) (lf 1022424877887946778) (lf 6375530511) (lf 6375530511)) (node (lf 5973254165) (lf 8117540266714912718896) (lf 5973254165) (lf 5973254165)) (lf 958565) (lf 1035945570965700694)) (node (node (lf 1433771) (lf 1153018271025725452) (lf 1433771) (lf 1433771)) (lf 17114587355) (lf 3326217) (lf 819750798014988334))) (node (node (node (lf 1384601) (lf 9371927874227233570870) (lf 1384601) (lf 1384601)) (node (lf 101717040758936) (lf 6789122477532624715798) (lf 101717040758936) (lf 101717040758936)) (lf 132506789388457) (lf 3391845)) (node (node (lf 2214797333) (lf 1144034160576233562) (lf 2214797333) (lf 2214797333)) (node (lf 1663115) (lf 6789194540624220913696) (lf 1663115) (lf 1663115)) (lf 13577312605488510992432) (lf 100064618266676)) (node (node (lf 1351717) (lf 140754334122032) (lf 1351717) (lf 1351717)) (node (lf 119311441748119) (lf 1153040264211398712) (lf 119311441748119) (lf 119311441748119)) (lf 17114783927) (lf 119855828140122)) (node (node (lf 11142328842871013457958) (lf 8191029986742780477454) (lf 11142328842871013457958) (lf 11142328842871013457958)) (lf 14966988961) (lf 3195173) (lf 981880384332185646)))) (node (node (node (node (lf 1335429) (lf 1080963973643681844) (lf 1335429) (lf 1335429)) (node (lf 132503030849681) (lf 855785093800067086) (lf 132503030849681) (lf 132503030849681)) (lf 811043) (lf 3522871)) (node (node (lf 2214731791) (lf 1026940568519524410) (lf 2214731791) (lf 2214731791)) (node (lf 21475295264) (lf 7674728322658879438870) (lf 21475295264) (lf 21475295264)) (lf 1958125) (lf 3252619)) (node (node (lf 10805797005) (lf 828739303894351884) (lf 10805797005) (lf 10805797005)) (node (lf 999913480043151502) (lf 1153042461624074272) (lf 999913480043151502) (lf 999913480043151502)) (lf 974947) (lf 981884783251111990)) (node (node (lf 8486285992611741450374) (lf 1022438074980466758) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 14564384969) (lf 1153040265016705092) (lf 14564384969) (lf 14564384969)) (lf 1711436586065756252) (lf 126452897906790))) (node (node (node (lf 565253) (lf 119855089664052) (lf 565253) (lf 565253)) (node (lf 11363716796102272647188) (lf 855766402504769556) (lf 11363716796102272647188) (lf 11363716796102272647188)) (lf 9003074085041039229092) (lf 3260743)) (node (node (lf 1204243) (lf 8412697199984778100822) (lf 1204243) (lf 1204243)) (node (lf 1630279) (lf 6493974574551758274586) (lf 1630279) (lf 1630279)) (lf 925805) (lf 3359103)) (node (node (lf 1810581) (lf 1130524462681915412) (lf 1810581) (lf 1810581)) (node (lf 6107619411) (lf 7231952435987167510576) (lf 6107619411) (lf 6107619411)) (lf 1859795) (lf 9060679738)) (node (node (lf 15637749927) (lf 140752723869788) (lf 15637749927) (lf 15637749927)) (lf 8389369947) (lf 9408965512754617893054) (lf 139647037456508))) (node (node (node (lf 79791760605869320014184452) (lf 100063611666486) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 9076653869361651925158) (lf 8191345242015231868948) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 66527500755045) (lf 3211609)) (node (node (lf 84023517546404981246148614) (lf 1144031961552978006) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 13490512069) (lf 999903581216423962) (lf 13490512069) (lf 13490512069)) (lf 16175194287) (lf 1026916381478387758)) (node (node (lf 270353) (lf 1022424878290599968) (lf 270353) (lf 270353)) (node (lf 12544308438262308438036) (lf 1153043562209460272) (lf 12544308438262308438036) (lf 12544308438262308438036)) (lf 8523817079) (lf 117656670666838)) (node (node (lf 1450149) (lf 8191237151226128269324) (lf 1450149) (lf 1450149)) (lf 14967070935) (lf 3260685) (lf 1035923578652409902))) (node (node (node (lf 1812045835) (lf 1026920778920919094) (lf 1812045835) (lf 1812045835)) (node (lf 101717040758936) (lf 1153009475603660822) (lf 101717040758936) (lf 101717040758936)) (lf 1049465172316979368) (lf 3539301)) (node (node (lf 5973155865) (lf 1080989263216902244) (lf 5973155865) (lf 5973155865)) (node (lf 6241787973) (lf 1153018272367902752) (lf 6241787973) (lf 6241787973)) (lf 132507191877809) (lf 126450682724357)) (node (node (lf 88255274414891845003001860) (lf 990893081346408504) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 118211661586583) (lf 1153043562746331192) (lf 118211661586583) (lf 118211661586583)) (lf 66528440295481) (lf 1144034161180262490)) (node (node (lf 105015240155303) (lf 855768601125404686) (lf 105015240155303) (lf 105015240155303)) (lf 14832836769) (lf 3162407) (lf 8855464071760653877294)))) (node (node (node (node (lf 1335431) (lf 117653516009524) (lf 1335431) (lf 1335431)) (node (lf 1466419) (lf 990896381156360206) (lf 1466419) (lf 1466419)) (lf 1859747) (lf 3391803)) (node (node (lf 3288473613) (lf 119855089664058) (lf 3288473613) (lf 3288473613)) (node (lf 13624713411) (lf 1153029266813255702) (lf 13624713411) (lf 13624713411)) (lf 1941675) (lf 3449251)) (node (node (lf 1269909) (lf 1022438071088152588) (lf 1269909) (lf 1269909)) (node (lf 1071978770662473870) (lf 8117396144929766834212) (lf 1071978770662473870) (lf 1071978770662473870)) (lf 679987) (lf 1080963975187660854)) (node (node (lf 3288670247) (lf 1022438075651555408) (lf 3288670247) (lf 3288670247)) (node (lf 104576584825608357357961290) (lf 1153043563685855302) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 2089087) (lf 131950456045680))) (node (node (node (lf 1613957) (lf 1144039658134208564) (lf 1613957) (lf 1613957)) (node (lf 11437233557518980268054) (lf 855780696156143636) (lf 11437233557518980268054) (lf 11437233557518980268054)) (lf 57731273252903) (lf 3457357)) (node (node (lf 10134659219) (lf 981902374833176662) (lf 10134659219) (lf 10134659219)) (node (lf 15503909063) (lf 8191075029336124031002) (lf 15503909063) (lf 15503909063)) (lf 16175177957) (lf 3473791)) (node (node (lf 2214813711) (lf 1022425977131155478) (lf 2214813711) (lf 2214813711)) (node (lf 14698569923) (lf 936853187909517360) (lf 14698569923) (lf 14698569923)) (lf 2007157) (lf 139646903238714)) (node (node (lf 12416589993) (lf 855766401967898636) (lf 12416589993) (lf 12416589993)) (lf 1826911) (lf 3514795) (lf 1080959575597154350))) (node (node (node (lf 1646727) (lf 8855401025763917086774) (lf 1646727) (lf 1646727)) (node (lf 9076653868811560468630) (lf 6789095455934860443670) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 62129454227529) (lf 3440987)) (node (node (lf 963853893275631750) (lf 8855473103149164445786) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 15638012101) (lf 1153040262198132762) (lf 15638012101) (lf 15638012101)) (lf 2089199) (lf 1080959577141149742)) (node (node (lf 2617548835) (lf 1022424878559035428) (lf 2617548835) (lf 2617548835)) (node (lf 48934106587159) (lf 990896383974932536) (lf 48934106587159) (lf 48934106587159)) (lf 8523800679) (lf 1026940570868416602)) (node (node (lf 1351821) (lf 8191345237617185357836) (lf 1351821) (lf 1351821)) (lf 14967087321) (lf 3195157) (lf 1144009971319914542))) (node (node (node (lf 11476787339) (lf 1080963974181027894) (lf 11476787339) (lf 11476787339)) (node (lf 1414197357163462682) (lf 8191147084731138834454) (lf 1414197357163462682) (lf 1414197357163462682)) (lf 893027) (lf 3457383)) (node (node (lf 14563877015) (lf 1080990362728530022) (lf 14563877015) (lf 14563877015)) (node (lf 12249124504285802479684) (lf 1153022670414479392) (lf 12249124504285802479684) (lf 12249124504285802479684)) (lf 141303419314353) (lf 131950455947316)) (node (node (lf 1368103) (lf 124807724646468) (lf 1368103) (lf 1368103)) (node (lf 9076798002144061571270) (lf 140750643249220) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 13872496543863466164312) (lf 125353252028516)) (node (node (lf 105015105904783) (lf 6493974567954688507918) (lf 105015105904783) (lf 105015105904783)) (lf 17248755921) (lf 3457327) (lf 1035923579860729902))))))
set_option maxRecDepth 524288 in
private def p19162 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x65e0268196833301340cc42c1809e0b022d9c58f0b6516d62c785b48b5f163c2d745b78b1e16da239c58f08e50ebe2c883ae875b16441d643b18b220ec21d5c591075505b620f816c88a3106c22840df8096037a070c04b01c1039602580e481c7012c071409180920242068c03b01a1037602580dc886f106421b443b883210ea227c41b089d113620d844c8897106c225417d807a05f2157c03f055d0ace01f82b2856300fc15842b5807e0ad221cc419087110f620c843c98f7161c63d4c77807a31da633c4c118cd305e0268c1696370a4c58d4c83858e191203fc09100fe02042574b33830211645994c81900e08244824c7f85821074152853c810f14f4064808686770cec19e802e810f12ac2548087182531f6024804d040931ee2c5858d113d31e60278380965f288c0f58b2e98a7009c1778c5298ef017400f817c98eb012c026825e8b87161c2e14c73882a13342b38c7298e3071c6384c738302110a638c4cf0d6f161c35b4c6f8a9212e42cac5870b2931b626a8329063931ae1308b6298d3071c5ec45978b0e165a5e0c1c717812fd626a83290a151ade2ca8bf50d6d18761e085a08b87170c30e4c1f8d6a170414a4b7d8b0e307c2ca4b7b844608ca30ac61518c92a2e5be8b7b06ca2a2a633c039007a084c0e781e498cb0884130824098c717fc3114bd197a2148262acc5500ad318626a83290a09317e01c803d0a0e129c0f24c5d89a2113262dcbcd0c5519ce34686728d2f163c0fd828e8b931a5c2e480568c8b0c943228056989b015c626817298b319c434f86ae8d4f07dc0cb45e58d4a1792059c10501651a4635686910a41177e35385de98af015c0458c558ba6171a629c2c1063d0cbe19780748c271a7c30946938d3e1a4c29046098d5a18222e9c6a70ba5314608380b3816601d2627c05702ea31362f785c68c8b172434b86448be31a5c2f84c4b8f121e2c03a40af815e01d2624c13903c9311e084807497b72edc2a58bda98830a0431383a69867097c12b80c301fa037a5fdc2ed17f530be2c884df05da16dc29783aa981716441d783ad094a3102313c6270c6a199232ac69f0ca921061e28c108cff18d431346158c2a169e346867e8b27164c26088408b2730bc42485a70b260f1441a45a7985e212426385890b4e30bc4248593106a12c46054593986630bc4248827093a126c4238593098221042638c47105e0ce41e583bd07551ade35b861d0b4716242d1851b04f9311e35486b90d6e30bc4248c458b1215842d14c338776211a617c847185e20d41ed8827185e20d42c684b10936125c622881908e60a1c3e081c7188e187435c8c32988f163424e849b0502042c1de83ae988b1634258849d093608946228331067220bc2b4854b0b2a2f5435483b30d720ebc30e810b04fd31162c6849d09360eac1d883b30216164c13f8c43979a1aa2620c52f0b6d30be4138c2f108e164c5ffc6a90cb71ae430e865b10752f662c68bfe907716340868bb504fe124c5ec45938b1a12c42c98549098620ea61fc55f0996168261ec193040930ee17684ae98671aa46194c39837e09e22e5c5cb00ad30de19b836a8d07131c2d044958d06125261ac4d30b5d30ce2a58594986315b42d746ab8b0e15842d245bd8b7a1aaa289c58b05d212f428945c38b861aa42ca4c2f876e211a616c6b90cb530ae15f8bae98530a641c3c6ab0d5a18b21c0c3870a5e0e02613c5890ac6168a612c4d5095d308e17782eb005d30862c48593183f300c60ec5890abe132c2d14c1b8836136c15f857108a1306625e859d8a9616722d8c2870b61305e20d841f032d1a062e186810929198e24a86a90d721a022dfc5bf0cc53056356865c9827107420f802e982316242d3463f8d1a18fa607c4ef181b1aac35686869817211c17485890a25302619a83b5073d144e35d85bd0cba1adc2e186a90772164c289839e980f131c602c5890b45300e5fa86b68cfb1a7c33e4c01892a1984346868297ff089413e4bfd81fe03725fdc339075516862c485a097f3042413c4bf78cb62fd635c86a88bff1a342ff4bf3817e03425f8c0570c36172e34285ca845708ac29e80c704b12fbe01e81b102ce05f25f6c04d036607dc0ca4beb86720eb25d7c573175d2fa622382db17c52f9e257859102252f8e0268be297cb0a24270828c97c7066401682c097c32c6c2758b1097bf2bd42d68af68bdf1a9c2f74bdd836201340b381988747161c30e86250b8616fc354866307420e8c2898bdb8906166a5ecc51f07492f5e171807497ab11fc2cd8bd38d52170c30e868f04fa123c290447f88fe1214290827d17a31a4c34f8620979716441e68bca979f138c18f4bcd8d721872319c261052d10d620c84348b8317043194285821a0a122ccc599090a09f21ebc59106720f5c5e5c2ed07552f262c8833907ae0bb41d84bc38b122f2230fc5891786170c3548bbf0c3e16f435d8bc98b4a169c288847d0b292efe13f8515177d2f1e35d8bc58d5a187a5e1c5890c3a1adc13f851b0b492f06111827c977f0a042428594977b0b7c23c42738b12196c32e85c30b7a1aa435d859308fa1682138c27300de09c25ddc541097a16525dcc54704ce160a5dbc58b066a0edc1cf4bb58b1604341404bb38d721ada5d8c5630b492ebe20d84dd03261142239c56f0b6d11c6238807308e5) (ReplayFast.packedGroup 6 0xf2c5f54601835a027c045820f0ba618026a8cc05091609f26a7c60b0c961a4c11a8d4d868a160a6a5c26716f509ee247827b0d2130c62698c309a930f5465d4d4785420abc14e837e9a8b19cc3304d43884e0bfc320c6410ce935061e785ae9a7f08842e74d3d821a340262dcc5b052934d60b381948d0f34d435f466b8cd61a1a69dc45d085234dc2c04d3988ba109a69bc66b0d3534d633484ee9a6708c40b940c7818e031429e4d318052009405580fb0122063406e427581fa06d41268274863b00c405085c4862f0c5c18e4d2f89b216da2fec5cd0bfa083a302c045006a057c30281850bee17b42e2845f02e933fe0378cfe8c6315bc5d84605806a116c22a8c4e8beb12d430245e3859617222ecc073043914c6319838709bb12d412ec54d0b29095611c80d51a162aaa0b4c57309ba064c22640558cd218c2029c25d0a620952028c16902f9002e029805100aa05cc2fa85e30bb2033c005808a9a5b093c29e4d2b8be217540454d298bea178a2d1cbb3179a168a693c5390a5a096a28bc5170a3a34966028c0f978e09f20dcc1b902f91816607859a80af088413082328023172c02b85e90c0a035c00882b89a47173c34c4d2198b2109a68fc51b04f9347605681fb0d2e01fa68dc24901c53466035806904f1345e1248d1581fa09da689c1c703e1344603d80908d5b0b5c3564d0f8c961af2686c15f02e5342e07d80e29a13136c0c884508bbf033c2ef85e69a0f136c2574d058c1608d266ac33319a910ae25d842a9a07022c2eb85e09a03088c13f4cff80d2087267ec2e9060133ee2ab85a499f303542b48cf099ef15842d24bfb821a2fea0f9c17f03e533d635985bf0cdd33ce06180de99e3098411082428d671b043598c110b4a11f4288859a99df04343454ced8aae335a671c6650b7e19fc3608ce299d7136c2b882bf089533a6172847a99cf08843494ce589260a0a671cc110b4a122c28d828299c3133c60845b18ade13842d84cdf8ab21a4a66ec1c70509336e242859a88570ab42154cd984ca160a66bc59b1806169265ec4db1979335606a8cd3871a0daa668c38d06a5333e2b4855d119d333625e8c82999703e406e4cc7882a159c3494cc58b9e1aa261bc0d5186d32e6112827e97f70e8c13f488381fe038a42fc493074d21560828276843f32e410f85271912215210fc88119722154662821f1106217c1e38cc690bf0eec65c821f11062fec42f854b0b2e300c355421f877621fc2a58cb90b2e1abc354864b179a087c42f855b071a160c1338816996b0784257421f8b220ce45f5856d0756042c254853d043e32d2664c0fb01b9331e5fd885e998b0ef442ac88110d20edc19a854b05d212f42cd86a9185a0e94086885499870ccc1a943558c8e192c3498355045a160a660c4b90a92166a65fc557196f32dc3374481866a120265ec2bf06290a8615082ae997715ac26c85ae99730efc1ea8883079a21a41e8885f066e15842408880996f16fc36085a48903152c1db8273890209cc1cf86bb0912168265ac27f10a932ce22982b7089532c66018594995f193c3594cad844632ae2ca8ca9988609fa653c63f0c99329609e8a94994706dc0ca4ca1982a0e7a64fc6510d312c365898b0d06ca29da5edc2ad17b5327603e8090993716f434d4c998a86115c2c04c978b9a17ec0c14c958caa197a649c457177f12ec5df4bdb876a2f6c3374481982a16f42404c9181ae17942e24bad87762eb235cc5bd182a1ae2647c33705d20e9a646c4e11861322e21383530c9e19d2644c2ed1811321e2a08c85897a0ee46298c8397ee166a63acc150cdd314e19b83b905d20e7a620c4df07aa16ba619c33918130ef41d543dd8ada0f745d84bdb86a6191c32f4bd587020dfc19e80dc97830f2c19c83aa977f0ab42134bb189be16ba35cc3b709010c5e25283168d5b0a7416046a780d601fa352c38d0afd19be174866e8d3f011c641469d8b1a310234ac58717a916662c3859880ff012403f468f8036314a346cc75186512062c38bda88ff120423f468b8b0e2efa142c58d050916c62c785b08d0b16345e04679809a1a9a059c1bf016519c62c48bb08cdf162c60442818b1a0a02213c413084d033e01980ce888310542204175806a05d20bbc03502ed05ce01a8172811700c404540d78086035a0c2c0450309060e0228182830f01140c342b9808e0ae22d2c5890b49110e20a84428cd71ab433745cf8d72173a328c6b90cf118de35c86508c1f1ae430745eb8d7217aa2f9c6850be5175e34285d68c6b1a1431b46178c6a185a306c6350c19193e335864e8c8319ac32044958d1a1252334c68d0d15192e34f869c8c171a7c30546478d3e192a31cc69f0ce118a631486468c0b18a431c45fd8cd218122fdc6690bf517d633485f4839b1a940e645f78d4a17da290c6950a41173e3478520839b17f40e640578b9e015a2e6c5cd00ad171e2e380568b8b171402b465d878a043413f851f0b120a04249851b0916168435d86ad0cba0e9a13ec58d04f909fe2c6827e85071634141459b8b0e166a5ddc58717750e9e2c583a6873f162c1cf43a18b160e821d2c58b074910a620984288857104c2154bfd80962ff262ec41b18b92fee2c88bfa986b163c61a4c2f87b630ba618c58f18612fce01d8bf297d716445f54be9836e2fa20cac04d0329)) (q (ReplayFast.packedGroup 6 0x13ba578cde715dd29ee53d884704c2221253dc2651b910e765618b3b073a2ce251fc3d5168a052c0a08a7b15e20ff45f98a3e94f32cec0a28a789bcf2b0c0a08b3a9bcb20dc13388ec91ef241447b845711fd378e22e8900876314bc1d84de1866a378269dc4b31a75378617483a49bbf0ab469a466b896611743358d349bb70ed46ed466b8cd613ba6eec1bf04ed376e2a784b308ba0cd415682e9084e35141d24dd3899213ba4b4c335076a0ba44b48dd2947f2d0c51f8af1069a100c5a04dd99072099c4774dd78ab60e342c14dd19ba2212413088869bab25dc34c4dd398020e926ddc0ff01bd2db66dd83aa92ef25dc4ba85ce96cf2db4524834f16cd374613382651039373e19a83a49ad735ac23c84349b9b0e6c07f810900a5327e2ac84c508b2110c64f85808d23162c19a86909b9736ac2c08dc984ce206a5dec437177a10f2355c3c70d5532861e285a48c3b187419b83c119421aea6e3c4c10a15371606a83c3156532361e98c8c9b87158c5d98bcd180a122c5ec4dc183a606340b64429897215242144dbf88ba36aa28bc3bd021d0d0614b813d047d0bce2648516821f0cfc08783ad075e0d04179802e9b7b06440b6433f867e0bc41d54dab8aba36aa6ddc537095d36de6db85949b7313541e6831a8d0f131c259825308ba1a1a6dbcc4317b136d62ca86a9179a158c5ec848b1961363e354848b1b4d35ee0e784c1095d1a761e2810d1822169424584890a321a72601c595180619c2658ccb118090cbe196832e9a67097462186849987098c2ae858080030b24000410182020342001c047000531fe0278c7e8c6f152c6614517896a363a248c38d0c6d09ee248827a890f121c28b4cd58ad233525edc54f17b5309e2638c2697fb03c45fe4c99834e34ca0dec559193105f60de817c9a7303e46bd4d0d833a343269ac4b31a7134262b98d089a3703f468d4679836619e20d8c1b11a69031602080c49a5f15ac6974db3841236a26d8c143028a286a6d7c209183e13726d6c6250b7e0e926d5c2650b01352e2a38d4a9b53316c3424da7979a09f26d2c6270505368e23e84851a4936862b98450988f06fc6234d9f85a2029c2e2401185c20e6a000c04706ca004400180010bd2035a6cec4d50439366e24e831a8863138c18c417d886205f26ccc4c10a11365e0568c9c97af129c256831e810b07045eb4083810a020c2574d95897a0ba41dc82fe83eb07d46c9c0ad00fd330e1dd8cc29b2330342784d8f841213ba6c6c4c903e10db61b4814b06d9362e5e28cb89b1305ec0b643d986720f641d54d8786f2037a6c2c0fd0492037232cc5cb0cb20e5214fc2af053a0a7c18a4d8385b201d26c0c2dd055d35e60848d789aff093c0be4d7d82120b5e172839a853b0a7416b82ae9af702fc06f45b589be16d26bcc1c304f1178e02385e29aef005400e80749aeb004c00d80749ae70a7c1584d71838611da6b7c3731a5b03fc6794d1589be16da31bc55b066615142c186990c6e0db2614cc2909b934462a0859483fb12fc63041f583ea07f42574bfd817608c4067463581fe0dcc06f42b981862ff20bbc19d02be05da001c6350b96000c15c4bd7816a2f5a645c365128d268e03e8c1293330b8418a40c98192304a166c99913220b344d14c73819e003c0b94bed89fe11c25f4c0a91a212f8e04e8bdd80ee022a0dcc419083e06e24d5c037006a257a4ccc2d3059e26224bec15f189925160198037126124ae05681fb043924a625084a9062907ae27581ea86e30b641b8478180e201cc13c42a58832107c152474b937626bc2be897c8e07106420f81bd02f9185625d82ad191511264c9834f135d0dc620d841d06e20b020f5c1eb0bf910ce2b38c7303021852217c6bb178a09fa1bec10900ea06fc0dd81e486ef17dc2e242a5837605f213ac99913560d944a241118426141a087c111021e00ba129c4c70aae3012062c043018a27c2127c4c3086903160238a29018a08ac51640c597e6278c0238a29069e289416b8bf313c603140238a29053a094c217824f1469094e14e82b0849f03140228a0d04ea28742be8703069e08c45128a0b08660ac2062c04714520314115c0ff06ea05ae16c839a81f70bb418d40c582d6282407d8045141a011c514892b125208ac0628449018e0372062c045141a011c514892b125233240158029018a06641bb8073058108ae0b58a0901f601145068047145224ac494825104a6093c126822b06ee037a0b5c045141a011c514892b125205ac1bb82a506fa0944511437d808e28a4494816b125601145068449018e03941bbc37706fa14f20b5c045141a1d2c127816b0f02345450e4781852628545f68a228e9706cc0da8a1505262872152ca2d008a28340238a29125624a43568a25054a2f745f48a0b087628d4212874b071a1e02152c2a504a2094c126822b01bd0a96038806f05822f8c15282531a5935b60da819897e703e45f94ca388a2328c2254d6b887a06f421a4d398a8634e26b4c0ab1939359e19b83a69a870ab46a1450f99621682286c50f092e14326b2c0fb01bd358e2cd8c9b0afd3586220857f056e0e2c1bf4d5f857e33ac6ab838908a22ff40db8029032918160d486049abb0adc19083149ab703f407146518ca21aa26acc6b10cd213b26abc2bf0ae20dfa30ec5610c39355622e857e9aa7) (q (ReplayFast.packedGroup 6 0x34c45881e1021604346fc88ec83c3211c111858d1a02189433f85bf03c213840e78dfb108e154c2c788850d4e23b41e783bd14da23e420982ed07560f6419888d50ad214820f0c8471a0218942df86230cd217fc48288071902071c2648d8d011a137c1ea84b70d4e13c4476832101f5034e069834503c10e762c6865f0cca1a4c33f8347891e0a0a1a2c347021604341ce827b1bf6042c5a0427b8446099c2a2855d0cd60a5c09e82430c22185c5e286090d462f6411a8583068a09ea335c55d0446099c2c6862f0c5a12445e2848f17b112462a28d4e868f073c27081e70a8a16e41a382670446340431186210c4a2f34339860b0c26192c2df862b1a9608d414a8297014637ec0d280cd006a099c2a284910f3a087c2fe855d1b560b542c14491819a099c2a2858f07061a9c43683cf077a29b443b845d1a6a0d3c2c243838aba36ac3028c64868f073c27088431bf6163c40d8af1106e0f3c1de8a6d1a6e20f20f0c0d30a8a16e41c181e1040e1f3c085810d0cd6099c6d48347100a0f3c1de8beb092119ae42187c3106e132433547cf840e1f3c1338c5b1a011f3e10388430f8613243e788370cd71c1c38483bd14de074420f8029004a0f3c26f82ed075e2f9c33584c310791f3e0e384c90b1a12dc3538bdf0cca147433f8cdc83c316e40f0810b021a0e741338df9068d12461de82671b66124437286e30fce05bc537855b1a7605ec3fd439d9bf220da0f0c58d0a8a16e41ce83bd03c2099c1118d010c42182c3258d4b046a05bc248879f0f3629bc0e882291b7a23fc20a85591a9a1a4a248c267077a36cc37286e314de0744114816d1b7a05fc64f880083c30ef41e7858f10861c2438387c3148e132453781c703a208a414086230bfe07bc0bf816d09be0bb40f08b6c873b0e741338de50f86071c6d6439d8b72124442187c3106e291c1ce84c9038e259425b8c008923340431285bf0d4e0d1a1cecd190ade16342dc88430f8620dc52384c9038e0f544fa8249096e30044b4894912d624ec1fe8c9d028a27fa1c1c5b9051209c453d838315de33fc1ce8ac9150604343f88da9106d0e0e3e78a4703ee042c0868a83068f23a46d987f083ef25c42c6854515923404093811f0c422d7c521834719cd034e0698dfb0706034c27082071052099c2dc88ad04e22164110855d03ee1a64351860f0b82090c14d80d5027a224c51f82a3877a0f5a069c383040e20a413385b9115a33fc3ee8c390992228c605889f13d20ed406985ad07c62d7a069c4df0b7222b43ee84c9040e37cc2618419076a1cec39c85450b1e364c50b83fd07f2280418b831b01a60adc15184ad05de124444980db005e05ec5b34a1796e2053450c49e9840e1f742648c0b113e15bc3ee84c9040e163c6f984b7076a10642618de10cc2199433485c109de0a6c2298459114e136422683d513ea364c12889e8914716e467f820704ce1514144885912e208842ae839d15922a0c44f86910c2218b4121813d05350e766cb8a1708060ff408a8b5d16be0d345214383870637ec1c184e1105209c442c88a3021637e42ae822104ce151463d889f066a0e7432f83b50cde052c0a082430c221a444ba83fd12a5228e42c81cf09c216e42c78a3f079e0ef44518a6d89860bb45b64a3f8a8a31ec44f8335073a197c353c3b51bc10e762ae822104ce184c3258ce7198e31946d58971114e05fc22985a908990e0e41482670b7222b43ee8df114fa13245778c0b113e29e451f85ab021616e445687dd0992302c44f856f0b1e37cc1da841909860e7456185271a321a9c124807f13fe100c1fe8b4f070629b2605c73b0e7215141de8a6f03a22d9c0bd8df296cf08a40b68dbd02fe37f253cc7dd099215bc25b83b51bc2198433286690b8213bc14d845308b2229c26c844d1a5e091c1288a7895df0a2457741f78aba09942a284e11b56160c2298459071a229c449856b089a0f4c0fb85b694df0f3c0874a4594de29145b34c018b1a04345efc3b505d230025a9c56b13e92a0e1e783bd1815285e57c8a17028e050c5b08d1515052d066fc886c95e304346ff4a7d916216b41f483d3168229b61c68892873b163c2db839d07fa2bc453680c71b0929b65368a7f027a2f7a536c14b028229b21cecb53073a052c0638a7c873b0e745a98d85029629f2451c8b1115a216469b88a29bff0ed46f086650cfe32e26fecc9f114d34de2a282ad1b7e34dc69a4dfb87aa11ce270828708e536b619a810d076a0ba46d68bb49bf30f3c6fbc3bd1beb0bb41d74cd38ab6334a6f9c66b114537c645682090fb937be01581128cd70ab43354ded8aba15644448deb82d2240a6f4c49d0a11181e0658137046a25dc3034ce78aba339a6f3c45308ce379a579c57118b928465798a11028629f2600cc011bc1379e2c0855912052bd61c688d8956f2bd455b814b14d92d960618d8494df2d9c1a6835116c91f3e44082090f9d291e42182090f8528165028a73029e2c52500c9e914012916522834b148d280657e8a6f029e28024f4cdb1150e051c4f44ab995722bf40a58a6e9a2b0f4c6794b35869a2d72577c27114f62cd24ffcbdf14da053c4ff4a138ade27d61ea8d148d4f27d409f813d028229fc3538a1293eb2b140a2814714ba27d4353c6a71a2d2b0e5618b3b1bce05345778a0f1b93056c03f4b4588b2) (ReplayFast.packedGroup 6 0xf5c4474393913620941db854b04ce165c35486b5185a170415cc245052d089e132880683e7152c0f8c3bb0b2d034e06680d303e207cc1de8c2e83e70334069822710ae0a1c3ed84c9041216ac2d481f1079e1cdc39a84b50b1e152c1dd859b0bea1ac422985ff0cd213c419083bd021e08a4176831506360f5c1d783ab011a327429381f300da31fa113c0cd01a611940f885ab0776152c25a859b07261f6c357860b079e0ef419f81cf0472163c2a58271104e2dc411085310282051411a8acb14da2a1406582b3057229120f8c54b113a0edc19a81f116a6284c42b84b50b361abc2c388a5198e088441341f1913a16b4113885708e61f6c104854b096a0edc2cd86b109921aa461685ff066a1a9c0f88c29104d089e113889c88cb098441342278a9612d41db859b0d5230b43538827044e14c21c9c23903ce0a221c1c81908e61f020f8c141027e0e7c24981f0848b1a9c113c1410cdd034e06680d3048a089a1bbc4c508b21564221424584ca099c25a854b10420f3c12286b10b290916122880d08e61ee2122c6690bfe12d410484c905e613c422984590642208c26c81f3011a03ea113c0d3019a089c1ea854b048a18f41bb8641083612d41dd859b0d6219cc6ef838308e61f4c36587d50d9a0ef408781d1045205ec6de43838b1e213c42887c70986073c40043779b5e1324104854b048a18f440383bb0bea114c3064303898610e2113c3d5019a09141dd80cd0a9612d42cd86af0c2615746d58453100e18f42c183770c46138435a85c10c161ac431f839308ca118c11c8295052e08342758303044e0e0c41187b10ad634bc100844c8f6309c46d8438384420e0c11943779b5e1832122c4b50a961a6c2de8594844f090c1228227008a0ddc0c24303806e00c418146a585262c0a350c0bb019d19ae019803706ad190642984730fad07ce26c856b03e6113231ec4590ab21602311c7d10fae15b426c844d02fe31943dc460f8fa233ac3eb40d381a603320d6c45905e5034e2a584b5076e166c35a85c10d5230b4069860f035a37ec40686230cdd06b62a584b5076e166c357864b066a08e41328dbf1b5609c4403845308ca11640d6860c8c1f152c25a83b70b361ad42e086a9185a1ac4334866f0c1e188e1338141052d183e3dc82f308a611641e1860c882f099c14a41ad8aba0994305854b0b0e339c1108057035a105c09c817507fa245c2f889530baa2f8a306c81f19d6208a069c54b096a0edc2cd893b0d51033606980cd12150f6620a83d88c032f3414244e782160d1221bc2291b810d1617686a4865b043435386271a0109ee2b4869283ef0ab42a7841305d20ed425b86730c7e12545df84e705fd072e0e38280819b03341fc80d3116a16ec4258267039636a44058213065a22241338da910160d1411183b30a8a36641de88f1086e07dc47d41cb81a603340e583bd11e1072e069884b116a16ec13380cd07f20d141038d990c021a1440583b304f610dc0e588fa8c03114c2a286230c4219cc3258bbf1bce23ea1a2c22304ce163426b84d110160d14481427b840e088c133854511121574335860109820a5c40584d70a12114c13d8dca8c0f04f41214601844a15741328207038e2f6431086130c9609046d5818108a6240c2688d98886f151415684bb12d106f63208948819b034c0de88f10b2222d4066884b0b76099c6d4880b0f6e1ecc213c4c103a50cb6133866b052906f606988b51096099c0668da9101616ec10980d3076a22d44258267019a36a440585bb167209c426081cb037a23ea178c16f1a9506b62a2860b0c96124411a8583069a25d2066c0cd01a616ec3db87b3116a212c10384c1035a202c0de88fb039623c42c881d28397034c2dd88b50446099c2a281cb03ef119c6f3890303c21a6a0e5c33501a616ec26b84c1116a088c133858d0a8a37b40b48d9912060ffc1f6832d082a0784290869b0c1a201c6a588d902de15d46a38438837b073c1338545055a12ec4b2896b084e23c433b86730c1a1a846a5880702de23640f281231aa506b606985bb09821edc3d988b51096099c1038545038e1a1431186210ce6182c3258d4b100e05bc46c81bd11f6379c21b85271b5a23c41e583ab067e12940d641bd900e23642a282ad0976109c0de845319d6240a066c0d30b7623fc45a884b04e207dc26b81e71112099c3358297014615743db87b30f621ed411182070a8a13040e781cb11f6106406688f10b2212bc17881ad1bce09ee34d86990c1e090c09e8d8a835b13046cc83ed065a043c157817b087103362a28335076a25dc3fd86070d3206b45248583019a0e442fe41cb8aba088c133858d0a8a104c15684bb0922188431e8bd91972072c085827b11e2354c46c83331a46201a13dc545066a0ed44a486010ff507de4448267051609ec0fb496b876a1514156896992ca109c32d866c92cb114c22b8dea92930ed467e493b985a1a9a47fc0d309ca16ea348c5450d21074e27182ed079a043c0e98b6c914704fc14c483d82d22392403c5451bad20161998cd083c315140f0480189c630ea3fdcdd50b011f3e2ad85808f8717dc0c1479d8ae6064c12d46a5879a0eba351c4e306291a462ad86a48c2f369435343a5873a18841d28609891a1a4a1ecc5650d250d1634284150ab2124431041e1882a156434840d38b72)))) (q (q (ReplayFast.packedGroup 6 0x1b6e15f857109b6328a36bc6d719411b662ab8c050daf1aec36acc15078a19ba369c46719d51b3e19a83a1821a0f1467183a08d2b06fc42a469394b22ea41a78b9a890f16242434667844a368c6da464187821202317c4cf180918363548bb304a5181e2b98c5c8923155c2c484908a4318843034487890e1484349867f0c0f1af46a841e1983a078435d449184ce088c3038491090f123c243460784ce188431786bd1a020a5c0a08cfa8beb155c2f5c3c50901176626b8d7a8b5b01b42ec45ab87b62ec22d4c4670a1115a650f8a9102862c0a27ccc2d07910e961d28cb889e3157469f44658b1a08942ae8d230199114626c844a884f08246e943d98b821cda1d6c20907590f2608686a6875b13242784233807e00f421e40cd8aba336202bc33517b500061198057000216e406688b3097a152c1dd859b0d522f341de83ad10121eb43d78591084d0eb627381ca8573071432085968467015c1de823306890aa61998cd28467015c000823309ae0ef42c884c118ce073c1098c7d03a508ce00085b90466042c066854b0552165c3548bcd039634043e242a987760332143c4530d2108ce000832900ae00042dc80cd0a962eec35786b50c9617044158267077a201c14a8297040e054c1198d9908a616141c5840907962252119c3bd094a2f0444a4057819a0ae400085b90a960eec2cb86b10d5e1aa435a86730c7e182c5e685c100ae23bc25e8dd91072352c34287f30c8221bc1d683c910721a143f9816f0eea1dc40e7821303ca0224111827d050e0a5c14a81c90602055c0d282a904650f265df845308ae20f21d6c4f9097e05a446e8c9311c9015e066854b00ae0ae21c8c46702d10e0e20a8cde868704fc50f42b9800216e415c88a0868303f461c42b9819a152c00085b9077612f42cd86b50b821aa461688b31056099c15c43038b0e08942b4847f17a61652087c2250a96043a0c9c7f303262392179c4db08950a1e24982e904fa088c41c427b8a96161c135c33307b1043e199810e84670a5c1198155189d05461db8dce81a70f0c44a40018b76033406980010a96054413583cf00ae239a135c1510a960eec2cb86a9179a0e4c473826b100611cc43f8cb902160ef41128d53075a333c198869484d709ac0e5415187aa0542135c10b1bed0546046826b08e609ec3f683bd17761aa45e68151050d0bc60a48a2e850f34043df427b8a960eec2cb86a9179a072c0858685011a37dc419426b8a9609ac2cb8641043d09ae10f81c5838a19042428d10838b152c132855d044a2f6432086211a22192c23f83430b0502362a58057876e11942cb4001819a034c00083d500ae1834239854b096a165435a85c10d522f34358808d0fde0ef40a882391a020e0a046c5ff0e6d015e2a584b50b2a1aa45e68c2d0d5e015c1df83d3079e02341c9886a811b152c2c3822517b2123c2498bb7117a0ccc13d40578a9612d42ca86b10bfe19a43548bcd0d6a1704046860d0776015c43583bd070634040a8c10b1be9015e306854b096a16543548bcd1972042c6fb854b096a16543548bcd17b2071465c82250d6217fc33486b50b82023435786130c1619cc41a853104c2015c138815702aa050414a834102de2dc41038605027207945df84c311b5043e2b48694811b12d40e382091a66132468982f303de2f6414c829509e2010404b81a30e4203d413682d317e1000e2298168800316a42b789f5019a034c2d482870c1a16ac2a584b50b2a1ad42e086a9179a1abc325860b0d6217fc3398737000215bc1348ddf0006043c2298691011a0ef40a88a6e84d30134027845082a3019401e803900c21b5c367821d09862f0425681e4821f07441148dbd02de05ec6a587bc811b1b4c36a87bb04ce088c6a58235052e0a542c2827d01de055c10583910392313a001c56f089a112c0268191053a000c1de8a6f007a0c0c36b40038fd21eec26182f10871000606980cd0a9612d42ca86b10bfe1aa45e686b50b821cdc2c785a9050e18342d585ad0d5e184c3038673077600043f586d90db60ef408781d11bbe29b43fa40018a9612d42ca86b10d5217ac357864b0cd2169c26284590ab218f422085f509da1a442bf826904d60834149832105920adc00080030cce0f240a8808d062d1cde10484c90396228c689416582ca1f0c6cf4623898a2d122d4c623019a152c06984b50b2a1abc32585a90c821cdc1e983cf10b6201c13388108e6f152c25a85950d522f3432087370d5e192c69787b1094a13843e48c330f951ec62a584b50b2a1abc32586b10d522f3432087371a5e16dc2b687c9039e19cc1dd8ddf0f622a0c0858d010f991ec63d888648e6f072c39b810b150516a6066854b0b52034a3e6c80f0fae20523e4c7cd0f921f5e22c86908c4716ac2d680cd0a96034c25a85950d6219cc31186410fae377c1de86a9179a163c14481cf05da2db41d784c30216340440947d78a9612d42ca86410d6219cc39b87cb039e0eec3d88ddf10c91ec635a85c10d522f34357860b098609c440882671a02352c14b829502de05041038c4916e11cde25a8d331021190635a85c10d522f3435786130c0f09942ae82251972181c14b4623819a18362a585a9896a1654232c6a907272f3461683b71075034e06988ab01a603341c9854b077a0eec25e859b0d5e192c4128267100e) (ReplayFast.packedGroup 6 0xb9465741c3838631d2657c1c108ed24e648d82fb13111126224893899530a3c12f4ca7895612640f24c9f836e065a649c41b083a0dd41604c1f983e31ba644c4ab093207941098219182d304e05f807b182525b6275896c84af14b429c81fb03f2095a51fc9571236253c04e80ef147d268e06189a299030dd418a4c7b89b60afc6d04c7585c611da057c2e1015d31c624b8d9a98d30b7c14f4c65897a150422c8d590b2d318e291852711f930461dc8b1794622abc0a18b168ca3150432844d989b215ac134499980b6017c1cd430589aa12741828504920f0b644cc460d896a18346884055841201541d649058ac6319247ec04b009e0e22473c3bd119e22bc1eb83c7111d233e26f88f911570ec443fc3a91689200e1de83448dab0d841b28ab28d3b02fc66545af809e360a13dc27b0d3a239c1e285af0d3a239c35d86d504f722ac483827b10fe13362b78bc684f7241c1ea8907120a000434e88e7021a32e43108225047232ec4ba88fd04f6233a0f7c4cd03dd1ade26786b68d3b0ef41e68c110d3a241c4018bad1209200e1e3880298231a742dd480387ae233a34ec2ed079e167c1d5852f0d391b0e09f8a208b5f304433885a5183a133c43f856111fa200c61588ce8b430f0419b86c3122e0a0c35d848b0b41121e2b08486875314bc1d485ae981f06446d042418ace0902331c4130972198c63745c38b860a0a23bc41b083211da35bc6b718c614546074c63980a144435b4595896a16520f7cc690302318c0f74273866e0f042b082729013368c4048d8f0b29015602a829898bb00046a44c5b838a1f4a62acc5510c5316644081c5115931560e2889298a701144be4c4f8786321a0b0c16102e531262ac8d60985f30bc4f44c458d5e07ca444c8b5038a22225e0c3bd178130ee1e980010b5d30de2ab8c339682301231bc38d0c6d30c644f852110d918de15681f3195e18da617cc5903e530a626a8314857b0af418a49f585da27d23ddc5570f86343c3dd4c0b87723302600cc1d11192ede45182bf197a342406d8c228d670edc5db85bf0d652fde67588e08c5f15843174bf1982216942458d1e969f16e45a74beb8b7231025f2c335055a0ed41ab45df817203a42ef461b8be6186a5f1c6a917663042320c5610c812f7e2638c1095972b2c2cb4bdb8786314a5ecc4bd18e12f462b185ea978f167c34e46678ac6199a5dfc1cb188634425b8c4db1abd2db63538b6797ee07ca5aec557168218ba1acc033006e0d625a9cc9b03e52d3e2698d40968b0f346444b418d762bbe2de81f28ca3156425a84591ac50dde25a83770ca2166a34ec001188105ae0b5869c874f0cdc08683a691f3167c00048a788b2115447c488d911a229a454c66f0b7e1b04420489989be0c52446c1f30d5230b457788990cde0f141e188a9111a2ce600083dc95ff131c6224af185b20b02577c1f30d522ecc17683cd077a0f5c1d5888d0a5e1aac45480010b550f6e17683db07552b2e60683ac9587030c541c07d022529f61e88d3894f328cc0a18ab294df099c2a3858094db0f04642497d833a25f2528c0ad1b3a364a524cb5114820d3c5a441bd93d20ab40de4a4788a610e2232c38b069e1192522c3c3190910a62148c59198128fe62a8be2942f0ba424a4a138a82033434d89ff978a16f45ec84850b291efe20c87be9003164440049f5865236e22d4c4bf0b5110ae2a7842a93d3153c5df49d1845236f21aac54706a90906112824118d125de1dd810e88a315ac228497587a615b42d9c5af17ca16ca4b8cca7060125ae233843891c70d2c52843478b720d1a232c2ff0642103a1a3c3d318610ae60e3827c838b0ae41de81c4866332a42cb41c585da0f34290800104ca151411281c507ae0d141d5810b066214bc2d588d9100e0e3434d8465178a0d1a15cc9710a8a0ae429080010a8a23c41ee8d49117e238c199838d082a11920e2c265047207144b549718a8a157419a897107660e924b8c5210002099411c83b512d709c45ba496984260a2a451c571114525961098d98832b07440ca4917978a305448b41118982135c088495389aa0c6249dc4c709d916a626885a8922f33941d348ff8a8e330a3ddc5431aa905ae0ac83bd05da0f3426a83290f760c540b5840691bb035445f469d865218aa32ec65d178e1a7246dc3c7117d229613282428d8719fc36186250b7e0cdc1e085a109120e9a42acb5b16be0bec4e844ad895a0812315c3bd10a914866e182250aba09942908613048618ac14b813d197219fc361814519f5228e15f8388912b029c2e34855879a1032429c1cf0409214641181090815208e20580110819113e268844e90331fec1e18c750ca520266d18cb08ff715741c683c3186d1f5e00e87d6874b08942c5810d07491fb61e18c53192a30da1d8c3db05da0ec42d547c984fa310c2cd428587860a1239bc7c9078e195439b47eb878e335a3f4c4b50b351f5e02d80d08f9b341435742418302188430982408f930f1c66a448d978a16f466d827c873b15146494285844a163419a810d073a0e9c249848d17a20a121cec225021a0e723e2c45908811f0e2ab86828f7f106c23889ba85e715cc17947bd899e071c69247bb87ae046c5e44435897e10d21b4c55b071a0ccc32a864b06d232cc34847b18446331412e47378d7a19c2390c14115fd)) (q (ReplayFast.packedGroup 6 0x144a7800b028204fc4c7830d12450016005809312ae001449880071246051c4c783ed1325002e005898d000a24c4006894f023a24e2006c09312ae026400289310076003204cc00b0371024e005898d000a24c4094819d12710036006813f127a248c0258c1280170014498812d12ae04844a781410016263a007c52d0a6e012c0278384801b0014498813d0286253c491800780920302002c0070009002e1f18992800f02644b981ab034e259c0eb895e800b002c04c897301e2001449e80b9001a246c00780cf0346001a007c09912e608c40ef895e801b001449e80b90086002c4c4809912e603c4019890d0942106424c80a1000e033c118895f03ae2fbc381896712c2349c4c882cd0a1208f427588730bfa220417a81ed03d2198a003c0b90086262404c897301e200cc20d841d0bba17842f285cb05860b34163898705820d6c06b8239047a33044b040058016262404c897301e200cc05d80050bc2003400389230082171c2f7800f12be08c4639400f8016262400680bb000e248c04c81d712ce01044b980f1006610645f7870312c207ac4c840078016262400680050bc202ec025809912e603c401984190126259c003895f007a268c4a78bef0e0625844c881df02e6246c2e980c8800f00142f0800b1312003405d809912e603c40198231019e001c0078c4c8127012c04c897301e2075c4af823117fa033c4a780b71346018c6cb825701b9003604c897301e2024c053809b014202944b389231236255c006807b12c207e404840058016068c00240cb836607e460b40058016262405d809912e603c401984a10932172c02380450082261c4b08923000a01cc16c82db182e262c4c881f90afa259c28484eb04f50016019800b131202ec04c897301e2172c0238987000a175c649898b069a26340458139123502ee16182d1058e17e44c5400b813225cc0ce8957198a002c4a780bb013225cc07880cb019e17842f981d712be106c20f897f0cf234344b040cb8016253c04c8973038603c406580330a5a14dc29c853308321494118895f007a075c3818c7717de077c4b3899112c2246c04f804517ba17542e485e3059e261c1858086801705dc005809d012e246c491803900920c344d1898f028a24f2005c09912e603c4019841b083e0a4c4bf896703ae048c33c895f12362584118815f0016314a0e1c4190836066c0d781ab1322259c28082e308e902664c9809907fe0fe44c5834d13190676202899282ef04644ab413183f63272064c09f17b902660ce89670192258401980450346067c04c895701de26240bb826d0c89026604c81a30ba6070c48d8131131a0d3466141c381122f744a78939023626320cec1db006603244b082a512be06740bb8045038628fc49c81271319070e0978133037324e44c641a3931202840528cca82ef0b0c12f409981320326659824712fd02664b081d9127a03a40d18033008a070c2e381b90132246c04f809d12ce1a544ab4099807225840ec893d01d2068c01980450386171c06585370a7225fc0bb8967014602644ab8923009201ec08b80c8838724f4161825f03860c244c8425f8832106c2f341d983b2097c4b341d9837203f425584a1040e17b410280e30c3225840cf80450066106420d861b12ae03bc0ec461b81fa06e425584a1040e17b410280e30c3225840cf8045006614b41e8861b13162f54079830b0b8e0b444c4461b87a2128425484011901186629680a7014626244ab830d061610045ea45ed92fe06e414441d98b8e0b0c0ec45e79ae20b32136c4190836139427584711321097e07e8ddd037306e4124897e8347067c0d1896717da26420ecc2cf1ae226420dcc23912c201142f380330a5a14e449e825f01d202e406b817712ce067c0ec898f04da06e4491814312ad09b60dc89570146171c1868989062225120ecc35b083610741b1836713162bc44c341b987d60fbc4c5898905a222520bbc177124602b40fd8c9d129e052c4c783d5051d05de0a1814f12ae263c1f8899282e701140d185c6801b00340f3817304720a244bf4173999206e44af815f0342333c136861b02e500364c9800d01ea03dc4ab8403131500362f681770c320684022897d03b2246c01885c70b8a174c2fb8183001a022a4bec04512be26ac0af8c9682ef05dc11c823d0d3a24f230cc41908360b0c4c98cc70c3224f44c882cd06130b2c4c383090616263c0a78922928b0b1c4c3417783ae05dc11e893d1262257c11880f1128a01142f6899312fa186620c841b05860b3c6638990859f0b0c16782cb0bf3324c4c34177926203c44a281a102fe01144af815f0462060c2fc85f70bde18640bb826d0bda2fb42e284611321333e0dc895f0462335a664cbed132215f4661c98b0806264a5f6c41908362fb44c945ed834233444af815f199e259c66985ed12ae17dc6618183127a098466480bf018624c44a78bfd0bc217cc6864cc9847208f4664893c8bdb334c4ab85ed19a2257c0af8c9919af04ac4984cd3813a076c48d4cd183ae259c667c0a3013e332e4ab812f1235331e0e084ff08e9331614989669987068411e8182981b115c22a827a925f13bc6068594925b24bc149892c818300ec20f841d00fa03040174cc18836107c0db8198859f0b3c16a898a82ef257c0bb89609967106c20f8d6c98eb) (q (ReplayFast.packedGroup 6 0x270417d8a9680ab19bc6a289e8807f057c0d9403b86e6220a00cc5570abe238200bcb0705262d8a00ac54b076e320c0a8401384da005400987a10f6612d400c86e7002e082426e86b10d521ad43348c2d0b820eb4190829902a60004122862b0ee500e60938b548027006400986e10072082401d403d896a34ca009c017007600e400c806300ca082413382790dc6137435486b5179a17043658223003201840098091052e09fc0a0813f07aa286a01dc0150e5e005c00a879b00321b7425e8d328073005401d879b00321b8c0308065043a005c0318039002600fc04883d504f21e9c13384b716762cdc4e68a0f05f2051c02a403b802e00640308065002a0874136806304f200ec13d826700022cf201dc0170032137435a85c10076105c370403b802e13743548bcd0d0a36bc00b82670e69005e136870d07aa00ec00b8bb0807709b40004017802a1bf400c86c504da1c3400b806500ce15ac2b781970df21c0423c8b330dd5005600a8701002a1c1c01e8d11002a00ec357864b04da1c3434883470de500f600a84bd0e0d00ee00a8701002a1c1c229803d0dea12e4136870d00321b1422b86f908a20adc637803b0d5e1aa42bb857d0caa2f343788bbf0572147c1b682328077005401e86f504da1c342698707183e081c26085b90a0d0056136801900c60184032806704f2005437387b30076114c01e80e1189500ee13687b30f5a099c2a682c30f12097c01d42c384da1ecc00c86e701c331bc3548bcd0d0a1cfa01dc26d0f5a1ecc01d803f0f3215642c080010d362da452585bd06a2165a01ec03d007e038200ac03d007e0054070806500c609e416182c700321b84165877e802b0194031827905860b1c2298015059a1dfa00ac0190dc2018c00a8017007a00fc03284bf04be10f40cb87910a4614a4219872304b60d1c06f42cd80320b1c37082cb98de1aa45e686850e690b1e13385b9068e00ec525803f16d2018c033839b069e2dba161c7a704ce006437184c10e7216e41618c5f040e36a2161c7a700321b8c39c86850c4216e422982c307ba1d5a161c64b0a8e099c3e742b384ce2de20f7c1c703dd09b613687a704da1ce42ab82b304da1ef41118706856709b400c86e28543071c35b425f897e097a136c54b003209b43708bd90e6909b65ae80190d961244362425f807a00fc4b5424796ce19ba119cceb0de5038625f84388033038412382a10b3e018c01f806500ce319c2dd82b30032130c12f847b055a30bc22b878d02d209dc38e826516d1006663382b301c2167c12385bb039e0a842a085570b12018c0308039007a019403381e5040e08cc12f847b18de1aa435a8bb30b8209b438e801902d230fc3c6423380c600ec01e803f00ca10e422982790dfa099c525858112f62da4590822f04650ace07082470c1a0a82152c4c7096a143a150c24703e6319c13d80e100c6018403280670d522ecc613872300322f7a123c06300c200ec01f806500ce1e9c123801905420e343ab83d1054a1db41de82b306960d3452742b3807600fc52b834f17310a963d3806500c6018403382470032038433785bf0d821f0c633879a85430194031806100ce091c00c87a70a8a03842ab803d007e319c3cd87c30f761af43c2864b0986291c2bf4247848e1e9a13ac2e907721872021c043192109b6132829484bf319c3bd4257896a1672126c14d029229d20f6ca070296279a070c00100ca018c030806701c207b400c87ad0e1a09e4133803b007e292c5b48b7706a20d3c5ba83df16dd0386070800109c20054009887f0225038600085b101c21cd43918c8d0eaa25dc3d340e18b62018c0338c8d073603840e2824c81c3018c00a80e1007600fc388872b0aba0e3406a8a3915320d4455483bd048e1fb4396424d807600fc3888715071a2b7c5cb8a5506a21a4c1de810d0e2d091e39281c50e7108ce34c83490b9d07b639487ad038a1cfa0f5cc9b0b09070e2a7861483732d4c348401983860bb45e081c31aee35d40dc807501be07ac1de83bf08e61d6c1768591007a00fc1d783ab0a4e14ec297801906521e840f68c7f0f3208cc21d8789055a11545c88367153908ce23a84c3046507b60b4879d1afa000408c840a8033138c00c8315058205a43ce8d7d0002101a0f5c3c705da138c1df8b45077a14dc1d781cf17ce1d5c25884c30776152c3a48c21185e000c3a741d9896a30820e1c1b900ea0efc23981c30ee60f1c3a28c2b0ec2157c265876d180a1aec2de8bbb0ed1070e0dc8075078a0efc239873f065a1c320dcc3bf08e6012c024804f175e06e418b8bcf05da12743bb8743078604343ae85750712318c19482a11ad61e8c3d78ddb0f1506e60278baf0092012c1df84e3179e0bb45eb8c7d093a081c0dc857507120a841df8c63009e012418b83c5065235ac3b2876b0d0e1d7a0dcc3c7078a1d1a0d9cc991a522ff20d1c1e3027506762b78c4082ef12ec6a14173858e172a098c2cb0b950476056813081bb106420d845d08b21de2053c0a7132d033e47c85ba818312a42508318800b030400240c9935a322c4cd40c18832107415940bb8942106424c841b08e232bc28540b7849a32ca053c9a706ca250a04dc33306ad026625c854916f9024e4dd896d1349003613a800d06c20d8c49f400d932a0d9c4a0400b85b2324a002c09312ae) (ReplayFast.packedGroup 6 0x4844eb82f713b5048617d82fd172502060cc847a8023139447c83d5197602040818d390b6a137c03685dd00220e6c22f82dd120e0bbc04881fb040a04841fb8454840b208c094850683ff07fc2f18141028a29920ffcabd14e6052c58a41db83b62b0453b814b1631076e2ff813d02822aca058c4dd19362ee2040c8f907aa179c04081db0161078e0a3814513e102c6102808101620fcc47c83d51976139409285dd08a902c61ea88f9176214b426f85b5041a020410280b10b1e093c0f181fe849f020409188f907aa0814303420d91f20f542068205825e0202058c0b10819065e2a6861481e3327409d40b594ee2c640a78a08810323e427280f10102220c2d88584810303c410382f511f20f5465d84e5176216d426f852f0ade020419082e107e602d45e581970d1e04ec0858113003a0ddc5008a7b0a96165430a86a9091613145e682811119065e0fd82888103117c0fd85ad19fe0202078c4e508c60fcc17a88f907aa32ec2c78bb10b6a137c291852d0656065c18385dd10a204ec64e8201067e360412781d5040a116c01485ef041a0eec078420596f22c6c5ac41ff83fe01fa0cbc46307e60f5447c8bb10a5e0f6c2b785b505ea32ec2eb813b067e00941448af1032e2f5c102461b839e0812231c3d511f2118c2f3c6311105118e47c83d5197613942ee88f905ea186c1ea85e7024e118a30dc8f905ea18661ea840c85eb041c1cd82dd11f20fdc200850681e32dd45938a59166203c417a4615896a36442ca460783da09342ffca6b028a2b9a2c1c583156d066617d82f7138d065e0cc85b1032d027604b809d137913ae2758b588a1f149429c8537010d13ae594843f169506560ca81b103c9019e0338ae288ab179c22a813d0a1e15742758ab48bf32c1c6528ad88be704fc51145ef96aa29041a88b488a87150c2f789fd028629aa20fcb23083e294a2f7c13f027a27c22f6ca3d0526292a2aec55d158d179e5f08af68bc72b8409e8aac8baf01cc2eb406d80da01a41cd45dd85ca11e42ebc06f073516162d68cff07350cfe19f857e84bf097c5af44638b0a118c27585838b06051409e8ac48b97070423a45af84a206620eac1d519690bd611882f48b4335dc6ba8112840b1384102459d96022cfc1498b5a883f08c45b542c183b604ea108c4b51ab21372014c8a71bc623d2012c025005101466bf8051083d02060568475042202440138081058222622c4c367062915fe0138dee88c7118c09e81411561118e534814515c9117e18b82d90b11116e22f846308b623ca0d3c57f034e06bc59240298052044a2c2c585027a05045524599828e27922c4c4df05d70c6c18b82eb0581161656d814514c5160e52e814114fd160609e814515ad14f6543814114bd020e041802e883f107c29e457f963e06a45b9457795ee28540a18a808abb2bdc09e8a808a9f288c5838143152911d602484748a872b04504814914ed14a60ac815b00e9147e25a8541125d145e0a58b568a2b31bc2a48d208a1f2b74588813d154d05760ae8182817302e406b4131808e04c20cfcb2b033e2cf21d5c0ff075507ae2a0826703d63442126c1ed049a04f40a089ee83db143c12681ec8a1f27cc52d814f157d141e283850f13c20bdc4ec450f85f20bec5cd4507972a277417e8ba48a03069c0d58b1c89e30f542da44e7821a30b45e6885f176912c622c8c48895f0b540d7857d0cb1008e0118090818f031c6b244ad8b0e1ec2070c2230a9a0382126c13f049911ee58482fd139111d6056807488e70cac1938074863f127424b8049009e0c7a22bc54f0aa620fa22acac715ba13ac574445194ce050c4fd41ff83fe0c1c257444189aa03ea21dc54d0ccd10e62ab8a6e88672ffc2ce43838652103a13ec22304f90d762ad867d0c960e0c220835d0afd098e131855d0b0510c660d88c0882f158c1128dc31b461aa42ce4385879a0df21bfc1d11b1106560e7819484ff00c404f85ca8323147c13f418b831611ac303401399d631ec0db8191057e15cc26d8269070a0dfc45180db01fe0d9c009831e87b312d42ce83af8d621aa435a85ff179a0f621abc58b142d08de60286bb178a16f42cb85150b3102be3d2823706ae02bc3b383bd0f56137c5e5834500020ea2057c0af0f490d5e1ab80af0ecd0d5e265855f077a1ccc60286bb178a16f4273868a806f00c401b83b505d212dc4b88356875b12b4218409b8a96026c3238c44813700dc01983bb013508de11b879486af0cd43354237897a00d401b80330a960eec2cd86af0c8e182c1ab851f046e1bda057c54b076e0cd4335864d0c7e00c401b84bd1291004e00980ae8757004c2d7438580262eda1bec0130a2d074e00981d2865f004c19743778026311a042c01301090db6009837c8677004c19d40878026021a059c01301650d9e0098c22805f004c0174075802601d21b0c2f913890d265f18594863312f45654173808e05ca184c5610b410bd601a8c5285c7167c61d42cf8aba2292166c54510090b2e2cf8c5c858f153c5f241bd897606f2161c54106ed09561ad8254857315c45b842b78a8e13c20fbc58b03ed09b62a18d3a84bf1a945a14233855a00120d9c01305ca07046284173814a05ca0afc5bd178a088c12e848504f903862b0880880cf2abc0a48a3080cb15c4134406393962c3c17c8b0a80c3))))) (q (q (q (ReplayFast.packedGroup 6 0x4b460e8866833f23bc1c686510fd2239435784db06d219542b98cd510dd05e624f84a70a0905964358417113904e626b896481bb316413d40b7816e037209bc8eb0786234a096c4171801037646c83c311e1024e2d28ce119f6024a060c1ad01820322065c3c5000d03262a087e90d5e192c3588669096a161c26284590ca20b0c16e86230c7a0d741c781a102c903062a087e90d5e192c2c384c508b208ec16140bb898e2f8c12b40b7878a236a053c4c50f8902560b4888c801b05e4006858108c1024e2b087e48113022404982811575024e0a0814713ed02261a48b04810f2bd448540518cf219f201fc305062d00a610b824c801f0c842f7400d8282179a005c0890129001e1dc85130d0614441748519199a0e7a002c007000a002c014800b001a001c0948476801b001c00282fd09121014490400b801e0014006800b133e0324002800d134e1a5400340298806100434d400f800e100c028400b800e101402840078a5a14dc003800b001e0f9c014400f800a106400783bb055a1e1a007c00f033e013c026804b001a106c4d98963132e029c21f402991fa2662005c03f000f002c003802906520ffc05d4029800e002c1ff80508017001c002841b083a021c04980c106e22bc416c800b073202dc250849906ee00a410d8508818312a425083150126128424c800707d2141404380bb80521efa049c087000a02dc00382e50836106463a8d71010e00141a8892d026a1222043c00d000e256c04389b11252002c0a28942810f00341f489b6800f021c1948007000a0d2c04940b785ee2562049c2f71339001e0438329001a256c04384a109321024003809300e20b6c28480bb016e250c05f8d86816f003405b40bb801a256c05d8311124a050c4a180c31b0d024e29685390a66106c29283d118fd001e006895b01262fcc0068943027a254400380c081930be448f40bb801a0b02014c41908360eec0144087819e021a05bc13d02862544003892481270034002834f134d021e002868f00a300344db403f8092013c060400d807e013c025852d0a6e014447e89990019014601f819f009e012c02f841907c60f7c1f080bb001e014406580c901ba08cc3c14051801e067c027804b0832106c3a9877d0f1e3034064403f826e00fc1f983f900a100fe09c803f07ea1a8a01fc03f07fa04b4028403f826e00fa028c005054e112201fc05103ae049c09c86a307c6021c06785b9000a084c644803f0a1e0a3c05b408780a204e409386a307c6021c2dc8092816f260c0a0894a812702dc296853904260d046548270810f06fc29684a10a6e14e429985250b7616dc68b892b010d014609c8051094212ac24c81e50e06142406740518942106424c841b0a16024c2388051194d1a8e00289a505f22482049c4a10832126420d850b08e2024c3a5827a8d370bdc4d2400d801a032a34ac129069f0d3c49a468f869626ba23bc4770009143e17c895880a30014153852d0a6e14cc20c85250376014223bc34b06a224ca065c00508320ab43a640b78a5a14cc02680cb016e143a1d6c4e3075910fe21f8750833f017c02e8476813b02740cf468b883616441768d068c5718ac4504687965e2d1a223c447193d17be2f782d3174d198e33188348d0b116422e87f48cfb203c132882e8cf3098413388608cd722340e288148cc720840e2881084c7151c131461d8c3a204413288348a3f158428f464d8a821534417458988e6162230ec2670c39147e2b1851e8c63216c0e288bc8c5723bc0e2886e8c3b20d4130886a8c0f315446a4029805223da15dc4690575147e2ab8860859f1504167435f9036148442342cf844a284c18189ff06be1844167423b8c7a08ec1ae44fd85ba2232184c223061113de0bf8852895b116428f42f38a9a12b215dc2bb05e5129626b82131b8d11be24e84a50a090c16182895282f305e458244618bce2aea04ec1a103562ca204ac09d012a2822171c46f08da01d2155c46105560b8a0fac30709fa13dc0fa45ff893a1294284414994422b5c0a48a928bdf0b541688ba282f305e42c0c58114c1179e0a58a7082f304f4549416d82f205b22f1ca211526050c58245c38a9a088c2e1453586a22952295cba9155e0d945ce42598a5614d412c45dd828628622dac1c510f916b62a08cec8b33152c2ca4585898230922bfc49d094a142a28ac86f038a2282244c00505fa0bdc48e40bb8942126405d850485e32ab41788ae0810700942bf80c301050b8617282e10a1111ee5818a91027a2b52232c8ed186223c2231c15f0c5a18ca22dc889121511561e28454842f01240278316842b085410b80748437086410d807488ab1ae435986bb09122102228c4d51bd20c521bbc947028a26e201fc9191222243c489803f12290d263618ad6867f0c5c1ba80b4849f28141278aad028628ba140c14d140509361b386a283db09340f68451028a16620f7c28112a9078e10481ee816b02d40f18a7885eb131c1a441d3877a074a15cc01305710936085824c85c712e428a40e98ada0b8a05cc0e901710bbe1a6846485bb131463241d38b22074a14fca9115aa052c5c44281930a05044a6424f828a051c4f6420d808e0104513420585ba0a7a00bc017168d04860908ba113be0be45cc4199957e2bf451d8aeb007e2bb2040c4030275018e04080628243) (ReplayFast.packedGroup 6 0xbe57b801782a6005c2ae802f0246273a017c017150205145ab81530aee15740938b55061a040200bc03b002e2d5c0a08ac702a6049c205401780762d4400b8ac717e600bc52040178076005c1bc8b4b06f60d6c05f813f142a2d1c6c28b3d008e00e45f98a40807304fc50a8b5101d600e41b54047967a066c04e81af0a02059c2d7820104a22d642228ca28073029401982c9008e05cc32c85e104ce1a8200bc017169a0c3401d8b511a72290450a813f158e00be093802d869a2d5200bc0bf01be039401d802f004e00b401c80a501fa34e4520803300d201bc075815301220c445d780710b5e005a038cb4b008e2ebc0f38b5105a201bc0388239165202742e6869f0bf613940c3847909d500be5a3803b16a20b4405280bf01be03f469c8a41006601a40728239009603ac1288b29013a01142e685c90bf617540178039942a04fc5638123139e0bec01c402f805e01ec03e89cf17ba2b1a017c091005e079c0ae40bf8076012c0758153005602fc0618a41158e00cc09f8a15168e0dbc1868311169a2d2c1e88d1b01ea038c128809d0822001c272869e81eb01c41578a48807703ac07a8125168e2cf46b7863500762b1c05f8251027e290404e8a15006625bc189830d06220c3c5a68b4b02e617845fe81d516390dbe052836b861a2d32092c0ff16ae051c0a08a15158e030c679836f06d604941eb8a8286d72d5c0a38a1502822b1c03e89cf0226049c6048b55060e040617d8b4c81eb2d1c68d8b6506e62b1c0a08b5681d703d407580ef167a2a0452080bf02010da62ee8a8486bb03dc2574299853223c21acc78700aa1dba1abc7470d661d721a8c04b0a850d3e506823d13e1090e121857b06d50d2626f83b107520f6a196c3dd07aa004418c431b8652186218cc12d08150b761d7859485830f1c4038d0f19f50646096840881a7012c63c40c1979a04340c884e68177001c2044093844615343e684dc804b009460687fd08ba1ffa012c7f90d0a1fda001c2c1033a000a011c54b190a2242001c2c10046001c1ef83f3077a000c58c83b3004a02ec1d9827b097a16b2012c3b30632306409386af0d522b9c32a865b027a230415488ee800701b41c5800305ba0af2001c3b3026e000c1e383c5098e30dc45e4003826e152c3f486b10d5e1aa43348647185a2f341ac8025107623044778775018206e400188e4804b034c45040238766008c1de8025077e0cb41478c190d522ecc0498b87097a0c6a196c02507c2129218dc319086623041c688ee8633091c45040258706008e1de83f307be0b04252828f00da13541828dcd0046009464e831718e2111c630430585ca11bc4834023851e003404480231b750b76036822b1b76008c18b42db89aa0c6a160c12d07be220c09381da857b0b040ed4137826e0f141e388ba83b32e345838145152906b609381ec832721b447681c5113d059625f82e30a0904b6003812d0b720ca416d412d825a116c09683bd02ca21b41e2866f0b7e1b0467d888482cb064c1e28164832704b41de8464831f0d9c15e802e82cb158c65b412d825a059400082711ba22db4390824682cb04b41de862a825b0ecc1de8007025a0ecc2fa833507422f4442b412d8a9605942ab8c3308fa133c2d6859b03b21aa41948bb3077e0f1c09681ad1aae306c15f80c9867a063c014409b913609ec0e28868800f001c0c9809b11f206741de83dd10da237445f88ed071a09945558d5b16dd026e003859f05ba064c003859f0136000410f83bd07ba22ec129827a8137001c2cf80010326001c1de83b307ba152c18c81e7035a0ccc04d83d51a92103c190830506060324435431987aa103c19087e90d5e192c18c87e10fde089c3e540c98e320324433430589fa22720ecc7cb18b61fba0c9c0070b3e064c0ec42dd800206720ecc001033a167c59c8607078619bc32f86130caa076442c832d103507663fd8cf9108d064e00388f9000e0f740ec819d043e09ec0e28193111d094e5a9822683b30ecc1ee8b6d048e04341df83c31976103c448888d06420b720c9cbdb192a1fea003c3bd000e064c47888ed113e124441b41938b76064a0cfcc2f116d064e0c98007077a0ecc0cf84bd0a9607cc35786a91842192c5d988df0d5622ec1e88ceb18360afc2078453036e0e0423980d9043e36ac13d419f8326001c1de83b30a961fa43548bb30d6219a425a84c715fe2f7c1df840f064213b422987e90d522ecc12981d917ee22f20c9c001077a001c45088eb07660f643f9862b11de067c207832105ba23940c9816908a606e4218419f877a0ecc1e883bf0a96067c460424989b632f46ab82bf181e0cf41b340078b760ecc1248007066a0bbc1d088ac85df0f1417c4007897a0f1400385ad04f509261828249053322d4196884a849312f4174834f097a0ba41a484bd05d220ac26e824716da1ac435a83bf0216050431f85c103b62c4c14c8b0704922fcc17785ec802b04342a582230b36005435484930c010c1622d828d060a091a1a7c8af0693043400a430596da050458342f9898e22a216dc3d5081d0b660e38cdd0a3a0d5a160cc9d016900160028dc883eb00140fa4281800a1612041c0050105075600281d4818f00140634257800a2942126c005100108ee00285d88467001468e407f800a01fa10dc4b5127506b6318888a825b)) (q (ReplayFast.packedGroup 6 0x2c2944065801611ca02fc00b0709017600581b280b7002c1be40598016074a027c00b065d013600580848097002c1b6404980160cea021c00b016500fe00583668043002c03a401f8a8212d42cd86af0c961ac433485a7082a131422c82c30ca21564311863d003a007c27680f705ce367c24a85f703d2058c0c1401d898a11640538d5d09d9006e0a28a028017006c005803f0092012c0108759003a010c02683fb0776019a010c00b007e012402580210182012401f800b009e012c1c0840103d900861ff83ed01a50076024804b080a0fb40f6401b8086002c01f801b07f6013200dc03f0086007400d856100160134200840500420eec052404d8092012c0f64043801600fc1f680be80431b5c3b7401d9006002e00e800b07760ecc3ac83d7076a1dba005c00b00420d6c085801b0b3e013c0268049063e2f5c5a2824d0d1614ec297828f0d1a0f1c0268b2d0172187c032402180b6016402e805f0b41002e1e6801d07a2010c01f83ed07de0f9c010805f055e013c024804b00162c340a18aab06962a7a021c747076e1d6200ec01d007e0fbc00e8043007e012402583ed162d010e1f0803e803b00740258049049e00fc024804b07f202d200ec03f0042017c08a811b0802101415786928037000405480bd09b2016c00e801b009601740ce826f00861e5c467879f0e4e1cec384876f03c609843728c8d02261d6408680d514bd010e05e819d09b2010c3c7871f0e621bfc13082410dbe32343a982cf04f5010e05e803f06420674021805d00b609bc4ba80c501ae1b1c364828918d5035e02680490c35031626c804b040e07740eb80c501ae1d4437d826101aa2a2206bc4d900ba131425686150a7e15245de8782818b1c7c38d86ef098a065a05fc3ef017d03061f78542817f01241a840bd865200fa054c03f017e0f9c1f087b7017a0eec05480a50eb902fe05e8049009602d205ec03f08020fbc069875d009e012c05e86d515420d8c5cf40bd8092002c01f804b07de1004555814f175502a6024804b079630443bb40a5809e012c295403f807e02a406080bd017e029205ec03f0152030405e8217077e2d045ef40a5809e01243bb80a5048d030605e87b7042e02fc1df82f90edd02fe1e68216817b1e7c3d18217079a0f443b286410ea502e6372879703021c9a054c3d5042d00fe01f8049009e02961df831680cb223438981810d9900fe01f821700ca0f5405287ae80cb085c1ea87b6807f019410b8049009e00fc229895305da02a43d482470ed502a667d86bb182a02a435e864b0d2202e2054c66f0edd019605480bd042e019400083bf187e1aec60a804f00920f341e8879f0ede1d644a982e71ace043439d40bd81521ea410b83d100ca00041df8c3f0d7a192c35f866908b202f425b8622817b013c0268049040e0eb434882090da102a610b806500020efc61f80a901730efc1e683d10a261d1a054c21700ca0004265855f04ea12f41e6876b0a8232c2052c3bf079a0f443bb8c870eb9019610b80a9000216e41f883e907c6016c027804d00ba02e4052844f09a2119c13b845309fe01941df804f009a0084024804b00be0f344a983ad05620b9c14883590b3a097c1ab82f7151502e63c98797079a0f442a0876314da1d42054c21707aa16ea052c04f009a13446d0404389ca016402e81e70412010a047cab90a7a051409e8acc802715c426d8c1b19d6004c13481b705ca0e64052847300ea31b418a808f015202b424e8194814b004c67582e5183606dc2b884db04d20e64674847300ea0c5418b8c69093a023c15c81b10a4e10f2009cceb183606dc2b884db04d23424009833d0732162204fcceb183606dc06980d908e6092204ec26504c200c203dc295070e2eea038c4530c1d01be1fa812c80d3154c135404789be03a201dc54b077615843f54031908e011c41a83bd00d2212401883cd007500c61e38030807700ec5d64069808e20d41de803b0691011e41380471092043403480c10d5233bc1db83a280d300ec1e183dd105d011e41383b70d9d00ee413803b106a1974000403b8002209c42384bd0e0a164c15081d30f8100c61eb882e805f2b3c0a08b76803f06ac0d784ee802f2c1c2f98ad88017002c50e805b00ba09e2005c04d009627c41a78047002e002c01d89e2801704d44de8031009e28a4010805f003e002c01782c5055e2892017c047009a012c50689f101da00bc05e811f13f9007e4de8047009a012c1a78a0d034227c407680c5022a27f40a580bd1466035c2f283ef07d628ac51682d10639005e0348a0b03be007c0348a0b008e0134025834f141a06844f880ed009e28a406289bd00621f5c4f180b90bd2075c00b809f04fe04c41628a3502fa2892034c04b0462278c095811f0a85011e02589f1009e28a41b28a2d06b62662021c21d002d00ee2ef80b8805f068411e8042805b11bc6144017805e00b45a88401169a005c5aa812f00dd00e641683c7107100b601d8a81005a290469c802d00722902016c02d002f005c0998af6807700bc0238ac700760f9428b403b80762d540348a41169a04a4037c2fb139d01a65aa8047158e0d345a883eb0a2d011e01d8b4d022e273c17d811b16a900ee1f78b5708022d441fd8b55069a29040a58115158d00e601c8bf3150100e600b8af7022a2b1c0a583d116ad) (q (ReplayFast.packedGroup 6 0xc0a008c011028600c40a481c5101e206c01d80f311f2310429180d880230524018803b01e6050c0e288170022203c47c838d0dda1ba440d858d07aa137c1658bab0cd60f0c00f866307660d220a4c149104a00c401d80f30286004440f838d101a23e412a80b28293050c40f8031007603cc47c8149078605ac3314149806220340a1881f01aa0aa432985bd03e620a20a1c031007603cc2b688f907a616ca01dc031007620340a18737103d050e018803b1052155c0a1403b8062155c1af803b028717ac1518662807700c41af85210076203a079c82b038a207206cc1f30d5e192c32383bb037218dc166822708a60a9c21a80f28193036460d82bf07a2032209fc9010b6a223209bc009107d04d627280ce82631fcc41e8514813715bc04d40d381a61a4c29a8b9681830f1c1e280c0812b0254038412d99e634e409d4125878a33d208fc54b1489046e0868308822f156c19b8609006d0456696840a817f074411480be8227307403788de820315042c6847f17a6344207ec0b100e103ee1a284091ad203ea07bc14b029a27b207ac21317d103ce07a80f310f103d607a887301ee0d1c42e40f790ee21d42c380f510e603cc43c85b90ab615041c68333189e21941e78cbb10e2105425e83bb0b361abc1aa881281eb03dc07a83d510f103de07a800110ea03d443c84e5197621c4238845910ea204c13882b281eb03d443b40f390ea03cc2ab8865078a120443b40f381e621da07ac0f301962192079c3bd07ae217401dc4bd007502f6085861e80270f440378c1b057e004c36d8317070234c405e40ed8d2e24ac0fd84c104ad03ae1468c3d051d03964fc814f14c9038e5c4814f143d035e4738136800f001c20840d38d260d3447140cd8822015c20740c1877e02dc06680d70652038c06988b901820aec0c5807481c7000c20640d7816e230409b88bd0aae035a060c0c11179035e06b88c08183030446040cd819a16ea06bcb41180d033605b88c1097a034c45c80cd0fc20a8444540d3816e230445e8541097a2df2066c329019a084c2d440cd816e230445e819f08a605a4060c85b0a42222a043c3f307f6001a02bc3d5019a03041f283df000e0ef41f183bf11e219bc32f864b12160f4404388d900ae23ec14381fc819b0f941f180cc81830f941f180c1019b0f4400140c1877a03041f283df07c60efc1e888bf0ac20ef447685a5071a1af40938b130caa2b7c09e82a881830f941f183d100061b5c2ab856111a902e60ce828880ff135403f40398b3e00e2059c19d017102862dc831a80bb0744060400b87fa002a026c05d009a101a045ca9515b2052c5c6407983f2365a02ac14900aa05340a589ea80ab27dc0a78a60806b29bc64d8bba8013033401a88b500121cf43a08054806b13e435486490c7600240598425019a05c42118035044615441748077066a0ed44a480d306a60bfc05082d50f6a171c2e98bdd011601e430b40b389f219b421540778772306202ac3b5055a12ec17485510b362db435886af0ce618fc323842b06023654069817100ee0b4c0508c56802b0edc00a403787860e9a004c0550786162c06680d7066a06f402a83b5038615441748177014227a43368c2d0d4e19d432782c701a601dc31c86890cee17041c58321077e00dc27280e301662f742e885d30792002428d822f01c900260a982d10966154420985cf0af2109c14d84e904161a042e3800903990396116826c81c70cd40de83b503861544174817701420b444f4866d185a1a9c33a864f01a601dc1ca86570ba6022a06cc3d10026355a06bc0cd13d206f43368c2d0d4e0ed419a81c305d215440bb82d101422f742ed86290649033621082e9076a115c06681bd13d205dc050866d0cea30b432786a7058e034c03b8d030d41033606b86b10199035e25d83b5055a0ba4339863f08560bfc4a481a901420b4c06b80791a56058206bc2ad097618fc4a482e9076a0bfc050842108ae1c2c38781f7064a1914321884b0ba6034c3248c2d17ba0542069c335076a0ab416380f306a50336605884a80730f1401c40c58a9a2912058c59f0002008e01184e11155008e062889d016222c41e1835b0045031605885b1018a033440c8858819b031462780b0818b02c42d8884f04a6227a058c0b1191a224a058c1f30b62323442688910a821abc35486b50c9630b42e080cd071602c405d81530c66207a058c3bf079e19bc44540718fb601c43e887b904ce201c34c80c500021f7c0588d49111902c63ed80710fa2031400080b10fa60cdc2c587df0f72105415b819d0f8d02c606287df0fb61ee413380710fa2156c1e787dd0b0e0ccc000838d100e32ec0588699111a1f6420a8b4f056e15bc3e340c580e21f443ed87b904ce0b02038c7dd0fb60314038860d0fb1031602387de80e3034c3ea80c506b62d143e98c0b0d6219cc03887da81a703140698b450fa5034e1a387df0da6223425e87db0a820ee461040c58fb60d1c3ef8557067217ac3e94071873a01c461740c1831205b205fc17b06fe27440c48bbc809301241c4409f8a9a07c2037c2bf07a2004c04f838080270f4415f80128017002c03740bd8016064205dc00b063102e6005832c8167002c05d40a98016063a053c00b02c9001e00580068007002c00140a580160b8a041c00b01050216005821480eb) (ReplayFast.packedGroup 6 0x7e09a8090802b02740308a7b0a9600441338857003e088c00a805102861872030c0610c3a374422a8a7a805303bc01440a3814600a2034c069005103ce0798028827304e401440f581ea00a203fc07f005105e60bc8028810f1394043405d89ca0172016c02d005102860508028814f029c014418185b600a202cc059005105f6252802882f725a4014417788de00a2052c0a5005105d60fa802882e717fc01441718afe00a20b7c28100510216042802882db0b84014416b9b8e00a20b4c4510051059e6368028822304440144165868e00a20b1caf30051058611d8028809f013c014415d9b3200a20a8c1fd0051053e6308028829b2fd40144117986a00a2089c4670051042e2368028820f11ac014410188d200a206ec4ff0051036627d802881af13d401440cf89e600a2064c4d5005103062698028817f130401440bd897e00a2054c2130051026e281802881230ca40144077843200a2039c505005101ae286802880c30a8c0288dd1079a01841e38291171a002c067806981920d1403e89f480c30a8c28f805114f6152c1e3806101e60a94014406185da164411d80ce80bb130c05f405989aa0c12025c59f018100be47c8c8c805300bc030805d0052012c355402f80c200bc02c805d0052115445d405980c201740178059111e158406b802900b72d042d2405980b20ef4030805d078e01ac014405980520eec030805d005e01a43f180730052152c2cb86a917662f345f88c1d077e232402d805902d210dc229816f085a10a4461407380c2087c02e802f0052152c333802901ae12f4601406b879a02f46fa406980d2018402e802907760362034c02f111e018402e862f00971aec2de804a80c3018447c88cf01363102030c029005e152c0468a45111d0176422802f11a601742ad827a80bb00a401788d3066622bc111810104f500be1518047005e23ac023802f005201dc3548393115d00be0148455005e2d041518112809707cc014402f80521154151854b043e199c44d4015821a0054111848509060a0c31381508053033c01483dd005e09ec484804b197e23a2017c04b11d200bc1e2890880970a8c014402f80d200a601788e90052012c44088d1078e0182017c02907862342014c8ad00ba042c468802911d2210c68086210c4a16fc13d82230b1a151c08b402991a200bc484856100ba22b40858843044600a2017c04b005e220202ec04b11020174266890880c32424017c56f005d017646883c7100623a402e88d100c233dc46840618d763054647405d821a22b2025c23901b900ee2ab8561004500ae425835f105100264608009118d00a621785a4802f153c6b78016804f018402e4025820e30e40838279029e100c20083f7025e00940e7828f17062e2c17d89d4804b100c0a78d79036a09c4097803b080205740358073029a143402584c3004e214c1478b8f0d0e0092013c40308020fac1fb8091051e0584013802b005202a4356850682c3100c20083f70562141a048c2030122009c5c18b8b05620bdc5bf415d80d601cc0ae414d9af20534039806b036a09c42b9844d02bb125c253812f0095053e0a68073008e041c1cd414d8f0201d2030c06105fa0bdc4e141498ae6112a001c1330005038e0718a9082870ce45e483db02160ecc1984131906603bc418410f968233ea07dc0b1017103de50f814d15a9039617880f701c902e604f88f90171036626780d9046e1aa4288859681e70ca425240ef8652004a00ec559003900f60af86bb17e2310c5e1402f819e16aa011c8d5005e042c018803d04f613743548bb3179a008c46b889117e20efc6fb80c0807b224401188d711aa00c432684c1007a231425c8c6f05421aa43f28bb3179a2fc402c80c0807b224401188d711aa10ec43084bd05421f941c88b7d119500be44888d5006200bc25e85c2805f224446a8031044619342428caa804723e401187e5005e042c44881cb0cfe1ad401e8119024e0282011c5b110c200bc085889111aa32e433f86b5004600f646a859904f500be47c80ef077e00c444888d5007a21841388051005e118a01ec89111aa15bc2d88c350fca00f413d40ef81de0ec445e40ef8062224411188d5076e2fea06cc1c7099e168a064c3cd0652135422080fb00da0242059c8f90165028e47c832908be101a04fc8f909e1004e064801280f71394034c0cf07b9001e41c88f10a9a228403484850916071c03d88eb09ba1abc35a864b0b8223bc06782670c7a04c422981eb04220a5c1c5832102a6001a03dc4e5114201a40e381c9090a088c478854d0ee21dd447782671a221abc35a860b0b82352c11a807b052e028c0d280ef041e17f430185f1055605d2034c8a104fa19fc35a809f11e1017655183611535006e0a7801a807708a402e402391f201a401d802280d30eec034810f016101a61a388bd11220cd42a583a50aaa2faa01dc225068e134c2c7854b169e14bc2aa856b007612f403488cb02221294109823b091a1f2422983070cf6122c27b844280d32d3c297810f00770ecc1ed401f8022154c199801f0ab6088c23f822304ba0bcc354848f1b4d007e00883330aa600ec47c801f079e32ec181833310f610542b284bd05e5007e1118587003e21ac1db8c190d5e01a4165887a8077004411183330aa600ec24388868077004400fc3330aa6)))) (q (q (ReplayFast.packedGroup 6 0xf467080708053004c00e8009027200da010c02f0016007400a827110aa048c010402381920572010c00b003a0054138800900422b245af8b6100aa050434e8af91486100c59a4021802605e40bb805e8017002c00e801504e20024009806b008e2d8a00ec01301210026004801d0a9a008401183b904e60002011c009003a114c00f80070ac2038401a889c8043004c004835b003a007c04880c9005203340ac815b014e00840118007009600f444b80991119008e00480c5003b0024024801d0782114c08d8023116100a6004835b002d008e0318cfa803b0024229801f009215844768a6f1a1e0162004c013012200a406e81c100120f4400e80cd05ca0e6423a8317045602d200ec01301ba0f440ac813300990026229801f0012007401140098026114c00f802300da002401a8113008901b6011803b00690076024801d00c7343c21c40298026007c04880c908a605ac0318029005600042a581f30d5e192c1dd84bd16fa10e409288e080c7007c01581f30d5e192c0118439000101860138b8a80bf00640b7405d82c2009a015c04900be22c42ab8829113e00ac65086bd0c9610e42298061012a132c02e40618092133c02e805f8092017c01888370aae1b5c024405f80921244024865d11d900ae02481930056017c03086710d762f140318d3d1161018e00980490056018433886bd0c2624140bf864b0442098c47f8453071a31540f08163027d018602488850922216202fc3c5009101162ac80448093007c024405d91621b6444f401d803a017a02cc01d00c500ae00e802a801300740044007803a001a028c01d026d012600e8298808f00740bd4045803a233201bc01d051500be00e828c804f00741474025804a06b41274025823204cc072401d8026012200bc045006e004c06483ff07ea0fa447c802f002e007c00e8205004e02fc0e780a9004a05b408180ff008e080402c858303fe023c0ef829300a2066202cc037002600bc1f483f507fe03241028123004d011e07582ea808b00dc47c828f002d009e01380ff025900de00b8013009203cc147402f8bae100420183eb00ea004c02c40178bae004c048801708060fac02c8074802f004c0368037008a0fa400b802f01e63272022c03703b200dc009809101920fd4102800d0246009a01bc013012201b42eb80ff1a5a0eac69c839b05ca00dc0b3802d02d20fd407a8080806f004c02b83e90346053a017c00d07d217e200ec5d717f1006624d84a300e5004e00f801d005e12d426380370b2a32c417a86b10cd2012c065801919d6114c10d8321002500fe408806f106100de2a5802f803e00bc44f801d106e1244476402f85de007601b802f007e089400e84b5008e153426e8d3302be09842988cad1b6e1abc308862d012605540ab813d091607243058295006608fc6788b7b041601142b38605030a08442fb83230b89011e0178239002100fe07d8037803a00dc41584dd0d6a17043548c2d003e001c122829704ce22ca01bc01d011a007c003401d808e116c023801d0992202c2628903185600da00ec047006e018400f88f1116a0f2433084b70cca19fc16c880b0cbe192c33485a70ce60f44271806f120615d425b890b073a1514258801d11f6149c19e805d007d0186023845a806f011c46c88b5003e23c417480370cca19fc69e884a808f011c00f808701fa00bc03d87e700c21fc203dc4cd00f6007c0c9407b80fe021c07e8dff005d018603d8060810f13340f38289013d01a6048818080cb10346b780cc80c70d6c02fc0b719f5009e0318121028a009a012c13502da0e6a00fc01f168a14bc29383cd077a200c1768bc100ca164409a80690232076200fcb450a5e2f1c29d852705da2f0402f83bd00ca200c1e68591026a0a3c146818d00d2096c428801f004901a6063811480cb0bb42c883bd178205840344025804a101a017c065119e02e402488f90b6200bc42c886d10c604341e183d5016604645734065809223e425a88cf00ca02e468885b10d6a170404381530165021e00a829680f70f0c08683370ab6089414280d5122e1844329824280cb01ec032889d11f2008c030854b00620b740af87ef0c2216c467c886a80cb018408f802280c323b426f88f901d202cc1ea84cd0046342c6e2888480930f54024806502ca23e404f8cbb00c20a240fd80a28093012447c809f07ca0fec030817d0511019602488f9018201941fd816a80ff043405840658092056403283d500fd00860838101004101fe47c8091080d019647c816508020b5c035404987aa059447c80610176220c04f858f00ca07b414481fb00920582032c1270141006e00d85e280ab003414f808b080601545c2806513a604a41a68a4c80cb0154006829f00ca0bec5c04055801a01540ac80650156022c201829f026a02740a58ad3010e033c052834b00fe2b4418a82df1ae5027600680650116100c14f8a8f151a0d3451b812905f626fa043c94d001a0154055808b026a01f203fc34b053a2b4203ec0bf027201fa032c405011501862b7811680930c1c0b8401b803627ac0a38a708087069c322841e803f01240828025003e0c9c0328043037609c4266828f039e04ac09781e509860ad406940498122021c00f840b0212208c03281bb065609c412580b5057a076c185807d086e0122028c3bb016d) (ReplayFast.packedGroup 4 0x3e407380090106249c4d0895d126e075c0208097001e00cc021400b800a030c005800901be361c1ad801f041a05240418979124e26a44ae89b5012e15f4057835c8037004c204809b081500660098005002a02a4056801d17d232742048a7d027500560098005001603fc00b80db072e03440428015003202b45f480f08033004c002801706ea0dcc0b3401580260dd4004837307e60fd40164005803200540028c3902b200d42b4805700350066009801d000a00540df8009015a03b4054807d193a00644c083fd00ae00a200ac0130012003600e8022800b004c0048005001a0074035400d802602440098015015a0014004801900f90016009800d002a002c00e8021004a036406b823300a611ec12c81f9000900860098009004500360938009002a00bc0108057001a004c013813907f20442017c00b00ae00940998029806a0032012c11d00f2014a00ac01500ae009200ac029002a00d42b44029802a00bc01483f107fa038c01ac0130152009a017c3ef004900a6009800902ee01a402b811900cd00560098009002a00941f783f100d5008600983fb07fa01aa00ac0250026015c00a85691422002458b829307da25740b9805c802b0da457d400b80260074004813904e20054014800b16be00841df801f00560ee457780070d76)) (q (ReplayFast.packedGroup 3 0x56c19f80cc800700ac00180070076012c02d40038006012401d86d68007004c12383bf08aa00040018091002e101a005c00b0732005a005c01302b2002c0028031001a0024000810f17761aa45d9801f04723074007c00500720f1401f400d803e00aa005c091019900260088005803e00ac1dd8013001200340028009001604cc009815b02b202fc0548077006a013c4c0807d00c2004c4c080d707e2007c5c4808301ed002e002800b006a015c0078057077a005456181ee802b004c056800902ea01f2007c1270111002e00c800b006a2b541a18b028017007c00980050682005400c801b003a019406c80d70016) (q (ReplayFast.packedGroup 1 0xeec018854b001a001c0058050801b308400785ac8003004c00284bd0a9600045be84550261002e00983d10122032400580bd02a2029c0a6810b0b96) (ReplayFast.packedGroup 0 0x7c0028003005600040048239097a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19162 : (runProg 6 (evenMask 217) (s19162,get4 s19162 0) p19162).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1.H3 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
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
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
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
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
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
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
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
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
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
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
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
  have Z2734 := (m.upC 52 0 [60, 20] (by decide))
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
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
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
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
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
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4221 := (m.poolC true [22, 44] [1] 0 0 (by decide))
  have Z4223 := (m.poolC true [22, 44] [2] 0 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4253 := (m.poolC true [25, 26] [1] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [2] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [2] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4357 := (m.poolC true [26, 59] [1] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4409 := (m.poolC true [28, 59] [1] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4637 := (m.poolC true [44, 59] [1] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [2] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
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
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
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
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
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
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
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
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5923 := (m.poolC false [33] [48, 60] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5985 := (m.poolC false [5, 27] [48] 0 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6088 := (m.poolC false [6, 45] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6185 := (m.poolC false [10, 23] [48] 0 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6245 := (m.poolC false [12, 23] [48] 0 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6305 := (m.poolC false [15, 27] [48] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6449 := (m.poolC false [23, 27] [48] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6477 := (m.poolC false [23, 45] [48] 0 0 (by decide))
  have Z6481 := (m.poolC false [23, 46] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6497 := (m.poolC false [27, 30] [48] 0 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6519 := (m.poolC false [27, 45] [60] 0 0 (by decide))
  have Z6520 := (m.poolC false [27, 45] [60] 0 1 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 45] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6696 := (m.poolC false [45, 51] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  intro h15 h31 h32 h38 h42 h64 h78 h86 h94 h96 h103 h106 h112 h124
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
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
  have u30 := (R u94 Z1500 94)
  have u93 := (R u94 (R u86 (R u78 Z1534 78) 86) 94)
  have u90 := (R u94 (R u86 (R u78 Z1543 78) 86) 94)
  have u126 := (R u94 (R u86 (R u78 Z1546 78) 86) 94)
  have u102 := (R u38 Z1924 38)
  have u39 := (R u103 Z1977 103)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s19162 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5305 u126 126),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1172,Z6935,Z1172,Z1172⟩,(R u112 Z2498 112),Z3546⟩,⟨⟨(R u65 Z214 65),(R Z5504 u126 126),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R (R Z1471 u30 30) u31 31),(R Z7237 u64 64),(R (R Z1471 u30 30) u31 31),(R (R Z1471 u30 30) u31 31)⟩,(R u53 Z2723 53),Z3801⟩,⟨⟨(R u68 Z586 68),(R (R Z5866 u124 124) u126 126),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u38 Z1949 38),(R Z7455 u31 31),(R u38 Z1949 38),(R u38 Z1949 38)⟩,Z2904,(R (R Z4302 u90 90) u124 124)⟩,⟨⟨Z935,(R Z6588 u31 31),Z935,Z935⟩,⟨Z2237,(R Z7784 u31 31),Z2237,Z2237⟩,(R Z3074 u64 64),(R Z4683 u124 124)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z5332 u90 90) u93 93),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u57 Z1239 57),(R Z7006 u31 31),(R u57 Z1239 57),(R u57 Z1239 57)⟩,Z2560,Z3593⟩,⟨⟨(R u4 Z347 4),(R Z5565 u93 93),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u65 Z1694 65),(R Z7277 u64 64),(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u117 Z2742 117),Z3862⟩,⟨⟨(R u78 Z685 78),(R Z6026 u64 64),(R u78 Z685 78),(R u78 Z685 78)⟩,⟨Z2030,(R Z7521 u64 64),Z2030,Z2030⟩,(R u57 Z2929 57),(R Z4357 u124 124)⟩,⟨⟨(R u4 Z978 4),Z6660,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z2318,Z7837,Z2318,Z2318⟩,(R Z3232 u64 64),Z4718⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R (R Z5412 u90 90) u124 124),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R Z1363 u31 31),(R Z7117 u64 64),(R Z1363 u31 31),(R Z1363 u31 31)⟩,Z2634,Z3677⟩,⟨⟨(R u65 Z418 65),Z5795,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1815,(R Z7306 u64 64),Z1815,Z1815⟩,(R u117 (R u86 Z2783 86) 117),Z3885⟩,⟨⟨(R u15 Z709 15),Z6214,(R u15 Z709 15),(R u15 Z709 15)⟩,⟨(R u121 Z2128 121),(R Z7655 u31 31),(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u57 Z2947 57),(R Z4419 u93 93)⟩,⟨⟨(R u68 Z1015 68),Z6756,(R u68 Z1015 68),(R u68 Z1015 68)⟩,Z2413,Z3339,(R (R Z5205 u90 90) u124 124)⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z5478 u124 124),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u32 Z1395 32),(R Z7179 u31 31),(R u32 Z1395 32),(R u32 Z1395 32)⟩,Z2680,Z3738⟩,⟨⟨Z543,(R Z5829 u124 124),Z543,Z543⟩,⟨(R u68 Z1862 68),Z7392,(R u68 Z1862 68),(R u68 Z1862 68)⟩,(R u117 Z2847 117),(R Z4242 u124 124)⟩,⟨⟨(R u1 Z817 1),Z6418,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z2194,(R Z7702 u31 31),Z2194,Z2194⟩,(R u57 Z3011 57),Z4630⟩,⟨⟨(R u94 (R u86 Z1120 86) 94),(R Z6880 u64 64),(R u94 (R u86 Z1120 86) 94),(R u94 (R u86 Z1120 86) 94)⟩,(R u112 Z2482 112),Z3417,Z5277⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z5311 u124 124),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u32 Z1191 32),(R Z6945 u64 64),(R u32 Z1191 32),(R u32 Z1191 32)⟩,(R u112 Z2502 112),Z3564⟩,⟨⟨Z228,(R Z5508 u126 126),Z228,Z228⟩,⟨(R (R (R Z1600 u79 79) u93 93) u96 96),(R Z7247 u64 64),(R (R (R Z1600 u79 79) u93 93) u96 96),(R (R (R Z1600 u79 79) u93 93) u96 96)⟩,(R u53 Z2728 53),Z3828⟩,⟨⟨(R u68 Z592 68),(R Z5871 u126 126),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u103 Z2008 103),Z7462,(R u103 Z2008 103),(R u103 Z2008 103)⟩,Z2908,(R (R Z4308 u90 90) u126 126)⟩,⟨⟨Z945,Z6606,Z945,Z945⟩,⟨Z2241,(R Z7791 u31 31),Z2241,Z2241⟩,(R u57 (R u53 Z3116 53) 57),Z4690⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z5338 u90 90) u93 93) u126 126),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u121 Z1276 121),(R Z7021 u64 64),(R u121 Z1276 121),(R u121 Z1276 121)⟩,Z2582,Z3613⟩,⟨⟨(R u68 Z361 68),(R Z5580 u93 93),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u42 (R u38 Z1723 38) 42),Z7283,(R u42 (R u38 Z1723 38) 42),(R u42 (R u38 Z1723 38) 42)⟩,(R u117 Z2747 117),Z3873⟩,⟨⟨(R u78 Z689 78),(R Z6098 u64 64),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R u112 (R u103 Z2064 103) 112),(R Z7577 u64 64),(R u112 (R u103 Z2064 103) 112),(R u112 (R u103 Z2064 103) 112)⟩,(R u121 Z2934 121),Z4366⟩,⟨⟨(R u4 Z986 4),Z6676,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z2334,(R Z7845 u64 64),Z2334,Z2334⟩,Z3244,(R (R Z4724 u124 124) u126 126)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R Z5416 u90 90) u124 124),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1373,Z7124,Z1373,Z1373⟩,Z2659,Z3707⟩,⟨⟨Z436,Z5807,Z436,Z436⟩,⟨(R u4 Z1827 4),(R Z7344 u31 31),(R u4 Z1827 4),(R u4 Z1827 4)⟩,(R u53 Z2810 53),Z4196⟩,⟨⟨(R u15 Z716 15),Z6245,(R u15 Z716 15),(R u15 Z716 15)⟩,⟨(R u42 Z2145 42),(R Z7666 u64 64),(R u42 Z2145 42),(R u42 Z2145 42)⟩,(R u57 Z2951 57),Z4598⟩,⟨⟨(R u53 Z1041 53),Z6787,(R u53 Z1041 53),(R u53 Z1041 53)⟩,(R (R Z2422 u39 39) u48 48),Z3353,Z5213⟩⟩,⟨⟨⟨(R u68 Z168 68),Z5484,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u32 Z1412 32),Z7186,(R u32 Z1412 32),(R u32 Z1412 32)⟩,Z2698,Z3756⟩,⟨⟨(R u4 Z548 4),(R Z5833 u126 126),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u53 (R u38 Z1879 38) 53),(R Z7397 u64 64),(R u53 (R u38 Z1879 38) 53),(R u53 (R u38 Z1879 38) 53)⟩,Z2869,(R Z4253 u90 90)⟩,⟨⟨(R u65 Z845 65),Z6477,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z2210,(R Z7711 u64 64),Z2210,Z2210⟩,(R u57 Z3015 57),(R Z4638 u124 124)⟩,⟨⟨Z1130,Z6906,Z1130,Z1130⟩,(R u112 Z2486 112),Z3427,Z5286⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z5319 u90 90),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u86 Z1209 86),Z6978,(R u86 Z1209 86),(R u86 Z1209 86)⟩,(R u112 Z2506 112),Z3574⟩,⟨⟨(R Z328 u79 79),(R (R Z5556 u93 93) u124 124),(R Z328 u79 79),(R Z328 u79 79)⟩,⟨(R (R Z1604 u79 79) u96 96),(R Z7261 u31 31),(R (R Z1604 u79 79) u96 96),(R (R Z1604 u79 79) u96 96)⟩,(R u53 Z2734 53),Z3835⟩,⟨⟨(R u78 Z634 78),Z5966,(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R u103 Z2021 103),(R Z7478 u64 64),(R u103 Z2021 103),(R u103 Z2021 103)⟩,(R u57 Z2914 57),(R Z4314 u93 93)⟩,⟨⟨Z958,Z6622,Z958,Z958⟩,⟨(R u42 Z2256 42),Z7801,(R u42 Z2256 42),(R u42 Z2256 42)⟩,(R u121 (R u117 Z3148 117) 121),(R Z4698 u124 124)⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z5392 u90 90),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1302,(R Z7033 u64 64),Z1302,Z1302⟩,Z2602,Z3617⟩,⟨⟨(R u68 Z373 68),(R (R (R Z5584 u93 93) u124 124) u126 126),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R Z1762 u106 106),Z7290,(R Z1762 u106 106),(R Z1762 u106 106)⟩,Z2753,Z3877⟩,⟨⟨(R u78 Z693 78),Z6138,(R u78 Z693 78),(R u78 Z693 78)⟩,⟨Z2083,(R Z7629 u64 64),Z2083,Z2083⟩,(R u121 Z2938 121),(R Z4408 u93 93)⟩,⟨⟨(R u68 Z999 68),Z6690,(R u68 Z999 68),(R u68 Z999 68)⟩,Z2347,Z3259,(R Z4729 u126 126)⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z5425 u93 93),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1384,(R Z7151 u64 64),Z1384,Z1384⟩,Z2665,Z3716⟩,⟨⟨(R (R Z490 u90 90) u106 106),(R Z5812 u126 126),(R (R Z490 u90 90) u106 106),(R (R Z490 u90 90) u106 106)⟩,⟨(R u4 Z1836 4),(R Z7362 u31 31),(R u4 Z1836 4),(R u4 Z1836 4)⟩,(R u117 Z2833 117),Z4220⟩,⟨⟨(R (R u15 Z730 15) u31 31),Z6278,(R (R u15 Z730 15) u31 31),(R (R u15 Z730 15) u31 31)⟩,⟨(R u42 Z2154 42),(R Z7681 u64 64),(R u42 Z2154 42),(R u42 Z2154 42)⟩,(R u57 Z2955 57),Z4604⟩,⟨⟨(R u117 (R u86 Z1056 86) 117),(R Z6830 u31 31),(R u117 (R u86 Z1056 86) 117),(R u117 (R u86 Z1056 86) 117)⟩,(R u112 (R u103 Z2432 103) 112),Z3372,(R Z5226 u93 93)⟩⟩,⟨⟨⟨(R u68 Z172 68),Z5494,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R (R (R Z1442 u90 90) u96 96) u124 124),(R Z7193 u31 31),(R (R (R Z1442 u90 90) u96 96) u124 124),(R (R (R Z1442 u90 90) u96 96) u124 124)⟩,(R Z2713 u124 124),Z3778⟩,⟨⟨(R u4 Z560 4),(R Z5837 u126 126),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u117 Z1914 117),(R Z7425 u31 31),(R u117 Z1914 117),(R u117 Z1914 117)⟩,(R Z2883 u64 64),(R (R Z4258 u90 90) u93 93)⟩,⟨⟨Z879,(R Z6497 u31 31),Z879,Z879⟩,⟨Z2220,Z7727,Z2220,Z2220⟩,(R u121 Z3039 121),Z4645⟩,⟨⟨(R Z1153 u31 31),(R Z6916 u64 64),(R Z1153 u31 31),(R Z1153 u31 31)⟩,(R u112 Z2490 112),Z3491,(R Z5290 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5324 u90 90) u124 124),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u86 Z1221 86),Z6988,(R u86 Z1221 86),(R u86 Z1221 86)⟩,(R u121 (R u117 Z2538 117) 121),Z3581⟩,⟨⟨(R u4 Z340 4),(R Z5561 u93 93),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R (R u32 (R (R Z1630 u30 30) u31 31) 32) u64 64),Z7267,(R (R u32 (R (R Z1630 u30 30) u31 31) 32) u64 64),(R (R u32 (R (R Z1630 u30 30) u31 31) 32) u64 64)⟩,(R u117 Z2738 117),Z3858⟩,⟨⟨(R u94 (R u78 Z681 78) 94),Z5986,(R u94 (R u78 Z681 78) 94),(R u94 (R u78 Z681 78) 94)⟩,⟨(R u103 Z2026 103),(R Z7487 u64 64),(R u103 Z2026 103),(R u103 Z2026 103)⟩,(R u57 Z2921 57),Z4339⟩,⟨⟨Z967,Z6642,Z967,Z967⟩,⟨(R u112 Z2275 112),Z7812,(R u112 Z2275 112),(R u112 Z2275 112)⟩,(R (R Z3182 u30 30) u64 64),Z4706⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z5396 u90 90),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1341,Z7048,Z1341,Z1341⟩,Z2609,Z3651⟩,⟨⟨(R u1 Z389 1),Z5791,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1787 u39 39),Z7296,(R Z1787 u39 39),(R Z1787 u39 39)⟩,(R u53 Z2758 53),Z3881⟩,⟨⟨(R u94 (R u78 Z698 78) 94),(R Z6166 u64 64),(R u94 (R u78 Z698 78) 94),(R u94 (R u78 Z698 78) 94)⟩,⟨(R u121 Z2121 121),Z7639,(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u121 Z2943 121),(R (R Z4414 u93 93) u126 126)⟩,⟨⟨(R u68 Z1008 68),Z6702,(R u68 Z1008 68),(R u68 Z1008 68)⟩,(R u38 Z2356 38),(R u112 Z3298 112),(R (R Z5194 u90 90) u93 93)⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R Z5429 u93 93) u126 126),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1390,(R Z7169 u64 64),Z1390,Z1390⟩,Z2671,Z3729⟩,⟨⟨Z529,(R Z5816 u126 126),Z529,Z529⟩,⟨(R u68 Z1853 68),(R (R Z7369 u31 31) u64 64),(R u68 Z1853 68),(R u68 Z1853 68)⟩,(R u117 Z2843 117),Z4234⟩,⟨⟨(R u112 (R u78 Z797 78) 112),Z6326,(R u112 (R u78 Z797 78) 112),(R u112 (R u78 Z797 78) 112)⟩,⟨(R u42 Z2162 42),(R Z7687 u64 64),(R u42 Z2162 42),(R u42 Z2162 42)⟩,(R u57 Z3001 57),(R Z4616 u126 126)⟩,⟨⟨(R u86 Z1114 86),(R Z6862 u64 64),(R u86 Z1114 86),(R u86 Z1114 86)⟩,Z2439,Z3378,(R Z5231 u93 93)⟩⟩,⟨⟨⟨(R u1 Z181 1),Z5498,(R u1 Z181 1),(R u1 Z181 1)⟩,⟨(R (R (R Z1446 u90 90) u96 96) u124 124),Z7227,(R (R (R Z1446 u90 90) u96 96) u124 124),(R (R (R Z1446 u90 90) u96 96) u124 124)⟩,(R Z2717 u124 124),Z3784⟩,⟨⟨(R u68 Z574 68),(R (R Z5860 u124 124) u126 126),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u38 Z1937 38),(R Z7435 u31 31),(R u38 Z1937 38),(R u38 Z1937 38)⟩,Z2896,(R Z4294 u90 90)⟩,⟨⟨(R u86 Z891 86),Z6520,(R u86 Z891 86),(R u86 Z891 86)⟩,⟨Z2233,(R Z7732 u64 64),Z2233,Z2233⟩,Z3062,Z4676⟩,⟨⟨Z1161,Z6928,Z1161,Z1161⟩,(R u112 Z2494 112),Z3500,(R Z5300 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z5307 u124 124),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1177,(R Z6937 u31 31),Z1177,Z1177⟩,(R u112 Z2499 112),Z3547⟩,⟨⟨(R u65 Z218 65),Z5505,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R Z1472 u30 30),(R Z7239 u31 31),(R Z1472 u30 30),(R Z1472 u30 30)⟩,(R u53 Z2724 53),Z3806⟩,⟨⟨(R u68 Z587 68),(R Z5868 u126 126),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u38 Z1950 38),(R Z7457 u31 31),(R u38 Z1950 38),(R u38 Z1950 38)⟩,Z2905,(R (R Z4303 u90 90) u124 124)⟩,⟨⟨Z938,(R Z6590 u31 31),Z938,Z938⟩,⟨Z2238,(R (R Z7786 u31 31) u64 64),Z2238,Z2238⟩,(R Z3075 u64 64),(R Z4684 u124 124)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z5335 u90 90) u93 93),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u57 Z1242 57),(R (R Z7008 u31 31) u64 64),(R u57 Z1242 57),(R u57 Z1242 57)⟩,Z2573,Z3594⟩,⟨⟨(R u4 Z351 4),(R (R Z5575 u93 93) u126 126),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u65 Z1698 65),Z7279,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u117 Z2743 117),Z3864⟩,⟨⟨(R u94 (R u78 Z686 78) 94),Z6070,(R u94 (R u78 Z686 78) 94),(R u94 (R u78 Z686 78) 94)⟩,⟨(R u38 Z2042 38),Z7553,(R u38 Z2042 38),(R u38 Z2042 38)⟩,(R u121 Z2930 121),(R Z4358 u124 124)⟩,⟨⟨(R u4 Z980 4),Z6666,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z2319,Z7838,Z2319,Z2319⟩,(R (R Z3233 u31 31) u64 64),Z4720⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R (R Z5413 u90 90) u126 126),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R Z1364 u31 31),(R Z7119 u31 31),(R Z1364 u31 31),(R Z1364 u31 31)⟩,Z2635,Z3690⟩,⟨⟨(R u65 Z424 65),Z5803,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1818,Z7332,Z1818,Z1818⟩,(R u117 (R u86 Z2786 86) 117),Z3886⟩,⟨⟨(R u15 Z710 15),Z6218,(R u15 Z710 15),(R u15 Z710 15)⟩,⟨(R u42 Z2137 42),(R Z7656 u31 31),(R u42 Z2137 42),(R u42 Z2137 42)⟩,(R u57 Z2948 57),(R Z4420 u93 93)⟩,⟨⟨(R u68 Z1016 68),Z6758,(R u68 Z1016 68),(R u68 Z1016 68)⟩,(R u15 Z2414 15),Z3341,(R (R Z5206 u90 90) u126 126)⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z5479 u126 126),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1398,Z7182,Z1398,Z1398⟩,Z2683,Z3739⟩,⟨⟨(R Z544 u79 79),(R Z5830 u126 126),(R Z544 u79 79),(R Z544 u79 79)⟩,⟨(R u68 Z1863 68),(R Z7394 u64 64),(R u68 Z1863 68),(R u68 Z1863 68)⟩,(R u117 (R u103 Z2848 103) 117),(R Z4246 u126 126)⟩,⟨⟨(R u1 Z823 1),Z6434,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z2196,(R (R Z7704 u31 31) u64 64),Z2196,Z2196⟩,(R u57 Z3012 57),Z4632⟩,⟨⟨(R u94 (R u86 Z1122 86) 94),(R Z6900 u64 64),(R u94 (R u86 Z1122 86) 94),(R u94 (R u86 Z1122 86) 94)⟩,(R u112 Z2483 112),Z3418,Z5281⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z5312 u126 126),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u32 Z1200 32),(R Z6958 u64 64),(R u32 Z1200 32),(R u32 Z1200 32)⟩,(R u112 Z2503 112),Z3566⟩,⟨⟨(R (R Z249 u14 14) u22 22),(R Z5551 u93 93),(R (R Z249 u14 14) u22 22),(R (R Z249 u14 14) u22 22)⟩,⟨(R (R Z1601 u93 93) u96 96),(R Z7257 u31 31),(R (R Z1601 u93 93) u96 96),(R (R Z1601 u93 93) u96 96)⟩,(R u53 Z2729 53),Z3829⟩,⟨⟨Z599,(R (R Z5872 u124 124) u126 126),Z599,Z599⟩,⟨(R u103 Z2010 103),Z7464,(R u103 Z2010 103),(R u103 Z2010 103)⟩,Z2909,(R Z4309 u90 90)⟩,⟨⟨Z952,Z6610,Z952,Z952⟩,⟨Z2242,(R (R Z7793 u31 31) u64 64),Z2242,Z2242⟩,(R u57 (R u53 Z3122 53) 57),Z4692⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z5339 u90 90) u93 93),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u121 Z1277 121),(R Z7026 u64 64),(R u121 Z1277 121),(R u121 Z1277 121)⟩,Z2585,Z3614⟩,⟨⟨(R u68 Z365 68),(R (R Z5581 u93 93) u124 124),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u42 Z1726 42),(R Z7286 u64 64),(R u42 Z1726 42),(R u42 Z1726 42)⟩,(R u117 Z2748 117),Z3874⟩,⟨⟨(R u94 (R u78 Z690 78) 94),(R Z6100 u64 64),(R u94 (R u78 Z690 78) 94),(R u94 (R u78 Z690 78) 94)⟩,⟨(R u112 (R u103 Z2065 103) 112),(R Z7587 u64 64),(R u112 (R u103 Z2065 103) 112),(R u112 (R u103 Z2065 103) 112)⟩,(R u121 Z2935 121),(R Z4386 u93 93)⟩,⟨⟨(R u4 Z987 4),Z6678,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z2342,(R Z7847 u64 64),Z2342,Z2342⟩,Z3246,(R Z4725 u124 124)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R Z5417 u90 90) u126 126),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1374,(R Z7127 u64 64),Z1374,Z1374⟩,Z2660,Z3710⟩,⟨⟨Z440,(R Z5808 u124 124),Z440,Z440⟩,⟨(R u4 Z1828 4),Z7349,(R u4 Z1828 4),(R u4 Z1828 4)⟩,(R u53 Z2817 53),(R Z4198 u93 93)⟩,⟨⟨(R u15 Z718 15),(R Z6258 u31 31),(R u15 Z718 15),(R u15 Z718 15)⟩,⟨(R u42 Z2147 42),(R Z7672 u64 64),(R u42 Z2147 42),(R u42 Z2147 42)⟩,(R u57 (R u42 Z2952 42) 57),Z4599⟩,⟨⟨(R u53 Z1043 53),Z6789,(R u53 Z1043 53),(R u53 Z1043 53)⟩,(R u112 Z2428 112),Z3355,Z5214⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z5485 u124 124),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u32 Z1413 32),(R Z7187 u64 64),(R u32 Z1413 32),(R u32 Z1413 32)⟩,Z2699,Z3763⟩,⟨⟨(R u4 Z551 4),Z5834,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u117 (R u103 Z1909 103) 117),Z7408,(R u117 (R u103 Z1909 103) 117),(R u117 (R u103 Z1909 103) 117)⟩,Z2878,(R Z4254 u90 90)⟩,⟨⟨(R u65 Z851 65),Z6481,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z2212,Z7719,Z2212,Z2212⟩,(R u121 Z3036 121),(R Z4640 u124 124)⟩,⟨⟨Z1135,(R Z6908 u31 31),Z1135,Z1135⟩,(R u112 Z2487 112),Z3460,Z5287⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5321 u90 90),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u86 Z1212 86),Z6979,(R u86 Z1212 86),(R u86 Z1212 86)⟩,(R u57 (R u53 Z2512 53) 57),Z3575⟩,⟨⟨Z334,(R (R Z5557 u93 93) u126 126),Z334,Z334⟩,⟨(R u32 Z1623 32),(R Z7262 u31 31),(R u32 Z1623 32),(R u32 Z1623 32)⟩,(R u53 Z2735 53),Z3837⟩,⟨⟨(R (R Z651 u79 79) u93 93),Z5974,(R (R Z651 u79 79) u93 93),(R (R Z651 u79 79) u93 93)⟩,⟨(R u103 Z2023 103),(R Z7482 u64 64),(R u103 Z2023 103),(R u103 Z2023 103)⟩,(R u57 Z2917 57),(R Z4316 u93 93)⟩,⟨⟨Z961,(R Z6626 u64 64),Z961,Z961⟩,⟨(R u42 Z2258 42),Z7805,(R u42 Z2258 42),(R u42 Z2258 42)⟩,(R Z3179 u64 64),(R Z4700 u124 124)⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z5393 u90 90),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R Z1310 u30 30),(R Z7035 u64 64),(R Z1310 u30 30),(R Z1310 u30 30)⟩,Z2606,Z3619⟩,⟨⟨(R u68 Z377 68),(R (R Z5585 u93 93) u124 124),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R (R Z1763 u102 102) u106 106),(R Z7291 u64 64),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,(R u53 Z2754 53),Z3878⟩,⟨⟨(R u94 (R u78 Z694 78) 94),Z6150,(R u94 (R u78 Z694 78) 94),(R u94 (R u78 Z694 78) 94)⟩,⟨(R u57 (R u42 Z2086 42) 57),(R Z7632 u64 64),(R u57 (R u42 Z2086 42) 57),(R u57 (R u42 Z2086 42) 57)⟩,(R u121 Z2939 121),(R (R Z4409 u93 93) u124 124)⟩,⟨⟨(R u68 Z1002 68),Z6694,(R u68 Z1002 68),(R u68 Z1002 68)⟩,Z2348,Z3260,(R Z4730 u126 126)⟩⟩,⟨⟨⟨(R u4 Z156 4),(R Z5426 u93 93),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1387,Z7159,Z1387,Z1387⟩,Z2666,Z3718⟩,⟨⟨Z493,Z5813,Z493,Z493⟩,⟨(R u4 Z1837 4),(R Z7365 u31 31),(R u4 Z1837 4),(R u4 Z1837 4)⟩,(R u117 Z2834 117),Z4221⟩,⟨⟨Z758,Z6305,Z758,Z758⟩,⟨(R u42 Z2157 42),Z7682,(R u42 Z2157 42),(R u42 Z2157 42)⟩,(R u57 (R u42 Z2956 42) 57),Z4608⟩,⟨⟨(R u117 Z1062 117),(R Z6853 u31 31),(R u117 Z1062 117),(R u117 Z1062 117)⟩,(R u112 Z2433 112),Z3373,(R Z5227 u93 93)⟩⟩,⟨⟨⟨(R u68 Z173 68),Z5495,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R (R (R Z1443 u90 90) u96 96) u124 124),Z7198,(R (R (R Z1443 u90 90) u96 96) u124 124),(R (R (R Z1443 u90 90) u96 96) u124 124)⟩,(R Z2714 u124 124),Z3780⟩,⟨⟨(R u4 Z561 4),(R Z5854 u124 124),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u117 Z1917 117),Z7430,(R u117 Z1917 117),(R u117 Z1917 117)⟩,Z2890,(R Z4278 u90 90)⟩,⟨⟨(R Z885 u22 22),Z6502,(R Z885 u22 22),(R Z885 u22 22)⟩,⟨Z2222,Z7728,Z2222,Z2222⟩,(R u121 Z3040 121),Z4646⟩,⟨⟨(R Z1154 u31 31),Z6917,(R Z1154 u31 31),(R Z1154 u31 31)⟩,(R u112 Z2491 112),Z3493,Z5291⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5325 u90 90) u126 126),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u86 Z1224 86),Z6989,(R u86 Z1224 86),(R u86 Z1224 86)⟩,(R u121 (R u117 Z2544 117) 121),Z3585⟩,⟨⟨(R u4 Z341 4),(R Z5562 u93 93),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R (R u32 (R Z1631 u31 31) 32) u64 64),Z7268,(R (R u32 (R Z1631 u31 31) 32) u64 64),(R (R u32 (R Z1631 u31 31) 32) u64 64)⟩,(R u117 Z2739 117),Z3859⟩,⟨⟨(R u78 Z682 78),Z5998,(R u78 Z682 78),(R u78 Z682 78)⟩,⟨(R u103 Z2027 103),(R Z7488 u64 64),(R u103 Z2027 103),(R u103 Z2027 103)⟩,(R u57 Z2922 57),Z4352⟩,⟨⟨Z970,Z6646,Z970,Z970⟩,⟨(R (R Z2292 u106 106) u124 124),(R Z7814 u64 64),(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,(R Z3183 u30 30),(R Z4714 u126 126)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R Z5405 u90 90) u124 124),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1343,Z7079,Z1343,Z1343⟩,Z2610,Z3671⟩,⟨⟨(R u1 Z392 1),Z5792,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u103 Z1797 103),(R Z7298 u31 31),(R u103 Z1797 103),(R u103 Z1797 103)⟩,(R u53 (R u38 Z2759 38) 53),Z3882⟩,⟨⟨(R u78 Z700 78),Z6185,(R u78 Z700 78),(R u78 Z700 78)⟩,⟨(R u121 Z2123 121),Z7640,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u121 Z2944 121),(R (R Z4416 u93 93) u126 126)⟩,⟨⟨(R u68 Z1010 68),(R Z6710 u64 64),(R u68 Z1010 68),(R u68 Z1010 68)⟩,(R u42 (R u38 Z2365 38) 42),(R (R (R Z3312 u96 96) u124 124) u126 126),(R Z5200 u90 90)⟩⟩,⟨⟨⟨(R u68 Z161 68),Z5473,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1391,Z7173,Z1391,Z1391⟩,Z2672,Z3733⟩,⟨⟨Z535,(R Z5825 u124 124),Z535,Z535⟩,⟨(R u68 Z1854 68),Z7385,(R u68 Z1854 68),(R u68 Z1854 68)⟩,(R u117 (R u103 Z2844 103) 117),Z4236⟩,⟨⟨(R u112 (R u78 Z799 78) 112),Z6334,(R u112 (R u78 Z799 78) 112),(R u112 (R u78 Z799 78) 112)⟩,⟨Z2189,(R Z7699 u31 31),Z2189,Z2189⟩,(R u57 Z3002 57),Z4618⟩,⟨⟨(R u94 (R u86 Z1116 86) 94),Z6871,(R u94 (R u86 Z1116 86) 94),(R u94 (R u86 Z1116 86) 94)⟩,(R u103 Z2441 103),Z3380,(R (R Z5232 u93 93) u124 124)⟩⟩,⟨⟨⟨(R u65 Z202 65),(R Z5500 u124 124),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1464,(R Z7229 u31 31),Z1464,Z1464⟩,(R Z2718 u124 124),Z3786⟩,⟨⟨(R u68 Z577 68),(R Z5862 u126 126),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u38 Z1939 38),Z7440,(R u38 Z1939 38),(R u38 Z1939 38)⟩,Z2900,(R Z4296 u90 90)⟩,⟨⟨(R u86 Z897 86),(R Z6529 u64 64),(R u86 Z897 86),(R u86 Z897 86)⟩,⟨Z2234,(R Z7769 u31 31),Z2234,Z2234⟩,Z3068,Z4678⟩,⟨⟨Z1163,Z6929,Z1163,Z1163⟩,(R u112 Z2495 112),Z3505,(R Z5301 u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z5308 u126 126),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1178,Z6942,Z1178,Z1178⟩,(R u112 Z2500 112),Z3550⟩,⟨⟨(R u65 Z219 65),(R (R Z5506 u124 124) u126 126),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R Z1473 u31 31),Z7244,(R Z1473 u31 31),(R Z1473 u31 31)⟩,(R u53 Z2725 53),Z3823⟩,⟨⟨(R u68 Z589 68),(R (R Z5869 u124 124) u126 126),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u103 Z2005 103),(R Z7458 u31 31),(R u103 Z2005 103),(R u103 Z2005 103)⟩,Z2906,(R (R Z4304 u90 90) u124 124)⟩,⟨⟨Z940,(R Z6592 u31 31),Z940,Z940⟩,⟨Z2239,(R Z7788 u31 31),Z2239,Z2239⟩,(R Z3078 u64 64),(R Z4686 u126 126)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z5336 u90 90) u93 93),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u57 Z1248 57),(R Z7015 u64 64),(R u57 Z1248 57),(R u57 Z1248 57)⟩,Z2576,Z3595⟩,⟨⟨(R u4 Z352 4),(R (R Z5578 u93 93) u124 124),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u65 Z1700 65),Z7280,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u117 Z2744 117),Z3866⟩,⟨⟨(R u78 Z687 78),Z6086,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R (R Z2055 u39 39) u48 48),Z7562,(R (R Z2055 u39 39) u48 48),(R (R Z2055 u39 39) u48 48)⟩,(R u121 Z2932 121),(R Z4362 u126 126)⟩,⟨⟨(R u4 Z982 4),(R Z6670 u64 64),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z2320,(R Z7839 u64 64),Z2320,Z2320⟩,(R (R Z3234 u31 31) u64 64),(R (R Z4721 u124 124) u126 126)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z5414 u90 90),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R Z1366 u31 31),Z7120,(R Z1366 u31 31),(R Z1366 u31 31)⟩,Z2646,Z3691⟩,⟨⟨(R u65 Z427 65),(R Z5804 u124 124),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u4 Z1822 4),Z7340,(R u4 Z1822 4),(R u4 Z1822 4)⟩,(R u53 Z2807 53),(R Z4190 u90 90)⟩,⟨⟨(R u15 Z712 15),Z6222,(R u15 Z712 15),(R u15 Z712 15)⟩,⟨(R u42 Z2140 42),(R Z7657 u31 31),(R u42 Z2140 42),(R u42 Z2140 42)⟩,(R u57 (R u42 Z2949 42) 57),Z4590⟩,⟨⟨Z1023,Z6760,Z1023,Z1023⟩,(R u15 Z2417 15),Z3351,(R Z5207 u90 90)⟩⟩,⟨⟨⟨(R u68 Z166 68),Z5482,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u32 Z1401 32),Z7184,(R u32 Z1401 32),(R u32 Z1401 32)⟩,Z2684,Z3741⟩,⟨⟨(R Z545 u79 79),Z5831,(R Z545 u79 79),(R Z545 u79 79)⟩,⟨(R u68 Z1864 68),Z7395,(R u68 Z1864 68),(R u68 Z1864 68)⟩,Z2859,(R Z4248 u126 126)⟩,⟨⟨(R u1 Z825 1),Z6449,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z2198,Z7707,Z2198,Z2198⟩,(R u57 Z3013 57),Z4636⟩,⟨⟨(R u86 Z1125 86),Z6901,(R u86 Z1125 86),(R u86 Z1125 86)⟩,(R u112 Z2484 112),Z3422,(R Z5282 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z5313 u90 90) u93 93),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u32 Z1202 32),(R Z6970 u64 64),(R u32 Z1202 32),(R u32 Z1202 32)⟩,(R u112 Z2504 112),Z3570⟩,⟨⟨Z281,(R Z5554 u93 93),Z281,Z281⟩,⟨(R (R (R Z1602 u79 79) u93 93) u96 96),(R Z7259 u31 31),(R (R (R Z1602 u79 79) u93 93) u96 96),(R (R (R Z1602 u79 79) u93 93) u96 96)⟩,(R u53 Z2731 53),Z3830⟩,⟨⟨(R u15 Z615 15),Z5923,(R u15 Z615 15),(R u15 Z615 15)⟩,⟨(R u103 Z2012 103),(R Z7473 u64 64),(R u103 Z2012 103),(R u103 Z2012 103)⟩,Z2910,(R Z4310 u90 90)⟩,⟨⟨Z954,Z6614,Z954,Z954⟩,⟨(R u42 Z2245 42),(R (R Z7795 u31 31) u64 64),(R u42 Z2245 42),(R u42 Z2245 42)⟩,(R u57 (R u53 Z3123 53) 57),Z4694⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z5382 u90 90),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1291,(R Z7030 u64 64),Z1291,Z1291⟩,Z2599,Z3615⟩,⟨⟨(R u68 Z366 68),(R (R Z5582 u93 93) u126 126),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u42 (R u38 Z1729 38) 42),Z7287,(R u42 (R u38 Z1729 38) 42),(R u42 (R u38 Z1729 38) 42)⟩,(R u117 Z2751 117),Z3875⟩,⟨⟨(R u78 Z691 78),Z6122,(R u78 Z691 78),(R u78 Z691 78)⟩,⟨(R u112 Z2073 112),(R Z7602 u31 31),(R u112 Z2073 112),(R u112 Z2073 112)⟩,(R u121 Z2936 121),(R Z4390 u93 93)⟩,⟨⟨(R u4 Z989 4),Z6682,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z2344,(R Z7850 u64 64),Z2344,Z2344⟩,Z3247,(R Z4726 u124 124)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z5422 u93 93),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1375,(R Z7142 u31 31),Z1375,Z1375⟩,Z2661,Z3712⟩,⟨⟨(R u42 Z456 42),Z5810,(R u42 Z456 42),(R u42 Z456 42)⟩,⟨(R u4 Z1831 4),Z7350,(R u4 Z1831 4),(R u4 Z1831 4)⟩,(R u53 Z2819 53),(R Z4200 u93 93)⟩,⟨⟨(R u15 Z720 15),(R Z6260 u31 31),(R u15 Z720 15),(R u15 Z720 15)⟩,⟨(R u42 Z2149 42),(R Z7677 u64 64),(R u42 Z2149 42),(R u42 Z2149 42)⟩,(R u57 Z2953 57),Z4600⟩,⟨⟨(R Z1044 u22 22),Z6818,(R Z1044 u22 22),(R Z1044 u22 22)⟩,(R u112 (R u103 Z2429 103) 112),Z3357,Z5217⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z5486 u126 126),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1418,Z7190,Z1418,Z1418⟩,Z2704,Z3775⟩,⟨⟨(R u4 Z554 4),(R (R Z5835 u124 124) u126 126),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u117 (R u103 Z1911 103) 117),Z7420,(R u117 (R u103 Z1911 103) 117),(R u117 (R u103 Z1911 103) 117)⟩,(R Z2880 u64 64),(R Z4255 u90 90)⟩,⟨⟨Z859,(R Z6490 u64 64),Z859,Z859⟩,⟨Z2213,Z7723,Z2213,Z2213⟩,(R u121 Z3037 121),(R Z4642 u126 126)⟩,⟨⟨Z1136,Z6913,Z1136,Z1136⟩,(R u112 Z2488 112),Z3488,Z5288⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5322 u90 90),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1215,(R Z6981 u64 64),Z1215,Z1215⟩,(R u57 (R u53 Z2518 53) 57),Z3577⟩,⟨⟨(R u4 Z335 4),(R Z5558 u93 93),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R (R u32 (R (R Z1628 u30 30) u31 31) 32) u64 64),(R (R Z7264 u31 31) u64 64),(R (R u32 (R (R Z1628 u30 30) u31 31) 32) u64 64),(R (R u32 (R (R Z1628 u30 30) u31 31) 32) u64 64)⟩,(R u53 Z2736 53),Z3841⟩,⟨⟨(R u78 Z679 78),Z5978,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R u103 Z2024 103),Z7483,(R u103 Z2024 103),(R u103 Z2024 103)⟩,(R u57 Z2918 57),Z4334⟩,⟨⟨Z964,Z6634,Z964,Z964⟩,⟨(R Z2267 u48 48),(R Z7807 u64 64),(R Z2267 u48 48),(R Z2267 u48 48)⟩,(R (R Z3180 u30 30) u64 64),(R Z4701 u126 126)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R Z5394 u90 90) u124 124),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R Z1311 u30 30),(R Z7036 u64 64),(R Z1311 u30 30),(R Z1311 u30 30)⟩,Z2607,Z3620⟩,⟨⟨(R u68 Z379 68),(R (R Z5586 u93 93) u126 126),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R (R Z1764 u102 102) u106 106),(R Z7292 u64 64),(R (R Z1764 u102 102) u106 106),(R (R Z1764 u102 102) u106 106)⟩,(R u53 Z2755 53),Z3879⟩,⟨⟨(R u94 (R u78 Z695 78) 94),Z6154,(R u94 (R u78 Z695 78) 94),(R u94 (R u78 Z695 78) 94)⟩,⟨(R u57 (R u42 Z2089 42) 57),(R Z7634 u31 31),(R u57 (R u42 Z2089 42) 57),(R u57 (R u42 Z2089 42) 57)⟩,(R u121 Z2941 121),(R (R Z4410 u93 93) u124 124)⟩,⟨⟨(R u68 Z1004 68),Z6696,(R u68 Z1004 68),(R u68 Z1004 68)⟩,(R u42 (R u38 Z2353 38) 42),Z3261,(R Z4731 u126 126)⟩⟩,⟨⟨⟨(R u4 Z157 4),(R Z5427 u93 93),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1388,(R Z7166 u64 64),Z1388,Z1388⟩,Z2667,Z3719⟩,⟨⟨(R u15 Z512 15),(R (R Z5814 u124 124) u126 126),(R u15 Z512 15),(R u15 Z512 15)⟩,⟨(R u4 Z1838 4),(R Z7366 u31 31),(R u4 Z1838 4),(R u4 Z1838 4)⟩,(R u117 (R u103 Z2835 103) 117),Z4223⟩,⟨⟨(R u32 (R u15 Z764 15) 32),(R Z6316 u31 31),(R u32 (R u15 Z764 15) 32),(R u32 (R u15 Z764 15) 32)⟩,⟨(R u42 Z2159 42),(R Z7684 u64 64),(R u42 Z2159 42),(R u42 Z2159 42)⟩,Z2999,(R Z4610 u124 124)⟩,⟨⟨(R u94 (R u86 Z1107 86) 94),(R (R Z6855 u31 31) u64 64),(R u94 (R u86 Z1107 86) 94),(R u94 (R u86 Z1107 86) 94)⟩,(R u112 (R u103 Z2435 103) 112),Z3375,(R Z5229 u93 93)⟩⟩,⟨⟨⟨(R u68 Z174 68),(R Z5496 u124 124),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R (R Z1444 u90 90) u124 124),Z7199,(R (R Z1444 u90 90) u124 124),(R (R Z1444 u90 90) u124 124)⟩,Z2715,Z3782⟩,⟨⟨(R u4 Z563 4),(R Z5855 u126 126),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u38 Z1928 38),Z7431,(R u38 Z1928 38),(R u38 Z1928 38)⟩,Z2894,(R Z4290 u90 90)⟩,⟨⟨(R Z887 u22 22),Z6517,(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z2224,(R Z7729 u64 64),Z2224,Z2224⟩,(R u121 Z3041 121),Z4647⟩,⟨⟨Z1158,Z6920,Z1158,Z1158⟩,(R u112 Z2492 112),Z3495,Z5298⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5326 u90 90),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1233 u96 96),(R Z6991 u64 64),(R Z1233 u96 96),(R Z1233 u96 96)⟩,(R u121 (R u117 Z2550 117) 121),Z3589⟩,⟨⟨(R u4 Z345 4),(R (R Z5563 u93 93) u124 124),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u65 Z1689 65),Z7270,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u117 Z2740 117),Z3860⟩,⟨⟨(R u78 Z683 78),Z6006,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u103 Z2028 103),(R Z7511 u64 64),(R u103 Z2028 103),(R u103 Z2028 103)⟩,(R u57 Z2927 57),Z4354⟩,⟨⟨(R u4 Z973 4),Z6654,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z2299,(R Z7829 u64 64),Z2299,Z2299⟩,(R (R Z3184 u30 30) u64 64),(R Z4715 u126 126)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R Z5406 u90 90) u126 126),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1349,(R Z7081 u64 64),Z1349,Z1349⟩,Z2611,Z3674⟩,⟨⟨(R u1 Z398 1),(R Z5793 u124 124),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u103 Z1802 103),Z7303,(R u103 Z1802 103),(R u103 Z1802 103)⟩,(R u53 (R u38 Z2761 38) 53),Z3883⟩,⟨⟨(R u15 Z706 15),Z6202,(R u15 Z706 15),(R u15 Z706 15)⟩,⟨(R u121 Z2125 121),(R Z7642 u64 64),(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u121 Z2945 121),(R Z4417 u93 93)⟩,⟨⟨(R u68 Z1012 68),(R Z6730 u64 64),(R u68 Z1012 68),(R u68 Z1012 68)⟩,(R u112 (R u78 Z2378 78) 112),Z3331,(R Z5202 u90 90)⟩⟩,⟨⟨⟨(R u68 Z162 68),Z5475,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1392,Z7176,Z1392,Z1392⟩,Z2677,Z3735⟩,⟨⟨(R Z540 u79 79),Z5827,(R Z540 u79 79),(R Z540 u79 79)⟩,⟨(R u68 Z1859 68),(R Z7387 u64 64),(R u68 Z1859 68),(R u68 Z1859 68)⟩,(R u117 Z2845 117),Z4238⟩,⟨⟨Z811,Z6336,Z811,Z811⟩,⟨Z2191,(R Z7700 u31 31),Z2191,Z2191⟩,(R u57 Z3003 57),Z4620⟩,⟨⟨(R u94 (R u86 Z1117 86) 94),(R Z6873 u64 64),(R u94 (R u86 Z1117 86) 94),(R u94 (R u86 Z1117 86) 94)⟩,(R u103 Z2444 103),Z3412,(R (R Z5233 u93 93) u126 126)⟩⟩,⟨⟨⟨(R u65 Z212 65),(R Z5501 u126 126),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R (R Z1469 u30 30) u31 31),Z7234,(R (R Z1469 u30 30) u31 31),(R (R Z1469 u30 30) u31 31)⟩,(R u53 Z2721 53),Z3787⟩,⟨⟨(R u68 Z580 68),(R Z5863 u124 124),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u38 Z1942 38),Z7441,(R u38 Z1942 38),(R u38 Z1942 38)⟩,Z2901,(R Z4298 u90 90)⟩,⟨⟨(R Z914 u90 90),(R Z6530 u64 64),(R Z914 u90 90),(R Z914 u90 90)⟩,⟨Z2235,(R Z7771 u31 31),Z2235,Z2235⟩,Z3072,Z4680⟩,⟨⟨Z1165,(R Z6931 u64 64),Z1165,Z1165⟩,(R u112 Z2496 112),Z3517,Z5303⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z5310 u124 124) u126 126),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1182,Z6943,Z1182,Z1182⟩,(R u112 Z2501 112),Z3563⟩,⟨⟨Z225,(R Z5507 u124 124),Z225,Z225⟩,⟨Z1597,Z7245,Z1597,Z1597⟩,(R u53 Z2726 53),Z3827⟩,⟨⟨(R u68 Z590 68),(R Z5870 u124 124),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u103 Z2007 103),(R (R Z7460 u31 31) u64 64),(R u103 Z2007 103),(R u103 Z2007 103)⟩,Z2907,(R (R Z4306 u90 90) u126 126)⟩,⟨⟨Z942,Z6602,Z942,Z942⟩,⟨Z2240,(R (R Z7790 u31 31) u64 64),Z2240,Z2240⟩,(R u57 (R u53 Z3110 53) 57),(R Z4688 u126 126)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R (R Z5337 u90 90) u93 93) u124 124),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u57 Z1250 57),Z7018,(R u57 Z1250 57),(R u57 Z1250 57)⟩,Z2581,Z3596⟩,⟨⟨(R u4 Z353 4),(R (R Z5579 u93 93) u126 126),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1712,(R Z7282 u64 64),Z1712,Z1712⟩,(R u117 Z2745 117),Z3868⟩,⟨⟨(R u94 (R u78 Z688 78) 94),Z6088,(R u94 (R u78 Z688 78) 94),(R u94 (R u78 Z688 78) 94)⟩,⟨(R u112 (R u103 Z2061 103) 112),(R Z7563 u64 64),(R u112 (R u103 Z2061 103) 112),(R u112 (R u103 Z2061 103) 112)⟩,(R u121 Z2933 121),(R Z4364 u126 126)⟩,⟨⟨(R u4 Z984 4),Z6674,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z2321,Z7844,Z2321,Z2321⟩,(R (R Z3235 u31 31) u64 64),(R (R Z4722 u124 124) u126 126)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R (R Z5415 u90 90) u124 124) u126 126),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1372,Z7123,Z1372,Z1372⟩,Z2649,Z3696⟩,⟨⟨(R u65 Z428 65),Z5806,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u4 Z1825 4),(R Z7342 u64 64),(R u4 Z1825 4),(R u4 Z1825 4)⟩,(R u53 Z2808 53),(R Z4192 u90 90)⟩,⟨⟨(R u15 Z714 15),Z6226,(R u15 Z714 15),(R u15 Z714 15)⟩,⟨(R u42 Z2143 42),(R (R Z7659 u31 31) u64 64),(R u42 Z2143 42),(R u42 Z2143 42)⟩,(R u57 Z2950 57),Z4592⟩,⟨⟨(R u53 Z1038 53),Z6785,(R u53 Z1038 53),(R u53 Z1038 53)⟩,(R u15 Z2420 15),Z3352,(R Z5208 u93 93)⟩⟩,⟨⟨⟨(R u68 Z167 68),Z5483,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u32 Z1407 32),Z7185,(R u32 Z1407 32),(R u32 Z1407 32)⟩,Z2693,Z3754⟩,⟨⟨Z546,(R Z5832 u124 124),Z546,Z546⟩,⟨Z1871,(R Z7396 u64 64),Z1871,Z1871⟩,Z2865,Z4250⟩,⟨⟨(R u65 Z840 65),Z6462,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z2207,Z7708,Z2207,Z2207⟩,(R u57 Z3014 57),(R Z4637 u124 124)⟩,⟨⟨Z1129,Z6902,Z1129,Z1129⟩,(R u112 Z2485 112),Z3424,(R Z5283 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z5318 u90 90),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z1205 u22 22),Z6971,(R Z1205 u22 22),(R Z1205 u22 22)⟩,(R u112 Z2505 112),Z3572⟩,⟨⟨(R u103 Z317 103),(R Z5555 u93 93),(R u103 Z317 103),(R u103 Z317 103)⟩,⟨(R (R (R Z1603 u79 79) u93 93) u96 96),(R Z7260 u31 31),(R (R (R Z1603 u79 79) u93 93) u96 96),(R (R (R Z1603 u79 79) u93 93) u96 96)⟩,(R u53 Z2732 53),Z3833⟩,⟨⟨(R u78 Z632 78),Z5958,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R u103 Z2018 103),Z7475,(R u103 Z2018 103),(R u103 Z2018 103)⟩,Z2911,(R Z4311 u90 90)⟩,⟨⟨Z956,Z6618,Z956,Z956⟩,⟨Z2252,(R (R Z7796 u31 31) u64 64),Z2252,Z2252⟩,(R u121 (R u117 Z3142 117) 121),Z4696⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z5387 u90 90) u124 124),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1296,Z7031,Z1296,Z1296⟩,Z2600,Z3616⟩,⟨⟨(R u68 Z367 68),(R Z5583 u93 93),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R (R Z1760 u102 102) u106 106),(R Z7289 u64 64),(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,(R u117 Z2752 117),Z3876⟩,⟨⟨(R u94 (R u78 Z692 78) 94),Z6126,(R u94 (R u78 Z692 78) 94),(R u94 (R u78 Z692 78) 94)⟩,⟨(R u112 Z2076 112),(R (R Z7604 u31 31) u64 64),(R u112 Z2076 112),(R u112 Z2076 112)⟩,(R u121 Z2937 121),(R Z4406 u93 93)⟩,⟨⟨(R u4 Z990 4),(R Z6686 u64 64),(R u4 Z990 4),(R u4 Z990 4)⟩,Z2345,Z3258,(R Z4728 u124 124)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z5423 u93 93),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1381,Z7149,Z1381,Z1381⟩,Z2662,Z3713⟩,⟨⟨(R Z461 u14 14),(R Z5811 u124 124),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R u4 Z1834 4),(R Z7352 u64 64),(R u4 Z1834 4),(R u4 Z1834 4)⟩,(R u53 Z2821 53),Z4218⟩,⟨⟨(R u15 Z723 15),Z6262,(R u15 Z723 15),(R u15 Z723 15)⟩,⟨(R u42 Z2151 42),Z7678,(R u42 Z2151 42),(R u42 Z2151 42)⟩,(R u57 (R u42 Z2954 42) 57),Z4602⟩,⟨⟨(R u117 (R u86 Z1053 86) 117),(R Z6828 u64 64),(R u117 (R u86 Z1053 86) 117),(R u117 (R u86 Z1053 86) 117)⟩,(R u112 Z2430 112),Z3359,(R Z5220 u126 126)⟩⟩,⟨⟨⟨(R u68 Z171 68),Z5487,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R (R Z1441 u90 90) u96 96),Z7191,(R (R Z1441 u90 90) u96 96),(R (R Z1441 u90 90) u96 96)⟩,Z2705,Z3776⟩,⟨⟨(R u4 Z557 4),(R Z5836 u124 124),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u117 (R u103 Z1913 103) 117),Z7423,(R u117 (R u103 Z1913 103) 117),(R u117 (R u103 Z1913 103) 117)⟩,(R Z2881 u64 64),(R Z4256 u90 90)⟩,⟨⟨Z864,(R Z6492 u64 64),Z864,Z864⟩,⟨Z2219,(R Z7726 u64 64),Z2219,Z2219⟩,(R u121 Z3038 121),(R Z4644 u126 126)⟩,⟨⟨(R Z1151 u31 31),Z6914,(R Z1151 u31 31),(R Z1151 u31 31)⟩,(R u112 Z2489 112),Z3489,(R Z5289 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5323 u90 90),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1218,(R Z6983 u31 31),Z1218,Z1218⟩,(R u57 (R u53 Z2525 53) 57),Z3579⟩,⟨⟨(R u4 Z339 4),(R Z5560 u93 93),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R (R u32 (R (R Z1629 u30 30) u31 31) 32) u64 64),Z7266,(R (R u32 (R (R Z1629 u30 30) u31 31) 32) u64 64),(R (R u32 (R (R Z1629 u30 30) u31 31) 32) u64 64)⟩,(R u117 Z2737 117),Z3854⟩,⟨⟨(R u78 Z680 78),Z5985,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R u103 Z2025 103),(R Z7485 u64 64),(R u103 Z2025 103),(R u103 Z2025 103)⟩,(R u57 Z2920 57),Z4338⟩,⟨⟨Z966,Z6638,Z966,Z966⟩,⟨(R u112 Z2273 112),(R Z7811 u64 64),(R u112 Z2273 112),(R u112 Z2273 112)⟩,(R (R Z3181 u30 30) u64 64),(R Z4704 u126 126)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R Z5395 u90 90) u126 126),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R Z1313 u30 30),(R Z7044 u31 31),(R Z1313 u30 30),(R Z1313 u30 30)⟩,Z2608,Z3647⟩,⟨⟨Z387,Z5790,Z387,Z387⟩,⟨Z1765,Z7295,Z1765,Z1765⟩,(R u53 (R u38 Z2756 38) 53),Z3880⟩,⟨⟨(R u94 (R u78 Z697 78) 94),Z6156,(R u94 (R u78 Z697 78) 94),(R u94 (R u78 Z697 78) 94)⟩,⟨(R u57 Z2095 57),Z7635,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u121 Z2942 121),(R (R Z4412 u93 93) u124 124)⟩,⟨⟨(R u68 Z1006 68),(R Z6698 u64 64),(R u68 Z1006 68),(R u68 Z1006 68)⟩,(R u42 Z2354 42),Z3263,(R Z4732 u126 126)⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R Z5428 u93 93) u124 124),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1389,Z7167,Z1389,Z1389⟩,Z2668,Z3726⟩,⟨⟨Z517,(R Z5815 u124 124),Z517,Z517⟩,⟨(R u68 Z1848 68),(R Z7367 u31 31),(R u68 Z1848 68),(R u68 Z1848 68)⟩,(R u117 Z2836 117),Z4230⟩,⟨⟨(R u32 (R u15 Z766 15) 32),Z6318,(R u32 (R u15 Z766 15) 32),(R u32 (R u15 Z766 15) 32)⟩,⟨(R u42 Z2161 42),(R Z7686 u64 64),(R u42 Z2161 42),(R u42 Z2161 42)⟩,(R u57 Z3000 57),(R Z4614 u126 126)⟩,⟨⟨(R u94 (R u86 Z1113 86) 94),Z6860,(R u94 (R u86 Z1113 86) 94),(R u94 (R u86 Z1113 86) 94)⟩,(R u103 Z2438 103),Z3376,(R Z5230 u93 93)⟩⟩,⟨⟨⟨(R u1 Z180 1),(R Z5497 u126 126),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R (R Z1445 u96 96) u124 124),(R Z7201 u64 64),(R (R Z1445 u96 96) u124 124),(R (R Z1445 u96 96) u124 124)⟩,(R Z2716 u124 124),Z3783⟩,⟨⟨(R u4 Z566 4),(R Z5858 u126 126),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u38 Z1935 38),(R Z7433 u64 64),(R u38 Z1935 38),(R u38 Z1935 38)⟩,Z2895,(R Z4293 u90 90)⟩,⟨⟨Z888,Z6519,Z888,Z888⟩,⟨Z2230,(R Z7731 u64 64),Z2230,Z2230⟩,Z3061,Z4648⟩,⟨⟨Z1160,(R Z6923 u31 31),Z1160,Z1160⟩,(R u112 Z2493 112),Z3498,Z5299⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z5331 u90 90) u93 93),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1235,(R Z7005 u31 31),Z1235,Z1235⟩,(R u121 (R u117 Z2551 117) 121),Z3591⟩,⟨⟨(R u4 Z346 4),(R (R Z5564 u93 93) u126 126),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u65 Z1692 65),(R Z7271 u64 64),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u117 Z2741 117),Z3861⟩,⟨⟨(R u94 (R u78 Z684 78) 94),Z6014,(R u94 (R u78 Z684 78) 94),(R u94 (R u78 Z684 78) 94)⟩,⟨(R u103 Z2029 103),Z7518,(R u103 Z2029 103),(R u103 Z2029 103)⟩,(R u57 Z2928 57),Z4356⟩,⟨⟨(R u4 Z976 4),Z6658,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z2316,(R Z7831 u64 64),Z2316,Z2316⟩,Z3211,(R Z4716 u126 126)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z5407 u90 90),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R Z1362 u31 31),(R Z7109 u31 31),(R Z1362 u31 31),(R Z1362 u31 31)⟩,Z2623,Z3675⟩,⟨⟨(R u65 Z415 65),(R Z5794 u126 126),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u103 Z1808 103),Z7304,(R u103 Z1808 103),(R u103 Z1808 103)⟩,(R u117 Z2780 117),Z3884⟩,⟨⟨(R u15 Z707 15),Z6206,(R u15 Z707 15),(R u15 Z707 15)⟩,⟨(R u121 Z2126 121),(R Z7654 u31 31),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z2946,(R Z4418 u93 93)⟩,⟨⟨(R u68 Z1013 68),(R Z6755 u31 31),(R u68 Z1013 68),(R u68 Z1013 68)⟩,Z2401,Z3337,(R Z5204 u90 90)⟩⟩,⟨⟨⟨(R u68 Z163 68),Z5477,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1393,Z7177,Z1393,Z1393⟩,Z2678,Z3737⟩,⟨⟨(R Z541 u79 79),Z5828,(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R u68 Z1860 68),(R Z7391 u64 64),(R u68 Z1860 68),(R u68 Z1860 68)⟩,(R u117 (R u103 Z2846 103) 117),Z4240⟩,⟨⟨(R u1 Z814 1),Z6370,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z2193,(R Z7701 u31 31),Z2193,Z2193⟩,(R u57 Z3010 57),Z4628⟩,⟨⟨(R u94 (R u86 Z1119 86) 94),Z6878,(R u94 (R u86 Z1119 86) 94),(R u94 (R u86 Z1119 86) 94)⟩,(R u112 Z2481 112),Z3413,(R Z5234 u93 93)⟩⟩,⟨⟨⟨(R u65 Z213 65),(R Z5503 u124 124),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R (R Z1470 u30 30) u31 31),Z7235,(R (R Z1470 u30 30) u31 31),(R (R Z1470 u30 30) u31 31)⟩,(R u53 Z2722 53),Z3789⟩,⟨⟨(R u68 Z581 68),(R Z5864 u126 126),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u38 Z1945 38),(R Z7443 u64 64),(R u38 Z1945 38),(R u38 Z1945 38)⟩,Z2903,(R Z4300 u90 90)⟩,⟨⟨Z917,(R Z6570 u31 31),Z917,Z917⟩,⟨Z2236,(R (R Z7775 u31 31) u64 64),Z2236,Z2236⟩,(R Z3073 u64 64),(R Z4682 u124 124)⟩,⟨⟨Z1169,Z6934,Z1169,Z1169⟩,(R u112 Z2497 112),Z3540,(R Z5304 u124 124)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19162 ok19162)
