import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def s19823 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 11677679662) (lf 286725) (lf 286725)) (node (lf 11142328842871013457934) (lf 9372026971011221946454) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 1777753) (lf 8191147086930162090010) (lf 1777753) (lf 1777753)) (lf 3195149)) (node (node (lf 11476787339) (lf 1015898) (lf 11476787339) (lf 11476787339)) (node (lf 9002857885867424645268) (lf 1022413882368851988) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 9003074083391570215076) (lf 1153029269363392572) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3424599)) (node (node (lf 2214797335) (lf 1144013269855010868) (lf 2214797335) (lf 2214797335)) (node (lf 139650796011694) (lf 140752723509296) (lf 139650796011694) (lf 139650796011694)) (lf 7584211047) (lf 1089626)) (node (node (lf 11476967587) (lf 117653516222540) (lf 11476967587) (lf 11476967587)) (node (lf 14966988943) (lf 8191075022739054264334) (lf 14966988943) (lf 14966988943)) (lf 16443547829) (lf 8926494796))) (node (node (node (lf 1335435) (lf 139650057355316) (lf 1335435) (lf 1335435)) (node (lf 7583703081) (lf 1080989263216902244) (lf 7583703081) (lf 7583703081)) (node (lf 69825364451415) (lf 8191183119025716002848) (lf 69825364451415) (lf 69825364451415)) (lf 3309861)) (node (node (lf 2214731789) (lf 6862999539014284247086) (lf 2214731789) (lf 2214731789)) (node (lf 135802505322647) (lf 140752723296278) (lf 135802505322647) (lf 135802505322647)) (lf 66528037642343) (lf 3391845)) (node (node (lf 1269787) (lf 837769594571014198) (lf 1269787) (lf 1269787)) (node (lf 1613893) (lf 1044959920737026108) (lf 1613893) (lf 1613893)) (lf 1974385) (lf 95666437832750)) (node (node (lf 1368103) (lf 139646433181772) (lf 1368103) (lf 1368103)) (node (lf 16174948553) (lf 1153040261392826382) (lf 16174948553) (lf 16174948553)) (lf 16577650871) (lf 9060679764))) (node (node (node (lf 188423) (lf 125356808634426) (lf 188423) (lf 188423)) (node (lf 92484965266054652776169490) (lf 1022401787203895308) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 17248805025) (lf 1153018272770555942) (lf 17248805025) (lf 17248805025)) (lf 3359035)) (node (node (lf 1543675923) (lf 1080959575597416494) (lf 1543675923) (lf 1543675923)) (node (lf 101717107974313) (lf 1022418281220735008) (lf 101717107974313) (lf 101717107974313)) (lf 1080992018976014504) (lf 3359091)) (node (node (lf 12684894357) (lf 100063611928630) (lf 12684894357) (lf 12684894357)) (node (lf 5436416071) (lf 1044959921408114758) (lf 5436416071) (lf 5436416071)) (lf 974965) (lf 1144013269854748677)) (node (node (lf 8486322024707362447494) (lf 117655797940308) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 48933972254741) (lf 8559982887014198624278) (lf 48933972254741) (lf 48933972254741)) (lf 1711436586065690684) (lf 8926462042))) (node (node (node (lf 1187973) (lf 15301640276) (lf 1187973) (lf 1187973)) (node (lf 33538661720085) (lf 1022399588314824718) (lf 33538661720085) (lf 33538661720085)) (node (lf 1892579) (lf 1153035865627951152) (lf 1892579) (lf 1892579)) (lf 3342661)) (node (node (lf 10182981059645284720644) (lf 819754094268170292) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 9224218816401005428890) (lf 140752723410980) (lf 9224218816401005428890) (lf 9224218816401005428890)) (lf 1958115) (lf 3539325)) (node (node (lf 1812127759) (lf 102262635135034) (lf 1812127759) (lf 1812127759)) (node (lf 15638077641) (lf 1153002877996924942) (lf 15638077641) (lf 15638077641)) (lf 2023603) (lf 1144014369970962486)) (node (node (lf 11879653541) (lf 126452159529044) (lf 11879653541) (lf 11879653541)) (node (lf 119311441748119) (lf 8191201127926667378710) (lf 119311441748119) (lf 119311441748119)) (lf 9445881521099197104318) (lf 1144040757645852677)))) (node (node (node (node (lf 548871) (lf 11677958190) (lf 548871) (lf 548871)) (node (lf 97318524477583) (lf 1144039658134208602) (lf 97318524477583) (lf 97318524477583)) (node (lf 12691760790363645214744) (lf 1153024869035114522) (lf 12691760790363645214744) (lf 12691760790363645214744)) (lf 3178773)) (node (node (lf 7453250302387237781643) (lf 15301804132) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 30239992635415) (lf 1022435872601735188) (lf 30239992635415) (lf 30239992635415)) (node (lf 108203214782563847118798886) (lf 1153043563014766652) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3277145)) (node (node (lf 5972893717) (lf 8486529193584326639668) (lf 5972893717) (lf 5972893717)) (node (lf 3825606689) (lf 1022424879901212728) (lf 3825606689) (lf 3825606689)) (lf 7449927727) (lf 16107233392)) (node (node (lf 55528894308389) (lf 8053751884) (lf 55528894308389) (lf 55528894308389)) (node (lf 999913480043151502) (lf 6789194530728616263694) (lf 999913480043151502) (lf 999913480043151502)) (lf 8121147479) (lf 139646903238732))) (node (node (node (lf 1597603) (lf 117659958689846) (lf 1597603) (lf 1597603)) (node (lf 131953275027624) (lf 1144039658134405220) (lf 131953275027624) (lf 131953275027624)) (node (lf 1576329145188302934) (lf 999903581619077152) (lf 1576329145188302934) (lf 1576329145188302934)) (lf 3162411)) (node (node (lf 5436088337) (lf 819750795733286958) (lf 5436088337) (lf 5436088337)) (node (lf 9076653869361651925142) (lf 1022418280818081818) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 66528037642313) (lf 3539301)) (node (node (lf 12550627475) (lf 100061598548022) (lf 12550627475) (lf 12550627475)) (node (lf 109964384813188) (lf 124808529952848) (lf 109964384813188) (lf 109964384813188)) (lf 13577312605488510992464) (lf 95666438111278)) (node (node (lf 88858040197222780681601030) (lf 1080990361923141708) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 16174948497) (lf 8191093040436098662420) (lf 16174948497) (lf 16174948497)) (lf 13872496543863466164312) (lf 117653784674311))) (node (node (node (lf 1237127) (lf 12483264570) (lf 1237127) (lf 1237127)) (node (lf 12148170899) (lf 1022413881831981068) (lf 12148170899) (lf 12148170899)) (node (lf 2105553) (lf 1153049059096592422) (lf 2105553) (lf 2105553)) (lf 3506491)) (node (node (lf 10403094675) (lf 963865983809404974) (lf 10403094675) (lf 10403094675)) (node (lf 101717040857240) (lf 1022435873407041568) (lf 101717040857240) (lf 101717040857240)) (lf 892971) (lf 3408249)) (node (node (lf 1548449) (lf 1144014369366933558) (lf 1548449) (lf 1548449)) (node (lf 5973286981) (lf 140752723771472) (lf 5973286981) (lf 5973286981)) (lf 974931) (lf 837769595174993974)) (node (node (lf 3288670247) (lf 126450683035732) (lf 3288670247) (lf 3288670247)) (node (lf 1761367) (lf 6936696430122569564182) (lf 1761367) (lf 1761367)) (lf 1720444884832141422) (lf 139646433181703))) (node (node (node (lf 1253521) (lf 17046683732) (lf 1253521) (lf 1253521)) (node (lf 103916265447589) (lf 1022418280012775438) (lf 103916265447589) (lf 103916265447589)) (node (lf 57731139018789) (lf 1153024871048380472) (lf 57731139018789) (lf 57731139018789)) (lf 3457357)) (node (node (lf 1237015) (lf 8486340042399976734772) (lf 1237015) (lf 1237015)) (node (lf 8389107771) (lf 1022424878693253158) (lf 8389107771) (lf 8389107771)) (lf 1859755) (lf 3441023)) (node (node (lf 1288081172219478030) (lf 963872582892437562) (lf 1288081172219478030) (lf 1288081172219478030)) (node (lf 1663171) (lf 6789077437138304417806) (lf 1663171) (lf 1663171)) (lf 9224480056518695862450) (lf 963872583764852794)) (node (node (lf 15637815465) (lf 1144046255204073556) (lf 15637815465) (lf 15637815465)) (node (lf 119311441649815) (lf 8191291199919214952470) (lf 119311441649815) (lf 119311441649815)) (lf 3162371) (lf 131950321827952)))) (node (node (node (node (lf 77978150488493595035746308) (lf 12080218164) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 105015105872015) (lf 1144040757645852762) (lf 105015105872015) (lf 105015105872015)) (node (lf 14564384921) (lf 1153040262198132762) (lf 14564384921) (lf 14564384921)) (lf 3326229)) (node (node (lf 1171471) (lf 15436021862) (lf 1171471) (lf 1171471)) (node (lf 101717107957911) (lf 1022405086409916438) (lf 101717107957911) (lf 101717107957911)) (node (lf 135805189808295) (lf 1153040265822011472) (lf 135805189808295) (lf 135805189808295)) (lf 3440987)) (node (node (lf 10268893333) (lf 8855473082258443518004) (lf 10268893333) (lf 10268893333)) (node (lf 175925618933792) (lf 140749837197368) (lf 175925618933792) (lf 175925618933792)) (lf 1974511) (lf 17046741118)) (node (node (lf 10773348927598900822020) (lf 1035945568885194828) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1071978770662473870) (lf 8191183109130111352846) (lf 1071978770662473870) (lf 1071978770662473870)) (lf 8523800631) (lf 117656670355540))) (node (node (node (lf 172037) (lf 131953610063926) (lf 172037) (lf 172037)) (node (lf 1466419) (lf 1144040757646032998) (lf 1466419) (lf 1466419)) (node (lf 17114587351) (lf 1153040262600785952) (lf 17114587351) (lf 17114587351)) (lf 3424565)) (node (node (lf 11879456911) (lf 963865983540887598) (lf 11879456911) (lf 11879456911)) (node (lf 1515577) (lf 1022435873004388378) (lf 1515577) (lf 1515577)) (lf 132506789404901) (lf 3309929)) (node (node (lf 10805797005) (lf 1144014369366573110) (lf 10805797005) (lf 10805797005)) (node (lf 1630279) (lf 1022425980218163268) (lf 1630279) (lf 1630279)) (lf 132506789224625) (lf 837768495663366196)) (node (node (lf 127005875314855) (lf 131949717749836) (lf 127005875314855) (lf 127005875314855)) (node (lf 5704933443) (lf 1153022669609173012) (lf 5704933443) (lf 5704933443)) (lf 1040507) (lf 1026938371845161046))) (node (node (node (lf 598023) (lf 737356) (lf 598023) (lf 598023)) (node (lf 12550824099) (lf 1022424876948422668) (lf 12550824099) (lf 12550824099)) (node (lf 14564335777) (lf 1153022671488221232) (lf 14564335777) (lf 14564335777)) (lf 3408193)) (node (node (lf 14161207443) (lf 1035923578652672046) (lf 14161207443) (lf 14161207443)) (node (lf 11585104750433446281258) (lf 140754333990944) (lf 11585104750433446281258) (lf 11585104750433446281258)) (lf 811083) (lf 3187075)) (node (node (lf 1548429) (lf 102260621803578) (lf 1548429) (lf 1548429)) (node (lf 7047159881) (lf 1044959923018727518) (lf 7047159881) (lf 7047159881)) (lf 111830139851395718072385586) (lf 100064484343862)) (node (node (lf 3825541157) (lf 139646433181780) (lf 3825541157) (lf 3825541157)) (node (lf 52232775720983) (lf 6789194535126662774806) (lf 52232775720983) (lf 52232775720983)) (lf 141304358953151) (lf 1080989263955099748))) (node (node (node (lf 1646745) (lf 131955757547606) (lf 1646745) (lf 1646745)) (node (lf 134702591025317) (lf 1022431474152505358) (lf 134702591025317) (lf 134702591025317)) (node (lf 130307766132933) (lf 1153030368606601272) (lf 130307766132933) (lf 130307766132933)) (lf 3260753)) (node (node (lf 118209782161559) (lf 98964368621620) (lf 118209782161559) (lf 118209782161559)) (node (lf 105015911309487) (lf 140752723427366) (lf 105015911309487) (lf 105015911309487)) (lf 7584194661) (lf 11678031918)) (node (node (lf 1319057) (lf 102262903619642) (lf 1319057) (lf 1319057)) (node (lf 12249124496039062568972) (lf 5903651735997144842254) (lf 12249124496039062568972) (lf 12249124496039062568972)) (lf 8121131093) (lf 1144016568994218042)) (node (node (lf 3154468875) (lf 1080981565830021206) (lf 3154468875) (lf 3154468875)) (node (lf 135804653068439) (lf 6493974574551758274586) (lf 135804653068439) (lf 135804653068439)) (lf 3383707) (lf 139646903238776)))) (node (node (node (node (lf 1597573) (lf 126455917625396) (lf 1597573) (lf 1597573)) (node (lf 1450033) (lf 139646433427546) (lf 1450033) (lf 1450033)) (node (lf 12765696389844702937114) (lf 855780696961450016) (lf 12765696389844702937114) (lf 12765696389844702937114)) (lf 3359007)) (node (node (lf 1187857) (lf 139654083887216) (lf 1187857) (lf 1187857)) (node (lf 135802102669463) (lf 1022425977131155478) (lf 135802102669463) (lf 135802102669463)) (lf 1908841) (lf 3244383)) (node (node (lf 12416393365) (lf 1144013269855305780) (lf 12416393365) (lf 12416393365)) (node (lf 13356277955) (lf 1022424880169648188) (lf 13356277955) (lf 13356277955)) (lf 16040911023) (lf 819750798618968110)) (node (node (lf 1026913085091496068) (lf 1144031961552699468) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 1513254010118275088) (lf 999903580411117582) (lf 1513254010118275088) (lf 1513254010118275088)) (lf 17114783959) (lf 125351037140999))) (node (node (node (lf 1220741) (lf 12482871354) (lf 1220741) (lf 1220741)) (node (lf 3691405347) (lf 139646433460344) (lf 3691405347) (lf 3691405347)) (node (lf 1826977) (lf 1153018272636338212) (lf 1826977) (lf 1826977)) (lf 3473719)) (node (node (lf 11879587985) (lf 95665833738286) (lf 11879587985) (lf 11879587985)) (node (lf 3825655833) (lf 140754333941786) (lf 3825655833) (lf 3825655833)) (lf 1080992019110461608) (lf 3408241)) (node (node (lf 12684845205) (lf 963870381855916086) (lf 12684845205) (lf 12684845205)) (node (lf 127008023060679) (lf 1044959921273897028) (lf 127008023060679) (lf 127008023060679)) (lf 8892402629997261095088) (lf 1035926879268028468)) (node (node (lf 127005875364007) (lf 139646433460300) (lf 127005875364007) (lf 127005875364007)) (node (lf 14430134467) (lf 6789095455934860443670) (lf 14430134467) (lf 14430134467)) (lf 2056379) (lf 1144031962157006934))) (node (node (node (lf 1187975) (lf 1015884) (lf 1187975) (lf 1187975)) (node (lf 29140480991253) (lf 1022439170599796748) (lf 29140480991253) (lf 29140480991253)) (node (lf 827491) (lf 999903582692818992) (lf 827491) (lf 827491)) (lf 3547567)) (node (node (lf 1220629) (lf 95665834098734) (lf 1220629) (lf 1220629)) (node (lf 105016045559963) (lf 1022420480512458788) (lf 105016045559963) (lf 105016045559963)) (lf 1958125) (lf 3416479)) (node (node (lf 6375612443) (lf 1144016568389828666) (lf 6375612443) (lf 6375612443)) (node (lf 15638012103) (lf 6789194529629104635916) (lf 15638012103) (lf 15638012103)) (lf 2007251) (lf 100063611633669)) (node (node (lf 11342766245) (lf 125352647884884) (lf 11342766245) (lf 11342766245)) (node (lf 103367511432038939215151126) (lf 1153018271696814102) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 140204310257855) (lf 1144039658604183652))) (node (node (node (lf 2885787659) (lf 15301640282) (lf 2885787659) (lf 2885787659)) (node (lf 9002857885867424759972) (lf 140754333843470) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 134705543946405) (lf 1153040264211398712) (lf 134705543946405) (lf 134705543946405)) (lf 3473749)) (node (node (lf 7896026202252887867526) (lf 1035926877187506228) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 105015844192430) (lf 1022431476434206768) (lf 105015844192430) (lf 105015844192430)) (lf 7315693645) (lf 12483338298)) (node (node (lf 3422855203) (lf 9372026955618059157562) (lf 3422855203) (lf 3422855203)) (node (lf 14027415695) (lf 6493974567954688507918) (lf 14027415695) (lf 14027415695)) (lf 8389566517) (lf 125353251864652)) (node (node (lf 12550758539) (lf 8486529212276024311894) (lf 12550758539) (lf 12550758539)) (node (lf 9076798002144061571222) (lf 1153009475872096282) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3260681) (lf 100067235512366))))) (node (node (node (node (node (lf 90119) (lf 125356003328046) (lf 90119) (lf 90119)) (node (lf 11142328842871013425166) (lf 117656066654294) (lf 11142328842871013425166) (lf 11142328842871013425166)) (node (lf 66526426882133) (lf 1153018271965249562) (lf 66526426882133) (lf 66526426882133)) (lf 3244301)) (node (node (lf 13624270987) (lf 17046683738) (lf 13624270987) (lf 13624270987)) (node (lf 1499191) (lf 1022418280415428628) (lf 1499191) (lf 1499191)) (node (lf 1892455) (lf 1153030368875036732) (lf 1892455) (lf 1892455)) (lf 3490135)) (node (node (lf 3825410071) (lf 963869284625989684) (lf 3825410071) (lf 3825410071)) (node (lf 4094107697) (lf 140754334122032) (lf 4094107697) (lf 4094107697)) (lf 8523751535) (lf 15301910628)) (node (node (lf 11476983971) (lf 6040485964) (lf 11476983971) (lf 11476983971)) (node (lf 14966939791) (lf 1153009475066789902) (lf 14966939791) (lf 14966939791)) (lf 2023543) (lf 8322121735))) (node (node (node (lf 1597579) (lf 102266795671606) (lf 1597579) (lf 1597579)) (node (lf 7583703057) (lf 9372026978707803340900) (lf 7583703057) (lf 7583703057)) (node (lf 6376087639) (lf 1153022670414479392) (lf 6376087639) (lf 6376087639)) (lf 3162407)) (node (node (lf 3288473613) (lf 810743596075876398) (lf 3288473613) (lf 3288473613)) (node (lf 135801968320663) (lf 1022405086678351898) (lf 135801968320663) (lf 135801968320663)) (lf 66528037642341) (lf 3424613)) (node (node (lf 6107127827) (lf 9371783759039157452854) (lf 6107127827) (lf 6107127827)) (node (lf 55531042086981) (lf 140752723607612) (lf 55531042086981) (lf 55531042086981)) (lf 62129856913489) (lf 1026916381478387758)) (node (node (lf 30239724216359) (lf 1035953265466703948) (lf 30239724216359) (lf 30239724216359)) (node (lf 1974481) (lf 1153043559927758862) (lf 1974481) (lf 1974481)) (lf 66528440295513) (lf 9060712532))) (node (node (node (lf 319495) (lf 126456320278586) (lf 319495) (lf 319495)) (node (lf 12282405043) (lf 1022405085738827788) (lf 12282405043) (lf 12282405043)) (node (lf 1777873) (lf 1153022670817132582) (lf 1777873) (lf 1777873)) (lf 3391803)) (node (node (lf 1812111379) (lf 95665565368366) (lf 1812111379) (lf 1812111379)) (node (lf 101717107974297) (lf 1022420480244023328) (lf 101717107974297) (lf 101717107974297)) (lf 909421) (lf 3424627)) (node (node (lf 1319061) (lf 100063880364086) (lf 1319061) (lf 1319061)) (node (lf 5973286983) (lf 1022435876628267088) (lf 5973286983) (lf 5973286983)) (lf 958547) (lf 1144013270325116980)) (node (node (lf 8486322024707295297670) (lf 117656066375764) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12544308436063486623812) (lf 1153006177068728342) (lf 12544308436063486623812) (lf 12544308436063486623812)) (lf 14020088513050675347516) (lf 9060679770))) (node (node (node (lf 1253509) (lf 16107044948) (lf 1253509) (lf 1253509)) (node (lf 93091568025198314593337380) (lf 1022407284896333838) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1859779) (lf 1153040263674527792) (lf 1859779) (lf 1859779)) (lf 3211591)) (node (node (lf 12147925139) (lf 819754096549871668) (lf 12147925139) (lf 12147925139)) (node (lf 9224227823600260169882) (lf 1022418281623388198) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 1958091) (lf 3359103)) (node (node (lf 6375563287) (lf 102262903570490) (lf 6375563287) (lf 6375563287)) (node (lf 15638143177) (lf 5682272792713718054926) (lf 15638143177) (lf 15638143177)) (lf 2056419) (lf 102263507484730)) (node (node (lf 12416524453) (lf 1144040757645852756) (lf 12416524453) (lf 12416524453)) (node (lf 135804653084887) (lf 1153024868766679062) (lf 135804653084887) (lf 135804653084887)) (lf 9408965512754617893054) (lf 1144040758115811430)))) (node (node (node (node (lf 286731) (lf 139649654702126) (lf 286731) (lf 286731)) (node (lf 105015240155279) (lf 1080990361923141722) (lf 105015240155279) (lf 105015240155279)) (node (lf 12691900403601495359512) (lf 999903581216423962) (lf 12691900403601495359512) (lf 12691900403601495359512)) (lf 3195157)) (node (node (lf 1206973497100812292) (lf 15301836900) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 11437512781245968695334) (lf 1022439171136667668) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 108203214755541699262988326) (lf 1153049060572987452) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3342681)) (node (node (lf 3825475609) (lf 8855464075059188760628) (lf 3825475609) (lf 3825475609)) (node (lf 175925887434800) (lf 1022431476971077688) (lf 175925887434800) (lf 175925887434800)) (lf 8523735087) (lf 1089656)) (node (node (lf 10773132748219717271556) (lf 8322187340) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 1071971074081079438) (lf 6936768483318561112078) (lf 1071971074081079438) (lf 1071971074081079438)) (lf 8121147447) (lf 139646433067015))) (node (node (node (lf 7158066364012550996100) (lf 12214550582) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 131953275027600) (lf 1080990362460094566) (lf 131953275027600) (lf 131953275027600)) (node (lf 1827031) (lf 140750240350240) (lf 1827031) (lf 1827031)) (lf 3408175)) (node (node (lf 5436219409) (lf 819750797746552878) (lf 5436219409) (lf 5436219409)) (node (lf 9076626847213796245654) (lf 1022420479841370138) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 66528037642281) (lf 3359079)) (node (node (lf 12550627467) (lf 1080963973643862070) (lf 12550627467) (lf 12550627467)) (node (lf 1026930679425286276) (lf 124809469476958) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 13577312605488510992432) (lf 1144009971790233646)) (node (node (lf 88859811084653856798556166) (lf 126451891093580) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1728595) (lf 6789194534027151147028) (lf 1728595) (lf 1728595)) (lf 13872496543863466164280) (lf 117656804606038))) (node (node (node (lf 1368199) (lf 139650460008506) (lf 1368199) (lf 1368199)) (node (lf 12550856883) (lf 828739303894351884) (lf 12550856883) (lf 12550856883)) (node (lf 1712289) (lf 855785096081768496) (lf 1712289) (lf 1712289)) (lf 3522875)) (node (node (lf 14161191059) (lf 8486466139891008454702) (lf 14161191059) (lf 14161191059)) (node (lf 833265998702641304) (lf 1022439171941974048) (lf 833265998702641304) (lf 833265998702641304)) (lf 909411) (lf 3424633)) (node (node (lf 12684796045) (lf 1144014369366966326) (lf 12684796045) (lf 12684796045)) (node (lf 7047028805) (lf 1022439175700070488) (lf 7047028805) (lf 7047028805)) (lf 974899) (lf 100064484229174)) (node (node (lf 3825541159) (lf 131948912263252) (lf 3825541159) (lf 3825541159)) (node (lf 52232775721043) (lf 855771900197208086) (lf 52232775721043) (lf 52232775721043)) (lf 1720444884832141406) (lf 139647037456474))) (node (node (node (lf 1384593) (lf 14362034262) (lf 1384593) (lf 1384593)) (node (lf 103916265447573) (lf 1022420479036063758) (lf 103916265447573) (lf 103916265447573)) (node (lf 107598678076773038304280644) (lf 999903583229689912) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3490125)) (node (node (lf 3691175955) (lf 9371783757939645825076) (lf 3691175955) (lf 3691175955)) (node (lf 8389107765) (lf 1022425978204897318) (lf 8389107765) (lf 8389107765)) (lf 1663147) (lf 3473791)) (node (node (lf 1318945) (lf 963872583160873018) (lf 1318945) (lf 1318945)) (node (lf 1663115) (lf 6936651389728249266190) (lf 1663115) (lf 1663115)) (lf 2007157) (lf 102263507599418)) (node (node (lf 15637881001) (lf 8322482260) (lf 15637881001) (lf 15637881001)) (node (lf 122609976631447) (lf 1153040261929697302) (lf 122609976631447) (lf 122609976631447)) (lf 3416479) (lf 1144046255808168048)))) (node (node (node (node (lf 1138821) (lf 12080283700) (lf 1138821) (lf 1138821)) (node (lf 8781505959783715651750) (lf 131949717749850) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 119311374549144) (lf 8560289133987883630618) (lf 119311374549144) (lf 119311374549144)) (lf 3162391)) (node (node (lf 3154239499) (lf 139653412798566) (lf 3154239499) (lf 3154239499)) (node (lf 105015777091751) (lf 1022413882503069718) (lf 105015777091751) (lf 105015777091751)) (node (lf 9076870068535266394310) (lf 1153043564893814872) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3473755)) (node (node (lf 10805780631) (lf 1035926878395613236) (lf 10805780631) (lf 10805780631)) (node (lf 1597507) (lf 140752723574840) (lf 1597507) (lf 1597507)) (lf 16175194287) (lf 17046683655)) (node (node (lf 10773348927599102173188) (lf 1080981565829988428) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 1712209) (lf 1153022669206519822) (lf 1712209) (lf 1712209)) (lf 7986798647) (lf 117656804573268))) (node (node (node (lf 303109) (lf 12214796342) (lf 303109) (lf 303109)) (node (lf 3691421747) (lf 131949717815408) (lf 3691421747) (lf 3691421747)) (node (lf 1827033) (lf 1153043561135718432) (lf 1827033) (lf 1827033)) (lf 3359031)) (node (node (lf 14026940559) (lf 95663552036910) (lf 14026940559) (lf 14026940559)) (node (lf 3825655861) (lf 1022439171539320858) (lf 3825655861) (lf 3825655861)) (lf 132506789388489) (lf 3359083)) (node (node (lf 12684894363) (lf 100061598613558) (lf 12684894363) (lf 12684894363)) (node (lf 12027664485213765386246) (lf 1022431477776384068) (lf 12027664485213765386246) (lf 12027664485213765386246)) (lf 141303419117745) (lf 98964972601396)) (node (node (lf 100617059360931) (lf 1144046255204073548) (lf 100617059360931) (lf 100617059360931)) (node (lf 5704933395) (lf 1153024868632461332) (lf 5704933395) (lf 5704933395)) (lf 1007707) (lf 1080981567373705302))) (node (node (node (lf 335889) (lf 15435874380) (lf 335889) (lf 335889)) (node (lf 12550824083) (lf 1022425976460066828) (lf 12550824083) (lf 12550824083)) (node (lf 17248755873) (lf 8191201142220318539824) (lf 17248755873) (lf 17248755873)) (lf 3440961)) (node (node (lf 12013756563) (lf 95665565417518) (lf 12013756563) (lf 12013756563)) (node (lf 11585104750433446281242) (lf 1022408385884373028) (lf 11585104750433446281242) (lf 11585104750433446281242)) (lf 811051) (lf 3219847)) (node (node (lf 846764701211852940) (lf 1080966172667117626) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 13490512069) (lf 140754334498910) (lf 13490512069) (lf 13490512069)) (lf 2023669) (lf 100061598367751)) (node (node (lf 7046766629) (lf 1035953265466703956) (lf 7046766629) (lf 7046766629)) (node (lf 48934106488855) (lf 6936768487716607623190) (lf 48934106488855) (lf 48934106488855)) (lf 141304358887615) (lf 125353252028516))) (node (node (node (lf 1646761) (lf 14362280022) (lf 1646761) (lf 1646761)) (node (lf 134702591025301) (lf 1022435872199081998) (lf 134702591025301) (lf 134702591025301)) (node (lf 134705812644037) (lf 8191291218610912624696) (lf 134705812644037) (lf 134705812644037)) (lf 3342673)) (node (node (lf 118209782145171) (lf 1144013269854945332) (lf 118209782145171) (lf 118209782145171)) (node (lf 140200551866551) (lf 1022418282294476848) (lf 140200551866551) (lf 140200551866551)) (lf 8389533805) (lf 11678048302)) (node (node (lf 1335331) (lf 1144016568389943354) (lf 1335331) (lf 1335331)) (node (lf 12249124497688531337228) (lf 6493947546356924235790) (lf 12249124497688531337228) (lf 12249124497688531337228)) (lf 8121131061) (lf 8926167116)) (node (node (lf 10994520702000933650442) (lf 117655797973078) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 135804116066455) (lf 6789122479731647971354) (lf 135804116066455) (lf 135804116066455)) (lf 3178761) (lf 139647037456504)))) (node (node (node (node (lf 1204359) (lf 131953475846196) (lf 1204359) (lf 1204359)) (node (lf 3288719401) (lf 139646433460314) (lf 3288719401) (lf 3288719401)) (node (lf 12765696388194831515674) (lf 8191147090228696973344) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3195173)) (node (node (lf 2214731791) (lf 1015928) (lf 2214731791) (lf 2214731791)) (node (lf 105015642841239) (lf 1022435872735952918) (lf 105015642841239) (lf 105015642841239)) (lf 62129454243941) (lf 3318163)) (node (node (lf 14563877013) (lf 1144013269855338548) (lf 14563877013) (lf 14563877013)) (node (lf 13624713411) (lf 1022425979681292348) (lf 13624713411) (lf 13624713411)) (lf 2089199) (lf 837765197128482862)) (node (node (lf 8412526037914533249156) (lf 126450683035724) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 12396716465226405969936) (lf 140750240202766) (lf 12396716465226405969936) (lf 12396716465226405969936)) (lf 17114783927) (lf 131950321729620))) (node (node (node (lf 1351813) (lf 12482936890) (lf 1351813) (lf 1351813)) (node (lf 3691405331) (lf 1022395190134030348) (lf 3691405331) (lf 3691405331)) (node (lf 14967054545) (lf 1153022670682914852) (lf 14967054545) (lf 14967054545)) (lf 3522871)) (node (node (lf 14027071633) (lf 1144009971320061998) (lf 14027071633) (lf 14027071633)) (node (lf 8120639543) (lf 1022407286104293408) (lf 8120639543) (lf 8120639543)) (lf 8855486620552901755048) (lf 3441009)) (node (node (lf 1269909) (lf 963870383869182006) (lf 1269909) (lf 1269909)) (node (lf 15503909063) (lf 140752723673156) (lf 15503909063) (lf 15503909063)) (lf 9445818464107209818288) (lf 1080962875541815348)) (node (node (lf 6715398561535624495238) (lf 117653784674388) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 14430134419) (lf 855768601662275606) (lf 14430134419) (lf 14430134419)) (lf 1711436586065756268) (lf 125353386082394))) (node (node (node (lf 1253511) (lf 17046683724) (lf 1253511) (lf 1253511)) (node (lf 33538930286629) (lf 1044959917515800588) (lf 33538930286629) (lf 33538930286629)) (node (lf 843875) (lf 140750240481328) (lf 843875) (lf 843875)) (lf 3195205)) (node (node (lf 10182836929063844724740) (lf 1144009971320455214) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 105015911211163) (lf 1022424878559035428) (lf 105015911211163) (lf 105015911211163)) (lf 1941731) (lf 3441021)) (node (node (lf 2214780943) (lf 963872580610719802) (lf 2214780943) (lf 2214780943)) (node (lf 14564270277) (lf 1153018271025725452) (lf 14564270277) (lf 14564270277)) (lf 2007219) (lf 100064484589622)) (node (node (lf 11879653543) (lf 1144039658134208596) (lf 11879653543) (lf 11879653543)) (node (lf 103367511432038389123694614) (lf 855785094336938006) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 9445881521099734106334) (lf 1144039658738401380))) (node (node (node (lf 9597722763) (lf 15435874394) (lf 9597722763) (lf 9597722763)) (node (lf 9002857885867424759956) (lf 1022401787740766228) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 9003074085041039229124) (lf 1153043562746331192) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3490133)) (node (node (lf 963870386017198214) (lf 1080962874132299828) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 1144019321196298414) (lf 1022435874480783408) (lf 1144019321196298414) (lf 1144019321196298414)) (lf 8389501005) (lf 1089612)) (node (node (lf 2886000675) (lf 102262903865402) (lf 2886000675) (lf 2886000675)) (node (lf 14966988999) (lf 6789122473134578204686) (lf 14966988999) (lf 14966988999)) (lf 7852564565) (lf 8926462028)) (node (node (lf 1433647) (lf 1035945570361720918) (lf 1433647) (lf 1433647)) (node (lf 9076770979996205891734) (lf 6789194537325686030362) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3293449) (lf 102266258800686))))) (node (node (node (node (node (lf 155655) (lf 131953073193006) (lf 155655) (lf 155655)) (node (lf 97318524510351) (lf 1144031961552978006) (lf 97318524510351) (lf 97318524510351)) (node (lf 66526426882073) (lf 855785094605373466) (lf 66526426882073) (lf 66526426882073)) (lf 3260685)) (node (node (lf 11476885643) (lf 126459138850916) (lf 11476885643) (lf 11476885643)) (node (lf 31339772796967) (lf 1022420479438716948) (lf 31339772796967) (lf 31339772796967)) (node (lf 57731273252903) (lf 1153035866433257532) (lf 57731273252903) (lf 57731273252903)) (lf 3539287)) (node (node (lf 2214797333) (lf 98964100300852) (lf 2214797333) (lf 2214797333)) (node (lf 4094107681) (lf 846777891659677752) (lf 4094107681) (lf 4094107681)) (lf 7584210991) (lf 15436128358)) (node (node (lf 12013854883) (lf 126450682986572) (lf 12013854883) (lf 12013854883)) (node (lf 14966907023) (lf 1153011674090078222) (lf 14966907023) (lf 14966907023)) (lf 8523817079) (lf 9060712524))) (node (node (node (lf 1335443) (lf 12214435894) (lf 1335443) (lf 1335443)) (node (lf 132503030849705) (lf 125352648048740) (lf 132503030849705) (lf 132503030849705)) (node (lf 8523604059) (lf 8191201133424225517600) (lf 8523604059) (lf 8523604059)) (lf 3211559)) (node (node (lf 5435957261) (lf 810743598491795502) (lf 5435957261) (lf 5435957261)) (node (lf 7010591510958326464662) (lf 1022413882771505178) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 66527500738633) (lf 3457381)) (node (node (lf 6107127819) (lf 100061195894838) (lf 6107127819) (lf 6107127819)) (node (lf 97926090784102505085681668) (lf 140754334220348) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 62129856716849) (lf 1035923580733145134)) (node (node (lf 30239724199971) (lf 1080989262411497548) (lf 30239724199971) (lf 30239724199971)) (node (lf 1712273) (lf 1153049057485979662) (lf 1712273) (lf 1712273)) (lf 66528440164409) (lf 139646903238740))) (node (node (node (lf 581639) (lf 131953878499386) (lf 581639) (lf 581639)) (node (lf 12550840499) (lf 1022407284762116108) (lf 12550840499) (lf 12550840499)) (node (lf 2105561) (lf 1153024869840420902) (lf 2105561) (lf 2105561)) (lf 3440955)) (node (node (lf 3422773267) (lf 95665833803822) (lf 3422773267) (lf 3422773267)) (node (lf 833265998702641304) (lf 1022424878290599968) (lf 833265998702641304) (lf 833265998702641304)) (lf 893027) (lf 3252619)) (node (node (lf 12684894349) (lf 1144014369366687798) (lf 12684894349) (lf 12684894349)) (node (lf 7047028807) (lf 1022439175163199568) (lf 7047028807) (lf 7047028807)) (lf 958515) (lf 1144013269854748679)) (node (node (lf 1384489) (lf 1144031961552699476) (lf 1384489) (lf 1384489)) (node (lf 12544308434414017740820) (lf 6493974572352735019030) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 2089087) (lf 8926494810))) (node (node (node (lf 1384581) (lf 983124) (lf 1384581) (lf 1384581)) (node (lf 93091568025198314593337364) (lf 1022408384407977998) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1859747) (lf 1153043562209460272) (lf 1859747) (lf 1859747)) (lf 3227975)) (node (node (lf 12147957909) (lf 9371765743541136310324) (lf 12147957909) (lf 12147957909)) (node (lf 1548349) (lf 1022420480646676518) (lf 1548349) (lf 1548349)) (lf 1958059) (lf 3383707)) (node (node (lf 6375563279) (lf 1144016568389894202) (lf 6375563279) (lf 6375563279)) (node (lf 8560262142083443769540) (lf 5903633721598635327502) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 1859795) (lf 102260219002885)) (node (node (lf 15637749925) (lf 131949449314388) (lf 15637749925) (lf 15637749925)) (node (lf 122610110881943) (lf 999903580947988502) (lf 122610110881943) (lf 122610110881943)) (lf 17249067249) (lf 1144040757645852679)))) (node (node (node (node (lf 548875) (lf 100067638165556) (lf 548875) (lf 548875)) (node (lf 131403519221903) (lf 126451891093594) (lf 131403519221903) (lf 131403519221903)) (node (lf 12691900403601361141784) (lf 140750240301082) (lf 12691900403601361141784) (lf 12691900403601361141784)) (lf 3227925)) (node (node (lf 9887797105876965343236) (lf 139653278580836) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 11437512781245968695318) (lf 1044959918052671508) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 131407277777063) (lf 140752388079710) (lf 131407277777063) (lf 131407277777063)) (lf 3359067)) (node (node (lf 5972959257) (lf 1026919679140855860) (lf 5972959257) (lf 5972959257)) (node (lf 175925887434784) (lf 1022435875017654328) (lf 175925887434784) (lf 175925887434784)) (lf 16175194343) (lf 1089660)) (node (node (lf 10773348921001831055364) (lf 139646433132620) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1071978771065159822) (lf 8191147080333092323342) (lf 1071978771065159822) (lf 1071978771065159822)) (lf 8523800679) (lf 139647037456460))) (node (node (node (lf 1089541) (lf 125356540198966) (lf 1089541) (lf 1089541)) (node (lf 1080961229026295952) (lf 1080990362728530022) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 17114587351) (lf 1153029267484344352) (lf 17114587351) (lf 17114587351)) (lf 3457327)) (node (node (lf 9731956877) (lf 9371783754641110941742) (lf 9731956877) (lf 9731956877)) (node (lf 9076653869361651826838) (lf 124807321698330) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 108807751488355205487591464) (lf 3424615)) (node (node (lf 102264984453258) (lf 100063611813942) (lf 102264984453258) (lf 102264984453258)) (node (lf 125357547602052) (lf 127558584090728) (lf 125357547602052) (lf 125357547602052)) (lf 13577312605488510795824) (lf 1144009971924451374)) (node (node (lf 88859811120682653817520134) (lf 1144040757645852748) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 5839167571) (lf 1153018271562596372) (lf 5839167571) (lf 5839167571)) (lf 13872496543863466033208) (lf 1026938371710943318))) (node (node (node (lf 1630343) (lf 688204) (lf 1630343) (lf 1630343)) (node (lf 12282388643) (lf 1022418279878557708) (lf 12282388643) (lf 12282388643)) (node (lf 2105505) (lf 7231952435987167510576) (lf 2105505) (lf 2105505)) (lf 3350935)) (node (node (lf 10403111059) (lf 963865985822670894) (lf 10403111059) (lf 10403111059)) (node (lf 101717040758936) (lf 1044959918857977888) (lf 101717040758936) (lf 101717040758936)) (lf 909387) (lf 3449251)) (node (node (lf 1220749) (lf 102260219150394) (lf 1220749) (lf 1220749)) (node (lf 5973352521) (lf 1044959922616074328) (lf 5973352521) (lf 5973352521)) (lf 811059) (lf 100064484294710)) (node (node (lf 7046766631) (lf 8053801044) (lf 7046766631) (lf 7046766631)) (node (lf 48934106587207) (lf 8191075027137100775446) (lf 48934106587207) (lf 48934106587207)) (lf 1720444884832075870) (lf 1035953267547095140))) (node (node (node (lf 1646737) (lf 125358687682646) (lf 1646737) (lf 1646737)) (node (lf 134702859493557) (lf 1022424877082640398) (lf 134702859493557) (lf 134702859493557)) (node (lf 107598678076773038304280612) (lf 140750240546872) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3211601)) (node (node (lf 5838921751) (lf 98961684267060) (lf 5838921751) (lf 5838921751)) (node (lf 12685107381) (lf 1022435873809694758) (lf 12685107381) (lf 12685107381)) (lf 9224444023323630321834) (lf 3506559)) (node (node (lf 270353) (lf 9371909862027747311674) (lf 270353) (lf 270353)) (node (lf 44535388872717) (lf 8191029986742780477454) (lf 44535388872717) (lf 44535388872717)) (lf 8389599349) (lf 102263507845178)) (node (node (lf 1400875) (lf 139646433427540) (lf 1400875) (lf 1400875)) (node (lf 118211661586583) (lf 8560289131788860375062) (lf 118211661586583) (lf 118211661586583)) (lf 3514795) (lf 8926494840)))) (node (node (node (node (lf 1204357) (lf 117659824472116) (lf 1204357) (lf 1204357)) (node (lf 8781442908838841073806) (lf 1144046255204073562) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 12765696389844703002698) (lf 1153043560733065242) (lf 12765696389844703002698) (lf 12765696389844703002698)) (lf 3211543)) (node (node (lf 11745239183) (lf 16107110512) (lf 11745239183) (lf 11745239183)) (node (lf 105015777091735) (lf 1022420479572934678) (lf 105015777091735) (lf 105015777091735)) (node (lf 9076870068535266394278) (lf 1153049062854688862) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3490139)) (node (node (lf 12416393367) (lf 1080962874669400116) (lf 12416393367) (lf 12416393367)) (node (lf 4765294659) (lf 140749837393976) (lf 4765294659) (lf 4765294659)) (lf 17114718439) (lf 17046757502)) (node (node (lf 125906229436579) (lf 117655797940300) (lf 125906229436579) (lf 125906229436579)) (node (lf 62127843418185) (lf 8191201123528620867598) (lf 62127843418185) (lf 62127843418185)) (lf 7986667575) (lf 8926216276))) (node (node (node (lf 565253) (lf 12214829110) (lf 565253) (lf 565253)) (node (lf 3959857203) (lf 1144046255204139120) (lf 3959857203) (lf 3959857203)) (node (lf 1827025) (lf 1153049058693939232) (lf 1827025) (lf 1827025)) (lf 3408183)) (node (node (lf 11879456909) (lf 1080959575597350958) (lf 11879456909) (lf 11879456909)) (node (lf 66524279136309) (lf 1044959918455324698) (lf 66524279136309) (lf 66524279136309)) (lf 132506789388457) (lf 3457387)) (node (node (lf 1319067) (lf 100063611879478) (lf 1319067) (lf 1319067)) (node (lf 12027736542807803314182) (lf 1022435875822960708) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 9445818464107210014928) (lf 98964972666932)) (node (node (lf 127005338427555) (lf 8322482252) (lf 127005338427555) (lf 127005338427555)) (node (lf 6107619411) (lf 5903651740395191353366) (lf 6107619411) (lf 6107619411)) (lf 1007675) (lf 117656670634070))) (node (node (node (lf 598033) (lf 16107044940) (lf 598033) (lf 598033)) (node (lf 1482805) (lf 1022431474018287628) (lf 1482805) (lf 1482805)) (node (lf 17248690337) (lf 1153024870511509552) (lf 17248690337) (lf 17248690337)) (lf 3473729)) (node (node (lf 14161240211) (lf 1035923579860729902) (lf 14161240211) (lf 14161240211)) (node (lf 11585104750433446215706) (lf 1022413883442593828) (lf 11585104750433446215706) (lf 11585104750433446215706)) (lf 614443) (lf 3375485)) (node (node (lf 2214813719) (lf 102262635069498) (lf 2214813719) (lf 2214813719)) (node (lf 14027399367) (lf 140753059471464) (lf 14027399367) (lf 14027399367)) (lf 2056437) (lf 1026920779524898870)) (node (node (lf 3825606697) (lf 1080989262411497556) (lf 3825606697) (lf 3825606697)) (node (lf 52232641372183) (lf 855780696290361366) (lf 52232641372183) (lf 52232641372183)) (lf 141304358756543) (lf 125352379449351))) (node (node (node (lf 7379454317793767374980) (lf 14362312790) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 134702322458773) (lf 1044959917650018318) (lf 134702322458773) (lf 134702322458773)) (node (lf 134705812644005) (lf 1153035866164822072) (lf 134705812644005) (lf 134705812644005)) (lf 3375445)) (node (node (lf 819738705199775878) (lf 98962086985780) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 140200551866543) (lf 1022420481317765168) (lf 140200551866543) (lf 140200551866543)) (lf 7584194637) (lf 12080685108)) (node (node (lf 2617548835) (lf 9371981919621785370682) (lf 2617548835) (lf 2617548835)) (node (lf 14027415751) (lf 855768601125404686) (lf 14027415751) (lf 14027415751)) (lf 8389566565) (lf 9060384844)) (node (node (lf 12550791339) (lf 117656066408534) (lf 12550791339) (lf 12550791339)) (node (lf 9076798002144061571270) (lf 855771900465643546) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3211529) (lf 139646903238780)))) (node (node (node (node (lf 1335431) (lf 12080578612) (lf 1335431) (lf 1335431)) (node (lf 3288719377) (lf 1035953266943115364) (lf 3288719377) (lf 3288719377)) (node (lf 104576584825607806998102042) (lf 1153018272367902752) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 3227941)) (node (node (lf 3288473615) (lf 17046683768) (lf 3288473615) (lf 3288473615)) (node (lf 100617327796375) (lf 1022439171270885398) (lf 100617327796375) (lf 100617327796375)) (lf 66527500755045) (lf 3514795)) (node (node (lf 12416458905) (lf 837769591349788726) (lf 12416458905) (lf 12416458905)) (node (lf 14161584323) (lf 1022431477239513148) (lf 14161584323) (lf 14161584323)) (lf 17114718383) (lf 95666437718062)) (node (node (lf 1026919682161262724) (lf 131948912263244) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1513271052884049936) (lf 1153029266276384782) (lf 1513271052884049936) (lf 1513271052884049936)) (lf 16577781975) (lf 8926462036))) (node (node (node (lf 1613957) (lf 117660227125306) (lf 1613957) (lf 1613957)) (node (lf 3959840803) (lf 1022398488668962828) (lf 3959840803) (lf 3959840803)) (node (lf 14967054497) (lf 1153024869706203172) (lf 14967054497) (lf 14967054497)) (lf 3178809)) (node (node (lf 14027202705) (lf 95663552102446) (lf 14027202705) (lf 14027202705)) (node (lf 8120639541) (lf 1022413883174158368) (lf 8120639541) (lf 8120639541)) (lf 1049465172316979368) (lf 3457393)) (node (node (lf 1269901) (lf 963870384137617462) (lf 1269901) (lf 1269901)) (node (lf 8486466154191170060422) (lf 1022435875957178438) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 9445818464106941382832) (lf 98964972961844)) (node (node (lf 8486285992611741450374) (lf 1035945568885194836) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 48933972369477) (lf 7674539171474529533974) (lf 48933972369477) (lf 48933972369477)) (lf 14020088513050675347516) (lf 126450683035655))) (node (node (node (lf 1384583) (lf 14362001492) (lf 1384583) (lf 1384583)) (node (lf 33538930286613) (lf 140752723214348) (lf 33538930286613) (lf 33538930286613)) (node (lf 811043) (lf 1153029268558086192) (lf 811043) (lf 811043)) (lf 3227973)) (node (node (lf 10182981044251920580612) (lf 6863008549512073887796) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 9224227824150620029098) (lf 1022439172210409508) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 1941707) (lf 3473789)) (node (node (lf 6375612439) (lf 102260621869114) (lf 6375612439) (lf 6375612439)) (node (lf 15638012101) (lf 1153022669072302092) (lf 15638012101) (lf 15638012101)) (lf 2023651) (lf 100063611633671)) (node (node (lf 12416524455) (lf 1080990361923141716) (lf 12416524455) (lf 12416524455)) (node (lf 122610110882003) (lf 8191183113528157863958) (lf 122610110882003) (lf 122610110882003)) (lf 9445881521099734106302) (lf 1080990363466727526))) (node (node (node (lf 10403029131) (lf 16107044954) (lf 10403029131) (lf 10403029131)) (node (lf 9002839869819446395028) (lf 1022405086275698708) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 8707908163813707907236) (lf 1153049060304551992) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3359063)) (node (node (lf 963870385950048390) (lf 98964100251700) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 139650796044470) (lf 1022439173015715888) (lf 139650796044470) (lf 139650796044470)) (lf 16175177957) (lf 1089620)) (node (node (lf 3422871587) (lf 1144016568390189114) (lf 3422871587) (lf 3422871587)) (node (lf 16040730823) (lf 6936696425724523053070) (lf 16040730823) (lf 16040730823)) (lf 7852564533) (lf 9060679756)) (node (node (lf 25841409253391) (lf 1080981566367072342) (lf 25841409253391) (lf 25841409253391)) (node (lf 9076798002144061472918) (lf 6936768489915630878746) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3326217) (lf 11677630510))))) (node (node (node (node (node (lf 286727) (lf 11677925422) (lf 286727) (lf 286727)) (node (lf 105015240155303) (lf 1144031961553010774) (lf 105015240155303) (lf 105015240155303)) (node (lf 66526426865689) (lf 8191183115727181119514) (lf 66526426865689) (lf 66526426865689)) (lf 3326221)) (node (node (lf 13624369291) (lf 131956697071716) (lf 13624369291) (lf 13624369291)) (node (lf 31339772698647) (lf 1022424877485293588) (lf 31339772698647) (lf 31339772698647)) (node (lf 108203214782563847118798918) (lf 1153040264479834172) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3211609)) (node (node (lf 3825410069) (lf 1144013269855060020) (lf 3825410069) (lf 3825410069)) (node (lf 4094042145) (lf 1022420481854636088) (lf 4094042145) (lf 4094042145)) (lf 8523735143) (lf 16107217008)) (node (node (lf 1351717) (lf 131948912214092) (lf 1351717) (lf 1351717)) (node (lf 1071978771065159878) (lf 1153012773601722382) (lf 1071978771065159878) (lf 1071978771065159878)) (lf 8121147495) (lf 139646433067013))) (node (node (node (lf 1597587) (lf 12214501430) (lf 1597587) (lf 1597587)) (node (lf 97318457376912) (lf 1144039658134372452) (lf 97318457376912) (lf 97318457376912)) (node (lf 8523604055) (lf 1153024869437767712) (lf 8523604055) (lf 8523604055)) (lf 3309863)) (node (node (lf 3288604689) (lf 819750795330633774) (lf 3288604689) (lf 3288604689)) (node (lf 9076653869361651925158) (lf 828747000475746330) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 66527500738601) (lf 3506533)) (node (node (lf 6107389979) (lf 963870381587398710) (lf 6107389979) (lf 6107389979)) (node (lf 97926681115941660810297348) (lf 124807724646468) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 62129454063665) (lf 95666438078510)) (node (node (lf 56628540203047) (lf 125352379449420) (lf 56628540203047) (lf 56628540203047)) (node (lf 16174948553) (lf 1153009475469443092) (lf 16174948553) (lf 16174948553)) (lf 66527500640313) (lf 139647037456468))) (node (node (node (lf 1171591) (lf 12483231802) (lf 1171591) (lf 1171591)) (node (lf 12148170915) (lf 1022408384273760268) (lf 12148170915) (lf 12148170915)) (node (lf 1777825) (lf 1153043561538371622) (lf 1777825) (lf 1777825)) (lf 3473723)) (node (node (lf 10134659219) (lf 1144009971320127534) (lf 10134659219) (lf 10134659219)) (node (lf 101717040857256) (lf 1022431475360464928) (lf 101717040857256) (lf 101717040857256)) (lf 893003) (lf 3375481)) (node (node (lf 1319053) (lf 100063880609846) (lf 1319053) (lf 1319053)) (node (lf 5436416069) (lf 1044959922079203408) (lf 5436416069) (lf 5436416069)) (lf 974947) (lf 1144013270459334708)) (node (node (lf 2751782949) (lf 125351037190228) (lf 2751782949) (lf 2751782949)) (node (lf 12544308436063486509076) (lf 6789122477532624715798) (lf 12544308436063486509076) (lf 12544308436063486509076)) (lf 14093884496544902529118) (lf 9060712538))) (node (node (node (lf 1646725) (lf 1015892) (lf 1646725) (lf 1646725)) (node (lf 101716973740181) (lf 1022413881966198798) (lf 101716973740181) (lf 101716973740181)) (node (lf 1876069) (lf 1153049059767681072) (lf 1876069) (lf 1876069)) (lf 3293511)) (node (node (lf 810731505810817156) (lf 7896044232040197341236) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 4094124085) (lf 124807321796646) (lf 4094124085) (lf 4094124085)) (lf 1859787) (lf 3408255)) (node (node (lf 6375530511) (lf 963872580879171642) (lf 6375530511) (lf 6375530511)) (node (lf 6107537483) (lf 6493929531958414721038) (lf 6107537483) (lf 6107537483)) (lf 1859763) (lf 102263507550266)) (node (node (lf 12416589993) (lf 131949717749844) (lf 12416589993) (lf 12416589993)) (node (lf 135804250415303) (lf 140750240268310) (lf 135804250415303) (lf 135804250415303)) (lf 17249059056) (lf 1144040758250029158)))) (node (node (node (node (lf 286739) (lf 102266661453876) (lf 286739) (lf 286739)) (node (lf 105015105904783) (lf 126452159529050) (lf 105015105904783) (lf 105015105904783)) (node (lf 14564384969) (lf 8191291202118238208026) (lf 14564384969) (lf 14564384969)) (lf 3277077)) (node (node (lf 79174300680324) (lf 131956831289446) (lf 79174300680324) (lf 79174300680324)) (node (lf 11437512781245968597014) (lf 140752723279892) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 128108608413863) (lf 1153043563685855302) (lf 128108608413863) (lf 128108608413863)) (lf 3391835)) (node (node (lf 5973155865) (lf 9371972909123995729972) (lf 5973155865) (lf 5973155865)) (node (lf 175925887369248) (lf 1044959920468590648) (lf 175925887369248) (lf 175925887369248)) (lf 17114734831) (lf 17046683653)) (node (node (lf 88255274414891845003001860) (lf 117653784674380) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1071978771065127054) (lf 1153018271159943182) (lf 1071978771065127054) (lf 1071978771065127054)) (lf 8523800663) (lf 117653516222469))) (node (node (node (lf 106501) (lf 126456051843126) (lf 106501) (lf 106501)) (node (lf 131953274978448) (lf 126452159676518) (lf 131953274978448) (lf 131953274978448)) (node (lf 2089183) (lf 1153035864554209312) (lf 2089183) (lf 2089183)) (lf 3195187)) (node (node (lf 10805715087) (lf 95663149383726) (lf 10805715087) (lf 10805715087)) (node (lf 9076653868811560468630) (lf 1022424877887946778) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 108807751488355205353373736) (lf 3457383)) (node (node (lf 10805797013) (lf 100063880249398) (lf 10805797013) (lf 10805797013)) (node (lf 125357748953220) (lf 17181728958) (lf 125357748953220) (lf 125357748953220)) (lf 141303419314353) (lf 819754097153851444)) (node (node (lf 88859811120685952419553286) (lf 131949449314380) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 6107603027) (lf 8191183112428646236180) (lf 6107603027) (lf 6107603027)) (lf 1024123) (lf 1026938369496236039))) (node (node (node (lf 204807) (lf 14362001484) (lf 204807) (lf 204807)) (node (lf 12282388627) (lf 1022420478901846028) (lf 12282388627) (lf 12282388627)) (node (lf 17248755921) (lf 8191183127821809025072) (lf 17248755921) (lf 17248755921)) (lf 3375425)) (node (node (lf 12013723795) (lf 963865986091106350) (lf 12013723795) (lf 12013723795)) (node (lf 101716906541208) (lf 140752723378208) (lf 101716906541208) (lf 101716906541208)) (lf 909355) (lf 3506553)) (node (node (lf 1548437) (lf 963872580610654266) (lf 1548437) (lf 1548437)) (node (lf 7047094345) (lf 140752723837016) (lf 7047094345) (lf 7047094345)) (lf 679987) (lf 963870384741597238)) (node (node (lf 3288670245) (lf 8322236500) (lf 3288670245) (lf 3288670245)) (node (lf 52232775721031) (lf 1153009475603660822) (lf 52232775721031) (lf 52232775721031)) (lf 14093884496544902529118) (lf 1035953267681312868))) (node (node (node (lf 1384601) (lf 126458199326806) (lf 1384601) (lf 1384601)) (node (lf 101716973625493) (lf 1022425976594284558) (lf 101716973625493) (lf 101716973625493)) (node (lf 107598678076771388835266596) (lf 1153029269094957112) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3244369)) (node (node (lf 84023517546404981246148614) (lf 98964100186164) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 12685099188) (lf 1044959919260631078) (lf 12685099188) (lf 12685099188)) (lf 1941613) (lf 1089543)) (node (node (lf 1319065) (lf 102262635184186) (lf 1319065) (lf 1319065)) (node (lf 12249124497688531386436) (lf 1153003977508569102) (lf 12249124497688531386436) (lf 12249124497688531386436)) (lf 8121131109) (lf 1144016568860000314)) (node (node (lf 3959808043) (lf 139646433460308) (lf 3959808043) (lf 3959808043)) (node (lf 122609976533143) (lf 1153043560464629782) (lf 122609976533143) (lf 122609976533143)) (lf 3547567) (lf 9060712568)))) (node (node (node (node (lf 1335429) (lf 12080332852) (lf 1335429) (lf 1335429)) (node (lf 8781505959233624260750) (lf 8322482266) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 12765696389844703002650) (lf 6789194540624220913696) (lf 12765696389844703002650) (lf 12765696389844703002650)) (lf 3277079)) (node (node (lf 783705509597364358) (lf 16107143280) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 101717107859607) (lf 1022424877619511318) (lf 101717107859607) (lf 101717107859607)) (lf 9076870067985174806694) (lf 3539291)) (node (node (lf 14563877015) (lf 98964368982068) (lf 14563877015) (lf 14563877015)) (node (lf 5033730115) (lf 124807321976892) (lf 5033730115) (lf 5033730115)) (lf 1958119) (lf 810743599364210734)) (node (node (lf 810740302977712260) (lf 117656066375756) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 62127843418129) (lf 1153024868229808142) (lf 62127843418129) (lf 62127843418129)) (lf 17114783975) (lf 9060434004))) (node (node (node (lf 1155205) (lf 139650191573046) (lf 1155205) (lf 1155205)) (node (lf 3959873587) (lf 1144046255204171888) (lf 3959873587) (lf 3959873587)) (node (lf 2105567) (lf 6789194542823244169252) (lf 2105567) (lf 2105567)) (lf 3424567)) (node (node (lf 14026940557) (lf 95665565302830) (lf 14026940557) (lf 14026940557)) (node (lf 3825655849) (lf 140752723329050) (lf 3825655849) (lf 3825655849)) (lf 1080992019110461640) (lf 3285391)) (node (node (lf 10403094669) (lf 100063880314934) (lf 10403094669) (lf 10403094669)) (node (lf 14430052551) (lf 1022439174357893188) (lf 14430052551) (lf 14430052551)) (lf 9445818464107210014896) (lf 98961684070407)) (node (node (lf 127005875298467) (lf 139646433427532) (lf 127005875298467) (lf 127005875298467)) (node (lf 6107586579) (lf 6493947550754970746902) (lf 6107586579) (lf 6107586579)) (lf 2089211) (lf 1144031961552699399))) (node (node (node (lf 79791760605869320014184452) (lf 983116) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 31339638579221) (lf 1022435872064864268) (lf 31339638579221) (lf 31339638579221)) (node (lf 1153043564894748832) (lf 972881984928546864) (lf 1153043564894748832) (lf 1153043564894748832)) (lf 3522881)) (node (node (lf 7748434236364146507923) (lf 1080959576402952238) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11585104749883086422042) (lf 1022418281489170468) (lf 11585104749883086422042) (lf 11585104749883086422042)) (lf 109412288176133264657432618) (lf 3391869)) (node (node (lf 2214813711) (lf 102262903504954) (lf 2214813711) (lf 2214813711)) (node (lf 14564270279) (lf 6051198665889813790732) (lf 14564270279) (lf 14564270279)) (lf 2007267) (lf 1080963975053443126)) (node (node (lf 7046897705) (lf 125352379449428) (lf 7046897705) (lf 7046897705)) (node (lf 103367511432038939215151174) (lf 8191147084731138834454) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 140204310388927) (lf 125353386246244))) (node (node (node (lf 1812045835) (lf 139652339056726) (lf 1812045835) (lf 1812045835)) (node (lf 6936804533563976614036) (lf 140752723230734) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 128108474179749) (lf 8191327247407931654200) (lf 128108474179749) (lf 128108474179749)) (lf 3424597)) (node (node (lf 963853893275631750) (lf 1026919677798547508) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 140200551833775) (lf 1022424879364341808) (lf 140200551833775) (lf 140200551833775)) (lf 8389501029) (lf 12214902838)) (node (node (lf 2885984291) (lf 1080966173472718906) (lf 2885984291) (lf 2885984291)) (node (lf 14966989003) (lf 8191048001141289992206) (lf 14966989003) (lf 14966989003)) (lf 8389566549) (lf 117656804573260)) (node (node (lf 12550758563) (lf 1144031961552732246) (lf 12550758563) (lf 12550758563)) (node (lf 8191327264458147414166) (lf 8191075029336124031002) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3227913) (lf 139647037456508)))) (node (node (node (node (lf 1204363) (lf 12080611380) (lf 1204363) (lf 1204363)) (node (lf 7583703087) (lf 9371981942711529554020) (lf 7583703087) (lf 7583703087)) (node (lf 1826911) (lf 855785095008026656) (lf 1826911) (lf 1826911)) (lf 3260709)) (node (node (lf 5435957263) (lf 17046683772) (lf 5435957263) (lf 5435957263)) (node (lf 105015642742935) (lf 1044959918186889238) (lf 105015642742935) (lf 105015642742935)) (lf 57731273498697) (lf 3375461)) (node (node (lf 14564139161) (lf 837769592289312822) (lf 14564139161) (lf 14564139161)) (node (lf 14161600707) (lf 1022435875286089788) (lf 14161600707) (lf 14161600707)) (lf 1958063) (lf 963865986695086126)) (node (node (lf 1026919682362613892) (lf 8053801036) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 1712329) (lf 1153030365788028942) (lf 1712329) (lf 1712329)) (lf 16577781943) (lf 8053751815))) (node (node (node (lf 122887) (lf 12482986042) (lf 122887) (lf 122887)) (node (lf 3959840787) (lf 1022399588180606988) (lf 3959840787) (lf 3959840787)) (node (lf 14966988961) (lf 855780697364103206) (lf 14966988961) (lf 14966988961)) (lf 3277113)) (node (node (lf 1204243) (lf 1035923578652622894) (lf 1204243) (lf 1204243)) (node (lf 94300641405253634983526424) (lf 828750299010629664) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (lf 1080992019110232232) (lf 3482023)) (node (node (lf 1548443) (lf 1035927976699183158) (lf 1548443) (lf 1548443)) (node (lf 1646665) (lf 1022439174492110918) (lf 1646665) (lf 1646665)) (lf 9445818463007429755056) (lf 98964099989511)) (node (node (lf 8486322021408760414342) (lf 1080981565829988436) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 48933972369429) (lf 8191048005539336503318) (lf 48933972369429) (lf 48933972369429)) (lf 1711436586065756220) (lf 131950455947354))) (node (node (node (lf 1646727) (lf 737364) (lf 1646727) (lf 1646727)) (node (lf 31339638464533) (lf 1022398488803180558) (lf 31339638464533) (lf 31339638464533)) (node (lf 1876195) (lf 1153030368069730352) (lf 1876195) (lf 1876195)) (lf 3260741)) (node (node (lf 83418980840614172431630340) (lf 819754093865517108) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 9224227824150620029082) (lf 1044959919126413348) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 1941675) (lf 3506557)) (node (node (lf 6375612431) (lf 1080966172667183162) (lf 6375612431) (lf 6375612431)) (node (lf 14564335817) (lf 1153024868095590412) (lf 14564335817) (lf 14564335817)) (lf 2023635) (lf 1144014369836744758)) (node (node (lf 15637749927) (lf 126451891093588) (lf 15637749927) (lf 15637749927)) (node (lf 119311441748167) (lf 1153022669743390742) (lf 119311441748167) (lf 119311441748167)) (lf 9445881521099733975230) (lf 126452763656294))) (node (node (node (lf 10403045515) (lf 983130) (lf 10403045515) (lf 10403045515)) (node (lf 9002857884217955877012) (lf 1022407285298987028) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9003056068993060733092) (lf 140750240579644) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3408215)) (node (node (lf 1677910037) (lf 98964368687156) (lf 1677910037) (lf 1677910037)) (node (lf 139650796044462) (lf 1044959919931719728) (lf 139650796044462) (lf 139650796044462)) (lf 1957999) (lf 14362386518)) (node (node (lf 11208532131) (lf 1144016568390221882) (lf 11208532131) (lf 11208532131)) (node (lf 14027382927) (lf 855771899660337166) (lf 14027382927) (lf 14027382927)) (lf 7852433461) (lf 8322121733)) (node (node (lf 11142328842871013457958) (lf 1080981566635507798) (lf 11142328842871013457958) (lf 11142328842871013457958)) (node (lf 9076798001593970114710) (lf 855780696558796826) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3178765) (lf 117659421818926))))))
set_option maxRecDepth 524288 in
private def p19823 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x15e2fe80568bf717ec02b45f58bea015a2f9c5f300ad1a3e212812705a6153c2d882d509aa152c26785c70dce1b64347841c85a316d416842d78b6a0b5a169c5b505a516ee2d785ba8b8316bc2e04ca58b5e329220cc5b3083110762d9841c882b16cc20a44178b66105a20dc5b3083511b622c846c88df11642374cd980923362688c4611a81340e2db8d029a1716dc6854d098a3a3442669c5b71a11325e0248c96999700e466943fd80920ff2664c5b91995331e0ec8cc69933077c66441bb809606ea0dec04b037906fe02581be8387012c0e1433d809a0cf22efc5b70bbd17862db85e08bb716dc2ed45e38b6e178a25cc5b70971070602581c0833300ec0cc42e38b720b8a24bc461092d03de02480f681f3012407c40fd809203f207dc04901f5025e0238096811f00dc04740e78072039a07ac04901e911fe22f847e892b118424a449388c2124a0cbc03b032d067e01d819e833700ec0cd419d80760672194c03d06510cb601e832c865700f4195432f807a0cba16ec5b905b90b7e2dc82de85c316e4170447d88be11f2240c45f0901007601d801c8bd3012c64c40118bd20042041c3411a71020604b8081010613b26b9c05701b6182c2fa4c49834e12846244d71912e087c4044d6f867a118c18f85689adb15a406b80889ad713a40fc81f70ad235a61dc83bb0055022627484e70112339a6b3cc2718d20c2462a4d65808e012c10a4d63809a0fda00ec05d003a066a6b0c04900960aba6afc45b0a12164c6af464183de19026afc1a70911190628585af0c8135762ba84f70b7b16bc2de4d5b85d21be26accc3d1766097c6344d57807200ec5428ad904be2c1a6aac51107460e3a2dfc5af0b7d32a60f78ca899ab14441d1853a8c8316f466a86409aa710842e34d518dc217bc1854cf98b5e33e42de43df87be15a26a7c23305660a2a6a6c4e50a7532de65b85509a9710ac22b4d4984162cb26a3c1c715dd351628883a30a69350e0308065044d3506286849498fb31f461d846918dd34fe659864e8d4b1afc3524d3d8b6e16e410582fe9a77141c24345f78d8a17dc02b4d39873a19be33780569a5b015c696818a9a6f1a8c36686da9a6b081c0de46138da2184a2fcc5f900ad182e369860a9a67015c04586010be90ea61d480748c6f1b3431b46c38d9a1b0c2a846018da61802698c2ff054d34be05d80749a5b186c2fa45f98bf2037435b860e9a571034668c05719a21a22337c5f70d8a19ba30ec6c50c3934a605980749a4f047c03a4d25994215dc26385ba8c970b54325841c9a470abc15380cd022a03da678c5b70a3a33c2690c5b3046e049c65784170c97192c32c86968bbb16dc2cb85150bb9343668685dc8d031b343404d1f884a1732371c6590c9518e631c86af8d7e1aba320c6e30c8217262d885c90a960b4268ec5b10b1e172268dccb30da9336e2da8cda997716d40938c9f05a6135465d4d198b1a141c2e34d1783ce0b3a68accd100ad344e1da83d89a2316e417a85e09a1f123c25e45f18a0617c2686c56105b91ad628185c689af1ad426b4d0b8a1e176a684c5990bb51b5e2d7858f0b9517ae2f586d699c316cc1b384fb19c133a62dc81f505ea14742f1856105c517c62d98d010be233a2346c5b903ea0bd428e82dd0ac2178a2f8c68d0b8e17c42a086d50b75341e372868c99d316cc20c8417099a33a2682c33b07c5340e28785e09a0316bc37186e70be217ac36a868f0832105c26385430b750ff606680fc845707a41134229845601ac114409181220e321fbc3fd0abe0fda67fc50b19fb16c42c885c886d70dac1b4802a99f716c42dd8cf999ba33d267bc33b0b3a125c1c88387042202cc04b4cf58b62163428385c899e7118428b833b0b3a125a678c2f50bb933be17b85dc9933118423281bc8d6717c435984d68d2b1a5464c85ce8bdb17b434a4ced8db21a3a675c6ad0dd133a62a485c699cf118c232802a8b9b16c42e646698d7e19a2672c52b19c71b5c36c86b899c31b9c2f5868f0dc617c436a85bb0a86105266fc5b10b91337666a86e28d5b1b343564cdb846e0b4266cc11701e9171e2d885c699af1a3466ac6e50da918b635f862c99a7031c0734cd18d6e17e2667c24f0ad203441544281807607640bf819a84ef09dc2ad8280999b012c0ed82070375332e12282dc992f03d42d080f687c7167c64b43dd87ba0f8c2b44cc9891e0d646614cc782fe0662661c04b1985331602581dd00e9330e0df802906793306026835900e930be61a8527185d32fe60d85d5183932f6097813304fd186e369861a8c930764025817f037d170e2d7864908320b4c34685450be21b542e146498b5e190432485f10bda1b5434a84170832150c26385c29977153c20d45cf8b6216442e74cb986c201d2262c4c50b861b542f886410d820b442698550898b1314264855105a232de36186cd0c8932d628f839099671b943204cb185660c3232bc24504fd11ee22f847a8bdf17bc32b4caf824e0b5a656c5c109920b42655c6e70c871b643214ca9846a0b42653c5b10d1a1a3c2f885eb0daa1b9c2dd84c30b8d0b2624c85aa858f0b2403782c6994b15b427d85bc994715cc15e85ac994316cc1d78414993f16cc09382d4993b1b943714c9b8b22172a64cc5ed0dd9325e23085190372125a25cc59b0bc512de25b80730971) (ReplayFast.packedGroup 6 0x1952081c1d1006601040818d14854b0ab42b082a4815b042406083d301dd023e056808e81a7034c2b44e75853a15a2739c61d0c06022a738c0c301b906b614381750359172664e8cb30b9139be2b3855d0555151e2a3854d1cdb337c65582d09cd707840cd4ce599ca16ea734c1e30331098e11982b304c5399e1a680a91a71399623b832e9cc70b9c424408f80f6023a367c6770b551a0e34186ce994f10846534e61876a0eb44e74e5f8986337a72ec5510d8d396e2a582d09cb3046413582ce9caf046413f4d3d8162082c69e80809cab0a5407d4e53852a394608a82cc9c9f0ba44234ceb9ad20fe2355c58d19ea33ac3554e4d83de0802725c07b012d392603882cc99530d4c6544e478cee1ba2722c1750315390e546826115bd390610580b1044d203e17482eb101d38be1258e2e9c7f044c07d4e3d8a2e06dc24b4e3b8c6209924f4c9e910f937ee17a8dfa9c7307d46fe4cf185ea07d4678856105c538de2b685be9bd70eb46f54e3584960bcc16f446f89f211ba719c08b1c63181430742d3846a0b9c1694e2f85e238b60fa82e29bdb0d9c1b84de18b0a172a35fc2f50d7d27a64f48ded1bc225dc093842f1c2a28da6f6c9e91bda27a42178a371c5a20c42f686ed1bf2384c46b4df984960bc46fc4e2d93d237b4715c5911b7d380e0d0820293d3380c4f48e230bda38ac3698d41085626fa715c9871b6e10ac2c789929c5313ec2e04e038b8a380a713c0cd01ed38961598233051937e60fa8df91b15388e37686df0b9a172c26185410b75388627282e29c3f07bc64f4e1d8b0a37d270ac6970bda1b8c3768e149c37145c2ce833b092538661b184c09c2f08cc3614de18856378420b8415024e0d9c4a94ded9bda10ac4ff4e158b9a172c267854b05ad384e28585cc9c2315dc2df46b78b36147435b4e0f8b0e1b0a706c1ef0d79382e26485bc9c1316042b44e07875e105a702c51d05ea178a701c42f13d327a46e789b288df0c8c2374e0185da09143378de69bff13ec42a4dfd85da33226f3c2ed1bcd32c61758cb09bf707d467886bf0ac237e609f82e29bef0aec2d64df58b7633742e54df39ad60b826e1c5171b8537c62c0847a9bdf134420a4ded876a10541b389b0946b16442c58a349bd703b41ecc40307b1348627d8d848d2b044407a4639824e348420b84cf0d29164e2c981a71abe18e41454de988b6164c3614de7848a0b7a680cd010b95379624c84949bc715b42bb89e49a2703b46894de1876a0ebc4df4ddf81da16546894ddd846e0b4a6edc11701f507060ee81c08d7f14740fa86be9bb3135420e4dd7823a0b326eac24504f5374e08980f49ba3182c2fa4dcf8aee35ec66b86d29b9b0eb41e14dcb848a15a2337c2e103ea0c021cdc34f03ae19bc1cd4ca78b0a15b46534dc98dce17ac2dd4dc789ee15d42dd4dc59b7e1b4a6dbc3af1b6d370e19d8386863b0c741944dc18b2e14542ed4ca7994e105426384cd0b7633742e34dbf8bda1bb42e54dbd8afe1b0a6dbc5770d82329c20a86e71b6d36ee3638c9d0b9536e664e84151b6f13342e34671864613e42bd83ad078619e433a86a50ce211ac1eb8db589320cc42494c7198e20f4c5ef4db3893236c620085a89b5f33742de4dad8cf61b7a6d5c1a10662125a6d4c5bd1b4f346c1694da58cd219e26d1c1df0375368667684149b3f15dc6bd4d9d864a193402b4d9b8cfa1b1a686c3231a19366603f80969b2f17ac3644d95819a045407a4d938ade12742d54d9185da0b826c7c5fb0c4e06a26c6c6810d21362e0fa82dc9b13361420c4cef89f233ba686cd0d0da5361e67686d2992b32b464a4d8599ae16f2360cced0bd61b026c1c0ef0c2617ca6c0c51d19a535fe28e85e09afb11ac1e1867b0d4d35ee27d85ba9af315b46bbc4fb1a8235d666b85ba9ac307a403a4d41876a34ee1b384149a6b146c21785da9a4b16642188cae9a4707a425d4d0d878619cc3484cf787ee0fd41dd80f499df0c8c2354caf8a36176a1c4c4e3071132b663d85a7192532a618c833c993701ac04046e5802217ca36cc4030b511b4e1b38ca08da3145c67b4083808a020a325c5b50c951b362d784c48d9716bc6564081808e0202362cd611a451b062d78d248d7f16dc68646bd8b6a32ba35bc5b719dd1ac62da8ca88d57116c69d46a3809634d2350c5b119351a7605a822e8917116c24542d58b6a0b52235c45908d5036e01880da890f116c2434191806606420c6c0330319063e019818e831700cc0c54325806a0c92193c035064d022e017808a811b00bc04640ef808203ba06fc03101bd06ae02181aa835b010c0d641a9808606a2070c03101c1064e0198192835f010c0d740dd8062037219ac04506690cce02283328b9716c42e5448988b6122234dc6d90d41154637285508cfb1b9435546718dca19f2319c6e50c65186637286188cbf1adc32f461f8d6e187a302c6b70c09199635b86708cbb1b1432e460d8d8a183232cc6c50cc918ee32c863a8d071a74341467b8d3a19ea335c69d0cd5135e35f84d68d171afc35e46778d9a1b2a318c6cd0c6119ce36686768cc31b34351464d8c9a198232dc64d0d1518be32686728c531a6c35846278d36189a310c69b0c41090636982408c471b4c32d41f38da207ca008c6d1002117f636886228aa31b042a842418c5e09020f9c62903e5)) (q (ReplayFast.packedGroup 6 0x7ac03a4ed5818e03da2efc59b0bbd178628d85e09da707ac1674ed1802a006c03a427383d612f2133c0e704ce09cc2b44ecf820a39c2766c3e51d8d3afe0ec8ebe9d970a7c66645f9806217e2764c03102120d342fc4335862a121419a4ec7822e389a762c51b0bc51ac617386b09d0715b42de4e7588623812106c4fd1a890816102820d09d911d6061825f01b50a0623a82809cd7045c1f280f6833700a40cd46118c220372068c3eb01a203da72bc0cd19b1063e0e38175031d32e605e8cb89ca30f4c54f4af59ca22bd41848b069ca30c141838af29c8f01fc6734e458092012c7374a7f94fe2b5c5838261150529c604d8a709a8f29f40848ac893a712844e94ca986be0e1a5b0c1e31ca5097612e810701b5242e230890b16c20c8c4d7890d893626aa485c4a3093a26a419189dc9213117c2308909121a128448540d781ae339a5d2cba516720d1c5a34adf9952351c56f4d7d84c23912687c52f096d2a260868105151133460508ccf80ee022a48ac45f08ca39aa489c915122529fe6678a8504b629fa667c25d04be2b62661c2c71cae0b32654c1d3039a2b4a64cc03500662b6a5d2c34f06962cca5d0c1751a592e7e7238cf494ab02840548a54973b00c401a8a8697271384273838684df09bc19c4b87808600fc5324b8580e201cc1674b6188be11844f28b4b93ae126c4ef49158936245259fc45f08c207ac25e8071059d0ce622f846506712c2e5858b0906da293254ec4691589185e32f861694f315742b283fb06f60fe253bcb55169e169c58947d589aa106a3d7c4f9064635f23cfcb3b07822d3a3cccac507822b22195c45f08c60caa39fc6290bf509d601c827489232b7c546825f161d11ce587830915fd0fce2fe85f28673078c0cd431f95822aec12f8a7c85972b3c589830916010a7659f8b4b07a62a7213ac0c900fa339a138c5030b0a337a0c2c3590921013e020804f16dd01466688408809f010c5c38045173e06140278297172601442c082a3174209d41ac8353174a09c45ce42758b02010c5c38045173e0fcc5ce8491174a09c62d384790f3e2e141e0827516c101460228b9f00a20a8c5d0405199962d840218b87009e0a5c5c98185008a2e7c13883c1173a0d4c028427180862e1c39b825f170a0a0423a8ba50b4e1e7a028cccb16c206140228b9f063201441f9404f830a01145cf827107d22e8419c873f16c2013c5ce831907e61604028c473063e2e92027c73f16c201145cf827107d22e841e48043170e0f040278737053a119c1408b8504be0b2c5c9404f87820f24002804f00a2095406f86118c22196c204473f867201145cf827107d22e840c28043170e332c13a82730b022e145c983f3173a11e45d2849183be343a23cc5a708d21f521f9c31906550ce60228b9f04e20fa45d083ef0792010c5c3833906b20d541a98649174a2e745c28469053a0f045b083ed8286115a14ec009009e014420483270cbe1a22138c043170e01145cf8c99174a0a745d0827100e201cc1a980f9173a031c5b083c10f3e169c1668b9284e30a745d08045173e010c5c38c99174a03f40c28027018e2d8418f858106562e741e0879f0f32169c2348b9304e22e1218fc18500862e1c1658b930b4e1e7c39f83c104be2e745c2847906550a760228b9f022e0a720c2c045173e0614151c11707d20a761ab8412830b06145c1811300862e1c0228b9f14f229dc14e82a309223a0c07a42a380862e1c0228b9f14f229dc6e98027004a033c0df81dd00e60cf214ec1851706044c0218b87008a2e7c53c8a77053e0a8c14e8297199e077407b418580862e1c0228b9f14f229dc0c281dd063e0fb414f8b9a87db01145cf8a77030a29e40218b8709223a0c07e81dd87da0fcc2b4418580862e1c0ee829d030a1ebc7288b928f5f0c245c78ccd173507760ed81dd171e0c245c9431f9742010c5c38045173e29e453b8ca9173a0c7c3248c99170a11fc5d284690f321ebc20187d4863f0c7c14f82a3052e333c07b431f80e201bc19e8cc3063e0a8c73a4ec383ba06fa760cc971cea03d2665c11119953afe0bf81969b47125c6d184929d7b12040f2847a9d770bcc25c4eb986463a52690c1eb023a0b3a29fcd211a8114f629f84d90a793ade08980f69d6b335c20d4eb38b76365c2d44eb18676386c75583ff092e33640ef802503753abe08a80fa8cfb19f436a4ead8dba1a2c2944eab867616741fa4d538b1e354a754c4a30b513a9e1748da89d4b049c5e14ea3993a34621dfc1e1044d099631886770d8609941df85ac9d4319dc35d42dd84960b7274fc4b10a1a14d2669c50f19a53a767238cde9d3710bc6e04e99863a0ca418c83f49d2f1a943494e9588d60dbc335c66b0d4d067e0f2819e9d270d741954d3f9a7e0c2a748c2430ad13a3e2cf85689d1b05fc0dd4e899d121baa367c6cf0dd13a2e251846d0b561a6e34d86c89d131a2c2954e878aee16ea742c25f03153a0e06880cf0ad106ce0128021015e044c04b81b301e9094612881f705c10b2e08a81dd052e0b2a238c47106553a061b184bd090212fc73fc4fd097939f622284430a7523de2c08480871f036412f83c104fa23da1c4c389071d39ee28a85e28c9b0c9432686069cf301cc7244e778b3632ba672c4f319c91956279857905d616f228cc59f0a3206e424a42ad8d16) (ReplayFast.packedGroup 6 0x16d411a82e710120b4c093888090130af42f286451966193c1858d71101210dc25c4809857a0b1c58282650b1620d2315c5b50d221a5c36186e309a60b5a132c57104c9034e06a80d311361794114851d0c562122069c0d301aa212444d851d0c5722040938835075e15c42da82370b16216478c86910d2e1b0c37184d30d79147621784b98a3a0bdc25c40d381aa034c31585e5112d18ae404862b109125d60d084948c5717946b8888103de049c5ff85d5180211345c88bf10c56057c4ba40d381aa034a1ecc58907b1034e06988810242216478c86970dc6212470f880896cf009c09640d38bca35c406982b1060a3c5417c824310b20b940908c9b0b0204ec13d40d3910221642f28d710242326c2178b9108be160432880d318960c4462c815d17aa033408a8c971d89034e2db82f90ba20c44069812d00fe2d9c61f829502be2e225c8cced1e3221625c5c58b1c2d2df60378069044d2dee2018a0681ab03542f2889e96f3306c5f8816317892dce0f3822681ab03542f34b6b96fa2f240b38c2496d3033434443fd87fa2f840af8b6a87fb05740ad8b9484a7094c6108bc702ce2dea129cb9117ba057c5b4412997e630840b18bc681ab03546b882f50a3a04a421784b882530bd40fa8dfd0a3a0b1c4718129086e1a342f18c6b0266166460f83fd02ba2f6a094c2f519d238b46028441085a094c60f80fd02aa2f6a06ac0d5025210dc09f868c82530354094822916e60b642ea82f3089a2e2c5bc8f1f182d2de63448f231b322de25c5cb8b17a21a2407a8c4f00d2057c6cc8b8897a32f445b38f231b312e2e1828c5302ba057c5e98b8b01ea01a46cc4c9b912e226c440846b11152de665f8bc502ce2de25b3cc3f02ba057c5b34b7381aa2dcc5fdc59b171b10bc7624b7384523c542178c5908620ff40ae8bd4922f0aec0d38d9a81ab035421b8ce881ab3c742ea82f317f6174c11485b9089a2dcc48b88e301aa09145f88abd197e0b840b2816309be2de45e28081011e01a40a980e301e92dce17985b9058e091417084df09d22dcc5f88cbf02ca058c5bc8c9b17892dce5b9815702aa05645eb8c9b17192dce600815d02be2edc5b98c9b9936394a791c06b00d20b3206ac30501a93c86250852a97f70bb44718229058e113448bcbfb182d238e47189170566251a471c2bb11c53c7e44d82bb10693c761148bff085e31640ac8f14987f313c5c6868902b62f5a5e8cc4f02ba2f4206ac0d518a52fee5fd8159189d28ce0d38c3e944328cc510849d14593c6e2518a2e9c5b0bd47164f19875e3c62745c4f11d153c661b3841a9e2f079c166446b8af613c425183af06460d9c2358e9708353b96282852a8cdf0bc477242df8cde0b7a78ac44d183111fe1a9847e9d7b162420185ac92933af444c48e591ca246415989489e27045c07b4f1183d208ba50fc4a1143d239615e82bb11c93c3e1d7841a817b02f41174ebd843e202a66cccd907fd11ee75e84bf08f50a962098117023e0a92786c2dd09ca12e26cdc5870a0212842448d9b0b553a867508ef691c70af44714f0b859a09f236bc4270dad368621285ca9aa7354c1da84211b421b9a784c1f519913c1e2ba8f051d423c026c0c42d1b013c162518e8e9e0716142c8893488db13dc2ba846c9e03128c77b4e8f8a0a3a3a77bc58b1ded09de01d80650072018c16682769987330c13c46cf8d9e09c277fc15b04013a2628184f104e2128c7444d5f893a357a77ec2e90b7a1b54659859119b6133c1d44daf884a049c2e685cb099e13342a4864a9b130d9c6c443a99b5e337a1d3c3a70751274e25189d29df30ad42c585aa9be716e46f946d188c21b42124c4f304913b9e2798ef884cf04641334e67821a399a6b5c5b91ad535be0268d6e9b9b15dc6e64e8f89e63b9a740c5e91d1d02b61a180ac8a8f07ac74044cb8996151a6f5c5951bd518e621286389a1b15ec686440d86a21032697c0491a5d11d60838474866b0d2c19a4e0988be38226bec1c71af93bee08280dc9d0b074474249e9883e27a26c9c5871b2511c61b084709dab044476a4ee383be3b8a73ac5991ce93a7e27e8e9e9c7b167c71e4e8d83c2066272ac1151ca937fe2798dfe8d47076c351469d83ce1a7273dc1d91d19013e01f804e9b93165c73d4cc78076331a69fc2e7043e34fa5c8c15b02ba2e4267ec2eb043e354432a42499b9233f2123c249048d3be66d78cfc9def0aec2d546118212184269fcd3f0d6139b626184c91cd93bd62cf84969a4f079c6934ccd85263332779c34d015617ca778c2f1044d37c60cb8df103313bbe26e838c9ddb147c1c54e6586ba3992775c10f0bed103608785a70819197601a865d0bee00241924cb989ca13ac1c8408783d232e2042c087010a13b2123c24700553ba627d836706dd34be0898d2e9b9716e46e54ce7825604a46734205840a02c40404ee7843e14aa4bac5050401248e22d85010d6522b649188ad07c625d2772c24b1b152ff61f780f68d13045414a80f48c2f3454344840a86370ca41a9831b070d03560ac8bfc81a7035406940ad87820c540568617064d3a3e01281bb037a093c7474ee3891e06fa770c11f05993b7e08f8ed29dbb047c1b184129c13090c7044313804e0c4c07b83c906650d4e18c835306513b6e052836d01193b6603b808c886316642188ec49daf))) (q (q (ReplayFast.packedGroup 6 0x7c670886d51a0e1b6c33b8dfd1bce0bb4272812110fa0ebc20b841f1e1a178c418859905762f2443841c18aee070443e8de7075e04846ff85bb0daa341c20b842301d710c443840e985e620c42c582bb0aee16bc07480eb0db61b5437086371a0e17bc0e0830d10fa0ebc40d823317160a34268815508350706175881a81d715dc40d82eb0b7d03a617988310b160aec17a85d30ba217542bb82ed04ee03ac36e86db0daa1abc31b86771a0e3bdc5e485ad0932100417682450b161c24402887d10e207040fb81f91ad633ac2c080e9110e0a3c6af81a1092a223a0e0c2e102423c6442a40eb8aee37fc2dd40918b1608cc132401181a6004442380eb012207040f8842f03fa2fec45541fd897220ca0f8c1c1056210bc43f8505043e13cc74386d51a0e1b7431683af1066166c12582a7157e0684090841b09aa07fa0e0c42f03820acc403881d05da1a320e0c1fb045210bc43f821f18b213cc74386dd0d1614142968e8f069e0ae415b86db0ce618b42bb83af0c6211142268c57183202a4211815f0c2e010c10140918baa17442e982f505e620cc40382b310fe141410f84f30aee0ebc2dd8ce50dba1b5437084990c5a1a2c68385ef0a5a0e4c0e0812103da024418741ed82b2055c20a84d504010246172881d048a0b840f684eb012208020e0c41b09aa07fc0d081a7092a2242075c87f01d60704179883283832fec41940eb8aee13cc2dd86d51a0e1b6c1d785af03e210bc6e480eb038208cc6f489ab11aa3c640908ce881d707c42bb84f30b761b842f786d51a0e16bc6e481c101d637241228e391a0e22dc46a83671e32248c09081ed05c5070614181fb043e08a46258891038228ca0f8c57709e616ec37085ef0daa341c17a880710ae087c78c851d0da5063678c81590da503ae4778f190da6048467488a5043e1472008c0d3031a03ac00841a582fe06f20b4c5010942161c24440eb907e13cc74386dd057610bc34580eb02d237245fd893e82d30bcc41540eb89423a3c40084b9105500460c680d3002203ac21784f30aee3a1c36e86db0d1619dc5e4845d17fe3a3c24c8a4a81d710bc27985771d0e1b6c37086770bde1174075830b043e2fcc1798dc910f503ae17288531055024e28d8eba8023063441f818d01a613cc008842d1d0e1b6c33b8bc910d500460c680110b16034c27985770b761b6c33b845d1e023bdc2d684a90956101c42884f30b761b842f786db0c6e1b7433484f302d20b94186830b0506088c2938093034a01040aa8d150bf6183c310815d01d607c4163826904aa09ac0c980db175107c663582d9180d0696146828f0472010c1f981aa82d31a344004093806a00bc1b9401181a607ec11484370aee301425584a90b1613cc2dd86db0cee2f242d6840710a2087c2bb84f30b761b842f7830b05ca0c4428286dd0d1614b405486db0c6e19cc31686690daa33f4008842903da316416d88dd18010046054850509e615dc21480110a9e0ecc1d883bd051a0a2c02081a51dfe13540f88371005e1b92008c6190aee16bc00882030402134c2a8823105120b840908168802315dc31885af007e024c0ad8d150be60a34147860f0a9a08e411d81fd01b600443598317078910a6214869902ba0a34147854f008618c42fb4c059d423a3a5ffc7fb0972208a5f9c7f9105e165c70248198186036a318c031006a0f1230ec5150b2e380c24a451d82b20c4222ec4a10b0e16aa0c6c0d30a3a18c40c688190c3a20e42bb84f30b761b5468386d3083e12e422e461d8aee13cc2dd86e10bde1b54683861c90332064450882497e30bcc5c648198242034c2bb84f30b761b5468386d3083e206455fc24b05e6388475d48198242034c2bb84f30b761b5468386d3083e33a440c48e989423a3a40cc6e10bde1fe45f8880c831b14743188283058e15dc27985bb0db619dc77b84a10956126415d8bc91e020ebc0c688151c362062318c57709e616ec36a8d071e3218c4412883911430bcc5fd451d914223a455f8bf30a3a208a5f9c8390aee13cc2dd86d51a0e1b7434586d30ff63a3c24c84a10846292a55fc12105da091471a8e2d05c207b4412857709e616ec36a8d070dba18b436987f9043e14140b2820091d315dc27985bb0db619dc14182bb1e023bdc5e48499094223a4525c8431c3620f2474c1210aee13cc2dd82ed048a379c71682e104ee17440f688dd048a1bcc40187ff11cf16046f948dd8dc217bc36e862d043e14141008157062122862bb84f30b761b5468383af1e32105c20f863110720bb4412885385e63c32318c6db0cee15dc15d8ef717921264250884f1c36214a30ec91d11ba1874369445d8aee13cc2dd86e10bde1b5468386dd0d161b4c22e861d85d60af40ac830c88bb228474784990942108c4734263857a0c2a0c6c2bb0c6215dc2d782eb17162c14131845d02a206342268a4b0c3a2afc3018cd091cf239c70d88e897e30bac15e821f0615148e191857b08b20d9c27a86a50cd2135c677852306dd2f860f782d497ab0554146466b8cd637b25e9cd07196632ea069c0d3113d1b662b886d897a3055c1874bc98ae23af25e3c5fd03512f160dc82a6972b167c0dc82aa9723147c1c346d98b121b6244bc6450836134436148098c5a1a2c0ff852b0342379206ac5150b2e1252069c0d501a6226c177881f1092) (ReplayFast.packedGroup 6 0xba42df4cb78a2e3ac25e2cf1919ae367a2adc55b0aa62f125a5cb4b196e338c65f452b860614aa1e3c031006a0f1a671c5c519a5336e6cb8d9e99a700442a98d34997f16044464cb78b0216142ea88788cfb161c27984a11d6505a627981690cfa16ea655c0111a692d2e2c0888a93cb27544f2849d13b9274e4e98b4a93b3279c4f584a313b12e362a98b8c944b1714008473f8942126c51244ad8e7e12b264dc6d30bda1bb468f4c978da63a5c2374c6b8022349262cc5031a39315e1ab833c98a713ec2a485411aea34ea625cce3082930fe03f812c986b10ac76a4c2d86c23b5a612cba302b62fba2b9c2bd0ae616aa60fc5cd18371b043734c198a06347a60bcdbf08312e860e38ba0980b318c5d683c118b92c566168c3107822e9a335c1c11201037e08480c301bd09965e883230cd507060088c0505060b1c13282bb162216bc172857103822082132c011180a0a0c163826512351f5620083c10fa9099611982e50576162c58a8b1104ca1a440a48c231372063450d4c0580220a0c16382bb18d22084175889e97ff108c6bb4bfb818217e25eac2e917a92fce1b384d697ab190c2f58e0b19b522de22f88b688df15ec2374bd18af633ba1c7c2b1071d1a6e34d8d92978f04142fc44d183fe134443444a98b2e12a223fce7b08fd2ea66d28370946712c423e46358bca18d23eac36f0ca30e4c22b4635885a334a22dc1ef05a107f62df87d50daa18d43288cb303f90b0e1748da70b7d07fe519857103fe134400885711436349474d89f5141e3984201845b058528ce2b8858b075e0b5a269c59d1465134626882e909a51346440858b10ce15c4268438b8a220e2a455c6c90d8e17ac64e88aa971715cc77c4b058ade3aa255fc0ed10e92a9e07689f48d1f1a3c6558dae851b0aec1464a4b89d60852269c58b09a5037e6e880de89a715b4269488f911e2722519c33b07fd239e05585f489a708dc269467f912e108c6c3867e912f162c20184231a2518ae12288e685af08dc2d981270c56225c16b48dd884635046c68d1290ab2374213868110a926ae2818ee692eb14542cb8974920f13cc2dd48ef9c761b6a46ec4271bd51f5632185eb1c160b4235ec50304910b5e3ea82d689a3109426845b5834e05a2268c2370b6a0ebc093862b083a13542688cb70d7918ae11b81270c5523562c286b4916f118425b8b548da3142c36848ab9cbe16ea452ce1b1b663aaa1ebc58908060eb4340867707ae36d436c488f87b23bda42ac6e90d41214e1828c310b4e30d240ec0b31b311a162018c308c7718ec342481b8b0a132a402c03b007209fa372c33b0b3a145c6d146cd8d9a3682368ccdf0d9b1b9c67684250da51a662588e1a8d1b0ebc329c127084a385420b464f83ce375a322cced1bdd134e7368efc83ff0ba40ff4421884236da265c50b19bd0b4e36a8c9d04e108d62c285b1057a08d417382d304ca134c26542d385ce0af432286530dd20b4c18681591bc118ce5cb815f184d18666438c8107822eca2f1c5850bab10946db45d383b6089a2e8c165172d168e13286da8a3b091417684aa898b18cc32744ab85ea362a161c5b5046e162c72e83b081cb090c07282c304f512a628a84928913087c77242238bde088a20ac21f082910c615e8d3e8853049c78c44158a0a14b21f9c0af01010f6624c8e1a8763162c6fb4201875e34320ffc1ff0b7d034e1d683d88123126436c40118022179444180d30402024219bc45b1c1d0bde33985770b5e116467783230d86168c1e142b78b4235aa048c0110bca216c00885e50122220a0fcc1151a2d024604880d3002217942bb84fb0b761b5468383b10dc217bc410889d057a0ada048c0110bca216c00885e51106034c00885e50122212c2bb84fb0b761b5468382ed1e320484369841f0b72379c1d98e2f04a21c5438884df09ca13a427581f9084621dc1d186d1071a0e1c2d08d691a7a025c19b8e090a7201ac25e4091802217941f988e501a615dc2d783b10b7e1b6c36a86e10c6e341c2f7830d05ee26dc4d0893111e6162c048823309a20a340aa8f0e85ef034c00885e511ca15dc2df86e10bde0c3436a8d07058e0bdc0c6894485ef034c2bb85bf0dc217bc18686db0c6e00442f285af05ee2864483858b012208cc1468b0502aa04fc55342f781a615dc17b85be87e700442f2884b0022179442d80d305da091400885e50aee13ec2dd86d51a0e0b7c0908f1911050ef617485af046e165426242db846e15dc1d682da876709146c843b185d620821b9c42312d90c5e24d889285ef1b842f786d51a0e0ade0c6830c83ef0bb441040118bce034c00881f710fa08061748577056e16fa0fbc0d3002208040fb887e85b7165436642b784761b520ffc2e903fd0a2624c8518840308042cd8b8d04020044069857705d213cc2de86d504760bdc17484f30b7a1b7431686d519661b842f78223100108ee6598d0705d232ea11cc04b009a125a111c21f0a0a2f845e88e4c82fb05f45e38ef284071404790420181a600442bb82e909e616f40fb882b03ff1b842f786d519661b6c31b81fd8576162c11b8ddd17aa0c320fbc57705d213cc0f8c5bd01d32f4c36a40118022225400880e91089070604886db0b7d03a600880e901a503ae15d8bc881d303a40e081f11c221b6c33b80eb057a206a075cbc901d5)) (q (ReplayFast.packedGroup 6 0x7c42ad886709ee048c1748e830db619dc2b58f01036212e449941238362048c4ae41b1824620ec0d881270ab6219c27b80c50ad610bc1748da9046e1ff425c88268363048c41d855b10ce13dc0f88179824e2292091c0c50a3a1ff4091855b03e2031412082f302f206c2120cb8d018906c64318f07104d05e667280c4824703142a98c970ab6279c278858113b2031428e88c503e215ac2a984890d7619dc7808bf1126d03162038869092616bc062840703e2156c12a856b0ab2154c6e386dd0db61b5435286af0cee341c5e8846d0db206c44d08999135a0ebc2c38d93066e16a43ae8179080210ac1fa8331090e122c2668509050a06a420d8625024e048c1204493880e227a17bccff17a10b5636d8d9e818b156c2b581f1080e0b5424982f70362095406284991c362ffc4e240c5894e129424c83af1b3e346c36d86730c62031470d87b685ef129c24e84a504aa26b43f287e113c6031619183af09ee367c5e286dd0db61a94334867305ee3ba46f684d70786031405281091ae5124e2ad81f1093a101c508849303620b5424c840703e2156c70d8d1b13ed124e20389d088430044434441d92fe07fc4a542d58aa6156c0f88407094628dc24c849d1462344428689ef00220b544dc85350a7a13742078e1b071a281c20f84030b1219c2207c0b10412174a16ac55b080e07c425183a3146d06c620381b1134206c4203842112b226e42ad8dc7024e1b54683840e836306c4136c40719a506c64c185530a2a08e413686db0daa19dc16a877303e2107c211898119de06c42c5892484db10844a6855b04da124a16ac421129a156c24984f70ad632cc683812705aa135420e854f1d4d0b5609382e905a9124e2038553092510862038553084226e4249ccab13151086203842110b5103e20387890f1a26342ac85531c0e107c2118999081e06c465b44218ab6213421084971b92107c6e386d51a0e124c7034497909a14542038553092e10b621680110bb5125e179884d109e07c42c484030a2a101c2ad856b0aa6371c36d867707ae0ec4582841f1256004468544218ab607c4426842105ea0bcc459892905763c1c4ce8dc70db619dc5e48635131d1086426851503e2156c2a98dc9083e371c36d83d70841124e0908de6884310b44c74407884210942038421083e07c42c2855b0ad615642a984930f8a1f1c21389f50362130450744938926142c27f8421084e101c20f85530e4208e424b8d0510d51c86249850710f5125e46487210361124e0f8855b0b0a3062203c1f1092e161420387a909961b9c2f586e90cee1084213842519b2107c24989f51b3e263a24bc4070f52108421281f10ab628ac24b440783e210842138425083e156c2b58407128627d42078d1d141d1ea62108427084a107c0f8855b0ad615642a988a9119232dc68e88d0880f108420f8425084e07c466c856b0b0a34f42838503099a156c27b899b0646367c36e88ab0d4a19a42378bd106e20dbc01984a5094e02943de840f0f52101c49c47bd8f7a24fc203cd39080e0ec269eccdf0dce17ac6cf88509337263c207899a9a37100c68d4d1d893a2e7a0d8c55903620e8c1ec4a2b8b0a28ac26544978842107c0f885850ab615ac2ac8553141e109c265849d092e27d268dc3231b3e36b46e64b9f973e3bda67fcd371b3d1aae64e8cfe892f125c3554cd98842109442f44c1893a1aac67a849786621ba41fa86771b61103e28f85810ab2154c11c8eab0676386c682840f0822125c66c81df002a3b4426083a7012a0e22689c425084e26ea686c511070d14ae345852a8ebb129c0e8846c899f341c6dc44219a1a1d7421086e719da133c36988589a1b133c44044ad8b0a12b2677c42b092533ae67086a093bf140c28588c08ebb219c267c1f10b0a156c2b584ad89ee37d2210cde103e109b61748d5c83e3156c44d8a2b10fe226c21081f104da25842128d1f099a1d62136c87f0842109413643d989a60cec6e18e3d01e60daa136c89b0842346443f83d90a42156c2b58e131b42347c35084cf099a12b43ac88c304da277a3accca10bda388a256cf030eba1d64256892c8c83386c506442199d622720f8cceb0ab6226c27b856b05d210840f88a188843226c174855b09ee15ac32084210d1e234a2e6c5cd0b96133c72d44219136156c17484f70ad63bf4210868f1281108644d82e908421a3c4e644219136156c17484f70ad633e467785191a0a126466b899f08422652677c68f141933ae1ec8ce58aa6325e2f28d3489af0ebc19183c4895b0d9c1d784f9064616c422c8c970da6080434986910d4a19a426b867317a20dc41b78507078a074c1a780a5021212b266cc5590aa633641fa4c1999be28ae37385eb1b8d0f661ec887e93fb1b5464e85cc935f140c60f43d9913633942ad88651b8e1b7436a86a5193a27f468f85070a0626bc51583d917a127f667288650842156c6e386d5193a30644fe44218b1e10820d8cd0503610f6e6d583da8363145c2c085590aa610ac755833b081e38f40d84ce98a061732672c89d0aa634d400888648b87049c17485c29897312c6bd4ce38846350266bcbd11a6e16f25f0c5910ba92d2e2e28caa8ab716042ad8888914b0ba45f08d1b1d05156e2c08b4b10c1124e2b58559114906c624b84931b4606c4260426d85e219bc136855a997f) (q (ReplayFast.packedGroup 6 0x9ae207847303ce2bfc1358b21060e2a72135c47316722d340a78a8d078221a20ccc473015e066408c826b164200e416e8075074e1fda16ec03900b2174c2a3419988e6119422f8199169a2d5459c82b1151a0f043e289ef05ca0b72396c7610fce069c396440f88ca117c73485e7081d1f1659085670aae09fc7218a8d078224023ccc79914f91e265aa8b3b08d22b82367c97f1599103e239845f16aa2cec57084690fca288a1d3c2e5074e103a34dc96b15f5174e2748567133511ce23080af03d6117c72484bc88db24c44c689b703fe25621adc36304e90c5e27084db0a6e14ec16582c183d61b3a13ac1e9092d08961838b18815f09d446880af144e2d52057c275015e089418b845f08c207ac25e835b06c60b04687814d05c627ba160c1eb0d9e138426d88d10a7509d60578225144e0c5c16082b108be118423681eb097a1b3c72c805f04ea1a6c27084db05ba14ea236c4e109b611b40f383a30a7111b627485671cb22c8417482750ee204dc170427589d2159c13a82e1081d0d6e22f846103d6174a160c2c106b60b94513822505620b745aa413388be118444e888d0266224a1adca27062e13842b3845f09b611942ab8b2105d6208413f8e8d0a6e14e457f8455060e2b32160c0af02a20b0216ec45f08c2004423942c1844a289c18b81eb056213842b3845f09b611842328557167e1b3c13f81871d1a14ec00889db13c611b44f640af844a117c23280af05ba0b040cc8225015e0b741608a2708be11841ad8e590a8e12f4367835d0f12227a3cfca4f16320db458e4789881e293c58c8b1d06da216a34dcd0f1645151e590889f081f0ba4425435b844a02bc16e8a270ace155c13f840f088a11842ab835b0a8e2d521adc45f08c20d6c1398b54881f124420745d386ba12f2248c45f08c60cb2207c2e5044a0ac422f8461081e0044468847393b6278c4f6813382663572207c0af05ba08941608a27081e1b3c5aa440f9692297459d840f05c71e7c54742dd844a289c59f82ef113e203c59040af815e089451384e90ace0b7417183b3052a2cfc239446d8d3611b2239ca9f02aa2ad2099cd971b2502be0578e2f0cde04e40998225144e117c2308acd148629f40f584bd06ba0d8c1b08ac50f322b1c207c36d131902be1128a27062e13a42b383a705da1c5438882dd05c60a540578b3f159902be2ae85650ace158c2ab81411ada02bc5b98d21143d0e9e2b384e905c20b7638a871119cd0a9e5528aa906122a8a112c225054e108416542d983be06f2153c225144e0c5c15382d9159a14bc56742d9874e0c14587852f16250a9e2398e450aba159c2ab82a705de0cc413e813901c6052c04487c5081d0a9e16e8d43130611cc7228a2709d2159c22f846105da0a9c17182d9044e390403680b50112031c25e849085b307a46658490854f39142ae856705b2339c15380610ba50b761728e45144e13a422f82f11c5e37f467387f50e861f643c4857909ee335c3d2422588e611842328af5044a076c0de82dd160a04cc7174b058ace155c177814104f90b7618b8af5044a11944c18ecb08e6289c27485670aae09e416e889f101e0e9e590852f1645089657a80b908e6391451383170aba159c1538225044e155c2398567062e2bd42ae82a7144e39144c18113044a2e3413c80b9050607ec3e2866f160a01d41d38b87101e227a5c3c33f170e2c8456c8b0715ca29ac58e8363006607440ba81a9013e2c7c2fe810f0be52e3605c85670aae050413e8ef105dd0896274856700ca08940f482ff19ce0b841d98141092312444104b058fea1d0c6ad8d5695eb108418b84db19a92b060e881d515a911ce513831708be11943db81e508e62a765668a1f89c2136c29b84550a710fa6230846307d20cf2507ca1f09b613845074a2b99ce0b8a513c45f111a287e230889d093a224a507c53708be00444ed49d993c612744f649ad9aa235724cdcce705c1260e2ae856708c2119415486a31cdd103e2078d3092ff2a7455d496b95020f0457b47fd8ffa2262495cae11626097c54748ef88be1184036806b0975234600889ee862f226421088b708c20c5a459c47315991ff62308b55062f0c5c3f2c45f08c2287c51347e18a4e2c023e2c55d0ace082c10482a68f7b2bd45618ac106062af23dbc45f08ca3a323d4cb13060a2b3a3b9c0cd1c8d1d761f483868e43145c19d8ef48d9f0d8424b46ab86be34a226cc4d91ddd0c6e1ae831a8d2b23bc2de42c585d21702135c26b058919f61da8ca68ce313ec2b684a11d5a35ea2edc011107516062a985590a1115ae2b6867c8ab714542cb82388a57016c02f841286ef144426e83770a6914761ab8ca88a1b14342b684f30a06161413886cf0a561baa286c4f305a63a0a136c21f04da1052284c049009a0ffa27fc0c70d2913560ab8b9889830d5419e44a9836e3bd2253c3af1b79125e230845f0979125635586d48927367c69b846e891713cc2de41e583ca066223fc0c504fe09ec0f18dd6880f2f8c0ad8b9680fb01f40154331818a00ec01c827c855b0314032803b0072018c78542418b2e145412084a884db0ab4187424188fe12520f8c5e51a1506c649e81ff12d5048e0218ba0818b031413681b1018a154c0918d350bca272a091c1f10ab6219c27b812305d23a0c36e868b1e0a06c445e80c5085e) (ReplayFast.packedGroup 6 0x13e474a409d828202dc562809d15ee04fc11240b7826a0272057c20b1b31027606b80b7158a027455780c3015e182c06d810908a22cd206bc0b7158a095419c8adb04c2052458c40b7955e02dc528809d0c02334205bcaaf01ae02dc17380c3013a182c06d825504c20ce456d40b7823a02bc05b8037013a186c08480ff166a2a5c1af8cc51a5e2ba40f18adb028a05d206bcac5155e06ac5628aaf015e0e040ac8b36815f050457b80af15d200c402181310392068456281051666035c0fb8d388357055c53641a1813a04c43008213199e04d45574141813a186c0578ae902822b143db81a115b505060d58a6d164e05040ab8a9716d22aba0d5c1e71c822c9a0d0c14902eb35f458c4131966602940548a51028e2b1206bc33f03d1027604e80af874e0a4c593409d95d205d454b80ff034200c402181ab0bea02bc04e8a510146028457b864f1589027601b8ae902ea2a5c07f81a10062010c0d585f501b215942b38b2702822bdc053809d158a29b4023807b0262035a0d5ca97067e07a416081ab167107a622f846104d505d60ba81e915ed05d6057811509d2138410c82b9042a03ec17d8ae90392010c018845f08c20c04562810502e90c0608a80af09d2138410c82b9042a03ec17d8ae90392010c018855d08560c0459a8cf702120dfc2fa834d16650c0621584e109ce11443ae42fb8aba02ac0538b33158a0e041bf845119ed0ae615c8099014602745288e4b14d90ae657481c9164e02bc57480430062117c23082b902eb17d419f8174857313a40848b351cae0be41d982c684d709cc5d241f788be11842908527096e2ce20f4c1151e2e02be0578295164d06860e481cd15ee14dc59c4175869609cc59c40af85062ba40218615006215742b38a97055e03fc06080ef02822bdc0e481a1166e02bc0ba8a6d02b62b12057c175158a029c2fa838116660e1405741a18792118423183d107aa2cd462b8b3082eb10f421f8b3516660d34473414183ce05047208a6c8283056c0b38ac5166e110459d40b9800207ec05c8283050e2a5c593811301f60c0431a82288173151c59d883303421edc05c8b391932072c15880430aba159c155834b08aa2ccc0a082bf0c7e09ac68a40b9817200040fd81e9167614bc116400196760004085810f158a114c59a400185f600040fb81cb0f6e05d2005c00b011505d60218adb193205d46c7400180020a0c14384ff152d07de22f8461067e2cec0fb849f152e2ce45d281ab868a2cc41bd837f166e059c53640af86822cc2000c001158a1edc15c8287152e2a1c56d825f02ea041c5ce81cb0342010c17d82bb1676127c2fa85f30c3617f420781ab015e2ce4242849b166212941aa83571666399c59a44a588c2118c19e83e90792185c59a449f88be118419f834b03ee2ce21a5c33f06960d1400dc3e9166100063db82b9050e2a5c5438adb04be05d40838b9d039606840218649002a006c05f81130a8e036c304860f0bfa187c0d5840f05f6000468a8087093e2ce215cca87020e2e740e581a100862b6c0ba825f035218942fe861b0c7a103c15f82fb0a6e17cc2528b388283095448a8adb04be0502000c0b905f60ae400045478a6e2ce42d38b3508a62cea29bc45f08c2343c59d40019666072c02182bf0c7a18fc2fe81a9000205d468a8adb174a0d0401d81e119822cc215cc0b90396010c14382b90c922a5c00a801b017e031c5438b9d01b6183c68a833f1ac22e9217dc2fb15ee151c536809f0a6e2cca324c283050e374c54b45378a6e2b1412dc4551675050612d8a8702822c622a3c537158a2c9c26d820b1c8208a40f4844d1a8914de04d80a9164e2cec5368b330977082c2998228883b082c72542fb814e028c1818ac514a20b9e0a28b1884d70294109c14714a107de0f4852f0975070e1848af68333026c0538a668297127424d889482672a0c1848a80815f14bc0fb401d815e20dc00e80af026604e43db81990ace155c5898af111ca0a1c13e84ff154104e6230846503b606fa00ec1c30022231c008813304320074172845f027224044f7821313b504e62f3801d02661edc0cc85670aae09f419880110a5e1c540718139029602241358d4884270acc4d64133815e0b9c17d821305fa007409982ed0cd6246217dc49905f6283c2f341338266227a17dc4e109b614dc3fe4133803a0b94159813284271384274821300b62cb2173c1c3101507de4778f1080b7118423281df037d007600e8b1703322c1c02d82e703ee355c2e941f7815e06640fb8b0700b61d0c2e941f78ace2c1c230855703ed0b9e05782fc80b70124025841c803b066422f82fb05ce006c02d801d0e8e039c53f42e785f6208417387110ba6212a17dc1990ace155c13d82790f6e050c3de41f784f209ec32484ff0839070e057846108ca07ec0e181f705f62b9c0d3889283ef07dc0d38461112507de2b384e90a8e0b842308465015e07ec0e1819915c60acc0fb454788c2119405781fb0386151c0fd80af08c21cb40d387e319cd107654a828715c90cae20e89ee833306640578e790655151e1808ae688e709a419c434b86960d4459a440f95b6063c57443a788c2119476142dd94a2295c1e08a3c8333289c0cc426b88be11844ec89da8333103c23980af09c2136c5aa8199023e3c5c2278538833302bc1358e490331))))) (q (q (q (ReplayFast.packedGroup 6 0x1c5c15e82eb05cf16142bb807b0e3a13ec6cf86db0cee16ac5e484990e3e386c67c872485b7161444a42c1807600f451942b997c21c02154ccdd120d04c6020813081f313f423e40f5807600f43aa875709fa11f447b849901f216aa03dc70d0e1615b407a807b0a1a126425087050a321af437b407b81ea1c34385856d0b0a018c030803b007a0194033870705720aa4381847d11ee126425886f50e0a0af45cf85ab0dee1b1c03d8ea2855303d4386870b0ada018c030806500ce0aa403d84ac85531c3427b84590dfa03d4385856d0b0a16c437b81ff05761be415486f505d608cc2d185bc85731c1c37e870d0e1613f438186fb1a360bdc37f8499093a386c38241fd85da07f2156c0411b050aa612282ac837338bc1258d050372167c362429d89e6170214bc4fb1b1109de0b281611799085e5c0816316c907f604c827683ef08dc174856d03f9070e07c873d05661d6a07cc2bb057a1cba07ac71101ea03e400a8013025903e607a81c303ee1d9c35b874d00c600546c080f90f2203b4752879483ef1adc0fb876d0eb636043da87ed05d20b6a0fbc6b700c6019c6c08413042e07fc0fb42178e921da42c584030ec623743b541f78e921d3c2018c11024e1d420e1c0110df906b6121833081eb06b40fb81c30e9a018c032879d05760b3417a801501ea2f6c0768e750f2107de0d681f7027e004467841f7835a004435f41db89ee1c0a0e1c59b049619bc17a8063002a019417682cf055239d407b41ad9bf21e943af87f103821fc43af82ad09a209143b7418f8af61eba09cccdb0db1029e2798cfa81330314121880480f701ec03a841f09721c4403d8075084a1c0203dc41f09720124023804d07c601ec1c48cb509ba02643e5878d05e21dc421181270f7216841ff858107460c7423d87eb0fe61e9c23587da8133012c02384eb09c6085a03dc04d07c6011c024841f0a3e32d465c8d6509ba086403d85a107fe0c7420f8581009a011c1c48425074611ec3df87c31d121eea03dc427084a1eaa02ac59b1a69006e27c8eb8801f028404d801b14aa28ec0078a3f0702057452c400f8142006c0078a5501b2296c04d8a3b0342291c1bf8a53090a01ec023877300a901ee000845f08c200ec3e6846914890156050801b1482006c050809b147629541c0815914b1006e054801b001e070c04c841d1651006e03d801b09c2139c1c8843b006e01ec232800f08be3a3404d8a630036029c0248a6f0002036453a846900aa02642b3855714e604e40c78a6503b6035c03a8a6902220e3c52f418f80020c5423483350cc6186c311818f064e09541e08ccb14bd04e600783a10d3a026c03d8a730002003c06c8a7508ca117c7468a6308d2159c2ab8a69071e07da053c09b14de0e7c04d8a6100020c5400780d914ea11a402a809908be11840538a7314f20f4c19989f90f62198c242862314ca0c9c09c81db0782260c03a811914bd029e04d8a61000211a400780530132117c23080a714ca0cd424286670f9e189c69381ad14d1029e02581391a4e260a00dc55d0aca006c1bd80a708860fe2053c09b001e01ec00080d914ea119422f8e8d14c611a41aa83e914e629d400080a7078207de0a68a5e814f117c23083a313a6275203dc13d001e01ec1c080a70132056455681998416025a053c00f0132029a06cc36101b1029e04b820b1655003e053819903ee02a457c800f02ba0e0457e400f9526003c1c08aa502b22bf2135c0a11d9e096e7188ed8844b0d0468a40af816202ba10ac0c30bf1084e22f8461094612843e741f7814e028452441e9808a010c57541c3815229c20d5cb4d1ca22d020bac461121205d40a584a312210006248800082eb118448989088283138422f84db08c212dc13a853a826303fc5fd40d988be118406c410786863baa06cc5311a45035e14b83a681730eb41e2409f96aa1f845a4409d853a02741e783d11531027659e83d5153501f60898e26801f0124066807c800300045438143158a04ec5578159001e2cda02dc55d0aca012402683fa8037118423184c0800b18046674001800a0002007c4371675001604e8b0903aa074457b87b715b50006000809d1612041c0028a970182006c06d8131001d006e04e8b0908be119412a80d6801f03040208b33013a2c24083803108c2118c304860f0c26345419f8ba506822cc419e83c901de0a0c143805b15d100160008b33013a2c240838031003605d4307809f000a29b401f85f50c3602e456d825f01b6003c0c5407d88ca118c01b807c81730274584810702ea183c06c85670aae050412a827b01b6030c09f8aae800b05d43078049013a2c24083845f08ca001456d803b0ee62abc06180db04aa0672002c1750c1e0004599809f0036027458481070062097c06d8005001e34b204fc09d1612041c04c80ab013e02940548af714da294456280b900f62ba4104809682eb000409881748343076c10485e882eb00c40008b330036027458481071a2a001c001861f0c0a3a140458adb14a21edc0a381510f79006e19f834d0682006c59a4001813a2c2412d8ac5038605d40008a6c82eb2cec25d8b26828b082c114400184b62b140008157155d050622f84650339035e12f819d15b5000600081351589000604e8b0908c211941848b3b164e2bdc29986a315d200040fd8228816f) (ReplayFast.packedGroup 6 0x22246e088850b3612e46858803110e12dc11484a1043e319a179c2f7105a0bcc2ef42f79a12200c2e28d2505ee21e2185cbef1caa31ea180c01110c10bee1d1845685ef21b4430888d111216540088e9b110a069c0768897057609b2178c82d111207fc43042e785ce109443c42e79c26346440181b911090b562c486ad0cee0cdc24383cd0b5109a6134819684bb030412e407b815216b42d4807b07350b4e76d836d0c990a36212841684cb078410e4223940623646828946836f088c0db842313f6166c4f0851b04c9088e20f859b03e2107c2cd8caf144a06dc20f84b913ba22fc28d81d91d76210a0dbc41f051a108c2ad8dc11b9206dc11142d186ce3ad46bd41b78e420cec00983bb036e0a7c1fb8279089e370a111c5c51b8200442f285151d7612e42cd887112b6088c3ff428d883e37042e2801110cd088e0f782e90a0a087c27988090c8e1b7422d8545091507661748222834b07640d240139c361c840ef81b70676167c28b8239051a0fd426980f3022e09e40098390844713cc2e086dd0daa1b843168cb304450b3e2d98bf285830ba466f86e70c8617ac2df85450d950ade017803506ce13d45d482b68573292c77640b98aee02e433982d4817300d401880b8856f0ebc31842b58aee0ebc31886790cd200bc01a84fb1bd9004e00986aa8553004c2e9428d80260f62145c0130c550a0600982b6848f004c123427f8026349a043c013010d09f60098df284f7004c6b640898026022213cc01306d500ae009802a80eb004c03a426d8c760a3a133c4fb1895035602280d4824716cc2534107808a041a019c033024509962e2842c84c7162c14642498af6135a11fc4f904c908f62118dde82d315b40b44235818a32f2006c0ff001908c6061825c833302c40cc41b985e206e2072c0c501c908b60628dd4844b03146e5421d818a09e210dc0c504fd07f6062827a83b715542ab85590aa6099a0e1c59d196d06f62d98522835b15bc745408d8ade3c0200ac90b0001003606080da80070db432e8603011a000c006801481f3034476040e1818a0a0206ac0a9044900de1b68036814312546bd4099802613a4515407b821a042c2d640678da63a5c5e84065818a09f2031c3e51bb501860098c2c807b0d1c01a80a9021617d201dc2bd01c100e62b68577139900de0508ed8805b19dc31b858b056a2e2c145849912e90066615830918d9005e2bb8d851e1d005601a836d068e3672009c07b005a004c39180370e4d004e016807b0e4e1c342ba807b005a004c38c8065002e06ec00c871b01aa2f543648ef680271c3400c807b005a1c6c17482490026090c1988727056215b401b87231aba1b6c36a86771966364c392801505520b442a585ab093217940d640158e1a006403d802d0e360ba4009824306620ac439380370e4600544d640378e1a006403d802d0e360ba4009803b007a23dc27784fd002a0aa40308e82805b00b400c86f8805b1c2c01b86ef005900de3868013007600f427788f703b500b6386856d05d207bc0098255007200dc016803b1d06229436d86d50dc2018433b8cb30bde087410d82d10462152c11e823f06620ac418685ab0b5a0d440868d150bf617d430786210c02036c0c58cd116ad018600986d50dc232cc2f782d1061608c41588330803307f4009401585721c1a009c249002a0ae40094015802a1c1a009c01500ce1fa403d872900c20194116801900c600e401b8013007600f404b842f059e1fb43c082bd09ea313c61b8bab189a2d645c4826106da057c1364067803201ec0308065002a08b404c8063059e019c44a82bd18a200443cd406780320bac03d86550dc217bc03382630e4d019e00c86550daa32cc3588cfd00320af40e188a10ed9006604c8743085e019c00c8cae80cf026400887348033005439d807b0e2e02643a1801700ca019c2cb859b037a1ce439e84bf18921cba00ac6f50492019403182cf0e1a1c2c0328067002a119c00c84bd0bca3a6a00cc015057a00ec01e85e518f9005601d803d002a03e400a82bd05d615e42d78039006e00ec01e85e50c6a30ec6378b1116ba2ec43d6877904b216241b68ca518ea1b6c33b86c3088610d465183cb1929005615e806500ce179431a80151d3612f200ac039176200f46378063002a0064033823508260cf463c83c101ee31c43c840d5813201ec3958499093a035439242b980f6087c37841ad80f6005c03285dd01aa06ec14981ac855301ec0f786f08493026438840f5818a195a04cc70d01ea0b0404c879d055209c204cc2d304920b0407a84f30a061dec2c2827107521b9c17282b901310b4e07a8d9f0daa32741388ce9084a1f02124c0f504920b9c3a5875b05a6367a173c2c10d7a03d2124c2c101ea140c124874c858315b42bb879c857303d42f586548133026439940f581ea1bf211ac4fd058103d638382b90aee01ec11a87190eb6161426586e90dce19dc2f58dc701e908d6173807b046a1c9c3b6850b03de0ba42e486d51c2108d603d823501320b9417b86f0846b08d417b82eb05d21cc211ac07b0e3608d438b42f78b0a132c37385eb1c210b9e12582f701320cc417282b11c221b5464e870b0b0a132c17342f785ee0bec36e86d50d4a32742658cf50b0a1f7c2c787b51c361a643bd849917a21f4a17dce1105d61bd217bc07b0e4e)) (q (ReplayFast.packedGroup 6 0x118429d809f03d312dc23981e88a4705440a6813d0552159c22f8465011e148c26a83a503ca13dc0fe452395862aac0ab8a6a89af035c000832105c6135a28fc0010642117c230879f08d22c84107c20f1349143622f846113c9000e0008b430006295a26bc0011692297426b8002813f138422f84db08c214ec25b809f14ee225204ec09d09d1097e2b381fd00020c845428ad90f3e097c58342f78002117c5a882f715b911a60008ad908d22c82268c4d103ae073457144d1961e072c57744bd874a2c8a01fc50d159d00f601f8001159e2d245708a8f156e2c4c0e8803d08e907a6000832108be12f201fc03f034207a206fcac914fa2a8c268873701bd146e26880028a3313ac1a3800106420a9c1848a83161a2c2c1e080088997000422f84ca8a1b2c041838b2289ef000419084db08ca078c6f844eb801e2b1c0558abc89d3000422f87770f260c8c3d844e789d2159c1708ccb074a138e5618aab02aa2a5226bcae1038e2bc2019cae100662bc226ac56704360e9640783a5103d13062608ac1039e2b5a01fc045007e29ba1e7c45f08ca07921a3c001068e0d245a140d78aba158c02581a101ae0f3a269ca891a8d134600083210f31132e55d82f7159913065608af28573147c15c44bd8f120b9a24bc05f00ba125a23bc50f09750e0e74f84ba840b0e0c2888381040a14ea140c477050112ee29e8e7f0a7512b62c28e9d0b59123e256897282eb22dc495817487cf137c6a642d9891e0b6210cc21911290ace15984bb11f90f7e1f383de855b03041564051869a014225dc2bb11bd0ace15982bd126912d600889d08967128415d89170a8a164a253c4a711c20aec482449b8b1e126a168c12105a10e6e186839a894f0af4253449b8b22126a258c939137607fc4f944ad943207fc4a244a7920a0acc4a044a58d1610520d8ca030362270a1d0c3a11441127e24c820c893b15b42d4449b8b0a24ea24ac5850b1e25a2248c5770ada2582016c23300590a1622e828505a9122e2508ef6890f0ea442141238dd21b9c322812287a3321c5f183d1191111f60fa822687171374271853486ef0ddc1c5432d865a30a223dc29b17e911de0e581d5188111ae2b387b704350e461168391048d118e25a84b300e906060c08e8c865b0cb41a5c34b17750a6e0b18bca819f033c14d80fc865b05545f2419b8af21af2039c32f065a01cc0cd445b957e20d222ac0c51d21114e2b68e1c88a30c146dd85ac889f17ac6cf444189ba138c29d425f84be204221dc4e109b6050429a442d823e345a042c12d07220334042435f86c60d7c29e441d800229645658a8b15662d14135c36d04d50cae1958a38881f10941ff4407808e01341c443ff8d821d6437384cd1a3d0ff627b82e686d7135460542f189e617c20b2c16516fd085e5cd8be702c230320c9c2791721059e10b819305e205741b54145828a059c6124003814a000a1ecc3fd16d5070e00981c2842f048410b40ef81fe03ba134c1e304d102662b3809881bf00c406f43cb8af21a521d4c5010ce10e9e5688ab902b22d4a00cc01918b5096e052825a841f0e9c1074361843e1ffa1abc35717f22f3c0b18c3286af0f640aa815917dd083e48689a682cf057c0ae8b6e828b2f3c6198167170502f61078445085e370429085e1028a0da405e4145828a0d5a107c44306c10206107808086c310bc22283611cee376a1b0c445085e370429083a9088a111c217836900aa3b841e5836107f704fc0d440a38146029463043e986ce005a1eccbc302ba30521aac35516f10f562038c2686730ce463343cf8aae159c2b2827a867331042428c5e835306a419c43cd974e0c245d8433f867e300a1e5cc2f1839091e12381fc86d301cc1b443c580da01a420943a986c612fc1b4c06f082506ee01481ba86c30d841b4852706ab0d540ae8155180106fe14f81be874f128c25089a2874b203c73143a18e7e3c6c50e412d804204b21cdc279070d0e460118b6686d30da40aa815917d90da65e0815d18250d5e1c4835706d10e3e36782e686f3000457f82f715a904b6012812c86c30d840aa815917d10dae0af8b6286d3146c19ec38d07120da419e4361981e05745de4355976e05645eb434b82aa0574605434597ba05645dc4085810a00aa0adcc1d171e056c5ec433f983a05545ec4195848e00ac0ca821a864f011c1934339983a31541828c50866f058c6324303843e200210cc21f100d06a610c8d67060e0c0c611417382e606a219acd97120d03be06080ee864b087c3794315842239ea10aca8b02b229ea01ec60b007900260828ecf042a183c004865f06490b4e1a3831505a50a0662181c918a109de1258280842f064c13b815502b22db20c9c19304ee085a0c9cb71176a059c5fb419183a2075461c4003868e000a08ec42f0bc102ee0938d071966376464f4061823a02ec0304053876a108c20b400b801a183c302861f03260644029800a8667007c04b433188ee331a13bc15704ed0c9e0588074833f11dc0cf431d876a0ebc42e430d874a0e7c03a43018af615fc48742f788d20b9a178cbbf02b62dda107c20f06f213b2173c88b05e2223443c82f7108221841738be110590bde44582f1111a0ba4347887885cf0bc4446842518360b9a178c2f10b8a0c02179c56d197d0b1607482c485e310bc179884105e2) (q (ReplayFast.packedGroup 6 0x21a4101841f08ae0e4c14d8a3701be236c51c84f5082a168405b86b9073e08145148ced1d3203c40798f19031a2c540738121029e0a2a14dcbc5045225240ac8c1c84070a146fc88690da61a4c348868b053628dc46d84f5043e28e42448203093228c42cf85171c360f5c503429b9b9e21a2142c869050a26e449889b30aee241c36a8d07051e107c21184571332081427f89b705360702147c9311c0e048470081c1136d0a164348285083e115c147894b01be28e410281c109fe0a6e1768e011b2a08b2147c28510d213ec20f8367178a367c09081590dba0d5c618866909fe1f545d3428590d2373c44f41ab8da600242f686ed035509ee68989c3001226fa13ac0c5048a083c13e83ab05a105461d78503135e24bc0a888f08337262c476898703362492139c30310f909be4ef8d52816f15c41b383230946019c05b841f0ca109ae4a689550806253a0f7c50503dd09a6217845683df07bc706854d059d048e119812284bf36640a2420587ee0dfc0a2400180020812112c00107e5085600083de8427000422a408580020212040c001010103e600080f8841f000411241dd800207720fcc00107b907a600084ec837300042b441ab8a0623542e78946834313ec42d419d8d0603aa0c9c4b112cd05f64e589cd091627220bdc0111265017e20f89e90d7a241c36a8c9d11aa384c68c894100be234a0baccf5127d05a648386d5193a235462c89f282cb15b42bb89ec82a3164411981230b9d053617482c48297137c27285348283385420c4133942a108c50041199c6e3844714898881c73aac50640df940e108c50d40378b96384c6f0803680a315b448386db0cee1b7434584f30ad605a41d4820308ba010c0e4839700a103662c482bb01da0f6c14740d791d2027404f40ad884a002204fc56d120e1b6c33b86dd0d1613cc2d78501094215ac0b483a90406117416a8405039605f204ec56d120e1b6c33b85af0a02128414281688133140c4fe829c811315b448386db0cee1b7434586d509e616bc2b58169075223a4101845d1246043c02181cb02f607cc77940659d5624fa02fc1b914190146087805080b71094178405790ee216c6a08882807f00444f3403d85762252007c32d001e0d2c23d403b8022249201bc58f119900d601a803702ca2fd201bc15902be2dd201ac36b185100ce51c8b7b13dd00761bb8388802b101c0c9400f82b20a6a004cce118a61ad2001c10500750006000804d009215742b280030a1214ac04e40038002125c026804900be117c21b8433086a10ec02d800309d206ac10980150fad000e02d8497009a012422f84610f661f443ee814b0355000601a80090006007406c84490886112c26d8d450002117c2308465159e2d3c5918b55001e0d2408687a9165e0e8413786a305d600ca01ac14f00130074001844901b2002426d8d44803b000c00e84490896053c01f401d8006112422583170013110c2248034800700242708003088a000422f84db08c200741ad853516aa2d2452e801506da083a00ec4e10006111422384db1cfa00fc165846108be07a2004c14d0006111427084db02a2002422f84651d1a159c10d835b0a6a10b40ba4009800611140a88447007d000e270856709b6000c226814902860aa401a8535001207f425e4003803a000c09d814f0a4600dc01e85670f6e0874273403d80020c842ae856704de04640f38d171e2e132c07180890342390419382af06ca2ff406f82f6806f117c2308d0f08ae00dc61a87a909c500de13a806d08c2117c6878b8501c62dcc044820b165d0076001814f0a4604ec273801d006e09bc3de403789b6138429c80010642117c1bc838f060e147a00ec4db0aba13842b2856708be118423284b703ca14ec10e843704e60d641fa8ed509c60d541838acb1546058c54840038a46000c154801d00020c842b3803703fa1edc1d28a7f163e1e7c54283c111d900de2918003055200740048037086e00042ae85650ace158c230855708d61edc0fc8b85058e0e9423483f91ade0a0c58f8a85163602b454a403789c2136c29a803580020c841718473116d00762b3845f08ca00740fe819d074a097a00ec4db09c2002429c84f709aa147a004c56708be11940f2821b167d000e00487b7027e134c29180010ace117c2308465007a10dc687809f00ca035c2f2801d05de026435184d1006a000c0a040358002117c0218aef15c62b4c23c8aec8007003c2698347000200d402b85f5042a196c300813300060f045a180371561000e2698347083a000c2138408826700041908a5705ba296c2068a4c81af1edc2b380650aba179c1148e0505dd027e230845f0012148c09f803d1a1e10dc3db84d30002035c56f809f02660506563851b148504ce59580df82b22ab204fc1e70aba15942b385630aae394c720827a807b1edc270856709b6027c032803d0a6a05d201ec7b702820d6401e409f8f6e134c26b4009827e148c27084db013e10dc134850d09d60d1c1e784c10012159c032831f01bd002615384eb068e000419081330a321a6c57c8a4906da0022134c09f00020c84270845f09b6119413485270a720e3c2f385c5002200042398b47151a296c1358ab488e7117c23084728a4f117c230827306b22e4a286c5390bce171422f846111660044239c9d30a19027e270845f09b6) (ReplayFast.packedGroup 6 0x100c15d8beb1d5e31e2016c03b00121714016803f1396004402a403f8b8a015421b84b9012600444ae81d9117900b601d80090b8a00b44e580111062272c4ce8d2513e2050444a402d807600242e2803f086e05ec0088039120e1b6c33b89cd02fa07dc0468ef71b9200b44ae89c709320bd447a80c5048100fe01d80091a4a00e401f89070db619dc04e808903f637ec0c983ad017210bc74d8457072601441de805f1281022621784570726022204ec98f125203ac4cf4089920e1b6c33b82671192234c07588a880bf1d4c04f893e80a3121c4b7403f939a24cc4dd809d1d36272201dc0090b8a00ec028805f007e015202fc05100be1714008805500a1017e2cd85b713160d9c02f8055086e12e404989eb118a258c218812711fe106c1d5821280bf262c27a86930d2e1b8c02a84370972024c46281ef12c501462e280511362279c418805f13fe00fc692405f88461b4c3488681112e2252028c8670b8a31ac4338051125e26d44cb819d112d014643385c5002201446fd81b108461b4c348868100be251c22d80d280bf225c44d405180a2251c49e8423080610bc6494051885e3a6c22b839300a2280c46784b313f5014627a84230da61a4c348868b0d02225c20a88d8807700242e28089086e112401d805f0972024c028889500220492028c4b90b8a004405b84f3079205343b2896100a2016c421405f8012022401d85c500be22546f188310022162c2cc898709f635ec0a682bb0db61b844af86370cee17bc73a80171dee0ec446088fb06a20bac1198d4f196238941e581a302da04c202fc00901121714008884d09e6017c0a6883a80bf00240448437007616641e484491cea017c2b68907002e1b7436d86d50dc20b1c159862d0d1619dc68385ef08ba029c06c8505043e33f4747831111f212640af861c81b3229c45f802d1145029e1b38c7318ee308469d8419072a05541db81210c220d1427f8bae80bf230c02f80c5002e0bb4122820f0aea09f41dd83b913ae04ec095819480bf23f41598cfc807710dc2e2803b0972024c06c85c5002202dc02f81b70846120c053403b8b8a00ec06cc01101cd00ee2e280110b8a053c4c4803b130215b41da8423013a241c4c286db0b2e145431b868101b1053e432856d120e1b546838ce310b902260048d25011104964c3895f118213ec0bc408981120154418889501ce04944c980eb08461b043644125824a22520a0ccdb01d5049633f887081cf378c4df8bff130d022602a8088816f25340ec88ae8113349404480b70aee039c48386db0daa1a0411d826b123a08f44a740e7978a373c093841f0846370422b896910860e4c1d440b7816e26244a681f7124902de02f841f08463704053405f86ce13cc2e1805e811302242bb80b7120e1b7436a86af0d16341c2178e9b1a12039c2118995124e22c42da899081cf13cc6508e07099a0484678842f08ae0d5c1c98eaf0a5a14a46568218816f15dc2178e9b1a12115c1c98dcf0846099c46683a91195022604489891302249404e8e9b130902262178e9b1a12115c1c980a708460222053c78f138201444de408989e6338c6bc8693094a230a02fc9611af2256a004c0091102179c044800900be26744e584fb0aee367c36d86d519f619dc64e8a0b0dae27c42158e1b19e60cec22b849903be0fdc18680f110623bdc44a405f81120024281805f016e15042bb82c112b9017e01c89070daa327436e868b09e6140c02f8c59014d02de48386d5193a1b7434584f30a063164674841f014f115c1c985290932241c36a8c9d04e2029c32089f281130024441405b8a2e370c755833b09520eec13c40098bce002200bc2ed04e9002605b80170012039c1b38089075e016c329897680b710940a786d28013002402d83af084a194c4d7895280b7016c4c340f386ce10943ac40e792ae1a344c5408992c6049c212814080b72534093805a801313ec212800908a6225200bc0b701ce227c00b89b312b213cc0a6401782a20ad427d83670aee0a0c0798017018a090c6e78bc5083e108c0908127024a115c1ab83a712da25f41c981dd0112099c456401789f60d9c00b84fb06ce23ac17586551b9e2f1436e86e1083e04840ac86690bde0d5c618830f18560a5466587d5079905464c684fb01bd039e05b80e71372263449889590aee08dc09382c281cf02dc19580b709f60bf406f80e71b9d03ce4bc8017824e0ba400b40e7978a056461540df829a259205bc0b701be37e407380f3131626c445c83af084a140c10f8e130dd61b9c3168ced051a07b41148c1c81e710940798987116a142c60f40f3884a26bc42640e79bf2039c21280f2829f17b43768ce881e703cc4f388d705b61b42079c503193613d4281836704de09ec4628d1f043e1bac345852d0726352a073cdf9084a373c4ef8ce11a3d037e05b80df084a039c497898b13621a841d781510dce380467681210519039e0738db70b2226bc41840e78336261c700812100b5037e05b8425016e037c0d58831146a1b3206fc0df06ce27ac78189e7126e235415d86e90dce305c31b8ced024234ec700854f058e098c0aa8c2281bf002467086a1106102de43483af050a37e405b89b9136622ec2bb84f3120e141410f86dd0daa18b43458d07082a0e4c22b841f0856381c4cc81ed0d0a26da05bc2851bf2)))) (q (q (ReplayFast.packedGroup 6 0x6419f815b00462f640ae8c6507023184010807f013e011c0208057027604fc5d6839118aa097430781031a2a30e475f8280804700c40178bad026e2d6a010c341070a317a00cc01918ca05646018c5b019a1a240464019804a00641f583f10042300c024816b160610d4004803f0a7a04fc07882131da606a2010c02500320fbc62f83f107d60f240318b0302ae2e3c62d868918a2008c0108bad09fe084c665402182ae2e3c631805700420262011cc51038a0a040eb819102fe06fc108829f18ce12346d14021815200c41a1804501aa185c30782bd1031006600c8c610702018c07b81150055006603180f7022a03f40128021004600a401580a9022a3b545d6803100d201bc02b816b012e0e141f18071037e0062038cc5f008a0f8c0fd8c63069a01bc038828318820a042fd80830c4e14840d784bf0671008662d802518c60d34054806301ee04546288ed5175a00c4034806f01fa0a0c0248057053e310414080430bf63454313860f004200ae5c78157011d00865d680570056008403f8c0308ea206461c8255032d00ae04b802b03f605ca031c0250092015c0b58027003e02fc06380cd175a300c0188157171e316c04f8381070a318462f80450856395403180fb053e0a0400485210105018e5d68c6300e201a404b821105023b241948c04804b015c58181170112024c62d8c511d9a39ac1f2806301a2300c01280c705420a7c1098157175a0a045c7803107020e146308c5f01aa183c23a8c3906d2065a04fc0a901330e046304093811231940ac808f980602360b583fa8113316c72a8b6907ca300c0ac8c6480af2c0c086810b020204146318c5117b22eb427f80c71daa0a6414881db07c206e201ec0b5077d00ee69280bd007d00e60248d62806b0ed421180ba800300f402a8000801f12444aa8d7712d1000601e8001001210cc22183c5006a003c6fc8c330076015c044812105e200e40b4408998663054646815501320c1418540579866100444a8de30b0a015c09f84511911015e44a85851bc610041ab8c8d05460a7c22988ab07c6323c62384fb093a12144d4403b811e0ba46448119027e1b6c36a8c150d022f4c0aa89d113ee034c50c4035878a100401a80a1013d00d66fc808d006a344c21384250a0627cc2c2803a806b023427981650126241c36e86db0daa1a2c3398d0719660f1c01a82e9197626844fb8a190f92035c09c8289142100d61b98972801f30cc04f8ec71e263054199815717450006290800f006a107c21a800100ae00dc37385eb010a338436089810cfa2622042c039005b00b42dd405782ca220c02b8a051aee26da02bc0571b9e1b043c3878b13321b242c4840300f7324403d8c3080af27146bc898c800300d421a803d001e37e4288841f00ae000404280b905d2393c41e867d107d02161ea8c87164a2e5c613811902ae1b546048c9d1966021404484ef016d0006288841f012a00041d280e500be0ff405c84531c9d02e6174808e8003107c6438b250232000436a84ef193a32cc04480b7811e05344e889f70806286202bcdf9083e0b9408c86d51a0e3274659808900ad023e4b289731b9e2562044c5cb0b9a125201ac2fb001f00f42198443001e37e41258369078a144405080df0826047c11384410a7a14446868383097606142cf82aa801f110c219803d001e0bfc1e2851101be0a9401a812d1b320e2426c82d91a89003e007851301be0224209824f049a046c13c838d011e30fc0a9400f827e003c17740898a260da41e280d90172037c13f8b950112390405b40df86c60e2c28e40b98a260da405c400f84860364007816681b3045c15184131a1a0d8c1c5400f8a260da4007820b017314f41af84bb1dba2e5205bc209054900d617f800f006a0ccc78940a788660022050c3c505463c4c1998388807b00fc05380bd06d23b842198ddb016e20c401e80a0816f10cc6e083691dc20f142218ddb03e2340c04e8561016e342404f40b785f2082c0b3813b027e07f440783d8814f00fc21983691dc2376c1ab8145014204ec09f807f0722239425382b309361752050cc7b184605745ef409f84be0d5a04ec35f08ed023604681328127037c4e8408d884a109c4f840898a220cf2032c0c51985017e27e84630a6900fe004803f0bca0e8c134405185d6205a01fc03f113e00fc433803f00a2250c49784250da617b43768de1128d014601f805f00ca10941d780511c020484715841680cb10941d785911b8a1a8409188f080bf00fc4404051875e16446e2863912ad00fe01f8869007e01440048011034205942dd86d51a0e0194236805f051d01966e7805f883e0bea028c03f02ca00244d089d1128a2864247858b096a070415d8e0105da367c09d86db01ea19dc0c385ab092612641068a08807f00fc02f806500a22132032c93513121094675405f807e178c5f080f3125900fe004803900be00e42c288ab005a33ec2dd8df50daa327440d803f0112223c689403f883e22a40ba8427074624e401f80648113161401c802d19f622ac77b80eb093221ac70d887a80bf267c4a084fb0b22028467d8df511a6283420f83a3084e27cc01f80e280a313ec2128452807f33cc19d8015877606d400a403b99be0b04373844f12a100b627d88508013002401d802d139e289402a89cf1a4a250c55389f5142e) (ReplayFast.packedGroup 6 0xf2409a8c090186184430c814716be0294039844b190a111c643834d06a6320c02281090062044c32c860d0bee0c4c40c8063065209545c24005889601f460480031912174463f807d1d6e007c71f8447190e32141a68ed5176604240188c091caa0a7c0cc8027188a002c02180ab028e17d40028b5e8007000c21e8018804f31a40e581d503ae07446228c551916009c61e4019800600640178b5f014a10fc642401980322d7c017c1470005006603a8c69190e043c0278c090006044c00c8c8307de01bc5fe8ed5017e2ecc1bd8c85004a015c1b68c8100c2018c2fc402586a6186200cc0750032013c0178c088033013c604807700ea31a4001811303aa075c038806318aa322c00c8025190900be643802f18d2041c039c603199d013e09a80028033320430c82d2800710ac00c807319060e140398c8300f2321c0378c270856016c0278ed5000501e60398c831d9a30246138157070a2e5a039cc2700e63b34604807518d2055c7358b9718fe007c0cc8309001501d6215801880e710ac76a8c870686309c022842b00b6000c00cce5518fd000e5d98c870006186400c806398d207440314019990e2ecc001861918d200c4613810d1a2a17ec31f860f0c5231fc06781fd00ea01e46ac80731cca119c6458019095d01e606d82bf017e0a0c07e4075857a100c00089028007309c0188c690612315408680751a2a34ac307800280eb31a40e581d1188a30f40bf8ecb18fd018e0318c3c80e304440638b250396075c0e88c45191630f407080f880df0d341bd8c8480cf058c644406398d2072c0eb8c450662322a030c045009e0e14641405b8152026c6428381172d016609a8c0880570d0c1a48c8306323202013c17f0056009c6348ccd18fd00ae07081e1164a031c06480cb1d0208241038216804f0ac400f802700563afa02bc25b1ce1006e18c837d08e23b8c0c1837503d100662908008800f216c434800700ae1c3c389889f064613e41b3857d05d616f400c86dd0db61a94334867308de0dc4774805b031201dc1a780a51a65001e42d886900ce108c2d9805700b221a41d7823f031e15f41b3801b014a2f4434f8d071e321a9c33d824900b601dc33086bb0d5217bc20082b70a4201840048ccf0bfe180421480070a960964031400782d60d34278857d08b215442d284890622149411086b30bea001c0f9406384ae06b2030c3af047e063c2be8367003602941a68bd10d3e341c78c86a70cf6016c03b840b0d0e1804045405f885601760098eaa80b321a442d805717a208fc34f8d071e320ebc0c783670afa006c1a680a5199e181c317839c80af119c479890106ce0c0402b823f17a2006c052869f0d4e341c33d8f190492016c03b8e331031015e47980570dba016202bc90109f20c8c1b386a50cd211bc1b78ded03a602941a7805d00f239cc02b405d92020c8c27c86691bda0d9c1b780a508ce0c043a08745037a0e7469c866d0c02016c33a8d07199e3c3a02dc3af0646092408483c280b3371c48d405782ee062a026c5c50bb6003e02b896f009a25ec21183c9001d015e02686b700ae0164490867f12c5016602b804d0ada2ffa02bc04d0d6e247c4b8814110bd01366c0883c809702cc04040499a9e13146584021867610ac009802107ed004e215833b0025011e2268445001100ee10f800a803b007401d4017803a005a020c01d00bd002600e8008807f007401f4001803a000201cc01d00c100ae00e82468053007413b4025810e00760148025003a112c023804902cd00960128029886a0072012c135003a011c024844902890076012801d0e12011c02c804d00960174117800b05720c9200ec01d008e013420f8388803b0074203802b085e00a43f9402b880e10bc3fb401d804a101c023804d003a126401587ef0f421f0c6e7877c805737843738ced007200ac3ba8ce10f2d00ae37486770db200aa01cc7850f8e1b4c3d1402b883e10ac3d58ce10eed00a620f842b0f961ee46bc878c804b10dc203402382520d140ae8155180d004e2ce851719e6386c11c81df06c61044009830d00ea35541c380b109ba39f2009c0131c360d8c67981df0b3a145c11c84111c320c3403a838707120c6c26e8095038639ec2ac84808027386c67981df0b3a145c11c8e3d00260eec208839a8043386c67981df007203c4186805a803313ec1f4400d96d206a2005c00d17b2002c60e844b088e04d40a381430292318c6018b5b175a3154051810918b600643078605199d006640c823104c231445b08c38801b003409a8c0308720cda006cc1d001705ac00c833f027605ac00c815b17b205746328381008e002c29e80a680172eb400c8bd900ae0574632816b02b60cfc04f802307023184010804100163454307800d01822f1c012813f00c5002e00c8bd9175a03040148b5b004a05ac0ad815d18ca0cfc1c08c610042027c62d8057027e01bc63380711df6183c015836d18ba01fc0378c6718aa07145ad8c3904c2071c0058c4108ce0a4c10881bb1d2501c60378c67175a03045ad807101b6183c015836d00fe317461c835d065e119c005407f86da399462e406f83a607340378c3880e331545d682611872018c63381cd00df3104034c2930629018e62a8bad04c230e412a8edf033e3012015c665073100a600c816b027a0cfa012cc5102d6)) (q (ReplayFast.packedGroup 6 0x6a005c027001620fc026887e80170024176804e801300bc0118017005e014443f856d0012011c1d1800b1c0200e4013888310be2154435803f08020114283801310f5002e00b887f0ada00bc44182e50cde200440d86e70bd600b2004c01710fe00bc44185850ada014412282e500160e8c004803b02e219bc01e88010766206c09780330dd208b4113867705620b2429e400b805e005c441887f0ada0b9443e800b0cde1af40134017805e0bac0128043104222742b680170abe00dc0148877085601742d08893009600ec44c833508b900ee00480391c0100de01280430841005e01282eb00862084017889d0ada00a443b801710b500a60128043113a15b45ff885a804b00942c785850b1a164443988910042009a012c025024210946804025805e0b94024824b05c2171401d802f05ca19bc2e280c5005200941ff803719c22132024c5c5005e38042e2803a8087008c017403d8746016201dc2eb102e20842078812805f00ec174884b007a211c2f1802e80770ba441c82e9107e0ba401d88450c6a20f42118dcf007900ee407803d00760e4c172801f00562d2c21780050ac2014a01dc2e9107213cc1748043082a1ae42f58d9f0079006600a801f0031008e01d800d8b0616642cb859b001a007c00a82f5009200fc20080bd00462254418800111ae28b450980ed034e0aec136823c804700542cd8599003e1764024803f1bb60bd42cb800900020b1c471802304a602bc40e8d9900d60272024c049074604d40b88049002a0bd400f856100ae01661f3822b0295012609a80150b36166471f82f50bb2175c00f800d0ac216dc024800b084630540b08ba3044a137c02bc14905c101265f78423001500261768008801b16644398599003e003417a8d7f083e1584716812109560b9443a886b0ada0a5c427400d8ac2160c2cc85970b36007c00a85d910ea20a443787ff001a069c1d1800102d6012440a82ed00a711fc22383ec802b007c08e400d808e0032009c015002500ee00f8d34805f0ba441f4027906a009c41b802f10622094056882a805f009c41b8835005e014c01d84c30a0e20bc1d185bb0daa327400a86d71051005602f8cf3067610ac00a405380ae20d201dc027106e20d441588330ada16144128d7b0daa327421285c6805f009c41b8835074600bc4148013106620bc2b68cfb09f62092017c027106e20ac41a867d1065009e4158027104620d4174883301d20bca013c01f106a00bc013803b009e0bac40680390011009e017850f003e20d401d8251009e0bac4068009048a0ecc1d1816f02e2052c02081e5004d013e00f8002807720ac0278829084620d417282ed101a15e429f8824805f013c00f8831005e33c401d404f803e360402c402f824220ac00f88351052014c2f686df009e00bc14e4059803e18d401d40578aee209a027c521009e00ee418803b0ff10036114800c809f1484023400b845209cc005403b845200ea00ec425003901360ff885e8097227415d8836808b0aec256400d801a002a021c04d0ff500f643382e9107500d609382e9084600d436a8e830992131c325403985da04bc122847e80632254431884503fe20c2003c2e7000e220a009c42b004233cc19d80130dca0e241fb81b3007d009e10e81eb00c900260138009048a0e8c1f382e10a7a110406285b9027607f476e81f9042a3432004c009048a00c4062802702760b8423e83c50c6a00a416f40278746009a004c2450436002417081f5007a054a004c245043607f401883a3018a00246648f0916fa089c0c0806d1d3e0b340d28029054a009a004c24503fa2da40578009028900ce097823503c607f2018c1e704c900be17286be8057007c02a40278012115a012c025084a109c43540259106108c43b401f8bca011a004c42f004a007c21c8433001210dc20f89b9143627bc36986910cee28e42158033140e080451480910419009621c84370049007e21c8437003e00962158000803f007c42f8439086610dc20f842b13ea163c2e586e90cee285c01286d91792126442940258b1e285c2e5802708061ba409f8c310d0230440aa80d2803f10e421b842b0002007c2c2858f1405007e2158439086e000400f80250d9a270a012c01f083e0ed46df8d3a803f10ac21c8437086600240008521086a107c427884d076a1dfc3c189b5099e15c420186c700f5007671183ff0bda213469d84fb0a8615246fa401b85de0e94001401980aa0be2006c36110e1001602a801c8007000c5f1800d004a309c02d8004801b007c643801b19060d0c0068bb3005e000c5f180ff00620094613815518120f5463f80af001600641568283007d009602c84390006019c5f1401b805e003400f8025003e321c0018be3001a2ecc06080ff164a184406e834d06920d441a1802b0c1232146408c8b190611c4309837d01de0a0c00d8c45050e31fc634804b00720f52017c00317c6007c64383d319060f440178c2700062f8c1c28b9702c20162017c16b003e321c0018be307a6320c1e8838507a9009e00f8c8700062f8c1e98c83001a009200fc447184e000c5f1815d0866322200cc1c903aa073c6228c6900d230f2006c143184e000c5f1813b02aa3022002c15d1911000e0028c2700063224319815918fe3024057800c800b050c5d98447190e112c642834d000a) (q (ReplayFast.packedGroup 3 0x3784517858f0445000e0018005004600044244003800a000c141800110ce009c0ff889a800f000442c40058002227a001c01f00061adc013400380460062000c0090002000c441885f0aee001436a8c9d19ea1b5c43d886b0042004c01383a3135621f2002c0850007000400e8869002215dc004889d1c22000c36d86d50cee08ec42582ed1042001c0e082bd004e2f2443b8021112611742c38899093e15ca000c0010046007c0048055006200140a480028003005400f800b0a1e18d418e8d3500aa0e8c0008583001a009c17c817102de005c020800f05ce15d416b40179072213c01a8856801700ac005801f0046) (ReplayFast.packedGroup 1 0x88810002000c2128009000a1b9c67686d3000d001600186a1000900260008866800b000c68c85cb1c26))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19823 : (runProg 6 (evenMask 217) (s19823,get4 s19823 0) p19823).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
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
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z295 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z334 := (m.sepC 7 (by decide))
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
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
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
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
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
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z614 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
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
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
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
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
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
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2483 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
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
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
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
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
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
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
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
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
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
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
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
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3903 := (m.poolC true [21] [1, 2] 1 0 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [2] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4357 := (m.poolC true [26, 59] [1] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4381 := (m.poolC true [28, 41] [1] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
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
  have Z4553 := (m.poolC true [41, 42] [1] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4591 := (m.poolC true [42, 44] [2] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [22, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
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
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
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
  have Z5985 := (m.poolC false [5, 27] [48] 0 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6249 := (m.poolC false [12, 27] [48] 0 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6305 := (m.poolC false [15, 27] [48] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6531 := (m.poolC false [27, 63] [60] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h22 h31 h32 h64 h78 h86 h96 h103 h106 h110 h112 h124
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u39 := (R u103 Z1977 103)
  have u46 := (R u110 Z2348 110)
  have u109 := (R u112 (R u110 (R u78 Z2378 78) 110) 112)
  have u102 := (R u112 (R u110 (R u78 Z2389 78) 110) 112)
  have u126 := (R u112 (R u110 (R u78 Z2390 78) 110) 112)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s19823 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R (R Z5065 u22 22) u86 86) u109 109),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z1153 u31 31),Z5813,(R Z1153 u31 31),(R Z1153 u31 31)⟩,⟨Z2242,Z7340,Z2242,Z2242⟩,Z3373⟩,⟨⟨(R u65 Z213 65),(R (R (R (R Z5170 u22 22) u86 86) u109 109) u126 126),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1340,Z6122,Z1340,Z1340⟩,⟨Z2611,(R Z7747 u64 64),Z2611,Z2611⟩,Z3719⟩,⟨⟨(R u4 Z551 4),(R Z5381 u106 106),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R (R Z1604 u79 79) u96 96),(R Z6490 u64 64),(R (R Z1604 u79 79) u96 96),(R (R Z1604 u79 79) u96 96)⟩,(R u53 Z2807 53),(R (R (R Z4158 u22 22) u86 86) u109 109)⟩,⟨⟨(R u65 Z843 65),(R (R Z5663 u102 102) u106 106),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u103 Z2012 103),Z6943,(R u103 Z2012 103),(R u103 Z2012 103)⟩,(R u121 Z2981 121),(R (R Z4506 u102 102) u126 126)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z5087 u22 22) u86 86),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u32 Z1200 32),(R Z5858 u126 126),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2413,Z7441,Z2413,Z2413⟩,Z3495⟩,⟨⟨(R u4 Z345 4),Z5194,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1386,(R Z6230 u64 64),Z1386,Z1386⟩,Z2671,Z3776⟩,⟨⟨Z599,(R Z5429 u126 126),Z599,Z599⟩,⟨Z1712,Z6562,Z1712,Z1712⟩,Z2859,(R Z4222 u109 109)⟩,⟨⟨Z917,(R (R Z5686 u102 102) u109 109),Z917,Z917⟩,⟨(R u103 Z2062 103),(R Z7030 u64 64),(R u103 Z2062 103),(R u103 Z2062 103)⟩,(R u121 Z3041 121),(R (R Z4580 u106 106) u124 124)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R (R Z5109 u22 22) u86 86),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1256,Z5966,Z1256,Z1256⟩,⟨(R u112 Z2490 112),(R Z7577 u64 64),(R u112 Z2490 112),(R u112 Z2490 112)⟩,Z3589⟩,⟨⟨(R u1 Z389 1),(R Z5273 u106 106),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1422,Z6306,Z1422,Z1422⟩,(R Z2718 u124 124),Z3833⟩,⟨⟨(R u78 Z690 78),(R (R Z5485 u109 109) u124 124),(R u78 Z690 78),(R u78 Z690 78)⟩,⟨(R u4 Z1825 4),Z6646,(R u4 Z1825 4),(R u4 Z1825 4)⟩,(R u57 Z2914 57),Z4309⟩,⟨⟨Z968,(R (R Z5758 u106 106) u124 124),Z968,Z968⟩,⟨Z2151,Z7186,Z2151,Z2151⟩,(R (R Z3182 u46 46) u64 64),(R (R Z4638 u109 109) u124 124)⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R (R Z5151 u22 22) u86 86) u106 106),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1305,Z6034,Z1305,Z1305⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z7677 u64 64),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3641⟩,⟨⟨(R Z466 u14 14),(R Z5319 u109 109),(R Z466 u14 14),(R Z466 u14 14)⟩,⟨Z1498,(R Z6398 u64 64),Z1498,Z1498⟩,(R u117 Z2742 117),Z3879⟩,⟨⟨(R u15 Z716 15),(R (R Z5548 u106 106) u124 124),(R u15 Z716 15),(R u15 Z716 15)⟩,⟨(R u68 Z1863 68),(R Z6900 u64 64),(R u68 Z1863 68),(R u68 Z1863 68)⟩,(R u121 Z2938 121),Z4368⟩,⟨⟨(R u68 Z1008 68),(R (R Z5781 u106 106) u126 126),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z2219,Z7254,Z2219,Z2219⟩,Z3261,Z4705⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R (R Z5071 u22 22) u86 86) u126 126),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1161,(R Z5827 u109 109),Z1161,Z1161⟩,⟨(R Z2264 u48 48),(R Z7361 u64 64),(R Z2264 u48 48),(R Z2264 u48 48)⟩,Z3412⟩,⟨⟨Z225,(R (R (R Z5180 u22 22) u86 86) u124 124),Z225,Z225⟩,⟨Z1355,Z6150,Z1355,Z1355⟩,⟨Z2635,(R Z7767 u64 64),Z2635,Z2635⟩,Z3729⟩,⟨⟨(R u4 Z561 4),Z5403,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u32 Z1623 32),Z6502,(R u32 Z1623 32),(R u32 Z1623 32)⟩,(R u53 Z2819 53),(R (R Z4176 u22 22) u86 86)⟩,⟨⟨Z879,(R (R (R Z5669 u102 102) u106 106) u124 124),Z879,Z879⟩,⟨(R u103 Z2025 103),Z6971,(R u103 Z2025 103),(R u103 Z2025 103)⟩,(R u57 Z3002 57),(R Z4510 u102 102)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z5093 u22 22) u86 86),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R Z1230 u86 86) u96 96),(R Z5862 u126 126),(R (R Z1230 u86 86) u96 96),(R (R Z1230 u86 86) u96 96)⟩,⟨(R (R Z2422 u39 39) u48 48),(R Z7458 u31 31),(R (R Z2422 u39 39) u48 48),(R (R Z2422 u39 39) u48 48)⟩,Z3517⟩,⟨⟨(R u4 Z352 4),(R Z5214 u109 109),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1390,Z6250,Z1390,Z1390⟩,Z2683,Z3783⟩,⟨⟨(R u78 Z631 78),(R (R Z5446 u102 102) u109 109),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R (R Z1760 u102 102) u106 106),(R Z6578 u31 31),(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,(R Z2880 u64 64),(R Z4246 u126 126)⟩,⟨⟨Z938,(R Z5698 u102 102),Z938,Z938⟩,⟨(R u112 Z2076 112),Z7092,(R u112 Z2076 112),(R u112 Z2076 112)⟩,(R Z3073 u64 64),(R Z4591 u109 109)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R (R Z5113 u22 22) u86 86) u126 126),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u121 Z1271 121),Z5982,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u112 (R u110 Z2494 110) 112),(R Z7632 u64 64),(R u112 (R u110 Z2494 110) 112),(R u112 (R u110 Z2494 110) 112)⟩,Z3595⟩,⟨⟨(R u65 Z418 65),(R Z5277 u109 109),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1443 u96 96) u124 124),Z6330,(R (R Z1443 u96 96) u124 124),(R (R Z1443 u96 96) u124 124)⟩,(R u53 Z2725 53),Z3859⟩,⟨⟨(R u110 (R u78 Z694 78) 110),(R Z5507 u124 124),(R u110 (R u78 Z694 78) 110),(R u110 (R u78 Z694 78) 110)⟩,⟨(R u4 Z1833 4),(R Z6670 u64 64),(R u4 Z1833 4),(R u4 Z1833 4)⟩,(R u57 Z2921 57),Z4314⟩,⟨⟨(R u4 Z976 4),(R (R Z5763 u106 106) u109 109),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z2189,Z7192,Z2189,Z2189⟩,(R (R Z3233 u31 31) u64 64),(R Z4647 u109 109)⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R (R Z5156 u22 22) u86 86) u106 106),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1325,Z6058,Z1325,Z1325⟩,⟨Z2576,(R Z7696 u64 64),Z2576,Z2576⟩,Z3675⟩,⟨⟨Z493,Z5335,Z493,Z493⟩,⟨(R u32 Z1504 32),Z6418,(R u32 Z1504 32),(R u32 Z1504 32)⟩,(R u117 Z2748 117),Z3883⟩,⟨⟨(R (R u15 Z731 15) u31 31),(R Z5556 u124 124),(R (R u15 Z731 15) u31 31),(R (R u15 Z731 15) u31 31)⟩,⟨(R u117 (R u103 Z1909 103) 117),Z6906,(R u117 (R u103 Z1909 103) 117),(R u117 (R u103 Z1909 103) 117)⟩,(R u121 Z2945 121),Z4386⟩,⟨⟨(R u68 Z1015 68),(R Z5785 u106 106),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z2224,Z7280,Z2224,Z2224⟩,Z3317,(R Z4714 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z5076 u22 22) u86 86) u102 102),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1172,(R Z5831 u109 109),Z1172,Z1172⟩,⟨(R u112 Z2275 112),(R Z7391 u64 64),(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3420⟩,⟨⟨Z281,(R (R (R Z5184 u22 22) u86 86) u124 124),Z281,Z281⟩,⟨Z1370,Z6174,Z1370,Z1370⟩,⟨Z2659,(R Z7836 u64 64),Z2659,Z2659⟩,Z3737⟩,⟨⟨(R u68 Z574 68),Z5408,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R (R u32 (R Z1631 u31 31) 32) u64 64),(R Z6529 u64 64),(R (R u32 (R Z1631 u31 31) 32) u64 64),(R (R u32 (R Z1631 u31 31) 32) u64 64)⟩,(R u117 (R u103 Z2835 103) 117),(R (R Z4186 u22 22) u86 86)⟩,⟨⟨(R Z889 u22 22),(R Z5675 u102 102),(R Z889 u22 22),(R Z889 u22 22)⟩,⟨(R u103 Z2029 103),Z6989,(R u103 Z2029 103),(R u103 Z2029 103)⟩,(R u57 Z3012 57),(R Z4554 u106 106)⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R Z5098 u22 22) u86 86),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1235,(R Z5868 u126 126),Z1235,Z1235⟩,⟨(R u103 Z2444 103),(R Z7482 u64 64),(R u103 Z2444 103),(R u103 Z2444 103)⟩,Z3566⟩,⟨⟨(R u68 Z366 68),(R Z5249 u102 102),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1394,Z6274,Z1394,Z1394⟩,Z2693,Z3799⟩,⟨⟨(R u78 Z680 78),(R Z5453 u102 102),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1765,Z6602,Z1765,Z1765⟩,Z2904,Z4258⟩,⟨⟨Z952,(R (R Z5703 u102 102) u126 126),Z952,Z952⟩,⟨(R u57 Z2091 57),(R Z7127 u64 64),(R u57 Z2091 57),(R u57 Z2091 57)⟩,(R u57 (R u53 Z3116 53) 57),Z4600⟩⟩,⟨⟨⟨(R u4 Z147 4),(R (R (R (R Z5130 u22 22) u86 86) u102 102) u109 109),(R u4 Z147 4),(R u4 Z147 4)⟩,⟨(R u121 Z1279 121),Z5998,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u112 Z2498 112),(R Z7642 u64 64),(R u112 Z2498 112),(R u112 Z2498 112)⟩,Z3615⟩,⟨⟨(R u65 Z428 65),(R Z5287 u109 109),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1469 u31 31),(R Z6348 u64 64),(R Z1469 u31 31),(R Z1469 u31 31)⟩,(R u53 Z2731 53),Z3866⟩,⟨⟨(R u110 (R u78 Z698 78) 110),(R (R Z5524 u102 102) u109 109),(R u110 (R u78 Z698 78) 110),(R u110 (R u78 Z698 78) 110)⟩,⟨(R u4 Z1838 4),Z6702,(R u4 Z1838 4),(R u4 Z1838 4)⟩,(R u57 Z2929 57),(R Z4338 u109 109)⟩,⟨⟨(R u4 Z984 4),(R (R Z5767 u106 106) u109 109),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z2196,Z7227,Z2196,Z2196⟩,Z3244,Z4680⟩⟩,⟨⟨⟨(R u68 Z172 68),(R (R Z5161 u22 22) u86 86),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1329,Z6078,Z1329,Z1329⟩,⟨Z2598,(R Z7717 u64 64),Z2598,Z2598⟩,Z3692⟩,⟨⟨Z529,(R (R Z5361 u102 102) u126 126),Z529,Z529⟩,⟨Z1590,(R Z6446 u64 64),Z1590,Z1590⟩,(R u53 Z2754 53),(R (R Z4122 u22 22) u86 86)⟩,⟨⟨(R u112 (R u78 Z799 78) 112),(R (R Z5564 u109 109) u126 126),(R u112 (R u78 Z799 78) 112),(R u112 (R u78 Z799 78) 112)⟩,⟨(R Z1949 u46 46),Z6917,(R Z1949 u46 46),(R Z1949 u46 46)⟩,(R u57 Z2949 57),Z4420⟩,⟨⟨(R u53 Z1039 53),(R Z5792 u109 109),(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨Z2234,Z7295,Z2234,Z2234⟩,Z3341,(R Z4726 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5083 u22 22) u86 86),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1182,(R (R Z5836 u109 109) u124 124),Z1182,Z1182⟩,⟨(R Z2319 u46 46),(R Z7425 u31 31),(R Z2319 u46 46),(R Z2319 u46 46)⟩,Z3460⟩,⟨⟨Z334,(R (R Z5189 u22 22) u86 86),Z334,Z334⟩,⟨Z1377,Z6206,Z1377,Z1377⟩,Z2666,Z3753⟩,⟨⟨(R u68 Z586 68),(R Z5416 u124 124),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u65 Z1689 65),Z6538,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u117 Z2845 117),Z4194⟩,⟨⟨(R Z913 u86 86),(R Z5679 u102 102),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨(R (R Z2052 u39 39) u48 48),(R Z7006 u31 31),(R (R Z2052 u39 39) u48 48),(R (R Z2052 u39 39) u48 48)⟩,(R u121 Z3037 121),(R Z4567 u106 106)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R (R Z5103 u22 22) u86 86) u102 102),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u57 Z1250 57),(R (R Z5872 u124 124) u126 126),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u112 (R u110 Z2484 110) 112),(R Z7511 u64 64),(R u112 (R u110 Z2484 110) 112),(R u112 (R u110 Z2484 110) 112)⟩,Z3577⟩,⟨⟨(R u68 Z377 68),(R (R Z5256 u102 102) u126 126),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u32 Z1400 32),(R Z6292 u64 64),(R u32 Z1400 32),(R u32 Z1400 32)⟩,(R Z2714 u124 124),Z3827⟩,⟨⟨(R u78 Z684 78),(R Z5473 u109 109),(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z1799,Z6622,Z1799,Z1799⟩,Z2908,Z4294⟩,⟨⟨Z961,(R (R Z5707 u102 102) u126 126),Z961,Z961⟩,⟨(R u121 Z2123 121),Z7177,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u121 (R u117 Z3149 117) 121),Z4620⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R (R (R Z5136 u22 22) u86 86) u102 102) u126 126),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1296,Z6018,Z1296,Z1296⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z7657 u31 31),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3620⟩,⟨⟨Z440,(R (R Z5310 u124 124) u126 126),Z440,Z440⟩,⟨Z1476,Z6362,Z1476,Z1476⟩,(R u117 Z2737 117),Z3875⟩,⟨⟨(R u15 Z709 15),(R Z5531 u102 102),(R u15 Z709 15),(R u15 Z709 15)⟩,⟨(R u68 Z1854 68),Z6818,(R u68 Z1854 68),(R u68 Z1854 68)⟩,(R u121 Z2933 121),(R Z4357 u124 124)⟩,⟨⟨(R u68 Z999 68),(R (R Z5777 u106 106) u126 126),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z2212,(R Z7237 u64 64),Z2212,Z2212⟩,Z3256,Z4690⟩⟩,⟨⟨⟨(R u1 Z181 1),(R (R (R Z5166 u22 22) u86 86) u109 109),(R u1 Z181 1),(R u1 Z181 1)⟩,⟨Z1336,(R Z6100 u64 64),Z1336,Z1336⟩,⟨Z2606,(R Z7726 u64 64),Z2606,Z2606⟩,Z3712⟩,⟨⟨Z543,(R Z5377 u106 106),Z543,Z543⟩,⟨(R (R Z1600 u79 79) u96 96),Z6470,(R (R Z1600 u79 79) u96 96),(R (R Z1600 u79 79) u96 96)⟩,(R u53 Z2759 53),(R (R Z4134 u22 22) u86 86)⟩,⟨⟨(R u1 Z819 1),Z5583,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u103 Z2007 103),Z6934,(R u103 Z2007 103),(R u103 Z2007 103)⟩,(R u57 Z2953 57),(R Z4490 u102 102)⟩,⟨⟨(R u117 Z1069 117),Z5802,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2238,(R Z7306 u64 64),Z2238,Z2238⟩,Z3355,(R (R Z5058 u22 22) u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z5067 u22 22) u86 86),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z1154 u31 31),(R (R Z5814 u124 124) u126 126),(R Z1154 u31 31),(R Z1154 u31 31)⟩,⟨Z2245,(R Z7342 u64 64),Z2245,Z2245⟩,Z3375⟩,⟨⟨(R u65 Z214 65),(R (R (R Z5171 u22 22) u86 86) u109 109),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1341,Z6126,Z1341,Z1341⟩,⟨Z2613,(R Z7753 u64 64),Z2613,Z2613⟩,Z3722⟩,⟨⟨(R u4 Z554 4),(R Z5388 u126 126),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u32 Z1617 32),(R Z6492 u64 64),(R u32 Z1617 32),(R u32 Z1617 32)⟩,(R u53 Z2808 53),(R (R Z4166 u22 22) u86 86)⟩,⟨⟨(R u65 Z849 65),(R (R (R Z5664 u102 102) u106 106) u109 109),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u103 Z2018 103),(R Z6945 u64 64),(R u103 Z2018 103),(R u103 Z2018 103)⟩,Z2999,(R (R Z4507 u102 102) u126 126)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z5088 u22 22) u86 86),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u32 Z1202 32),Z5859,(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨(R u15 Z2414 15),(R Z7443 u64 64),(R u15 Z2414 15),(R u15 Z2414 15)⟩,Z3498⟩,⟨⟨(R u4 Z346 4),(R Z5198 u106 106),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1387,Z6234,Z1387,Z1387⟩,Z2677,Z3778⟩,⟨⟨(R u15 Z612 15),Z5430,(R u15 Z612 15),(R u15 Z612 15)⟩,⟨Z1729,(R Z6566 u64 64),Z1729,Z1729⟩,Z2865,Z4230⟩,⟨⟨Z922,(R Z5693 u102 102),Z922,Z922⟩,⟨(R u112 (R u103 Z2064 103) 112),(R Z7035 u64 64),(R u112 (R u103 Z2064 103) 112),(R u112 (R u103 Z2064 103) 112)⟩,Z3060,(R (R Z4584 u106 106) u126 126)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R (R Z5110 u22 22) u86 86),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u121 Z1265 121),Z5970,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u112 (R u110 Z2491 110) 112),(R Z7587 u64 64),(R u112 (R u110 Z2491 110) 112),(R u112 (R u110 Z2491 110) 112)⟩,Z3591⟩,⟨⟨(R u1 Z392 1),(R (R Z5274 u106 106) u124 124),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1423,Z6310,Z1423,Z1423⟩,(R u53 Z2721 53),Z3837⟩,⟨⟨(R u110 (R u78 Z691 78) 110),(R (R Z5486 u109 109) u126 126),(R u110 (R u78 Z691 78) 110),(R u110 (R u78 Z691 78) 110)⟩,⟨(R u4 Z1827 4),Z6654,(R u4 Z1827 4),(R u4 Z1827 4)⟩,(R u57 Z2917 57),Z4310⟩,⟨⟨Z969,(R (R Z5759 u106 106) u126 126),Z969,Z969⟩,⟨(R Z2157 u46 46),(R Z7187 u64 64),(R Z2157 u46 46),(R Z2157 u46 46)⟩,(R Z3183 u46 46),(R (R Z4640 u109 109) u124 124)⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R (R Z5153 u22 22) u86 86) u106 106),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1310,Z6046,Z1310,Z1310⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z7681 u64 64),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3644⟩,⟨⟨(R u78 Z472 78),(R Z5325 u126 126),(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1499,Z6406,Z1499,Z1499⟩,(R u117 Z2744 117),Z3880⟩,⟨⟨(R u15 Z718 15),(R (R Z5549 u106 106) u126 126),(R u15 Z718 15),(R u15 Z718 15)⟩,⟨(R u68 Z1864 68),Z6901,(R u68 Z1864 68),(R u68 Z1864 68)⟩,(R u121 Z2939 121),(R Z4374 u102 102)⟩,⟨⟨(R u68 Z1010 68),(R Z5782 u106 106),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z2221,(R Z7256 u64 64),Z2221,Z2221⟩,Z3263,Z4706⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z5072 u22 22) u86 86),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1163,(R Z5828 u109 109),Z1163,Z1163⟩,⟨(R Z2267 u48 48),(R Z7367 u31 31),(R Z2267 u48 48),(R Z2267 u48 48)⟩,Z3413⟩,⟨⟨(R (R Z249 u14 14) u22 22),(R (R (R Z5181 u22 22) u86 86) u126 126),(R (R Z249 u14 14) u22 22),(R (R Z249 u14 14) u22 22)⟩,⟨(R Z1363 u31 31),Z6158,(R Z1363 u31 31),(R Z1363 u31 31)⟩,⟨Z2637,(R Z7768 u64 64),Z2637,Z2637⟩,Z3732⟩,⟨⟨(R u4 Z563 4),Z5404,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R (R u32 (R Z1628 u31 31) 32) u64 64),Z6510,(R (R u32 (R Z1628 u31 31) 32) u64 64),(R (R u32 (R Z1628 u31 31) 32) u64 64)⟩,(R u53 Z2821 53),(R (R (R Z4178 u22 22) u86 86) u124 124)⟩,⟨⟨(R Z885 u22 22),(R (R (R Z5670 u102 102) u106 106) u126 126),(R Z885 u22 22),(R Z885 u22 22)⟩,⟨(R u103 Z2026 103),Z6972,(R u103 Z2026 103),(R u103 Z2026 103)⟩,(R u57 Z3003 57),(R Z4511 u102 102)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z5094 u22 22) u86 86) u109 109),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R Z1232 u86 86) u96 96),(R Z5863 u124 124),(R (R Z1232 u86 86) u96 96),(R (R Z1232 u86 86) u96 96)⟩,⟨(R u112 (R u103 Z2432 103) 112),(R (R Z7460 u31 31) u64 64),(R u112 (R u103 Z2432 103) 112),(R u112 (R u103 Z2432 103) 112)⟩,Z3538⟩,⟨⟨(R u4 Z353 4),(R Z5219 u124 124),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1391,Z6254,Z1391,Z1391⟩,Z2684,Z3784⟩,⟨⟨(R u78 Z633 78),(R Z5450 u102 102),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R Z1762 u106 106),(R Z6590 u31 31),(R Z1762 u106 106),(R Z1762 u106 106)⟩,(R Z2881 u64 64),Z4250⟩,⟨⟨Z940,(R (R Z5699 u102 102) u124 124),Z940,Z940⟩,⟨Z2083,Z7107,Z2083,Z2083⟩,(R Z3074 u64 64),(R Z4592 u109 109)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R Z5114 u22 22) u86 86),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u121 Z1274 121),Z5985,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u112 (R u110 Z2495 110) 112),(R Z7634 u31 31),(R u112 (R u110 Z2495 110) 112),(R u112 (R u110 Z2495 110) 112)⟩,Z3596⟩,⟨⟨(R u65 Z422 65),Z5280,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1444 u124 124),Z6338,(R Z1444 u124 124),(R Z1444 u124 124)⟩,(R u53 Z2726 53),Z3860⟩,⟨⟨(R u78 Z695 78),(R Z5508 u126 126),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R u4 Z1834 4),Z6678,(R u4 Z1834 4),(R u4 Z1834 4)⟩,(R u57 Z2922 57),(R Z4322 u102 102)⟩,⟨⟨(R u4 Z978 4),(R (R Z5764 u106 106) u109 109),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z2190,(R Z7193 u31 31),Z2190,Z2190⟩,(R (R Z3234 u31 31) u64 64),(R Z4648 u109 109)⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R (R Z5157 u22 22) u86 86) u109 109),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1326,Z6062,Z1326,Z1326⟩,⟨Z2581,(R Z7702 u31 31),Z2581,Z2581⟩,Z3677⟩,⟨⟨(R u15 Z505 15),Z5339,(R u15 Z505 15),(R u15 Z505 15)⟩,⟨(R u32 Z1513 32),Z6422,(R u32 Z1513 32),(R u32 Z1513 32)⟩,(R u117 Z2751 117),Z3884⟩,⟨⟨Z758,(R Z5557 u126 126),Z758,Z758⟩,⟨(R u117 (R u103 Z1913 103) 117),Z6907,(R u117 (R u103 Z1913 103) 117),(R u117 (R u103 Z1913 103) 117)⟩,Z2946,(R Z4390 u109 109)⟩,⟨⟨(R u68 Z1016 68),(R (R (R Z5786 u106 106) u124 124) u126 126),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z2228,(R Z7286 u64 64),Z2228,Z2228⟩,Z3331,Z4720⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z5078 u22 22) u86 86) u106 106),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1177,(R (R Z5833 u109 109) u126 126),Z1177,Z1177⟩,⟨(R (R Z2292 u106 106) u124 124),Z7395,(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,Z3422⟩,⟨⟨(R u15 Z295 15),(R (R Z5186 u22 22) u86 86),(R u15 Z295 15),(R u15 Z295 15)⟩,⟨Z1372,Z6186,Z1372,Z1372⟩,⟨Z2660,(R Z7847 u64 64),Z2660,Z2660⟩,Z3738⟩,⟨⟨(R u68 Z577 68),(R Z5409 u124 124),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1659,(R Z6530 u64 64),Z1659,Z1659⟩,(R u117 Z2836 117),(R (R Z4187 u22 22) u86 86)⟩,⟨⟨(R Z890 u22 22),(R Z5676 u102 102),(R Z890 u22 22),(R Z890 u22 22)⟩,⟨Z2030,(R Z6991 u64 64),Z2030,Z2030⟩,(R u57 Z3014 57),(R Z4556 u106 106)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R (R Z5099 u22 22) u86 86) u124 124),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u57 Z1239 57),(R (R Z5869 u124 124) u126 126),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u112 (R u110 Z2481 110) 112),(R Z7487 u64 64),(R u112 (R u110 Z2481 110) 112),(R u112 (R u110 Z2481 110) 112)⟩,Z3572⟩,⟨⟨(R u68 Z367 68),(R (R Z5250 u102 102) u109 109),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u32 Z1395 32),Z6282,(R u32 Z1395 32),(R u32 Z1395 32)⟩,Z2704,Z3801⟩,⟨⟨(R u78 Z681 78),(R (R Z5465 u106 106) u109 109),(R u78 Z681 78),(R u78 Z681 78)⟩,⟨(R Z1787 u39 39),Z6606,(R Z1787 u39 39),(R Z1787 u39 39)⟩,Z2905,(R Z4266 u102 102)⟩,⟨⟨Z954,(R Z5704 u102 102),Z954,Z954⟩,⟨(R u57 Z2093 57),(R Z7136 u64 64),(R u57 Z2093 57),(R u57 Z2093 57)⟩,(R u57 (R u53 Z3122 53) 57),Z4608⟩⟩,⟨⟨⟨(R u4 Z153 4),(R (R (R Z5133 u22 22) u86 86) u102 102),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u121 Z1280 121),Z6002,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u112 Z2499 112),Z7649,(R u112 Z2499 112),(R u112 Z2499 112)⟩,Z3616⟩,⟨⟨(R u65 Z430 65),(R (R Z5289 u109 109) u124 124),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1470 u31 31),Z6350,(R Z1470 u31 31),(R Z1470 u31 31)⟩,(R u53 Z2732 53),Z3868⟩,⟨⟨(R u78 Z699 78),(R Z5528 u102 102),(R u78 Z699 78),(R u78 Z699 78)⟩,⟨(R u68 Z1848 68),(R Z6708 u64 64),(R u68 Z1848 68),(R u68 Z1848 68)⟩,(R u121 Z2930 121),(R Z4339 u109 109)⟩,⟨⟨(R u4 Z986 4),(R Z5774 u106 106),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z2198,Z7228,Z2198,Z2198⟩,Z3246,(R Z4682 u124 124)⟩⟩,⟨⟨⟨(R u68 Z173 68),(R (R (R Z5162 u22 22) u86 86) u124 124),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1330,Z6082,Z1330,Z1330⟩,⟨Z2600,Z7720,Z2600,Z2600⟩,Z3696⟩,⟨⟨Z535,(R Z5362 u102 102),Z535,Z535⟩,⟨Z1592,Z6450,Z1592,Z1592⟩,(R u53 Z2755 53),(R (R Z4124 u22 22) u86 86)⟩,⟨⟨Z811,(R Z5565 u109 109),Z811,Z811⟩,⟨(R Z1950 u46 46),Z6920,(R Z1950 u46 46),(R Z1950 u46 46)⟩,(R u57 Z2950 57),(R (R Z4474 u102 102) u106 106)⟩,⟨⟨(R Z1044 u22 22),(R (R Z5793 u109 109) u124 124),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z2235,Z7296,Z2235,Z2235⟩,Z3351,(R Z4728 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5084 u22 22) u86 86),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u32 Z1187 32),(R (R Z5837 u109 109) u126 126),(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨(R Z2320 u46 46),Z7431,(R Z2320 u46 46),(R Z2320 u46 46)⟩,Z3489⟩,⟨⟨(R u4 Z339 4),(R (R (R (R Z5190 u22 22) u86 86) u124 124) u126 126),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1379,Z6214,Z1379,Z1379⟩,Z2667,Z3756⟩,⟨⟨(R u68 Z587 68),(R Z5417 u126 126),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u65 Z1692 65),Z6542,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u117 (R u103 Z2846 103) 117),Z4198⟩,⟨⟨Z914,(R (R Z5682 u102 102) u109 109),Z914,Z914⟩,⟨(R Z2053 u39 39),(R (R Z7008 u31 31) u64 64),(R Z2053 u39 39),(R Z2053 u39 39)⟩,(R u121 Z3038 121),(R Z4574 u106 106)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R (R Z5105 u22 22) u86 86) u106 106),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u57 Z1251 57),Z5954,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u112 Z2485 112),(R Z7521 u64 64),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3579⟩,⟨⟨(R u68 Z378 68),(R Z5257 u102 102),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u32 Z1401 32),Z6294,(R u32 Z1401 32),(R u32 Z1401 32)⟩,Z2715,Z3828⟩,⟨⟨(R u110 (R u78 Z685 78) 110),(R Z5478 u124 124),(R u110 (R u78 Z685 78) 110),(R u110 (R u78 Z685 78) 110)⟩,⟨(R u103 Z1808 103),(R Z6626 u64 64),(R u103 Z1808 103),(R u103 Z1808 103)⟩,Z2909,Z4298⟩,⟨⟨Z964,(R (R Z5753 u106 106) u109 109),Z964,Z964⟩,⟨(R u121 Z2125 121),(R Z7179 u31 31),(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R (R Z3179 u46 46) u64 64),(R Z4628 u109 109)⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R (R Z5137 u22 22) u86 86) u102 102),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1299,Z6022,Z1299,Z1299⟩,⟨(R u57 (R u53 Z2518 53) 57),(R (R Z7659 u31 31) u64 64),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3633⟩,⟨⟨(R Z461 u14 14),(R Z5312 u126 126),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1487,Z6370,Z1487,Z1487⟩,(R u117 Z2738 117),Z3876⟩,⟨⟨(R u15 Z710 15),(R Z5542 u106 106),(R u15 Z710 15),(R u15 Z710 15)⟩,⟨(R u68 Z1859 68),(R Z6828 u64 64),(R u68 Z1859 68),(R u68 Z1859 68)⟩,(R u121 Z2934 121),(R Z4358 u124 124)⟩,⟨⟨(R u68 Z1002 68),(R Z5778 u106 106),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z2215,(R Z7239 u31 31),Z2215,Z2215⟩,Z3258,Z4692⟩⟩,⟨⟨⟨(R u65 Z202 65),(R (R (R Z5167 u22 22) u86 86) u109 109),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1337,Z6106,Z1337,Z1337⟩,⟨Z2607,(R Z7731 u64 64),Z2607,Z2607⟩,Z3713⟩,⟨⟨(R Z544 u79 79),(R Z5378 u106 106),(R Z544 u79 79),(R Z544 u79 79)⟩,⟨(R Z1601 u96 96),Z6474,(R Z1601 u96 96),(R Z1601 u96 96)⟩,(R u53 Z2761 53),(R (R (R Z4142 u22 22) u86 86) u102 102)⟩,⟨⟨(R u1 Z823 1),(R (R Z5584 u124 124) u126 126),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u103 Z2008 103),Z6935,(R u103 Z2008 103),(R u103 Z2008 103)⟩,(R u57 Z2954 57),(R (R Z4502 u102 102) u124 124)⟩,⟨⟨Z1129,(R Z5809 u126 126),Z1129,Z1129⟩,⟨Z2239,Z7332,Z2239,Z2239⟩,Z3357,(R (R Z5059 u22 22) u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z5069 u22 22) u86 86),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1158,(R Z5815 u124 124),Z1158,Z1158⟩,⟨Z2252,(R Z7344 u31 31),Z2252,Z2252⟩,Z3376⟩,⟨⟨(R u65 Z218 65),(R (R Z5178 u22 22) u86 86),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1343,Z6130,Z1343,Z1343⟩,⟨Z2623,(R Z7758 u64 64),Z2623,Z2623⟩,Z3724⟩,⟨⟨(R u4 Z557 4),(R (R Z5394 u109 109) u124 124),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u32 Z1618 32),Z6493,(R u32 Z1618 32),(R u32 Z1618 32)⟩,(R u53 Z2810 53),(R (R Z4170 u22 22) u86 86)⟩,⟨⟨(R u65 Z851 65),(R (R Z5667 u102 102) u106 106),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u103 Z2021 103),(R Z6958 u64 64),(R u103 Z2021 103),(R u103 Z2021 103)⟩,(R u57 Z3000 57),(R (R Z4508 u102 102) u126 126)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z5090 u22 22) u86 86) u102 102),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1215,(R (R Z5860 u124 124) u126 126),Z1215,Z1215⟩,⟨(R u15 Z2417 15),Z7450,(R u15 Z2417 15),(R u15 Z2417 15)⟩,Z3500⟩,⟨⟨(R u4 Z347 4),(R Z5205 u124 124),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1388,Z6246,Z1388,Z1388⟩,Z2680,Z3780⟩,⟨⟨(R u15 Z614 15),(R (R Z5444 u102 102) u106 106),(R u15 Z614 15),(R u15 Z614 15)⟩,⟨Z1734,(R Z6568 u64 64),Z1734,Z1734⟩,Z2869,Z4234⟩,⟨⟨Z928,(R Z5694 u102 102),Z928,Z928⟩,⟨(R u112 (R u103 Z2065 103) 112),(R Z7036 u64 64),(R u112 (R u103 Z2065 103) 112),(R u112 (R u103 Z2065 103) 112)⟩,Z3062,(R Z4586 u106 106)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R Z5111 u22 22) u86 86),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u121 Z1268 121),Z5974,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u112 (R u110 Z2492 110) 112),(R Z7596 u64 64),(R u112 (R u110 Z2492 110) 112),(R u112 (R u110 Z2492 110) 112)⟩,Z3593⟩,⟨⟨(R u1 Z404 1),(R (R Z5275 u106 106) u126 126),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R Z1441 u96 96),Z6318,(R Z1441 u96 96),(R Z1441 u96 96)⟩,(R u53 Z2722 53),Z3854⟩,⟨⟨(R u78 Z692 78),(R Z5487 u109 109),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨(R u4 Z1828 4),Z6662,(R u4 Z1828 4),(R u4 Z1828 4)⟩,(R u57 Z2918 57),Z4311⟩,⟨⟨Z970,(R Z5760 u106 106),Z970,Z970⟩,⟨(R Z2161 u46 46),Z7190,(R Z2161 u46 46),(R Z2161 u46 46)⟩,Z3211,(R (R Z4642 u109 109) u126 126)⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R (R (R Z5154 u22 22) u86 86) u106 106) u124 124),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1311,Z6050,Z1311,Z1311⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7686 u64 64),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3645⟩,⟨⟨(R u78 Z478 78),Z5326,(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1500,Z6410,Z1500,Z1500⟩,(R u117 Z2745 117),Z3881⟩,⟨⟨(R u15 Z720 15),(R Z5550 u106 106),(R u15 Z720 15),(R u15 Z720 15)⟩,⟨Z1865,Z6902,Z1865,Z1865⟩,(R u121 Z2942 121),(R Z4381 u106 106)⟩,⟨⟨(R u68 Z1012 68),(R (R Z5783 u106 106) u124 124),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z2222,(R Z7262 u31 31),Z2222,Z2222⟩,(R u112 Z3298 112),Z4707⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z5073 u22 22) u86 86),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1165,(R (R Z5829 u109 109) u124 124),Z1165,Z1165⟩,⟨(R Z2268 u48 48),(R (R Z7369 u31 31) u64 64),(R Z2268 u48 48),(R Z2268 u48 48)⟩,Z3415⟩,⟨⟨(R Z250 u14 14),(R (R Z5182 u22 22) u86 86),(R Z250 u14 14),(R Z250 u14 14)⟩,⟨(R Z1364 u31 31),Z6162,(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨Z2646,(R (R Z7795 u31 31) u64 64),Z2646,Z2646⟩,Z3733⟩,⟨⟨(R u4 Z564 4),(R Z5405 u124 124),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R (R u32 (R Z1629 u31 31) 32) u64 64),Z6514,(R (R u32 (R Z1629 u31 31) 32) u64 64),(R (R u32 (R Z1629 u31 31) 32) u64 64)⟩,(R u117 Z2833 117),(R (R (R Z4182 u22 22) u86 86) u126 126)⟩,⟨⟨(R Z887 u22 22),(R (R Z5671 u102 102) u106 106),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R u103 Z2027 103),Z6979,(R u103 Z2027 103),(R u103 Z2027 103)⟩,(R u57 Z3010 57),(R Z4512 u102 102)⟩⟩,⟨⟨⟨Z35,(R (R Z5096 u22 22) u86 86),Z35,Z35⟩,⟨(R Z1233 u96 96),(R Z5864 u126 126),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨(R u112 Z2433 112),(R Z7467 u64 64),(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3540⟩,⟨⟨(R u68 Z361 68),Z5234,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1392,(R Z6258 u31 31),Z1392,Z1392⟩,Z2691,Z3787⟩,⟨⟨(R (R Z651 u79 79) u109 109),(R (R Z5451 u102 102) u124 124),(R (R Z651 u79 79) u109 109),(R (R Z651 u79 79) u109 109)⟩,⟨(R (R Z1763 u102 102) u106 106),(R Z6594 u31 31),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,(R Z2883 u64 64),Z4252⟩,⟨⟨Z941,(R Z5701 u102 102),Z941,Z941⟩,⟨(R u57 Z2086 57),(R Z7117 u64 64),(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R Z3075 u64 64),Z4598⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R (R (R Z5128 u22 22) u86 86) u102 102) u106 106),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u121 Z1276 121),Z5986,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u112 (R u110 Z2496 110) 112),Z7635,(R u112 (R u110 Z2496 110) 112),(R u112 (R u110 Z2496 110) 112)⟩,Z3613⟩,⟨⟨(R u65 Z424 65),(R Z5282 u124 124),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1445 u96 96) u124 124),Z6342,(R (R Z1445 u96 96) u124 124),(R (R Z1445 u96 96) u124 124)⟩,(R u53 Z2728 53),Z3861⟩,⟨⟨(R u110 (R u78 Z696 78) 110),(R (R Z5522 u102 102) u106 106),(R u110 (R u78 Z696 78) 110),(R u110 (R u78 Z696 78) 110)⟩,⟨(R u4 Z1836 4),Z6682,(R u4 Z1836 4),(R u4 Z1836 4)⟩,(R u57 Z2927 57),(R Z4330 u106 106)⟩,⟨⟨(R u4 Z980 4),(R (R (R Z5765 u106 106) u109 109) u124 124),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z2191,Z7199,Z2191,Z2191⟩,(R (R Z3235 u31 31) u64 64),Z4674⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R Z5159 u22 22) u86 86),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1327,Z6070,Z1327,Z1327⟩,⟨Z2582,(R (R Z7704 u31 31) u64 64),Z2582,Z2582⟩,Z3690⟩,⟨⟨(R u15 Z512 15),(R (R Z5353 u102 102) u106 106),(R u15 Z512 15),(R u15 Z512 15)⟩,⟨(R u78 Z1532 78),Z6430,(R u78 Z1532 78),(R u78 Z1532 78)⟩,(R u117 Z2752 117),Z3885⟩,⟨⟨(R u32 (R u15 Z766 15) 32),Z5558,(R u32 (R u15 Z766 15) 32),(R u32 (R u15 Z766 15) 32)⟩,⟨Z1937,Z6914,Z1937,Z1937⟩,(R u57 Z2947 57),(R Z4410 u124 124)⟩,⟨⟨Z1023,(R (R Z5787 u106 106) u124 124),Z1023,Z1023⟩,⟨Z2230,Z7290,Z2230,Z2230⟩,Z3337,(R (R Z4722 u124 124) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5079 u22 22) u86 86),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1178,(R Z5834 u109 109),Z1178,Z1178⟩,⟨(R Z2316 u46 46),(R Z7396 u64 64),(R Z2316 u46 46),(R Z2316 u46 46)⟩,Z3424⟩,⟨⟨(R u103 Z317 103),(R (R (R Z5187 u22 22) u86 86) u124 124),(R u103 Z317 103),(R u103 Z317 103)⟩,⟨Z1373,Z6194,Z1373,Z1373⟩,⟨Z2661,(R Z7852 u64 64),Z2661,Z2661⟩,Z3739⟩,⟨⟨(R u68 Z580 68),(R Z5412 u124 124),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u1 Z1663 1),(R Z6531 u64 64),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u117 Z2843 117),(R (R Z4188 u22 22) u86 86)⟩,⟨⟨Z899,(R (R Z5677 u102 102) u124 124),Z899,Z899⟩,⟨Z2042,Z6998,Z2042,Z2042⟩,(R u57 Z3015 57),(R (R Z4558 u106 106) u109 109)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R (R Z5100 u22 22) u86 86) u126 126),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u57 Z1242 57),(R Z5870 u124 124),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u112 (R u110 Z2482 110) 112),(R Z7488 u64 64),(R u112 (R u110 Z2482 110) 112),(R u112 (R u110 Z2482 110) 112)⟩,Z3574⟩,⟨⟨(R u68 Z372 68),(R Z5254 u102 102),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1398,Z6286,Z1398,Z1398⟩,Z2705,Z3806⟩,⟨⟨(R u110 (R u78 Z682 78) 110),(R (R Z5470 u106 106) u124 124),(R u110 (R u78 Z682 78) 110),(R u110 (R u78 Z682 78) 110)⟩,⟨(R Z1788 u39 39),Z6610,(R Z1788 u39 39),(R Z1788 u39 39)⟩,Z2906,(R Z4274 u106 106)⟩,⟨⟨Z956,(R (R (R Z5705 u102 102) u124 124) u126 126),Z956,Z956⟩,⟨(R u57 Z2095 57),Z7173,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u57 (R u53 Z3123 53) 57),(R Z4610 u124 124)⟩⟩,⟨⟨⟨(R u4 Z154 4),(R (R (R Z5134 u22 22) u86 86) u102 102),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1288,Z6006,Z1288,Z1288⟩,⟨(R u112 Z2500 112),(R Z7651 u64 64),(R u112 Z2500 112),(R u112 Z2500 112)⟩,Z3617⟩,⟨⟨(R u65 Z431 65),(R Z5304 u124 124),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1471 u31 31),Z6354,(R Z1471 u31 31),(R Z1471 u31 31)⟩,(R u53 Z2735 53),Z3873⟩,⟨⟨(R u15 Z706 15),(R (R Z5529 u102 102) u124 124),(R u15 Z706 15),(R u15 Z706 15)⟩,⟨(R u68 Z1851 68),(R Z6710 u64 64),(R u68 Z1851 68),(R u68 Z1851 68)⟩,(R u121 Z2931 121),Z4346⟩,⟨⟨(R u4 Z987 4),(R Z5775 u106 106),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z2207,(R Z7229 u31 31),Z2207,Z2207⟩,Z3247,(R Z4683 u124 124)⟩⟩,⟨⟨⟨(R u68 Z174 68),(R (R (R Z5163 u22 22) u86 86) u126 126),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1334,Z6094,Z1334,Z1334⟩,⟨Z2601,(R Z7722 u64 64),Z2601,Z2601⟩,Z3707⟩,⟨⟨(R Z540 u79 79),(R (R Z5374 u106 106) u109 109),(R Z540 u79 79),(R Z540 u79 79)⟩,⟨Z1594,Z6454,Z1594,Z1594⟩,(R u53 Z2756 53),(R (R Z4126 u22 22) u86 86)⟩,⟨⟨(R u1 Z814 1),Z5580,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u103 Z2004 103),(R Z6923 u31 31),(R u103 Z2004 103),(R u103 Z2004 103)⟩,(R u57 Z2951 57),(R (R Z4476 u102 102) u106 106)⟩,⟨⟨(R u117 Z1064 117),(R (R Z5794 u109 109) u126 126),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z2236,(R Z7298 u31 31),Z2236,Z2236⟩,Z3352,(R Z4730 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R Z5085 u22 22) u86 86) u124 124),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u32 Z1190 32),(R Z5855 u126 126),(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨Z2321,(R Z7433 u64 64),Z2321,Z2321⟩,Z3491⟩,⟨⟨(R u4 Z340 4),(R (R (R Z5191 u22 22) u86 86) u124 124),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1381,Z6222,Z1381,Z1381⟩,Z2668,Z3763⟩,⟨⟨(R u68 Z589 68),(R Z5419 u102 102),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u65 Z1694 65),Z6546,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u117 Z2847 117),(R Z4206 u102 102)⟩,⟨⟨(R Z915 u86 86),(R (R Z5683 u102 102) u109 109),(R Z915 u86 86),(R Z915 u86 86)⟩,⟨(R (R Z2055 u39 39) u48 48),(R Z7015 u64 64),(R (R Z2055 u39 39) u48 48),(R (R Z2055 u39 39) u48 48)⟩,(R u121 Z3039 121),(R (R Z4578 u106 106) u124 124)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R Z5106 u22 22) u86 86),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u57 Z1253 57),Z5958,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u112 Z2487 112),(R Z7530 u64 64),(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3581⟩,⟨⟨(R u68 Z379 68),(R (R Z5269 u106 106) u109 109),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u32 Z1407 32),Z6302,(R u32 Z1407 32),(R u32 Z1407 32)⟩,(R Z2716 u124 124),Z3829⟩,⟨⟨(R u110 (R u78 Z687 78) 110),(R Z5479 u126 126),(R u110 (R u78 Z687 78) 110),(R u110 (R u78 Z687 78) 110)⟩,⟨Z1815,Z6634,Z1815,Z1815⟩,Z2910,(R Z4302 u124 124)⟩,⟨⟨Z966,(R Z5756 u106 106),Z966,Z966⟩,⟨Z2138,Z7182,Z2138,Z2138⟩,(R Z3180 u64 64),(R Z4631 u109 109)⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R (R Z5148 u22 22) u86 86) u106 106),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1300,(R Z6026 u64 64),Z1300,Z1300⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z7666 u64 64),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,Z3635⟩,⟨⟨(R Z462 u14 14),Z5313,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1495,Z6390,Z1495,Z1495⟩,(R u117 Z2740 117),Z3877⟩,⟨⟨(R u15 Z712 15),(R (R Z5543 u106 106) u109 109),(R u15 Z712 15),(R u15 Z712 15)⟩,⟨(R u68 Z1860 68),(R Z6838 u64 64),(R u68 Z1860 68),(R u68 Z1860 68)⟩,(R u121 Z2936 121),(R Z4359 u124 124)⟩,⟨⟨(R u68 Z1004 68),(R Z5779 u106 106),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z2216,Z7245,Z2216,Z2216⟩,Z3259,Z4696⟩⟩,⟨⟨⟨(R u65 Z206 65),(R (R (R Z5168 u22 22) u86 86) u109 109),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1338,Z6110,Z1338,Z1338⟩,⟨Z2609,(R Z7732 u64 64),Z2609,Z2609⟩,Z3716⟩,⟨⟨(R Z545 u79 79),(R (R Z5379 u106 106) u124 124),(R Z545 u79 79),(R Z545 u79 79)⟩,⟨(R (R Z1602 u79 79) u96 96),Z6482,(R (R Z1602 u79 79) u96 96),(R (R Z1602 u79 79) u96 96)⟩,(R u117 Z2780 117),(R (R (R Z4150 u22 22) u86 86) u106 106)⟩,⟨⟨(R u1 Z825 1),(R Z5585 u124 124),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u103 Z2009 103),Z6936,(R u103 Z2009 103),(R u103 Z2009 103)⟩,(R u57 Z2955 57),(R (R Z4504 u102 102) u124 124)⟩,⟨⟨Z1141,(R Z5811 u124 124),Z1141,Z1141⟩,⟨Z2240,Z7333,Z2240,Z2240⟩,Z3359,(R (R (R Z5063 u22 22) u86 86) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R (R (R Z5070 u22 22) u86 86) u124 124),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1160,(R Z5816 u126 126),Z1160,Z1160⟩,⟨Z2258,Z7350,Z2258,Z2258⟩,Z3380⟩,⟨⟨(R u65 Z219 65),(R (R Z5179 u22 22) u86 86),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1349,Z6138,Z1349,Z1349⟩,⟨Z2634,(R Z7762 u64 64),Z2634,Z2634⟩,Z3726⟩,⟨⟨(R u4 Z560 4),(R Z5396 u109 109),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u32 Z1620 32),Z6494,(R u32 Z1620 32),(R u32 Z1620 32)⟩,(R u53 Z2817 53),(R (R Z4174 u22 22) u86 86)⟩,⟨⟨Z864,(R (R Z5668 u102 102) u106 106),Z864,Z864⟩,⟨(R u103 Z2024 103),(R Z6970 u64 64),(R u103 Z2024 103),(R u103 Z2024 103)⟩,(R u57 Z3001 57),(R Z4509 u102 102)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z5092 u22 22) u86 86) u106 106),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z1229 u86 86) u96 96),(R Z5861 u124 124),(R (R Z1229 u86 86) u96 96),(R (R Z1229 u86 86) u96 96)⟩,⟨(R u15 Z2420 15),(R Z7452 u64 64),(R u15 Z2420 15),(R u15 Z2420 15)⟩,Z3505⟩,⟨⟨(R u4 Z351 4),(R Z5212 u106 106),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1389,Z6249,Z1389,Z1389⟩,Z2681,Z3782⟩,⟨⟨(R u15 Z615 15),(R Z5445 u102 102),(R u15 Z615 15),(R u15 Z615 15)⟩,⟨Z1736,(R Z6570 u31 31),Z1736,Z1736⟩,Z2878,(R Z4242 u124 124)⟩,⟨⟨Z935,(R (R Z5695 u102 102) u124 124),Z935,Z935⟩,⟨(R u112 Z2073 112),(R Z7081 u64 64),(R u112 Z2073 112),(R u112 Z2073 112)⟩,Z3072,(R Z4588 u106 106)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R (R Z5112 u22 22) u86 86) u124 124),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u121 Z1270 121),Z5978,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u112 (R u110 Z2493 110) 112),(R Z7631 u64 64),(R u112 (R u110 Z2493 110) 112),(R u112 (R u110 Z2493 110) 112)⟩,Z3594⟩,⟨⟨(R u65 Z415 65),(R Z5276 u106 106),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1442 u96 96) u124 124),Z6326,(R (R Z1442 u96 96) u124 124),(R (R Z1442 u96 96) u124 124)⟩,(R u53 Z2724 53),Z3858⟩,⟨⟨(R u110 (R u78 Z693 78) 110),(R (R Z5506 u124 124) u126 126),(R u110 (R u78 Z693 78) 110),(R u110 (R u78 Z693 78) 110)⟩,⟨(R u4 Z1831 4),Z6666,(R u4 Z1831 4),(R u4 Z1831 4)⟩,(R u57 Z2920 57),Z4312⟩,⟨⟨(R u4 Z973 4),(R (R Z5762 u106 106) u109 109),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R Z2162 u46 46),Z7191,(R Z2162 u46 46),(R Z2162 u46 46)⟩,(R Z3232 u64 64),(R (R Z4644 u109 109) u126 126)⟩⟩,⟨⟨⟨(R u68 Z167 68),(R (R (R (R Z5155 u22 22) u86 86) u106 106) u126 126),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1317,Z6054,Z1317,Z1317⟩,⟨Z2560,(R Z7687 u64 64),Z2560,Z2560⟩,Z3649⟩,⟨⟨(R Z490 u106 106),Z5331,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R u32 Z1501 32),(R Z6414 u31 31),(R u32 Z1501 32),(R u32 Z1501 32)⟩,(R u117 Z2747 117),Z3882⟩,⟨⟨(R u15 Z723 15),(R Z5551 u109 109),(R u15 Z723 15),(R u15 Z723 15)⟩,⟨(R u53 Z1879 53),Z6905,(R u53 Z1879 53),(R u53 Z1879 53)⟩,(R u121 Z2943 121),(R Z4382 u106 106)⟩,⟨⟨(R u68 Z1013 68),(R (R Z5784 u106 106) u126 126),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z2223,(R (R Z7264 u31 31) u64 64),Z2223,Z2223⟩,(R (R (R Z3312 u96 96) u124 124) u126 126),Z4708⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z5074 u22 22) u86 86),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1169,(R (R Z5830 u109 109) u126 126),Z1169,Z1169⟩,⟨(R u112 Z2273 112),Z7385,(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3417⟩,⟨⟨(R (R Z277 u86 86) u102 102),(R (R Z5183 u22 22) u86 86),(R (R Z277 u86 86) u102 102),(R (R Z277 u86 86) u102 102)⟩,⟨(R Z1366 u31 31),(R Z6166 u64 64),(R Z1366 u31 31),(R Z1366 u31 31)⟩,⟨Z2649,(R Z7831 u64 64),Z2649,Z2649⟩,Z3735⟩,⟨⟨(R u4 Z566 4),Z5407,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R (R u32 (R Z1630 u31 31) 32) u64 64),Z6526,(R (R u32 (R Z1630 u31 31) 32) u64 64),(R (R u32 (R Z1630 u31 31) 32) u64 64)⟩,(R u117 Z2834 117),(R (R Z4185 u22 22) u86 86)⟩,⟨⟨Z888,(R (R Z5672 u102 102) u109 109),Z888,Z888⟩,⟨(R u103 Z2028 103),(R Z6981 u64 64),(R u103 Z2028 103),(R u103 Z2028 103)⟩,(R u57 Z3011 57),(R Z4553 u106 106)⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R Z5097 u22 22) u86 86),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R (R Z1234 u86 86) u96 96),(R (R Z5866 u124 124) u126 126),(R (R Z1234 u86 86) u96 96),(R (R Z1234 u86 86) u96 96)⟩,⟨(R u112 (R u103 Z2435 103) 112),(R Z7478 u64 64),(R u112 (R u103 Z2435 103) 112),(R u112 (R u103 Z2435 103) 112)⟩,Z3555⟩,⟨⟨(R u68 Z365 68),(R (R Z5248 u102 102) u106 106),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1393,Z6262,Z1393,Z1393⟩,Z2692,Z3789⟩,⟨⟨(R u78 Z679 78),(R (R Z5452 u102 102) u126 126),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R (R Z1764 u102 102) u106 106),(R (R Z6598 u31 31) u64 64),(R (R Z1764 u102 102) u106 106),(R (R Z1764 u102 102) u106 106)⟩,Z2903,Z4254⟩,⟨⟨Z942,(R (R Z5702 u102 102) u124 124),Z942,Z942⟩,⟨(R u57 Z2089 57),Z7125,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u57 (R u53 Z3110 53) 57),Z4599⟩⟩,⟨⟨⟨(R u4 Z145 4),(R (R (R Z5129 u22 22) u86 86) u102 102),(R u4 Z145 4),(R u4 Z145 4)⟩,⟨(R u121 Z1277 121),Z5990,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u112 Z2497 112),Z7640,(R u112 Z2497 112),(R u112 Z2497 112)⟩,Z3614⟩,⟨⟨(R u65 Z427 65),(R Z5283 u126 126),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1446 u96 96) u124 124),(R Z6346 u64 64),(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,(R u53 Z2729 53),Z3863⟩,⟨⟨(R u110 (R u78 Z697 78) 110),(R Z5523 u102 102),(R u110 (R u78 Z697 78) 110),(R u110 (R u78 Z697 78) 110)⟩,⟨(R u4 Z1837 4),(R Z6686 u64 64),(R u4 Z1837 4),(R u4 Z1837 4)⟩,(R u57 Z2928 57),Z4334⟩,⟨⟨(R u4 Z982 4),(R (R (R Z5766 u106 106) u109 109) u126 126),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z2194,(R Z7201 u64 64),Z2194,Z2194⟩,(R Z3237 u31 31),Z4676⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R Z5160 u22 22) u86 86),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1328,Z6074,Z1328,Z1328⟩,⟨Z2585,(R Z7711 u64 64),Z2585,Z2585⟩,Z3691⟩,⟨⟨Z517,(R (R Z5360 u102 102) u124 124),Z517,Z517⟩,⟨(R (R (R Z1548 u86 86) u96 96) u126 126),Z6442,(R (R (R Z1548 u86 86) u96 96) u126 126),(R (R (R Z1548 u86 86) u96 96) u126 126)⟩,Z2753,(R (R Z3903 u22 22) u86 86)⟩,⟨⟨(R u112 (R u78 Z797 78) 112),(R (R Z5563 u109 109) u124 124),(R u112 (R u78 Z797 78) 112),(R u112 (R u78 Z797 78) 112)⟩,⟨(R Z1945 u46 46),(R Z6916 u64 64),(R Z1945 u46 46),(R Z1945 u46 46)⟩,(R u57 Z2948 57),Z4418⟩,⟨⟨(R u53 Z1038 53),(R (R Z5788 u106 106) u126 126),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z2233,(R Z7291 u64 64),Z2233,Z2233⟩,Z3339,(R (R Z4724 u124 124) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z5080 u22 22) u86 86) u109 109),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1181,(R (R (R Z5835 u109 109) u124 124) u126 126),Z1181,Z1181⟩,⟨(R Z2318 u46 46),Z7423,(R Z2318 u46 46),(R Z2318 u46 46)⟩,Z3427⟩,⟨⟨(R Z328 u79 79),(R (R (R Z5188 u22 22) u86 86) u126 126),(R Z328 u79 79),(R Z328 u79 79)⟩,⟨Z1375,Z6202,Z1375,Z1375⟩,Z2665,Z3741⟩,⟨⟨(R u68 Z581 68),(R (R Z5415 u124 124) u126 126),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u1 Z1666 1),(R Z6534 u31 31),(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R u117 (R u103 Z2844 103) 117),Z4190⟩,⟨⟨(R Z911 u86 86),(R (R Z5678 u102 102) u126 126),(R Z911 u86 86),(R Z911 u86 86)⟩,⟨Z2046,(R Z7000 u64 64),Z2046,Z2046⟩,(R u121 Z3036 121),(R (R Z4560 u106 106) u109 109)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R Z5101 u22 22) u86 86),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u57 Z1248 57),(R Z5871 u126 126),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u112 (R u110 Z2483 110) 112),Z7501,(R u112 (R u110 Z2483 110) 112),(R u112 (R u110 Z2483 110) 112)⟩,Z3575⟩,⟨⟨(R u68 Z373 68),(R (R Z5255 u102 102) u124 124),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u32 Z1399 32),(R Z6290 u64 64),(R u32 Z1399 32),(R u32 Z1399 32)⟩,(R Z2713 u124 124),Z3823⟩,⟨⟨(R u78 Z683 78),(R (R Z5471 u106 106) u126 126),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u103 Z1796 103),Z6618,(R u103 Z1796 103),(R u103 Z1796 103)⟩,Z2907,(R Z4275 u106 106)⟩,⟨⟨Z958,(R (R Z5706 u102 102) u124 124),Z958,Z958⟩,⟨(R u57 Z2102 57),Z7176,(R u57 Z2102 57),(R u57 Z2102 57)⟩,(R u121 (R u117 Z3142 117) 121),Z4619⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R (R (R Z5135 u22 22) u86 86) u102 102) u124 124),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1291,Z6010,Z1291,Z1291⟩,⟨(R u112 Z2505 112),(R Z7655 u31 31),(R u112 Z2505 112),(R u112 Z2505 112)⟩,Z3619⟩,⟨⟨Z436,(R Z5308 u126 126),Z436,Z436⟩,⟨(R Z1473 u31 31),Z6358,(R Z1473 u31 31),(R Z1473 u31 31)⟩,(R u53 Z2736 53),Z3874⟩,⟨⟨(R u15 Z707 15),(R (R Z5530 u102 102) u126 126),(R u15 Z707 15),(R u15 Z707 15)⟩,⟨(R u68 Z1853 68),Z6734,(R u68 Z1853 68),(R u68 Z1853 68)⟩,(R u121 Z2932 121),Z4354⟩,⟨⟨(R u4 Z990 4),(R (R Z5776 u106 106) u124 124),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z2210,Z7235,Z2210,Z2210⟩,Z3255,(R Z4684 u124 124)⟩⟩,⟨⟨⟨(R u1 Z180 1),(R (R Z5164 u22 22) u86 86),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1335,(R Z6098 u64 64),Z1335,Z1335⟩,⟨Z2602,Z7724,Z2602,Z2602⟩,Z3710⟩,⟨⟨(R Z541 u79 79),(R Z5376 u106 106),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z1597,Z6462,Z1597,Z1597⟩,(R u53 Z2758 53),(R (R Z4130 u22 22) u86 86)⟩,⟨⟨(R u1 Z817 1),(R Z5582 u126 126),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u103 Z2005 103),Z6929,(R u103 Z2005 103),(R u103 Z2005 103)⟩,(R u57 Z2952 57),(R Z4480 u102 102)⟩,⟨⟨(R u117 Z1067 117),(R Z5795 u109 109),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2237,Z7304,Z2237,Z2237⟩,Z3353,(R Z4732 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R Z5086 u22 22) u86 86) u126 126),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u32 Z1191 32),Z5856,(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z2401,(R Z7435 u31 31),Z2401,Z2401⟩,Z3493⟩,⟨⟨(R u4 Z341 4),(R (R (R Z5192 u22 22) u86 86) u126 126),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1384,Z6226,Z1384,Z1384⟩,Z2669,Z3775⟩,⟨⟨(R u68 Z592 68),(R Z5423 u109 109),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u65 Z1700 65),Z6550,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u117 (R u103 Z2848 103) 117),Z4218⟩,⟨⟨(R Z916 u86 86),(R (R (R Z5684 u102 102) u109 109) u124 124),(R Z916 u86 86),(R Z916 u86 86)⟩,⟨(R u112 (R u103 Z2061 103) 112),(R Z7021 u64 64),(R u112 (R u103 Z2061 103) 112),(R u112 (R u103 Z2061 103) 112)⟩,(R u121 Z3040 121),(R (R Z4579 u106 106) u124 124)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R (R (R Z5107 u22 22) u86 86) u109 109),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u57 Z1254 57),Z5962,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u112 Z2489 112),(R Z7569 u31 31),(R u112 Z2489 112),(R u112 Z2489 112)⟩,Z3585⟩,⟨⟨Z387,(R Z5272 u106 106),Z387,Z387⟩,⟨Z1418,Z6305,Z1418,Z1418⟩,(R Z2717 u124 124),Z3830⟩,⟨⟨(R u110 (R u78 Z688 78) 110),(R Z5483 u109 109),(R u110 (R u78 Z688 78) 110),(R u110 (R u78 Z688 78) 110)⟩,⟨Z1818,Z6642,Z1818,Z1818⟩,Z2911,(R Z4303 u124 124)⟩,⟨⟨Z967,(R Z5757 u106 106),Z967,Z967⟩,⟨Z2140,Z7185,Z2140,Z2140⟩,(R (R Z3181 u46 46) u64 64),(R Z4636 u109 109)⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R (R (R Z5149 u22 22) u86 86) u106 106) u109 109),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1302,Z6030,Z1302,Z1302⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z7672 u64 64),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3637⟩,⟨⟨Z464,(R Z5317 u106 106),Z464,Z464⟩,⟨Z1496,Z6394,Z1496,Z1496⟩,(R u117 Z2741 117),Z3878⟩,⟨⟨(R u15 Z714 15),(R Z5547 u106 106),(R u15 Z714 15),(R u15 Z714 15)⟩,⟨(R u68 Z1862 68),(R Z6847 u64 64),(R u68 Z1862 68),(R u68 Z1862 68)⟩,(R u121 Z2937 121),Z4366⟩,⟨⟨(R u68 Z1006 68),(R (R Z5780 u106 106) u124 124),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z2217,(R Z7247 u64 64),Z2217,Z2217⟩,Z3260,(R Z4698 u124 124)⟩⟩,⟨⟨⟨(R u65 Z212 65),(R (R (R (R Z5169 u22 22) u86 86) u109 109) u124 124),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1339,Z6114,Z1339,Z1339⟩,⟨Z2610,(R (R Z7740 u31 31) u64 64),Z2610,Z2610⟩,Z3718⟩,⟨⟨(R u4 Z548 4),(R (R Z5380 u106 106) u126 126),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R (R Z1603 u79 79) u96 96),Z6486,(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,Z2806,(R (R Z4154 u22 22) u86 86)⟩,⟨⟨(R u65 Z840 65),(R Z5586 u126 126),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u103 Z2010 103),(R Z6937 u31 31),(R u103 Z2010 103),(R u103 Z2010 103)⟩,(R u57 Z2956 57),(R (R Z4505 u102 102) u126 126)⟩,⟨⟨(R Z1151 u31 31),(R Z5812 u126 126),(R Z1151 u31 31),(R Z1151 u31 31)⟩,⟨Z2241,(R Z7334 u31 31),Z2241,Z2241⟩,Z3372,(R (R Z5064 u22 22) u86 86)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19823 ok19823)
