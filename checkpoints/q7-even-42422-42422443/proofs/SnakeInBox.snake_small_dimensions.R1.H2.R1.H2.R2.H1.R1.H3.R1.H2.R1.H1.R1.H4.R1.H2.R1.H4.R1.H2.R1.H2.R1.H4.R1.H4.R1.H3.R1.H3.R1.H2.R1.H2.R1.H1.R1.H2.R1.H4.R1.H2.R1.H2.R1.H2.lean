import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1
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
private def s27417 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1035930177937129530) (lf 90117) (lf 90117)) (node (lf 1384489) (lf 1035947767908483148) (lf 1384489) (lf 1384489)) (node (lf 1531287650886631444) (lf 140747018305550) (lf 1531287650886631444) (lf 1531287650886631444)) (lf 8523800631)) (node (node (lf 7379454317793767374980) (lf 981884784928833590) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 1499315) (lf 9372026978707803340900) (lf 1499315) (lf 1499315)) (node (lf 69825498701911) (lf 891800691847692320) (lf 69825498701911) (lf 69825498701911)) (lf 17249067249)) (node (node (lf 118208171548823) (lf 981886979388424238) (lf 118208171548823) (lf 118208171548823)) (node (lf 9224227823600260169882) (lf 1022408385213284378) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 61029808136231) (lf 990896383974686776) (lf 61029808136231) (lf 61029808136231)) (lf 3440955)) (node (node (lf 120956615032972) (lf 8265123229802647207990) (lf 120956615032972) (lf 120956615032972)) (node (lf 8486466154191170060422) (lf 17181728828) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 1974509) (lf 3391859))) (node (node (node (lf 1335429) (lf 1080981567373705302) (lf 1335429) (lf 1335429)) (node (lf 12416524453) (lf 1144046255204073548) (lf 12416524453) (lf 12416524453)) (node (lf 135804250415303) (lf 855765297222090772) (lf 135804250415303) (lf 135804250415303)) (lf 16577798329)) (node (node (lf 1171471) (lf 117658348077132) (lf 1171471) (lf 1171471)) (node (lf 11946721428) (lf 1022421578413490188) (lf 11946721428) (lf 11946721428)) (node (lf 140202699612319) (lf 792723698397610020) (lf 140202699612319) (lf 140202699612319)) (lf 3211529)) (node (node (lf 2214797333) (lf 1026938369496236078) (lf 2214797333) (lf 2214797333)) (node (lf 140200551833759) (lf 1022435873407041568) (lf 140200551833759) (lf 140200551833759)) (node (lf 13282160193960214593576) (lf 140752387293244) (lf 13282160193960214593576) (lf 13282160193960214593576)) (lf 3375437)) (node (node (lf 122606218076303) (lf 9298239977124063477814) (lf 122606218076303) (lf 122606218076303)) (node (lf 1908937) (lf 124809335324742) (lf 1908937) (lf 1908937)) (lf 2089199) (lf 3383707))) (node (node (node (lf 1220741) (lf 1144037459715145824) (lf 1220741) (lf 1220741)) (node (lf 15906250917) (lf 9371972927815693402198) (lf 15906250917) (lf 15906250917)) (node (lf 6510288969) (lf 140747555176470) (lf 6510288969) (lf 6510288969)) (lf 2072827)) (node (node (lf 10805715087) (lf 1026940572411920474) (lf 10805715087) (lf 10805715087)) (node (lf 135802102669463) (lf 1022425976594284558) (lf 135802102669463) (lf 135802102669463)) (node (lf 15101321377) (lf 7231979452087373643814) (lf 15101321377) (lf 15101321377)) (lf 3293461)) (node (node (lf 50031738707979) (lf 1080989262411497518) (lf 50031738707979) (lf 50031738707979)) (node (lf 1441185969646010416) (lf 124805710315558) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 893003) (lf 999920076709412932) (lf 893003) (lf 893003)) (lf 3473755)) (node (node (lf 15100813471) (lf 9298122885732774887482) (lf 15100813471) (lf 15100813471)) (node (lf 1663175) (lf 6493893502061884063756) (lf 1663175) (lf 1663175)) (lf 141303419314353) (lf 138549069406332))) (node (node (node (lf 79791760605869320014184452) (lf 1144052852743716988) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 91277957880799342247591950) (lf 8855473103149164445786) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 121510733439131) (lf 990882088712699936) (lf 121510733439131) (lf 121510733439131)) (lf 14093884496544902529118)) (node (node (lf 10403111059) (lf 1144040759793533030) (lf 10403111059) (lf 10403111059)) (node (lf 1515703) (lf 140752723279892) (lf 1515703) (lf 1515703)) (node (lf 1892579) (lf 140749300006960) (lf 1892579) (lf 1892579)) (lf 3260709)) (node (node (lf 120409073901723) (lf 9371783759039157452854) (lf 120409073901723) (lf 120409073901723)) (node (lf 1026930679425286276) (lf 1044959919931719728) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 1958091) (lf 3424615)) (node (node (lf 15369314469) (lf 9371972912422530613306) (lf 15369314469) (lf 15369314469)) (node (lf 16175079569) (lf 1153025967607234572) (lf 16175079569) (lf 16175079569)) (lf 2023651) (lf 837769595174993974)))) (node (node (node (node (lf 155655) (lf 1144016568860000314) (lf 155655) (lf 155655)) (node (lf 7046766631) (lf 1026943867054456908) (lf 7046766631) (lf 7046766631)) (node (lf 52232775721031) (lf 1153030365788028942) (lf 52232775721031) (lf 52232775721031)) (lf 2089207)) (node (node (lf 2885902347) (lf 1080963976731164726) (lf 2885902347) (lf 2885902347)) (node (lf 12550856883) (lf 9372081023002843512934) (lf 12550856883) (lf 12550856883)) (node (lf 140202833862875) (lf 1044923081459990560) (lf 140202833862875) (lf 140202833862875)) (lf 17248952545)) (node (node (lf 118209782145171) (lf 1080966172666970158) (lf 118209782145171) (lf 118209782145171)) (node (lf 4228341807) (lf 1022425977399590938) (lf 4228341807) (lf 4228341807)) (node (lf 131407277777063) (lf 972881979022753852) (lf 131407277777063) (lf 131407277777063)) (lf 3350935)) (node (node (lf 105014166282395) (lf 9298140897932261146678) (lf 105014166282395) (lf 105014166282395)) (node (lf 7047028807) (lf 138003474792510) (lf 7047028807) (lf 7047028807)) (lf 1957999) (lf 3252619))) (node (node (node (lf 1204363) (lf 1008926172358901850) (lf 1204363) (lf 1204363)) (node (lf 15637881001) (lf 8486484176279750525014) (lf 15637881001) (lf 15637881001)) (node (lf 118211661586583) (lf 1153025968144105492) (lf 118211661586583) (lf 118211661586583)) (lf 17248755897)) (node (node (lf 1215997189164187654) (lf 126454441230412) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 31339772698647) (lf 124809334849548) (lf 31339772698647) (lf 31339772698647)) (node (lf 17114587295) (lf 140748494700580) (lf 17114587295) (lf 17114587295)) (lf 3326217)) (node (node (lf 5972959257) (lf 1144031961552699438) (lf 5972959257) (lf 5972959257)) (node (lf 139650796044446) (lf 140752723378208) (lf 139650796044446) (lf 139650796044446)) (node (lf 132506789404841) (lf 1153029269497610302) (lf 132506789404841) (lf 132506789404841)) (lf 3375445)) (node (node (lf 122608365592727) (lf 981886979388571706) (lf 122608365592727) (lf 122608365592727)) (node (lf 6107521091) (lf 140754334302278) (lf 6107521091) (lf 6107521091)) (lf 13577312605488510992432) (lf 3506559))) (node (node (node (lf 188423) (lf 1135032459483644004) (lf 188423) (lf 188423)) (node (lf 129754184630436) (lf 9298239994716249522262) (lf 129754184630436) (lf 129754184630436)) (node (lf 14564384921) (lf 990900779739562006) (lf 14564384921) (lf 14564384921)) (lf 2072701)) (node (node (lf 11879456909) (lf 1144034162723766362) (lf 11879456909) (lf 11879456909)) (node (lf 135802505322647) (lf 140752723230734) (lf 135802505322647) (lf 135802505322647)) (node (lf 123709890961569) (lf 8191327237512327004198) (lf 123709890961569) (lf 123709890961569)) (lf 3277079)) (node (node (lf 10671579275) (lf 1135033558256893998) (lf 10671579275) (lf 10671579275)) (node (lf 4765294659) (lf 1022435873809694758) (lf 4765294659) (lf 4765294659)) (node (lf 909355) (lf 990910678565584966) (lf 909355) (lf 909355)) (lf 3375457)) (node (node (lf 3422904355) (lf 8486484160886587736122) (lf 3422904355) (lf 3422904355)) (node (lf 1630351) (lf 6789122472035066576908) (lf 1630351) (lf 1630351)) (lf 974965) (lf 100059182383111))) (node (node (node (lf 1384583) (lf 10603823150) (lf 1384583) (lf 1384583)) (node (lf 3288719401) (lf 9372081016405773746266) (lf 3288719401) (lf 3288719401)) (node (lf 9224371956933029675210) (lf 792721499374354464) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 115457101795695841518534718)) (node (node (lf 14161240211) (lf 837769590141796398) (lf 14161240211) (lf 14161240211)) (node (lf 1515673) (lf 124804636573718) (lf 1515673) (lf 1515673)) (node (lf 57731139018789) (lf 1153029268558086192) (lf 57731139018789) (lf 57731139018789)) (lf 3309863)) (node (node (lf 14832378011) (lf 1026920777310109750) (lf 14832378011) (lf 14832378011)) (node (lf 56630687899719) (lf 124806918275128) (lf 56630687899719) (lf 56630687899719)) (lf 2056395) (lf 3359083)) (node (node (lf 88858040197222780681601030) (lf 9298239979323086733370) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 745555) (lf 6493974567954688507918) (lf 745555) (lf 745555)) (lf 2056403) (lf 1035927978779656246)))) (node (node (node (node (lf 286731) (lf 139646433067013) (lf 286731) (lf 286731)) (node (lf 3825606697) (lf 1144037459110920268) (lf 3825606697) (lf 3825606697)) (node (lf 103367511432038939215151174) (lf 1153043559927758862) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 17114783975)) (node (node (lf 11476787339) (lf 963872585442574394) (lf 11476787339) (lf 11476787339)) (node (lf 12550824083) (lf 1022398488668962828) (lf 12550824083) (lf 12550824083)) (node (lf 17114603743) (lf 7969849211738563002400) (lf 17114603743) (lf 17114603743)) (lf 3227907)) (node (node (lf 7896026202252887867526) (lf 119852807847982) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 8523341871) (lf 1022408385615937568) (lf 8523341871) (lf 8523341871)) (node (lf 9076870068535266394278) (lf 140750642249788) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3522881)) (node (node (lf 122606352326807) (lf 9298167919530025418806) (lf 122606352326807) (lf 122606352326807)) (node (lf 13490512069) (lf 1022425980218163268) (lf 13490512069) (lf 13490512069)) (lf 8523735143) (lf 3375485))) (node (node (node (lf 1597587) (lf 1135026961791287386) (lf 1597587) (lf 1597587)) (node (lf 1532075) (lf 8412724221582542372950) (lf 1532075) (lf 1532075)) (node (lf 9076798002144061571270) (lf 720658407778156566) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 140753998905528)) (node (node (lf 1187857) (lf 981902377114878038) (lf 1187857) (lf 1187857)) (node (lf 93696104730988573316399126) (lf 1022398488803180558) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 193520556818520) (lf 7010555472807673069606) (lf 193520556818520) (lf 193520556818520)) (lf 3211535)) (node (node (lf 14563877015) (lf 1080983764853276718) (lf 14563877015) (lf 14563877015)) (node (lf 4228358177) (lf 1022424878559035428) (lf 4228358177) (lf 4228358177)) (node (lf 132506789388457) (lf 8191327250706466537534) (lf 132506789388457) (lf 132506789388457)) (lf 3424599)) (node (node (lf 8191210140627843104910) (lf 1080966172667117626) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1663115) (lf 140754334449752) (lf 1663115) (lf 1663115)) (lf 16175194345) (lf 10604306508))) (node (node (node (lf 1237127) (lf 1135033558995271782) (lf 1237127) (lf 1237127)) (node (lf 129754184581260) (lf 8486511200076538052698) (lf 129754184581260) (lf 129754184581260)) (node (lf 12765696389844703002698) (lf 140752253534230) (lf 12765696389844703002698) (lf 12765696389844703002698)) (lf 1711436586065690684)) (node (node (lf 1450129) (lf 1135030262003892320) (lf 1450129) (lf 1450129)) (node (lf 9076626847213796245654) (lf 1022413882368851988) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 17248821465) (lf 7231952435987167510576) (lf 17248821465) (lf 17248821465)) (lf 3277083)) (node (node (lf 14698111123) (lf 1144052852273938478) (lf 14698111123) (lf 14698111123)) (node (lf 14161600707) (lf 140754334040102) (lf 14161600707) (lf 14161600707)) (node (lf 109412288176133264657432618) (lf 999920078051590232) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3514795)) (node (node (lf 8338730055520019054755) (lf 8412724206189379584058) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14966907023) (lf 6789194529629104635916) (lf 14966907023) (lf 14966907023)) (lf 974947) (lf 117653515911175))) (node (node (node (lf 1384581) (lf 125354929586222) (lf 1384581) (lf 1384581)) (node (lf 7583703057) (lf 8855473106447699329120) (lf 7583703057) (lf 7583703057)) (node (lf 9224371956382669815962) (lf 8191147090228696973344) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 140204310257855)) (node (node (lf 1220755) (lf 1008906378532012078) (lf 1220755) (lf 1220755)) (node (lf 94905178124558541550665770) (lf 1022435872735952918) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 130307766132933) (lf 999920075367235632) (lf 130307766132933) (lf 130307766132933)) (lf 3440943)) (node (node (lf 10805747853) (lf 1144014369366573110) (lf 10805747853) (lf 10805747853)) (node (lf 12027736550504451858438) (lf 140754334187576) (lf 12027736550504451858438) (lf 12027736550504451858438)) (lf 7584194661) (lf 3285391)) (node (node (lf 127004935774371) (lf 1008923970718318668) (lf 127004935774371) (lf 127004935774371)) (node (lf 14430134419) (lf 747675607495917582) (lf 14430134419) (lf 14430134419)) (lf 1728691) (lf 1144014369970962486)))) (node (node (node (node (lf 548899) (lf 1008923973335646294) (lf 548899) (lf 548899)) (node (lf 11879653543) (lf 1080990361923141708) (lf 11879653543) (lf 11879653543)) (node (lf 119311441748119) (lf 7010483405318030360596) (lf 119311441748119) (lf 119311441748119)) (lf 16577781943)) (node (node (lf 1155085) (lf 1035930179480633402) (lf 1155085) (lf 1155085)) (node (lf 12416491669) (lf 1022407284762116108) (lf 12416491669) (lf 12416491669)) (node (lf 140202699612375) (lf 990899680899006496) (lf 140202699612375) (lf 140202699612375)) (lf 3514795)) (node (node (lf 1677910037) (lf 138546787221550) (lf 1677910037) (lf 1677910037)) (node (lf 69823216672815) (lf 137999447195680) (lf 69823216672815) (lf 69823216672815)) (node (lf 1908841) (lf 140751984590908) (lf 1908841) (lf 1908841)) (lf 3227975)) (node (node (lf 87421577519247) (lf 9298185933928534933558) (lf 87421577519247) (lf 87421577519247)) (node (lf 1646789) (lf 1044959921273897028) (lf 1646789) (lf 1646789)) (lf 17114734831) (lf 3473789))) (node (node (node (lf 172037) (lf 1080987064797626464) (lf 172037) (lf 172037)) (node (lf 11879669925) (lf 9371954913417183887446) (lf 11879669925) (lf 11879669925)) (node (lf 9076798002144061472918) (lf 1153018271696814102) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 1024123)) (node (node (lf 2214731789) (lf 1080981568917209174) (lf 2214731789) (lf 2214731789)) (node (lf 105015777091751) (lf 1022408384407977998) (lf 105015777091751) (lf 105015777091751)) (node (lf 141302345490653) (lf 8191183122324250886182) (lf 141302345490653) (lf 141302345490653)) (lf 3178773)) (node (node (lf 12416458905) (lf 1080987063388209198) (lf 12416458905) (lf 12416458905)) (node (lf 4094107697) (lf 140752723410980) (lf 4094107697) (lf 4094107697)) (node (lf 16175145129) (lf 1153043563148984382) (lf 16175145129) (lf 16175145129)) (lf 3342681)) (node (node (lf 6509830161) (lf 8265105217603160948794) (lf 6509830161) (lf 6509830161)) (node (lf 1495237412451287052) (lf 1044959923018727518) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 16175177961) (lf 126454441500774))) (node (node (node (lf 204807) (lf 1135039055815114759) (lf 204807) (lf 204807)) (node (lf 34637904994319) (lf 8486529214475047567450) (lf 34637904994319) (lf 34637904994319)) (node (lf 104576584825607806998102042) (lf 1153025968546758682) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 140754468946156)) (node (node (lf 1812127763) (lf 1135032461027147876) (lf 1812127763) (lf 1812127763)) (node (lf 3825655833) (lf 1022425976996937748) (lf 3825655833) (lf 3825655833)) (node (lf 9445746397716005191840) (lf 972874282441343024) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 3277089)) (node (node (lf 102815008776339) (lf 8412553067204515938358) (lf 102815008776339) (lf 102815008776339)) (node (lf 5167947843) (lf 855780692867924016) (lf 5167947843) (lf 5167947843)) (node (lf 1941707) (lf 140753059414120) (lf 1941707) (lf 1941707)) (lf 3457381)) (node (node (lf 1351843) (lf 9371954898024021098554) (lf 1351843) (lf 1351843)) (node (lf 1974497) (lf 828739301277106188) (lf 1974497) (lf 1974497)) (lf 811059) (lf 126452763508782))) (node (node (node (lf 1646737) (lf 139648580960302) (lf 1646737) (lf 1646737)) (node (lf 1466419) (lf 9372081019704308629600) (lf 1466419) (lf 1466419)) (node (lf 138553499295962) (lf 7010591498306157215776) (lf 138553499295962) (lf 138553499295962)) (lf 9408965512754617893054)) (node (node (lf 10256632912558071889926) (lf 1135007169977434158) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 1126004372998078634) (lf 140752723296278) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1044961022799544484) (lf 855785088431390776) (lf 1044961022799544484) (lf 1044961022799544484)) (lf 3473719)) (node (node (lf 87971266199692) (lf 8486466144289054965814) (lf 87971266199692) (lf 87971266199692)) (node (lf 14430036163) (lf 124809065988156) (lf 14430036163) (lf 14430036163)) (lf 7315693645) (lf 3457393)) (node (node (lf 1035920284480454790) (lf 1135024762163740748) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 7852466245) (lf 990888684574605326) (lf 7852466245) (lf 7852466245)) (lf 958565) (lf 1008908580172857402))))) (node (node (node (node (node (lf 155653) (lf 1080966174076698682) (lf 155653) (lf 155653)) (node (lf 2751782949) (lf 1080983764853276748) (lf 2751782949) (lf 2751782949)) (node (lf 1531287650483863572) (lf 990896381156114446) (lf 1531287650483863572) (lf 1531287650483863572)) (lf 7986798679)) (node (node (lf 1006739467) (lf 1008906382693105718) (lf 1006739467) (lf 1006739467)) (node (lf 1532083) (lf 9372081021903331885156) (lf 1532083) (lf 1532083)) (node (lf 69825364451415) (lf 972865486348320800) (lf 69825364451415) (lf 69825364451415)) (lf 17249067233)) (node (node (lf 118209782161559) (lf 1008908577555300398) (lf 118209782161559) (lf 118209782161559)) (node (lf 8389107771) (lf 124804905009178) (lf 8389107771) (lf 8389107771)) (node (lf 108203214782563847118798918) (lf 1153025970560024632) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3473723)) (node (node (lf 120957017686156) (lf 8412697182392592056374) (lf 120957017686156) (lf 120957017686156)) (node (lf 1646665) (lf 17181925436) (lf 1646665) (lf 1646665)) (lf 16980484325) (lf 3424627))) (node (node (node (lf 1138823) (lf 1135024762768031830) (lf 1138823) (lf 1138823)) (node (lf 15637749925) (lf 1144052852273938508) (lf 15637749925) (lf 15637749925)) (node (lf 119311441649815) (lf 140747420958740) (lf 119311441649815) (lf 119311441649815)) (lf 16577667257)) (node (node (lf 9961448974183116652550) (lf 119857371365452) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 12349374612) (lf 1022424876948422668) (lf 12349374612) (lf 12349374612)) (node (lf 17114587351) (lf 1153018272636338212) (lf 17114587351) (lf 17114587351)) (lf 3227913)) (node (node (lf 3825410069) (lf 1035945568885194798) (lf 3825410069) (lf 3825410069)) (node (lf 105015844192414) (lf 124809335013408) (lf 105015844192414) (lf 105015844192414)) (node (lf 132506789404901) (lf 140753058463804) (lf 132506789404901) (lf 132506789404901)) (lf 3391821)) (node (node (lf 122608365592731) (lf 9372026953419035902006) (lf 122608365592731) (lf 122608365592731)) (node (lf 15638143177) (lf 1022439174492110918) (lf 15638143177) (lf 15638143177)) (lf 1974385) (lf 3408255))) (node (node (node (lf 1351813) (lf 1035953267547095140) (lf 1351813) (lf 1351813)) (node (lf 15906250893) (lf 8855473100950141190230) (lf 15906250893) (lf 15906250893)) (node (lf 12691792317210438467608) (lf 990896381692985366) (lf 12691792317210438467608) (lf 12691792317210438467608)) (lf 2089211)) (node (node (lf 11879456911) (lf 1035947771666677850) (lf 11879456911) (lf 11879456911)) (node (lf 105015642841239) (lf 1022435872199081998) (lf 105015642841239) (lf 105015642841239)) (node (lf 141302345490593) (lf 8191210143922015158310) (lf 141302345490593) (lf 141302345490593)) (lf 3162391)) (node (node (lf 1270046982567772170) (lf 1135032458745249838) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 1441185969645944864) (lf 1022421580158320678) (lf 1441185969645944864) (lf 1441185969645944864)) (node (lf 892971) (lf 140752253911108) (lf 892971) (lf 892971)) (lf 3490139)) (node (node (lf 1008894837821472912) (lf 9371909862027747311674) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 1827019) (lf 1152999579327774732) (lf 1827019) (lf 1827019)) (lf 16175145137) (lf 139648581017726))) (node (node (node (lf 1106053) (lf 1144052852877934716) (lf 1106053) (lf 1106053)) (node (lf 91277957943850287122169870) (lf 9298194960918998990938) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 121510733373595) (lf 6494001599448057430048) (lf 121510733373595) (lf 121510733373595)) (lf 14093884496544902529086)) (node (node (lf 12013723795) (lf 1135039058096914544) (lf 12013723795) (lf 12013723795)) (node (lf 12416639145) (lf 1022401787874983958) (lf 12416639145) (lf 12416639145)) (node (lf 1859779) (lf 990896383437815856) (lf 1859779) (lf 1859779)) (lf 3309861)) (node (node (lf 120409073868939) (lf 963870381587398710) (lf 120409073868939) (lf 120409073868939)) (node (lf 125357547602052) (lf 140749300326448) (lf 125357547602052) (lf 125357547602052)) (lf 1958059) (lf 3457383)) (node (node (lf 1876133) (lf 8855473085556978401338) (lf 1876133) (lf 1876133)) (node (lf 131956429357200) (lf 140752253452300) (lf 131956429357200) (lf 131956429357200)) (lf 2023635) (lf 837769595309211702)))) (node (node (node (node (lf 286727) (lf 1144016568994218042) (lf 286727) (lf 286727)) (node (lf 3288670245) (lf 1035951066443415628) (lf 3288670245) (lf 3288670245)) (node (lf 52232775720983) (lf 990910674807488526) (lf 52232775720983) (lf 52232775720983)) (lf 2023655)) (node (node (lf 9597722763) (lf 1135007172259708982) (lf 9597722763) (lf 9597722763)) (node (lf 12282388643) (lf 9372081028500401651824) (lf 12282388643) (lf 12282388643)) (node (lf 123710025195679) (lf 140748226265120) (lf 123710025195679) (lf 123710025195679)) (lf 1157564759124345056)) (node (node (lf 118209782210711) (lf 1135009369000722478) (lf 118209782210711) (lf 118209782210711)) (node (lf 8523341883) (lf 124809334964250) (lf 8523341883) (lf 8523341883)) (node (lf 128108608413863) (lf 120959030247484) (lf 128108608413863) (lf 128108608413863)) (lf 3375425)) (node (node (lf 122606352326811) (lf 9371927874227233570870) (lf 122606352326811) (lf 122606352326811)) (node (lf 5973286981) (lf 140750239850558) (lf 5973286981) (lf 5973286981)) (lf 7584211047) (lf 3449251))) (node (node (node (lf 1335435) (lf 1026940570868416602) (lf 1335435) (lf 1335435)) (node (lf 1400875) (lf 8855419057754612645974) (lf 1400875) (lf 1400875)) (node (lf 122609976533143) (lf 8191327227616722354196) (lf 122609976533143) (lf 122609976533143)) (lf 15638143161)) (node (node (lf 10671497359) (lf 131951999451212) (lf 10671497359) (lf 10671497359)) (node (lf 34638307581975) (lf 1022439170599796748) (lf 34638307581975) (lf 34638307581975)) (node (lf 9371954918371161194654) (lf 1153025969217847332) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 3195149)) (node (node (lf 10268893333) (lf 1008926169741606958) (lf 10268893333) (lf 10268893333)) (node (lf 139650796011678) (lf 140754333990944) (lf 139650796011678) (lf 139650796011678)) (node (lf 15638257865) (lf 990900782423916606) (lf 15638257865) (lf 15638257865)) (lf 3424597)) (node (node (lf 122608365592719) (lf 1008908577555447866) (lf 122608365592719) (lf 122608365592719)) (node (lf 6107521035) (lf 124809335472216) (lf 6107521035) (lf 6107521035)) (lf 1657386792662171696) (lf 3539327))) (node (node (node (lf 319495) (lf 1144039658604183652) (lf 319495) (lf 319495)) (node (lf 1062946280492531852) (lf 9372026971011221946454) (lf 1062946280492531852) (lf 1062946280492531852)) (node (lf 1008925627905540248) (lf 990910675344359446) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 1711436586065756268)) (node (node (lf 1187981) (lf 1026943870946803808) (lf 1187981) (lf 1187981)) (node (lf 135801968320663) (lf 140754333843470) (lf 135801968320663) (lf 135801968320663)) (node (lf 17248821469) (lf 140752253665318) (lf 17248821469) (lf 17248821469)) (lf 3326231)) (node (node (lf 12550660251) (lf 1144040757645852718) (lf 12550660251) (lf 12550660251)) (node (lf 13356277955) (lf 1022439172344627238) (lf 13356277955) (lf 13356277955)) (node (lf 811083) (lf 8191327255104513048646) (lf 811083) (lf 811083)) (lf 3408225)) (node (node (lf 11208532131) (lf 8855419042361449857082) (lf 11208532131) (lf 11208532131)) (node (lf 1826959) (lf 720652910220017676) (lf 1826959) (lf 1826959)) (lf 958563) (lf 100064618266670))) (node (node (node (lf 1646727) (lf 117658348077102) (lf 1646727) (lf 1646727)) (node (lf 3288719377) (lf 8855464099248444571744) (lf 3288719377) (lf 3288719377)) (node (lf 9224371956933029675162) (lf 7010555469509138186272) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 141304358953151)) (node (node (lf 7748434236364146507923) (lf 100060658843694) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1531963) (lf 1022421579084578838) (lf 1531963) (lf 1531963)) (node (lf 107598678076773038304280644) (lf 1153030368069730352) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3326247)) (node (node (lf 10403094669) (lf 1035927976699068470) (lf 10403094669) (lf 10403094669)) (node (lf 12027664485213765386246) (lf 1022424879901212728) (lf 12027664485213765386246) (lf 12027664485213765386246)) (lf 2056363) (lf 3391851)) (node (node (lf 88859811084653856798556166) (lf 9372026955618059157562) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 6107619411) (lf 720654009731645454) (lf 6107619411) (lf 6107619411)) (lf 2056371) (lf 1035927978913873974)))) (node (node (node (node (lf 548875) (lf 139646433067015) (lf 548875) (lf 548875)) (node (lf 7046832169) (lf 1080989262411497548) (lf 7046832169) (lf 7046832169)) (node (lf 103367511432038939215151126) (lf 1153049057485979662) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 17114783959)) (node (node (lf 13624270987) (lf 981886983952089146) (lf 13624270987) (lf 13624270987)) (node (lf 12416606373) (lf 1022399588180606988) (lf 12416606373) (lf 12416606373)) (node (lf 15101321375) (lf 990896382364074016) (lf 15101321375) (lf 15101321375)) (lf 3260675)) (node (node (lf 7896026205551489900678) (lf 123151745384494) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 34638576148527) (lf 1022413883174158368) (lf 34638576148527) (lf 34638576148527)) (node (lf 8781695141208057757862) (lf 120959567183932) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3547567)) (node (node (lf 105014166282383) (lf 9371954895824997842998) (lf 105014166282383) (lf 105014166282383)) (node (lf 1646791) (lf 1022435875822960708) (lf 1646791) (lf 1646791)) (lf 7449927727) (lf 3391869))) (node (node (node (lf 1597603) (lf 1135026961925505114) (lf 1597603) (lf 1597603)) (node (lf 1400971) (lf 8486511197877514797142) (lf 1400971) (lf 1400971)) (node (lf 8191327264458147414166) (lf 7010483406417541988374) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 135255501242552)) (node (node (lf 1140973581) (lf 1008923974879150166) (lf 1140973581) (lf 1140973581)) (node (lf 105015777091763) (lf 1022399588314824718) (lf 105015777091763) (lf 105015777091763)) (node (lf 1585320401457315872) (lf 8191147093527231856678) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3244303)) (node (node (lf 10805780629) (lf 1135026961187029038) (lf 10805780629) (lf 10805780629)) (node (lf 4228325425) (lf 1022425978070679588) (lf 4228325425) (lf 4228325425)) (node (lf 15638241481) (lf 1153040264614051902) (lf 15638241481) (lf 15638241481)) (lf 3178841)) (node (node (lf 8191210140627843072142) (lf 1135009369000869946) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 14698504387) (lf 124809469722718) (lf 14698504387) (lf 14698504387)) (lf 17248952559) (lf 117658348478550))) (node (node (node (lf 1368199) (lf 1144040758115811430) (lf 1368199) (lf 1368199)) (node (lf 34637904994347) (lf 8855446081551400173658) (lf 34637904994347) (lf 34637904994347)) (node (lf 12765696389844703002650) (lf 1153018271965249562) (lf 12765696389844703002650) (lf 12765696389844703002650)) (lf 14020088513050675347516)) (node (node (lf 1204243) (lf 1144037461258649696) (lf 1204243) (lf 1204243)) (node (lf 9076653868811560468630) (lf 124804502355988) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15101272225) (lf 990893084902883376) (lf 15101272225) (lf 15101272225)) (lf 3178785)) (node (node (lf 12550627467) (lf 837769591349788726) (lf 12550627467) (lf 12550627467)) (node (lf 14161633475) (lf 1022418282294476848) (lf 14161633475) (lf 14161633475)) (node (lf 1958125) (lf 140752254074968) (lf 1958125) (lf 1958125)) (lf 3375461)) (node (node (lf 1351717) (lf 8486511182484352008250) (lf 1351717) (lf 1351717)) (node (lf 1071978770662473870) (lf 792710504258076684) (lf 1071978770662473870) (lf 1071978770662473870)) (lf 974931) (lf 117656804573230))) (node (node (node (lf 1646725) (lf 126454441230382) (lf 1646725) (lf 1646725)) (node (lf 16174686377) (lf 9298194964217533874272) (lf 16174686377) (lf 16174686377)) (node (lf 15101305051) (lf 8560081971703559094304) (lf 15101305051) (lf 15101305051)) (lf 9445881521099734106334)) (node (node (lf 1253525) (lf 1026920777309929518) (lf 1253525) (lf 1253525)) (node (lf 94905178124558541550665754) (lf 124809334931478) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 128108474179749) (lf 140752253747248) (lf 128108474179749) (lf 128108474179749)) (lf 3457327)) (node (node (lf 14832378005) (lf 8043744286519220420662) (lf 14832378005) (lf 14832378005)) (node (lf 118210990497987) (lf 124807320944700) (lf 118210990497987) (lf 118210990497987)) (lf 8389533805) (lf 3375473)) (node (node (lf 127005875314855) (lf 1026938369496236108) (lf 127005875314855) (lf 127005875314855)) (node (lf 14698569923) (lf 1153012773601722382) (lf 14698569923) (lf 14698569923)) (lf 1126035161941164210) (lf 102263641702458)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1026938371845161046) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12416524455) (lf 1135033558256894028) (lf 12416524455) (lf 12416524455)) (node (lf 122610110881991) (lf 792714902304587796) (lf 122610110881991) (lf 122610110881991)) (lf 16577650871)) (node (node (lf 1206973497100812292) (lf 1080966175754420282) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 12349489316) (lf 1022408384273760268) (lf 12349489316) (lf 12349489316)) (node (lf 122610245099679) (lf 999920074293493792) (lf 122610245099679) (lf 122610245099679)) (lf 3547567)) (node (node (lf 2214797335) (lf 139646433067054) (lf 2214797335) (lf 2214797335)) (node (lf 105015911309471) (lf 1130507970812559392) (lf 105015911309471) (lf 105015911309471)) (node (lf 62129454243941) (lf 122060555403324) (lf 62129454243941) (lf 62129454243941)) (lf 3260743)) (node (node (lf 105014032031895) (lf 9371972910223507357750) (lf 105014032031895) (lf 105014032031895)) (node (lf 14564270277) (lf 140752723673156) (lf 14564270277) (lf 14564270277)) (lf 1974511) (lf 3506557))) (node (node (node (lf 303109) (lf 1080987064931844192) (lf 303109) (lf 303109)) (node (lf 11879669901) (lf 8486529212276024311894) (lf 11879669901) (lf 11879669901)) (node (lf 9076798001593970114710) (lf 855766396733718550) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 1040507)) (node (node (lf 3288473613) (lf 1135024764445753430) (lf 3288473613) (lf 3288473613)) (node (lf 105015777091735) (lf 1022413881966198798) (lf 105015777091735) (lf 105015777091735)) (node (lf 15101321433) (lf 855775192826740774) (lf 15101321433) (lf 15101321433)) (lf 3195157)) (node (node (lf 14563942553) (lf 1135030259721961518) (lf 14563942553) (lf 14563942553)) (node (lf 4094107681) (lf 140754334023716) (lf 4094107681) (lf 4094107681)) (node (lf 8855486620552901755048) (lf 1153049060707205182) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3359067)) (node (node (lf 1297089471455625232) (lf 8412679170193105797178) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 1495254455082893324) (lf 140753059471464) (lf 1495254455082893324) (lf 1495254455082893324)) (lf 17248952557) (lf 131951999623280))) (node (node (node (lf 204817) (lf 1135039056553410672) (lf 204817) (lf 204817)) (node (lf 34637770743823) (lf 8855464095949909688410) (lf 34637770743823) (lf 34637770743823)) (node (lf 122610379350227) (lf 990910675612794906) (lf 122610379350227) (lf 122610379350227)) (lf 140754468946140)) (node (node (lf 3422773267) (lf 1144039660281905252) (lf 3422773267) (lf 3422773267)) (node (lf 1405154423445192728) (lf 1022435872601735188) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 827491) (lf 120958090706992) (lf 827491) (lf 827491)) (lf 3178789)) (node (node (lf 120407194820755) (lf 8486340043499488362550) (lf 120407194820755) (lf 120407194820755)) (node (lf 5167980613) (lf 1022424879364341808) (lf 5167980613) (lf 5167980613)) (lf 1941675) (lf 3506533)) (node (node (lf 15369281699) (lf 8486529196882861523002) (lf 15369281699) (lf 15369281699)) (node (lf 1843345) (lf 855760899175579660) (lf 1843345) (lf 1843345)) (lf 679987) (lf 138547525812270))) (node (node (node (lf 1384601) (lf 837769596852715574) (lf 1384601) (lf 1384601)) (node (lf 3959873587) (lf 9298194966416557129828) (lf 3959873587) (lf 3959873587)) (node (lf 1826911) (lf 990893083829141536) (lf 1826911) (lf 1826911)) (lf 17249067261)) (node (node (lf 10256777027746147745798) (lf 1144014369366392878) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 1126004372998078618) (lf 140754333909014) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1062975421309026468) (lf 120958627577912) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3277113)) (node (node (lf 990879889287708812) (lf 8855401025763917086774) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 15503777987) (lf 15235514428) (lf 15503777987) (lf 15503777987)) (lf 8389501005) (lf 3482023)) (node (node (lf 8486322021408760414342) (lf 1144031961552699468) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 5973254165) (lf 1153018271159943182) (lf 5973254165) (lf 5973254165)) (lf 2023543) (lf 1026922978548154426))))) (node (node (node (node (node (lf 548869) (lf 1080966174210916410) (lf 548869) (lf 548869)) (node (lf 3288670247) (lf 1135026961187029068) (lf 3288670247) (lf 3288670247)) (node (lf 1531287650886516756) (lf 1153025967741452302) (lf 1531287650886516756) (lf 1531287650886516756)) (lf 7986798647)) (node (node (lf 1812045835) (lf 1026920781202620470) (lf 1812045835) (lf 1812045835)) (node (lf 1466531) (lf 9298240003512342544486) (lf 1466531) (lf 1466531)) (node (lf 123710025195735) (lf 120957016965152) (lf 123710025195735) (lf 123710025195735)) (lf 17249050865)) (node (node (lf 100615985488019) (lf 1026922976333217838) (lf 100615985488019) (lf 100615985488019)) (node (lf 1564735) (lf 1022421579353014298) (lf 1564735) (lf 1564735)) (node (lf 108203214782563847118798886) (lf 140752253812792) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3506491)) (node (node (lf 88521357615255) (lf 8486484158687564480566) (lf 88521357615255) (lf 88521357615255)) (node (lf 4899528773) (lf 1022424880303865918) (lf 4899528773) (lf 4899528773)) (lf 1941733) (lf 3473779))) (node (node (node (lf 1204359) (lf 1135024762902249558) (lf 1204359) (lf 1204359)) (node (lf 12416589993) (lf 8265123247394833252438) (lf 12416589993) (lf 12416589993)) (node (lf 135804250415255) (lf 990896381558767636) (lf 135804250415255) (lf 135804250415255)) (lf 17248887001)) (node (node (lf 1215980696489771014) (lf 123155906297932) (lf 1215980696489771014) (lf 1215980696489771014)) (node (lf 1499191) (lf 1022425976460066828) (lf 1499191) (lf 1499191)) (node (lf 14967038111) (lf 855774093315112996) (lf 14967038111) (lf 14967038111)) (lf 3260681)) (node (node (lf 5972893717) (lf 1080981565829988398) (lf 5972893717) (lf 5972893717)) (node (lf 139650796044470) (lf 1022439171941974048) (lf 139650796044470) (lf 139650796044470)) (node (lf 15638257893) (lf 990899682912272446) (lf 15638257893) (lf 15638257893)) (lf 3457357)) (node (node (lf 105014031999119) (lf 9372080996614564446262) (lf 105014031999119) (lf 105014031999119)) (node (lf 1663051) (lf 1044959921408114758) (lf 1663051) (lf 1663051)) (lf 1657386792662171752) (lf 3441023))) (node (node (node (lf 1613957) (lf 1035953267681312868) (lf 1613957) (lf 1613957)) (node (lf 15906152589) (lf 9298194958719975735382) (lf 15906152589) (lf 15906152589)) (node (lf 15101272279) (lf 1153025968278323222) (lf 15101272279) (lf 15101272279)) (lf 2056411)) (node (node (lf 1187983) (lf 1080983767940464730) (lf 1187983) (lf 1187983)) (node (lf 100617327796375) (lf 124809334865934) (lf 100617327796375) (lf 100617327796375)) (node (lf 15101305049) (lf 1153025969352065062) (lf 15101305049) (lf 15101305049)) (lf 3211543)) (node (node (lf 1270064574753816586) (lf 1144039658134208558) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 1441185969377509408) (lf 1022424878693253158) (lf 1441185969377509408) (lf 1441185969377509408)) (node (lf 909411) (lf 8560289157077627813956) (lf 909411) (lf 909411)) (lf 3539291)) (node (node (lf 1335331) (lf 8265123232001670463546) (lf 1335331) (lf 1335331)) (node (lf 1663119) (lf 5903624713299868942348) (lf 1663119) (lf 1663119)) (lf 17248952497) (lf 139648581034110))) (node (node (node (lf 1187975) (lf 100066161770542) (lf 1187975) (lf 1187975)) (node (lf 91277957943849737030778894) (lf 9298239996915272777818) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 122610245066955) (lf 747685503100567584) (lf 122610245066955) (lf 122610245066955)) (lf 14093884496544902398014)) (node (node (lf 14161207443) (lf 1144046257351671920) (lf 14161207443) (lf 14161207443)) (node (lf 12416639129) (lf 1022405086409916438) (lf 12416639129) (lf 12416639129)) (node (lf 1859747) (lf 1153025970023153712) (lf 1859747) (lf 1859747)) (lf 3162407)) (node (node (lf 10805797013) (lf 981884780365316150) (lf 10805797013) (lf 10805797013)) (node (lf 125357748953220) (lf 140752723509296) (lf 125357748953220) (lf 125357748953220)) (lf 1859787) (lf 3228009)) (node (node (lf 1368103) (lf 9298194943326812946490) (lf 1368103) (lf 1368103)) (node (lf 1728595) (lf 1153002877996924942) (lf 1728595) (lf 1728595)) (lf 2023603) (lf 100064618446902)))) (node (node (node (node (lf 548871) (lf 117656804573260) (lf 548871) (lf 548871)) (node (lf 3825541157) (lf 1080987063388209228) (lf 3825541157) (lf 3825541157)) (node (lf 48934106488855) (lf 1153040261392826382) (lf 48934106488855) (lf 48934106488855)) (lf 2023639)) (node (node (lf 10403029131) (lf 1144014371514466358) (lf 10403029131) (lf 10403029131)) (node (lf 12282388627) (lf 17181925475) (lf 12282388627) (lf 12282388627)) (node (lf 15101321431) (lf 7231979448788838760480) (lf 15101321431) (lf 15101321431)) (lf 3162371)) (node (node (lf 6715326495144419672198) (lf 1144016568389681198) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 4228309039) (lf 1022439171539320858) (lf 4228309039) (lf 4228309039)) (node (lf 135805189808295) (lf 1044939574134423612) (lf 135805189808295) (lf 135805189808295)) (lf 3408193)) (node (node (lf 88521357582479) (lf 8412724203990356328502) (lf 88521357582479) (lf 88521357582479)) (node (lf 7047028805) (lf 140752723623998) (lf 7047028805) (lf 7047028805)) (lf 8523751535) (lf 3187075))) (node (node (node (lf 1597579) (lf 1035947770123173978) (lf 1597579) (lf 1597579)) (node (lf 3959808043) (lf 9298140915524447191126) (lf 3959808043) (lf 3959808043)) (node (lf 135804653068439) (lf 140752253517844) (lf 135804653068439) (lf 135804653068439)) (lf 140753999036632)) (node (node (lf 10671480971) (lf 138549069316172) (lf 10671480971) (lf 10671480971)) (node (lf 93696104730989123407855654) (lf 1044959917515800588) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1843297) (lf 8191327236412815376420) (lf 1843297) (lf 1843297)) (lf 3244301)) (node (node (lf 10805780631) (lf 1026940568519524398) (lf 10805780631) (lf 10805780631)) (node (lf 4228358201) (lf 1022408385884373028) (lf 4228358201) (lf 4228358201)) (node (lf 15638257833) (lf 1153030369009254462) (lf 15638257833) (lf 15638257833)) (lf 3473749)) (node (node (lf 8191075032088930599054) (lf 1026922976333365306) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1663171) (lf 1022439175700070488) (lf 1663171) (lf 1663171)) (lf 1657386792662138928) (lf 10604306478))) (node (node (node (lf 581639) (lf 1144039658738401380) (lf 581639) (lf 581639)) (node (lf 129754184630412) (lf 9372081014206750490710) (lf 129754184630412) (lf 129754184630412)) (node (lf 1794139) (lf 8191327228716233981974) (lf 1794139) (lf 1794139)) (lf 14020088513050675347516)) (node (node (lf 11879587985) (lf 1035951070201561184) (lf 11879587985) (lf 11879587985)) (node (lf 9076653869361651925158) (lf 1022405086275698708) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15101304993) (lf 828759092486406192) (lf 15101304993) (lf 15101304993)) (lf 3195163)) (node (node (lf 14698143899) (lf 1135039055815114798) (lf 14698143899) (lf 14698143899)) (node (lf 13624713411) (lf 1044959919260631078) (lf 13624713411) (lf 13624713411)) (node (lf 811051) (lf 999920076843630662) (lf 811051) (lf 811051)) (lf 3473761)) (node (node (lf 11476983971) (lf 9298140900131284402234) (lf 11476983971) (lf 11476983971)) (node (lf 1958031) (lf 7010483400919983849484) (lf 1958031) (lf 1958031)) (lf 958547) (lf 102263507337262))) (node (node (node (lf 1187973) (lf 119857371365422) (lf 1187973) (lf 1187973)) (node (lf 7583703087) (lf 9298185957018279116896) (lf 7583703087) (lf 7583703087)) (node (lf 9224371956933029609626) (lf 7969786161343779700768) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 141304358887615)) (node (node (lf 1220629) (lf 963870381587218478) (lf 1220629) (lf 1220629)) (node (lf 34638710399003) (lf 1022424877619511318) (lf 34638710399003) (lf 34638710399003)) (node (lf 107598678076773038304280612) (lf 990910677089189936) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3359023)) (node (node (lf 14832328853) (lf 1080963973643862070) (lf 14832328853) (lf 14832328853)) (node (lf 12027736542807803314182) (lf 1044959920468590648) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 1663147) (lf 3457387)) (node (node (lf 88859811120682653817520134) (lf 9372080998813587701818) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 14698602707) (lf 1153009475066789902) (lf 14698602707) (lf 14698602707)) (lf 1859795) (lf 1135007170716205110)))) (node (node (node (node (lf 286739) (lf 139647037456460) (lf 286739) (lf 286739)) (node (lf 7046897705) (lf 1135032458745249868) (lf 7046897705) (lf 7046897705)) (node (lf 122610110882003) (lf 6493974571253223391252) (lf 122610110882003) (lf 122610110882003)) (lf 17114783927)) (node (node (lf 13624369291) (lf 1008908581716361274) (lf 13624369291) (lf 13624369291)) (node (lf 12416606357) (lf 1022401787203895308) (lf 12416606357) (lf 12416606357)) (node (lf 140202833862815) (lf 8560145022098342395936) (lf 140202833862815) (lf 140202833862815)) (lf 3416479)) (node (node (lf 7896026205551422750854) (lf 126450682921006) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 69823216705591) (lf 1022418281220735008) (lf 69823216705591) (lf 69823216705591)) (node (lf 9076843046387410583718) (lf 140750776483900) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3162439)) (node (node (lf 122606352326799) (lf 8486529194683838267446) (lf 122606352326799) (lf 122606352326799)) (node (lf 14564270279) (lf 124809335308356) (lf 14564270279) (lf 14564270279)) (lf 8523735087) (lf 3416479))) (node (node (node (lf 7158066364012550996100) (lf 1144034161180262490) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12550758563) (lf 8855446079352376918102) (lf 12550758563) (lf 12550758563)) (node (lf 9076798002144061571222) (lf 792716001816215574) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 140753059381432)) (node (node (lf 2214731791) (lf 1026938373388664918) (lf 2214731791) (lf 2214731791)) (node (lf 101717107957927) (lf 1022405085873045518) (lf 101717107957927) (lf 101717107957927)) (node (lf 193520556769312) (lf 1153018272770555942) (lf 193520556769312) (lf 193520556769312)) (lf 3260687)) (node (node (lf 12416393365) (lf 1144034160575987758) (lf 12416393365) (lf 12416393365)) (node (lf 4228325409) (lf 1022439172210409508) (lf 4228325409) (lf 4228325409)) (node (lf 15638241449) (lf 999920076306759742) (lf 15638241449) (lf 15638241449)) (lf 3227993)) (node (node (lf 8191210140077751713934) (lf 1144016568389828666) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 14698504331) (lf 17181728988) (lf 14698504331) (lf 14698504331)) (lf 141303419363505) (lf 119857371734106))) (node (node (node (lf 1630343) (lf 1144040758250029158) (lf 1630343) (lf 1630343)) (node (lf 34637904994343) (lf 9298167939321234718810) (lf 34637904994343) (lf 34637904994343)) (node (lf 12765696389844702937114) (lf 120956614311962) (lf 12765696389844702937114) (lf 12765696389844702937114)) (lf 1711436585663037500)) (node (node (lf 1543675923) (lf 1035953269224816740) (lf 1543675923) (lf 1543675923)) (node (lf 1515577) (lf 1022421578950361108) (lf 1515577) (lf 1515577)) (node (lf 141302345441441) (lf 1153022671488221232) (lf 141302345441441) (lf 141302345441441)) (lf 3211553)) (node (node (lf 14698111115) (lf 8043618185729653817398) (lf 14698111115) (lf 14698111115)) (node (lf 8338874188302428700867) (lf 124806381404208) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1941731) (lf 8560289168072744091736) (lf 1941731) (lf 1941731)) (lf 3391845)) (node (node (lf 1315073083908046852) (lf 8855446063959214129210) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 1843401) (lf 990888684440387596) (lf 1843401) (lf 1843401)) (lf 974899) (lf 119855827861550))) (node (node (node (lf 1253521) (lf 131951999451182) (lf 1253521) (lf 1253521)) (node (lf 16174686353) (lf 9298240000213807661152) (lf 16174686353) (lf 16174686353)) (node (lf 16980353243) (lf 1153018272367902752) (lf 16980353243) (lf 16980353243)) (lf 9445881521099734106302)) (node (node (lf 1237015) (lf 1035927976698888238) (lf 1237015) (lf 1237015)) (node (lf 94905178124558541550600218) (lf 1022439171270885398) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1062977070778040516) (lf 1153043562209460272) (lf 1062977070778040516) (lf 1062977070778040516)) (lf 3408183)) (node (node (lf 14832377997) (lf 8265105215404137693238) (lf 14832377997) (lf 14832377997)) (node (lf 14430052551) (lf 138001460478012) (lf 14430052551) (lf 14430052551)) (lf 7584194637) (lf 3408241)) (node (node (lf 127005875298467) (lf 1035945568885194828) (lf 127005875298467) (lf 127005875298467)) (node (lf 14698569875) (lf 6789194530728616263694) (lf 14698569875) (lf 14698569875)) (lf 8389566565) (lf 963872583899070522)))) (node (node (node (node (lf 1138821) (lf 1035945570965700694) (lf 1138821) (lf 1138821)) (node (lf 15637749927) (lf 1144040757645852748) (lf 15637749927) (lf 15637749927)) (node (lf 135804653084887) (lf 990888684977258516) (lf 135804653084887) (lf 135804653084887)) (lf 17249001657)) (node (node (lf 1155211) (lf 1135009371282964538) (lf 1155211) (lf 1155211)) (node (lf 12349489300) (lf 1022413881831981068) (lf 12349489300) (lf 12349489300)) (node (lf 17114587355) (lf 140752253616160) (lf 17114587355) (lf 17114587355)) (lf 3383707)) (node (node (lf 3825410071) (lf 981902372551442478) (lf 3825410071) (lf 3825410071)) (node (lf 140200551866551) (lf 1022424878290599968) (lf 140200551866551) (lf 140200551866551)) (node (lf 62129454227529) (lf 127558113624124) (lf 62129454227529) (lf 62129454227529)) (lf 3293511)) (node (node (lf 122606218076311) (lf 8855473083357955145782) (lf 122606218076311) (lf 122606218076311)) (node (lf 15638012101) (lf 140754334285892) (lf 15638012101) (lf 15638012101)) (lf 17114718439) (lf 3539325))) (node (node (node (lf 565253) (lf 1135030260326170720) (lf 565253) (lf 565253)) (node (lf 11476967565) (lf 8855464093750886432854) (lf 11476967565) (lf 11476967565)) (node (lf 1777753) (lf 972859988790181910) (lf 1777753) (lf 1777753)) (lf 1007707)) (node (node (lf 3288604689) (lf 1144031963700510806) (lf 3288604689) (lf 3288604689)) (node (lf 135802505339063) (lf 1022418280012775438) (lf 135802505339063) (lf 135802505339063)) (node (lf 123710025179297) (lf 120957419618342) (lf 123710025179297) (lf 123710025179297)) (lf 3227925)) (node (node (lf 14564139161) (lf 1144037459110920238) (lf 14564139161) (lf 14564139161)) (node (lf 4094042145) (lf 1022413883576811558) (lf 4094042145) (lf 4094042145)) (node (lf 909421) (lf 8191246189211708604484) (lf 909421) (lf 909421)) (lf 3391835)) (node (node (lf 10805829785) (lf 8486466146488078221370) (lf 10805829785) (lf 10805829785)) (node (lf 12249124496039062568972) (lf 140754334580840) (lf 12249124496039062568972) (lf 12249124496039062568972)) (lf 16175177905) (lf 131951999639664))) (node (node (node (lf 335889) (lf 1144046255673950320) (lf 335889) (lf 335889)) (node (lf 34637770711055) (lf 9298185953719744233562) (lf 34637770711055) (lf 34637770711055)) (node (lf 122610379350171) (lf 140752253567002) (lf 122610379350171) (lf 122610379350171)) (lf 139105000063196)) (node (node (lf 10134659219) (lf 1080990365010231398) (lf 10134659219) (lf 10134659219)) (node (lf 12416639145) (lf 124809334915092) (lf 12416639145) (lf 12416639145)) (node (lf 843875) (lf 999895880608219184) (lf 843875) (lf 843875)) (lf 3195173)) (node (node (lf 102815008776331) (lf 8855274924974350483510) (lf 102815008776331) (lf 102815008776331)) (node (lf 6778626117) (lf 1022435874480783408) (lf 6778626117) (lf 6778626117)) (lf 1958115) (lf 3359079)) (node (node (lf 15369281699) (lf 8855464078357723643962) (lf 15369281699) (lf 15369281699)) (node (lf 1974417) (lf 140746884087820) (lf 1974417) (lf 1974417)) (lf 111830139851395718072385586) (lf 139646903238702))) (node (node (node (lf 1646745) (lf 100066161950774) (lf 1646745) (lf 1646745)) (node (lf 3691405347) (lf 9371981942711529554020) (lf 3691405347) (lf 3691405347)) (node (lf 53332690034775) (lf 1153022670414479392) (lf 53332690034775) (lf 53332690034775)) (lf 141304359002353)) (node (node (lf 84023517546404981246148614) (lf 102259682132014) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1126004372998013082) (lf 1022405086678351898) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1892455) (lf 140749836877880) (lf 1892455) (lf 1892455)) (lf 3359035)) (node (node (lf 120957017735316) (lf 9298122883533751631926) (lf 120957017735316) (lf 120957017735316)) (node (lf 127008023044291) (lf 16846127164) (lf 127008023044291) (lf 127008023044291)) (lf 16175177957) (lf 3506545)) (node (node (lf 1035927981128999046) (lf 1008926169741606988) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 1531287650886631492) (lf 1153022669206519822) (lf 1531287650886631492) (lf 1531287650886631492)) (lf 8523800679) (lf 1026922978682372154))))) (node (node (node (node (node (lf 90119) (lf 1135009369739460666) (lf 90119) (lf 90119)) (node (lf 3825541159) (lf 1144034160575987788) (lf 3825541159) (lf 3825541159)) (node (lf 1761367) (lf 1153029266276384782) (lf 1761367) (lf 1761367)) (lf 7986667575)) (node (node (lf 1812062219) (lf 1035927980457377846) (lf 1812062219) (lf 1812062219)) (node (lf 1466515) (lf 9372026979807314968678) (lf 1466515) (lf 1466515)) (node (lf 15101321435) (lf 999887084515196960) (lf 15101321435) (lf 15101321435)) (lf 17249050849)) (node (node (lf 118208171532435) (lf 1035930175722176558) (lf 118208171532435) (lf 118208171532435)) (node (lf 4228341815) (lf 1022424877887946778) (lf 4228341815) (lf 4228341815)) (node (lf 108203214782563297027211302) (lf 891817184522125372) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3522875)) (node (node (lf 88521357615247) (lf 8855419040162426601526) (lf 88521357615247) (lf 88521357615247)) (node (lf 5973286983) (lf 1022435875420307518) (lf 5973286983) (lf 5973286983)) (lf 2072813) (lf 3506547))) (node (node (node (lf 1597575) (lf 1144031962157006934) (lf 1597575) (lf 1597575)) (node (lf 15637815465) (lf 8412697199984778100822) (lf 15637815465) (lf 15637815465)) (node (lf 122609976631447) (lf 8191210134026410508308) (lf 122609976631447) (lf 122609976631447)) (lf 17248886969)) (node (node (lf 1215997189231337478) (lf 125354929586252) (lf 1215997189231337478) (lf 1215997189231337478)) (node (lf 34638441930775) (lf 1022435872064864268) (lf 34638441930775) (lf 34638441930775)) (node (lf 140202699579551) (lf 120957285400612) (lf 140202699579551) (lf 140202699579551)) (lf 3293449)) (node (node (lf 3825475609) (lf 1135024762163740718) (lf 3825475609) (lf 3825475609)) (node (lf 1144019321196298398) (lf 1044959918857977888) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 16175145191) (lf 8191237178713918963774) (lf 16175145191) (lf 16175145191)) (lf 3490125)) (node (node (lf 122606218043535) (lf 963872580610654266) (lf 122606218043535) (lf 122606218043535)) (node (lf 6107537483) (lf 140752723689542) (lf 6107537483) (lf 6107537483)) (lf 13577312605488510992432) (lf 3473791))) (node (node (node (lf 122887) (lf 1135032459349426276) (lf 122887) (lf 122887)) (node (lf 96768433094796) (lf 9371981935014948159574) (lf 96768433094796) (lf 96768433094796)) (node (lf 14564384969) (lf 8191237156723686408214) (lf 14564384969) (lf 14564384969)) (lf 2056379)) (node (node (lf 10805715085) (lf 1135026963469008986) (lf 10805715085) (lf 10805715085)) (node (lf 105015642742935) (lf 1044959917650018318) (lf 105015642742935) (lf 105015642742935)) (node (lf 141302345474265) (lf 8191237165519779430438) (lf 141302345474265) (lf 141302345474265)) (lf 3227927)) (node (node (lf 10671579283) (lf 1080990361923141678) (lf 10671579283) (lf 10671579283)) (node (lf 1597507) (lf 1022425978204897318) (lf 1597507) (lf 1597507)) (node (lf 909387) (lf 1153043563551637572) (lf 909387) (lf 909387)) (lf 3318163)) (node (node (lf 2617548835) (lf 8412697184591615311930) (lf 2617548835) (lf 2617548835)) (node (lf 1827015) (lf 6493974566855176880140) (lf 1827015) (lf 1827015)) (lf 9445818464107210014896) (lf 100059182383109))) (node (node (node (lf 1253511) (lf 102265185058862) (lf 1253511) (lf 1253511)) (node (lf 1450033) (lf 9372026973210245202010) (lf 1450033) (lf 1450033)) (node (lf 122610245066907) (lf 6789194540624220913696) (lf 122610245066907) (lf 122610245066907)) (lf 14093884496544365527102)) (node (node (lf 12013756563) (lf 1144052854421438588) (lf 12013756563) (lf 12013756563)) (node (lf 1515689) (lf 1022413882503069718) (lf 1515689) (lf 1515689)) (node (lf 1876069) (lf 990899681972748336) (lf 1876069) (lf 1876069)) (lf 3227943)) (node (node (lf 10805797005) (lf 1008906378532192310) (lf 10805797005) (lf 10805797005)) (node (lf 1630279) (lf 140754334122032) (lf 1630279) (lf 1630279)) (lf 1859755) (lf 3309929)) (node (node (lf 56628540203047) (lf 9371981919621785370682) (lf 56628540203047) (lf 56628540203047)) (node (lf 712787) (lf 1153003977508569102) (lf 712787) (lf 712787)) (lf 2056419) (lf 1026920779524898870)))) (node (node (node (node (lf 155659) (lf 138547391594572) (lf 155659) (lf 155659)) (node (lf 7046766629) (lf 1135030259721961548) (lf 7046766629) (lf 7046766629)) (node (lf 52232641372183) (lf 140752253468686) (lf 52232641372183) (lf 52232641372183)) (lf 2023607)) (node (node (lf 10403045515) (lf 102265185206330) (lf 10403045515) (lf 10403045515)) (node (lf 12550824099) (lf 1022395190134030348) (lf 12550824099) (lf 12550824099)) (node (lf 123710025162911) (lf 7305766425083811184672) (lf 123710025162911) (lf 123710025162911)) (lf 3195139)) (node (node (lf 7895918115861830975622) (lf 117653516156974) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 8523341879) (lf 1022407286104293408) (lf 8523341879) (lf 8523341879)) (node (lf 9076870068535266394310) (lf 140750239547452) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3473729)) (node (node (lf 105014166282391) (lf 8855446061760190873654) (lf 105014166282391) (lf 105014166282391)) (node (lf 7047159881) (lf 140754334236734) (lf 7047159881) (lf 7047159881)) (lf 7584210991) (lf 3219847))) (node (node (node (lf 1335443) (lf 1080983766396960858) (lf 1335443) (lf 1335443)) (node (lf 1400995) (lf 9371927891819419615318) (lf 1400995) (lf 1400995)) (node (lf 135804116066455) (lf 6493974572352735019030) (lf 135804116066455) (lf 135804116066455)) (lf 140753999036600)) (node (node (lf 711647915559436422) (lf 139648580960332) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 93696104730989123407855638) (lf 140752723214348) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 53332690018337) (lf 792724797909237798) (lf 53332690018337) (lf 53332690018337)) (lf 3162383)) (node (node (lf 12416393367) (lf 1035947767908483118) (lf 12416393367) (lf 12416393367)) (node (lf 4228358193) (lf 1022421580024102948) (lf 4228358193) (lf 4228358193)) (node (lf 16175145189) (lf 990910678028714046) (lf 16175145189) (lf 16175145189)) (lf 3490133)) (node (node (lf 8191210140627843104918) (lf 1035930175722324026) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1794251) (lf 1044959922616074328) (lf 1794251) (lf 1794251)) (lf 1657386792527921200) (lf 102265185689658))) (node (node (node (lf 1171591) (lf 1135033558861054054) (lf 1171591) (lf 1171591)) (node (lf 129753781928076) (lf 8412724223781565628506) (lf 129753781928076) (lf 129753781928076)) (node (lf 52232909840411) (lf 999920073622405142) (lf 52232909840411) (lf 52232909840411)) (lf 1711436586065756220)) (node (node (lf 1319057) (lf 1080987066475348064) (lf 1319057) (lf 1319057)) (node (lf 9076653869361651925142) (lf 1022408384810631188) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 141302345474209) (lf 7010591507102250238000) (lf 141302345474209) (lf 141302345474209)) (lf 3244315)) (node (node (lf 12550627475) (lf 1144046255204073518) (lf 12550627475) (lf 12550627475)) (node (lf 14161584323) (lf 140752723427366) (lf 14161584323) (lf 14161584323)) (node (lf 614443) (lf 140752253927494) (lf 614443) (lf 614443)) (lf 3490145)) (node (node (lf 12013854883) (lf 9371927876426256826426) (lf 12013854883) (lf 12013854883)) (node (lf 13624729743) (lf 990879888347234316) (lf 13624729743) (lf 13624729743)) (lf 958515) (lf 102263641554990))) (node (node (node (lf 1253509) (lf 123155906297902) (lf 1253509) (lf 1253509)) (node (lf 7583703081) (lf 9371972933313251541088) (lf 7583703081) (lf 7583703081)) (node (lf 9224362949183415074970) (lf 990888685782564896) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 141304358756543)) (node (node (lf 1243006692703223812) (lf 981884780365135918) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 33539064487963) (lf 1022425977131155478) (lf 33539064487963) (lf 33539064487963)) (node (lf 107598678076771388835266596) (lf 1153040263674527792) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3408175)) (node (node (lf 14832328845) (lf 1135007169977614390) (lf 14832328845) (lf 14832328845)) (node (lf 98531217821732469624815622) (lf 140752723574840) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 9224444023323630321834) (lf 3506539)) (node (node (lf 100616656707747) (lf 981902372551442508) (lf 100616656707747) (lf 100616656707747)) (node (lf 14430134467) (lf 1153011674090078222) (lf 14430134467) (lf 14430134467)) (lf 1859763) (lf 1144014369836744758)))) (node (node (node (node (lf 548883) (lf 981902375571374166) (lf 548883) (lf 548883)) (node (lf 11342766245) (lf 1144039658134208588) (lf 11342766245) (lf 11342766245)) (node (lf 119311441748167) (lf 720657308266528788) (lf 119311441748167) (lf 119311441748167)) (lf 16577781975)) (node (node (lf 7453250302387237781643) (lf 1026922980225876026) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 12013838485) (lf 1022405085738827788) (lf 12013838485) (lf 12013838485)) (node (lf 14967070935) (lf 1153025968949411872) (lf 14967070935) (lf 14967070935)) (lf 3449251)) (node (node (lf 1253401) (lf 131948912148526) (lf 1253401) (lf 1253401)) (node (lf 69823216705583) (lf 124805307662368) (lf 69823216705583) (lf 69823216705583)) (node (lf 9076870067985174806694) (lf 120960775290940) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3211591)) (node (node (lf 122608365609119) (lf 8855464076158700388406) (lf 122608365609119) (lf 122608365609119)) (node (lf 15638012103) (lf 1022439174357893188) (lf 15638012103) (lf 15638012103)) (lf 16175194343) (lf 3441021))) (node (node (node (lf 106501) (lf 1035951068658057312) (lf 106501) (lf 106501)) (node (lf 12550758539) (lf 9298167937122211463254) (lf 12550758539) (lf 12550758539)) (node (lf 9076770979996205891734) (lf 990888685111476246) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 2056315)) (node (node (lf 3288473615) (lf 1035945572643422294) (lf 3288473615) (lf 3288473615)) (node (lf 101717107957911) (lf 1022407284896333838) (lf 101717107957911) (lf 101717107957911)) (node (lf 15101321437) (lf 7010591501604692099110) (lf 15101321437) (lf 15101321437)) (lf 3326223)) (node (node (lf 14563877013) (lf 1035951066443415598) (lf 14563877013) (lf 14563877013)) (node (lf 4228259873) (lf 1044959919126413348) (lf 4228259873) (lf 4228259873)) (node (lf 16175145161) (lf 140752253861950) (lf 16175145161) (lf 16175145161)) (lf 3277145)) (node (node (lf 1318945) (lf 8043744288718243676218) (lf 1318945) (lf 1318945)) (node (lf 1495254455082893380) (lf 17181925596) (lf 1495254455082893380) (lf 1495254455082893380)) (lf 16175194289) (lf 123155906617440))) (node (node (node (lf 139271) (lf 1135039055815114757) (lf 139271) (lf 139271)) (node (lf 26941189316623) (lf 9371954915616207143002) (lf 26941189316623) (lf 26941189316623)) (node (lf 12765696388194831515674) (lf 140747823611930) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 1153060609606910172)) (node (node (lf 1812111379) (lf 1080989265498603620) (lf 1812111379) (lf 1812111379)) (node (lf 3825655849) (lf 1022424877485293588) (lf 3825655849) (lf 3825655849)) (node (lf 17248821409) (lf 855780690384879664) (lf 17248821409) (lf 17248821409)) (lf 3244321)) (node (node (lf 14698373275) (lf 8264979114614571089974) (lf 14698373275) (lf 14698373275)) (node (lf 1613893) (lf 138000520937520) (lf 1613893) (lf 1613893)) (node (lf 2056429) (lf 140752388325470) (lf 2056429) (lf 2056429)) (lf 3424613)) (node (node (lf 10773348921001831055364) (lf 9298167921729048674362) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1974473) (lf 1153018271025725452) (lf 1974473) (lf 1974473)) (lf 811091) (lf 125353251864622))) (node (node (node (lf 1384593) (lf 138549069316142) (lf 1384593) (lf 1384593)) (node (lf 131953274978448) (lf 9372026976508780085344) (lf 131953274978448) (lf 131953274978448)) (node (lf 16980386013) (lf 828750296393383968) (lf 16980386013) (lf 16980386013)) (lf 9445881521099733975230)) (node (node (lf 47832447000599) (lf 1080963973643681838) (lf 47832447000599) (lf 47832447000599)) (node (lf 94905178124557991190806554) (lf 1044959918186889238) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1062977070778040484) (lf 1153049059767681072) (lf 1062977070778040484) (lf 1062977070778040484)) (lf 3424567)) (node (node (lf 14832279693) (lf 8412679167994082541622) (lf 14832279693) (lf 14832279693)) (node (lf 15503794375) (lf 124807723647036) (lf 15503794375) (lf 15503794375)) (lf 8389501029) (lf 3441009)) (node (node (lf 819747502366670982) (lf 1080981565829988428) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 981902380672499858) (lf 792711603769704462) (lf 981902380672499858) (lf 981902380672499858)) (lf 1024117) (lf 981886982408585274)))) (node (node (node (node (lf 1204357) (lf 1080981567239487574) (lf 1204357) (lf 1204357)) (node (lf 11879653541) (lf 1135039055815114828) (lf 11879653541) (lf 11879653541)) (node (lf 122610110881943) (lf 1153018271562596372) (lf 122610110881943) (lf 122610110881943)) (lf 16577798361)) (node (node (lf 1187981) (lf 1144016570537721914) (lf 1187981) (lf 1187981)) (node (lf 101167016476820) (lf 124803965485068) (lf 101167016476820) (lf 101167016476820)) (node (lf 14967070879) (lf 7010510435711887654948) (lf 14967070879) (lf 14967070879)) (lf 3178761)) (node (node (lf 5972893719) (lf 1008923970718318638) (lf 5972893719) (lf 5972893719)) (node (lf 140200551866527) (lf 1022425977802244128) (lf 140200551866527) (lf 140200551866527)) (node (lf 13282128667113555558440) (lf 17181671484) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3342663)) (node (node (lf 105014032031887) (lf 9371981917422762115126) (lf 105014032031887) (lf 105014032031887)) (node (lf 1777865) (lf 1022435875957178438) (lf 1777865) (lf 1777865)) (lf 1958119) (lf 3359103))) (node (node (node (lf 1155205) (lf 1135030260460388448) (lf 1155205) (lf 1155205)) (node (lf 11879620749) (lf 9298185951520720978006) (lf 11879620749) (lf 11879620749)) (node (lf 6510288983) (lf 120956345876502) (lf 6510288983) (lf 6510288983)) (lf 1007675)) (node (node (lf 9731956877) (lf 1008926173902405722) (lf 9731956877) (lf 9731956877)) (node (lf 101717107859607) (lf 1022424877082640398) (lf 101717107859607) (lf 101717107859607)) (node (lf 17248821471) (lf 140748628918310) (lf 17248821471) (lf 17248821471)) (lf 3277077)) (node (node (lf 1269787) (lf 1035953265466703918) (lf 1269787) (lf 1269787)) (node (lf 3825606689) (lf 1022418281623388198) (lf 3825606689) (lf 3825606689)) (node (lf 893027) (lf 8191327254005001420868) (lf 893027) (lf 893027)) (lf 3440987)) (node (node (lf 10805829777) (lf 8855401027962940342330) (lf 10805829777) (lf 10805829777)) (node (lf 1495254455082844172) (lf 5903597691702104670220) (lf 1495254455082844172) (lf 1495254455082844172)) (lf 17248952553) (lf 138549069389948))) (node (node (node (lf 598033) (lf 1144046255808168048) (lf 598033) (lf 598033)) (node (lf 91277957943850287122169894) (lf 9371972930014716657754) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 121510733439179) (lf 6493992592248802672672) (lf 121510733439179) (lf 121510733439179)) (lf 2089087)) (node (node (lf 10403094675) (lf 1135033560538775654) (lf 10403094675) (lf 10403094675)) (node (lf 12416639129) (lf 1044959918052671508) (lf 12416639129) (lf 12416639129)) (node (lf 1876195) (lf 1044931877553012784) (lf 1876195) (lf 1876195)) (lf 3227941)) (node (node (lf 120407194820747) (lf 9297996782744185028662) (lf 120407194820747) (lf 120407194820747)) (node (lf 109964384813188) (lf 124809335144496) (lf 109964384813188) (lf 109964384813188)) (lf 2056431) (lf 3408231)) (node (node (lf 1384613) (lf 9298185936127558189114) (lf 1384613) (lf 1384613)) (node (lf 16175079625) (lf 990896381021896716) (lf 16175079625) (lf 16175079625)) (lf 2056439) (lf 139647037456430))) (node (node (node (lf 1646761) (lf 963870386419318838) (lf 1646761) (lf 1646761)) (node (lf 3691405331) (lf 9298240002412830916708) (lf 3691405331) (lf 3691405331)) (node (lf 69825498701915) (lf 855771894291857440) (lf 69825498701915) (lf 69825498701915)) (lf 141304359002337)) (node (node (lf 100615985504407) (lf 963872580610506798) (lf 100615985504407) (lf 100615985504407)) (node (lf 1126002723126591642) (lf 1022407285701640218) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 57731273252903) (lf 7231979461982978293816) (lf 57731273252903) (lf 57731273252903)) (lf 3391803)) (node (node (lf 120957017735308) (lf 9371909859828724056118) (lf 120957017735308) (lf 120957017735308)) (node (lf 15503909063) (lf 127558583386172) (lf 15503909063) (lf 15503909063)) (lf 16980517101) (lf 3359091)) (node (node (lf 1035927981061849222) (lf 1026940568519524428) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1531272257321074708) (lf 120955809005582) (lf 1531272257321074708) (lf 1531272257321074708)) (lf 8523800663) (lf 1035930177802911802))))))
set_option maxRecDepth 524288 in
private def p27417 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1932735cbbd16a213fc5d447fb8bce1fec29781e309ed1fee73a855f1cd61fec73cc2250a72171a73ac5df0a6e21261cf862c8ff739d42b58e790ff6211c4248e7701011fee3238b8316ce0c0c19e87fd0ff62cac73dc0cf010139e673a86471cf22e0c18187fd0ff6399a73cce75108e21247334e6b8bbe18bc5c18b71067239aa73bc09f049939d62ef8b8305d218c45b8813b06762caa739c5df0c5a04f43174e718d561e3c3624e6f88fe289a736c6dd0d4139ae2e18b6686cb01141b246df8f121b7a734c0c50101399e13a80809ccb04f404047438bfe120c1f584530e861d4438287a905ea15243344e639ace17dc2a0864a9cc3391c237856f07ea0fcc119822f0069397e0a58d749cbb18fc18a874e9cb703340e14e3f9c7e19d2398c78b0e611c4e09e822501a20202383c7130e0d39661cf84329caf1be43b1c77b0ec5378631f83151bc139561bf850e8dfb1e7c37e8e538c76198c2ea82f09ca3368c3c84e4f8c7e0c1c6f04e4d87d611f42284e4b8f2a1d2a724c5fd0b221982723c5650bda11ba722c51b0b4d390e1ce80809c83191c6af82ff1ac20a3c1488e0e8d4b1a940304d5f8c8e15b411a82371abd104e1f584128d3b163434e4e3f8bca0be271ec58d0cc11db63b685509c7716643394e398b020ebc7134e378c2619ca706c6390bfe1992703c6470be20a3c1488e0d08e11a5634a87929beb18f41d3857b1be9194e2fa86528d3b18f439e869d1c0d38b60a58e2c8d3b1cec330869d0b921e443254e358f421cea703c63d08aa114c2a38e068ccf18ec33341638c8e08dc0b182fe9b23191c6c84e338f261e54386474f8c02199239ec6390f3e1e8c34e86950f221cf471946998d321d3a719c45508a615042e6864a9c63163430086609987079c6614de38c8e0a246f14e2f887e104a716c64705120c6c17d4e2b8c36042c16944398c360b4a219c4390bc610ca714c5950c76180418c86629c4f166c2b74e2587620eb401a4e238c76192c710cded1c3f18ec2fe85910cc5141e26e85069c3b13842cf837f0c2e145a70dc57b0cab17dc32a4e19843a085c27b47698d3a1da42a8476b8aa2097c3b587950ddd385e2a887910f421da270ac4e109ca07e2709c6990e8538463ca873c9c1f0ed4706c3b30069382e3308d9d9b3a1cf204ac09506a603a401a4e098ec21e92703c5d30cc1381627184e50069380e1f6849b08e11c963bd87249c0305640ae80349bff124c0d84dfd8b4e37ee3c987950ee937e66b287729bef1bb43d087729beb1e8c34a873d0f3e1a743c8864b0b9a11426f9c58d1be318ec3314def8c36042c1674ded9bae1e7a37fc5f108751a5e31d86690f4a1a5c37b87a30d2a1bfc116827b1ba60bc46f5c339055937a637887618f161d826f3c22d04bd35a66b485509ba719a46e9825e9bcb15443a0877b0ed9378e18d82f89bc309ec17846618c7619826efc4510776377639d87a10e41376e116826d04bd376639d8dd78f421e42379c77b0de5375631d822d062e09943348dd38de61dec3d34dd180a607da37dc0610df61a963b886a48a13014c28481f89b9f014c10c81f69b9b1e3c36a4dcb87da11aa6e4c28305f1371e086861b021d371614082ce883b17942f88430882b105420e85f29b87010409a80809b6f142c1cb8db69b83323c1c48c949b7f086410b82489b7b191c118856e9b6f014c6db4dbb85720c8a62fc213041e317a6dcc053043602026dbc1fb00660e026dac5bf07c536ce0b282a08dbb1e3c36e4daf842e36ba000c011000207526d8c139038536be02981cb03f536b60098007000201841b5869f0e2b1e3438a46538d3a1e443294dab8c82160c32c4da9874202026d3cda70ca61e4434e86fd0efe0bc42a685dc9b4f14fc2a185dd05e21e0c3c587009b4b01d4225415f87ce10fc208415b82b6057c01a4da38f421bf26d0c63b04f6180417b8d7f0cc5367e6c484b09b3b1a543d14d5d9aba11c26c9c379006935ce08584348e23237454387110f221a7439d879f1432364c6ce8d671ae536761d38d7394c205346b947118e222a14543863b0bee192c2bd8a189ae30a0c1504711950e237431d85870c82364c32e87110e7a1a543d18d709b3702640e9824e9b3319042c386589b2711ec6c94d97887e12c26cac4df09e9364617e855b0cb9363e36387890d65361e30d85f29ae7361c6c9863b1b1e290c2ff8d729b1f361c6c78d8d14c1363e6c38d930c76363c2e984510a8e36426c9c47f0902298452186451adb05346b64d719ae236463338311128d363e31d86610a8e358a6c3c63b08f6127c53084a5148617fc1f58d869b1b19146b64d878cc2151c22847118c7611d4530847f07d2361a34dc69b0e21362e1cd862c9b1335943a44d8788ea298450c83a708a11946328854305e1361632283ed092e0ebc2344d838c8a0fb424b83af08e1360631d8d809af718ec6bd869d0f2235e437f86950f46360633286670b9214f43264d7985e6173c6bc4d7f8f4635f63ca86fe9af718ec37e879f05e617543324d7985ea150c3264d778c761cec39e869d0d2a1e443d1864b0a7a19826bac23105f935ce3308d718b2a251a6b7c289065535b61d783ed08e135ae2a887a31ad31e543b54d678c7a358a6b2c7a10f3d358e1f484509ac311bc2f882fe9abf11bc6aec3f307ea00d26adc6150cf1) (q (ReplayFast.packedGroup 6 0x1c9e3a887268ecf1dec3b647578ef61de2395c78b0e551ce63c587568e131c2439c471f8e121c7a3a3c7470ecd1ba63a386e88dc71d1c371468f8f1e1a3a366c78f0d99024e3c680928dcb1e3437245dd8f0e1772354c7850bb91a9e3bf85dc8aa31dbc2a840618d520182350c6a700c11a7e35080608d271a7c030401b8d26006a348c69100351a3e347801a9d5f0d742bc85f9077a026412781d309dd0bc631f82f085ef18fc17b42f38c7e0bca325c6390c9519a631d866888ab18f422a44598c7a1162228c63d08a1114e31e845288af18f422b44ed89b613b2277c4db09dd3a360288e8c80df190c03745fb89c217ea1f0c64107c135d63238d749cbf191c72f4e3b8c8638ea71bc6431c6d371e0288dc68a1308642844e93842e374270cc4df1c31380e3228e029b9719146e54dc98c8e37226dbc21d1b6d07e602981f883f7014c0fd41ff80a607fa1c0c055070119de32186768ceb190c33a46738c8619ca33cc6430cf1356e3218d5a83fb014c0fe446d8c8a11b2235c64508d50c06323830088e3191423844698c8a11a2237c64508dd196e320865a83a313940e8435589c60d5228bc4e10a2d043e028810e82230144088411580a20452089c051022502be02780ae821b014408644f789be13da27cc4df09f1145627085148a271384289451189c21442287c4e10a1d0d7e022835e86c701141b14361808a0d8217cc64705f10bee32382fa85fb191c17e42ff8c8e0bfa27dc4df09f51976320865c8cb3190432c46578c82195a73ec6391d25391e31c8e7c8c6f15f431b4e158c8a391a346c0531c29024e346801a812302bc04880930add3ab603080ef0d761a82755c38109c60d442f94ea98be603ac74f4ea78ace08dc11a85f31d4b0fbc1f880349d3f159c74f4ea3970e2e14750c3fb15a93a7e2b280971c093a766458e9b99fa0cfc6704e999a2613fc65e4e978b22141274ac5e10c593a4e31e863f139939fe297862c9cfb18f431d8a689cab18342cd84e10a4e3952736c055086539ae26d84dd14f5392e2fe85ff148935ce2478d729983301412b8cc48faf0b943eb44f59b1613d264cc1030fb131863068630907b16542c88948901f32642748c6090130ec405680968fc304c409786308fb3112421947d785c60202169c05100a60b4a3e6c60f05ca03fc16747bf9aca1d4a3cfc4dd0b2618143cf47939c961e4a3cfc1e70a091bf631c86fc8cc737a412f46538bea15dc326c6390c9907de2708e6c80df18243df402180de011431b83e10042203c2f084e1107a07dc3df88091ac62e320fbc5e1064a0c8c2548e3a80c700fc021824e804301bc022863707c23304407865f00c600840388d63107a07dc1928e6d198a194c3eb87cd0fb215dc2fa83031751194e32983030ffe079c3f046538b2a18e4735860103ce198c421879f0aee194a735c7e70bea39fa660ce9300c601c4010883d03ee39b402286371cfa202264fc6071b4d20260318071004207dc02180450fde1f744258853064a202418684db0b2618140f38cc1193e0c0c11684e91c9e39ac2824e938082010c6b84e7f8fce1fa42bb8ba89cfb182471d87bf09520c8a73ac22d1c9d193e31c864e9cdb149c30585fa9bbb149c6ebc5970b8d35b61f5848308a51bf63268dd70df9358e188830b0f992ec62418660975318e4710864c909f105c2f948478de61c0a41ec041008620c6140883080df01bc2e1883c8ddb1e84376483d807e010c128483185c20a7a411c2031699203e01f80430462093a3dfc5990ce917ee2cb851080df0f8403788610c1238ec25487be80e7368c385406f87b220f403785fb0c16183442788230b221204330879f0f421d246cb406f87c2011431b884707b218b4407806f00e6112a39dc73b0f421d24258480f9752203c2bc863b06ba2ec441883a71ac62ede6ee83b69763011424b8d46975320f423d847f09021efc4188d6d10452dc630684450c5918de26f852f09e90f861f0803f008618dc2b585c304951d663bd87588a07164428146a38f121a8c0304b5180c239b40ea4b2b8eae1e2c3cb4afb825e02023fdce7f08851b0e3c686c28f0304e43fd45df8f2a1e042ee43e18c6e39d41f085df16e218c42e1853916ce2bec040813905ca2d445954b8f837639f43634b518c86191c1928337171d2bee5d88b670bd2177c028804f00a6015457d8acb16a22ea421b8257081a1f4a35dc78f0d750f861f08bb69d23018404d8bbd0d412ede3228479176d2dc62e1862b1d22033c5b88e9316cd3a4631585c30a722dc45b38e91010204ec749c33f16553a46027805300a2177c2f582d116e22d9c57d8acb16a20aa412b87ca9d1f035407d4e8d826204326e6ca7914aa120c51b46ab9b9a1aaa745c3e1010138ce1858e329d1327b4743c30713493a162fe860513493a0e15787a50def1e2c37b47838f161e0c2ee47358f121cd2740c6d30d5f1e343574e7f8e6a39f63c486d69ce70c2c187895e9cd71d8c3814e33861225425dec78f0d552e7608582d0967704ec3fdc0cd010118de3fd8e750bce177c2af85c70c5e39cc11280d10c6e2cec0408db900aa144473588508c6f18dc59dc043008a2ef459d84e9173918de06885df0c5e08941338e73010236e42af85e70bbe144402a85f50aee18bc16a86430c6e191c735880110aa0c0c18583411c66) (ReplayFast.packedGroup 6 0x3fa61db87270eb5362e1b2839d1b153f9e24486729fcb384c3cd865480e701cc1a04fe38c8618547f0c2810be53f7e2c685750b493f7628c82670b4d3f6e30c85f29fb3072c6e84fd78bca0a6a7eac1e30b0a09223aac7550ee93f4e09d8fd1819e070a7e7c28701e20a727e6c251049a076411980349f97178c3194fc98c1e0b846e24d5989fe35627e3c13708953ca62c28f289e6b191c79a4fc58bee192a388c71114e1187e7e08131021e3a3420c82c30c3d3f0e1f180c507a53f0607180e50c3f187c2f94fbf82223ef607280e30be51ade1b5871f0d6d3eee147823505fd07ae27f81ea8dd713fc0f583710e3e1baa2d8c3a107c616e42d8856e9f731c7c3654fb78b3a19e27dac31106120c344b04fb380fe01e42d1827690930e844244fb1873e33ba7d7c0d107c53eb61cf8f1708953eae03f807b08953ea603f83e29eb301ec7ac401581f200540f44fa78d623e965de809a9f4709dc11282270c693e8611282769f0b15cc7c24f9f80fe09da7c1c2811f051bfe30d810b0dfe38aa7cec7570e1d3e6e2ac856d04913e663b186a881cf039c2f94f97898a112a7c9c0ef001e026a6e0c2c1056e17ca648c6ad0135323e2798360991b3704648838b191a0e1c647834b07060d7a372c6e50db51b0637186c09b833e4c6e041ed8552071c0f64f95869635cc29283609b830e0c64a8dc1071a3e546464f6381de3d8c07d4f9586960d7a7c9c625192d3e4606c814501f61b1c3674e539aca368c729470b8e1a1c2c6be8d651ca53e3e2f785e105a13e3631f8f8d0ece1c0c3d38e529f1b17442ec8f8b9be23e266bf82f09f0f0ebc24f84709b273a947b88431020e364a7c2cdfd0c953d867128f609f07183c1664f81819a36c27bfc11b1eee0364721c6b30d8e03ea022c0451c85005e35280610d921c7c07e801706d53df61f684349ef712042418a4e9ef317541784f77810e02927bac2bb02253dce35087470a413dc675284348a0717f470f8e090a053dbe11682629ae70e446b94f6d838e0752737ca411cde28c27b5c5f51c453da615c8f189b0f191c1448d869ecf0f9c2004f6581de3d8e35d86c49ec3167c2b74f5f8b2a19a27aec20f0d493d6e2bc8f3a9eb301d413b4f5786a20fda1dec3a707793d063078f409eab03840874f538ba6151c2284f5185c23d127a7c7a90f36199c332853d0b92192a7a6c43d1de11e862ca87a09e97167c30b837f0a1d3d262a782f69e8f16543334f4585020a727a1c5f70c9d1e1e3c386589e830b843184f3f85020b8414d4f3d87d2114a79dc35d09dd3ce60f182a09e6f0cac6ba4f3585063a9c6e44f339c4a15ba798c64b1bda19922a5c54b08a119de30486769e5f022c01a4f2d8c16145a521c6050c0e290a795c12b02193ca60f184f69e4f38243cf4e579cae0ab2792c4dd0c0a1e0a791c5190a213c8635387909e3f079c6624e2f87ce38ba78ec56d04993c6e13d82f29e33086c0fe47878aa6156c3c34d4d881a353278bc07507c53c56141829c9e2704b40864f1183c6161427d4e4182ae3902787c5870cb93c361f383fc9b1317fc21f86651b1212ca785c23105f13c2614185f29e0f17dc21f864f0f2612ca782ce130f521992781c7a30d2a192a780c5770bea192a77fc2311b913bf60ec82489de70fa47794eef8c163bba77dc34f06bd3be6308859d0ce53bce2fb8d778f1a35dc22887a31de53bde3a587490d2a3594325853d0cc13bd66b284511de7151c3304ef18a3218b2777c5251dcd3bb670984529dcf143c28a85531c3338647738dd09dd737b43264ee98e5e1e6a773c1cb09ed3b963268ee39ca20bca770c7250e593b7e10e8dd09dbb073c6e84edb9c2211422c1c5f71d2d14ce2c1865689eb14cc27a4ed98bbe1e8a76bc5831b293b561ae8dde9da7023c0574ed1825e0432767c2290a753b3611882fe9d9708243514da78af2369a6efcddf1ac13b260f1829a9d8f1e8c7088d609d8b3764326478d9c221a543c64ec386ba10fc1f385f907f93b0636186929d7f11dc32d4ebd8ab2195a75dc6090ce53ae61d387649d6f13ac75ac3fd1d671cbc3ad4eb188ea195a74bc57b0c95398e2bd8e631bb2192a747c5a11c6d398e1f58e61874e1142726c5a1092219ca71fc2270a75377e1fe8dd58e561cfa6e9c5771c45369e1ae84ea9b4318246bcc5a10ce535ce1a583809adb384c2284d61874e359a6aec6451cc11e8631d8dd28f2b18f46ef4697862e1a5a3c7c6391b4d194631c86508123013c04847438c7e1d0a3c6c6391cc51e2e3228d5c8f1318e46bc44f589be13d23c3c6431c7d1e162ca8dd48f03191c6b0477f862a36823bdc4dd1d2d1de630d8d728ee30124747450389ba140a3b7c2250f011db631d8d6c8ecb18f4726474f8c761d3a17ac63f05e913ae26d84ea81df00e407741d78076075a0eac03b03a9026e01b809a81fb012407e40fb809203ea07cc04901f1028e02380a2814b011c05240a9808e02a2053c047014d07ae02581ea83db012c0f641e9809607a21b6c04d06d90dbe026836e86d701341b54371809a0dc2332c63b0cc9141626e85048e471e5439147558f2a1d52353c7a10d4d1d763d0875c80371dc400d46e18ee21b8235ac7710d691c6e3b8871a8d231e2434847518f121d92373c7890dcd1b1e3c486c68d7b1e2435e47198f121c62397c7510e5d))) (q (q (ReplayFast.packedGroup 6 0x1bd415640058c2e1452001c04d081a005c00280030d9203f2860c07f00fa3744017811083af082427481d6a17f129421950bd8c16143a85dc445086542e62b1856d07a542de2a98563049113c62788364a16b183421d4da9844e36a2859c0cf07c542c61428034a15f15ec1d383b69cf704b473d4e3b8d0238ea784c6471e1142b614282871c4942ae7668dbd2153054c0a78e04a14f030c0484dfb9bf616aa852c26d0b4d428e2f18630801f1abc36180a5001e03e2850c58f04c5427e26e858b0ed142760728f5508dd426e11980968eff08b43bf4245825e0aec086423d848a08f2074d0710701039e07480e683d3071c0f45099873e020284bc395010142565de904c8e6f1a9439b8442a12700c482850918d4a1b640dd42518d663dda123c2470ab6094211ec23d0add423e7dc836e9fb700bc6e881f9051a3f6a846c39d06bd422e1cb8380a11305dc126409b8106026a843c34b07220d7a842c39f0895420e30984a320cd2e3e08d8b8f01f542061148080a0ff15641e9507d8316070a83dc083016602923e2c52f0f8715f42e342c99f7a043a161c2c3059217ca037c68100dd0af606e81a5021d0ace15e82b30be500963e287c30101007e00f80250101007600e8023010141e614985f29f272ef47c95077869a0d8283ac5df0ebe141a6dac3a1099636d2839c2950be541c62cf8510a0df0e7c098841f0895323e1ce8c8e86db0d2427f836ca0db067c769506b878a0f342b75069873e13441f150678b4219e2747c4a31d1d41961a783629eab06747aa5063881a03ea830c0d701dd417e08d80d9171e03e2072c42701ca043a82ec0e11d19369603c8da4a0b7080c0ebc1c703ad4166114822109ed001638d86a5000a0daa6d4c0d11b5141461cc835ea093021c0514b559b7e07e25a9cb5316aa0cfc5b44b5386760cf45a94f7f811e38125b0c40d160702d47bf4afd95fa161c32c867b0d0a1a1c2b380630cba137c271836316062d84127904902da03c4828505780a2014c7c75051843e15942b3905120863812828d041012d41260db85ef02f20a747a8862920864144702815302924122828c14f028e41261938ea310f721ec44f8307111921ee185830f10f5410e035806507c52d8626f84e306c62c0c2f78177047e0a82581c567049a09240b7809d02ee410c2f7829d05aa189c3148b03167a414c824905120ae2d6c5838b45017a035c0258b60a0930e0c8245057a0a20cf41fd8b5c95fb161c32e856715fa05d41268afd019a161c32e86590d0a159c0ba824f03be09da823cd650cc940d6566812516412bf62c386590d0a159c031865d09be138427284e306c62c7401e8afd177a40d40b68177049e093410f829901e22c540fc8b110096081c82b8625164e0e34823869f023a2b9402890411d3d415e2f084df09c218cc1d08e3e95fb2bf481acacd09be138c1b185ef053a18a481a4afd8ace05b40bb8afd049e093454b821f010a411c04d50558232035407c5047816209da411d04710462cda829c12902422b6a828c33d15a1410e2b380630bda17bc27084e500a636fc0fd8e05053a0afc0754b03a08613842728b7f16aa2da45818ad316ee084c05e82210242035c1c680ef0d7e1a94025804916822ba415f81faa09f02fc04580aea09b02e4825c085013541262659026a08f083c1048b2c96a3071c5a850458d461a7c3568f938d763e4a821c039007a2b5a820c0c304ed2d8601c8eac967b2cf45b0820516992cf61098209167940b61ca902ca07f170c76746ab8172021404d86ab037540f62748b1ca077046c07d5039809a012457750378bc217b421b83c708693ade2bc835d1d6d40d658e83fb164140ce23e83eb08a540c626f84e306c140be26f84e11d9e38fc5b7502d89c2138c20d8380a0570e648135029831a0b3a5b6cb6d067e2d82813c0cb07c540962f0884896df2ca45b7833f16c92eb65d18bad081a2bd2811c21903f1408626f84e100fa01ec29d501f82aa054401a501d8b4212a46ad5017890611fc4dc5015936e12044e242c580920b145f34acb8b0a3652165c34b06c10b160258bf3009a30245658ac9202a04c42118395058a04440188fbd0a1a0e02162c05105960b1415f862f0a163aaa80ad01517da012c5f9804d1812405c808804b17e601346048acb15924074018802f01c607ec80d807f07014076096804b17e601346048acb15920444086901b031e073c60281fb0432086c5fd833317f9405e025901717e540662cd8276a02b01346048acb1592406480d9015009a3024025901117e5406e214842f0be540660258bf32032013460482c5039e40440fd50198432086c5fd833f17f940560258bf3009a302480b8db7202a04bc31a501785960afc3185015822236dc01786352027086c0fd50118a1614343164caf84ba32ba76fc5171dbe143a807c61d0be5403611a82fe9c0f17c470342358ada08d411b878aa0170c746ad44eb86ba13aa804c6011be1401e35a86d0a00b183c1674d778bfe0fac6bb5003825a043a233c5f108b6119c6af8300a003376422b4fff825e044a703c471076a381a7fec3ed08613fee1bf861708612ec62ff8bb09ff314642d24ff78e0e1eac6f84ff5890a372a7f9c30f1be13fc6252810b08650be614482f89fdf166471b4fed9df60d7c1a584309fd71d643a044eb89d6) (ReplayFast.packedGroup 6 0x453e8b886630bee15cc32587990eae1a0c2b9914f22f7459c49a517985c23cfc76481d31e76297a8b9d0e31b9145c6341917122e624328bbc72506ba42ba8b9d17322e2198c2fb85730c961e4471a868305123b3409f8ccf123545ce8b9917122eb1a0c48d51738cc61a0c8b885f70ae6192c3c88e35199e04fc48690e31ae945c6331916f8ae645b62fb864b22d71e648b4c75722cf09b42c785aaa2cb438c77f4e5786ba395a8b1c5e50c6545866fd864ca2bf181c3c7451780a6015428b515d829a226a8adc3a7077545660ab90dea29b4534671515583960b428a9c1cb03f145463098ffca29f11cc0ab912aa23b3ca44964e819d0206ea88cc333067e324a87bcf6501f13fd601c803d08051c8647f8f4b120d198e34486830cc61a1c5454487875e121c23646638d06454c33184cf08e611dc5348683144644648a7872122a13b862fc8575223a369a390c575074e18fc116858f22aa15d41d383e909b617e41ae88611bca1da4396813f0e42395e20183bd01da02640bc46638d0e198a430c35d074e15d439283b68cc71a0c88c914f22a6288c7708a6910c621844a883090cc60b547e78cff21ba122c4734cff876a0ecc858803519a3076414d466392a2163c3318f2903c6149479f8a89134a3a1437c466392a2288c431886115060d746688f590cc60b8479f81df03b209dc875807906520d9467f46638b1e08b44d286631512182c72b8a4d088a0fb47fa8485086a05340a8810c9caf08b42c78663151217e42ba83e70b3e395a668cce3064a4564170911519a1395e26d858f0c7e09ec72b86071512005c3c1860b03ca1ddc87b8510a2b30c9419482e1091643728abc61d20e53b868a883a70aea18fc116858f1dc245565418f290a3214942d38a89213e1dca770c63f09b617e41ae8ee11bc9454e341826d22a13b861f4813f11ce07040bf817d013203b41de8ee1080545463438950a29f1a1c4f6514d866a31ba8a5c309045a0bd278dc3071e3545261fe85dd8e5e17728a3c3ed0be541667888f2903c63ce47649059073a091c04f8dc28a2b186428a4eb388ae153c17a4de99d66100a3aac7550b49141612f8de90a09451607a843a9e471bcc3ab825f0b4e07947914073845a09b403982f0a287146479450e5850a43923a2c3e90b1e08b431f8575199e37942e885d90c7e1cfc3a287830e0e153417b5141813a05fa6f2c3a71bc9439611790e4869f0d3c89f511789be16147889117227d4236021803f048d3fde7888f291fee0d3c846513f9e224234794513d8aea15c450a513b867a0cbc6495139867a334a6f2cde5199d44de0b5824ea26b076412751198d064462899c16b22630a64123512f81c20912896c8e304da21da11ac2351c0e0bfa895c46b08da17c42b682fe9963079c65851298602158c2b68679224f178c238512591be222c0f38876a247137430281e7002d4466343911921bd44863ab85aaa23f336c669833b18dd333e1f48cce9d5f0a0c17f4cf98eb21c947574ccf874e115a63cccf9199e0cf463c511d8eaa169a88dc6a70ea544660a588e6a22f0d342b75115869a0d8a889c58f0b4d4446292910f8c1614421afc34d06bd443684384f886fb01541be8034a217158423851098a362a223aec75d0ee5441e1f48456a20b014402781b2a2070d4c1fb4c6d99b20cc463651018c7a0fa42ef4ced8d06239a673cced183a0fec67350ff861e402276dcbb107d6120c76d87a2a1fb1da43b946f9845a09ec0f382ad04be1bcc37c50fb83ca097a77ec22f1df943e6097810ea1ef14642d350f58b2609b4331500d82c24032879c0dd021d43c63008d651b4637c42a48e4ea1df194c3c88da31aca17d42bb8ee505ea17542a48df0a1db15dc2fa84ec9c1f17c41438e0f08e143ae245847321d1405e2c79016a1d311a480f90e788d611b41fa83b5006911a61f983b308d1418e019835120c543960ec81d0a1c70cac19290e18296437e1418ecca1bb43742f88468a1bb11b423483f30536076480f50db8b0208c4124466383ce198c86850d9860608b43298e511c9d435e181864d0f22368c18586011c9e152474550cb8f22152486542f984620be2722c26d1c8943562398e40a1a70a2417f4eeb829a11c2745ceeb1be10f7e1ef8e8a9caf18140f38e5721a3146c3cf50a585123b3283ac4dd20e93d862708f609b2712946c94d6b8c7635aa781c5731e0541be2b990d080070e1c00146eb87121baa6c4c4811b113a9e3238ea69d5701547554795874e1e5234bc5950d2d37863008de09e1b17dc78650178ae642925c7c0d9171d3f6e3468fdaa02b405c80a4ddf87d2377a76ac5f91da9418e2ce90d2a01316348044e7b80a239ea80ec12320c10db61c6836c9fef137c7f04fb7823e418a73cc5811cf107ae10481ea9f2b0e747ca4f838c223eda37ac1310de913c61d084f0857b04ac15e4f75897641ba7b6c2031ed91dee1708f828ee304bc7ba43918bfa1dea162c1190ee1011e02382c485970e441654557864240721f0c55707c13a4e0e58e929bc30c547fb8de0a1a7184476f4d6b89ba35ac70f4f039e064022858c287216143467759008a19f04fc7664e3b8c1238ea866c1bf037a0202865cda305e143266ce8668a18f14f42a18f8aa18b186428b4fb7894e3eda861c52f1e5139961128e648deb109408840178bbe)) (q (ReplayFast.packedGroup 6 0x279c2538e3a9b3b11fc22a8d9d0e9d49260df8080a48f16544834b518c1219e2373c20316a1005636386e70029491604180a2a033030c80c90a6a487044c086860d1f794906677923f983e0fec6744d5f866e340a3c0c78108ea357a91ec01b0da2050a4a7c94f1e153cee7098f3aa47743b45958f0087170e2c85752338eae1c0a8fcc3a70ecd39e61398e789aef11fc6bb4f5b8bf23d6a8f4c5fd23d1369e2fc8da6a27b15cc89e478188ea055c91987809d7b09ec8fc8e748a9711dc0a6848b1d7914fe1f4854b0c9a14fc2a0873e8a1f1844287510d9d26443291cc4770a6548de1f483e7145d48d61898874a467156432e52318e9612c2728ce511ce948be2c585a49f23021c7c84ed786ae146476b522d82323d8a915c14d03593c6e26d84dd14ba3c6c5314f6381aa3d8a914c22d05e13b8e1818ee30c9d47ee09f91faa423185c908522788ea372a912ca7508fe2992911c22f1ba111666be8e1108b1175e2eb8e609fbb15d42d54fd58b1a1692799c59b1e653d267948fdd1fa911667a48458a443136c2bc921f8c7e16541168766a3e309ec31f847f07d247c290ec13f0359486e7a58a84a4333b1c3345217871e1a8a90ac7070f561c1470983eb090619a42a38458a42711fc730521186fe10ea75ecebd08d9483e05e8b8ea1af09ec18a90d6a41b3ca451f520b847209042b752098532060a289c5970a253e6626e8f990f3d452626d835d22911dfe2ca877ea3f747ec0bf520782560442902d0c71d15449e24e83af224e46b2901c5810b8d148e2cb8522a40305dc123506f8b1a41ba8ffc5730c953c8626d8f211e0147f61bc83549dcf36548438ee6a3f702641dd4e79844242dc73c51f983ce1c0437b82aca3ef0fa41f38a248a971e5c3c887831c6a152a8fac14d23a9148e2be8522a3e7163478151ef829a47ba8a8c49922a147c672e91c10f4a15143c151ef8c2e0dfc7fd905d0875470631e86610f4a47043d151858c3246127c5c3170b2a08b47c5473f8f061cfc22845238a46171a8f6c563049905560aa83b508e147ae2c0824ca3d3164428351e7890622ca8f2c3172379478e14481571d99478618188d09b9705346e551dfa22a419423851dd816a06ea8edc30b1af5476623a8f0ea3af184c2f951d5875e127c2364dcb8936372a895c3291a6d36460ab84751b2244ac337865aa3a70fb424c8470a3a3055c6c151cf8086010415051cd893a419a879c12b21e5472e1bf86170b3e3b7a8e4c311237935ae2c88d6aa38f3b1c33251c58bca19e279dc79b1d2d1dae26e859303ce1daa705ce0b1ac137a62bc8de91e75470e5db8d609a87384c6b04c2d985a354c1fd8d42929f253c76651c18f0638442a550d7a18e435a8dfc4831de53c162418f050ed946f62ca8df0a37716342b98e8a84cb028413251b9a2021e8a8dbd1b113b20c4448151b59a3234441fd8c22a3670e5c21951b186160c2449e51af816a417a7cfc0791f3d46b624e8d789abf055c6af512989420c7c0b09128a3570f9c64f4d5b8642356a8d4c39906c943de06a811921ed3b0676080faa34f12a483351a586ae3c428d1c37d1dbd468609d81c285bf0a0407982df0539143e2ce850ea22709b4889519f87360d928cec4a70cf1466e39683fca33306dc0bc50fb863e397a86ac5191e953b561f48ed4a0b30cec64944858d121212125c1cb04952e7630d8b9c9e37148c794494f82960caa331c2311bc623222a6cf290b824162242c6630a9a1a0c86a8485129d327e1818639060e09ec64f448593d60c0c2fb8a210c9e1e643c88da3090a268c3ac857b0bee43ea242c3030c8a217442f8f1b060e04fc8af8a4b0c1a12141f68471232f383c8c4c5650be5457e13d85f722bd43564a786830a9a43528bcc38f0e6d435642e885f21a9253e341854d1442153434186630bee15ec32587990eb2253c87dc28105c23b2479f91891501253e2a686830cc617dc533857b0c961e4471a8ccf027e437c4f583031b46268c727822d129d3a9e30682831d4e3aba707c2851c1d15362a690fb22eb05348a7c473090d15362a68683229e45e4184891a8a9b198c2b9914f060617dc32687990eae45e42a691750a8e09b42d5454da2f2198c2fb914f0d061534116891a8a9b0c0c2b9864d0f22368c2a687990c721d9c2c7891aa32b03b40bd51858b3e143a8bcd1850cc6453c3419179061246541d38934a32b0b8418485f70ae60c0c3268799232a465a8bcd1850502198c2fb8573229e0c0c32687990eb21a0c8cc83a722f146668a78663060617dc2b9864d0f2246143cc86830c7246548cd822d2331466e6d1854d0ece163c8ccc2e1232f0a047648944a32b1c942b99190a30b453c3419185060e0c2447d5177a2ee1e628c9c5251e9546168a7866306061a0c8719184a3230d741db518fa16217ca2ecc1290d5515362a685d905e1463628c917ea3170ebc236515f87ce457a87dc683229e43ec8c3c30910f143ee8c386630bee15cc8a783030c9a1e6437982eb0d060ca443c877b045a09b42c790faa313074c79d51878cc61a0c8a783030bee15cc3268791111a368c727822d10f146162658d0aa30718347be5181a30212e42618c84a303321c2678d1aa2fb14648be517f8c1e0b84319517d85aa18ca8b8d14d19a5453e25f8683229e198c2fb85730c961e643ab91671219) (ReplayFast.packedGroup 6 0x1ac033844a903f207c033806b089612943d7481f89261eba0adc46902b6439a401c52721791eee10d8dd089f313e4240848314a513e651a847f14550c8627c91d106411d7e028805508750c86190875f11ca1eec45c8481119d1eee89484f88ebf13e4190875f08f6217c0b0885d04691d7e27c875f02c2121c27c84730ebf058423d875f107220ec11a475f88f612040b08d83103e208411a44f9864227ac27c89d5090226fc37f889a89f311cc8ae8486856317f40f38e2906321e9c3d287630dee0ac48f443218f760c844d7814d224d0c8673f87bb063e11ec37f89bf075e1684402880306420f4c329819f0f16449c8ea89d5087e16841d783d3015649344f4911103ba3f0c6da839909f10c8673f87bb063e275423d86ff137e0c843af91f508ea27a421f85112223277478689b09c3344442c285251c31144629285108ebf0d9c18f832112ba1bfc4df8607121206d46b9859303ce141c3af86951e222774780924d13d11eee44d847b0f7a1eec0ab8234a253055c8a74e7f9cfe11ec83383af0bc6496a73fc89b08f644a43048e7ea25311ec2f19066a217058489485e50be2442a93dc33d066e343a93cc3c10add3cae06e8f2aa12f015484b4deb9bd6379a8a4c5f9229147be1f691eea42b04bc7aa48478b26211a37ec5950df946562ff92149c1316841e946698132465222cc48307d6485422c82f70f46152433443919c3e38241c8527787260e028c7c6450aca0ed48c751d382e60a828c4c645231211c28cbc64507da1264309919723a549d62fe86689d7b07d48624e178c0a3af2132c26507a5194e1d880ad07a50efe26d85771c2e194a1dcc3bf0a820ee28adc57b22b5499e04f82469f13499c3c84b2b8b062cac7ad46fd8dfa49d42e78f88a4eb37c42e486fca0130c5480452738ae61932423c3131cea079c423825ea40b3a4c6e8821b0535114e22a84530a8e174c3345147811a00d27b5c5771ed544362ca83110cd1432e32291468d23176c2e985cd06060c2c86392052196193214fc04300820a7a308c14b1d5d1446308859d0a1e443428840598d7a1a4402c80eea4e336fc0fe46e780961b9a885d10b0cf1104e07a8412a4d349a46d3526f843209da936d1c910d949ae181830b1d153c361ae85831dd23c32934cb2b0b05499e6b28e28a4cb08348764ef59c6a3bd23d0c317045a1e82931c30f0e9d3de61858f78a4c3165418886669ecf10fc7b3525f862e199a92ec30f1e9f387c0da4d679ace384c7a74f798cce19942a48f78a4b7055c2385177a2ee3c028e1c3e7238549661f4835d08053d9606a81191ec9470e21f83fca28b0e9c2bc835d23850ac615883672289494e2ea8ee4a1df0c2c87752518ae20d741d391c2a3e318048f851bf8bfe46fa925c58d0ccd1e4e3c98d96a49345ac74b52479b4e2cac32652398a3648ba864c571060645ac3295081895235e272bc3e91cad3b7e1bd8ede9cff39fc33c4eb18c02435a73fc14d221539de1d784709a8f04fc4f3cccf13c737642c149d3809a012c8f449c986f210ea4dec30b060637c46f68f428edb120c864876c935f197c24244f58b32182427a48999ac23fac7ad47c58ae6459a0dac1b511311c4e1ca838089eb15f429787c51cfe13d4389862e8a97160473b4495874242020dac9af1d62274c24a81b5137a1a1c2a589c9074e491c91c89db06ba49244f384831db6351c2c6836507ae278a924d24d092948e624a8eb113a61a1c91c52479d62124c4e94ff38b1a3b6a2a5ceb113a6152c24a4eb1836a26f44d78eb10952127c7f989e69d6312544d781b5137a49344f38eb11fe7491c4e44eb1892a3fcc2bf86851d61491e1d392471db53fce4d78495036a26f44f18ff30e961d247088d651d7220044e489e7093e49327f9c9e3092a06d44de8ff31392127c21f84b1090249344f34ff3935e12540da89bd1d72384c3d4880113ce12a492649e589523682400c4810bfe38f224ac9e50bee12543c88e97135d12564f2849513a620044f381b5137a17fc2408d65248e1982781c14d1f0d20064f2880113c6241e2548e3a900315cc8b68906892b2004242880113ce12546d04ec7881e353a715c7750d2a160a4adc4951c7520064d785830f2235940da89bd0bfe3c0a0dac1b50dfe27220f7c47f1de506d64d781b503de274a0dac1b512b6129492587ff13ce38ec92847ff8c020a3623f8e0a836b492c2ab89e7036a0c1414689d3135e1bfc4e4847f1d8e199a37fc14d1b0514ce23f82cf8cce1e343d1428d935e07be1ec89e30aea14ca0dac10b094a1ffc40081ef0dfe38ac1bc828d051606d20f7c10b0c3612943ff8801059e086c0f78def0be20a3421d8379036b00d4056814903690b3e40087ff021612940fc828b249210cc16784471fe50b3e30d810b05160b3c09e84a50ffe20040d980ab088e0202924c61b02160b3c40087ff094a0dd47f981b301561f5a7f9c61b02160b3c09c92488c9718047f945338c9611dc3068687088a14cc31692530c613c0e8e489068c97241c92c830513c649444f389e52496496c3258f030f32256c3ab9113088a463292dc5f713c9496648389e524a2279c18889e30bee47cc4ad925782163f2292ac6951f89494e1d08ecea4a3241c4f184a7249a45bc4f2524f8ae63f12926c67b1b41492e92589e30b1e241a925c9070b2a)))) (q (q (q (ReplayFast.packedGroup 6 0x1c4e20384e109c6102c2078b930e262e425a1c2bf054a41545764b418096082434f4b3f8b8a09da00ac0a7002a1aca2e0c4df09c20e0c0ae85c1173105761c1815d07120e045c84ae98bde0a72568c0d51d59170611385c10a7523a609080ee90a7007c14f8b6b067e2d6a425c1491c091fc618788e88fdf1384272825d03fe2d123eec0b5017a2aea166c5670aaa2dba0accae701ba2b4200ec159003a0c3400e83050fba21e20acc2cd11f60b343f787f1003a0c142b385ef1f6a0c040ac888c803b2ba442982cd003a1fbc3f885550cb2212c4d24ae99702214e42982cd003a2ba428c82cd09c2267c26f899b0bea48ec0e991e904ce17044d1858b1f09214e16684e1003a267c26f899b10a6146c4d18685059a00743f787f1239e0b3400e89a512c20c0c1928b7290a70b3400e885315d32bf44d24853859a00743f787f116fe212e18191cf12c10a7e27084e5043207ea047c04109ca138c04780df006900764258b73003a0b34192401d9096007416685ef0ace0bfc5b48ae909c20a7c14d829d02b236bc4294ae980a2014c574484b90961f7c2f7884b0ace2cfc17f8b41060624325a0cafd1096254259fc01d0bde0a742aa8b3f02da19744a84b3f803a17bc14f830321522432429cf2b15d1212e16684e109ca07fc42583251686079c5d38b7306062bf4544484b8bde3b3427084e5059a07fc00e884b167e2d0c195818916820cec588484b859a138442581e710a642a2574cae905522d025d3c1b503ce243237cc6050b260c4c37c4ad38bde15548e9865c8c232c7c58884ff164d171e5d38bba803b00748188399003905761c6838f1725007e27084e52025007630885e1003a18b400f82992502057200fc15d0b8a007a031caa3154e0fec548401f803a0b345698b5d065e438c751401d8c5204f4031815d0c220b342f0855d0aaa138427284e30b8e1964424822501a207ec00f801d004200d484b8855174f2d3c27f8ba680c718445dd862920ae018c0358611175e2e648558299207d42ae2b385ef0aaa0a84855824ea0af159c2aa8221044a0922031c61117322ebc0ae84e1059a13940fd8611169a415c0318135207d415e16684e11095018e2aa856700c6020413a92850491212e3f8885503ce1f7a0aec15d053218444258b9915be415c5dd484b82ba2bf402184e122ba439c8848b810606212c28d8855239e06d2884c4df09c244228aec4df15fa4574540835d144142660689098a2bb439c5cd503f87f62b7a0aed15d02b92ce65dd8b9b09d22ce20aec15d09c20b34272822503f6184426f8bbb17362ce45a784e914fa266c0f38944a05f2d54593415d8c22137c5dd8b9b16722d942748a8104da25120acc15902ba38125bcc5670aaa093a569cb7916ee0fec5694b178bf22c5a5aed02f16b9380626f84e1074240fa5c6c1931b611f7616685670bde139427187dd11f61f7c183890d1c020c02308cb8d059a0c9419585670c212e369238627059a159c6e48fb51719491e31382cd0ace23ec6e4890d060e2e32894c33d16ed42ae01f809d01e2381282bc62907f62eba58bc577248d0b3617082cd162d2dbe04e824e859b13842728b6f20462dbc7c790570bc215742b285670bde1554166818f0652018c8554b6f96de47a2810c21d03f12dbe8108b6d162e134c8944b6d8bc218cc2df8630962f408458b92830bc22dbc31785c516d94a0e5938b6f8b8616fc5b74b1785c22c5c941512980860e7c82b85e10bde033c09d8081042e44a41664b17a04214642f0862f0d12010c82b8b16a50b010c2b38555049a077c0658080a507178428c82e1204218bc940c5c523d1399e021821f1ccd0e0627084e308460e02596cb2d09d22d1293fc4e109ca408a93ec6951e8547a62b38555049140f61cc90309097137c426884b0aba15942f78555060642ac4f050298b8a00827c7c4e109ca408c7c74b55a07a2c3a58bd17f05c217842f784e109ca0a7414d81372052087c11f8b1704ea07e406e8081059a111c15e8b5521e540a62f7829d162a40a47e7817102ca3a7a894d28105a144268848a829c2b13942718e14a05f2b441fd8b5aa0430b842f085ef23d2408493e915d0c6244a41d182cd05a249fc8179281831e070a93fc5e10c620e8c269902ea4fb137c270807980f201dc29d4e15a03e3852814c13b018217842f781c3032640a292dc47d14bd47a62f08afd0c5e18cc268868aa3ab146c7704b5583363a7a5a9c62f0c6611143454b178ace155427084e516a92c565a98b17162a0ce458951cf8aba15942f785552155457657e90e696ab2d547c74f7f81c23dfa894c5e109be138410e863122230e8c29d50e7890a1a2a85ac59f06fe431279ad1cf1e6939a61cf8e68a0ff161429284f69cff123c85d83c9036526be18186548a7314dc29c8080903f39fc4d787f9103e01540278687098a195c763c55320fd39fe40389af0ff2207c3f98e7f101613442628d57135e1fe402784d3098a13440288ec70fee120c6078c51193a2c0c4f34ec780aa01446c287f51d8e314273fc9af0ff2207c2688da09c13079c3e749af903e26bc4058e3b095a410a4d7c4ad00ce01ac22587f3103e014421e89af0fee11fc258874b0e9238446b28e611c920f9490881b4935f207c02a805107da42d242ec61307da1d7a41dc3af1c1120e672481b49043) (ReplayFast.packedGroup 6 0x15c0ac823f156e00fc2ae856507a601747ba803f0002056411f80b5156e015c02e8ac1011a2a8c5638141003e2ae41b687170dba075a0a0c15915462b5a02ec0b5158202340ac8aa3158e13a42f085ed09be13842728ab300ba0e7c5618437081a28ec27f90231571017605a8ab3011a05645518ac709d202c426f84e100ba2b0c81b840d1476206c27f8ab9053e08641fd8f8f010204d4558405d816a2acc04684e902b2017405884df09c2034c55c836d09fe1c7442286e91cca07b455e40d380a60a7c7328f8e8127016c02f87dc80af056405a80010bc217b45cc8393078e2b1402b8435098a409c2e28ac880af02d40008393158a0e04561808d07f605dc5584001800205bc027810f007e022c70280d305562bca000cb31009e00fc0458e0501a6056493f8aa3047e015c02d805d011a00f41e48141174a2bdc5a68b3706922d140e38adf01de1ae435f80930dc200020a0c159047e022c59883cb079202c40a0927f011a17842ae85670bde13845808aff15c62c241b681c713b613fc38e867906022c140da86e9003a0c5c0f541418116013c01f8e05166202c434789db028202ba4edc1a5015d1a3e2f685ef01d605dc579414182b208fc551808b009e00fc70280d316620f2c1e489db0bde17842f6918924fe06dc02d855d0ace19e40d78301003a2d14082814115b22d1c599868f0dc21afc077468f83ae02320a0c04f007e022c70280d302b249fc26f823f00ae016c02f808d06ae0d240a08acf165a2d3c34786b90e2a0dac2048f7b09a22d22347c04f007e022c70280d301dd0506046834909c213fc1b681b50e2e05045978317062a23d20a0c08d007a137c27081c709d21a3c0a08a5893b717bc2f085ed2312056493f8057011a00f42b384df09c22d2c59a8b0d15ea2e8c5dc81c7069213a427f836d11aa296438b81a50d1e0c040a089da95470e845514b318116013c01f8e050bda17bc07a80eb01a605dc15547dd8fba03ea573c34906d50aae07a805b00be02341e583c905562e8407d83490fbb1b2438d836a82b302f42f685ef0fba2cc4027808b007e38140ac80f516be05bc0bb80ea82b32b9c08785ef0bc217b41e59189009e00fc0458e0502b203b4046835716ba2d7c2628b72967b0e243524823967a08fc4114b1d963a007c81c453b89be138429d4b5b8452011229dcb6d0a752d160288b5a811b40f40464b31817a02e454e4b1d809a012c5a345d98bb22e82583ce8120912bbe1148dc295db17b42f7818d030e03aa425c1c3028e212a56bc5e10c652a8e26f84e10b8638fa00fc2bf003d17665d5840d15e510ae1f3840285572ecc5d0840f15e505765d6815d0812102c577415d973e103c578410f80a203840ae40df81f61b2c3848442811b2e5406f808d15ae05cc58e810f02522e4c2638b9a821f023456b8173163a05dc551816d160e41345de86d50172037c25681ba81bf023456b80410bb2037c1558b930fde2bb409580dd08562e440268387172a05b40b98177160e2c745518e9f025200dc05c81a7209a043435686a31736043c5b58299057e189c4114aed81be0aac81b4abf81722e3a3f7c5e10bda014402a84368dbf036407d42ab81be176420f82aa8d8f04dc84240df811a2b5c06f90f305572bb45ca808d15ae05b40b98b070d8e2c7206fc5d901be06440d48b1d170a0cc45bb40df95da037c36f8b0681bf17640468ad7008217842f780df011e05240d18e05157e2e1402982d3168a1fbc15587ca8dbf023456b86df02e62e52429c04f1e5d1b7e58e8b950d8f046c06c808d15ae05dc5bb8aa3209a1ab436386df01f20a9419d885316d62d1414c8b3096ff17147d74b5b81ba38122eccb95011a2b5c2ec8173163a2e6c3148b6b06762dda2ecc5d9172e023456b8b93095e2d6a2ecc08d15ae2dfc5c9816d02e605dc5838b1d0bb22a8a047c04f011d2e6627084e324ed2dfe0468ad70bc217b41cf813708961d7c5ad808d15ae05dc5518137073e112c203816d160e010405c8b8f15da037474f8e6905ce2dac09386aa96e72bf423c4b5b82e62c72474cbbd2095057627284e3007e451a046c08d01da2ba2087c4df09c2080410a821117322d6c2e183a10a750236046810f163a44a45ad410f91d205a45ca408d91d2057435d810f154600fc0468167163a048407780d301aa38140288aec821f05745de810f16e6026c55f4b73821e23a40ae8b73163a04847c94b739c02178409c81871cb6134c26b862c821f23a40ae86bb0bc217b402d80b9016603bc58e8abf01a6035409c818707962bb472d810f09a60f2421848e982ba2ef458388e91546035c35d80ef00b6412a5b4c0bb209523a658380d702ba1aec5b488e916392da65b480d702ba1aec0774b698272032c01f815d0dba049408c8b9315da0e7c6dc8e7b168a0884598cf6d16612d0e06b88e88d1b086c34647138d4a1b2482a415d8d8a05745a1801e82bb057457680d50e261b141cf839316d22e4a389c15d15da1b1406a85e10bde179c2708713172640dc7558b699f6e2e42389c15d15da1b1409e82c5080e1c4c5cb85c18976112a0aecb9b168a17045ad8205025e012c01c8627173205745b4869f016202f405b8b1d157e135c5b7c18d03852da60928629172517065cd8225168a012c01c86270b822e6431482091726049434f80b1167d)) (q (ReplayFast.packedGroup 6 0x2b960368e6495c701b480f4adf80da36a2233c06d08cd2b660368fcc95a701b47034acf80da3d82566c06d1b252b260368f70958f01b4752409580da02523ebc06d0fad1dbe036876e958701b46ae4ac180da389255ec06d1c091e2e036878a957701b46dc403580da00d2040c06d01012ae603685811f9917ae32191d6851f01b42f58291051e08c47994ab780da426207cc11d01f1016601c8058956b15ec9244ab3861e367229fc6390a7d2ac61418f34877f18e41df44598bfe1162373c03b0dcd1db62ff876c8afb17d42be4a9b8ae22a6a29dc3a10a752abe0608b8c955b125c8f74aab89363632554c5f924b10c4e1898e1681df04640774aa7870a2b9a101c283053507a610181e8828312640a04aa5816a4122550c31f22152a7e1f791fc9077127441d485d893221722bec6391e4115362be854c953b18f46f24a9b8b16391254cd11922992a5e18690f4952b0c3c8784003823e000a375c2090dd51a5e3008696952701b41d18227167503be06a80ee95230afc7684a8f99160cd467e4a3b9f123a5a3d6c3110f59278e6b08feb1b4d276e9278ded1001235630e8fbc90a703046d840e5825e03946e0810d022610b47de4413887a104a294c5291bad12560368494909702d458340138d6a1c6c052801306d5211e307863290870e7c5bf481d807200dc5e248039006325c1998c7c90070cfc6af47fb80da17942f8875f23fa00d23f5c12f24851fa60cd912e8fcf00ec7ae4287850e0a82202c11f01f50ffe20285cd07fd1f7638287071c261e7422b85410ca91cee03680d11b523994317471d80da014457d47178bee3b1488346fd8aa6158c12746c19f3a0d02271c6090d063932038c22d108d01b603680710d82138a374c6871d7d1b762b883110b2a39146fc8e1e8d8f1fec0dd46c18d1e42342c090288d1f15fc34286588c2344843d345e7860613ae18b84ea8b4f165c40144eb845a1bf2271c277211910d64f18d60870338f46f691fe8603180418190d6857b16342d3408f8afe023a155c60b0a4e18b214fc30f23e507b61d38eda83d7174c71e41d78ae619520e3c5f72355056621f873a8283184c7be40d3810602cc7d39244812717e475b408f8d0a195a031c61b0502432a02ec5731c45010e6f68f00807f18147cc401f8af213aa000c001003e00fc572817515e500fe00f803f000205c40bb8b22807f007c000803f02ce05bc591403f80ba007c01f800100b602c404683570bda17bc075804300c62b3455a80d5016e2c4c1cf823f1546034c587902f162203bc360905a80c7017400f805b027605d4269839f0896101c7b18adc80bb007c02e817500432eac0108adc80bb000402bcb2100422b32021c03f09ca138c429402187f6023200fc5670aaa0934010801f01622a8c74a8041844a2cfa010caa315ae007e020801f017602cc058839f00ae008455d83c9027617842f681c3032a024a010c01f016602c4020805700420f245518ac7073e01545cc8ab300c63e3c55e829f15720aa4021813b0bc217b42f785e710963aa40b98ac48087023426f804300ba1f9a031c40700b602c41128dc31ec62ac2010c063028249fc1128aa3073e09dc2e28021011d05060318aa31f1e0a7c0a0808f958e2b0427f8ab880c72a8c1cf927f00c6023c0a0c13b073e17842f683cb012710ec225408f9f1e023426f84e115662b1c55c8abd05521fac4ca87e909d22cec10f8ab680c708941cf82770b8a0084564405d89d22ada010c13b0aaa013c7328e6715a6008202bc01f017602cc0008ab516260f2c1e48001154649fc3088b27163e013c572839f016202341ab85e10bda137c2708b250876103c51d881d16aa399410f8ae9026e39a2020c0010082134c2628b22808317842f68041091a10d2020c01f00022e6402b804115ca13345794057964213345d540418176000404684df09c201045898b1f154649fc206861113ea0d7451d404189ae13345da401f80022a5c02b8aa5003e134c020401f80ae2a9400f902d008340dc5cc401f803e015c55280b10bc217b45cc84350082017454780b7153a2abc2e2906880bb01540008a970bc215742b385ef09ca138c0c9818715da02b455083010cf200d46b1801c803f000454b801f011a0d5c02b8aa500ba2aac816806280bb015c5528001152e02c42f085ed08f601748d0843480bb02341ab85e10bde179c2708eab072a018a02bca9300822a4406a8057081e02341a4809280af010454980571522016c7b140579556000454b84c1080e1034553813b210901060008a97003f05cc554400180be023405c80b502b200045478aa324fe2ab454d83c9154a0d2427f801f1526017454a80d90082015c1b78fb92075015e1e48aa5080e103c2068aab154e12ec3634041800202e400f8a9300be02d4547815924fe2a6c5518aad07922a9427f8041011a0d2402780b11522015c2068aa7073e3994574405d811a0f245528349011e0f2c5488aab081e015e84782c4803f02e4000815915462ab405a8a8f24fe2a6c1e48aa509fe01040278f7f003d010604684df09c2010c02b8842803f000405c8159016a2a3c93f8a9b15462ab41e48aa509fe013c04685e10bda159c2f784df09c22a5400f804102562a7c17f81b505da2a840d282bd079610c4734821f11aa015e2748a98803f4664000c0b50002) (ReplayFast.packedGroup 6 0xdf61be83549c0f099c74e833d067231f20e7c1cf1b5e0a82702c12f057e04425dfc0b701762efa07ec0d501f9380612c80d2967b013459e4df7818a370a6f2c1710499377618a831711dd375e14b85f284af0fa45b5401584ae005233ac11b02323052339c673032e19d26eac63f045a163c87e91668a8b15148e04dc387320f8a248c4910ced36e62ba87570e4a0edc76b85a489eb1a0427a45db8c16176a6d4c4d9092b04e406784949b3b137c2c2856e9b273c9c71445d78c7a0e9c2d587751c22175c6b44b31809e2cc26c7c3991f5d363601c90448a130314027813d092913ce0e58509073a13cc83b920a9af3038487c4d6381aa40ea6afc13b0895357621f88010902367a6adc4831ac1073e0e781fa92f318042fe85ff12f132664e1847d139d282e45e8c9911a5177628d8a0a88570f9c2ee842a9a873aec23d89e299ff0f6c1ea808099db15642a9804f00aa0f4a64cd1e7117d32462fc84ec978b37546b048bd978a232423e88bc978b120423f88b0977718348d9862c855b180415643ff86ae0ffa5dcc35d0eb61cbc1ff45cd8a8217342284bb387da17aa5d7c2e10c5d0bd6116831705e92c961d98b24975b3d6c52f4ba79ba2086c10e862e97470e9c1ae8fe91eb52e7e1ae8eb51eb51fee2fd87fa97370c3c300830304f62e5e54a90c70f2226ba559c3a715652e5603e8f16972726d44f085f51cc52e461818b7e971b15d49174b85829205e25bfc57b1fca3ae25bbc59113790166240847f14590036240848314a9002e52a8e61141d00261128221048d001e006800b0012001c02c8c9096e702cc8254aad806e02ec35240df823e037a148c2ff1f7617bc1488b1082130fb46c1849702122ab239fc67b1d1d15162a385450e7d051606c814496d714cc23f8eec96bf38b485285fd16be055c4618b7316d6237a5b9c5fd027e17242e9859d11512dae37488cd11522d8e299847f1a852d7e71685fd062221ca5aec47f0a6619943338e131ea5278e4f18f4d1da92d3610a926489ef161427b4b4b85020a6a349c039024202f43494015840a0052523c1971cb5252e19281ae907b0c5c7af467f843e0a6a2edc5271bba145c317862d073e04f439d42f38bb60bca208c60b0b4e149c1b3862d087a1042299c47f0f521e6c299867f0cca199c2ff894b107a165472a892692971a3c33fc7a908fe492c256867f0cbe1c4433286670e9e17fc2ca88f7124a2d54252887491c316544a645338a6614f47e2467f8b2249d22fdc2cb20ca467c21843cf8aae02541e784e3119916761d390011d2d0f3e23d859d1ab63be432f83cf0bf619fc67645fb88f63be42ce8d5b079e19ec46845e98b9e49ca1e7c47b1df216746ad900b0d021a0c4678895063621ba04ac095079e11ec2ce8d5b08fa2d542f4924d117517a623e847b0b3a356c5aa886b2016224477c831b0d0222e21e7c47b012a18546bc86810b42402c0da855710e6237418d924d11bd0c6e1818b4c812b025423e847f148e2384130c10b042f186c14082e105a20a6c082c21722a503fe181914b0e0e1f743ce85cd0c9d02564a5847f08fa11ec07f84ad16aa22f404a837b06ee18642cf851707c627ec1d388bd095a18f47d7810484b741ec0418fa6820b02ac525857522ce1dd4136858f020a2d8c5fd8d69045a096c4e1831b19c9041600e84ad0d1619042c39279015608bc1198035019e041413040ff96aa03fc45e41479b1e41ea07fc01d16aa02540a383cf13f6167c2c08dbd13860ddc30c859f0a2e149c0fb8ddd03e61a141e483dd149a02042bd89af060603fc3c88da322fe452c09d921c828f2d2c30c809506f6167c28b8147006a089e119809d029220220a3c619044e02541bb859f0a2e04142f48147010117a605585e8844f089c10c85fa828f041404a83770c32167c28b807b0792051a1e7c09506ee18642cf8517079e149c2fd81f503e62b040828147828e2c840d645e9819a09860a381ac812b461429384ad012a46142cf90c51d7a186428b8261015616c61d083e284c308741e985691fb62b0204ac59f1d7a46142568b550c32145c226826107a6025488183a1020a06b429390b284c317a405580a1230a167c86281e50a3212b45aa83c50b6208ac130852714950986136858f04c237dc2d645b1803a16c25aac6190b3e145c85a837f1e9607d410e8109158e0ec41e983a1018a326404041099e9642d410e81f506fe18642cf851708624844084813115822cc41e9494b88fe11f423d894b0c32167c28b892910f242d41bf810b03ea194c563843a969f437c11882831e7216140f19136969b15cc8b58654969707d40fb4b498c7a47e25a3ce991a392cfe2fb8b3f1dd247fa328c6950c9e173c3284073861201ca047c477011d2d161878e1e967f0fa47fa4b3b8bee0fa47fa872d0e4a2cde01b803d0af60ef259ac0d902852a9612c8aa496673db437086bf01dd01b60368b44966301b47344b2f80da473a596c06d1c2914e60368538964f01b48cb4b2580da463a590c06d21992c7e036909682b701b40ad4b1380da390227ac06d09e91e060368780962301b47994b0f80da468a11ac06d04692c360368ea6961301b467f437d80da0df2583c06d21d12c160368e0e960301b48754aff80da40321efc06d07bd2bee03690dc95ef01b473d4af580da42b2573c06d2161))) (q (q (ReplayFast.packedGroup 6 0x3d041934b6180062c4c5b091f500052d865b0889516c2315419491b11a1531565b08e9e987f0ba47db4bff8bc618b25bec2131ee52d860018b1300062d8468b8c85095e346c68f85c519b60cdc685849f06512d865b0800316fa056c117874297270cf47534b7d96c2127c0014b6196c20ca45284b61865244ec5b085c518dd2d8619885c519c52d1e1178034956732746a984af1aad294664e83311a6d25d66e088468eab1d54197832d18cd1d5663c833918d51d0e3228e388007000c3458c9d0d16347c19e8cf30a8f3e7c7d740038006151c3a18d1b0b0208c45058de3051e253a2a3c0030e86160432382310522052c50585468e871d0c25545478a8e355a3a1c64704621604147829103463c2a2a3cc9b067a171467841fb9d72384c299400392ea000c4e689c113da26cc1d38edb0b2a242a001c74312ea01641778b7d1a2e321468d84ab1a3e0f0c1e5868b0b8a16fc1e385bb17fe336c3aa8d1d1a26169c1098003145a298c206833f066e2d1c61f8cfb1a16086c0e681fa8007151c61f840d000629345818ab313f1151e0d483371a15016602c8b6114990bbe7238547145a29a418585ff14a2199434587a507ce3c6c861843f14ba354469785f90956068c3c182ef18b5151e2a38a4d06162d8c4fc454794a21a2c2a390c3150610fc76a8a228a8f0fac18585ff0a662dac70982ef0eca3ae42a391c10bf2430c50a4b6188fa3d7a4bac74312ea2c5c68b8c851a3e12bc3458d1b078e16fc2e285a719b606d419b833f168e342c7b48cfa962f25d4528868b162e26dc4e784810bfe430c4e385f50aee3cc4198832d061e31ec1708954962f25d4528868b162e270c64c90c317252c5e8df90c313763c043c88d6516ba0c4447f4a51993a354c19884af1a6e355c1e384ab1a9e068c0d481ab18a210347c449758606347c68b8c850d1612bc68d85c509560f1c1e58cdb1a262ffc19b8d0b034606a462a8b61187d1d0e0058d17190a04a44ba8a3713ae295453c84830616346c6858743095606ac5ff8a25816a3a047bb497592ea26e44ec89c5200217fc77949758016321468f868b12ea28e452b83eb0bee327c4c9917f0a3214bc58b4975973625d451289810bfe45fc4de852714a125d61858b9b1a3e35ec24189750b7e45fa6bdcd0b1a3635ec25581a9035630fc8d78bfe8017373400589b913b2275c8df89c480170c0c51b8a5514f20fac2ff830b0cca1e8c708800a9b9b40041818dcca00340544ec4e9fa3c222522ddc5b30b75389e2c08e2695332a6474f8c7a8a8b11fc1f485449feb27541858a768b7716ec2b74d678b360f4a5e7cd6718de02ec5e74d67817a02e45ea4ba5811a0e341c28ba48f1b359c3c685470f46199a0fac1f500692dde2fe8b769ab3353c6ac8cca9fd7042c192427384e609d40404fe986160c444334a518b2229427f2c8db22ee22ba2e6c6550b9a193a76cc63b0bfa3b647244f7b8b223dea52cca0106ba29627edd1c912013f364da917713c13ee618492289f6f0b9c0404fad8a4a2b2a7d3c30b1f3b11fc7c94f9986160c444844f938f1a1e8c5ae4b1794222c5c5374f8f93d20c544d048458b460f8a2e3c5c710893e266078c5118ba2c0c64e4dfd8ae637f40eb469d8ae61a726fdc5731bf6075a660ccc104aa09645f94013858a004c3644f7f823603647bec0fb212a1b1278ec0d920753a966c18478851f17bc1474b279e323c7225ec4bd1d492a8623f91e6800f02e400345db8afe176a42ec30321dd03f608c80fc90871344421453590ba2c9a0f0c53503c12a7e2508aa0875b0eb454f4e578af2395a791c58f1e451cee1cf873a961f185c5874f7b8bfa382a7b8c5a31ec7031473245698b4642ca2afc55f0ad20f4a7b0c4a71c6d3bee309919c88773bec843843a9c1f339461c82a719a9200e4018e0e828b021c0a24f5f80b229a23aac0b5017a2fe2276c75509d93d76188830b11f939be7378f7b24b629ba6fccdf31bf20af27a9d0d306553c7674981ff050a0a6a27bc3b1213507860f084f69d533aa478e8da09da703147694f4d81a209da27dc3a30895076e0ed84fa955b0e24556439b87362b2a5e0c57322c12efe5df8bc09e670e9c38b4f2f95ce0a8278ec4bb1e393c9e09e844a9e4302d405c8bc29e3b168c7d643f7a0c60fda78bc6bd16853bb67768cf68a7f17dc29f4ef98b16163c4394bbf817a2efa776ccb509fe33aa00ac0b700293ba6839862e9daf0cec6824e419c0e3902762c26d21413af629680808a17142c1684eb78f1a1d2a22ec45d08f13ad61998c6881d717bc2f680ea9d5b08bc3c54eab95ce0a726cec0dd240d0e6e1cd8d9c9d531a0c6d285a320d12f265e58bc706722f22753cc6f190a0ce463d4ea5827641f21cdc39b06bd3a7e8b88a99066e34025ecc33f17b13a760d683229d3308ec121856e9d2b15542b3824c83f70b1c0fd4e7b8ab23c72734c55323d9399e26d84dd14f9094e12985aa9ccb0e7c1f140eb81d62af2731c09f010117762ee8a0896df014c10c8080818303040968b6e97a32f4419d8bd29c9b0bb46724e4580a60202720cc7519c20cec66a4e3f8d1618248d3421f843e08941514e2585ce18ca5e0cbc117d202cc5e34e17816a2e3a5d7c60f175d385602780bf01012f0605c80b5178116be15390f68b5b16bc29e85ac9c1f335463a833519c9) (ReplayFast.packedGroup 6 0x38f42e483a70ba63cec22840eb8bf2395a046c5750bad01e609486c680db086476e40578c8e0a42020c3091bb500862fc8b9e803b03441cf8ae480030074010806d02ca010402b84d300a2000402a804f0e6e1c645858251158901b62b28041003a019403580570042134c03683e31ebe12f40c0406d80ae0084269801d0082014403581711abe101c579922d15b9007602b80210bde05cc00e86290539007601081730bde0a742b385ef004205a417f817500ae01040b984c900ce014403585e10aba17b474a8f810ce600746af84070ebe291c169878915aa48b4575405780ae01e402040578ace00840ba805700da01042aa90430b8a0932036c04100da01e63f7805500a2176202bc02100821fbc02a80510982015a036c5e10c5a00842b3855502ea2a8c126405782ba2032020c04100da210c01085550ace379402b8ae880db015c01080410276033c1cf80810aaa17842b3873b0c5e088c12440578042010409d80cf073e02042aa856701d5010626f84e100f2010402b8ad68083139401080cf008201b404691e90532213a272c0210bc218b424a863080f301b401085e109822f42036c0210bde01e401080cf0ace155409c806d073e0204075c76f04420922036c021099a32b40b4817302ea01b203cc173053901b62f085650ace13944048abd01d62b3457681911a2500860108079108601b203cc07900da1784551862e80f301b401085e10c5204f4315822500f20a64068868d0e762c7c2e34737811a20842038aa71741171e046835709be138459c85c68a771314752407980da17bc150823f030601b40108629044a03441cf871d098a3c9c2038ae1245a2be2036c02100da18a458a406d90362ca2010c06d00422b5c27084df00af2db403c402180420a6439b805702fe008429d856701960a642aa8041049114ee5da8057804205dc80640218042015c56d87710a76208a56dc5e10c5a2a8c40dc81b16c9208e0108afd00da11e42f785ed0bc2462424e801d0ace17bc17f808d06ae0b841928b8690370cf45c0477181a2010229dc5670aaa05bc126410f83521dc2036c5ef00da2b5c6d4853a80db01b408782990e6f05ac5bc410f9036060c7678627097e3a8403684ad011a00f427084e5021e000481b8b99163a2e940ae82e12026208c34f87370d762b6c0778af08bb317644064b878f123a8a40dc06d0bc205bc265862d15463a52406c08d09be20341ae881a80db01b456b853b1546088c8f442cd81a23e82036cecf097e2e1c14c82cd00da40dc5cc901f01e22af2767c5e109be1384767501f809e1fbc0ae8ebb835a1eca5c3c5e1170e18c42658020970f05f42b38eaf0aba12dc2658ebb170d3b3e316902507b23b3a806c29916f12e1e170801d064a1e245c34ea1a0a640d25c3c08d1d422e1a805c223222136a6111829a97a3135c3168da90c612c460ec823916212f265e88bc8a00306a48794fb79eba246c18489b49983222491a889a804700ac011802904662c42657c21d24452eae5d58cae97e3082459e45299982339465a825d17f507fe6e8852903fd092e0e6824a975709545f8450b8a16211a4e4c035158e2722564c43300aa2b22530c92f04da2982427cadd07f62eaa210c421109d3af611f8ebc9f1b084c8bc4f898892111c0404ebda4de0742741c30f0c023a0c325452b8a563af25f8c25917e11e2618587889ed3064421b4caf995e2fda71fc393216519de2548e3f0ced176e34285970bb513b62b884ec9b9b273c6e6898a9ebf013c02a8d6682c3127c0b04f5989ba164c5a44f1b814242824cfc6030c0e267a57fc311061e23ba569ca2f123a38a44b941f58c324614838837b03e905860b08ad315fd29462ff848314a13b662c68eb4953b137476c45cb8e8a172c54e4ef3a466459a762c22d062e3e3275ac5ff09064862743ce731d0d14b67ac8ade86ef167c1bb852b217907ce305852d03e5376611683091d891fc661f86308fbb04bc7df478986221fc2348c69106161f743c48dd905e53ace2fe89bc9d5b44fc788802d00660d343c54e9f845a35aa740c519159538e60f1907e9b9b39d449a4dc18eee444a624c40b08123122179c2f31d6536d62cf910e9a2f0c5c68b4db18bca18c26c7cd191882102c6904d7f8bf2007a2bec3e70c0e09ec2be4d7b8c0e09ec3c14d1d951e343a68bd1bd1afe0bd2689c55d17320f4a0f9c1f320e133ee2f1862e99e33a546eb824699c717146e14c6fa276338c1988c6e97870e641af45bd810a021c5e145b78b7a16dc8534cad819e36c23e1c52720410d8e2cd87c306c531fe3078fe098ef197434545b181a2170c2d846218c4217ca3aac75518fe3ad463b4c9b8c3a04bc1644c67a4f633841988ce497b303146da4bd197a20cf45ec4c558b8a1a2a0a2c145200e3dda153c645075e3ab471340f9854e03e25bdc059204d2d86582829c965f10241c38442965b09e414e41db8b0a076a591c3a1204d13a669f8d5509d232b258bcd5318a210346a743559b1e091a177c43f12f901661cc839306a9002e14d8fd70be22c94237400380062cbc59680590006155432e800b16f501660018b2f0006155432e8b2d16f62c5c02c84e1003a392c59182ef066227348e389b2965b2cb40014a518b1a382a001cf0f000501e603c85b08007000c589800323ea2d843458d1f14a2)) (q (ReplayFast.packedGroup 6 0x4941ad8a51074e147c71985650ef217c41d38a510aca15d42c68ff106fe16942e485d10bfa2524116921f0e8a1544396813f0e4e03ac53d82e11d9116961d38a510aca3fc41ba810b162a11ec3078df30f463844667813f035a02b40558acd0fae33422b2c5750b1a249c136822d1ad6291471c917f147e1464770451f94a2242c4e08311091e042c2198367210e0dfc0da86dd0a063a044ef435b8a3e049623b83590112036c2398e47024a39cc192835b12de26cc48c90090efe199c3d3813f08f61bcc38c81b086b711dc044835901b611cc72381250aca39cc76c83250996183424784ad192e34cc1ed812907aa3e8c7f68ce51a5202f41ad86c68acb39cc76c857512fa249c30090ff04da1e9c6fc88610a324832092c32513da288c24289a51d12254411683a70aea09b43b58a890c162544136858f0aea0f6c7d18b590ed204921fcc4830ccd04962ba87731de216a2044c0db08e602240928a67140615ec1fc89cb060613ac49843f988e617dc50181c9071738b44c341c9947624c2092c08908e6036c2b9838b07f215942fb81c9091e042c21985d7024a17842fe85e706fe24ba0e4c5a50bc217fc0e445e18b1a26f22d2c5f723fe1e446b289b70bfe3f6a2b2c9cf063624d21fcc3f9071702241c544e1a1fe25521c5c473071617dc270829f12c913862fb8aff23e62ad4477438b940e160c3cc87570f8a24d2044c0db07161384044851f0aca26c42fb91bf06060c2c4fb864f091e042c3c884331aca0dfc70f8a188acb1694247810b0866279c09f85648b4b15ec8df89bf060613ac492451f890a3d02044c4e10716036c28f80890bee46fc2d2848f021610cc2f0837f0b1a15cc2f38eb31229178647e831106fe01740da45a5921e0c6c4d3408988e611dc72380890a3d15961e481ac8a4b0c6c48d451f871612143078b390c6113861c583f99c5a036a1c5c4cb07150ef629285851dcd0e2e1c58359077a0fe44b688f712ba0e9c2bd830309c10fe62fb8b9b0ac90ef64f58a2113460c0c1f485f70af60c1c13d864d0f1e1e643028725150e42bc1ab835d1f5a2a0213fc27f247902262fb91ff0f321d5c3b187250f221e5c8df858d0ae612b44f3915b215e3f542d5835b06ba084c5b486ad0ea2147c4e98088871715cc2568359064a0e2c3c4858d1a66325c09485f7237e2cfc8f991ff0f321d5c2d58fd5017a3e3413687c887170e2c48d831b13690e2e1c58961063623ea1c5c325071617dc55a438b921a0c1c1818d0e86b3438406d4125956a240206dc4e308ee11cc06d8125118d072618d891c824b036c23988c501b611cc45185f7156a21b206dc4cb077902262c6872b167615ec1d385f707d213742fe909f0f0626f404481c901b6050c91e86cf06b21cd41fe84030716049422143bd88ee17843b885a5115a12b4471858d0aea3d0444e830b064e1d7c4458c971a662e2c3d387a30c0209ec09487251c22440466783f90d560ef258acb6d1ac116962d288ab111e0c6c43445a5874e15ec2d2889b0606138443a45a5962a160c3cc87570af616342d285190c6a2ce617282e319fd2c562bd91bf0b061e643c887571aca2d944448b9b11351dc62f0847711ce227c472831b10f1178623b8b390ee2178445688ab10d217dc8df858d062209b402e88a11f0a435445445e188e611dc1d38b1516e2238c2f088770aea459c3ba87730e4635941db91c906ba2d7c8c988d896e3238c43b8d6106222db670987a924952c5614490cf13cd1dc659c84770ee222b4455887d061e2c523b8cb3908ee2ca43b888e30f4e16342ba8757225a16aa5b2cfd50a3243fc5b8887e967322bc23b88e70af6160c3cc875711ca459c43c4b299a8e3cda58ec60d158e2a8a58ac5f723e621f2167c58d059d0c6618c921896232afc5eb4b0b89ba164c2a84023926609b453240018002008a57ec0011621108600084208fbb00043ee42a780020a9a310c0010c410b0e00082c28b6f00042db4af98002326a579c0011bad2bc60008c7e95db000474c45bb800216ea3a1c0010e852bae0008e2695d300047f04ae58002403a570c00122ad0b2600082c895bb00047744adb80023efa11ec00104792b5e0008bb289e7000427947eb80021faa072c00101c9235600088d48bd700042f540638002018a56ac00121952b160009242957b000480c4aa380023c22523c00120d5039e00080e6933f000483c42b380020aca4bcc00120e525d6000901a916f00047de484f80023f8a421c0011f81187e000861e904700046c340918002024220ac0010829206e0008dbc8adf00042b745f3800217ca406c5731fa9202630687f08ccf16541f486670f4e1e8c3f7c7571c2211442a091668ee3238c2c6875f8c96222a39dcddd12aa38a448047379bda492a1b7c34906dd1c660508dd88d2335942f6468d9d5a477a339cf2903c6189c15143b3805a00cc1d9878a8bdf1e2470f88f48bdb2e6c92e45e19176120c46345d985020b422b2c9eb0aca24222ebc9a9063624422e3c30b1125159e82387288acb257451d89b08abb00044ba45558aea37e2296c5ff116d13964bc8df083ff373c0ff44e18b2a3b1215ac3030d2101b615a806c89bf170c29642d381a2338a12dc0b304b50a4618191da8083163c020428f888e2eea128c581051d08662ff899e8303134c7e9415d9bea) (ReplayFast.packedGroup 6 0x21c05441c5881a1b4200dc01b19de014c07c839f1641006e00d80c11872103467580d7078e33d200dc0d719ea065c672819517f61f4c00d80530d9d006e00d80f91641006e0608c3901ae33d40c58c5301b20e5467784050d921c6c0ca8bfb010e012407c838307420e641c98ce919d600f41a4836f003613f477681c503f11f4e06b84a519e90e5606b8cf5032e33940ca8bfb01f204ec1cf80cf0102391465a825d094a1f4a06bc0f901ae33bc09d89f501ae33bc0608c3901f22b542078ceb00aa0e545904ad581ae33bc1cf80f91642030461c805519d62ce436482c515aa307a59cc6b50e3641ec5538b3917ad035e59d8c5302ca06f406b4b3b818230e420580d9080a1b145de86cd167a2f5c5a3819314772dcc5fd40d7831233940c38bfb018230e4205843d08f603e406780d70102391449a86cf996a09743e940f9967e030461c80f918a628ec16a818902ca383c87b8c1e81f328ec07c8143967631d207cca3b0182050c61c86cf17f6064c67280f90d8a1aec3668b4717ae05c480e8c1e968f33940608c39010a14c2367ca3b167a2f5c6798173183e407436786b8967b05d4679453193de338203fc04d040201dc03f805f167a1a9467b8387070a33bc674919f0a620f8a59dc1b716752cfe51d8b3b85aa390259cc04519d12c2e026803d070a424251dccd500ee01fc02f8e7907c50d8e0b58c52808b017c815859b00890d2e67b805f071a0e246748ceb20560d2c1b146d1878e33aa367c6af20f50bb609492168287030461c80d901aa28ec62940d7873e0e6492040c1825a017c060818f1fa1030602f80c117f62b5460f8ce51616061462980d7010e338417681430d9e1b4435e86b51eee016c8304b11825a3f42585c12d15d7017c7e84ad582e633ca565c41912f1017e679805f099a31d255ac215167928660d28c6680bf06dc02f8c3900a2169202fca1919e6131467784b719ea102c63a811b095a2a1c60f80d51ac61b0c36981bb00be037a543c16d02ee2c446294a7b82de314a51dc165183d28662668cf293f3421c67549f7816a27d65988bfa8db72d9c0948127023604846778cd51872307c291cf2b21e60d7e16082b7083217ca09ac7e918cd01161cc835f07320d945b380cb07322bac117823d1946480c27385230a62408465a905b0db61abc09a80451c2a01445fd8c391666307c0b8816b18ea314c05a8f76826b2d9c11e8135026604e4151413596ce08f46518135183e2ccc61c812f1c8104d609a8e4093e716040004745860a1d124f8c05f037527be1768b348a0b164c0f3850493a72fcc1548be6934f0d6426c49639f5e0e841c9850e92c31f84164493580a239b22aed1630aba3b42487c22b19f123ee8438e5908751e1e1ab9087076e0e946fb83d28aa719ec30487871b2219646d588bf114a154c6a188ca8f0f0c7c3c348e19d9a35bc6ba48a398ee196a450cf0f0b0e4222418cbaf1ea23d0429b8fc6903704dc08288308fdf183456a47cd8606075a3bdc1b11fd606b23bcc3ed164a380a3b8cbf506762fda3b4c4b10e9a1fbc3a545e9862a09ec26d85f90f061e946f941f5a30a01540fa42fd9ea60bf21fcc3f923b21a3c78785e90b0a17fc50184830cca1ea434c84771b2e28321fcc5e90b0a1da48ec8f0f08ee27f41fc89128ed335742c24745827e095a2f4c65f061e0c447db88691c5a23aa2c2c58513f21b74343858513f23afc36e45859142438432485e8822b045407185848dbb22844f8876913f61b7487089a68dbb1b743a247698ed217a487d88a08ed319ec3b446dd85d617a448786dd0d1e27da36ec6dd13f619ec7548f408dbb1b7437489f08dbb09b43078309045a0a0417091d91d9227bc4f98b5d0ae21b743d389f50b3e3c8a2f4c9a7121e27e418185e913e615dc27589fb114243244f2868113ed1da64f288a08bd327e44d3890f1e520c0c28c852f13ee405c3ba8d7d0d2a17a47dc475f8cf636623a8c7911b4639d4487474592c62e6c4fc874523b227ba3a2d1f10bf227cc7948e39121e14646c989f48e3311f450344fb85023d045d787cd09f51ab60ec8b1c8d572c2c7098eb88ccf0a1466845039f6a140a111c2730b0208c486d824d0446398a281c7890a0517861198b468baf1dec0828f3e8b53183c1648fc88b4b13141ac45859e563ffc14e451f8b02206a285c0f51d050c6630085950631140e47d830712190d6e6988d2707f6309a1acc3d9011109461878880824b09444a740db8c022612044c4e301b611cc23b808906b204945348a65139a0d6c53289330046281418585750a3e28b4247810b08660d9c843850306fe298a281c6dd0a16140a28fc30b0bfe46346fc435b88e611dc1ad450b8a322b2c52e435b931229a487f87a70de6273449983250efe376409f80a11bfd04961ac808901b611dc0928a8b143e27a41ad830b0a162924247810b086625348438a1f0a162924247810b08660d9c50f83a706fe2a1474f85030af214645658a7e8a17238475a435b88ee02240928a1f06b2036c2498a8b1f1e26841d389e9129a0c942ca8eb514921834714877f0f4e04fc91081b114fe02b4055858503c22b3413b8efc824b0d6c0928359011211dc06d851f12323edc1fc89f9091e1de408585f108660d9c307856514360b842854565a31a140a28fc47701b611cc723808906b2))))) (q (q (q (ReplayFast.packedGroup 6 0x234a07ec135026603f444a830b0b1a37c43d391d91b3222fc4528b151542218423d88cb0c1a066e7888f29073a18947f64135826604d446985fd119a176c4678601110617fc459819b23b222fc45281c5162904d63af813391a203f444a886f026604d434081f8826b03f444a886f026604d4468806f03f30c6c467406f8c12190c0378e3b06460b841408baf1e8214dc30f841505a2206c225419b90de03f41848894826b234407e8895114a38e44658b2b24d2074c28c8f3f1e96220c2be88b28267234c43788d10bee03f444a83010bce220c2bb82e105023b2446540fd81fa154c09940fd8f6e234c07e88cf03361e0445f88a514a222cc30688e1026a384c3d490ff11060a2479a886f060a47249258b5f038b11ec5aa40fd81fa23820d0c57b1e6503f60ab88bf027e1a3c07e88d08337168c32f868b0336220c46885730bee47fc3cc875710de444c28c8bae8337234c46885f7053d04d609f8157199e22fa099c23111a23abc8ac813f117e03f64f388a481830384789408592ea10e203fc0dd02221bd45654027810a2fb40cd8be500fe009c035836117ca01445f3805317e62ccc5f780c117fa0a4c79c407f980e01445f380ef0d721c5402a8c0906920e140288be701822ff40298bf306d60db403f8c12810b014c5f9805117ce03f45f280851e4202f400d823f16662fba042c05117ce03f45f280ef0d7e1aec01c811b00aa30240298bf3008e2fc4609813517de04cc34f8053010a2fca099c0551812009c1c28132826b01445f380fd17ca03bc35f86e100a63db45f940fd81fa014c5f980c117fa0a645f7805117ce046c02a8c09004e414460383850dcd03f67908177181d0306029805117ce274c07e813501822f9209ac135033705cc6074135826a2fb20a1c339003504d619d8c008267323c60340fd80aa30240288be7081a30340358067080e103c2e08c1081833d9407e407f881a01fa042c201040a006c06885c304ed01fe3158c0c80bf012c76540458d8603f200dc07f19de006c67a81350266307c0228c75018230e402f82c50d8a33cc0b48bbd0d761b340ba8c5319c22f5c042901d13de33546728aaf1475006e0998c1f00fe33bc0228c75018230e400d805f08160b143628cf30d7605a4629901d195a3352099c05f008a31d400d81331fa104d60228c750182068203fc04518ea04ec00d8aea808b0114677813518a633cc0b68c1f073e050c5eb80b9006e006c36d81b703362fec02780c507960f2467a8ceb038a30e406a840f20761b2403f8081027a39020e2c1b70389066e0db819b187207160e28e408337050c5eb8083008a33bc09a8c5319e605b460f80b900361b6c02f80d50336101c29880fa83370e7c0db8f271c81050e0a18cf2814f1dfc053414394f604d60a181c518720364024804519de04f40cd813500361b6c02f862b19ee0d2c0fc8f27080e03ec36487e71946088470a8b0317f507160228cef00362d9c0e2419b808a33bc00d805f16ce2f5c1af813700f230e40fc819b08950d7e09f919883f301147d841c58262188c4b0835f1589066e06c801b0db6101c7be4135803602e405a8bd7209e2fea03cc13721e63cac06e8dc708322ba2022c079033606dc09a804502f104d60cd923e80f3050c03c81c50336307c91681351871071600d84071af206860e28c38833733cc0db8177226239020a1c1b71c8103e635b8f7680f333d400d8079080e1024675840b187243cc21e819a80f333d4257801b0db603e4675838700f2110c05c873317ae1c540228aa719d103e667a84af19e610f402f801b11661b6c06b80f9187210a40a1819ba10e49020a1c01b00be2d9c795816d10460b0c6708c531c9a225207cca870729035e36586c30e121b4c4f884428037035c5fd83c901f233bc0a18c3901ae2fec1b18c53034233d4205801b18ea12bc0cd8bd7017207e4675436381ae2fec00d8c7503362f5c07c8cef028630e41e48ceb081a2afc25783cb19e9066e06b8bfb06c603e46778143033630e21b1c0d717f60d8c364871b008a0f246748aa719d50d8e0a18c39003631d41628f1d06c6307a0cdc40b081a33d41e88cea81f3006c06b8bfb01f22cc409b813d1006307c06b8bfb035633d41e48143187233ac207922c8287035c5fd80f90286307c0958b3119de066c06b8bfb034e33d400d8c75095e050c60f812b009e03e4062808107060e4c675836f881201e20cdc01b18ea050c60f80b917ae05dc6794143803631d4076814301722f5c0229241003631d407c813113ed050e0a180d717f6006c63a8121034e33d40d280f90376200c257812f166233ba0a1c01b18ea048407680d717f6069c67a86d70e6a050c6779241095e2cbc4fc414381ae2fec07c81311661035e00d8c7501ae314c27e819b18720dbc05a805f19e605b40b78c1f17ae020c1cf81431e4e101c6b185319f4a1b1227ec01b18ce31d21cac2c5183d0dbe06b8c53003631d41b78cf50346319a1b7c01b18ea33bc09484af23ba1b545de80d718a633cc05a816f01362f5a06bc0d719e605dc12d8bd681af006c63a8087016a035c35980a48287335400d814283f30e1c03c40d78d7a006c63a8b43183d006e0608c3901ae33d40c58195032e314c5fd8ce5010e006c35886cd0a61006e06b8cf5032a062c629819719ca006c65a8bfb04ba) (q (ReplayFast.packedGroup 6 0x12a42d08b51060a138c01182cb060615cc2ab87cd0f321e443ab8da305b623c41778e4f0a920d8c8af891e85b7008c16587cd0f2e1cac14f855705b60bc447988eb22ee3b0c47786ff11d90bc63e687911b461e643ab83030ae6393c0e385490a9e0bc41b1cff91e950bc63cc87250ae60d8a16dc02305961f343c88da30f321d5c3928797053e0c0c2b9863f0aae0b6c13d8e4f038e153c17886ff06c71d448c8892085e30bc449f891522ee2982178c5f71e4a0fa449689110a3649a216dc8f3247223d214fc0230596155c2d08643053e144413682f105b623d21a7c34f1e210b6e16d88ea85e31f343c88da30606393c115911685df138c18185730c7e155c47889370f9a17dc13d87971dca3c9409f83e507d23e1c49542db8606075c3cc875722862e32157ce4f05b50a7e01182cb060615cc14f916b0c9a173c7798fb8853f0b2c0118303095216845a883050c1215cc157829f0aae190c177822b0a9237f428c839b0c650bbe18181d70f22368c1788e4f0b9e23d42c58bc0855f0c0c16a83410e1a1a544d7429f8aae1442011c2ef00e60b2c0118ea9095a12a46d08677060a19ac14f8363082e1084136822d0b1e155c28882ae884309b41aa917d0df10abe5318a1b055e291220bc2cb00460bbc1b1826d045a163c2ab897d00e6262423e808d12dd0d8e17784ad0046249c2548ea900e624cc23e843f08f23542177c2ef09c624ea177c29f0596155c271830913221444539914306a90a7e01182cb0c7e12a42ab85a109c618245a88305053e264449d8a6d146e105c13d822d04da136c2b8860707ce17e41b1429f80460b2c31f807305de09ec14f8927128624cc30383e7087e17e426d847d0bbe48c214fc07300460a7c51f8a5d07ce10fc1ba429f85de0b2c13d807309c6008c31f84db0ae20a7c51684150db90a7e30383e70ae2136c2fc85df053d0bbe03980230aae25f447c82ef13120f9c1bac47d0ed1008e271802284972b9c2f941f199ba33642578c68815b472c70e837f06ee07c472281010fb1008e25485a11c6e10e484183050dfe0b2c2ab80ad0046472c70e8f4b0c4a10cc0d28ec712c62c8c1254023a27a39ac0118375129224644a1858b23a90dd6116858f1baa16ac1d2877307a61bb478d40ad8dfe10e41bf837500463ebc0564417932224ec539839d14d9008e011826d129224644a183a70a3635fa056c5570dfe10e48d483ad08f2410c309844d082e0dd41bf8b2721ca2b340568bf9204e096c5ea44178c26190c20b842115ce0274678444d880e339c60e8423245a30da21cc5a10952184c0cd8e36882b0e9c6ea43d186fe3bba1b0c28521ca076414d8b270c4e3d2a1afd12322fa00fa1aac60504da1e7c28287610a863702165c4a906be12b487d855706c2257c485826d00e6273416581b5073a277c78881e320560d521ced0d10eba2a6a165cda10b4238644ef839d0c52189c7a58db50a1e270474982cb08fa10fc274439d8b4238644ef890b0b1e0e7428c8ee113650e763048f4b1d5218ca1b1cf230d510d8625483610dfe0d7c2b990fb0b4245b41b18900872b1f3c20381b50e420dfc295810108650d8e2b98fc50f321c9425688fd0f0e45dc788890486c30d7c2b990fb1f8a1e643ab87c511fe15cc7e287970e5617dc8e183571e22241476188fc86bf43ec1af84e322de240a1afd0fb09c6275a162c32108fa272a157c47d01190776263835880e712b4250814d0a6a01cc0ee82af104a292436e89270d1a163c1368f111fba28fc3ba877306ba1c8c37683b904b637620eec535095a2a7c25089c1136627a448585750b42459c3bb87750e561c8c76187871e22277a039c4ad153e128403989b313d2242c2ba867703ba09b48b3830505aa1b02039c4a106be0534162807305ee09b42c783090aae07744b782d50d823f7217bc557134101ce250835f029a18fc1f3860704f601cc42d83b305ed01ce250835f029a0b1413d807305aa07721afc14d0a6a2a7c25089c11492249c2ab81dd12fa0b5413d807283bb12b40a68d83153e0d840ee89c114921b74493858f04da39d49198fdc83bb05341b08f030be20a6c0e983f307ca155c6c185a1153e0d7c40389b313d210fc0108ea903ba277a1b0c14d1e0617c414d81d307e60f942ab8d830b421fb44b789a105de0084754899903bb3f2c28881dd2116194c0f5435f829a0b1431f8f0307e60f946c1827b0c0e39d4381875705ee3aa41368fcb0a3216b217bc43f05ed0b1631f83e705890abe31f814d07ce0abc162c7db12320ecc21f8557227e23e44a1827b0c0e4522157c2af0aae3c0c16283f309b644fc4cc42af87ce11341528f03058a0fcc26d860704f618fc21f82f704da0abc89f8a14858b168478185e307e60b144b789a10aea44fc8b389990eee0d2e3958ec2858b0f9c226860704f618fc21f82f704da0b1217bca1f229244fc53f42c584f60c24116863f055e44fc89e8a150bf22a5c3548f2314350abe2c7827b061208b47ee87770eea1dcc3be86f71afa1bb434c82f71ede12d405a833b028a0aba14fc77522cd0816244846d08d615842f18fe683f3146c27640018b02191400082a683d70ebc0a6849f0f1507160a6848682cf324c0b38bde826b0c2c5b1413388fe1d043d381eb08a1031e06381c281fb04cc07e868f119d03f609980fd0ebe) (ReplayFast.packedGroup 6 0x20c05980d50232103c72180a4804b00143d6814b0cbe0c441b1400f800a003c3d6800f000a197c01287b502ae095c19481e884af11cc23183b083d301540288d35188634ac2078d850f650096007813f000a009412b80fc804b0154028802521761eca012c0050eda16341ec87bc801f04fc002805500a244140a6814b060a003c40f87f708661fd41f5876d16d616343fc83d91009003e882814d027e003c0128477014f1a3c8214025860a001402a8051014e07a4262843300d20092053c30510660c0c3ea8d170b921754771400fa20a0c14002800f0e0e1eac05382f103d220a44198e1f05220bbc41642f187b2029c383879d000a015402882f521760bc217ac8330f9a20ba178d1950049029e05386870871029e38387ab000a029c4148e1f105a0bbc9258d5705e220ba177c0530902387440b40a78e0e1eac0299195014e11fc40c8e1d1c3e20da053c7070f561c147098452801f44141828005014e003c0f482db99da19720f4c305056a095c41f40a7800a014c7878833060621745cd82f5197a20ac0f481e3194d003e25682db000a013c0288027193a314405a811b03761b4c35780a7001d0b6e002805500a2134421980691e1e0092034c5ff1e09009615a8824800b0014242802505b621040028055009e01440358ced217201a441a9043102a17142df868510c60bbc413860d087636548bb884c85df15ec23e83eb0f2a02648f540698782009616d800505de410c2d9868510c611ec033806500d201ac1e18025093e129428f831285e3015402985bf0a250b6e00286830d02410a002c00509c60b6a154ccbf055233f2102c47304090b6e0028ebf05b50b6630782d885b7001416d84bb096e0bc408e882685b7218c210800500ce0194027805100d201ac01282db035a20d409f89e7102910e6676865688430014033806500d201ac0e0802485e3019c032806900d6123c0124005800a0bc402a804f1076113220bceb71b2d0bc61788e8f13ca1eca178c4071042047602a8051162d0016420846b000a105c4134005884220d421c8863000a21348bb8814800b10e4431846b000a14642fb80551a9e014462880531996013c01382f11aa618ac177852f1a0a140442f811d055200547c242f180ce0194034806b087a0bc449a400580aa014c0028d5910a911ae210844d88f210e621c90428843410c2108863087315fc32c4421902a0f0424b882708f621043c98582882f10fc4108d5287830ebc1d8c06500d63d7c1f1439b8fb621440f387ec86c71f7c18587ce85b3014c02882d886bf06d470487e283d3416c37281e886270c4c4208835101620545c88826862717f42c88e49137a1fdc6fa87f285ef0a44724873d0fed0bc6252802485df015402988550b3e3cb216dc04f00a2070491542d985c2176216bce1d09550b2e02a80530b2e4312162c8c908ea239a157c4450c2e167c28b8f4b0746387410e82af242204c45aa85270c4a0f445988d8b1f86157c1d683b104950abe7a583a31c3a087430b859f0a2e0abc04080d11662032c76390b904990abe20c87d882073d2c70e821d126a040c67f426b874e1aaa038c4a900e1099625485a300e101ce254890700e3493400fd0fb0aae008c03886ff003e01cc4ae88f7130e08b41818f430f3225b42bd91771eb2265c288899c80e7007c03886ff004643ec132807304d645dc48b426ba1f6008c03886ff003e099403990d922ee26c2132c9cb04ca24c2039c01f21f612a403880230aae420c18280730b4238dc309826503362772132c5f703fb0c0c055ce510c9d01ce484894104f60c0c2fb83e90a221e3c3028946803f43ec25485a100e238dc37f8e7d2106184c01185570cbe25344f482f7045a09ec242801f033629fa00fca7514ca0fa418284e70bf201cc1d2911508f2287c1ae857901562e8c6a0843d095e074c00f880f0782063c21940aba292024c3028519243501ce4a68073150a02b41bf80ab07a501ce2c9860503ce41d479283670de20992038c02321f6155c27180710a2201cc4f482f7149229d453f863f04f6181c1f3843f2292287a039c55709c601c4288802321f601cc4df89d513ba0b143c98f0080e7155c0388511004601cc492897b21b228f2039c55709c601c42888023038e263c4cb843f1e1a25b2038c4e3004643ec254855703fa25344f4885910ae0bdc5248a8514ea290c0f3843f1b4201c4593807314ca11f466486291b4a3eac65c8277067232ca038c3e703ce164c26e827b0c7e39d418980710e061c0416b82d904d61d8c3c1879f0a0e17e41b48f7283fb138c33b8305004643ec254855703fa0c0c157892512f639447a142af8bee0c0c182864307ce327c4c788f7133a3d0c3018791055e368c23e914b130e04fc893866b060617dc1f38c9f131e267421f8f430c061e3c3cb82790e563d9c076829d0c521f7487b8c3c855f17dc7a187970e563d9c398829fa1ee38ba0fec63912ba24244df81b513aa0b1421f83e703ce17dc3048da1053e18a46d28fab03fa09dc65c8cb3067e0ce4783429f83ce33241af8e931e3209e414d40238596008c18d84a90b422d4418284e3053e008c16583030aae0b6c3e687990f221e743ac87571b461a6c1a08343024e0bbc47987c70f9223c45a681b91bf616b42a4851d0df60aba177c3030ae6393c2a485aa85b7))) (q (q (ReplayFast.packedGroup 6 0xd742878a4e8a270fe4508450f86ba0e9c283ca6f1fe628c21fdc24903c60a4c2c386590c822b9483282e91ea2187456d875f07f6438c4a78503184d13f621f835d144d0fee21f83fb245a311a143c3f9087e27ea124c5870cba11dc0cd85a30a8e0a8414385870be2197423b819b0b46091c1248f9b16f6131a03bc0770b0e197423b819b0b463ea227cc77117d111d615c8b4a839f11fc6b6853283371ba42c381cf09fa1a3c3af8d9908ea43845298a0d074e29dc7fa850708f613e4306819b14d614742bc87111c3e35ac48787a68a0f471c2fe85ff14e228d4280c4a50a3913f637481cf01f90ffe032834e85830a0487982c905820a720e7c68f039d0b7616e81df16950d3e30d8ae880af052c118805685632d8c52041cf8ebe073c15884ad09fa161c1f4834f07fe14046b08f3d1442144c09f85330d3212c42528227144217e421e860d0a3a01a43888fbb153a26c413d896d0a0b076479f4501869e073c27e8e130a02288428985328a031d0439283a706ba15e41db43ff869e073c15891450a090d3e0e782b1069e101c1ff8bc50a090d3e2878a4b095a13f428081cf0a0e18346cc86410ce63c441a7817705a633c2287c4fd039e141c6cc850f0b0a1834252819a8a270c141858e5f1361143e5b1830506160c4472f89088a0f2a045098b63060a0c2c72f89dc87ff073c15884070a0a358470987a907fe2a04930894087ff366421f83fe839f0ac425684fd08ea299c28781cf14b636ac2838a2b087e17fc33287a50e560ffe3398f1101da0ffa0e7c4fd095a11d4533850f0a02280c15881cf145617fc2b38ec28a1f0c141858e5f1395141e25684fd0a02073e2528475039e299a158c501095a13f423a847b0a0e143c23f81cf8c1a089c23a85871b32147438885130f4e1d641308987039e08c411789cb1262019413d82b0839f280c0e7852b03a63d6c0cd8a5a8a57089c1278249013e05dc872821f0a3f115403441cf9b5e36fc1278177039d147670e8f4b16aa02b47498caf013e093a28bc35d0eb21c947ad8d9b0771144e2fe8511a39224c2287c4ad09fa11d4283847b0b0e19045338a21074e0fa46cc860d044e143c21e8069045e0fa451083a70a22076c54085f906ba15e467c8ba30e5a074c201828501da0a82288c60d0a25143e113860d1442144445b850f0a27066c2fd450f875a143c0124511844e183451088fb0a1e01a422986291f9d143e11781db150217e41ae8cf92335141e25684f914ce11f4525450587f22882280c4ad0a0111d623a85018b0e228a27ec4fd23b2231227ec4fd0ebe22ac4728f9916c513f63af88ab11ca2d8c1828efe877b182c1de44d1829a134220dc5a70c16149c155862f08363eac6d282e9163d13d6872806482070dfc24684f5020610ca27ac48d055f0dfc1574091818a0242274c48101f9092e2ca925e800b001412541dd800a0772000c005000107ae00281ea89bf00144d344d1800a1de2263c0050bc112de0028b1c844700141114089800a02221acc00506b112d600286ac824b001409244a9800a16921d9c005076512560028b60803b001400e4489800a2022243c0050fe111ae002849488cf001457e4463800a14aa22ac0051f11114e00289c882c300140b0444d800a137a153c005054d10e60028c3e80070014001400b800a002a139c00504e510860028eaa87bf001479743c3800a33fa02bc00500ad0f060028b5a8763001455b439b800a2ae21c8c00515250d8e0028aee86bf001429c4313800a2c9217bc0051641056e002815a85eb001458942f1800a13d211ac00504690bbe002854c85b7001458642d9800a2c2216bc005160d0b2e0028b04856b00145804291800a0f7a12bc00515f507a60028af4838700145734167800a2b8a08ec00515bd029e0028466810700145584081800a2b62035c005159d01a60028acc80cb00145634055800a1f5a028c0050edd013e0028ac2806b00145604027800a1e2a012c0050069003e0408005800a0094007802700aa013c0e087b2809f013c0288eba80ab0094002802709261eca013c025091a013c0128065004e0014256800f00aa014421984d3098a317464e8e1718a1019626884bf126900160348065004a003c0028083099a11dc035408380d20b6c012806900ca0014007806b09a6135c08e406b809e01440d687c1237e1ed2034c025097e12ec25b811c80cb0094007914e80a7367c330402580ca01ac1f1868f05b2009402987890009014e029859b2085014e012800500d2201c029808280d3029c300827b00d22e6c3ed4069845a3e2c1818068814f1fb43e585e70af61f92041c00506be06d47b5839122861ff2029c05500a63cb2034c78900aa014c40387db0fda09ec3008e291f161e9c3d286f30dee019c796839a80cf165412f83390559009686f800f801e009425d84b7097e019c08e848d0f65019e0078493004b00940a5814d001e11ec09f8005014e019c3fb82911065019e23d8067100e1a7439e82f7100a498c0da82cb0fc5019e18582b500d212944124025801e11ec09f80050cbe014c01287b505ae1ee472487a31c2211541d387b0804b11ec09f800502ae1ebc14891d90f81003e033806500aa014400781b702ca05a40128083031206040e1843309ae04743d9408380aa013c0288167184a34d46218d2b1806) (ReplayFast.packedGroup 6 0xb611791348043161c32e805302da437c078817701da1d7c23b91d90cb2066c2d18641006a036c09a802d004208ac10c824f007e05640e9824704d63eba0acc159038509ae7cf8246849f46a41d6403f807e144c52b80e914dd08660f18f1105a6091a01fc219246e00fa10cc2191932273c92889e0843315d4733863f049e0864074898a849f297c5208a7d04d6251210cc27b0c7e03a451785f906ba086421540e990c21cb4554403f92e2285c50389b5143a246c2fc827b0c7a146c01f40218b0e1974029816d21be05dc3af847723b2066c32088a1049e15bc13381d303c62bcc2c48065038605640108971136a09ec07440218aea3f743ba8e110042297c7378d6082b3161c32e805302da437c3af847723b2066c1fc82c502b1070e0298d9d0b0e19740b9816d0ebe11dc8ec819b06da438c23d81af141504d6320858700a603c401a865d02da05dc03b80250102089c55e909a81b70d14263806a80a71d7c2c3865d08ee47640cd8f5100a63c54151829d03a6078c0ec85e501b604d42c683f902b20b141b685071eb6282c1858753044e35940e184e5068b167c76f42c58aea35747ad8ba30ea625cc4db8d65201105661fc8e6f06da16346ae8a270ffe25da09ac0db00a60a7413c82a303c6161c32e84770ebe3d448ec80e9026a297c5378a411cde056475c41358336161c32e91d90ebe11dc7a880530546074c0f1829d04f2036c07485751e2a0fea074c47713f6144c4b88a17140e10fc30384db0bf211f4880923081b7014c15181d90ebe3d4406d80e912e20b143028134858b036c8ec875f01d2281c1f4863d00a60a8c0f18a170bf2066c2b884db053a09e40ec81d31ea21a9c3a98c910a3604d68e58a1c81d3036c029829d04f20a8c0ec81e31f9e066c2c3865d08ee3d448ec858d01d2136c2fc813512ce27f430091b90c9504d606d91d90b0e066c7a880531f9e3c5414e82a303c6076407485f904f2074c09a896508fe0fa454e887d0a0225aa09ac5f90ae218ec3008545135240243d38759192213bc28c851b1e962962074c5e5114e07a425282270ff5036e0cd91d90b0e197423b8f5100a63f3c78a829d0546078c0ec80e90b1a036c162834512b204d44c14345833647642c3865d08ee3d440298fcf1e2a0a7415181e303b203a42c680db058a15d4300828d138e40243d387571fbe459c28c911c858b17944c68a4f0c02382c07e847b044e09260f487fa81b7066c0748053054607640e98f151f9e161c7a891d90b1a15d42fc8f5b06ba2e8c27687530eb61ce428d8d650e4e1ddc1dc8fdd0132099c2878e690e762c3c06d8df281d3066c8ec875f00ee014c14e82a303a6078c2ba81d901d2297c7ad87390eee45ea074c5750bca074c5d188db01d2092409f8179013e027428f42498aea333c3a0875722ce2512074c5f10bca0bdc2239163072e3da420e40538336161c32c865d0ebe3d448ec86490c820b5412481d303c607641498053095603a427e8ae500ca143c133809d046614744c589cf14be145c183870f068a0b140db8b848a3b15d45d1822711b5143e0168029013a020227ec19b0b1a161c32e84770cb247643208ae507ca01941f783f1013a020413384fd1fba1ddc3ba87730e7238446b2921309c23d6c80489828a0f16344e889c512ae21843d3864a89fb089c07e40e98336161c32c865d08ee092402984ab03c60a4c0ec8f5100ee476432080e90c762b941f2806507de0fc404e80810c4e0ba427e89671356282430085e889fb13f430085fd1e9625aa27ec63b09fa25944d485e913fd13f604e85a308fe38f43d18e111e7a04fc0bc8e5b1f3e0bda255c2311d5e054c25a40e98c82161c32c875f049207641498053115e089c0328ae480a71d7c2c3865d08ee476402980e907f227ec38c851281d3066c8ec875f0492078c2c3865d08ee014c7378571141643840e98f5101d20fee1fd8021a46e2e8c010843f145d0fee26d89d9132628e48fb8f5b0bf218fc303827b223503a68ec875f0b0e197423b80531416438412481e31cde0a4c0ec81d3033619647a8858d202a0c2c7ad86270ea60fec6b284e480a709240f181d30336161c32e84770ebe3d448ec836d01d212c43a587491c22359425584fd0b1a014c71888010ba639844b944fd8956161c0cd91d90cba11dc3af8f510492074c0f1836d01d212c43a58e110e9a1d6412481e30526074c2c386590ebe47643208ae507ca39845d644ab8b0e066c8ec86590cba11dc3af8f510492074c0f1836d01d212c43a68757052607641fc8627142e0fec2b8923914390fee9028db481d33d44074436d8a26143c2ba836d074e226428340e98b0e197423b91d90ebe03a425590e10492078c14981d30cb2066c3208ae507ca0fec289850f0aea0db41d38bb71cc10db652b8a4f06da26021fdc1e303a61d7c8ec819b050e15d421f82b109fa28bc513897306db17e427787bf24c50ac692889bb14820c2c15840e98b0e196432e84770c5209240f1829300ee1d7c8ec819b0c82189c7a8861d05d22b9456d80e91fb2147428783fb185635546268cc901de1afc38d836d1a95143e28785128a3b161c32c8627049201dc7a8861d03c60a4c3208ae50cba11dc17480e91fb236d48328adb0c5234fc6a28c471a7a331c1fd840d09fe28ca074c1d907260d443dd80e88a1f)) (q (ReplayFast.packedGroup 6 0x308a06dc0bd017202d46708bdd04723002051c4c51a3d006600c805f019e036c68f80e5031a05cc05140e59622036e2668d1e81b309bc06d40c1819e028e8da8bc31b86421c6b34091a10e345200cc1c50032041c0c04019873e2bdc04880c118ae07142118407025a04340c6818f1a1e006410c8c22803330040438d1501da087c00d8259016e028c00c86b307121af4691846b203a33f200cc0391802021c100804d014a03e435980190d46048c67e8229044a086c6918bab0dd632fa048c1c502160602045d0f3069e3caa02fc05f03221304588405f9916078406c80e51eea34640458091242a043c62b8d0f079604bc094804718020cdc67082250386034408e871d1a22348c01e81a720921acc02f82ed197e083c15f8fd91951069e12e81a7197d02460488cfd191603942568f751a32022c09480d903c243cc1e58047067e091467040e581ca08361e38d1481cb3dd407241a7857e4302072c0d91916346409480e5025643cc8008d9d1eaa069c6878c571802212c12e8cbf057e2a3a072cd19070e322c02680d903c2083408791b51916078468c812901b2485462b81bb0da61abc68780e5034e300455281c319c103965c180e4841b46d4129820799fa083410342539a32308c01c8c8b0252424206cc41f085a03643184207840e32a2122ccfd184600e42d880d11a4608543508747236a46a46e184e70b46148206cc4a501b2107c645825300360cdc6878245212646d2129c1c3236903662168427170625e406c424f95e632a20f0c0b50796300206cc12b01ba109c5c18091069e0432048c1a91a39022e1c384af1a2a0f1c6904051819e0f8c00f8bdd006e0f2468a83cb1a42103c1e680491706036407d86c900a233f404585b7003602ec55a80910b72348a045c3c91a2a0f2c690840f01b203ec364871b154e34440c98d0f011616c46918389017f0dac057c34720a1022e199801a80a311ac0288d230036084c556401f803e05d468f401f8472006c05f808b079a2e0c1e2823d1952082c1e48d15079634840578c8b017a093c00f8d1103c212b4585811b143231020f0cf6303c23462127c01b191602f41e58d21079a480c0f08d190a12381a0f0c4af070e0dba00fc0bf0796370c00f80458112136200fc0bf1b8612b40458021015e007c11c8399079634841e48d15098a011409b800f03c20d92022c01b191602f4611817d02420664836814b0376310468785030da6103c152804484732e0c11c4243970602f405a8ce1180208e611d8243148d08466458cfd024e00e434f86bb026203bc620420799fa2e0c1038211042a32fc67084f31a4508660b98d1e83df41ec60041c5873e134c6af40cb8196003a0e1c2250732034438e4185873e3e5a060c1850181066e161832282b30fb47fe84370936039209ac60d16a504ce1fa802481b723a434f40998132456a040c021144501de44e89e50d0219ec4f4406b87da0554002405387ba10e2011c07710ce0204484806b11fe014c4818023121a39540da85fd03de036a040c06b11fe219c04080db8dfe2402040c0811216014c4818023121a11fc06d82ce8103014c4818023121a11fc2c6808081b701ac47f88670046243418292570f11020647e8d6124a20e9c3a08db9120901ae011890d00a6240c2408021121617fc03589090ae638f492a87a280d7008c486805312060084485886700d635dc480814d093e089c153406b8bea01aa029c05300ef0084485405390ce070403b88ff07b224242b98023121a11144338493095236141ed805311fa24041ca8799074e1c943ab83b724723f541ab8e81120901de011890d10ce070425481c5237e2402035d0c31209014e2c188fc8047008c747873f0d02007c433402380a62424035867b0046219a035c6092102219a029c2f1120a014c48084e3120623fc23e843f1daa23f2029c867094238ec484924d004500b623d8b55141500862c386410336168c32e84770ebe01dc02980ed02da05dc86f802d004204cc0358af1010226d450b8a110bf23edc48d858f04da08b406d80a12082098c28786f100ca1cac7b389fa81b702043af806b00a6161c32e8177005a066c23b802123b2281c48d8a1102da190457883e509ee01944fd828706e9020601086410336168c2c3865d15e201ac03b805302ee00b40b683f900ca143c82084f680d7066c2c386590cba1d7c010813301b6014c0bb802d01e205cc07686411e7e04d40358233047207d45ec82e11792096c27c826d0102251209ac0210336161c32e875f0266036c029816d21be03b48ec86411cce15d40408a5f13c210544a2413383c63cfa06dc19b00420a042c3865d00a605dc016816d21be1d7c23b91d90c82036c1708af1026a35740998a2700ca089c46041339aba163431d857508fe0e9c1468b63056204cc2e883050eae1d9c6f7825310e104d65278a5101fa28c4113806481b7008402980ed0c8202061ae85f91e7e2bc40e983e51bd100fe4c692131305008602980f10b0e19740bb8021010211dc0cd80358b46151a010c5870cba014c23b819b0b46008411585471141008606d803503c6161c32e805302ee00b40b690df01da1d7c23b91d903360084306860b007d036e0298035052e078c0e9864102b20fbc30685f2806b161c32e805302ee00b432c8641004217942f18ae51fad) (ReplayFast.packedGroup 6 0x2b44cb803f1332023c4bb81091336166433e8f611109042644280ad132e04241ec898c821300fc4cc808f12ee489c4c180ad132e11fc2ed89951ef625a201fc1dd133602b44cb83d9007e2632047c1091332023c0ee803f133507760398884821302b43478996811f26340848983110a02b44cb808f12b6266a047c0ad132e46fc0478998821326348ba8884815b22140568073133502b60108999110a02b43c887cd21c22562056cd65110a02b418888f2815b16349258e1f1be211ec4ca85ff12ee04244c1847f131a0f6c056403f807e25640ee898302ae17dc6c18977090217fc21f8ef70961077623f888503ba0c143c641dd807e397c4ac403f92d217dc4428e970f22359471a84ad03ba260c01f8d7708fe0f944bb8e49094a01444ca41dd829a3a5c3c88d651b0625dc240824b11e502ce22280b283a3003c1b18da88387046409141638506058c32382fb05fe3eec11a856d015e19c42f941a7865e320a0d2c647069e0a0c17f8dc908ea07440a98064828f051c0c0c2e901e63c520accf410b7e211a0a3c14705ce0a0c0ef829a828f0f741eb800e825b089433f41279e520f047884123809200e456841138c121a048d6410fa30e227a083c4cb0d1503ee0b6800281cb182407240f988c211e2072ce690462091c73d80e505060bfc18f81d90c8e039c5518153004a0d4476983d281cb471478540e386524012053c0a71545037e139920281b712ec71d40d785820452064c51b1bf1030618a827b0c022e5a05fc5ff07d63bd43c886550a7a150476d40b586fe0abc85f40b38382123c0224089898a133404440af88b6009a052cbb91eb5028e3228158813718fc6bd406b8c8a01aa048c30d06a901fe30688fa80c30bac743405f899e0772028c2af1ff500f60648ebc807705e422e8182806304741d88634803f36c42f283910c5d0066086811307e2038c2f54013802600c4009801f0032310401d8c230232347c8da816902ea315c5ee80b3180213341cc80508027017c600801f1a320064620803b1846018401e8d15081a004a01ec05f007a12b400f8d1900760f1c69084af0182322a030c0610079017e00f8d19007a0f2c69080c5095e322c00c8d8f188200ec61180d5023200e402484050d92018435291b50732017a030c01f0882346202fc201040e04e4007403d803e346402f8d15070e00ec611803d0032310406a80de80bf007c01d9087236900f600f8d19003231042068d15080e00ec03091b4803f028c01d8c23007a315c02f81b702f2007c60080b51eee3c5c359405f807a315c68f8019188200ec61180d50232322c0ba8bdd038a101c07d86c90d6a01fc02f8d0f032630040598f7680ff0604645405f873e033c21c8019188200ec61185af19f900f601e81691a3d00f601e84070032310401d8c2301aa046407d86c90e361ad43628bbd1916017c1cf807f01222f7405c809b18020f2c1e48fef1a2a2a9c68f8d1108f210ec0ab814d0c3621ec1918d0e812305bc68f407f873e409c7b181ef17b9017e01e84070032310401d8c2301aa046432d868f02de3d8c5ee8c01028e03ea01ec03d00be033c25e405f873e112c793805f1a461134720405f99fa322c0f0803b184600646208049042a08441c4820c807b347c0b78bdd1a4205a401e8d15210e34440b78bdd191602e41cf803b1846006462081851e4e017c69180a521ed017e67e803b184600646208049071a0854108403d991602e400c8c41073e00ec61180d5023200e4207903b0d923c9c67e8e41156a1134691403b8432322c01e805f0076315c68f817717ba346400c8c4100fe1034106407f80323dfc620405f9a3e04dc0c28c8b003231040b68c57080e3c743628177177a41345ee403d991600646208d21007a12b42578d1f1a320e7c0b681370896315c2038b0318023d8c347853a807b322c06d8019188200f482f805e807b01fc04884071a420064620840f1a2a00f4645811b01b606ec36c8049017e424400c8c410092029469182150fce33f414c8ca8807b00f405740bf814a348c1c680afa10e3442052c2a5003231043158db70551024600c8c411916036c5c7805e80ff00646c78d1919160064620811b01ae3c7402fcc57007705b468f403181b6322a00cc0310032322c02f8d21007612bc68f8d190262061201dc0310076346409890850076028c68c403b8032322c094843d0062017c690803b236a018468a838708122cbc3998715017d01866b98f95202236d201dcf411b3900c65c1803100763454217842900c246d44bc863080c3024401dc019191600c468c812900be34842578407070e110c3998715154e0dac0578d108063108c68a8419084a041c20380191916017c01d80e51a3e00c408580db00c20e241c28d231a2213c432c8479029a39da030c1310032322c0308d230c56047474d4061873e0134098801919162e0c0308cfd00fe0074611801b04261a4c6d686af18ce02940d28c0080c3085402680191916018419f871f19c20dc40688b6f09fe32fa018c0191916108c68a8407170601e4087905d1d1a315c018884320a2348c688838902f20d24827824301f23002087cb8308320d3a072c01919162e0c093812101ca33f4611810b0a4500ee5c180390076093c61141078032017c05184de81cb04c400c8c8b1706049c0908cfd00fe)))) (q (q (q (ReplayFast.packedGroup 6 0x56e1868cb0819b0c7417c40cb8d06124203bc043019601dc44f85f522ea276474b834b0f2d01de2d18077068e17fc0ad838702ce1204066836482cf168c03b834703be19820adc5a300ee0d1c0ef8bb08197168c02187a31c22032c03b834702b6356c1c3415b81961e94395804306ca3b0c066d17506d9032e3d186950b06010e44780cb019a26c402189530267018c79f80e301f3076415a40cb819626d406689b1135203e423f83d9135503e64d4828d019626d47ae878c819b032c4da828d019a16144ed91bf1352223c8ba89aa819b0a342fb80cb136a15cc0218953019a040c0da8f5d1c45033644789ab051a17dc0218953019626d42528b55036a17f407c86ff1351010e06689ad019626d41468043026338a401140f988fe0e02066ce39019626d40da8f290a32364c01140cb80e6223a063c633000a18b2062c2cf018a273c1818f430f22368c063898b1e7e074c16781e314be2cac50340c7859e03144e78303054a3732062c66322c902be29788468147028c6258c49189d028e0518d51081e3522051cc491a99023e07183cc80d742dc1238e7924060e840654015823e005202cc647029604c40d6403d807a06dc2528ab2807b00f464e846b18c100f6306862c807700f43068c51020218b46a98c9d025200ec08e80c50036303c02c8c5d066e34dc0d48ab314490166628803d0c1a18c43168101023a006c64e87e9066e34da01ec60d019e00ee4248486805303e4551402789720b04002c08f005218a430e8027000a127400180cd0fde060c0be8285013e059c0518438800b00a404780270c8a187410f845b15c200ec04f809d087201640024029804e0b9c17086450c3a18a4313806b0d0200f410f802922b2031c3ee80af0be211848e6866d0266056c14c823d02f1056e90082a08267410474e40af8c3a0b84322806b004e1a0401e821f22b2267c2388eeb02de1bf405740c78c8a1fbc0a083ed02b500f68ac82d7018e0a1411781d921ca0a84099803d02fd04ce0a6816b1b761bf45a8406b811e009c30e8629026611a403580028267023c30e813282b713442ae41338c8a087c0148133133e11c40b78409048d04ce32283f3098e05ea083c5b515d9014e1eb8052819b19144bc83ed0005031e16b828503b23e6c150913308d9025e32281330009023e0478629004e0d6425f8097053244cc7cd846c812f12fc23482d7005700ac04b408f8d120b32027c3fb0b55009e17380270d12013c0668276809f013c30e8313011e156477e4027804e32b2057c32316a1013e0138cad009e02bc14284c308da07646d940af806600ac0b9809783b20f7a027c02705d2191430e804f099e031c72d885302d2091c84d80af133d013e01382e90c3a013c26182d6809f19140638e5b048e0a6404b899e804f041c2ad85630ada08bc013804f0316056a013c1070ada08cc117814d004e128401086450c3a116c4cf85c50831041e083824f0c3a10742328312883b122c25083cd0c8a16ea20cc175048d041e30e821f099e19142dd807107990086010810681f3008407c4135804204d201dc0210075105601090e680ef008403b440d804238ca030c02100c110260108c54801b00840064405804248921fdc02122790fe6010912c87eb008472543e3804239ca1e9c0211d090f36010868a878f008453643c58042215a1e0c02115050eee010895e877300844c443b7804225f21dac02111750ec60108926875b008443b43998042222a1cbc02114e90e560108a54872300844e043898042231a1c3c02113990e160108a2c86fb00844c84375804229ca1b9c02114f10dc601088f886df00844d2436d8042275a1b5c021146d0d96010889c86c7008446f43558042283a1a9c02112750d460108950869300845264347804227b21a2c02115110cfe0108a48866b00844d04333804229fa17dc02112990bb60108a8a85a700844f442cf804229a2163c02114c90b160108a848587008442c42c1804211e2158c021143d0aa60108918854f0084456429b8042281214bc02112dd0a3601089b28517008450d428780422972139c02111b109be010894284d7008450a425d804228fa12cc0bb1d21094e19191cc82f700842dd8106812f0fcc1fa84c702ce023c16b8025013a05ec04b84c310a5093e0a6918a81470dcc051422395c205e20c2c6191e8a43cc0acc3291b89023e1a983f5011d038e170815901c60b7c0c240e385be42141708fcf05be20c4340860f050218cc001853704460d7c0df900301c5092e1459154843b008447140b5816a38747a58101043a0f0a122c0212249081634181570409030601088c71192224c0608880848705cc0b2846e84730b1c08642298042239a112cd651e9d05b61708f5121be05b40b2911e83bf165401141a798da0cdc0d341dd8eaa07740ef8335067e335a10fc45f0625086e24b9182826304c456d409b87ce17e404d421984f6079c2c98dea819317f406442159aca08468e48022841b0c2c188802281cf472443a402f8996006a014c02f0052039c0134207874e47ec4f34201874e0fa42fb87170c9a04fc3cc87970e4a1cac1dd8669080107be1d6802483d30094032837c83c311cc6c24149829245020efc2d506761d520eec75518f20cc419b8ccc821f07a414d41099fd2043a056c0630581023e1da8024807f) (ReplayFast.packedGroup 6 0x784005865f0146094444085f71d6241bc44981251189028e0568079014617f40058f430f2235945a291c910c902b6016807900160f647a585191e861e643ac875707a2203446b8da71155028e03c800b0cbe221c2fb8eb1036a2ca44544079805a002c08180a31e861e446b280ad0622077c03c81b4815b02b4051c00b0bfa2ddc05182151e85028e00580a3060a0be2056c02d020621ca03ccb5f005a387c6f983d911b900b632f8079015a025c3c88d650162036c07c802d16be49b207cd26110d9036e07e807901620a2423f8f93060a3c2a058c0fd015a002c32f80b101830f3400940b1812e1e446b280c11caa02c2060c0970f22359423f8e4924c6395444340b191862d1444040ad9b06055c03c409780163d0a03cc079015a1e8a03cc0fd001602c404b80790cbe21ec5ae80c080f303f432f802d00f102c67f48e1f07da125c02885ed00c6221a056c00b24f9025e04b800b0b8e230c051ce211e85025e005847f02d63e9c3d1883880f3197c0848f931126077c4364077917211f4462406f90da0684434405d8f3a1eac6c0405782ae058c17a40318462191c1a781a503b2019200cc2b3057213d2005c00b0062006402e83cd00ae06043238e2d0c1e0b847a88f3f1e822ebc03c83a30496112c16d8153096d015e02b800a80bb051c0054057850600644a7403d8b02015a00fc2750a9500660058147003200c400f82c08033002c87d800b00de053c0a9813f007a03340c08019006201dc25a854700b901de0058eff169e182455183e5019a007c7ab83f700ee222401f8ea90bea025c58b866f0145025e4b9859d0b0901de00f8077012e279c2c24097945228ac48e839d144d01de00f807711822314436839d118501de8198e130f363c0492788d680df437c005403d81fa00c6271800b006200f40058283095201dc170894e807b002c1418231028e132c018803d22e63d341708b9302d9017686f8203226635c201ec2e7025a3a9c19d913880630a0c4a78f5102ca437a00fd159001701bc181800b003e00c401e80c5086a010a01ec5f70f1a00f44e590c3138e15dc7b58f31036a17fc72a89b6807b1cdc92740318062007c005806f060611ec01e9015012e17dc05689d500ba47cc0da8b5512ad02b68618e5513a2374c0da4097a02a11ec23f85f7012e430c72a89c71ed606d204bc3cd012e3d045d7828105c23cfc5aa824e807b00c4005806f060603144ec8c990bee0fa444f80ad079a27ac92787970e5600f47888fcc807b0d5c1fe843d058200f2056d0c31f99025e4aa91f3139500c6018806d85ce0ba41e14031806207040368077090a17dc03680310382007c0058303008615ec2c180771c461e643c88689036a1c946b28e39012e272c4e3816f09c1025e2bd820680db00c40e084a8806301b4018801f00de0ca4681833b192e05cc2648db1053901de76b8c9c80db01bc018801f225500c6037806d09960cec00f8031064e135c649406d803e01bc2658031064e3402018c30305023cfc76481d300862cac44b401f80de0424196832f001601bc03b801f00da0b04669401f80ee01bc04b80ad037a02c400f812d006102c6037806c815b01bc03b8097065a0cc40368c7c812f0c142819257011d01de196833100de07042548c7b00db0b84281400b80de002c182864500da078403b82df1e7e03e42d44077a2ea21ea036c06d079a0c14084850300c613ea036c1090266140a005c06f0606002c03690c313c2025c4ec81e100ee270a04bc30300de002c03690c313c215dc3228fc50f2e1cac0218ec3138627cc3a18d83092e18343f7822f02a20922036c5f700160c0c021857b1c4606d42d3860b0c8a27cc3a1837b012d00e632282df0159002e0378039001600841e6800503c23f3c16c82570916427416f81148017191400582e10fd6053455587dd0bc63c0a01cc06f01b6002c17090e300de0c0c06d800b05c2191462281c503a234cc08f8039052a25e4310860b1a7606d41c78b270c8a0a543108d3b053232ac66286e709fe02c201ccd33023e0b843228c29007203bc35d806d0526267c310860b1a7606d46d7838f198a13fc5a080b19a5a02c41c9843880db30a417082e9054232ac2f28285166618b4662901300da499c23141d185c20b9c315862315ba17cc4cf8c29050a32ac5998dd119890716037800b07da07440e28c97003a319a0e8c5e30c5a0ba42358c97023a319a005cfcf05b2002c681833b0672325c00d801f0fde0a7412181c52145002e7e782d9051a09dc0a6800b1dd60b2c7018495214633ec0798da507460742005c645032e3904005845b15e20c92005c14d02fe08fc0054277864e0a040318276851b3f3c16c847303c2095c2458327050209de79f8f41175e0614127cec92015036e0378021079a00147e782d904ae122c261832920b23402052c323210501be06d8073014a1a0471d841b00dd036e039824f0606226a052c0730606010c34180cb049e0c8c14082e11e823d4479f8ec9087a036c07681d3014a2772127c303008615cc18180231c56459a10ac2150f2108f60ab82c08137136c04d40bf890602fa04bc22f012d087e03e8075089212220efc3030b2a05ec4de87910b92193a0bec47f09020e120bdc22d062e1654729416f9696074c595416b9c221a542e641679112087445c8cc122bd)) (q (ReplayFast.packedGroup 6 0x9c4ae89a303be23da042c0270bee299c4c381c91405020e2718027001623940168f4311721e442ff8d6501cd01ae035807101f901ae03589d5004e29dc0ef893880d701ac87d80fc80d70f34024c095004f0874013830500920e5c04182c700e20bb45b182b0804f0214169804900d6009c05682ed079a0c2c69c84a5043902b610e806b004e02b42538f8305f60b142eb8b2719860cd2056c08505a60c2417d4085a1c20872028c4a300a101260358083058e0214341804905da0bec7a387a31c2235841584085804e02cc10e406b810601ac176821d080a11ec0138445010a2d547f88049058a0d9c2b2408580d60bb419a8083080a009c10e847b016a0f541ed82c5087204d428c8d9305f5020e10e86ff004f009c04180ad058d020e042833f0906020a042c083010a009c056c14d0439009e013808380d60bb2013c21d067e17fc0588481004e19943d2872b01060cd405682c70c8a3c0c2f182b11d863fdc19940ad81620cfc01380ac81630cfc1cb80b109060b1c8ba821c81630e5c8a78085867e17fc16382fb221a1e8c7088d5b0561020e041821d010a43ec17640ad83f60ac2042c2fb067e0214163848306320ac2042c08302c20872041c33f00d60bb41698083072e02143d387a50ec61cc42408607054a0f141618e2f02be026c07b836706663bbc17d82c503ce1e843cf83690f0a02dc5be408585da0e5c2408e5d05a5020e158806b067e0874176808305a60c543039175238e0b1a041c48322ea0b1a035c0710439013632f800b005d011e222848d008900de0618fa280670c6c436402b806600aa004c06b009a319c64b8139006e00241e14037806e01346338cad192d00de00d806b17c201346338c97003a34cc0df80371a72011c0c68187188a3164205811f16d239c436f404784b6301201bcbe1006e007469981390036062c0ca819118b2011c60285bd188a034c08f82690a5209641c18aba80d7319c64b81751a6d01360a18d02803b134c0678e650c520e7c067813b001e088400e806a809710340118311068d0126176802786220bea008c3771e96112a003c1dd000e0044013804b010a0124058832f185e305433a804d0246001c0ee80110106012405680b188f6004c0028c8523020b02024c1dd000e00440428049016231a410980130c4e3222058c1dd000e00440428049010602b6197801b0c4e31cc62f82091d26318a042c0ad065e006c3138629010a31ca056c0130c4e18a46448085871e069a024c01100962074013800703ba021418780ad179631a46188c17190e02ec02480d502323b04009840b0c52320a056c81d065e006c6178c150cea31c43148005009203540d3840b090a3b041608bce810b012c0138011000e021440e8bcb18d230c460b80bb009204643894085865e30bc87b8c1481070b840ee404d87962efa025d13103b900be03c8228804f00bc0708011000e009c1978bc70036002c0ee812f0c3a0b8408681110332020c5f480d3061a0c241dd402f805e0772013c1dd000e00446348bcb004e38045f58199005f091c14c8178804f00440038c69002607743138c89163223540978af9158a2a4415b8c65010a0954640851509fe21ca008c00706620cdc5e980b9006e004c0ee86270c52001466f81a7071e04a40088c35004e12b41608cda804f01240dd90910daa083c35d8ca101de0a6460d4011800e0cc400981dd0c52069c09483370c4e337c1c782e10c3a2f4c05c8b570fd61f74203801103e21b1a008c2e10c3a1f740ce84270445001e00381dd002200bc02540118022001c00d81dd0c3a0f340138e690cf1009e0038cd7004e0772025d209048d009e00d802718dd00460038cd7003607740028689058231ba003c0ad03ba0cf40098007187602c408d8049067a004c05e8011019a03e2008cbdb194a082c0084007815a0cf40098bdb16ea02f40ee80cd0096329405880071842037414a86291a1204a400886e7009a32ec68389751c09001e05e8121000e0042025c1dd015a0cf400980cd0526012c05880f9867a0a64610812117b602f400840cd8426189c68640b18c4e18a4686838f1a11012e5ba804d0096341c65d8975057e072c809850d0fb9004601b82590d42363400886e31842075414c8ca4815b31ac64b81dd0c4e32541098bcd0176091c0568c33191a0a640e18c18815b39a412381dd0c3a2c6c46a82e1133e1fac3ee8efb07de48241cd8020812b002c009408b82ca03ea03cc07907f2022c3ab821d075a163c7ee82a68117022c27180fc8117022c23d8095019a02b4058838901b7055c11a40b1873211ec03c821d075a11f41da805106c60e74048914304e50146256805106fe387415783f108662e5411c40ad8c1211ec8334095811602b41c4847d076a420c19180ad071201e410e83ad0b1e025417082811d922d2c13981d30bf207e2056c365095a01e410e83ad0b1e190c046861500c63aa48e691ad060a0fe4002828122fe14642d687730dda379c0f282d1172a0b22046c60904a5022e04583650e9a1d04258843f076a47441c48d61054d022e0458389075a08b403c821d0b1e0a9c1fc808c81171d34258843d05d60eb4321843f076a12641f6814122a2022c184908703360d6a051c6070d5101e603c82a70c12044c1c482f10d02278c139407988f638ea016c02d00f2) (ReplayFast.packedGroup 6 0x459c435405f80ae0146004800b022a0124019c0bb002500a617a805100be00cc306802905b5017e019808d014a017a046c03300a2018c160405f80320024016889e80a300cc004800b005e004a019c009001600cc02f801280670b04019847301fa014411e90de80a3002404b879b0d3200646cb889080730d5c06440338012002c23d803302d205cc0098039000a125201cc0330012002c00984cf058100ce23d80090016004c019868301fa0b0400c800901b6224402180970bee10fc3cb8f0d0e56225c8d291c2806711ec00c803301b611cc44884e9113d00ce2548a0a80330064019808d0012002c017848503be02fc43540198066006404680510012002c062830b005e22c42fb85ff2376015a019c08d003202ec0288033119200240778fe48067023400c8039001200b4047401980a2002400c803300cb02dc04640198032128c046806508f61a0c07e886b082e002200cc08d0072014400c86830012002c1608d1a80cb002418d80b68033185434180fd20ce11f41e780090c86002c140884f01a608b407f85930636113c06a8109077e22d400c866700c9034e2d0847d0c86002443583ef07e2131c88b886922ee21c2046c095001101e6031808e80a300e4028807900c6038a03cc05700a30144004800b03ae1e446b2803905d60024005806300f2004c1828683090a01ac6f98e1f0a590146004800b03ae1e643ab857322ce00242fb805080f3191403182df0b51014602880fd0012002c0eb87970e5600e47a880ed1ecd014601c806310d501061c680d8807300e4004800b008201e432787911c6a0144440808d10fe138c07e8eb910f9023603c82eb01490146004800b0072010403c864f0f22368c028887f15ae09e47dc886480a3014407e8009001600e4020864f0f2e1cac8e183571e2200fc761887c80a3014403cc041111a00240ef8864808300e4004800b1d62010403c83070012002c175808d06460b04685408d8012002c341801280f301e4175808c80f3002401c800b1d6201060558878807317dc004402f801200b4242400980820bac01780090c1e01e4170803902b101061b2800923c600be004802f0712010402b80fd01a60d94144810784623c2c3a282fe81a7010402b80fd071200bc1858b63054d0106153804107120024069836505123b3409f83ad199e384c3d487410eae15d4004802f0622444c8de85191e962d7a069c3ad005e0c2c153857507120e9c004822d1ad60d8c7a88e3901da03a41394041871201041d382a680830ed41c4802f1db616541d64009801201e41958efe801300bc1cc8601061e00246f983650f4e1bcc1d68041048a38e4139857122d100261cc836504f600bc30080091f160eb2004c39906ca09ec03c8327005e0c3c08382670672034c00482ad01661bdc07e87a50e9e387c240836301960ed2083c365073200bc1878601075a16548f287a70de6379c0f2810681a70794069810781860912024c5a3009100de2d18036804f041c013405380a6009a057c0af004d04560a38026803f007c01340e381c6009a089c5a31f4101162d180448043168c01040df81be009a088c5a3026902262d18088807b00f4013410d8b461052000c001004d04264f9802680ef01dc013410383fe009a07dc5a31c7d03e6155802681ef1f0c01340efa186009a073c5a3204d03962d18dc281c3104401340dd86be009a06ac2ef004d034e2d183f8819b0a4401340cb9caa009a064c637004d030e0fb802681830f8401340bd8a5e009a05dc5a3079902e62938026816f1a0401340b38d12009a058c5bf004d02b62cd8026814f1604013409987ba009a037c3d7004d015e1ec802680a3032c1028322809b247c8df892a809343ec03784e300ae02b404c82670cbe009c01780fd10d221b402680491bf621ac0288ef88133015c05680a70cbe009c037802f10d221b492780950f3219bc392809901c9029e18f806f815a182432f8dc91aea158c09f8679014e43ec017804d00dd02b6013826d015a43ec013858f009a37ea056c65f21f600ba051c5710191011e1ec8046810b0f6405940838b1a387c3d387570de6097c2a185aa80cf0c4403340778482119a038c27b014501260058b7e804f01c401385f70106002c43a80ab1112025c3c88da300923ee403188c505c209e43cb872b1d923d4446b80ed155222aa024c085004e01c402480970f22368c3cb87310e56002c04182eb0bee22e40b381c71ece03b403b88751f72175414f40778c2a009c005847b00ee21d48d6914b000a04fc24a407180e20216013804900160212041c027001602b404180711135020e041813f21bd02b60248085895a0302041c049095a030403880830642009c44d88751e861e446b2926100ae2392041c083009212b403880c08107009c04181a11155020e4e58931004e17dc32787911aca23140418a671c520e2a041c071118901ae1708184809301ac04184e3010a01240569175004e002c2fb864d0f22359405b8e2d016226fc0bd8924816f009c005864d0f2238b4081820d175206d40bd8946816346fc2ff8510815b01ac024808309c60214013857b0a7a150c0058f431c5a1e444d8830b1ca501262428048810b45d4013808521c202b4058848513d6071c0598a4a8163009c00585f7237e0c047a189bf0f22124c05a8690815b))) (q (q (ReplayFast.packedGroup 6 0xf247f885ee8077099401d4023a1c2008a021c26500a200ee0058032806b01a403686668063014c0bf402d805a0d2400c8013087e0f9c0048f030bc6031c28c80bd01260f02016c349087e0d2400982cf1d7238d43a4847d095a12cc0db82c1000500660148019095a0d4405d8034804312b401d80f5217e129407d8ab2803300a400c858f06a10066014801906e60024014834700c20dbc0098051059e0e9c31f857506a208b4136876b068a00841a483eb077a0f0426d85f910c201c2010c48501090066014801306e601441678019027e0d1c1a8822d0aea10342e5401980520dcc0048351068e004c206801909b613741e083450c3212145468ff6803309b41168051059e0e9c0e0863f0aea35a45a485510dde1cb43a0872704c602841408d6108f606c40d682bb1d9203ac1e0401380120064009807301010066010804322b2006400580130059006600e8013003225c400480210061006604b804f0b0a0084021801905b5013e00e80131422281c010881110261e4471a90330eca0ea41d5804f04fa09fa027c607003a004c5088a0708fa002c29f4021803a004c0108971038e013a010c013003a008448d831b009e101c071404f809e025c3c88da30b0a00840048013003a002c48d914b027e2aac160404f803a004c0058f430f22368c02789711cea246a027c5850012004c00e8dcb140e002c7a187911c6a12946d182eb02162d5403f8a1d1f6e246c179822d0636164c0648a17077e113c68d402180ae00740098524803b01cc00440138012438400480210026010c00e865f0382013c2c2810b091e17dc02b90bb0b1a15cc73f83c9060a1dec09f800b24a649aa027c02100a2010c00e91bf03be2442010c04306160084021801d001601743838f790ca21e8a010c47b00421614009804f08fe00240318b550dfe2802031c01d16ee010a027c043003a077c48940218026010c2ff804f0902244c01091e4809f004c2ff866500431e9c3ac8407003a0a0417080e31d92276c16f8f3f1412074c87685190bba00448bf40138086007432f804f0026002c01980ef007e15dc0104013809e010c00e80130ae60082009c01d001602cc009404f80862e6c00e40218bce23aa00ec037008600741548021052e0c3c30086650f4635f43d286f70f4e1bcc0278e750d2e0864031401d803a0d5423f84810149018e0f2808a809f007432f8009006601ac8708042806b09b401a801a806338b4021402185c2183c00e828106aa3b243338f511f9e09ac07685f900420a6c08383e900860c2c00485331c261cbc201835708fe089c1f4803108a217fc2fe83a50b0a07a4145403187d200741aa8ef50e523d9c2c2810b094a089c22940218cbe018c03c915901c6004c0358042803b00842c280510536120c00e80430bfe020c14b82a90b2a20f43d387a50eae1cc414082e11e7e3b24018826d009d00c61f580310166038408240318502183c17080b305a2104c7a0401d8106007414b40218552020c14b80570062010c1168317016e09b4035861b0cbe1c2c1a080130686002416a8021036e042c2478667088a052456440318cbe38b40448030810702442c28009091e02d4145805705520c3c0f3826d010502de2c6805681230c3c0048051053602440a580b704f6010a048c2a500a20a6c241926300ae163404840b7827e052c22c804281231e8c6be87a70eae1e9414b830f0c02437c021827b00d6026c72790c704d608ac7a4408b81860a2a035c00b00d602dc14b808b1c720a2c04882a881170a5c87f87a70eae0fec04540b7801601ac14b90ff0f461e94300827b0a323ca413584db0bf2026c88080a58b0a0a6c046c60d09a20022035c2eb0016197c7a88f3f05c203c40e981e307f609ac04685190a3645fc5d78111051602ec01084d500d605240fa408d99221ce43bb808ba2260aa2044c153046e0bf2032cd65152a04c202fc56b046608bc1ff405985c2211c170828101c6199c07b8b9c80ab08fc1514051a2ea0022023c48f016900f61ae825c806f4384004402d890a004a00ec2311bc6002200ac02d007a00bc00e8015099a32b40328568802b0024017803d005a09940c490df064a064c067801d054a0ae4089801b18a2354c6658015181d00be004802d007a00dc04483d507b601546d0802f09b2188c0cf80471b4201641924037805a00f402f805100122acc04581ad079200dc64e8c51162e3174907801a811700b402f8051007a368404580d1000601fc8998c2c81172114072828f011630b2028c00900be00b47a0805080cb0e845ff8f03058101460168da121c201444a5405f873e00b401e8f7101ce00240d6805380120144607825b17c501460a682c0807b02640378055001200f4024c00900e60c92016c05300920b9417183c300590126029805f009202ec00c805080bf014c0168683064901461ea83db00aa1a0c26b8009005f43844a5402d817600a613280088033052c004c0090016006493e877480330064014802d005e163c1368fdd008500be00c8029004500b600c802900ca227c004802f005a2242017c02f0f22359400c85ff042100be04b800880530144004800b00261214017805f0052191c0c080d7011a22c42fb85ff23760c147e48250811b0024005801300be0144242802f1e86163400485730f321e443ab8d651762) (ReplayFast.packedGroup 6 0xfc0188b2d1e49007600291770025006604a801d000e0304014801905d23f3c03b8e40803b00240008061000a003400e801f1a6e06240cb818f032631746ab8c51181e12047c8805b0289007e00283050616397c1c3401d88fe355c0ca818b0322065c6078c5d18a234dc043830b06222cd480380a8802f001c02f801e802b00847ce4011800e02c2001c015000606fc0044003800e1834037800301ba004200ac00d011a0b04559800700061834037809901620046712800e800701f403d80750006183400883ed092e086c218815502561c741bc84208023004c00380030c1a00341608017002211ec55980b10012040485f83c90c6600540d9401180ce10d4002400380f601f40068013003a000c17b8010800700741608002803b001c03d807d00120bdc781849f029a178c06380b121461f8401781ae80330ba407982a2802f01f403d82f700110046002806700c610d2002c00701de004424280530bf200740238037007a09ec31f802d009200640028025000e0114053805309b600740238247049a3a4c2b580c3007601740f3815b19760ce400b8cb707ca0a4c5724025802212140324005813a004c1ae8025004e0b040ba800500aa0772013d1a91a49009600380f102ee05c40128d0b17123494637834d004d006600380a700ca3bf2008c007003a00dc053801921ca0734015927101e602e402b801101f10066003801d00920114023802d0032040c78f803a803b00d48f1803500a20034021801b0039010e04680348073001c14082e1173a015c02f8038806b002400382e1050200d40218057173a017c0538039803e36fc22a8058806b101c00d8007006a00340598f40806b00d400384070bf2014c170801b015d00d6003803508fa10fc0098ed51bbe00e4029406183820b02016c3e300c200f200ec01d005901ae00e808e80cf00740624061803a0182032c01d0811000e00e800280c7007445e405d803a0f4a029c01d0781013e00e89c2809b0074494404b803a25fa023c01d06dd011600e8350808700741a4403d803a0d1a01dc01d068900d600e82ce806700744f04031803a29f2006c00d0003001c0008008805302b404c806f01ba037a006c01d00520bac8db800d000e0024018837306a600cc1ba826106fa079c13d8595045a387c6f087a70f4a1bcc37b80668067001c06540318062007449e80cb0bee07f44c9810b003a24f42fb81fd042e264a018c1df00661644018403383be26f42fe8031819624da014c01d001a001c01b89d9236e0db40058f430f22032c112400d800e00a40068037137227148df836c801b001c0148031001a077c026400d86d600341a985ff107a08b43d18d7d1c9e038c1be4031800e002c071836b001a0d4c1be869703ca030c0f38374805300741b98a39006e27640e380e31325006e00380090036000624f814d0001006e0118029073e357c16080370036001c00e80e3064a2a62014c02900460b0401b8007003a02b400d804b047e029c11d80311712043c2b74031800e008c01b801d01c60c92014c023073e0b042258d5f026e060a011c00700ad008602780088037001c09e839f08960b9c06640198c162e9c0614007801200cc00390e10031001e8708023000e00840198035061600c41b5803d004200cc1b585ff000e00a405d801b072a004c2ba8df90a323c0c67d8bff1f663c9a018c30b00a200c41c280130bfe37cc3d387590f4a15d46fc85191e5200ec7ad809b03a63cfc1dc403183820144185858d002629440218df100620fd47a88e3901da03a412e40438aea1e9c3d287a30e4a1d5c3958e11057a333c28c813f1e5203ac12e403586da0e44028803d070d008e0108033004600d41b64023804600d6113860d088a00d2011c021061600cc00380290176087c00d802306ea17f405183c71e52004c28c8554804704747a5400784da0084014803306a2001c3d290ff06a6008c1b8400784da008401983530046001a01eca510025008e16f82dd0785001e870826d04ce00840148033000e008c1a8835306e20c941d8827b0b1a07040ee82d50a1639fa003d0e104da099c01080290066008c1a98371064a070404d800703ba09bc04f82e9024d00ee1e38051050d00c62c690ff07722ec41db4021806600ec1758019007a00ec1858029095a02ec019801305822d8c6ae838500420e7c7b8856901ce00c201ec03b06160bac01484ad017600cc0a6849f1b060ecc0098d5d044e07ac01e8505064900f68288d2903b600f201dd0e10052008c1368033068e012c01d8045070e0ebc021404587d2073a01dc3a5008600ec1c34043829a380c6ae8390807715042c7847f0c223d1a019c265001600ec0194041a02a179c48e403b8086099401d80c50bee013c00585730082388c0228e2d008e24bc27581b4809f43841064045801649cc3cc87570b1a15cc74585ff22ce2472020c00b24e61e446b290ff09262bfc47791bd008217fc05a8ad28083002c2b9906f1c46261201dd0e10076010424981c1001615cc254804f008a004c21e8200809f099408640418b1a002c6fd8013007609b41d3800b0ae619543c88e35041a35946f985d308ae04fc70f806502ba11ec2c681ed04ca013c47687d1124607cc138800b0ae619543cc8725166e1d5c1e18fd522b642bc08b8040809f07043bd8047088a)) (q (ReplayFast.packedGroup 3 0x1e446b2857b0006006c01b80408037498448e400580260004001800d000a0e140108b62800b000c000800d02fa0b04009843f0012001400d8d510042362469781b9034606a40d58c5b1896051460540058006003401081fa80070064001806b000e000c05380390011000e0038003000a002c00685f71e861e5c395801f0096470c1ab80c9003a00fa00fc005001617dc001801f006e013c055804c803f00140e38037000e0034002800b1e861e5c39585f723860d5c0648033003b3b0c0094003800a002c00c808d00ce00242528003087a18a400380cb000a18e42fb8f4307d21e5c39583fd08020d5c07680c9003a) (ReplayFast.packedGroup 2 0x1180050002006417080110006211a002c01900020d84004800701de183411380690c52467c7e781ee80071124223801705ba003a000c0050026000c006800b1c361e446b28001090200847064001800a000c0068015000a0004009800b1c36))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27417 : (runProg 6 (evenMask 217) (s27417,get4 s27417 0) p27417).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1.H2 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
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
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z192 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z345 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z351 := (m.upC 7 0 [3, 15, 23] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z627 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z741 := (m.upC 14 1 [15, 30, 46] (by decide))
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
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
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
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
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
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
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
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2483 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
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
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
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
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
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
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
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
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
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
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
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
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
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
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4193 := (m.poolC true [22, 26] [1] 0 0 (by decide))
  have Z4195 := (m.poolC true [22, 26] [2] 0 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4219 := (m.poolC true [22, 42] [2] 0 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [2] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [22, 37, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [22, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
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
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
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
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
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
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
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
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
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
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5950 := (m.poolC false [63] [48, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 30] [48] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6536 := (m.poolC false [29, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h15 h32 h42 h46 h64 h78 h86 h87 h90 h96 h102 h103 h104 h106 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u22 := (R u86 Z1076 86)
  have u26 := (R u90 Z1288 90)
  have u94 := (R u90 (R u86 (R u78 Z1543 78) 86) 90)
  have u39 := (R u103 Z1977 103)
  have u40 := (R u104 Z2030 104)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u124 (R u121 (R u90 Z2976 90) 121) 124)
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s27417 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4404,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z970,(R Z5682 u102 102),Z970,Z970⟩,⟨(R (R u42 Z2159 42) u46 46),(R (R Z7000 u64 64) u94 94),(R (R u42 Z2159 42) u46 46),(R (R u42 Z2159 42) u46 46)⟩,(R u57 Z3012 57)⟩,⟨⟨(R u68 Z174 68),(R Z4958 u15 15),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u121 (R u90 Z1265 90) 121),Z5859,(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨Z2407,(R Z7446 u94 94),Z2407,Z2407⟩,(R u124 Z3295 124)⟩,⟨⟨Z526,(R Z5227 u87 87),Z526,Z526⟩,⟨Z1499,Z6242,Z1499,Z1499⟩,⟨Z2632,(R Z7701 u46 46),Z2632,Z2632⟩,Z3593⟩,⟨⟨(R (R u78 Z703 78) u94 94),Z5481,(R (R u78 Z703 78) u94 94),(R (R u78 Z703 78) u94 94)⟩,⟨Z1815,(R (R Z6566 u64 64) u94 94),Z1815,Z1815⟩,(R u117 (R u86 Z2783 86) 117),Z3835⟩⟩,⟨⟨⟨(R u65 Z22 65),Z4608,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u68 Z1010 68),(R Z5704 u102 102),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z2223,(R Z7128 u94 94),Z2223,Z2223⟩,(R u124 Z3087 124)⟩,⟨⟨Z281,(R (R Z4993 u15 15) u102 102),Z281,Z281⟩,⟨(R (R (R u90 Z1339 90) u94 94) u122 122),Z5994,(R (R (R u90 Z1339 90) u94 94) u122 122),(R (R (R u90 Z1339 90) u94 94) u122 122)⟩,⟨Z2443,(R Z7502 u94 94),Z2443,Z2443⟩,Z3352⟩,⟨⟨(R u4 Z557 4),(R Z5279 u87 87),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1598,Z6330,Z1598,Z1598⟩,⟨(R Z2692 u60 60),(R (R Z7767 u64 64) u94 94),(R Z2692 u60 60),(R Z2692 u60 60)⟩,Z3671⟩,⟨⟨Z746,Z5504,Z746,Z746⟩,⟨(R u104 (R u68 Z1863 68) 104),(R Z6638 u46 46),(R u104 (R u68 Z1863 68) 104),(R u104 (R u68 Z1863 68) 104)⟩,(R u117 (R u103 Z2846 103) 117),Z3881⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z4672,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u86 Z1115 86),Z5806,(R u86 Z1115 86),(R u86 Z1115 86)⟩,⟨(R u42 Z2253 42),(R (R Z7256 u64 64) u94 94),(R u42 Z2253 42),(R u42 Z2253 42)⟩,(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨(R u68 Z365 68),(R Z5030 u15 15),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1377,Z6074,Z1377,Z1377⟩,⟨(R u104 Z2489 104),Z7597,(R u104 Z2489 104),(R u104 Z2489 104)⟩,Z3418⟩,⟨⟨Z619,(R Z5299 u87 87),Z619,Z619⟩,⟨(R (R u32 Z1628 32) u64 64),(R Z6410 u94 94),(R (R u32 Z1628 32) u64 64),(R (R u32 Z1628 32) u64 64)⟩,⟨(R u53 Z2724 53),(R Z7812 u46 46),(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3738⟩,⟨⟨(R u78 Z788 78),Z5557,(R u78 Z788 78),(R u78 Z788 78)⟩,⟨(R u104 (R u103 Z2004 103) 104),Z6719,(R u104 (R u103 Z2004 103) 104),(R u104 (R u103 Z2004 103) 104)⟩,Z2903,(R Z4116 u15 15)⟩⟩,⟨⟨⟨(R u4 Z158 4),Z4730,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1152,Z5828,Z1152,Z1152⟩,⟨Z2328,(R Z7407 u46 46),Z2328,Z2328⟩,(R Z3232 u64 64)⟩,⟨⟨(R u65 Z424 65),(R Z5050 u15 15),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u124 (R u90 Z1424 90) 124),(R Z6166 u64 64),(R u124 (R u90 Z1424 90) 124),(R u124 (R u90 Z1424 90) 124)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R Z7651 u64 64) u94 94),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3493⟩,⟨⟨Z641,Z5430,Z641,Z641⟩,⟨(R Z1762 u106 106),Z6486,(R Z1762 u106 106),(R Z1762 u106 106)⟩,(R u117 Z2744 117),Z3787⟩,⟨⟨(R u86 Z903 86),Z5576,(R u86 Z903 86),(R u86 Z903 86)⟩,⟨(R u104 Z2076 104),(R Z6855 u64 64),(R u104 Z2076 104),(R u104 Z2076 104)⟩,(R u121 Z2936 121),Z4314⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4418,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u4 Z980 4),(R Z5687 u102 102),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z2194,(R Z7021 u64 64),Z2194,Z2194⟩,(R u124 (R u121 Z3026 121) 124)⟩,⟨⟨(R u1 Z192 1),(R Z4962 u15 15),(R u1 Z192 1),(R u1 Z192 1)⟩,⟨(R u121 Z1274 121),Z5868,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2430,(R Z7451 u94 94),Z2430,Z2430⟩,(R u124 Z3307 124)⟩,⟨⟨Z535,(R Z5231 u87 87),Z535,Z535⟩,⟨(R u32 Z1555 32),Z6266,(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨Z2646,(R Z7736 u94 94),Z2646,Z2646⟩,Z3613⟩,⟨⟨Z734,Z5486,Z734,Z734⟩,⟨(R u4 Z1828 4),(R Z6588 u46 46),(R u4 Z1828 4),(R u4 Z1828 4)⟩,Z2806,Z3854⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4624,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u68 Z1016 68),Z5791,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z2230,(R Z7144 u64 64),Z2230,Z2230⟩,(R u124 Z3097 124)⟩,⟨⟨(R (R Z307 u15 15) u39 39),(R (R Z4997 u15 15) u102 102),(R (R Z307 u15 15) u39 39),(R (R Z307 u15 15) u39 39)⟩,⟨Z1349,(R Z6014 u46 46),Z1349,Z1349⟩,⟨(R u103 Z2447 103),(R (R Z7530 u64 64) u94 94),(R u103 Z2447 103),(R u103 Z2447 103)⟩,Z3359⟩,⟨⟨(R u4 Z564 4),(R Z5284 u87 87),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R (R Z1603 u87 87) u96 96),(R Z6346 u64 64),(R (R Z1603 u87 87) u96 96),(R (R Z1603 u87 87) u96 96)⟩,⟨Z2699,(R Z7775 u64 64),Z2699,Z2699⟩,Z3707⟩,⟨⟨Z750,(R Z5524 u102 102),Z750,Z750⟩,⟨(R u53 Z1888 53),(R Z6652 u64 64),(R u53 Z1888 53),(R u53 Z1888 53)⟩,(R Z2882 u40 40),Z3885⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z4688,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R (R u86 Z1124 86) u94 94),Z5812,(R (R u86 Z1124 86) u94 94),(R (R u86 Z1124 86) u94 94)⟩,⟨(R u124 Z2278 124),(R Z7274 u46 46),(R u124 Z2278 124),(R u124 Z2278 124)⟩,Z3158⟩,⟨⟨(R u68 Z372 68),(R Z5035 u15 15),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1386,(R Z6098 u64 64),Z1386,Z1386⟩,⟨Z2493,Z7624,Z2493,Z2493⟩,Z3427⟩,⟨⟨(R u78 Z627 78),(R Z5305 u87 87),(R u78 Z627 78),(R u78 Z627 78)⟩,⟨(R u1 Z1663 1),Z6430,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u53 Z2729 53),(R Z7823 u46 46),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3758⟩,⟨⟨(R u1 Z828 1),Z5561,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u104 (R u103 Z2010 103) 104),Z6782,(R u104 (R u103 Z2010 103) 104),(R u104 (R u103 Z2010 103) 104)⟩,(R u57 Z2914 57),(R Z4195 u87 87)⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R (R Z4925 u15 15) u87 87) u102 102),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u32 Z1187 32),Z5837,(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨Z2342,(R Z7424 u94 94),Z2342,Z2342⟩,Z3237⟩,⟨⟨(R u65 Z431 65),(R Z5208 u87 87),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u124 (R u90 Z1436 90) 124),(R Z6194 u94 94),(R u124 (R u90 Z1436 90) 124),(R u124 (R u90 Z1436 90) 124)⟩,⟨Z2576,(R Z7666 u64 64),Z2576,Z2576⟩,Z3505⟩,⟨⟨(R u78 Z682 78),(R Z5448 u102 102),(R u78 Z682 78),(R u78 Z682 78)⟩,⟨Z1773,(R Z6494 u94 94),Z1773,Z1773⟩,(R u117 Z2749 117),Z3801⟩,⟨⟨Z938,Z5582,Z938,Z938⟩,⟨(R u57 (R u42 Z2089 42) 57),Z6934,(R u57 (R u42 Z2089 42) 57),(R u57 (R u42 Z2089 42) 57)⟩,(R u121 Z2940 121),Z4350⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4509 u102 102),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u4 Z987 4),(R Z5692 u102 102),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z2210,(R Z7035 u64 64),Z2210,Z2210⟩,(R u121 Z3036 121)⟩,⟨⟨(R u65 Z213 65),(R Z4970 u15 15),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u121 Z1280 121),Z5958,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u103 Z2435 103),Z7456,(R u103 Z2435 103),(R u103 Z2435 103)⟩,Z3321⟩,⟨⟨Z543,(R (R Z5250 u87 87) u102 102),Z543,Z543⟩,⟨(R u32 Z1562 32),Z6298,(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨Z2661,(R (R Z7747 u64 64) u94 94),Z2661,Z2661⟩,Z3619⟩,⟨⟨Z738,Z5492,Z738,Z738⟩,⟨(R u68 Z1848 68),Z6602,(R u68 Z1848 68),(R u68 Z1848 68)⟩,(R u53 Z2817 53),Z3873⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4642,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u117 (R u86 Z1058 86) 117),Z5796,(R u117 (R u86 Z1058 86) 117),(R u117 (R u86 Z1058 86) 117)⟩,⟨Z2236,(R Z7192 u94 94),Z2236,Z2236⟩,(R u124 (R Z3101 u122 122) 124)⟩,⟨⟨Z334,(R Z5021 u15 15),Z334,Z334⟩,⟨Z1367,Z6030,Z1367,Z1367⟩,⟨(R (R (R Z2475 u40 40) u46 46) u64 64),Z7569,(R (R (R Z2475 u40 40) u46 46) u64 64),(R (R (R Z2475 u40 40) u46 46) u64 64)⟩,Z3384⟩,⟨⟨(R u68 Z581 68),(R Z5288 u87 87),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u32 Z1609 32),Z6370,(R u32 Z1609 32),(R u32 Z1609 32)⟩,⟨Z2705,Z7788,Z2705,Z2705⟩,Z3719⟩,⟨⟨Z755,(R Z5528 u102 102),Z755,Z755⟩,⟨(R u117 (R u103 Z1913 103) 117),(R Z6688 u64 64),(R u117 (R u103 Z1913 103) 117),(R u117 (R u103 Z1913 103) 117)⟩,(R u104 Z2891 104),(R (R Z4076 u15 15) u102 102)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z4704,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R (R u86 Z1128 86) u94 94),Z5818,(R (R u86 Z1128 86) u94 94),(R (R u86 Z1128 86) u94 94)⟩,⟨(R Z2316 u46 46),(R (R Z7289 u46 46) u64 64),(R Z2316 u46 46),(R Z2316 u46 46)⟩,(R (R Z3182 u46 46) u64 64)⟩,⟨⟨(R u104 (R u68 Z379 68) 104),(R Z5040 u15 15),(R u104 (R u68 Z379 68) 104),(R u104 (R u68 Z379 68) 104)⟩,⟨Z1391,Z6122,Z1391,Z1391⟩,⟨(R u104 Z2497 104),Z7635,(R u104 Z2497 104),(R u104 Z2497 104)⟩,Z3446⟩,⟨⟨(R u78 Z632 78),(R Z5312 u87 87),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R u65 Z1700 65),(R Z6448 u64 64),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u53 Z2736 53),(R Z7843 u46 46),(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3763⟩,⟨⟨Z859,Z5566,Z859,Z859⟩,⟨(R u103 Z2021 103),Z6818,(R u103 Z2021 103),(R u103 Z2021 103)⟩,(R u57 Z2920 57),(R Z4219 u87 87)⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R Z4931 u15 15) u87 87),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u32 Z1202 32),Z5843,(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2347,Z7431,Z2347,Z2347⟩,Z3256⟩,⟨⟨(R u90 (R u78 Z472 78) 90),(R Z5215 u87 87),(R u90 (R u78 Z472 78) 90),(R u90 (R u78 Z472 78) 90)⟩,⟨Z1469,Z6214,Z1469,Z1469⟩,⟨Z2598,(R Z7682 u46 46),Z2598,Z2598⟩,Z3539⟩,⟨⟨(R u78 Z689 78),(R Z5453 u102 102),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R Z1790 u39 39),(R Z6532 u64 64),(R Z1790 u39 39),(R Z1790 u39 39)⟩,(R u53 Z2754 53),Z3823⟩,⟨⟨Z947,(R Z5673 u102 102),Z947,Z947⟩,⟨(R u121 Z2125 121),(R Z6961 u94 94),(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u121 Z2944 121),Z4368⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4596,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u68 Z1002 68),(R Z5698 u102 102),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z2219,Z7073,Z2219,Z2219⟩,(R u121 Z3040 121)⟩,⟨⟨Z228,(R Z4974 u15 15),Z228,Z228⟩,⟨(R u90 Z1328 90),Z5974,(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨Z2439,(R Z7464 u46 46),Z2439,Z2439⟩,Z3337⟩,⟨⟨(R u4 Z548 4),(R (R Z5256 u87 87) u102 102),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1571,(R Z6312 u94 94),Z1571,Z1571⟩,⟨Z2666,(R (R Z7762 u64 64) u94 94),Z2666,Z2666⟩,Z3645⟩,⟨⟨Z742,Z5497,Z742,Z742⟩,⟨(R u104 (R u68 Z1857 68) 104),Z6622,(R u104 (R u68 Z1857 68) 104),(R u104 (R u68 Z1857 68) 104)⟩,(R u117 Z2834 117),Z3877⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z4658,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u86 Z1103 86),Z5801,(R u86 Z1103 86),(R u86 Z1103 86)⟩,⟨Z2240,(R Z7237 u64 64),Z2240,Z2240⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨(R u4 Z345 4),(R Z5025 u15 15),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1372,Z6050,Z1372,Z1372⟩,⟨Z2483,Z7585,Z2483,Z2483⟩,Z3412⟩,⟨⟨(R u68 Z589 68),(R Z5294 u87 87),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u32 Z1617 32),(R Z6398 u64 64),(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨(R u124 Z2710 124),(R Z7795 u64 64),(R u124 Z2710 124),(R u124 Z2710 124)⟩,Z3732⟩,⟨⟨(R u32 Z778 32),Z5552,(R u32 Z778 32),(R u32 Z778 32)⟩,⟨(R (R Z1946 u40 40) u46 46),Z6702,(R (R Z1946 u40 40) u46 46),(R (R Z1946 u40 40) u46 46)⟩,(R u104 Z2897 104),(R Z4104 u15 15)⟩⟩,⟨⟨⟨(R u4 Z145 4),Z4715,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨Z1137,Z5823,Z1137,Z1137⟩,⟨Z2321,(R Z7369 u64 64),Z2321,Z2321⟩,(R (R Z3206 u94 94) u122 122)⟩,⟨⟨(R u1 Z398 1),(R Z5045 u15 15),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u32 Z1400 32),Z6142,(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨Z2503,(R Z7647 u94 94),Z2503,Z2503⟩,Z3472⟩,⟨⟨Z637,Z5425,Z637,Z637⟩,⟨(R u42 Z1717 42),Z6457,(R u42 Z1717 42),(R u42 Z1717 42)⟩,⟨(R u117 Z2740 117),(R (R Z7851 u46 46) u64 64),(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3780⟩,⟨⟨(R u90 (R u86 Z895 86) 90),Z5571,(R u90 (R u86 Z895 86) 90),(R u90 (R u86 Z895 86) 90)⟩,⟨(R u104 (R u103 Z2064 103) 104),(R Z6829 u94 94),(R u104 (R u103 Z2064 103) 104),(R u104 (R u103 Z2064 103) 104)⟩,(R u57 Z2927 57),(R Z4234 u87 87)⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R Z4936 u15 15) u87 87),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1235,Z5852,Z1235,Z1235⟩,⟨(R (R Z2395 u102 102) u106 106),Z7435,(R (R Z2395 u102 102) u106 106),(R (R Z2395 u102 102) u106 106)⟩,Z3263⟩,⟨⟨(R Z514 u15 15),(R Z5220 u87 87),(R Z514 u15 15),(R Z514 u15 15)⟩,⟨(R Z1495 u94 94),(R Z6230 u64 64),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R Z2610 u122 122),(R Z7688 u94 94),(R Z2610 u122 122),(R Z2610 u122 122)⟩,Z3577⟩,⟨⟨(R (R u78 Z699 78) u94 94),Z5476,(R (R u78 Z699 78) u94 94),(R (R u78 Z699 78) u94 94)⟩,⟨(R u103 Z1802 103),(R Z6550 u94 94),(R u103 Z1802 103),(R u103 Z1802 103)⟩,(R u53 Z2759 53),Z3829⟩,⟨⟨(R Z966 u87 87),(R Z5678 u102 102),(R Z966 u87 87),(R Z966 u87 87)⟩,⟨(R u42 Z2150 42),(R Z6978 u46 46),(R u42 Z2150 42),(R u42 Z2150 42)⟩,(R u57 (R u42 Z2954 42) 57),Z4396⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4406,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u4 Z973 4),(R Z5683 u102 102),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R (R u42 Z2161 42) u46 46),(R Z7005 u46 46),(R (R u42 Z2161 42) u46 46),(R (R u42 Z2161 42) u46 46)⟩,(R u57 Z3013 57)⟩,⟨⟨(R u1 Z176 1),(R Z4959 u15 15),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u121 (R u90 Z1268 90) 121),Z5862,(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨Z2413,(R Z7448 u94 94),Z2413,Z2413⟩,(R u124 Z3296 124)⟩,⟨⟨Z529,(R Z5228 u87 87),Z529,Z529⟩,⟨(R u32 Z1504 32),(R Z6254 u94 94),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨Z2634,(R Z7704 u64 64),Z2634,Z2634⟩,Z3594⟩,⟨⟨(R (R u78 Z704 78) u94 94),Z5482,(R (R u78 Z704 78) u94 94),(R (R u78 Z704 78) u94 94)⟩,⟨Z1818,(R (R Z6568 u64 64) u94 94),Z1818,Z1818⟩,(R u117 Z2784 117),Z3837⟩⟩,⟨⟨⟨(R u65 Z24 65),Z4614,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u68 Z1012 68),(R Z5707 u102 102),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z2224,(R (R Z7136 u64 64) u94 94),Z2224,Z2224⟩,(R u124 Z3088 124)⟩,⟨⟨(R Z302 u15 15),(R (R Z4994 u15 15) u102 102),(R Z302 u15 15),(R Z302 u15 15)⟩,⟨(R (R (R u90 Z1340 90) u94 94) u122 122),Z5998,(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R (R u90 Z1340 90) u94 94) u122 122)⟩,⟨(R u103 Z2444 103),(R Z7511 u64 64),(R u103 Z2444 103),(R u103 Z2444 103)⟩,Z3353⟩,⟨⟨(R u4 Z560 4),(R Z5280 u87 87),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R (R Z1600 u87 87) u96 96),(R Z6334 u46 46),(R (R Z1600 u87 87) u96 96),(R (R Z1600 u87 87) u96 96)⟩,⟨Z2693,(R (R Z7768 u64 64) u94 94),Z2693,Z2693⟩,Z3672⟩,⟨⟨Z747,Z5505,Z747,Z747⟩,⟨(R u68 Z1864 68),Z6642,(R u68 Z1864 68),(R u68 Z1864 68)⟩,Z2859,Z3882⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z4674,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u86 Z1118 86),Z5807,(R u86 Z1118 86),(R u86 Z1118 86)⟩,⟨(R Z2267 u60 60),(R Z7261 u46 46),(R Z2267 u60 60),(R Z2267 u60 60)⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨(R u68 Z366 68),(R Z5031 u15 15),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1379,Z6082,Z1379,Z1379⟩,⟨Z2490,Z7602,Z2490,Z2490⟩,Z3422⟩,⟨⟨(R (R Z620 u14 14) u15 15),(R Z5301 u87 87),(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,⟨(R (R u32 Z1630 32) u64 64),Z6414,(R (R u32 Z1630 32) u64 64),(R (R u32 Z1630 32) u64 64)⟩,⟨(R u53 Z2725 53),(R (R Z7814 u46 46) u64 64),(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3739⟩,⟨⟨(R Z809 u96 96),Z5558,(R Z809 u96 96),(R Z809 u96 96)⟩,⟨(R u104 (R u103 Z2005 103) 104),(R Z6730 u64 64),(R u104 (R u103 Z2005 103) 104),(R u104 (R u103 Z2005 103) 104)⟩,(R u104 Z2904 104),(R Z4118 u15 15)⟩⟩,⟨⟨⟨(R u68 Z159 68),Z4732,(R u68 Z159 68),(R u68 Z159 68)⟩,⟨Z1153,Z5830,Z1153,Z1153⟩,⟨Z2330,Z7411,Z2330,Z2330⟩,(R Z3233 u64 64)⟩,⟨⟨(R u65 Z427 65),(R Z5052 u15 15),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u124 Z1429 124),Z6170,(R u124 Z1429 124),(R u124 Z1429 124)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z7656 u46 46),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3495⟩,⟨⟨Z645,(R Z5445 u102 102),Z645,Z645⟩,⟨(R (R Z1763 u102 102) u106 106),(R Z6489 u64 64),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,(R u117 Z2745 117),Z3789⟩,⟨⟨(R u90 (R u86 Z908 86) 90),Z5577,(R u90 (R u86 Z908 86) 90),(R u90 (R u86 Z908 86) 90)⟩,⟨(R u104 (R Z2082 u102 102) 104),(R (R Z6880 u46 46) u64 64),(R u104 (R Z2082 u102 102) 104),(R u104 (R Z2082 u102 102) 104)⟩,(R u121 Z2937 121),Z4316⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4420,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u4 Z982 4),(R Z5688 u102 102),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z2196,(R Z7027 u46 46),Z2196,Z2196⟩,(R u124 (R u121 Z3027 121) 124)⟩,⟨⟨(R u65 Z202 65),(R Z4964 u15 15),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u121 Z1276 121),Z5871,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2431,(R (R Z7452 u64 64) u94 94),Z2431,Z2431⟩,(R Z3314 u96 96)⟩,⟨⟨Z538,(R Z5233 u87 87),Z538,Z538⟩,⟨(R u32 Z1557 32),(R Z6278 u46 46),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2649,(R (R Z7737 u46 46) u94 94),Z2649,Z2649⟩,Z3614⟩,⟨⟨Z735,Z5487,Z735,Z735⟩,⟨(R u4 Z1833 4),(R Z6597 u64 64),(R u4 Z1833 4),(R u4 Z1833 4)⟩,(R u53 Z2807 53),Z3861⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4628,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1023,Z5792,Z1023,Z1023⟩,⟨Z2233,Z7164,Z2233,Z2233⟩,(R u124 Z3098 124)⟩,⟨⟨(R u103 Z316 103),(R (R Z4998 u15 15) u102 102),(R u103 Z316 103),(R u103 Z316 103)⟩,⟨Z1358,Z6018,Z1358,Z1358⟩,⟨Z2450,(R Z7538 u64 64),Z2450,Z2450⟩,Z3373⟩,⟨⟨(R u68 Z574 68),(R Z5285 u87 87),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R (R Z1604 u87 87) u96 96),(R Z6348 u64 64),(R (R Z1604 u87 87) u96 96),(R (R Z1604 u87 87) u96 96)⟩,⟨(R u124 Z2700 124),(R Z7778 u46 46),(R u124 Z2700 124),(R u124 Z2700 124)⟩,Z3710⟩,⟨⟨Z751,(R Z5525 u102 102),Z751,Z751⟩,⟨(R u53 Z1891 53),(R Z6674 u46 46),(R u53 Z1891 53),(R u53 Z1891 53)⟩,(R (R Z2883 u40 40) u64 64),Z3886⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z4690,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u86 Z1125 86),Z5813,(R u86 Z1125 86),(R u86 Z1125 86)⟩,⟨(R Z2290 u106 106),(R Z7283 u46 46),(R Z2290 u106 106),(R Z2290 u106 106)⟩,(R (R Z3179 u46 46) u64 64)⟩,⟨⟨(R u104 (R u68 Z373 68) 104),(R Z5036 u15 15),(R u104 (R u68 Z373 68) 104),(R u104 (R u68 Z373 68) 104)⟩,⟨Z1387,(R Z6100 u64 64),Z1387,Z1387⟩,⟨(R u104 Z2494 104),(R (R Z7629 u46 46) u64 64),(R u104 Z2494 104),(R u104 Z2494 104)⟩,Z3430⟩,⟨⟨(R u78 Z628 78),(R Z5306 u87 87),(R u78 Z628 78),(R u78 Z628 78)⟩,⟨(R u65 Z1689 65),Z6438,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u53 Z2731 53),Z7824,(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3759⟩,⟨⟨(R u65 Z840 65),Z5562,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u104 (R u103 Z2012 103) 104),(R Z6783 u94 94),(R u104 (R u103 Z2012 103) 104),(R u104 (R u103 Z2012 103) 104)⟩,(R u57 Z2916 57),(R Z4196 u87 87)⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R Z4928 u15 15) u87 87),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u32 Z1190 32),Z5839,(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨Z2344,Z7425,Z2344,Z2344⟩,Z3244⟩,⟨⟨Z436,(R (R Z5210 u87 87) u102 102),Z436,Z436⟩,⟨Z1447,Z6198,Z1447,Z1447⟩,⟨Z2581,(R Z7672 u64 64),Z2581,Z2581⟩,Z3506⟩,⟨⟨(R u78 Z683 78),(R Z5449 u102 102),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R Z1787 u39 39),Z6502,(R Z1787 u39 39),(R Z1787 u39 39)⟩,(R u117 Z2750 117),Z3803⟩,⟨⟨Z940,Z5583,Z940,Z940⟩,⟨(R u57 Z2095 57),(R Z6936 u94 94),(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u121 Z2941 121),Z4352⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4511 u102 102),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u4 Z989 4),(R Z5694 u102 102),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z2212,(R Z7036 u64 64),Z2212,Z2212⟩,(R u121 Z3037 121)⟩,⟨⟨(R u65 Z214 65),(R Z4971 u15 15),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u90 Z1316 90),Z5962,(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨(R u103 Z2436 103),(R Z7457 u46 46),(R u103 Z2436 103),(R u103 Z2436 103)⟩,Z3323⟩,⟨⟨Z544,(R (R Z5251 u87 87) u102 102),Z544,Z544⟩,⟨Z1564,Z6302,Z1564,Z1564⟩,⟨Z2662,(R (R Z7750 u46 46) u94 94),Z2662,Z2662⟩,Z3620⟩,⟨⟨Z739,Z5493,Z739,Z739⟩,⟨(R u104 (R u68 Z1851 68) 104),Z6610,(R u104 (R u68 Z1851 68) 104),(R u104 (R u68 Z1851 68) 104)⟩,(R u53 Z2819 53),Z3874⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4644,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u117 (R u86 Z1059 86) 117),Z5797,(R u117 (R u86 Z1059 86) 117),(R u117 (R u86 Z1059 86) 117)⟩,⟨Z2237,Z7193,Z2237,Z2237⟩,(R u124 (R Z3102 u122 122) 124)⟩,⟨⟨(R u4 Z335 4),(R Z5022 u15 15),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1368,Z6034,Z1368,Z1368⟩,⟨(R (R Z2477 u46 46) u64 64),Z7575,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3385⟩,⟨⟨(R u68 Z583 68),(R Z5290 u87 87),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u32 Z1611 32),Z6374,(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨(R u124 Z2706 124),(R Z7790 u64 64),(R u124 Z2706 124),(R u124 Z2706 124)⟩,Z3725⟩,⟨⟨Z756,(R Z5530 u102 102),Z756,Z756⟩,⟨(R u117 Z1914 117),(R Z6690 u46 46),(R u117 Z1914 117),(R u117 Z1914 117)⟩,(R u104 Z2893 104),(R Z4088 u15 15)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z4706,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1131,Z5819,Z1131,Z1131⟩,⟨(R Z2318 u46 46),(R Z7342 u64 64),(R Z2318 u46 46),(R Z2318 u46 46)⟩,(R Z3183 u46 46)⟩,⟨⟨Z387,(R Z5041 u15 15),Z387,Z387⟩,⟨Z1393,(R Z6130 u94 94),Z1393,Z1393⟩,⟨(R u104 Z2498 104),(R Z7639 u46 46),(R u104 Z2498 104),(R u104 Z2498 104)⟩,Z3469⟩,⟨⟨(R u78 Z633 78),(R Z5419 u102 102),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R u65 Z1703 65),Z6450,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u117 Z2737 117),(R (R Z7845 u46 46) u64 64),(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3775⟩,⟨⟨Z864,Z5567,Z864,Z864⟩,⟨(R u103 Z2029 103),(R Z6819 u94 94),(R u103 Z2029 103),(R u103 Z2029 103)⟩,(R u57 Z2921 57),(R Z4220 u87 87)⟩⟩,⟨⟨⟨(R u68 Z167 68),(R (R Z4932 u15 15) u87 87),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u86 Z1221 86),Z5845,(R u86 Z1221 86),(R u86 Z1221 86)⟩,⟨(R u78 Z2378 78),Z7432,(R u78 Z2378 78),(R u78 Z2378 78)⟩,Z3258⟩,⟨⟨(R u90 (R u78 Z478 78) 90),(R Z5216 u87 87),(R u90 (R u78 Z478 78) 90),(R u90 (R u78 Z478 78) 90)⟩,⟨Z1470,(R Z6218 u46 46),Z1470,Z1470⟩,⟨Z2602,(R (R Z7684 u46 46) u64 64),Z2602,Z2602⟩,Z3540⟩,⟨⟨(R u78 Z691 78),Z5473,(R u78 Z691 78),(R u78 Z691 78)⟩,⟨Z1793,(R Z6534 u94 94),Z1793,Z1793⟩,(R u53 Z2755 53),Z3826⟩,⟨⟨Z952,(R Z5674 u102 102),Z952,Z952⟩,⟨(R u121 Z2126 121),(R Z6970 u64 64),(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R (R u121 Z2945 121) u122 122),(R Z4376 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4600,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u68 Z1004 68),(R Z5700 u102 102),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z2220,(R Z7108 u94 94),Z2220,Z2220⟩,(R u121 Z3041 121)⟩,⟨⟨(R (R Z249 u14 14) u22 22),(R Z4975 u15 15),(R (R Z249 u14 14) u22 22),(R (R Z249 u14 14) u22 22)⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),Z5978,(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨Z2440,(R Z7483 u46 46),Z2440,Z2440⟩,Z3339⟩,⟨⟨(R u4 Z551 4),(R (R Z5257 u87 87) u102 102),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1591,Z6316,Z1591,Z1591⟩,⟨Z2667,(R (R Z7763 u46 46) u94 94),Z2667,Z2667⟩,Z3647⟩,⟨⟨Z743,Z5498,Z743,Z743⟩,⟨(R u68 Z1859 68),(R Z6626 u64 64),(R u68 Z1859 68),(R u68 Z1859 68)⟩,(R u117 (R u103 Z2835 103) 117),Z3878⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z4660,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u86 Z1105 86),Z5802,(R u86 Z1105 86),(R u86 Z1105 86)⟩,⟨Z2241,(R Z7248 u94 94),Z2241,Z2241⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨(R u4 Z346 4),(R Z5027 u15 15),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1373,Z6054,Z1373,Z1373⟩,⟨(R u104 Z2485 104),(R Z7588 u94 94),(R u104 Z2485 104),(R u104 Z2485 104)⟩,Z3413⟩,⟨⟨(R u68 Z590 68),(R Z5296 u87 87),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u32 Z1618 32),(R Z6400 u64 64),(R u32 Z1618 32),(R u32 Z1618 32)⟩,⟨Z2715,(R Z7796 u64 64),Z2715,Z2715⟩,Z3733⟩,⟨⟨(R (R Z780 u14 14) u15 15),Z5553,(R (R Z780 u14 14) u15 15),(R (R Z780 u14 14) u15 15)⟩,⟨(R (R Z1948 u40 40) u46 46),(R Z6710 u64 64),(R (R Z1948 u40 40) u46 46),(R (R Z1948 u40 40) u46 46)⟩,(R u104 Z2899 104),(R Z4106 u15 15)⟩⟩,⟨⟨⟨(R u4 Z152 4),Z4716,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1143,Z5824,Z1143,Z1143⟩,⟨Z2322,(R Z7388 u46 46),Z2322,Z2322⟩,(R (R Z3207 u94 94) u122 122)⟩,⟨⟨(R u1 Z404 1),(R Z5046 u15 15),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R (R Z1418 u26 26) u60 60),Z6150,(R (R Z1418 u26 26) u60 60),(R (R Z1418 u26 26) u60 60)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R (R Z7648 u46 46) u94 94),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3488⟩,⟨⟨Z638,Z5426,Z638,Z638⟩,⟨(R u42 Z1723 42),Z6462,(R u42 Z1723 42),(R u42 Z1723 42)⟩,(R u117 Z2741 117),Z3782⟩,⟨⟨(R u86 Z897 86),Z5572,(R u86 Z897 86),(R u86 Z897 86)⟩,⟨(R u104 (R u103 Z2065 103) 104),(R Z6839 u94 94),(R u104 (R u103 Z2065 103) 104),(R u104 (R u103 Z2065 103) 104)⟩,(R u57 Z2928 57),(R Z4248 u87 87)⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z4952 u15 15),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u57 Z1248 57),Z5855,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2401,(R Z7440 u46 46),Z2401,Z2401⟩,(R u124 Z3291 124)⟩,⟨⟨(R Z515 u15 15),(R Z5221 u87 87),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R Z1496 u94 94),(R Z6232 u64 64),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R Z2611 u122 122),(R (R Z7693 u46 46) u94 94),(R Z2611 u122 122),(R Z2611 u122 122)⟩,Z3585⟩,⟨⟨(R u78 Z700 78),Z5477,(R u78 Z700 78),(R u78 Z700 78)⟩,⟨(R u103 Z1803 103),(R (R Z6554 u46 46) u94 94),(R u103 Z1803 103),(R u103 Z1803 103)⟩,(R u53 Z2761 53),Z3830⟩,⟨⟨Z967,(R Z5679 u102 102),Z967,Z967⟩,⟨(R u42 Z2151 42),(R Z6981 u64 64),(R u42 Z2151 42),(R u42 Z2151 42)⟩,Z2999,Z4398⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4408,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u4 Z976 4),(R Z5685 u102 102),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R (R u42 Z2162 42) u46 46),(R Z7008 u64 64),(R (R u42 Z2162 42) u46 46),(R (R u42 Z2162 42) u46 46)⟩,(R u57 Z3014 57)⟩,⟨⟨(R u1 Z180 1),(R Z4960 u15 15),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u121 (R u90 Z1270 90) 121),Z5864,(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2428,(R (R Z7449 u46 46) u94 94),Z2428,Z2428⟩,(R u124 Z3301 124)⟩,⟨⟨Z531,(R Z5229 u87 87),Z531,Z531⟩,⟨Z1553,Z6258,Z1553,Z1553⟩,⟨Z2635,(R (R Z7729 u46 46) u64 64),Z2635,Z2635⟩,Z3595⟩,⟨⟨Z732,Z5483,Z732,Z732⟩,⟨(R u4 Z1822 4),Z6570,(R u4 Z1822 4),(R u4 Z1822 4)⟩,(R u117 (R u86 Z2786 86) 117),Z3839⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4616,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u68 Z1013 68),Z5789,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z2225,(R Z7141 u46 46),Z2225,Z2225⟩,(R u124 Z3095 124)⟩,⟨⟨(R (R Z303 u15 15) u39 39),(R (R Z4995 u15 15) u102 102),(R (R Z303 u15 15) u39 39),(R (R Z303 u15 15) u39 39)⟩,⟨Z1341,Z6002,Z1341,Z1341⟩,⟨(R u103 Z2445 103),(R Z7522 u94 94),(R u103 Z2445 103),(R u103 Z2445 103)⟩,Z3355⟩,⟨⟨(R u4 Z561 4),(R Z5281 u87 87),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R (R Z1601 u87 87) u96 96),Z6338,(R (R Z1601 u87 87) u96 96),(R (R Z1601 u87 87) u96 96)⟩,⟨(R u124 Z2694 124),(R Z7772 u46 46),(R u124 Z2694 124),(R u124 Z2694 124)⟩,Z3675⟩,⟨⟨Z748,Z5508,Z748,Z748⟩,⟨Z1871,Z6646,Z1871,Z1871⟩,(R (R Z2880 u40 40) u64 64),Z3883⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z4676,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u86 Z1121 86),Z5809,(R u86 Z1121 86),(R u86 Z1121 86)⟩,⟨(R u124 Z2274 124),(R Z7264 u64 64),(R u124 Z2274 124),(R u124 Z2274 124)⟩,(R u121 (R u117 Z3148 117) 121)⟩,⟨⟨(R u104 (R u68 Z367 68) 104),(R Z5032 u15 15),(R u104 (R u68 Z367 68) 104),(R u104 (R u68 Z367 68) 104)⟩,⟨Z1381,(R Z6086 u46 46),Z1381,Z1381⟩,⟨(R u104 Z2491 104),(R Z7604 u64 64),(R u104 Z2491 104),(R u104 Z2491 104)⟩,Z3424⟩,⟨⟨(R (R Z621 u14 14) u15 15),(R Z5302 u87 87),(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨(R (R u32 Z1631 32) u64 64),Z6418,(R (R u32 Z1631 32) u64 64),(R (R u32 Z1631 32) u64 64)⟩,⟨(R u53 Z2726 53),Z7815,(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3741⟩,⟨⟨Z811,Z5559,Z811,Z811⟩,⟨(R u104 (R u103 Z2007 103) 104),Z6733,(R u104 (R u103 Z2007 103) 104),(R u104 (R u103 Z2007 103) 104)⟩,(R u104 Z2905 104),(R Z4120 u15 15)⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R Z4922 u15 15) u87 87),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1155,Z5833,Z1155,Z1155⟩,⟨Z2332,(R Z7413 u94 94),Z2332,Z2332⟩,(R Z3234 u64 64)⟩,⟨⟨(R u65 Z428 65),(R Z5053 u15 15),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u124 Z1430 124),Z6174,(R u124 Z1430 124),(R u124 Z1430 124)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7659 u64 64),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3498⟩,⟨⟨(R u78 Z679 78),(R Z5446 u102 102),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R (R Z1764 u102 102) u106 106),(R Z6490 u64 64),(R (R Z1764 u102 102) u106 106),(R (R Z1764 u102 102) u106 106)⟩,(R u117 Z2747 117),Z3795⟩,⟨⟨Z917,Z5579,Z917,Z917⟩,⟨Z2083,(R Z6900 u64 64),Z2083,Z2083⟩,(R u121 Z2938 121),(R Z4324 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z4480 u102 102),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u4 Z984 4),(R Z5689 u102 102),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z2198,(R Z7030 u64 64),Z2198,Z2198⟩,(R u124 (R u121 Z3028 121) 124)⟩,⟨⟨(R u65 Z206 65),(R Z4965 u15 15),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u121 Z1277 121),(R Z5950 u64 64),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u103 Z2432 103),Z7453,(R u103 Z2432 103),(R u103 Z2432 103)⟩,Z3317⟩,⟨⟨Z540,(R Z5234 u87 87),Z540,Z540⟩,⟨(R u32 Z1558 32),Z6282,(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨Z2659,(R Z7739 u94 94),Z2659,Z2659⟩,Z3615⟩,⟨⟨Z736,Z5488,Z736,Z736⟩,⟨(R u4 Z1834 4),(R Z6598 u64 64),(R u4 Z1834 4),(R u4 Z1834 4)⟩,(R u53 Z2808 53),Z3866⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4632,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u53 Z1038 53),Z5794,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z2234,(R (R Z7169 u46 46) u64 64),Z2234,Z2234⟩,(R u124 (R Z3099 u122 122) 124)⟩,⟨⟨(R u103 Z322 103),(R (R Z5000 u15 15) u102 102),(R u103 Z322 103),(R u103 Z322 103)⟩,⟨Z1363,Z6022,Z1363,Z1363⟩,⟨Z2454,Z7558,Z2454,Z2454⟩,Z3375⟩,⟨⟨(R u68 Z577 68),(R Z5286 u87 87),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u32 Z1607 32),Z6350,(R u32 Z1607 32),(R u32 Z1607 32)⟩,⟨(R u124 Z2701 124),(R Z7781 u64 64),(R u124 Z2701 124),(R u124 Z2701 124)⟩,Z3712⟩,⟨⟨Z753,(R Z5526 u102 102),Z753,Z753⟩,⟨(R u117 (R u103 Z1909 103) 117),Z6678,(R u117 (R u103 Z1909 103) 117),(R u117 (R u103 Z1909 103) 117)⟩,(R (R Z2884 u40 40) u64 64),(R (R Z4056 u15 15) u87 87)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z4692,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R (R u86 Z1126 86) u94 94),Z5816,(R (R u86 Z1126 86) u94 94),(R (R u86 Z1126 86) u94 94)⟩,⟨Z2295,Z7284,Z2295,Z2295⟩,(R Z3180 u64 64)⟩,⟨⟨(R u68 Z377 68),(R Z5037 u15 15),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1389,Z6110,Z1389,Z1389⟩,⟨(R u104 Z2495 104),(R Z7633 u94 94),(R u104 Z2495 104),(R u104 Z2495 104)⟩,Z3443⟩,⟨⟨(R u78 Z629 78),(R Z5308 u87 87),(R u78 Z629 78),(R u78 Z629 78)⟩,⟨(R u65 Z1692 65),Z6442,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u53 Z2732 53),(R Z7827 u46 46),(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3761⟩,⟨⟨(R u65 Z849 65),Z5564,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u104 (R u103 Z2013 103) 104),Z6784,(R u104 (R u103 Z2013 103) 104),(R u104 (R u103 Z2013 103) 104)⟩,(R u57 Z2917 57),(R Z4198 u87 87)⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R Z4929 u15 15) u87 87),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u32 Z1191 32),Z5841,(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z2345,Z7429,Z2345,Z2345⟩,Z3246⟩,⟨⟨Z440,(R Z5213 u87 87),Z440,Z440⟩,⟨Z1450,Z6202,Z1450,Z1450⟩,⟨Z2582,(R Z7678 u46 46),Z2582,Z2582⟩,Z3536⟩,⟨⟨(R u78 Z685 78),(R Z5450 u102 102),(R u78 Z685 78),(R u78 Z685 78)⟩,⟨(R Z1788 u39 39),Z6526,(R Z1788 u39 39),(R Z1788 u39 39)⟩,(R u117 Z2751 117),Z3806⟩,⟨⟨Z941,Z5586,Z941,Z941⟩,⟨(R u121 Z2121 121),(R Z6945 u64 64),(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u121 Z2942 121),Z4364⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4512 u102 102),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u4 Z990 4),(R Z5696 u102 102),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z2216,Z7070,Z2216,Z2216⟩,(R u121 Z3038 121)⟩,⟨⟨(R u65 Z219 65),(R Z4972 u15 15),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u90 Z1317 90),Z5966,(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2437,Z7459,Z2437,Z2437⟩,Z3331⟩,⟨⟨Z545,(R (R Z5253 u87 87) u102 102),Z545,Z545⟩,⟨Z1566,Z6306,Z1566,Z1566⟩,⟨Z2663,(R (R Z7753 u64 64) u94 94),Z2663,Z2663⟩,Z3642⟩,⟨⟨Z740,Z5494,Z740,Z740⟩,⟨(R u68 Z1853 68),(R Z6614 u46 46),(R u68 Z1853 68),(R u68 Z1853 68)⟩,(R u53 Z2821 53),Z3875⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4648,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u117 Z1067 117),Z5798,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2238,(R Z7228 u94 94),Z2238,Z2238⟩,(R u124 (R Z3104 u122 122) 124)⟩,⟨⟨(R u4 Z339 4),(R Z5023 u15 15),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1369,Z6042,Z1369,Z1369⟩,⟨(R (R (R Z2480 u40 40) u46 46) u64 64),(R Z7577 u64 64),(R (R (R Z2480 u40 40) u46 46) u64 64),(R (R (R Z2480 u40 40) u46 46) u64 64)⟩,Z3386⟩,⟨⟨(R u68 Z586 68),(R Z5291 u87 87),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u32 Z1612 32),Z6390,(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨(R u124 Z2707 124),(R Z7791 u46 46),(R u124 Z2707 124),(R u124 Z2707 124)⟩,Z3727⟩,⟨⟨Z757,(R Z5531 u102 102),Z757,Z757⟩,⟨(R u117 Z1917 117),(R (R Z6698 u46 46) u64 64),(R u117 Z1917 117),(R u117 Z1917 117)⟩,Z2894,(R Z4092 u15 15)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z4708,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1134,Z5821,Z1134,Z1134⟩,⟨(R Z2319 u46 46),(R (R Z7358 u46 46) u94 94),(R Z2319 u46 46),(R Z2319 u46 46)⟩,(R (R Z3184 u46 46) u64 64)⟩,⟨⟨(R u1 Z389 1),(R Z5042 u15 15),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1394,Z6134,Z1394,Z1394⟩,⟨Z2499,(R Z7642 u64 64),Z2499,Z2499⟩,Z3470⟩,⟨⟨(R u78 Z634 78),Z5423,(R u78 Z634 78),(R u78 Z634 78)⟩,⟨Z1706,(R Z6454 u94 94),Z1706,Z1706⟩,⟨(R u117 Z2738 117),Z7846,(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3776⟩,⟨⟨(R (R Z885 u22 22) u26 26),Z5568,(R (R Z885 u22 22) u26 26),(R (R Z885 u22 22) u26 26)⟩,⟨(R u104 (R u103 Z2061 103) 104),(R Z6825 u46 46),(R u104 (R u103 Z2061 103) 104),(R u104 (R u103 Z2061 103) 104)⟩,(R u57 Z2922 57),(R Z4224 u87 87)⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R Z4933 u15 15) u87 87),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u86 Z1224 86),Z5848,(R u86 Z1224 86),(R u86 Z1224 86)⟩,⟨(R u78 Z2384 78),(R Z7433 u64 64),(R u78 Z2384 78),(R u78 Z2384 78)⟩,Z3259⟩,⟨⟨Z493,(R Z5217 u87 87),Z493,Z493⟩,⟨Z1471,Z6222,Z1471,Z1471⟩,⟨(R Z2607 u122 122),(R Z7686 u64 64),(R Z2607 u122 122),(R Z2607 u122 122)⟩,Z3574⟩,⟨⟨(R u78 Z693 78),Z5474,(R u78 Z693 78),(R u78 Z693 78)⟩,⟨(R u103 Z1796 103),(R Z6536 u94 94),(R u103 Z1796 103),(R u103 Z1796 103)⟩,(R u53 Z2756 53),Z3827⟩,⟨⟨Z958,(R Z5675 u102 102),Z958,Z958⟩,⟨(R u121 Z2128 121),Z6971,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u57 Z2951 57),Z4388⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4602,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u68 Z1006 68),(R Z5701 u102 102),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z2221,(R Z7114 u46 46),Z2221,Z2221⟩,(R u124 Z3085 124)⟩,⟨⟨(R u86 (R u78 Z262 78) 86),(R Z4977 u15 15),(R u86 (R u78 Z262 78) 86),(R u86 (R u78 Z262 78) 86)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),Z5982,(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨(R u103 Z2441 103),(R (R Z7485 u46 46) u64 64),(R u103 Z2441 103),(R u103 Z2441 103)⟩,Z3341⟩,⟨⟨(R u4 Z554 4),(R Z5277 u87 87),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1592,Z6318,Z1592,Z1592⟩,⟨Z2678,(R (R Z7764 u46 46) u94 94),Z2678,Z2678⟩,Z3649⟩,⟨⟨Z744,Z5499,Z744,Z744⟩,⟨(R u68 Z1860 68),(R Z6628 u64 64),(R u68 Z1860 68),(R u68 Z1860 68)⟩,(R u117 Z2843 117),Z3879⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z4666,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u86 Z1108 86),Z5803,(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨Z2242,(R Z7252 u94 94),Z2242,Z2242⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨(R u4 Z351 4),(R Z5028 u15 15),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1374,Z6058,Z1374,Z1374⟩,⟨Z2487,(R (R Z7593 u46 46) u94 94),Z2487,Z2487⟩,Z3415⟩,⟨⟨(R u68 Z592 68),(R Z5297 u87 87),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u32 Z1620 32),Z6402,(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨(R u53 Z2721 53),Z7800,(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3735⟩,⟨⟨(R u78 Z785 78),Z5554,(R u78 Z785 78),(R u78 Z785 78)⟩,⟨(R Z1949 u46 46),(R Z6712 u64 64),(R Z1949 u46 46),(R Z1949 u46 46)⟩,(R u104 Z2901 104),(R Z4108 u15 15)⟩⟩,⟨⟨⟨(R u4 Z153 4),Z4718,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1146,Z5826,Z1146,Z1146⟩,⟨Z2325,(R (R Z7394 u46 46) u64 64),Z2325,Z2325⟩,(R (R Z3209 u94 94) u122 122)⟩,⟨⟨(R u65 Z415 65),(R Z5047 u15 15),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u90 Z1422 90),(R Z6154 u46 46),(R u90 Z1422 90),(R u90 Z1422 90)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z7649 u94 94),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3489⟩,⟨⟨Z639,Z5427,Z639,Z639⟩,⟨(R u42 Z1729 42),Z6474,(R u42 Z1729 42),(R u42 Z1729 42)⟩,(R u117 Z2742 117),Z3784⟩,⟨⟨(R u90 Z899 90),Z5573,(R u90 Z899 90),(R u90 Z899 90)⟩,⟨(R u104 (R u103 Z2066 103) 104),(R (R Z6847 u64 64) u94 94),(R u104 (R u103 Z2066 103) 104),(R u104 (R u103 Z2066 103) 104)⟩,(R u57 Z2929 57),(R Z4250 u87 87)⟩⟩,⟨⟨⟨(R u68 Z172 68),(R (R Z4954 u15 15) u102 102),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u57 Z1250 57),Z5856,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2402,(R Z7443 u64 64),Z2402,Z2402⟩,Z3292⟩,⟨⟨Z517,(R (R Z5223 u87 87) u102 102),Z517,Z517⟩,⟨(R Z1497 u94 94),Z6234,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2613,(R (R Z7696 u64 64) u94 94),Z2613,Z2613⟩,Z3589⟩,⟨⟨(R (R u78 Z701 78) u94 94),Z5479,(R (R u78 Z701 78) u94 94),(R (R u78 Z701 78) u94 94)⟩,⟨Z1805,(R (R Z6556 u46 46) u94 94),Z1805,Z1805⟩,(R u117 Z2780 117),Z3831⟩,⟨⟨(R Z968 u87 87),(R Z5680 u102 102),(R Z968 u87 87),(R Z968 u87 87)⟩,⟨(R (R u42 Z2157 42) u46 46),(R Z6991 u64 64),(R (R u42 Z2157 42) u46 46),(R (R u42 Z2157 42) u46 46)⟩,(R u57 Z3010 57),Z4400⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4416,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u4 Z978 4),(R Z5686 u102 102),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z2189,(R Z7015 u64 64),Z2189,Z2189⟩,(R u57 Z3015 57)⟩,⟨⟨(R u1 Z186 1),(R Z4961 u15 15),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u121 (R u90 Z1271 90) 121),Z5865,(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨(R u103 Z2429 103),(R Z7450 u94 94),(R u103 Z2429 103),(R u103 Z2429 103)⟩,(R u124 Z3302 124)⟩,⟨⟨Z532,(R Z5230 u87 87),Z532,Z532⟩,⟨(R u32 Z1554 32),Z6262,(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨Z2639,(R Z7734 u94 94),Z2639,Z2639⟩,Z3596⟩,⟨⟨Z733,Z5484,Z733,Z733⟩,⟨(R u4 Z1827 4),Z6582,(R u4 Z1827 4),(R u4 Z1827 4)⟩,(R u117 (R u86 Z2788 86) 117),Z3840⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4620,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u68 Z1015 68),Z5790,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z2228,Z7142,Z2228,Z2228⟩,(R u124 Z3096 124)⟩,⟨⟨(R (R Z306 u15 15) u39 39),(R (R Z4996 u15 15) u102 102),(R (R Z306 u15 15) u39 39),(R (R Z306 u15 15) u39 39)⟩,⟨Z1347,Z6010,Z1347,Z1347⟩,⟨Z2446,(R (R Z7527 u46 46) u94 94),Z2446,Z2446⟩,Z3357⟩,⟨⟨(R u4 Z563 4),(R Z5283 u87 87),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R Z1602 u96 96),Z6342,(R Z1602 u96 96),(R Z1602 u96 96)⟩,⟨(R u124 Z2697 124),Z7773,(R u124 Z2697 124),(R u124 Z2697 124)⟩,Z3677⟩,⟨⟨Z749,(R Z5523 u102 102),Z749,Z749⟩,⟨(R u53 Z1879 53),(R Z6650 u64 64),(R u53 Z1879 53),(R u53 Z1879 53)⟩,(R Z2881 u64 64),Z3884⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z4686,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R (R u86 Z1123 86) u94 94),Z5810,(R (R u86 Z1123 86) u94 94),(R (R u86 Z1123 86) u94 94)⟩,⟨(R u124 Z2276 124),Z7269,(R u124 Z2276 124),(R u124 Z2276 124)⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨(R u68 Z371 68),(R Z5034 u15 15),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1384,Z6094,Z1384,Z1384⟩,⟨Z2492,Z7609,Z2492,Z2492⟩,Z3425⟩,⟨⟨(R u78 Z626 78),(R Z5303 u87 87),(R u78 Z626 78),(R u78 Z626 78)⟩,⟨Z1659,Z6422,Z1659,Z1659⟩,⟨(R u53 Z2728 53),(R Z7816 u64 64),(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3756⟩,⟨⟨(R u1 Z814 1),Z5560,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u104 (R u103 Z2008 103) 104),Z6781,(R u104 (R u103 Z2008 103) 104),(R u104 (R u103 Z2008 103) 104)⟩,Z2907,(R Z4193 u87 87)⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R Z4923 u15 15) u87 87),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1182,Z5834,Z1182,Z1182⟩,⟨Z2334,Z7423,Z2334,Z2334⟩,(R Z3235 u64 64)⟩,⟨⟨(R u65 Z430 65),(R Z5056 u15 15),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u124 (R u90 Z1435 90) 124),Z6186,(R u124 (R u90 Z1435 90) 124),(R u124 (R u90 Z1435 90) 124)⟩,⟨Z2560,(R Z7663 u46 46),Z2560,Z2560⟩,Z3501⟩,⟨⟨(R u78 Z680 78),(R Z5447 u102 102),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1765,(R Z6492 u64 64),Z1765,Z1765⟩,(R u117 Z2748 117),Z3799⟩,⟨⟨Z935,Z5580,Z935,Z935⟩,⟨(R u57 (R u42 Z2086 42) 57),(R Z6916 u64 64),(R u57 (R u42 Z2086 42) 57),(R u57 (R u42 Z2086 42) 57)⟩,(R u121 Z2939 121),Z4346⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4506 u102 102),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u4 Z986 4),(R Z5691 u102 102),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z2207,(R (R Z7033 u46 46) u64 64),Z2207,Z2207⟩,(R u124 (R u121 Z3029 121) 124)⟩,⟨⟨(R u65 Z212 65),(R (R Z4967 u15 15) u102 102),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u121 Z1279 121),Z5954,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2434,Z7454,Z2434,Z2434⟩,Z3319⟩,⟨⟨Z541,(R (R Z5249 u87 87) u102 102),Z541,Z541⟩,⟨(R u32 Z1560 32),Z6294,(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨Z2660,(R (R Z7740 u64 64) u94 94),Z2660,Z2660⟩,Z3617⟩,⟨⟨Z737,Z5490,Z737,Z737⟩,⟨(R u4 Z1838 4),(R Z6600 u64 64),(R u4 Z1838 4),(R u4 Z1838 4)⟩,(R u53 Z2810 53),Z3868⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4636,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u117 (R u86 Z1056 86) 117),Z5795,(R u117 (R u86 Z1056 86) 117),(R u117 (R u86 Z1056 86) 117)⟩,⟨Z2235,Z7190,Z2235,Z2235⟩,(R u124 (R Z3100 u122 122) 124)⟩,⟨⟨(R Z328 u87 87),(R (R Z5001 u15 15) u102 102),(R Z328 u87 87),(R Z328 u87 87)⟩,⟨Z1364,(R Z6026 u64 64),Z1364,Z1364⟩,⟨Z2461,(R Z7568 u94 94),Z2461,Z2461⟩,Z3382⟩,⟨⟨(R u68 Z580 68),(R Z5287 u87 87),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u32 Z1608 32),Z6366,(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨(R u124 Z2703 124),(R Z7787 u46 46),(R u124 Z2703 124),(R u124 Z2703 124)⟩,Z3713⟩,⟨⟨Z754,(R Z5527 u102 102),Z754,Z754⟩,⟨(R u117 (R u103 Z1911 103) 117),Z6682,(R u117 (R u103 Z1911 103) 117),(R u117 (R u103 Z1911 103) 117)⟩,(R (R Z2885 u40 40) u64 64),(R Z4068 u15 15)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z4702,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R (R u86 Z1127 86) u94 94),Z5817,(R (R u86 Z1127 86) u94 94),(R (R u86 Z1127 86) u94 94)⟩,⟨Z2310,(R Z7287 u46 46),Z2310,Z2310⟩,(R (R Z3181 u46 46) u64 64)⟩,⟨⟨(R u104 (R u68 Z378 68) 104),(R Z5038 u15 15),(R u104 (R u68 Z378 68) 104),(R u104 (R u68 Z378 68) 104)⟩,⟨Z1390,Z6118,Z1390,Z1390⟩,⟨Z2496,Z7634,Z2496,Z2496⟩,Z3445⟩,⟨⟨(R u78 Z631 78),(R Z5309 u87 87),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R u65 Z1694 65),(R Z6446 u64 64),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u53 Z2735 53),(R (R Z7829 u46 46) u64 64),(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3762⟩,⟨⟨(R u65 Z851 65),Z5565,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u103 Z2016 103),(R Z6789 u46 46),(R u103 Z2016 103),(R u103 Z2016 103)⟩,(R u57 Z2918 57),(R Z4200 u87 87)⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R Z4930 u15 15) u87 87),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u32 Z1200 32),Z5842,(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2346,(R Z7430 u46 46),Z2346,Z2346⟩,Z3247⟩,⟨⟨(R (R Z461 u14 14) u26 26),(R Z5214 u87 87),(R (R Z461 u14 14) u26 26),(R (R Z461 u14 14) u26 26)⟩,⟨Z1453,Z6206,Z1453,Z1453⟩,⟨Z2585,(R Z7681 u64 64),Z2585,Z2585⟩,Z3538⟩,⟨⟨(R u78 Z687 78),(R Z5452 u102 102),(R u78 Z687 78),(R u78 Z687 78)⟩,⟨Z1789,(R Z6530 u64 64),Z1789,Z1789⟩,(R u117 Z2752 117),Z3808⟩,⟨⟨Z945,(R Z5672 u102 102),Z945,Z945⟩,⟨(R u121 Z2123 121),(R Z6958 u64 64),(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u121 Z2943 121),Z4366⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4592,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u68 Z999 68),(R Z5697 u102 102),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z2217,(R Z7072 u94 94),Z2217,Z2217⟩,(R u121 Z3039 121)⟩,⟨⟨Z225,(R Z4973 u15 15),Z225,Z225⟩,⟨(R u90 Z1322 90),Z5970,(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨(R u103 Z2438 103),(R Z7460 u64 64),(R u103 Z2438 103),(R u103 Z2438 103)⟩,Z3333⟩,⟨⟨Z546,(R (R Z5254 u87 87) u102 102),Z546,Z546⟩,⟨Z1568,(R Z6310 u94 94),Z1568,Z1568⟩,⟨Z2665,(R (R Z7759 u46 46) u94 94),Z2665,Z2665⟩,Z3644⟩,⟨⟨Z741,Z5495,Z741,Z741⟩,⟨(R u68 Z1854 68),Z6618,(R u68 Z1854 68),(R u68 Z1854 68)⟩,(R u117 Z2833 117),Z3876⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z4656,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u117 Z1069 117),Z5800,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2239,(R Z7234 u46 46),Z2239,Z2239⟩,Z3105⟩,⟨⟨(R u4 Z340 4),(R Z5024 u15 15),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1370,Z6046,Z1370,Z1370⟩,⟨(R u104 Z2482 104),Z7579,(R u104 Z2482 104),(R u104 Z2482 104)⟩,Z3390⟩,⟨⟨(R u68 Z587 68),(R Z5293 u87 87),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u32 Z1614 32),Z6394,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨(R u124 Z2709 124),(R (R Z7793 u46 46) u64 64),(R u124 Z2709 124),(R u124 Z2709 124)⟩,Z3729⟩,⟨⟨Z758,Z5551,Z758,Z758⟩,⟨(R (R Z1945 u40 40) u46 46),(R (R Z6700 u46 46) u64 64),(R (R Z1945 u40 40) u46 46),(R (R Z1945 u40 40) u46 46)⟩,(R u104 Z2895 104),(R Z4096 u15 15)⟩⟩,⟨⟨⟨(R u4 Z144 4),Z4713,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨Z1135,Z5822,Z1135,Z1135⟩,⟨(R Z2320 u46 46),(R (R Z7361 u64 64) u94 94),(R Z2320 u46 46),(R Z2320 u46 46)⟩,(R Z3205 u122 122)⟩,⟨⟨(R u1 Z392 1),(R Z5043 u15 15),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u32 Z1399 32),Z6138,(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨(R u104 Z2500 104),(R Z7643 u94 94),(R u104 Z2500 104),(R u104 Z2500 104)⟩,Z3471⟩,⟨⟨(R u78 Z635 78),Z5424,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1712,(R Z6456 u94 94),Z1712,Z1712⟩,⟨(R u117 Z2739 117),(R (R Z7850 u46 46) u64 64),(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z3778⟩,⟨⟨(R Z888 u26 26),Z5570,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R u104 (R u103 Z2062 103) 104),(R Z6828 u64 64),(R u104 (R u103 Z2062 103) 104),(R u104 (R u103 Z2062 103) 104)⟩,(R u57 Z2926 57),(R Z4230 u87 87)⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R Z4935 u15 15) u87 87),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R (R Z1233 u87 87) u96 96),Z5849,(R (R Z1233 u87 87) u96 96),(R (R Z1233 u87 87) u96 96)⟩,⟨(R u78 Z2390 78),(R Z7434 u94 94),(R u78 Z2390 78),(R u78 Z2390 78)⟩,Z3260⟩,⟨⟨Z503,(R Z5218 u87 87),Z503,Z503⟩,⟨Z1473,Z6226,Z1473,Z1473⟩,⟨(R Z2608 u122 122),(R Z7687 u64 64),(R Z2608 u122 122),(R Z2608 u122 122)⟩,Z3575⟩,⟨⟨(R u78 Z696 78),Z5475,(R u78 Z696 78),(R u78 Z696 78)⟩,⟨(R u103 Z1797 103),(R Z6538 u94 94),(R u103 Z1797 103),(R u103 Z1797 103)⟩,(R u53 Z2758 53),Z3828⟩,⟨⟨(R Z964 u87 87),(R Z5676 u102 102),(R Z964 u87 87),(R Z964 u87 87)⟩,⟨(R Z2131 u106 106),(R Z6972 u94 94),(R Z2131 u106 106),(R Z2131 u106 106)⟩,(R u57 (R u42 Z2952 42) 57),Z4392⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4606,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u68 Z1008 68),(R Z5703 u102 102),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z2222,(R Z7117 u64 64),Z2222,Z2222⟩,(R u124 Z3086 124)⟩,⟨⟨(R u86 (R u78 Z268 78) 86),(R Z4978 u15 15),(R u86 (R u78 Z268 78) 86),(R u86 (R u78 Z268 78) 86)⟩,⟨(R (R u90 Z1338 90) u122 122),(R Z5990 u94 94),(R (R u90 Z1338 90) u122 122),(R (R u90 Z1338 90) u122 122)⟩,⟨(R u103 Z2442 103),Z7492,(R u103 Z2442 103),(R u103 Z2442 103)⟩,Z3351⟩,⟨⟨(R u4 Z555 4),(R Z5278 u87 87),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1595,Z6322,Z1595,Z1595⟩,⟨(R Z2690 u60 60),(R (R (R Z7765 u46 46) u64 64) u94 94),(R Z2690 u60 60),(R Z2690 u60 60)⟩,Z3651⟩,⟨⟨Z745,Z5502,Z745,Z745⟩,⟨(R u104 (R u68 Z1862 68) 104),Z6634,(R u104 (R u68 Z1862 68) 104),(R u104 (R u68 Z1862 68) 104)⟩,(R u117 (R u103 Z2844 103) 117),Z3880⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z4668,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u86 Z1114 86),Z5805,(R u86 Z1114 86),(R u86 Z1114 86)⟩,⟨(R u42 Z2243 42),(R (R Z7253 u46 46) u94 94),(R u42 Z2243 42),(R u42 Z2243 42)⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨(R u68 Z361 68),(R Z5029 u15 15),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1375,Z6070,Z1375,Z1375⟩,⟨(R u104 Z2488 104),(R (R Z7596 u64 64) u94 94),(R u104 Z2488 104),(R u104 Z2488 104)⟩,Z3417⟩,⟨⟨Z599,(R Z5298 u87 87),Z599,Z599⟩,⟨(R u32 Z1623 32),Z6406,(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨(R u53 Z2722 53),Z7809,(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3737⟩,⟨⟨(R u78 Z786 78),Z5555,(R u78 Z786 78),(R u78 Z786 78)⟩,⟨(R (R Z1950 u40 40) u46 46),Z6716,(R (R Z1950 u40 40) u46 46),(R (R Z1950 u40 40) u46 46)⟩,(R u104 Z2902 104),(R Z4114 u15 15)⟩⟩,⟨⟨⟨(R u4 Z154 4),Z4720,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1151,Z5827,Z1151,Z1151⟩,⟨Z2326,Z7399,Z2326,Z2326⟩,Z3211⟩,⟨⟨(R u65 Z418 65),(R Z5049 u15 15),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u90 Z1423 90),Z6162,(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z7650 u94 94),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3491⟩,⟨⟨Z640,Z5429,Z640,Z640⟩,⟨(R (R Z1760 u102 102) u106 106),(R Z6478 u46 46),(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,(R u117 Z2743 117),Z3786⟩,⟨⟨(R u90 (R u86 Z901 86) 90),Z5575,(R u90 (R u86 Z901 86) 90),(R u90 (R u86 Z901 86) 90)⟩,⟨(R u104 Z2073 104),(R Z6852 u46 46),(R u104 Z2073 104),(R u104 Z2073 104)⟩,(R u121 Z2935 121),(R Z4252 u87 87)⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z4957 u15 15),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u57 Z1251 57),Z5858,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2404,(R Z7444 u94 94),Z2404,Z2404⟩,Z3293⟩,⟨⟨Z525,(R Z5226 u87 87),Z525,Z525⟩,⟨(R Z1498 u94 94),Z6238,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2623,Z7697,Z2623,Z2623⟩,Z3591⟩,⟨⟨(R (R u78 Z702 78) u94 94),Z5480,(R (R u78 Z702 78) u94 94),(R (R u78 Z702 78) u94 94)⟩,⟨(R u103 Z1808 103),(R Z6562 u94 94),(R u103 Z1808 103),(R u103 Z1808 103)⟩,(R u117 Z2781 117),Z3833⟩,⟨⟨(R Z969 u87 87),(R Z5681 u102 102),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨(R (R u42 Z2158 42) u46 46),(R (R Z6997 u46 46) u94 94),(R (R u42 Z2158 42) u46 46),(R (R u42 Z2158 42) u46 46)⟩,(R u57 Z3011 57),Z4402⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27417 ok27417)
