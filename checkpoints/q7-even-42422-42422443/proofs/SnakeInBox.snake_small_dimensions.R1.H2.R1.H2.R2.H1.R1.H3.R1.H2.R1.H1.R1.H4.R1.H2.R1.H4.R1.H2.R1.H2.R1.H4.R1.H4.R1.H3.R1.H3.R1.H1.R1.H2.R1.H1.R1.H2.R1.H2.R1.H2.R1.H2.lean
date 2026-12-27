import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def s34409 : Store4 := (node (node (node (node (node (node (lf 548871) (lf 3473723) (lf 7010438369321756573716) (lf 548871)) (node (lf 1035923583015338118) (lf 1080966174076698682) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1663051) (lf 1116979577059983390) (lf 1663051) (lf 1663051)) (node (lf 132506789388457) (lf 1135019264605585484) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 1812045835) (lf 3506539) (lf 990900779739562006) (lf 1812045835)) (node (lf 105015240155279) (lf 1080981567239487574) (lf 105015240155279) (lf 105015240155279)) (node (lf 62127843418185) (lf 95661135872044) (lf 62127843418185) (lf 62127843418185)) (node (lf 16175194319) (lf 1135039055815114836) (lf 16175194319) (lf 16175194319))) (node (node (lf 12013707411) (lf 125351036682245) (lf 7010609516003201613862) (lf 12013707411)) (node (lf 66524279136281) (lf 113254932512796) (lf 66524279136281) (lf 66524279136281)) (node (lf 118211661586583) (lf 1117019159478976556) (lf 118211661586583) (lf 118211661586583)) (node (lf 138555110105316) (lf 1022420479572934678) (lf 138555110105316) (lf 138555110105316))) (node (node (lf 33537051025421) (lf 138547391594540) (lf 14765654096) (lf 33537051025421)) (node (lf 104466222612656) (lf 117653784674332) (lf 104466222612656) (lf 104466222612656)) (node (lf 123709823844560) (lf 125351037141046) (lf 123709823844560) (lf 123709823844560)) (node (lf 3227913) (lf 6493947545257412608012) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1335435) (lf 3260743) (lf 90169885884436) (lf 1335435)) (node (lf 11879653541) (lf 1117004865827602437) (lf 11879653541) (lf 11879653541)) (node (lf 59928820162573) (lf 918821191442595870) (lf 59928820162573) (lf 59928820162573)) (node (lf 909355) (lf 9298167931624653324364) (lf 909355) (lf 909355))) (node (node (lf 80999653353768227677749252) (lf 3375481) (lf 101165404979226) (lf 80999653353768227677749252)) (node (lf 11216124826914795094032) (lf 136347495645189) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 123709085556937) (lf 918836583665713196) (lf 123709085556937) (lf 123709085556937)) (node (lf 132507057660081) (lf 1035951066443415642) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 10201768068) (lf 86867055984645) (lf 8560136023695180660784) (lf 10201768068)) (node (lf 105016045559963) (lf 102258474139676) (lf 105016045559963) (lf 105016045559963)) (node (lf 103971162662587912732344344) (lf 8412553062806469427246) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 2039929) (lf 1130512369932877872) (lf 2039929) (lf 2039929))) (node (node (lf 4228112399) (lf 1035923580733145134) (lf 4228112399) (lf 4228112399)) (node (lf 97926681115941660810297348) (lf 1117015860944044060) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 134705812644037) (lf 1135030259721961526) (lf 134705812644037) (lf 134705812644037)) (node (lf 3162391) (lf 7010609501709550452748) (lf 3162391) (lf 3162391)))) (node (node (node (lf 188423) (lf 3490133) (lf 7010609506107596963860) (lf 188423)) (node (lf 12550791339) (lf 1117005965339246599) (lf 12550791339) (lf 12550791339)) (node (lf 130306155323533) (lf 1008893184392724510) (lf 130306155323533) (lf 130306155323533)) (node (lf 2056395) (lf 1008919572671840334) (lf 2056395) (lf 2056395))) (node (node (lf 96217938911371) (lf 3383707) (lf 7969741127546529169444) (lf 96217938911371)) (node (lf 3691405347) (lf 1117018060839911524) (lf 3691405347) (lf 3691405347)) (node (lf 5704933443) (lf 1080976068271767596) (lf 5704933443) (lf 5704933443)) (node (lf 811059) (lf 9298185957018279116896) (lf 811059) (lf 811059))) (node (node (lf 5972893719) (lf 1116979577059786757) (lf 114361557975096) (lf 5972893719)) (node (lf 68723570860061) (lf 102260621656092) (lf 68723570860061) (lf 68723570860061)) (node (lf 6107586635) (lf 8265105211006091182126) (lf 6107586635) (lf 6107586635)) (node (lf 1121531563521802424) (lf 12751495230) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 1843345) (lf 9060433974) (lf 1843345) (lf 1843345)) (node (lf 118211393167559) (lf 927828389891768350) (lf 118211393167559) (lf 118211393167559)) (node (lf 135805324288167) (lf 102260621869114) (lf 135805324288167) (lf 135805324288167)) (node (lf 3227943) (lf 990874390923231246) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1187975) (lf 3375461) (lf 14765162516) (lf 1187975)) (node (lf 90673421238057828838834188) (lf 131948912214021) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 114912858300615) (lf 1116979577060278302) (lf 114912858300615) (lf 114912858300615)) (node (lf 16980517101) (lf 123151745499220) (lf 16980517101) (lf 16980517101))) (node (node (lf 9731956877) (lf 95666437472284) (lf 990895283120865316) (lf 9731956877)) (node (lf 34638441930803) (lf 837756396002066460) (lf 34638441930803) (lf 34638441930803)) (node (lf 12544308436063486623764) (lf 1008923970718318636) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 1728691) (lf 1022431474152505358) (lf 1728691) (lf 1728691))) (node (node (lf 50029859676187) (lf 8926167084) (lf 107764890763326) (lf 50029859676187)) (node (lf 11732412989545260630046) (lf 113255335444508) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 794711) (lf 1008908577555300406) (lf 794711) (lf 794711)) (node (lf 1139548161054572732) (lf 2056412) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 92370051022980) (lf 927843783054671877) (lf 92370051022980) (lf 92370051022980)) (node (lf 5436416069) (lf 8264925058224903012382) (lf 5436416069) (lf 5436416069)) (node (lf 66527500738633) (lf 8486511182484352008250) (lf 66527500738633) (lf 66527500738633)) (node (lf 3391797) (lf 96766553096206) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 286739) (lf 3277119) (lf 6936669407425293664276) (lf 286739)) (node (lf 3825541159) (lf 1135009369605242938) (lf 3825541159) (lf 3825541159)) (node (lf 6107521091) (lf 837756397747126302) (lf 6107521091) (lf 6107521091)) (node (lf 136905372803241) (lf 8486466156383682871372) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 10403029131) (lf 3408241) (lf 14765178902) (lf 10403029131)) (node (lf 131403384938639) (lf 1135024762768031830) (lf 131403384938639) (lf 131403384938639)) (node (lf 101553310987325458780586000) (lf 963865983540641836) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 16040714415) (lf 1117010363385856086) (lf 16040714415) (lf 16040714415))) (node (node (lf 14161207443) (lf 131948911755269) (lf 104464745218086) (lf 14161207443)) (node (lf 16711622825) (lf 123151745122332) (lf 16711622825) (lf 16711622825)) (node (lf 1108004270019068054) (lf 963865983540707374) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 8121147479) (lf 124809334931478) (lf 8121147479) (lf 8121147479))) (node (node (lf 10478020865789331144716) (lf 918829990421299246) (lf 15571058792) (lf 10478020865789331144716)) (node (lf 13356277955) (lf 1080981565829988380) (lf 13356277955) (lf 13356277955)) (node (lf 811043) (lf 1035945568885194806) (lf 811043) (lf 811043)) (node (lf 3195149) (lf 6789140486433576091660) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1597603) (lf 3375437) (lf 990883187419037716) (lf 1597603)) (node (lf 15637815465) (lf 113258623828046) (lf 15637815465) (lf 15637815465)) (node (lf 12249124496039062568972) (lf 9150503881753393463326) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 13355938164704931299370) (lf 8855473095452583051340) (lf 13355938164704931299370) (lf 13355938164704931299370))) (node (node (lf 918813498284261508) (lf 3473785) (lf 990896381961420826) (lf 918813498284261508)) (node (lf 11879702673) (lf 1026943867054456837) (lf 11879702673) (lf 11879702673)) (node (lf 132505178579089) (lf 102260621656108) (lf 132505178579089) (lf 132505178579089)) (node (lf 8892402629997261095088) (lf 1035953265466703962) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 84023517438318590189256710) (lf 963857190602063902) (lf 107763951239216) (lf 84023517438318590189256710)) (node (lf 105015911211163) (lf 117653515976732) (lf 105015911211163) (lf 105015911211163)) (node (lf 136904298930391) (lf 918829987132964910) (lf 136904298930391) (lf 136904298930391)) (node (lf 13872496543863466164280) (lf 1022420481854636088) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 10671546511) (lf 1135002771930857477) (lf 10671546511) (lf 10671546511)) (node (lf 918844288368394372) (lf 1117018059967332380) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 9003074085041039229124) (lf 7896125300132025040954) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3293463) (lf 104463000387596) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1237127) (lf 3227993) (lf 7969849205141493235732) (lf 1237127)) (node (lf 837765199679471754) (lf 117653516222471) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 8707854109071898132676) (lf 1116979577060229150) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1941613) (lf 1135020364117262414) (lf 1941613) (lf 1941613))) (node (node (lf 6420178585566483398790) (lf 3506559) (lf 990888686051000356) (lf 6420178585566483398790)) (node (lf 3825623077) (lf 1080990363332509798) (lf 3825623077) (lf 3825623077)) (node (lf 6107586627) (lf 113255738097708) (lf 6107586627) (lf 6107586627)) (node (lf 2056437) (lf 9150666047623862812768) (lf 2056437) (lf 2056437))) (node (node (lf 10268893333) (lf 95666437472300) (lf 990896384243122236) (lf 10268893333)) (node (lf 68723570745373) (lf 1116994970222805020) (lf 68723570745373) (lf 68723570745373)) (node (lf 139103322218701) (lf 1135002771931217966) (lf 139103322218701) (lf 139103322218701)) (node (lf 2072827) (lf 1022435875957178438) (lf 2072827) (lf 2072827))) (node (node (lf 11208532131) (lf 123154362794038) (lf 11208532131) (lf 11208532131)) (node (lf 127007486173379) (lf 1008893184392396830) (lf 127007486173379) (lf 127007486173379)) (node (lf 9076870068535266394310) (lf 963872580879171642) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3375405) (lf 7010456380421731205134) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1187973) (lf 3506533) (lf 84672461881366) (lf 1187973)) (node (lf 34637904994347) (lf 136347495596039) (lf 34637904994347) (lf 34637904994347)) (node (lf 131405666967695) (lf 8855446048566051340318) (lf 131405666967695) (lf 131405666967695)) (node (lf 16980484301) (lf 136347495645268) (lf 16980484301) (lf 16980484301))) (node (node (lf 1187981) (lf 102263507337244) (lf 7969876235535350530084) (lf 1187981)) (node (lf 31339772698647) (lf 963857187447488540) (lf 31339772698647) (lf 31339772698647)) (node (lf 5973401683) (lf 123151745499180) (lf 5973401683) (lf 5973401683)) (node (lf 8121131109) (lf 1022407285298987028) (lf 8121131109) (lf 8121131109))) (node (node (lf 50031738740763) (lf 6040158213) (lf 118760007204926) (lf 50031738740763)) (node (lf 105015911243935) (lf 1035941170838618140) (lf 105015911243935) (lf 105015911243935)) (node (lf 745551) (lf 927853678659469366) (lf 745551) (lf 745551)) (node (lf 909375) (lf 7010402336126691033100) (lf 909375) (lf 909375))) (node (node (lf 125355601207428) (lf 963872583764852794) (lf 125355601207428) (lf 125355601207428)) (node (lf 7047094345) (lf 9150368773764572102686) (lf 7047094345) (lf 7047094345)) (node (lf 108807751488355205353373736) (lf 8855464078357723643962) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3522869) (lf 990895281644470286) (lf 3522869) (lf 3522869))))) (node (node (node (node (lf 1204357) (lf 3178821) (lf 84672327663636) (lf 1204357)) (node (lf 7046766629) (lf 112156226453509) (lf 7046766629) (lf 7046766629)) (node (lf 13758980291) (lf 8412553054010376405022) (lf 13758980291) (lf 13758980291)) (node (lf 9150634525732254580904) (lf 1035940071327088716) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 11476787339) (lf 3506545) (lf 7969732114849716273178) (lf 11476787339)) (node (lf 8781505959783715651726) (lf 125351037190149) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 123709085573325) (lf 102258474139692) (lf 123709085573325) (lf 123709085573325)) (node (lf 62129454063665) (lf 8855446079352376918102) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1220629) (lf 86870344433694) (lf 127554489745446) (lf 1220629)) (node (lf 34638710399019) (lf 136347495268380) (lf 34638710399019) (lf 34638710399019)) (node (lf 1777753) (lf 1035923578652377134) (lf 1777753) (lf 1777753)) (node (lf 974903) (lf 1022418281489170468) (lf 974903) (lf 974903))) (node (node (lf 34636696870935) (lf 963865986695086126) (lf 34636696870935) (lf 34636696870935)) (node (lf 14161600707) (lf 125351037190172) (lf 14161600707) (lf 14161600707)) (node (lf 1859747) (lf 125351037190198) (lf 1859747) (lf 1859747)) (node (lf 3244303) (lf 7010510422517748121612) (lf 3244303) (lf 3244303)))) (node (node (node (lf 172037) (lf 3178833) (lf 7674638249566820237332) (lf 172037)) (node (lf 3154485291) (lf 113258758094926) (lf 3154485291) (lf 3154485291)) (node (lf 114912724082829) (lf 927828390697353246) (lf 114912724082829) (lf 114912724082829)) (node (lf 1941707) (lf 1008919572671791182) (lf 1941707) (lf 1941707))) (node (node (lf 81604190059559036492267526) (lf 3375485) (lf 990910675612794906) (lf 81604190059559036492267526)) (node (lf 16174686353) (lf 1117015861950873696) (lf 16174686353) (lf 16174686353)) (node (lf 8265082710607389065360) (lf 1116994970222805036) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 974965) (lf 1080990361923141722) (lf 974965) (lf 974965))) (node (node (lf 118208171548823) (lf 86870479028254) (lf 14765391920) (lf 118208171548823)) (node (lf 9224218816401005428890) (lf 126450682740764) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 136904298930377) (lf 927837186790375470) (lf 136904298930377) (lf 136904298930377)) (node (lf 136905775456441) (lf 15235219512) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 105014032031887) (lf 112159112134710) (lf 105014032031887) (lf 105014032031887)) (node (lf 1026932878649892996) (lf 1135033558256893980) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 9003074083391570215076) (lf 8855355991966666555450) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3244315) (lf 118756651761676) (lf 3244315) (lf 3244315)))) (node (node (node (lf 598023) (lf 3391835) (lf 990899680093700116) (lf 598023)) (node (lf 33538393350181) (lf 123151745449989) (lf 33538393350181) (lf 33538393350181)) (node (lf 8707854107422429315212) (lf 8412679154799943008286) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7584194605) (lf 9298167932724164952142) (lf 7584194605) (lf 7584194605))) (node (node (lf 7600842271574514024582) (lf 9060433925) (lf 7010591500505180471332) (lf 7600842271574514024582)) (node (lf 4094107685) (lf 1135033558995271782) (lf 4094107685) (lf 4094107685)) (node (lf 117661905731730) (lf 6040485932) (lf 117661905731730) (lf 117661905731730)) (node (lf 2056439) (lf 9396051980) (lf 2056439) (lf 2056439))) (node (node (lf 1253525) (lf 102258474057733) (lf 107764756545596) (lf 1253525)) (node (lf 34638576148527) (lf 963882476215304220) (lf 34638576148527) (lf 34638576148527)) (node (lf 138553499295948) (lf 9298167915131978907694) (lf 138553499295948) (lf 138553499295948)) (node (lf 1711436585663037500) (lf 124809335406672) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 12013854883) (lf 126452897726518) (lf 12013854883) (lf 12013854883)) (node (lf 8486466154191170060422) (lf 1134993975837818910) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1908841) (lf 9150548933142830039098) (lf 1908841) (lf 1908841)) (node (lf 3522861) (lf 90169483231246) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1253521) (lf 3424615) (lf 91269531746326) (lf 1253521)) (node (lf 34637770711055) (lf 117656670388310) (lf 34637770711055) (lf 34637770711055)) (node (lf 1071971074416656526) (lf 8855464062964560855070) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 7584210991) (lf 1080987063388209236) (lf 7584210991) (lf 7584210991))) (node (node (lf 1712273) (lf 5637373957) (lf 14765293604) (lf 1712273)) (node (lf 93696104730989123407855638) (lf 1035914782559158300) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 48934106488855) (lf 136347495645228) (lf 48934106488855) (lf 48934106488855)) (node (lf 8389566549) (lf 1130511268542185492) (lf 8389566549) (lf 8389566549))) (node (node (lf 102815008776331) (lf 125351036813317) (lf 114362363281476) (lf 102815008776331)) (node (lf 1564861) (lf 117653516222492) (lf 1564861) (lf 1564861)) (node (lf 647199) (lf 1026932871938015286) (lf 647199) (lf 647199)) (node (lf 3260675) (lf 6124985642184786214924) (lf 3260675) (lf 3260675))) (node (node (lf 88859811084653856798556166) (lf 1008908577555300357) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14564270279) (lf 927828389891850270) (lf 14564270279) (lf 14564270279)) (node (lf 128108608659625) (lf 8855365009061525962828) (lf 128108608659625) (lf 128108608659625)) (node (lf 3522871) (lf 107761669537806) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 1204359) (lf 3342661) (lf 7231862348601457147924) (lf 1204359)) (node (lf 11342766245) (lf 1026932874152804428) (lf 11342766245) (lf 11342766245)) (node (lf 1679437) (lf 9297996769550045495326) (lf 1679437) (lf 1679437)) (node (lf 893027) (lf 8412724216084984234060) (lf 893027) (lf 893027))) (node (node (lf 7453250302387237781643) (lf 3473779) (lf 990888685379911706) (lf 7453250302387237781643)) (node (lf 26941189365777) (lf 126452763508826) (lf 26941189365777) (lf 26941189365777)) (node (lf 132505178595529) (lf 6040240172) (lf 132505178595529) (lf 132505178595529)) (node (lf 132507192074449) (lf 9150611998930776129622) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 83418980732527781374738436) (lf 86870344515614) (lf 990893084902883376) (lf 83418980732527781374738436)) (node (lf 11584834534455804051482) (lf 963865983540641820) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 53332287332425) (lf 7527109347266800336942) (lf 53332287332425) (lf 53332287332425)) (node (lf 16712130791) (lf 16845668388) (lf 16712130791) (lf 16712130791))) (node (node (lf 4228112411) (lf 95666572050478) (lf 4228112411) (lf 4228112411)) (node (lf 55530505183301) (lf 138546787336220) (lf 55530505183301) (lf 55530505183301)) (node (lf 107598678076773038304280612) (lf 1026943867054456886) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3178773) (lf 6936804511016068513804) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1220741) (lf 3342673) (lf 7010591491709087449108) (lf 1220741)) (node (lf 3959808043) (lf 1008919575289135182) (lf 3959808043) (lf 3959808043)) (node (lf 121510062301381) (lf 9150512888952648220702) (lf 121510062301381) (lf 121510062301381)) (node (lf 1958091) (lf 8265105228598277226574) (lf 1958091) (lf 1958091))) (node (node (lf 96216999387275) (lf 3473789) (lf 6936723459416915230756) (lf 96216999387275)) (node (lf 483379) (lf 1035953265466703877) (lf 483379) (lf 483379)) (node (lf 8855446076609772716176) (lf 112156226453548) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 974947) (lf 1135043453861691482) (lf 974947) (lf 974947))) (node (node (lf 963853893275631750) (lf 1026907585385365534) (lf 990895284463042616) (lf 963853893275631750)) (node (lf 4094124061) (lf 918836583665713180) (lf 4094124061) (lf 4094124061)) (node (lf 1117015867454570648) (lf 1026916379263664174) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 136905641107641) (lf 15235252284) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 1302673) (lf 9060384822) (lf 1302673) (lf 1302673)) (node (lf 98531217821735768226848774) (lf 783713199668428830) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 108203214782563847118798886) (lf 8265069188806141919290) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3490077) (lf 7010429358823966933006) (lf 3490077) (lf 3490077)))) (node (node (node (lf 598041) (lf 3539291) (lf 990906277163565076) (lf 598041)) (node (lf 33538124849165) (lf 125353251864660) (lf 33538124849165) (lf 33538124849165)) (node (lf 44535523106831) (lf 1008893184392773662) (lf 44535523106831) (lf 44535523106831)) (node (lf 8389501005) (lf 1035945568885194836) (lf 8389501005) (lf 8389501005))) (node (node (lf 5435957263) (lf 86870478536732) (lf 101166076067876) (lf 5435957263)) (node (lf 11363716799950966112292) (lf 1135043454465704056) (lf 11363716799950966112292) (lf 11363716799950966112292)) (node (lf 48933972254741) (lf 131948912214060) (lf 48933972254741) (lf 48933972254741)) (node (lf 2056419) (lf 1130494775464869902) (lf 2056419) (lf 2056419))) (node (node (lf 1777817) (lf 112155286667271) (lf 14765490236) (lf 1777817)) (node (lf 34638307647519) (lf 1035940071326973980) (lf 34638307647519) (lf 34638307647519)) (node (lf 6510305359) (lf 918836583665713206) (lf 6510305359) (lf 6510305359)) (node (lf 139104664395965) (lf 15235481688) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 55528357437477) (lf 138546787041285) (lf 55528357437477) (lf 55528357437477)) (node (lf 4899528773) (lf 7600842271570151194654) (lf 4899528773) (lf 4899528773)) (node (lf 66527500754985) (lf 1080966172667232314) (lf 66527500754985) (lf 66527500754985)) (node (lf 3178801) (lf 6936768483318561112078) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1646745) (lf 3359083) (lf 990895282181341206) (lf 1646745)) (node (lf 97318524510375) (lf 1008923970718318599) (lf 97318524510375) (lf 97318524510375)) (node (lf 53331750412365) (lf 9298194927933650157598) (lf 53331750412365) (lf 53331750412365)) (node (lf 909391) (lf 1080989262411497556) (lf 909391) (lf 909391))) (node (node (lf 1812111379) (lf 8926216220) (lf 96768163708966) (lf 1812111379)) (node (lf 3825655849) (lf 95660598984732) (lf 3825655849) (lf 3825655849)) (node (lf 119311441748119) (lf 1080987063388209196) (lf 119311441748119) (lf 119311441748119)) (node (lf 958549) (lf 15234924564) (lf 958549) (lf 958549))) (node (node (lf 102265185853578) (lf 126452897726508) (lf 114362497499206) (lf 102265185853578)) (node (lf 12685090993) (lf 126450682986524) (lf 12685090993) (lf 12685090993)) (node (lf 123709890961617) (lf 113255738097718) (lf 123709890961617) (lf 123709890961617)) (node (lf 3482023) (lf 990873291277369356) (lf 3482023) (lf 3482023))) (node (node (lf 783718705347707014) (lf 1026922978682372154) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 15638012101) (lf 1008893184392478750) (lf 15638012101) (lf 15638012101)) (node (lf 136904835915977) (lf 1026932871938080844) (lf 136904835915977) (lf 136904835915977)) (node (lf 3309881) (lf 114358739402766) (lf 3309881) (lf 3309881)))))) (node (node (node (node (node (lf 155659) (lf 3506491) (lf 82473304375316) (lf 155659)) (node (lf 1384489) (lf 1116994970222804997) (lf 1384489) (lf 1384489)) (node (lf 5302231115) (lf 1134993975837900830) (lf 5302231115) (lf 5302231115)) (node (lf 136904835899593) (lf 963882476483821644) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 1812062219) (lf 3539307) (lf 108861718052886) (lf 1812062219)) (node (lf 131403519221903) (lf 1117010364258517078) (lf 131403519221903) (lf 131403519221903)) (node (lf 62128917192781) (lf 837765192095219756) (lf 62128917192781) (lf 62128917192781)) (node (lf 16175194287) (lf 1008923970718351446) (lf 16175194287) (lf 16175194287))) (node (node (lf 14161191059) (lf 125353251864604) (lf 990895283255083046) (lf 14161191059)) (node (lf 8120639529) (lf 5637505052) (lf 8120639529) (lf 8120639529)) (node (lf 135804116066455) (lf 837765192095285294) (lf 135804116066455) (lf 135804116066455)) (node (lf 2023543) (lf 1022425977131155478) (lf 2023543) (lf 2023543))) (node (node (lf 33537050976269) (lf 95666437537838) (lf 127557308317776) (lf 33537050976269)) (node (lf 1597507) (lf 1008923970718318620) (lf 1597507) (lf 1597507)) (node (lf 827491) (lf 117653784674358) (lf 827491) (lf 827491)) (node (lf 3260681) (lf 6789095450437302304780) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1597579) (lf 3342663) (lf 6789149498030877360148) (lf 1597579)) (node (lf 12416524453) (lf 1135019264605519877) (lf 12416524453) (lf 12416524453)) (node (lf 12249124497688531386436) (lf 8265060166213724373022) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 811083) (lf 8486529206778466173004) (lf 811083) (lf 811083))) (node (node (lf 81000833945388945089052676) (lf 3408249) (lf 7231970438291049119770) (lf 81000833945388945089052676)) (node (lf 11216124826914660876304) (lf 136348368306266) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 132505178579145) (lf 927843783054671916) (lf 132505178579145) (lf 132505178579145)) (node (lf 132506789224625) (lf 1080987063388209242) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 1237015) (lf 86870344761374) (lf 103365904662576) (lf 1237015)) (node (lf 103916399648923) (lf 112155286749212) (lf 103916399648923) (lf 103916399648923)) (node (lf 103972048106303450790821912) (lf 8855274920576303972398) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 66528440164409) (lf 1022431476434206768) (lf 66528440164409) (lf 66528440164409))) (node (node (lf 10671579287) (lf 1080959577006932014) (lf 10671579287) (lf 10671579287)) (node (lf 97926681115943860034904068) (lf 1135030259721961500) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 128108474179749) (lf 1135043453861691446) (lf 128108474179749) (lf 128108474179749)) (node (lf 3211543) (lf 990895281510252556) (lf 3211543) (lf 3211543)))) (node (node (node (lf 319495) (lf 3539285) (lf 990895282047123476) (lf 319495)) (node (lf 11745452171) (lf 1135020364721520718) (lf 11745452171) (lf 11745452171)) (node (lf 121509793800333) (lf 1026907583170641950) (lf 121509793800333) (lf 121509793800333)) (node (lf 2056363) (lf 1026933971449757774) (lf 2056363) (lf 2056363))) (node (node (lf 113810124955787) (lf 3408255) (lf 91270471270436) (lf 113810124955787)) (node (lf 12550824099) (lf 1135032458745249797) (lf 12550824099) (lf 12550824099)) (node (lf 5704933395) (lf 1117004865827602476) (lf 5704933395) (lf 5704933395)) (node (lf 679987) (lf 8855473106447699329120) (lf 679987) (lf 679987))) (node (node (lf 3825410069) (lf 1116979577932939294) (lf 118759604551736) (lf 3825410069)) (node (lf 4094009373) (lf 1008908577555300380) (lf 4094009373) (lf 4094009373)) (node (lf 6107586587) (lf 8855401021365870575662) (lf 6107586587) (lf 6107586587)) (node (lf 9187586568371679461560) (lf 15235268670) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 123155906756752) (lf 123151745204229) (lf 123155906756752) (lf 123155906756752)) (node (lf 127007486189767) (lf 86867056099358) (lf 127007486189767) (lf 127007486189767)) (node (lf 128108608413863) (lf 1008908577555513402) (lf 128108608413863) (lf 128108608413863)) (node (lf 3260711) (lf 82472901722126) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1253511) (lf 3391845) (lf 127553281785876) (lf 1253511)) (node (lf 90673421238059478307602444) (lf 131950321729620) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 114912858300559) (lf 1134993975838195742) (lf 114912858300559) (lf 114912858300559)) (node (lf 16175177933) (lf 125351037190228) (lf 16175177933) (lf 16175177933))) (node (node (lf 1187983) (lf 95666571690012) (lf 8560136017098110894116) (lf 1187983)) (node (lf 31339772796967) (lf 918821190502694940) (lf 31339772796967) (lf 31339772796967)) (node (lf 12544308434414017740820) (lf 1035945568885194796) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 9224480056518695862450) (lf 124809334865934) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 50029725442067) (lf 5637505031) (lf 108864402407486) (lf 50029725442067)) (node (lf 12819325103) (lf 963883575726948380) (lf 12819325103) (lf 12819325103)) (node (lf 794703) (lf 1026922976333217846) (lf 794703) (lf 794703)) (node (lf 1139548160517701820) (lf 15571116136) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 1026913085091496068) (lf 102260219002885) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 5973286981) (lf 8412499010814847860766) (lf 5973286981) (lf 5973286981)) (node (lf 66527500738601) (lf 8855446063959214129210) (lf 66527500738601) (lf 66527500738601)) (node (lf 3424565) (lf 990893082621181966) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 548899) (lf 3309887) (lf 7010456383720266088468) (lf 548899)) (node (lf 7046766631) (lf 927853682350473292) (lf 7046766631) (lf 7046766631)) (node (lf 6107521035) (lf 7896044219945569435678) (lf 6107521035) (lf 6107521035)) (node (lf 9150666052579048063176) (lf 8855401037858544992332) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 11476770955) (lf 3441009) (lf 127553416003606) (lf 11476770955)) (node (lf 7010555477762724118670) (lf 123151745499141) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 101553901350691461298454544) (lf 95663551791148) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 1974385) (lf 1135024762163773526) (lf 1974385) (lf 1974385))) (node (node (lf 12013756563) (lf 131950321729564) (lf 108862791794726) (lf 12013756563)) (node (lf 16711622809) (lf 125351036813340) (lf 16711622809) (lf 16711622809)) (node (lf 9076770979996205891734) (lf 95663551856686) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 8121147447) (lf 16845553686) (lf 8121147447) (lf 8121147447))) (node (node (lf 1279055281468375052) (lf 927837189676056622) (lf 1279055281468375052) (lf 1279055281468375052)) (node (lf 13624713411) (lf 1117010363385823260) (lf 13624713411) (lf 13624713411)) (node (lf 1876195) (lf 1080981565829988406) (lf 1876195) (lf 1876195)) (node (lf 3244301) (lf 6936714439023520940044) (lf 3244301) (lf 3244301)))) (node (node (node (lf 7158066364012550996100) (lf 3440973) (lf 8560036929110215540756) (lf 7158066364012550996100)) (node (lf 15637881001) (lf 963883579015348302) (lf 15637881001) (lf 15637881001)) (node (lf 12249124497688531337228) (lf 9298077834343338311710) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 1958125) (lf 9150621000632472748108) (lf 1958125) (lf 1958125))) (node (node (lf 112159649513604) (lf 3539321) (lf 104463939911706) (lf 112159649513604)) (node (lf 16174686383) (lf 1035951068523839584) (lf 16174686383) (lf 16174686383)) (node (lf 132506252353737) (lf 1008908577555300396) (lf 132506252353737) (lf 132506252353737)) (node (lf 1085498367919390896) (lf 1080989262411497562) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 84023517546404981246148614) (lf 963857190736281630) (lf 108863462883376) (lf 84023517546404981246148614)) (node (lf 9224227824150620029098) (lf 6040240156) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 123709622509721) (lf 918829987535618094) (lf 123709622509721) (lf 123709622509721)) (node (lf 13872496543863466033208) (lf 855785090914435128) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 12819095703) (lf 1135002772535476270) (lf 12819095703) (lf 12819095703)) (node (lf 8412634141899923931268) (lf 1135032458745249820) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 9003074085041039229092) (lf 918836584605384762) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3326231) (lf 990906276626694156) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1368199) (lf 3277145) (lf 990896381558767636) (lf 1368199)) (node (lf 26941055131685) (lf 6040485893) (lf 26941055131685) (lf 26941055131685)) (node (lf 8117504253868195217548) (lf 1134993975838146590) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7584194661) (lf 8412724217184495861838) (lf 7584194661) (lf 7584194661))) (node (node (lf 7600770206283894702214) (lf 3539327) (lf 8560081973902582349860) (lf 7600770206283894702214)) (node (lf 3825623061) (lf 1117019160351539302) (lf 3825623061) (lf 3825623061)) (node (lf 6107586579) (lf 1008919572671741996) (lf 6107586579) (lf 6107586579)) (node (lf 2007267) (lf 9298240000213807661152) (lf 2007267) (lf 2007267))) (node (node (lf 1253527) (lf 3624239109) (lf 8560145037491505184828) (lf 1253527)) (node (lf 16980091067) (lf 1135009369000722460) (lf 16980091067) (lf 16980091067)) (node (lf 138553499295948) (lf 8412724199592309817390) (lf 138553499295948) (lf 138553499295948)) (node (lf 2056379) (lf 124809335324742) (lf 2056379) (lf 2056379))) (node (node (lf 11476967587) (lf 125353251864630) (lf 11476967587) (lf 11476967587)) (node (lf 127008023109831) (lf 1026907583170314270) (lf 127008023109831) (lf 127008023109831)) (node (lf 9076870068535266394278) (lf 8265105217603160948794) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3440941) (lf 990876589946519566) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1253509) (lf 3539301) (lf 6493992586751244533782) (lf 1253509)) (node (lf 34637904994343) (lf 138546787287045) (lf 34637904994343) (lf 34637904994343)) (node (lf 1071971074416656582) (lf 9150593953745941037086) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 1957999) (lf 138546787336276) (lf 1957999) (lf 1957999))) (node (node (lf 11879456909) (lf 102263641554972) (lf 990899681167441956) (lf 11879456909)) (node (lf 34638307680295) (lf 86867458637852) (lf 34638307680295) (lf 34638307680295)) (node (lf 48934106587159) (lf 125351037190188) (lf 48934106587159) (lf 48934106587159)) (node (lf 8121131093) (lf 1022418280415428628) (lf 8121131093) (lf 8121131093))) (node (node (lf 85231410240267290920763402) (lf 8926216236) (lf 14765506622) (lf 85231410240267290920763402)) (node (lf 105015844126878) (lf 1080977167783411740) (lf 105015844126878) (lf 105015844126878)) (node (lf 745503) (lf 112155823800374) (lf 745503) (lf 745503)) (node (lf 210014640652350) (lf 990869992742436876) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 1368103) (lf 102260621656069) (lf 1368103) (lf 1368103)) (node (lf 7047159881) (lf 9297942726354516951070) (lf 7047159881) (lf 7047159881)) (node (lf 132506789404901) (lf 9298239979323086733370) (lf 132506789404901) (lf 132506789404901)) (node (lf 3408183) (lf 103363622961166) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 1335429) (lf 3195205) (lf 6125057704176870785044) (lf 1335429)) (node (lf 3825606697) (lf 112159112249420) (lf 3825606697) (lf 3825606697)) (node (lf 13758980235) (lf 8486340030305348829214) (lf 13758980235) (lf 13758980235)) (node (lf 9150666052579047833768) (lf 1080976068271882316) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 13624270987) (lf 3359091) (lf 90170288537626) (lf 13624270987)) (node (lf 8781505959783715618958) (lf 125353251864666) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 132505178595533) (lf 112155286749228) (lf 132505178595533) (lf 132505178595533)) (node (lf 13577312605488510992464) (lf 9150593984532266614870) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 5704425491) (lf 783713199668314117) (lf 6936804530807277813808) (lf 5704425491)) (node (lf 34638710399003) (lf 138546786959388) (lf 34638710399003) (lf 34638710399003)) (node (lf 53332287348821) (lf 1080959575597170734) (lf 53332287348821) (lf 53332287348821)) (node (lf 7986798679) (lf 1022420480512458788) (lf 7986798679) (lf 7986798679))) (node (node (lf 2080595991) (lf 963865986829303854) (lf 2080595991) (lf 2080595991)) (node (lf 8338874188302428700867) (lf 126450683035676) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1876069) (lf 126450683035702) (lf 1876069) (lf 1876069)) (node (lf 3260687) (lf 6789194529629104635916) (lf 3260687) (lf 3260687)))) (node (node (node (lf 303109) (lf 3211601) (lf 990888684977258516) (lf 303109)) (node (lf 3020251171) (lf 1008919572671741957) (lf 3020251171) (lf 3020251171)) (node (lf 121509793849541) (lf 8265069173412979130398) (lf 121509793849541) (lf 121509793849541)) (node (lf 1941675) (lf 1080977167783460942) (lf 1941675) (lf 1941675))) (node (node (lf 81605370651179753903570950) (lf 3391869) (lf 118757591285786) (lf 81605370651179753903570950)) (node (lf 1080961229026295952) (lf 1135030259721961477) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 8855378520966094717072) (lf 1135009369000722476) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 958563) (lf 1135033558256894042) (lf 958563) (lf 958563))) (node (node (lf 118208171532435) (lf 1008893186875850782) (lf 127555160834096) (lf 118208171532435)) (node (lf 9224227823600260169882) (lf 131948911968284) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 136904298930329) (lf 8265069182209072152622) (lf 136904298930329) (lf 136904298930329)) (node (lf 136905775325369) (lf 16845832248) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 855771350710796430) (lf 113258623778870) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1630279) (lf 1117024657037197340) (lf 1630279) (lf 1630279)) (node (lf 1892455) (lf 9150503897146556252218) (lf 1892455) (lf 1892455)) (node (lf 3277083) (lf 14765096972) (lf 3277083) (lf 3277083)))) (node (node (node (lf 204817) (lf 3440987) (lf 8560172037099036901396) (lf 204817)) (node (lf 26941055082509) (lf 123154228576340) (lf 26941055082509) (lf 26941055082509)) (node (lf 8707854109071898083468) (lf 8855401012569777553438) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 8389501029) (lf 117653784674388) (lf 8389501029) (lf 8389501029))) (node (node (lf 1187857) (lf 136348368306183) (lf 7231952429390097743908) (lf 1187857)) (node (lf 4094107669) (lf 1135039055815114757) (lf 4094107669) (lf 4094107669)) (node (lf 48933972369477) (lf 123151745450028) (lf 48933972369477) (lf 48933972369477)) (node (lf 2023651) (lf 15234859020) (lf 2023651) (lf 2023651))) (node (node (lf 12416393365) (lf 102263507337260) (lf 108864268189756) (lf 12416393365)) (node (lf 4228341815) (lf 112156226453532) (lf 4228341815) (lf 4228341815)) (node (lf 16913244364) (lf 8855473078959908634670) (lf 16913244364) (lf 16913244364)) (node (lf 208915598835772) (lf 15235416144) (lf 208915598835772) (lf 208915598835772))) (node (node (lf 8338730055520019054755) (lf 131950321729590) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8486466157489772093574) (lf 783713200205316126) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 62129454243941) (lf 1008908577555562554) (lf 62129454243941) (lf 62129454243941)) (node (lf 3359023) (lf 6936723447322287325198) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1384593) (lf 3457383) (lf 96767089967126) (lf 1384593)) (node (lf 91277957943850287122169894) (lf 117653784674311) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1071971074416623758) (lf 9150611968144450551838) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 909415) (lf 1117015860944044116) (lf 909415) (lf 909415))) (node (node (lf 14027202705) (lf 8926167068) (lf 6936768496512700645414) (lf 14027202705)) (node (lf 93696104703966975552176150) (lf 1080950779503951900) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 5839151175) (lf 138546787336236) (lf 5839151175) (lf 5839151175)) (node (lf 1024117) (lf 120956211978260) (lf 1024117) (lf 1024117))) (node (node (lf 837756402512576650) (lf 125353251864620) (lf 14765555780) (lf 837756402512576650)) (node (lf 12819308721) (lf 6040485916) (lf 12819308721) (lf 12819308721)) (node (lf 1843297) (lf 1035940071326974006) (lf 1843297) (lf 1843297)) (node (lf 3293443) (lf 6493920523659648335884) (lf 3293443) (lf 3293443))) (node (node (lf 96218610196643) (lf 1008908580172857402) (lf 96218610196643) (lf 96218610196643)) (node (lf 15638012103) (lf 86867056181278) (lf 15638012103) (lf 15638012103)) (node (lf 136905372803303) (lf 963882476215369804) (lf 136905372803303) (lf 136905372803303)) (node (lf 3211577) (lf 990900779202691086) (lf 3211577) (lf 3211577))))) (node (node (node (node (lf 1335431) (lf 3162439) (lf 7969732111551181389844) (lf 1335431)) (node (lf 11879653543) (lf 1035940073407561804) (lf 11879653543) (lf 11879653543)) (node (lf 44535388921869) (lf 7600977379558972555294) (lf 44535388921869) (lf 44535388921869)) (node (lf 893003) (lf 8486511192379956658252) (lf 893003) (lf 893003))) (node (node (lf 1155085) (lf 3506547) (lf 96767358402586) (lf 1155085)) (node (lf 62125695688749) (lf 126452897726554) (lf 62125695688749) (lf 62125695688749)) (node (lf 132506252353743) (lf 123151745204268) (lf 132506252353743) (lf 132506252353743)) (node (lf 132507192074417) (lf 8855473100950141190230) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 83572884127876) (lf 86870478733342) (lf 101166881374256) (lf 83572884127876)) (node (lf 11584834534455803985946) (lf 95663551791132) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 66526963769429) (lf 837765193840148526) (lf 66526963769429) (lf 66526963769429)) (node (lf 16712130775) (lf 1130512369261789222) (lf 16712130775) (lf 16712130775))) (node (node (lf 34636696838159) (lf 1008901982968873006) (lf 34636696838159) (lf 34636696838159)) (node (lf 55531042086981) (lf 1026943867054456860) (lf 55531042086981) (lf 55531042086981)) (node (lf 107598382910851810972958756) (lf 1035951066443415606) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 3195157) (lf 7231952416195958210572) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1351813) (lf 3375445) (lf 7231952420594004721684) (lf 1351813)) (node (lf 3959775267) (lf 1026933973664432206) (lf 3959775267) (lf 3959775267)) (node (lf 130306155323589) (lf 9298086841542593069086) (lf 130306155323589) (lf 130306155323589)) (node (lf 1958059) (lf 8412679181188222074958) (lf 1958059) (lf 1958059))) (node (node (lf 96217938927759) (lf 3506557) (lf 7010510435711887654948) (lf 96217938927759)) (node (lf 417827) (lf 1035953267547095140) (lf 417827) (lf 417827)) (node (lf 1728595) (lf 1008918473160097836) (lf 1728595) (lf 1728595)) (node (lf 974931) (lf 8486529217773582450784) (lf 974931) (lf 974931))) (node (node (lf 963857191877664902) (lf 1035914782559158277) (lf 103366441533496) (lf 963857191877664902)) (node (lf 8389107771) (lf 927843783054671900) (lf 8389107771) (lf 8389107771)) (node (lf 1117012018962432152) (lf 1080959575597416494) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 136904835801273) (lf 16845865020) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 15100797073) (lf 117656670355510) (lf 15100797073) (lf 15100797073)) (node (lf 98531217821735768159698950) (lf 86865042833438) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 108203214782563297027211302) (lf 8412643141396086767674) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3522845) (lf 990873291411587086) (lf 3522845) (lf 3522845)))) (node (node (node (lf 598057) (lf 3318163) (lf 114359142055956) (lf 598057)) (node (lf 90671650296583557193433100) (lf 125351037140999) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 5436465167) (lf 1026907583170691102) (lf 5436465167) (lf 5436465167)) (node (lf 8389500973) (lf 1080981565829988436) (lf 8389500973) (lf 8389500973))) (node (node (lf 3288473613) (lf 2953019397) (lf 7010609514903689986084) (lf 3288473613)) (node (lf 11363716799950966112276) (lf 86864371630108) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 64327403610133) (lf 136347495596076) (lf 64327403610133) (lf 64327403610133)) (node (lf 2056403) (lf 1022413881966198798) (lf 2056403) (lf 2056403))) (node (node (lf 14564139161) (lf 112159246352428) (lf 127555966140476) (lf 14564139161)) (node (lf 4228309039) (lf 1080976068271767580) (lf 4228309039) (lf 4228309039)) (node (lf 794715) (lf 927843783054671926) (lf 794715) (lf 794715)) (node (lf 139104127525053) (lf 16846094424) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 6778331173) (lf 138547391594550) (lf 6778331173) (lf 6778331173)) (node (lf 5436416071) (lf 783713202218582046) (lf 5436416071) (lf 5436416071)) (node (lf 66528037642341) (lf 1116994970223067194) (lf 66528037642341) (lf 66528037642341)) (node (lf 3260721) (lf 7010555459613533536270) (lf 3260721) (lf 3260721)))) (node (node (node (lf 1646761) (lf 3391851) (lf 103364159832086) (lf 1646761)) (node (lf 97318524510351) (lf 1008923973335646294) (lf 97318524510351) (lf 97318524510351)) (node (lf 62127843434573) (lf 9150666011339979096094) (lf 62127843434573) (lf 62127843434573)) (node (lf 909359) (lf 1117018059967332436) (lf 909359) (lf 909359))) (node (node (lf 1812127763) (lf 9060433948) (lf 7010591501604692099110) (lf 1812127763)) (node (lf 3825655833) (lf 3624239132) (lf 3825655833) (lf 3825655833)) (node (lf 135804250415303) (lf 1117015860944044076) (lf 135804250415303) (lf 135804250415303)) (node (lf 16980582645) (lf 16845537300) (lf 16980582645) (lf 16980582645))) (node (node (lf 102264984453258) (lf 131950321729580) (lf 118760544075846) (lf 102264984453258)) (node (lf 1548473) (lf 131948912214044) (lf 1548473) (lf 1548473)) (node (lf 15101305049) (lf 1008919572671742006) (lf 15101305049) (lf 15101305049)) (node (lf 3514795) (lf 8559955859918876213260) (lf 3514795) (lf 3514795))) (node (node (lf 8486285992611741450374) (lf 1035930177802911802) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 14564335817) (lf 1026907583170396190) (lf 14564335817) (lf 14564335817)) (node (lf 136904835915945) (lf 1035940071327039564) (lf 136904835915945) (lf 136904835915945)) (node (lf 3359035) (lf 118756785979406) (lf 3359035) (lf 3359035)))))) (node (node (node (node (node (lf 286731) (lf 3522875) (lf 6051225691885624573972) (lf 286731)) (node (lf 2751782949) (lf 1116994971095728186) (lf 2751782949) (lf 2751782949)) (node (lf 6107537483) (lf 7527109338470707314718) (lf 6107537483) (lf 6107537483)) (node (lf 136904835899561) (lf 8265105227498765598796) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 5033385995) (lf 3285391) (lf 114359276273686) (lf 5033385995)) (node (lf 105015105904783) (lf 1117010363385823239) (lf 105015105904783) (lf 105015105904783)) (node (lf 62127843418129) (lf 918829986595848236) (lf 62127843418129) (lf 62127843418129)) (node (lf 16040911055) (lf 1026938369496268886) (lf 16040911055) (lf 16040911055))) (node (node (lf 10403111059) (lf 126450682527749) (lf 103365233573926) (lf 10403111059)) (node (lf 8120639513) (lf 117653515894812) (lf 8120639513) (lf 8120639513)) (node (lf 1108004270019068102) (lf 918829986595913774) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 991351) (lf 1130512368188047382) (lf 991351) (lf 991351))) (node (node (lf 1279055281468424212) (lf 95666571755566) (lf 14765719640) (lf 1279055281468424212)) (node (lf 4765294659) (lf 1026938369496236060) (lf 4765294659) (lf 4765294659)) (node (lf 843875) (lf 1008923970718318646) (lf 843875) (lf 843875)) (node (lf 3293449) (lf 990876589812301836) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1335443) (lf 3244363) (lf 7010510426915794632724) (lf 1335443)) (node (lf 15637749925) (lf 1135019265209892940) (lf 15637749925) (lf 15637749925)) (node (lf 12248998395249496195084) (lf 8412634118803669221406) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 811051) (lf 8855464088253328293964) (lf 811051) (lf 811051))) (node (node (lf 81000834017446539126980612) (lf 3424633) (lf 990895282449776666) (lf 81000834017446539126980612)) (node (lf 11879702697) (lf 138546787336197) (lf 11879702697) (lf 11879702697)) (node (lf 132506252353741) (lf 102260219002924) (lf 132506252353741) (lf 132506252353741)) (node (lf 1085498367919587536) (lf 1117015860944044122) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 47832447049751) (lf 86867055984647) (lf 990896383437815856) (lf 47832447049751)) (node (lf 103916399583387) (lf 113254932594716) (lf 103916399583387) (lf 103916399583387)) (node (lf 103972048137830297584074776) (lf 9150422825756193669166) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 66527500640313) (lf 15235153968) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 10671579279) (lf 1116988374025961518) (lf 10671579279) (lf 10671579279)) (node (lf 125907840311491) (lf 1035953265466703900) (lf 125907840311491) (lf 125907840311491)) (node (lf 130307497435301) (lf 7600977394952135344186) (lf 130307497435301) (lf 130307497435301)) (node (lf 3227927) (lf 103363488743436) (lf 3227927) (lf 3227927)))) (node (node (node (lf 581639) (lf 3178841) (lf 103364025614356) (lf 581639)) (node (lf 12550758563) (lf 117653516222469) (lf 12550758563) (lf 12550758563)) (node (lf 130305886822541) (lf 1035914782559600670) (lf 130305886822541) (lf 130305886822541)) (node (lf 1663147) (lf 1035941170838716494) (lf 1663147) (lf 1663147))) (node (node (lf 113811198697611) (lf 3441023) (lf 6789194542823244169252) (lf 113811198697611)) (node (lf 12550824083) (lf 1135032459349426276) (lf 12550824083) (lf 12550824083)) (node (lf 6107619411) (lf 113255335444524) (lf 6107619411) (lf 6107619411)) (node (lf 13651122103079349665842) (lf 9150621011627589025888) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 5972893717) (lf 1116979577059786759) (lf 14765457464) (lf 5972893717)) (node (lf 8389107757) (lf 1026922976333217820) (lf 8389107757) (lf 8389107757)) (node (lf 6107521051) (lf 1008901980485795886) (lf 6107521051) (lf 6107521051)) (node (lf 1121531562716496056) (lf 15235317828) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 2617548835) (lf 123154228576310) (lf 2617548835) (lf 2617548835)) (node (lf 127008023060679) (lf 963857187447603230) (lf 127008023060679) (lf 127008023060679)) (node (lf 131407143297191) (lf 1026922976333430842) (lf 131407143297191) (lf 131407143297191)) (node (lf 3309863) (lf 6125012664882062114830) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1384583) (lf 3424613) (lf 6051225692985136201750) (lf 1384583)) (node (lf 1433647) (lf 136347495596037) (lf 1433647) (lf 1433647)) (node (lf 131405666967751) (lf 8412724190796216795166) (lf 131405666967751) (lf 131405666967751)) (node (lf 16980484325) (lf 126450683035732) (lf 16980484325) (lf 16980484325))) (node (node (lf 11879456911) (lf 8925921308) (lf 103365099356196) (lf 11879456911)) (node (lf 34638441930791) (lf 927828389891653660) (lf 34638441930791) (lf 34638441930791)) (node (lf 12544308436063486509076) (lf 1080981565829988396) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 2007157) (lf 15234875406) (lf 2007157) (lf 2007157))) (node (node (lf 50029725442059) (lf 9060384812) (lf 990906279982137406) (lf 50029725442059)) (node (lf 12819325087) (lf 113255738097692) (lf 12819325087) (lf 12819325087)) (node (lf 794655) (lf 1116994970222805046) (lf 794655) (lf 794655)) (node (lf 9335178535360133824700) (lf 16846225512) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 1026913085091496068) (lf 102263507550266) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 7047028805) (lf 8486285987109820284958) (lf 7047028805) (lf 7047028805)) (node (lf 66528037642281) (lf 9150593969139103825978) (lf 66528037642281) (lf 66528037642281)) (node (lf 3473717) (lf 101164599672846) (lf 3473717) (lf 3473717))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3350935) (lf 990876590349172756) (lf 77978150488493595035746308)) (node (lf 3288670245) (lf 112155823800325) (lf 3288670245) (lf 3288670245)) (node (lf 99739700883462732043010058) (lf 837756398149779486) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 9150666052579048063144) (lf 1008918473160212556) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 13624254603) (lf 3457393) (lf 6936714446720102334490) (lf 13624254603)) (node (lf 8781505959783715651750) (lf 123154228576346) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 101553901350691461164236816) (lf 1008901980485435436) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 62129856913457) (lf 8412724221582542372950) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 14161240211) (lf 136348368306204) (lf 114360350015526) (lf 14161240211)) (node (lf 136351858360472) (lf 126450682658844) (lf 136351858360472) (lf 136351858360472)) (node (lf 1108004270018969750) (lf 1008901980485500974) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 974951) (lf 846761398985261082) (lf 974951) (lf 974951))) (node (node (lf 1302559) (lf 927837189810274350) (lf 1302559) (lf 1302559)) (node (lf 14161584323) (lf 1135024762163740700) (lf 14161584323) (lf 14161584323)) (node (lf 1892579) (lf 1117010363385823286) (lf 1892579) (lf 1892579)) (node (lf 3162383) (lf 990882087370522636) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1089541) (lf 3457357) (lf 91269397528596) (lf 1089541)) (node (lf 8560118009301034123428) (lf 113255738097669) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 114912724082885) (lf 927828390294700062) (lf 114912724082885) (lf 114912724082885)) (node (lf 1941731) (lf 963883575726997582) (lf 1941731) (lf 1941731))) (node (node (lf 112159850864772) (lf 3187075) (lf 990906277566218266) (lf 112159850864772)) (node (lf 132503030849681) (lf 1117015861816655968) (lf 132503030849681) (lf 132503030849681)) (node (lf 132506252353681) (lf 1026922976333217836) (lf 132506252353681) (lf 132506252353681)) (node (lf 1085498367650955440) (lf 1117018059967332442) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 84023517546408279848181766) (lf 86867458637829) (lf 114361021104176) (lf 84023517546408279848181766)) (node (lf 9224227824150620029082) (lf 123151745204252) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 136903762043081) (lf 8412634127599762243630) (lf 136903762043081) (lf 136903762043081)) (node (lf 113643491687329514818043960) (lf 882806688678707256) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 12819095695) (lf 102258474139653) (lf 12819095695) (lf 12819095695)) (node (lf 1026930679425286276) (lf 1080990361923141660) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 8707908163813707907236) (lf 8265060181606887161914) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3162395) (lf 114358605185036) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1630343) (lf 3342681) (lf 104463537258516) (lf 1630343)) (node (lf 26941055131661) (lf 8926216276) (lf 26941055131661) (lf 26941055131661)) (node (lf 8707800064226900869260) (lf 963857187716382750) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 8389533805) (lf 8855446074954330406990) (lf 8389533805) (lf 8389533805))) (node (node (lf 7600842263877932630150) (lf 8925708295) (lf 96768029491236) (lf 7600842263877932630150)) (node (lf 4094058517) (lf 1135033558256893957) (lf 4094058517) (lf 4094058517)) (node (lf 14430134467) (lf 1135020364117164076) (lf 14430134467) (lf 14430134467)) (node (lf 2007251) (lf 9298276029010826690656) (lf 2007251) (lf 2007251))) (node (node (lf 12416393367) (lf 8925921324) (lf 104466221613116) (lf 12416393367)) (node (lf 16912982202) (lf 927853678659469340) (lf 16912982202) (lf 16912982202)) (node (lf 15034196172) (lf 8855446057362144362542) (lf 15034196172) (lf 15034196172)) (node (lf 2072701) (lf 15235334214) (lf 2072701) (lf 2072701))) (node (node (lf 12013838499) (lf 125353386082358) (lf 12013838499) (lf 12013838499)) (node (lf 7896134315035445444742) (lf 1080950779504066590) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 9076843046387410583718) (lf 8412679170193105797178) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3457325) (lf 84671925010446) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1384581) (lf 3359079) (lf 6936714444521079078934) (lf 1384581)) (node (lf 26941189316623) (lf 138547391594580) (lf 26941189316623) (lf 26941189316623)) (node (lf 936862535504150670) (lf 9298167906335885885470) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 7584211047) (lf 1026943867054456916) (lf 7584211047) (lf 7584211047))) (node (node (lf 14026940557) (lf 112155286536197) (lf 107763145932836) (lf 14026940557)) (node (lf 34638307581975) (lf 1008893184392282140) (lf 34638307581975) (lf 34638307581975)) (node (lf 5973401671) (lf 126450683035692) (lf 5973401671) (lf 5973401671)) (node (lf 991349) (lf 1022420479438716948) (lf 991349) (lf 991349))) (node (node (lf 85232590831888008332066826) (lf 9060433964) (lf 127556100358206) (lf 85232590831888008332066826)) (node (lf 12819341497) (lf 1117005965339246620) (lf 12819341497) (lf 12819341497)) (node (lf 712783) (lf 112156226453558) (lf 712783) (lf 712783)) (node (lf 3162371) (lf 78074720927756) (lf 3162371) (lf 3162371))) (node (node (lf 56628540203047) (lf 102263507599418) (lf 56628540203047) (lf 56628540203047)) (node (lf 13490512069) (lf 837756396002263070) (lf 13490512069) (lf 13490512069)) (node (lf 136904835916005) (lf 927853679062138956) (lf 136904835916005) (lf 136904835916005)) (node (lf 3424567) (lf 990896381156114446) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1597573) (lf 3227973) (lf 6936714443421567451156) (lf 1597573)) (node (lf 7046832169) (lf 1008918475643289676) (lf 7046832169) (lf 7046832169)) (node (lf 13893198019) (lf 8855274911780210950174) (lf 13893198019) (lf 13893198019)) (node (lf 9150666052578913616040) (lf 1117004865827717196) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 11476885643) (lf 3391859) (lf 7010510430214329516058) (lf 11476885643)) (node (lf 8781505959233624260750) (lf 125353386082394) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 114912858316945) (lf 5637586988) (lf 114912858316945) (lf 114912858316945)) (node (lf 13577312605488510992432) (lf 9298167937122211463254) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 1946361877) (lf 783713205506916382) (lf 7231952435987167510576) (lf 1946361877)) (node (lf 34638576115739) (lf 95661135872028) (lf 34638576115739) (lf 34638576115739)) (node (lf 66526426882133) (lf 1116988373153005614) (lf 66526426882133) (lf 66526426882133)) (node (lf 7986798647) (lf 1130511269615927332) (lf 7986798647) (lf 7986798647))) (node (node (lf 34636696870927) (lf 95663551791109) (lf 34636696870927) (lf 34636696870927)) (node (lf 1613893) (lf 131948912263196) (lf 1613893) (lf 1613893)) (node (lf 57731139018789) (lf 131948912263222) (lf 57731139018789) (lf 57731139018789)) (node (lf 3293455) (lf 990888684440387596) (lf 3293455) (lf 3293455)))) (node (node (node (lf 565253) (lf 3244369) (lf 96766955749396) (lf 565253)) (node (lf 3959791659) (lf 1008919575154917454) (lf 3959791659) (lf 3959791659)) (node (lf 112713566560397) (lf 8412643126002923978782) (lf 112713566560397) (lf 112713566560397)) (node (lf 1958115) (lf 1135020364117213262) (lf 1958115) (lf 1958115))) (node (node (lf 81605370723237347941498886) (lf 3416479) (lf 14765211674) (lf 81605370723237347941498886)) (node (lf 1466419) (lf 1135030260326170720) (lf 1466419) (lf 1466419)) (node (lf 8855446076609906966672) (lf 112155823800364) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 958547) (lf 1117024657037197402) (lf 958547) (lf 958547))) (node (node (lf 711652314142883974) (lf 1008893184392282119) (lf 7010609525898806263864) (lf 711652314142883974)) (node (lf 1548349) (lf 136347495350300) (lf 1548349) (lf 1548349)) (node (lf 1117015867454570696) (lf 95663552102446) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 136905641238745) (lf 1022435875286089788) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 1302681) (lf 113258757996598) (lf 1302681) (lf 1302681)) (node (lf 56630687948871) (lf 1135039055815114780) (lf 56630687948871) (lf 56630687948871)) (node (lf 57731273252903) (lf 927843783457488954) (lf 57731273252903) (lf 57731273252903)) (node (lf 3375389) (lf 127552744914956) (lf 3375389) (lf 3375389)))) (node (node (node (lf 335889) (lf 3473755) (lf 107762072190996) (lf 335889)) (node (lf 33538393350157) (lf 123151745449991) (lf 33538393350157) (lf 33538393350157)) (node (lf 1695823) (lf 9150548917749667250206) (lf 1695823) (lf 1695823)) (node (lf 7315693645) (lf 1008923970718318676) (lf 7315693645) (lf 7315693645))) (node (node (lf 1140973581) (lf 138547525812229) (lf 7969822192339821985828) (lf 1140973581)) (node (lf 3825508373) (lf 1135039056419192944) (lf 3825508373) (lf 3825508373)) (node (lf 48933972369429) (lf 125351037141036) (lf 48933972369429) (lf 48933972369429)) (node (lf 2023635) (lf 16845471756) (lf 2023635) (lf 2023635))) (node (node (lf 14563877013) (lf 112155286667269) (lf 114361826410556) (lf 14563877013)) (node (lf 4228341807) (lf 1008918473160097820) (lf 4228341807) (lf 4228341807)) (node (lf 138553499295948) (lf 9298194936729743179822) (lf 138553499295948) (lf 138553499295948)) (node (lf 208915598770236) (lf 16846028880) (lf 208915598770236) (lf 208915598770236))) (node (node (lf 1351717) (lf 136348368306230) (lf 1351717) (lf 1351717)) (node (lf 8486466157489704943750) (lf 6862972508620426952734) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 66527500755045) (lf 1026922976333479994) (lf 66527500755045) (lf 66527500755045)) (node (lf 3408175) (lf 990883187016384526) (lf 3408175) (lf 3408175)))) (node (node (node (lf 1646737) (lf 3539303) (lf 101165136543766) (lf 1646737)) (node (lf 91277957943850287122169870) (lf 117656804606038) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1071970524325265550) (lf 9298185920734395400222) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 7449927759) (lf 1135030259721961556) (lf 7449927759) (lf 7449927759))) (node (node (lf 1204243) (lf 117656804573212) (lf 7010555472807673069606) (lf 1204243)) (node (lf 93696104730988573316399126) (lf 1116979577059786780) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 5839052823) (lf 1026943867054456876) (lf 5839052823) (lf 5839052823)) (node (lf 7852564565) (lf 124809334915092) (lf 7852564565) (lf 7852564565))) (node (node (lf 86871821664394) (lf 126450682658821) (lf 127556503011396) (lf 86871821664394)) (node (lf 1564857) (lf 123151745450012) (lf 1564857) (lf 1564857)) (node (lf 6510288977) (lf 1080976068271767606) (lf 6510288977) (lf 6510288977)) (node (lf 3416479) (lf 6789068428839538032652) (lf 3416479) (lf 3416479))) (node (node (lf 127005338443943) (lf 1026922976333217797) (lf 127005338443943) (lf 127005338443943)) (node (lf 14027399365) (lf 963857187447685150) (lf 14027399365) (lf 14027399365)) (node (lf 132506789404873) (lf 112156226519116) (lf 132506789404873) (lf 132506789404873)) (node (lf 3227961) (lf 108861181181966) (lf 3227961) (lf 3227961))))) (node (node (node (node (lf 1597575) (lf 3211591) (lf 990882087907393556) (lf 1597575)) (node (lf 12416524455) (lf 1080976068271767557) (lf 12416524455) (lf 12416524455)) (node (lf 42336231399437) (lf 918821191039942686) (lf 42336231399437) (lf 42336231399437)) (node (lf 892971) (lf 8855446073854818779212) (lf 892971) (lf 892971))) (node (node (lf 24740957921293) (lf 3539315) (lf 6936804518712649908250) (lf 24740957921293)) (node (lf 62125695672361) (lf 131948912263173) (lf 62125695672361) (lf 62125695672361)) (node (lf 123709085573265) (lf 126450682740780) (lf 123709085573265) (lf 123709085573265)) (node (lf 132507191877809) (lf 9298239994716249522262) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 83572884127876) (lf 927828389891653637) (lf 7010609521500759752752) (lf 83572884127876)) (node (lf 11584825526706189451290) (lf 1008901980485435420) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 66526426865737) (lf 837765194242801710) (lf 66526426865737) (lf 66526426865737)) (node (lf 16577781975) (lf 15235072038) (lf 16577781975) (lf 16577781975))) (node (node (lf 2080563215) (lf 1008901983103090734) (lf 2080563215) (lf 2080563215)) (node (lf 97926090784102505085681668) (lf 1035951066443415580) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 107598678076771388835266596) (lf 1080987063388209206) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3227925) (lf 990893082486964236) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1613957) (lf 3424597) (lf 990893083023835156) (lf 1613957)) (node (lf 3959775243) (lf 1080977169192976462) (lf 3959775243) (lf 3959775243)) (node (lf 114912724033677) (lf 963857187447930910) (lf 114912724033677) (lf 114912724033677)) (node (lf 1859787) (lf 8486466157483194499150) (lf 1859787) (lf 1859787))) (node (node (lf 113810124972175) (lf 3539325) (lf 7231871364596804927524) (lf 113810124972175)) (node (lf 417811) (lf 1080989263820882020) (lf 417811) (lf 417811)) (node (lf 5839167571) (lf 1026932871938015276) (lf 5839167571) (lf 5839167571)) (node (lf 974899) (lf 8855464099248444571744) (lf 974899) (lf 974899))) (node (node (lf 1677910037) (lf 1035914784640122910) (lf 104465953177656) (lf 1677910037)) (node (lf 33539064438813) (lf 102260219002908) (lf 33539064438813) (lf 33539064438813)) (node (lf 9150593986187843141784) (lf 1135002771931168814) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 1121531563521933528) (lf 882809987213590590) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 1843359) (lf 6040240133) (lf 1843359) (lf 1843359)) (node (lf 118210990497987) (lf 837756396002181150) (lf 118210990497987) (lf 118210990497987)) (node (lf 131407277777095) (lf 8855364999165921312826) (lf 131407277777095) (lf 131407277777095)) (node (lf 3309861) (lf 81373390077966) (lf 3309861) (lf 3309861)))) (node (node (node (lf 79791760605869320014184452) (lf 3490145) (lf 990910675210141716) (lf 79791760605869320014184452)) (node (lf 90673421238059478307651620) (lf 126450682986501) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 43435743043599) (lf 1035914782559649822) (lf 43435743043599) (lf 43435743043599)) (node (lf 7315497005) (lf 1117010363385823316) (lf 7315497005) (lf 7315497005))) (node (node (lf 5435957261) (lf 8925839388) (lf 7231970443788607258660) (lf 5435957261)) (node (lf 11363716797751540088852) (lf 783713199668314140) (lf 11363716797751540088852) (lf 11363716797751540088852)) (node (lf 12544308436063486623812) (lf 138546787287084) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 1859795) (lf 1022420479036063758) (lf 1859795) (lf 1859795))) (node (node (lf 1269787) (lf 113258623778860) (lf 7969876249829001691198) (lf 1269787)) (node (lf 4228309023) (lf 1117004865827602460) (lf 4228309023) (lf 4228309023)) (node (lf 6510305311) (lf 102260219002934) (lf 6510305311) (lf 6510305311)) (node (lf 1139548161054703836) (lf 1802339) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 6778363941) (lf 918836583665713157) (lf 6778363941) (lf 6778363941)) (node (lf 5973286983) (lf 7895990176750040891422) (lf 5973286983) (lf 5973286983)) (node (lf 62129454227529) (lf 1135009369000984634) (lf 62129454227529) (lf 62129454227529)) (node (lf 3309873) (lf 7674638246268285353998) (lf 3309873) (lf 3309873)))) (node (node (node (lf 7379454317793767374980) (lf 3441003) (lf 990896381692985366) (lf 7379454317793767374980)) (node (lf 97318524477583) (lf 1035945570965700694) (lf 97318524477583) (lf 97318524477583)) (node (lf 62128917192783) (lf 9298239963929923944478) (lf 62128917192783) (lf 62128917192783)) (node (lf 7449731119) (lf 1135032458745249876) (lf 7449731119) (lf 7449731119))) (node (node (lf 10134659219) (lf 123151744991237) (lf 990893084231794726) (lf 10134659219)) (node (lf 8120639543) (lf 102258474057756) (lf 8120639543) (lf 8120639543)) (node (lf 119311441649815) (lf 1135030259721961516) (lf 119311441649815) (lf 119311441649815)) (node (lf 16712114405) (lf 1130494776001740822) (lf 16712114405) (lf 16712114405))) (node (node (lf 15944730714125) (lf 136347495268357) (lf 14765572166) (lf 15944730714125)) (node (lf 1548465) (lf 136347495596060) (lf 1548465) (lf 1548465)) (node (lf 15101305041) (lf 6040485942) (lf 15101305041) (lf 15101305041)) (node (lf 3383707) (lf 81373255860236) (lf 3383707) (lf 3383707))) (node (node (lf 1035920284480454790) (lf 1035930177937129530) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 15638077641) (lf 1035914782559354910) (lf 15638077641) (lf 15638077641)) (node (lf 136905372803301) (lf 1080976068271833164) (lf 136905372803301) (lf 136905372803301)) (node (lf 3391803) (lf 14765113358) (lf 3391803) (lf 3391803)))))) (node (node (node (node (node (lf 548875) (lf 3211583) (lf 6789095454835348815892) (lf 548875)) (node (lf 3288670247) (lf 1116994970222804999) (lf 3288670247) (lf 3288670247)) (node (lf 6107553867) (lf 7600896314765679738910) (lf 6107553867) (lf 6107553867)) (node (lf 136905372803273) (lf 8412679180088710447180) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 9597722763) (lf 3375473) (lf 118757322850326) (lf 9597722763)) (node (lf 105015105872015) (lf 1135024762163740677) (lf 105015105872015) (lf 105015105872015)) (node (lf 62128917192777) (lf 95663149137964) (lf 62128917192777) (lf 62128917192777)) (node (lf 16040911023) (lf 1080981565830021206) (lf 16040911023) (lf 16040911023))) (node (node (lf 12013723795) (lf 126452897726492) (lf 990896382766727206) (lf 12013723795)) (node (lf 11511308765289750265880) (lf 6040158236) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 972895731106496662) (lf 95663149203502) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 8121147495) (lf 1022435872735952918) (lf 8121147495) (lf 8121147495))) (node (node (lf 1279055281468424204) (lf 837765197128482862) (lf 127557845188696) (lf 1279055281468424204)) (node (lf 5570601027) (lf 1035945568885194780) (lf 5570601027) (lf 5570601027)) (node (lf 811075) (lf 1026938369496236086) (lf 811075) (lf 811075)) (node (lf 3326217) (lf 8559982881516640485388) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1597587) (lf 3293515) (lf 7231871355800711905300) (lf 1597587)) (node (lf 12416589993) (lf 113255335444485) (lf 12416589993) (lf 12416589993)) (node (lf 12249124497688531386380) (lf 8855355976573503766558) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 614443) (lf 9150611993433217990732) (lf 614443) (lf 614443))) (node (node (lf 79174300680324) (lf 3449251) (lf 103364428267546) (lf 79174300680324)) (node (lf 132503030849705) (lf 138547391594586) (lf 132503030849705) (lf 132503030849705)) (node (lf 123709085556881) (lf 963872580610506796) (lf 123709085556881) (lf 123709085556881)) (node (lf 1085498367919587504) (lf 1135030259721961562) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 84022336846697872777953286) (lf 963857187447488517) (lf 104465416306736) (lf 84022336846697872777953286)) (node (lf 105015911276699) (lf 5637586972) (lf 105015911276699) (lf 105015911276699)) (node (lf 123709622509769) (lf 9297996778346138517550) (lf 123709622509769) (lf 123709622509769)) (node (lf 13872496543863466164312) (lf 16845766704) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 12819095707) (lf 1116988373152940039) (lf 12819095707) (lf 12819095707)) (node (lf 125907840344261) (lf 1080989262411497500) (lf 125907840344261) (lf 125907840344261)) (node (lf 134705543946405) (lf 918836584202731578) (lf 134705543946405) (lf 134705543946405)) (node (lf 3277079) (lf 990896381021896716) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1171591) (lf 3211609) (lf 7231979442191768993812) (lf 1171591)) (node (lf 12550758539) (lf 117656670355540) (lf 12550758539) (lf 12550758539)) (node (lf 130306960629901) (lf 1080950779504394270) (lf 130306960629901) (lf 130306960629901)) (node (lf 9224444023323630321834) (lf 1117005965339344974) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 113811198828687) (lf 3473791) (lf 7674638258362913259556) (lf 113811198828687)) (node (lf 102266595197074) (lf 1135032459483644004) (lf 102266595197074) (lf 102266595197074)) (node (lf 5839151171) (lf 963883575726948396) (lf 5839151171) (lf 5839151171)) (node (lf 2023669) (lf 9298194964217533874272) (lf 2023669) (lf 2023669))) (node (node (lf 5973155865) (lf 1134993976442454046) (lf 7231979464182001549372) (lf 5973155865)) (node (lf 8389107741) (lf 1080966172666970140) (lf 8389107741) (lf 8389107741)) (node (lf 1558295504352788506) (lf 1026916379263713326) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 1121530463204868280) (lf 16845930564) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 2886000675) (lf 123151745204231) (lf 2886000675) (lf 2886000675)) (node (lf 118211393151171) (lf 86867458752542) (lf 118211393151171) (lf 118211393151171)) (node (lf 135805189808295) (lf 1080966172667183162) (lf 135805189808295) (lf 135805189808295)) (node (lf 3326247) (lf 6493947546356924235790) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1646727) (lf 3457381) (lf 990876590483390486) (lf 1646727)) (node (lf 26941189349415) (lf 136348368306260) (lf 26941189349415) (lf 26941189349415)) (node (lf 114912858267791) (lf 8486511167091189219358) (lf 114912858267791) (lf 114912858267791)) (node (lf 15906676941) (lf 131948912263252) (lf 15906676941) (lf 15906676941))) (node (node (lf 14026940559) (lf 102258473926661) (lf 104464611000356) (lf 14026940559)) (node (lf 34638441930775) (lf 86867055984668) (lf 34638441930775) (lf 34638441930775)) (node (lf 1761367) (lf 1135024762163740716) (lf 1761367) (lf 1761367)) (node (lf 8389599349) (lf 16845488142) (lf 8389599349) (lf 8389599349))) (node (node (lf 50031738724379) (lf 117653515894791) (lf 114361960628286) (lf 50031738724379)) (node (lf 12819226783) (lf 1008919572671741980) (lf 12819226783) (lf 12819226783)) (node (lf 745559) (lf 1135009369000722486) (lf 745559) (lf 745559)) (node (lf 974911) (lf 6124958620587021942796) (lf 974911) (lf 974911))) (node (node (lf 125355399856260) (lf 102263641767994) (lf 125355399856260) (lf 125355399856260)) (node (lf 5973352521) (lf 8855220868584682405918) (lf 5973352521) (lf 5973352521)) (node (lf 108807751488355205487591464) (lf 9298167921729048674362) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3506485) (lf 7010609502809062080526) (lf 3506485) (lf 3506485))))) (node (node (node (node (lf 1138821) (lf 3547567) (lf 8559982885914686996500) (lf 1138821)) (node (lf 3825541157) (lf 112159112200268) (lf 3825541157) (lf 3825541157)) (node (lf 13893214411) (lf 8264979101420431556638) (lf 13893214411) (lf 13893214411)) (node (lf 8855486620552901755048) (lf 1026932871938129996) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 10403045515) (lf 3482023) (lf 7674584209669826576410) (lf 10403045515)) (node (lf 8781442908838841073806) (lf 123154362794074) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 114912858317001) (lf 1035923578652311596) (lf 114912858317001) (lf 114912858317001)) (node (lf 62129856716849) (lf 8486511197877514797142) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 7748434236364146507923) (lf 138547391594524) (lf 14765309990) (lf 7748434236364146507923)) (node (lf 1531963) (lf 131948911886364) (lf 1531963) (lf 1531963)) (node (lf 1108003719927611542) (lf 1026916379263418414) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 974935) (lf 1022420479841370138) (lf 974935) (lf 974935))) (node (node (lf 17044242358287) (lf 95666437783598) (lf 17044242358287) (lf 17044242358287)) (node (lf 13624729795) (lf 123151745499164) (lf 13624729795) (lf 13624729795)) (node (lf 1859779) (lf 123151745499190) (lf 1859779) (lf 1859779)) (node (lf 3211535) (lf 90169349013516) (lf 3211535) (lf 3211535)))) (node (node (node (lf 106501) (lf 3490125) (lf 6936768486617095995412) (lf 106501)) (node (lf 1400875) (lf 113258623877198) (lf 1400875) (lf 1400875)) (node (lf 121510062301387) (lf 7896134291938117009438) (lf 121510062301387) (lf 121510062301387)) (node (lf 2056429) (lf 113255738146894) (lf 2056429) (lf 2056429))) (node (node (lf 1171471) (lf 3219847) (lf 114359544709146) (lf 1171471)) (node (lf 16174686377) (lf 1117015860944044039) (lf 16174686377) (lf 16174686377)) (node (lf 8855446076609906966728) (lf 1080966172666970156) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 1085497268139327664) (lf 1135032458745249882) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 118207768879251) (lf 86870344810526) (lf 118759067680816) (lf 118207768879251)) (node (lf 9224227824150619963546) (lf 125351036895260) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 136903762043033) (lf 8855355985369596788782) (lf 136903762043033) (lf 136903762043033)) (node (lf 136905775456473) (lf 1130512370469748792) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 87421577519247) (lf 102263507337270) (lf 87421577519247) (lf 87421577519247)) (node (lf 1026932878448541828) (lf 1117019159478976540) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 9003056068993060733092) (lf 8412634134196832010298) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3195163) (lf 990910674673270796) (lf 3195163) (lf 3195163)))) (node (node (node (lf 204807) (lf 3359067) (lf 7305793440084505690132) (lf 204807)) (node (lf 33538124898317) (lf 6040485895) (lf 33538124898317) (lf 33538124898317)) (node (lf 8707854109071898132620) (lf 8265105202209998159902) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7584194637) (lf 9150593980134220103758) (lf 7584194637) (lf 7584194637))) (node (node (lf 7600842271574581174406) (lf 8926167047) (lf 6936804524210208047140) (lf 7600842271574581174406)) (node (lf 3422855189) (lf 1135033558861054054) (lf 3422855189) (lf 3422855189)) (node (lf 14430134419) (lf 117653516222508) (lf 14430134419) (lf 14430134419)) (node (lf 2007219) (lf 846753702403866636) (lf 2007219) (lf 2007219))) (node (node (lf 14563877015) (lf 9060139052) (lf 8560172059089269456956) (lf 14563877015)) (node (lf 1564735) (lf 112155823800348) (lf 1564735) (lf 1564735)) (node (lf 16913268957) (lf 9150593962542034059310) (lf 16913268957) (lf 16913268957)) (node (lf 208915598835820) (lf 16845946950) (lf 208915598835820) (lf 208915598835820))) (node (node (lf 11476983971) (lf 126452763508790) (lf 11476983971) (lf 11476983971)) (node (lf 8486430125394151096454) (lf 1116979577059901470) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 9076870067985174806694) (lf 8855401027962940342330) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3506477) (lf 6125057700878335901710) (lf 3506477) (lf 3506477)))) (node (node (node (lf 1646725) (lf 3408231) (lf 90170020102166) (lf 1646725)) (node (lf 34637904994319) (lf 117653784674309) (lf 34637904994319) (lf 34637904994319)) (node (lf 8781587041621250719886) (lf 8486529181489698734110) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 925807) (lf 1035951066443415636) (lf 925807) (lf 925807))) (node (node (lf 1450129) (lf 112159112134684) (lf 114360215797796) (lf 1450129)) (node (lf 93696104730989123407855654) (lf 1026907583170199580) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 5973401623) (lf 131948912263212) (lf 5973401623) (lf 5973401623)) (node (lf 8389566565) (lf 1022421578950361108) (lf 8389566565) (lf 8389566565))) (node (node (lf 102815008776339) (lf 123154228576300) (lf 990900782826569796) (lf 102815008776339)) (node (lf 12819341489) (lf 1135020364117164060) (lf 12819341489) (lf 12819341489)) (node (lf 712735) (lf 1008918473160097846) (lf 712735) (lf 712735)) (node (lf 3195139) (lf 5682263784414951669772) (lf 3195139) (lf 3195139))) (node (node (lf 88858040197222780681601030) (lf 102263641817146) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 14027399367) (lf 918821190502891550) (lf 14027399367) (lf 14027399367)) (node (lf 128108608659657) (lf 8265069198701746569292) (lf 128108608659657) (lf 128108608659657)) (node (lf 3473719) (lf 104463134605326) (lf 3473719) (lf 3473719))))) (node (node (node (node (lf 1138823) (lf 3260741) (lf 7010501419716539875348) (lf 1138823)) (node (lf 7046897705) (lf 1026932871938015237) (lf 7046897705) (lf 7046897705)) (node (lf 13893197963) (lf 9150422816960100646942) (lf 13893197963) (lf 13893197963)) (node (lf 909421) (lf 1135019264605634636) (lf 909421) (lf 909421))) (node (node (lf 13624369291) (lf 3424627) (lf 91269800181786) (lf 13624369291)) (node (lf 1450033) (lf 126450683035653) (lf 1450033) (lf 1450033)) (node (lf 123709085573321) (lf 117653515976748) (lf 123709085573321) (lf 123709085573321)) (node (lf 13577312605488510795824) (lf 8855464093750886432854) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 5704491029) (lf 783713199668314119) (lf 7674674293757002055728) (lf 5704491029)) (node (lf 11584834534455804051498) (lf 95663149137948) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 66526963769431) (lf 1135002771930923054) (lf 66526963769431) (lf 66526963769431)) (node (lf 7986667575) (lf 15235055652) (lf 7986667575) (lf 7986667575))) (node (node (lf 2080595983) (lf 95666437832750) (lf 2080595983) (lf 2080595983)) (node (lf 46734412128323) (lf 136347495645212) (lf 46734412128323) (lf 46734412128323)) (node (lf 107598678076773038304280644) (lf 138546787336246) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3326223) (lf 96766418878476) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1155205) (lf 3260753) (lf 6936804515414115024916) (lf 1155205)) (node (lf 3020251147) (lf 1008919572671741959) (lf 3020251147) (lf 3020251147)) (node (lf 121509793849485) (lf 8855364983772758523934) (lf 121509793849485) (lf 121509793849485)) (node (lf 2056431) (lf 963883575995449422) (lf 2056431) (lf 2056431))) (node (node (lf 81605370723245044590043142) (lf 3441021) (lf 127553684439066) (lf 81605370723245044590043142)) (node (lf 450611) (lf 1135030260460388448) (lf 450611) (lf 450611)) (node (lf 8855446076609906933904) (lf 963882476215304236) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 958515) (lf 1135039055815114842) (lf 958515) (lf 958515))) (node (node (lf 7895918115861830975622) (lf 1026907583170199557) (lf 7231970454783723536440) (lf 7895918115861830975622)) (node (lf 4094124077) (lf 138546787041308) (lf 4094124077) (lf 4094124077)) (node (lf 1008925627905540248) (lf 1008901980485746734) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 136905641238713) (lf 12617277500) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 15100797081) (lf 8926167094) (lf 15100797081) (lf 15100797081)) (node (lf 98530627489893313900199942) (lf 1135043453861691420) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 108203214782563847118798918) (lf 927843783860142138) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3440925) (lf 6124985643284297842702) (lf 3440925) (lf 3440925)))) (node (node (node (lf 598033) (lf 3490139) (lf 108861583835156) (lf 598033)) (node (lf 59926672416781) (lf 125351037140997) (lf 59926672416781) (lf 59926672416781)) (node (lf 5436465223) (lf 9298122870339612098590) (lf 5436465223) (lf 5436465223)) (node (lf 7315693613) (lf 1026938369496236116) (lf 7315693613) (lf 7315693613))) (node (node (lf 3288473615) (lf 86863432089607) (lf 990893084097576996) (lf 3288473615)) (node (lf 4093943829) (lf 1135043453861691397) (lf 4093943829) (lf 4093943829)) (node (lf 46734814781461) (lf 126450682986540) (lf 46734814781461) (lf 46734814781461)) (node (lf 2023603) (lf 1130485979371716622) (lf 2023603) (lf 2023603))) (node (node (lf 1515673) (lf 112159112134700) (lf 118759872987196) (lf 1515673)) (node (lf 4228341791) (lf 1026932871938015260) (lf 4228341791) (lf 4228341791)) (node (lf 6510305367) (lf 9298276001523035996206) (lf 6510305367) (lf 6510305367)) (node (lf 1711436585663037500) (lf 14496325720) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 3020202019) (lf 136347495350279) (lf 3020202019) (lf 3020202019)) (node (lf 1646665) (lf 7527055295275178770462) (lf 1646665) (lf 1646665)) (node (lf 66528037642343) (lf 1035930175722438714) (lf 66528037642343) (lf 66528037642343)) (node (lf 3457327) (lf 91268994875406) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1384601) (lf 3309929) (lf 7010609507207108591638) (lf 1384601)) (node (lf 91277957943849737030778894) (lf 1008923973201428566) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1712209) (lf 9150620975343705309214) (lf 1712209) (lf 1712209)) (node (lf 7449927727) (lf 1035953265466703956) (lf 7449927727) (lf 7449927727))) (node (node (lf 1543675923) (lf 6040027141) (lf 990888686185218086) (lf 1543675923)) (node (lf 1515577) (lf 1134993975837704220) (lf 1515577) (lf 1515577)) (node (lf 119311441748167) (lf 1035951066443415596) (lf 119311441748167) (lf 119311441748167)) (node (lf 958565) (lf 9932922900) (lf 958565) (lf 958565))) (node (node (lf 102265185853586) (lf 126452763508780) (lf 990906280519008326) (lf 102265185853586)) (node (lf 1564849) (lf 125351037141020) (lf 1564849) (lf 1564849)) (node (lf 193520556769360) (lf 113255335444534) (lf 193520556769360) (lf 193520556769360)) (node (lf 3449251) (lf 6936642381429482881036) (lf 3449251) (lf 3449251))) (node (node (lf 127005338427555) (lf 1026922978548154426) (lf 127005338427555) (lf 127005338427555)) (node (lf 14564270277) (lf 86867458834462) (lf 14564270277) (lf 14564270277)) (node (lf 132506789404841) (lf 1008918473160163404) (lf 132506789404841) (lf 132506789404841)) (node (lf 3277113) (lf 990906276760911886) (lf 3277113) (lf 3277113))))) (node (node (node (node (lf 1204363) (lf 3227975) (lf 8560027921910960783380) (lf 1204363)) (node (lf 15637749927) (lf 1080976069681348684) (lf 15637749927) (lf 15637749927)) (node (lf 44535388872717) (lf 7896125284738862252062) (lf 44535388872717) (lf 44535388872717)) (node (lf 909411) (lf 9150593979034708475980) (lf 909411) (lf 909411))) (node (node (lf 42334217805837) (lf 3252619) (lf 990893083426488346) (lf 42334217805837)) (node (lf 62125695672337) (lf 131950321729626) (lf 62125695672337) (lf 62125695672337)) (node (lf 132505178595473) (lf 138546787041324) (lf 132505178595473) (lf 132505178595473)) (node (lf 132507057856689) (lf 1026943867054456922) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 10000416900) (lf 927828393717252126) (lf 990895283926171696) (lf 10000416900)) (node (lf 11584834533905444192282) (lf 1135002771930857500) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 66526426865689) (lf 8264979110216524578862) (lf 66526426865689) (lf 66526426865689)) (node (lf 136356019618006) (lf 16845684774) (lf 136356019618006) (lf 136356019618006))) (node (node (lf 4228112407) (lf 1026916381478387758) (lf 4228112407) (lf 4228112407)) (node (lf 97926681079912863791333380) (lf 1080987063388209180) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 130307766132933) (lf 1117015860944044086) (lf 130307766132933) (lf 130307766132933)) (node (lf 3277077) (lf 101164465455116) (lf 3277077) (lf 3277077)))) (node (node (node (lf 122887) (lf 3473749) (lf 101165002326036) (lf 122887)) (node (lf 11745452195) (lf 1117005966212005966) (lf 11745452195) (lf 11745452195)) (node (lf 121510062301325) (lf 86867459080222) (lf 121510062301325) (lf 121510062301325)) (node (lf 1859755) (lf 9298122896727891165262) (lf 1859755) (lf 1859755))) (node (node (lf 113811198713999) (lf 3359103) (lf 7305658340891777351716) (lf 113811198713999)) (node (lf 3959873587) (lf 1117018059967332357) (lf 3959873587) (lf 3959873587)) (node (lf 6107603027) (lf 1035940071326973996) (lf 6107603027) (lf 6107603027)) (node (lf 811091) (lf 9150612004428334268512) (lf 811091) (lf 811091))) (node (node (lf 3825410071) (lf 1080950780913909790) (lf 107764488110136) (lf 3825410071)) (node (lf 68723570860077) (lf 963872580610506780) (lf 68723570860077) (lf 68723570860077)) (node (lf 1117015867454455960) (lf 963865983809404974) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 1121531563521933496) (lf 972881979761164350) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 1843353) (lf 8926216246) (lf 1843353) (lf 1843353)) (node (lf 127007083520195) (lf 918821190502809630) (lf 127007083520195) (lf 127007083520195)) (node (lf 131407277777063) (lf 963872580610719802) (lf 131407277777063) (lf 131407277777063)) (node (lf 3162407) (lf 6051207674188580175886) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1106053) (lf 3514795) (lf 118757188632596) (lf 1106053)) (node (lf 90673421238059478307651596) (lf 126452763508820) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 5302181903) (lf 1080950779504443422) (lf 5302181903) (lf 5302181903)) (node (lf 16175177957) (lf 1135024762163740756) (lf 16175177957) (lf 16175177957))) (node (node (lf 5436219409) (lf 9060057116) (lf 7969840206738331500580) (lf 5436219409)) (node (lf 11363716799950563344404) (lf 86865042718748) (lf 11363716799950563344404) (lf 11363716799950563344404)) (node (lf 12544182333624451366932) (lf 117653784674348) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 1859763) (lf 1130512367651176462) (lf 1859763) (lf 1859763))) (node (node (lf 32437673631771) (lf 5637505029) (lf 990899682912272446) (lf 32437673631771)) (node (lf 4228243487) (lf 1135019264605519900) (lf 4228243487) (lf 4228243487)) (node (lf 6510272591) (lf 102260621656118) (lf 6510272591) (lf 6510272591)) (node (lf 1139548161054703804) (lf 1859804) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 88255274378863047984037892) (lf 918836587491065914) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 7047028807) (lf 783713202621235230) (lf 7047028807) (lf 7047028807)) (node (lf 62129454227497) (lf 8412724206189379584058) (lf 62129454227497) (lf 62129454227497)) (node (lf 3375413) (lf 990888684574605326) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1006739467) (lf 3457387) (lf 104463671476246) (lf 1006739467)) (node (lf 131403519221927) (lf 1035945571099918422) (lf 131403519221927) (lf 131403519221927)) (node (lf 53331750395977) (lf 9298275992726942973982) (lf 53331750395977) (lf 53331750395977)) (node (lf 16175194343) (lf 1135033558256894036) (lf 16175194343) (lf 16175194343))) (node (node (lf 10403094675) (lf 123154362794012) (lf 101166210285606) (lf 10403094675)) (node (lf 66524279136297) (lf 112155286667292) (lf 66524279136297) (lf 66524279136297)) (node (lf 135804250415255) (lf 1135032458745249836) (lf 135804250415255) (lf 135804250415255)) (node (lf 16980549861) (lf 1130500273559961622) (lf 16980549861) (lf 16980549861))) (node (node (lf 33537051025429) (lf 136348368306220) (lf 127556637229126) (lf 33537051025429)) (node (lf 1515697) (lf 138546787287068) (lf 1515697) (lf 1515697)) (node (lf 15101272273) (lf 123151745450038) (lf 15101272273) (lf 15101272273)) (node (lf 3178761) (lf 7010438364923710062604) (lf 3178761) (lf 3178761))) (node (node (lf 1035923583082487942) (lf 1080966172666970117) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 15638143177) (lf 1080950779504148510) (lf 15638143177) (lf 15638143177)) (node (lf 132506789388489) (lf 1117004865827668044) (lf 132506789388489) (lf 132506789388489)) (node (lf 3440955) (lf 127552879132686) (lf 3440955) (lf 3440955)))))))
set_option maxRecDepth 524288 in
private def p34409 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x124023804b051e3b6476f8eff1dae3c14136845f13193b7e0238f1b1dfa3b7a78dced91e363bf627a8efc9e37012c31b8643008e0a3c79092ab1e5d3bf6515856914e93b66025804700923b6477e8f1b09ea117c51552a5a53a124c9528637008e190c025828f00923ccc7938f0b1dce3c7c955c2e904da2612954c0f702514a9603e852f252f3d94949c55b0ace15a471c4f659eca39042b68e829ecb15842b18e369e8f053c09a4efb93fa3a9a757c53319ff12b403e4cad914e1fb2568c6f7112f229c44b86c48fc322d43f04849913e21223c6c8ad0f191e26457878893fb159c74a49d182b225e6077807c8db327e456386d90da218dc36486a70d4a1cfc952822701e625e44e8807d23ea01342e58cff15a125e64bc89d1807600f47b28f190b2a3d1a4bcc0f30d921b4439f8227254a1b6431b874b00fa47d400d804d0b960de41b98cad19fe27f44e8897903ba0cec1a990da99ff3d9478f85b51e9d27e656386d90da218dc3648efb13f217f435386a50b521cfc2d5822701e600f403e801b195b089c0f049f9958e18dc67f89f9044e18243534ac78da218dc36486070d4a0fec39e49f999fe3bec9498ac7252e1d2c79d82b113f12b1e77d92930c6e1d2c3558ac71e760cec65649f993f2475419d89f693f30cec4fc4ac79d5e2b14563807d095a156c76052a781e201f267fcefb25261b44364873f0c12181c67f5297958a2b1c9434cff9e764a5c19b833b19fd4a5e31b874b13f227dc94b807d01e21aaa77dd2930da21b2479d830b0e823ccc0aa82d31df54a9636886c90e7a056c39f4cad868a32b2951ce9f0ace3a32950c789115e1e8a94fc55b1d094a762a58f60a5372a54549807ca53320ec270529793f227dc9435295a3361faa949c74b06991e0e02e878310954a3e9478780a5232124947c89f10694a360238294a517039c03e417982b601f20bbc179003e05da944c5290a114a1e15882af00f94a163418290a5070b141619238a50320144078858a4d31c5c934527f82b6089c93ec0f300f949ee0b391daa4f3203c40252778fde49d64478872a41f0d4c9075273917e1fec35ec76b0d7a0c5a938d1c1116149be34a8297051949b61a591b98e9646e2935c34b0ec149a609282f4876b0ed42db5267811e05d28dcd1b906551d7e330875ea37b197404f91bca4cb124c2375263881e11228d9c3f900f91d863a587610ec61b3c8d947ad915a1eb2930c78300b91fd644f87f48ff3216c3fc525f8b8618423bec77d0f91497633186a4a4b7055c18652598d061aaa43fc87f0c5122ce341828c8eeb1dd445952578e9609041b1832ea4ab09043235253818e11c2427c8c1109d494603a80790385217634086a48ef71dec42e45398cb6464229ac53500f214e2286c35b2495141e28686d50a0d493e33d871106b61daa926c417082a00aa925c74f2493485c923c70d0ce61daa922c5850b75490e2c6868507961c742e75241843e08642d5523f8b1a16440fd48798efa21e4314523d8eae48ee31488b1118221e242bc77b10ad214645a8850a473104c208802aa46f009c0ba5235a42a2312919c58f0b2200aa918c8b9105b223c416522f8a9219a43b1522d8ca211ec201809f084d48ae3be88bf0ed548a63778750a44f1a54912c8b3116a2222911c60d110d4886337876aa43f162c37f86650b5548760e88200a437031c1208369052148661208290a42f481c45f47fd8b0a18a443d87750faa21bc13b845f0b751de62c287fd10021dd43bc87d510de21fc13b85bb08ba18a290ac8a710e1484e118829b04e548463148855111e21fa907c2bf062d483611c82bf063d482e31a862b0dfe16aa904c84f240f23044585205911e1f5a901c1f90d0e07f2900c04b03f21a1c8f251ff860e01743fb8783910a1e0a8fec389079d09fe02585bf04fe07ea0f1c03b0432078a081c10302021b8a090c039024147ee36b86e10a0947be2e183f323dd078e0e481e2a3f31a148fbc40f0c8d47be02591eea3eb012c10e807c823703fc08d51f381fe054c08d51f180ea01cc03091ef83fa00a41e851ed809a0fcc03e40a7806e029a8f5c37506fe449a8f1c04b23c5479610c91e4a3d30dd41bf837b2239479e1ba9108a3cb012c0e481fca3c707f4009807ca3c3012c10d81fe903722b440d44a1894201f28efc77d23bb22c43ab51db863a1b0c2a351d983ba0d0c3bb51d78e92199437f875ea3ab0c24185807ca3a70ff403e51d1a3a21d5c458877d0ff6224c18b86250d89474630c861d0d8a473e18b91cd912e229c3ff51cb81fa047a3bbc39b0dea027c2c1859d10ca1ddc8e4c7cb1056471e8cc8627085147162ad8eb0a3871a2423a51c191821fea8dfc2bf0e220c7c25ad19d0ed512be2578075096946f623c91bb8806109a8dcc6cf0ebd46de1e3802aa33319748cc51938b061bdc32b9192a36b1d2c1a583650ebe46ce319832aa363213c25f839b0efa20ec26e51af8b1616a28d6c7a5113e1e428d5c35702be46a619e82350635469e1a181dd022e40528d2c3f70e79468e3a48760a3431bcc8cfc65b068a1d428cec8c3233722d43fe5199813e09828cbc2b9062d46563a4875ea32707742ce48318f1a22b441851918cf608c43b58629118622d443d518f857e0c728c6c2c303f9462e1c483ed0dfa0eb2306c8c1117d182e305807b0c19) (ReplayFast.packedGroup 6 0x254a3fdc67b1e9d1df63be87fa8eaf16ec3ab46d98de600f4256894912a61b644b949398d9a13e43a048bf918222fc9234757869e00f425686f3135e272c4c186d9a09e194c77845bb80be01b400981f9205600f425686d9127216ec1a28039007625244bb835b03da42ec16b90248b77017c036801303f216ec02f806d002607e401c803700761d5c4cf8abb06b607b485d91011f22409412982d521ea0de487d47578cb6077415b86f300be01b400981f900761fb43ab82d905ca430a3abc7e9101e22f43ab45bb807625244b989770cf60d6c38886f30ca607b42dd90ba9273272c4c1894d0ca607741188345127209744c1805f00da004c0fc803b0fda09ac86149398fa2203c45e91a08fdb00ec87346d980be01b400981f92056473436c8345007200ec4a4897703da430c16882d706ea408a36cc03d095a01b4009805f03f240ac1b2834f0db2267c4b98939157608c415b81ed234219ec38888b9116e223c45387d70fda09dc0ce82f48db301b4009805f00d607e48158365002204d436c8711001e01a402f8365019200ec15b81dd127a42e44c889a123ba1c6c53e812520da3efc1b7826d20d5477637786530b06477493988c111261b1425d856f240d477637785830d9a297c8ee88c111261b1425e92078aca29f49448aaa93230adc388803b03da481c38d8991024a0dc483652078dde194c2c1923d24e6230444986c5097615bc90352738b0621843ef859905b2174417b873ea47b1bbc2c186cd131e477446088930d8a12f4903c56513224a244cd51dd8dde194c8ee493d86ca00ec48a893d03da42e236cc6ef0ca61c441a7902b007625244bb867b03da42e42ddc751056e160c45c88b7111e229c43987ed0b7616e417783b30ba2165416a86d8a3bf1bbc8e7c6530ea147361b289190ad626fa815c58d205542e61b890b8a32f17448a5c2970d4d451e3f287cd911e1f3285fd0e5217b411416a913aa0a71a0424d8472a09f08e48cb502b8be61c6454450279f9e07ac14b8272a0271a0424d86aa9f9f17cc7adc67f0d4d3d560ee90cc9e9f1d4490392729e67452c2ca91469e5f08e415c8f1b862e3bc68ef87fa90cf13dc3714015802a17cc56785d1007a12b45628ef10d06260415581dd0ce61c3432b85830dee1664430886510ce2304453888f0ff621b43e587e51e3616e40f5828d045e090450482b9066e0c7413082df02fa243a790c23906a20c5a78fc8cb248d3c6e1b189db141208d419b920e9e330b6478ac867111e1f92778cef100da017c00a85f3002607ec4d58acf0076276c785c1ed21853c1643288a70f953bfe3ef82d89de300f42568ac503ba260276ac63b0d552ad690288009437473436247d391821f4a00ac01500763c5c00a803d095a2b147a285951ec5282e340849b0d49251e08b890e8db300e401e9027209e16d4829401593b6282c363805f002601b44a38ab5002a2b3c33f8a890d4e0aac0fc4015807a12b4562806900da01ac03785b323c6003c02f8015007621c44d58a1b0d4a126c36c4a1b935601a4036806b00de16cc8f1800f00be005401d86810db3290c1e780cd130208c432b81dd0db1251e5058a6d0dca1b1c01e84ad158a017c009806d10e207e45448acf143615944a34a1b90e226ac0f6805f00da004c0fc82b70e220d6c76a82ef0fde223c3eb8a1b0d4e158c3408a429dab00e401d803d1daa42f416a90269dab160c01c803b1daa42ec809836505a6135c50486c50472473a76ac59505aa40aa544c67f0b95286e339829710e226ac4c0835b03da08c41394a0b9416290c34086a509362ad42ad8aa69417158c2b68ab5151227e638d85290e7921c634182ab0d4d1b66386867906b607b47e790bf08ba1ff2256c58b0dfa17f42d44275895a1b644fc82750d4621c42498a0b10f725742b4896a90e317cc43d8871154e286c24d85691485286e2ad8ab490e319542e885830e961bbc4388a1a958f25ac2ad896e941700dc01d8a0a942b223c4334a0b9e4e3c641298ed490f7284c2ad8a15093615a45054275895a00dc01e86d90be617444fc85830c8218dc3a586ab089a09d432986ef055621ec50dc9e512c2283c52f8a4d067e08d43398405247921ee377874b10e2286c4ef895714262624386833f097e0d548e882bf136121c63778653007200ec01e85830736165c7788f1510ca229c45b82d70ead09d614b8583154e28245678a250e1a19cc1558655080a26044d5823506aa18a443e887b114e22d443887d5131a09d41d98569015e11bc521498d8ce616da3c0c89f0f020172364c48b251e0172256c6c90da22b1c36c86090c6e12b4355898d1dad3bf62cc87511dbf219445388b69db3053403e4ed793a225e43a04a2b908a1e8645687a0936b14cc03e497982ae25e24c6c6370c82011c026846f131a1cec4da8ed71455225645a88950d893b5e7aa8f4f08b23b9a515c6db00920134368850b14563d6c2788f4e936b0124785498d8c82011c31b804d08de01244c68f0b136a0ba479949b580963c7a4c6c9c10ad226d2256c6d9158e12b436886c9131a1d0435191d51eb63c9c36d86d10c8618dc0248047009601347858ee71e3e0a3c7a7850b04da13c44c94847908e1e6e457879a9d5f0cec655498d931a12b625684a92539263639d86a30c12190c31b92a50a66126c2948eaf23da)) (q (ReplayFast.packedGroup 6 0x230638d80770a5e1d144608740a55b19a43ae52ab811e032a954c57b0e894a96248840f08d54a7615482a500f94a3e2e885110e894a262e883b3110949ee2cb927389ba49264208868a48319643a7523f8696475a91ec6692329484e07881c2a3ff084c8ff520d844207a28dfc6fb0e7d465e114860ea22320f44295023820a04d24c6c6eb0a361c9a4bcc77f0fba0a8a49cc5070a0a133c09a48c18dfa183a45ac39b0b2d22be1148612915b0394067446d8c7211b2453c38907a1229628a87268ffb1bdc939467d8cfa1ff244fc045232d227602391109137101493d45a98b1616a21dac71307691dde32e877691330d4c8df48938b0a408a447c6d51271223602092a8910b16144c64883844e25e2436c6712425218e1a8920c8b2f160c2cb45b78b0a16da0efc03303bd0e7e01a839e873b00d41ce43a1806a0e82052c02f0149028601780a0814700bc051412b808204aa094c041025104b6020812c824f010409340b1807e02c205ac03f016902ce01f80b2816f00fc05b41f1808607c20f7c04303dd0e8e01a83a2823300c408c43b7808a0eda1ddc04507750ee602283b88b7316142dc485f916a218a413c8c1104d20de460886c801b22140064817910a205a3e1c8850f851f6e44287da8f2722143c94821910a20da40fc8851041205644f88148f83227c3e047a5913e1e923cec89f0f39203e44f881e8fe3203c3f847e9901e1fa23e8c80f0fa11eee40787ba9083217c420482f90be20ba3dcc85f0f7121fe447887e90ef223c4464865914e22923f1c8a70fc520f6453883c9033229c432480d901a2062426c80d109920e6406883890472034411485b90b621da405c85b10151f7642d87dc8f8b216c3e247bd90b61ef23b7c8af0edd204e45788128f5f22bc3d7476d915a1db23dfc8ad0f7d1b1644e86c49103226c362487d91321b12413c8930d8918a64418628904b2204314478790fa18a2206c82708191e16412840c80bb1e1c02e477f8f0a01723b8c77f00b900363b8800c8ee71dcc006476f8ede00322ccc5830b31166e2c1859a8b3b160c2ce51d98cba47621c7c04d071d41b6026906c927b163c49e4f4780923d1a544c58d15111fee24987fa893f198c24f42758e9209d23afc7490ebd4876025921c84ff086c13f520184324802901c04b240548be2c59240a3fb01348fe521b8d12486a903c749245d47ce01c91f2a3df087c8f7411b8072046a8eec089014d07e602581f883f7012c0fd41fd809607f2100c04b04010f4602683d087ab01341ea43cf809a0f3a1e6c04d07990f4e02683d283ff012c0ff518d80964632199c74b066502ae01b80aa83a716440e943938b1e0e4a08fc039023d033602380cc81a3011c06845cf8b1a173a8e5c039239504de02481368273012409c413b809204ea067c047019d032602380c88197011c06540a9806e02a2056c0370159047601c811c826b012409a45ab8b1616aa2d7c58b0b5d17362c685cc8b9716342e545c98b1a17220f0c03b03c107a601d81e883cb00ec0f241e78076079a1d5c03d07550ea601e83a8875f00f41d743ad807a0eb21d8c03d07610cae3a5832a865b1d2c196432f8e960cba198c74b066116b62c585ac8b63162c2d847658e921d923b1c7490ec51d763a4875c88c7011c231477980761de2256c65f0959473e025923ea31700f48c551cd84aa09447c7476d8eda00328cbc0df07b61b22888c0c90122024e0498646a1f74444348910ca1eb44cc897872522350e461e8858f07221b8a85dc63f048e091437190b9899a133c01550238ce616e2231c0e708c6408a836c461071f0e3c1e7506b8d961b4c39e50238126032a7dfc04700960a3a797c6fd0bfa1cf278fc65703ba0972785cefd0aca156c6314efd9d4e15ac63649a19342394602685069aab3fbc13691088b531bf48d285a88e8f26443a349fb8e3614243668740936b19ec3398d5493431c6c283850907220f3a4c8c563130f156c72447479ca215a475347458e8a1b1c3a3493d87e20fdc1c948738a6226d2402c14f029a1d023fdc681081e11c23bcc065003607923abc017003205d224fc68109261aaa02fc681093e1aaa00ac06f00da01a4035801500be21c42f98757127a1de23ebc805101e3c7a3bcc06f00da01a4035805f10e217cc3ab8015007a12b43bc865b0ff627dc4e58abb046a1bcc1a987d68ff721c42e886ef0b06196c0ee8efc8fdb183443047d78ce63d3a3bcc06f00da01a4035805f10e217cc3ab801512ee254c379894d06a6492401e84ad239e25ca3abc2ab0d0609041b191e305191b664a6894906a2254a2ddc5850cee1c544c8405f802a16ec49e803d095a1bcc36c865b00be267c4fb823106aa1fea02fc0150b7624f402f86d903ba1d5c3bc898706a61fb23bcc35b0ef11d5e00a85bb127a017c36c89830eae1de601d81dd21cd1b663bc894906b61b623bcc9830b761b643abc355135d017e02f806d002600542dd893d0eae07e4815834f007a12b44d0865b13f6267c4fb8abb0462413c2c281ed0e2a19dc4008779111e28ec3eb88730d0209cc8cb85b893f700542dd893d0eae268432d82b70de60d3c4fd898714fb08d478d49fb802a16ec49e87571342004c32d86f300be01b40fc834f1e5e0774815803b1e1627ea4d0c34f0db316ec36c499183da16e249ec33b068a) (q (ReplayFast.packedGroup 6 0x51de8ea807d0c121d12a3ac7110ed551ce2078493260151c63c987b28d5f4a1c356c6af0c561ab2a37c663094a1a921dac585076951b637d875ea8d71d3c9688726a8d30f2c9b1945f0a1e173c7a3821f004a07e2a25d44b0d25519e1d9847708d551960a6813aa8c720dc4585461917221dc349545f87961c74282545d8bae1a4aa2dc4770ba21a4aa0cd41916362c72a2cc5db0e4d515e044832ea3f316348fc5455918a21943935453a83a1662a28c76b0c420c5aa27c7e310ca225c16d84d50e555136394944b90ca222aa24c5eb0cfe1a92a23c87f10f92c6e58d856b037a2b72a22ca1510a9510e1bf8740a88320bc43451a587620fe48d2543f844a07a2a1ec3f9076150ee15b8826a8734b0c3a04b178df22c5aa1bc5ed0e8550d617b85110e8150ce337864f09061a4aa18c235062d50be11a8af8a85b174414b8694a85719bc38285db28221daaa14c64d0ea9506ea0d88c6a84f19343aa874f06921bc464354258dae0cc2a11c85f11114eae9d588c4a843176c2cc941d0e51507e2ed8596a83b217c451541b90ee1a52a0cc55b1635505e326874ea82b1934379874ea827156c68e5411a4461a4aa07c6f10e9d50368e28ec290eb16ec0f688750fe20bd2a05c1091e8d502625784b901ce11d2084c1070212501e39a872f0dc504be012801f025e4e72a02c103023d500e09c94018212041c37153ff810e038405353fd876e4fee4118796a7f30084014846707de032c06683cf035a4fde11f81f70d0e0a329fac02503524c62229c62b0c721132225c4530c62112a9f9c447086e191a9f8c2c3048a0cc23e3c14d043a0c320f8c5b503e20ee441187c6a3ef0eb41d4866723ed4fbe01780dd0ee14fb62cf843b07554fae3198645089d4fa6012802102f54f9e0ab80e323654f9640983a30b2607a29e4c3f90cc64f222bcc5790d5511ce41187aa88db11b423953e380ee14f29f0c1cb0c8d4f7e07984b8a7bb01c429e53db887e12e29ecc0ed096d0026093800903dd4f5e3158639089d421e27a9086a7ab056429e53d380f601cc25b52278c9a489a218c4310882191a9e8c22b07fe1cec30a53cf828a03dc278812aa79b119c06653cba4ea21f29e4c59f0755042e08586e2a78f03dc08c53c5839a07929e1c21903f14f062d18614a77f13f409c53bd89ce14da9ddc0f902fa04629dcc08901514ede03f80b301464ed63c4878e816b01fc05a53b3810e038406546bd8c1a470435e53b18d721b049d7c76b233b467418b51b7a1724e742828133236d489e913874ea70749349c151b3807a46ca9d6c5a307614eae4328728a75315849d3c5671d3d4e9630b876aa7471cac41388a0a7433b7c2cb539f810602ca2f4c77f10b617a29ced0b90a114bbe37992eea7371b5c3708508914f0fb4453539990ca231294fd29f1d194e5e1ae8bfea72b196c3aa539382aa04829c8c1590a6e01d40e15217a42e1d520ebc2bb03ae0b7a9c7c2c506614e362898117097a13829c5c0e901594e260a5813aa70f45341ba913aa70b1e6c3d153838d0a191a9c0c0e101594dfe3198330a6fb0adc9bdc11705b54de615b9338a6ef0d249bac6f125694d4632a9350a6e710142145371822e138a9b7c67b1a994db642787b4a6d73af40ee8cf8a6d30434268802302e942ee85d832a9b7b36f423c8db0a6cf07541ca85b0a6cb027c08b8188a6c71a1438e83cb0b914d861ff8614a6bf077437b8598a6bb0adc44b535b8de21d4a9acc6fd0b614d5e3838896a6ab03bc0e1535383ba0b6299fc659267d4d461cd859ca69f0c8c371526983da49a29a6d0bb06614d2e2489349881e4c063429300a5d71bf49755347810e00aa9a2c6e70e9d4b8e37992e2a6870adc3799338a683052409a533f8cb6330291ad2350b754cf638e85caa6771c540f685bb24ef49dc17753398b0a1c5444b5337848e0cba99ac5d10b954cce1a393318de61d4a997c82711614cb63c08790a65701ec03b853ea5af189496b5329857e0c62993c14f02754c9676583411bc537ae1a383391bd54c8e3f486c4a64308740ff531f80e601dc0e1531d8ba216aa98dc15f06314c660a58134a62f01c429f53158c361d3a989c2b906394c463448646a61f12f426e530d846a0c72165c83d10ca225c27082cb0e554c2e46187750e9d4c2632986ef0e9d034604880d0a60f022c053530582ae01f2975c71925d54c0e3dc8186a6030f2c23552ff8dc60e341d452fd86c64b0297dc6f9112d4be62e8873ca5d717b4917c5c90b9a18ac343922f25d607e297bd2170ea14bd634385c8a5e71bec38c85ed0cca46fc2d5830925e307340f052ef822e0d1c271875125db210445d52eb839216aa956c54925594ba629885f90e7902e612180b905214b9e10f81f897ff2ffc2b58d94a5cb0ecc23552e3868e1d42970c6f1248120361ce880d00b94b7e33286ff0eb94b761f883f30e794b6e3938837114116a630185a8874f199c1d391aea5b3090414a52d790ae2202957c665255d4b5604780c8a5a71bec8df83ff0e814b463ba88a2a59f0414966c14d02694b2e01383cea59307048ea52c78456183a962c291052608fc0fe52c382a60472960c24106554afe0ee87fca57b040c08e52bb8efe1f7415052b98baa22d632a88b4a56f48243a852b58cb61d42959c2170412224a958c12b0f421dc2957c6ff235d) (ReplayFast.packedGroup 6 0x4cbe97182b7265d542e36686d50e81223e283871b111e1412a61d4c301f6542a9eec78d0f4202cc0018126852701d49ee428b852618ec14547658cca1d92a95c8b9142a1672a94c0e32555549e1559284aa4b0ce418c552381d24772a90c2391131547e053844aa95b03dca5654dd87c20e1422b94dca78f04f49e3484ba4c2212c292551d875253e41c5846a82170434085551b80fe035405155198cce16aaa79c38529e5545e0e281eeaa2b00d41f09260aa270fc403e55118106531239cc7330e72040a996d32d273d543e2bd950d82b214faa85d1ad024d54260ac94be8b7f16fc0fd86830c25541e00f80a6aa0b170c0fe550382fa53d2a80c3f9075953fe1f983d0a9fb03a422180a8a9f703a405354f987120fb41d454f787ee14daa7ac081014553ce1ed83b6a9e308ac03e54ef827e085c09394ed860e52de3fc87a8a95b04f4a5b94aca9d718c423a54e981aa107c22d93b6a9cf01fc06a80b2a9cb17f4a71c65f0d4d53861f883cca9bf041409c54dd89ea0edaa6dc22523d953668d694c2802f003c00b807ca9af0f6c22b8488a9ab0e2c1d554d3808a0e1440654d184561842a67c389114e0f34a66c6850b95532e045808d0c8d53262d183aaa98f09c4058549184325242a62c4590165530e0c7939e8f3f00c43cf41b183624b52a60cae50ad22baaa5fc03701d201f2a5ec38d075d0a0e32f8a0a84f709ec141864684c713c4094425b84b6187413153c187f24f02423c119108e1482a5dc023019905560aa811ca97308ac11185aaa96f4e1408c54b5896e12c4a59c66308a1474e07991d2a9630fd421c83a89e53020c0584f118dfe0792775c59910be21ba53cca7917353ba67748f111e520b5c77554af827a52b607b81269c57174c715479fa4c21e7c08c4f1381c2021c0644eed81020282770c0df01ae3b82774cf131dda0b447744f1385a60b5478954ab81ce021c21f80a8a953005c03080a8a94f021c06654a58f4e04a2a51c87f10020c725d9cbb31ec550ae325942a9767162c2c68bb2a9430544090549f830a52763dc8802a93704a45158520a4bf03fc08f4bb39766497ca4cc5d70bb62e92a49c0d524c14f6e3c680b09493162c2c88a48a77f47043ef52dd8da61b74284527b9ec63d643928f30a4bf162c2c68bad0baa2e9a8f8c0bd08e147be18e8ffb8c4e151a7f8c655073649ea7e8cf4509b23d6242dc58b0b1e0eb23bfc85b0efd238e47088e300f93b9e21c8ee587ea0eaa4ebc03913ad2ece2c5858d175f2ea45d985d3175d054e0a98120955f0fd4076843d09712a16461919b063129e65ce85d3173d29a607693da94b703b42584a558da61b2c96e4a4984460792520c8c5248d281e37b859505b1275e07f80892465269e03c80770c1d233e07984b68ecb1bfc3b248178cde1c143b547838ace156c6e547379b9215846e943a187e60e82000c04100023f0a2e3c7830a41171631586330521169e40f884a8b4307441634517829e4efa027c3f10a7500062e380451fea145c27e8ffb009e472c7de80011fe2462c1c480510b42169c7ff4001a3963ef402780451fea145c27e8ffb09ce171c0218fd709b2233c2e280010b26078c7e8859505aa3ffc7f287370f8d171602485751ff2052c078807d23ea08644698fe48743087c92f405187120eb2027c0451fea145c27e8ffb09ce010c7eb807b078a0fcc1f783ed23ca07f47ff8ff91fe23f4401285750b2a000426c811f1f790006000804f00a214841d088171095145e2e380431fae01147fa91ef1ffe269c7fd89d700f201ec1f6813b02723fc401280fd03fa3ef42e284d914d2292428b81bd14a9275e4d38ffb008a3fd40218fd723de3ffc4eb814b0271275e2e380451fea009c01280fd07a23ef42e285a78b8e010c7eb87c71fca1c9453484d905aa3fc47e885a7075917160228ff500863f5c2e286c723161bf4a478ff11fa213642ca8a5a934f01147fa80431fae171c0a783f1027214ec07e87390dfa3ef47f281e311a70b547e845c780863f5c0228ff51dce3b94469814f09fa0fc409c80272802171c1e848d380863f5c469821d043e1d147f28ffb1ffe1c9410d8ee51dce01147fa91f11fde052c4eb8a790a06500409a81bd06a60d6c5578a07134e158c90d8a4094f3010c7eb88d3043a087c3a28fe51ff63ffc3928a69029604ec54281bd0a2629e2469cee51dce01147fa80431fae052c4698fe5292604e401294010b8e07f2a49c0431fae01147fa8ee71dca14040e881fd29261f1a8f8c14b035604ec09a81070a01234e0a580431fae01147fa8ee71dca234c8f88503280206e409a51f1827247c42e3940091a7052c0218fd7008a3fd47738ee511a607f401281d10a0204e2469cffb00863f5c0228ff500923b9c77285c30b8e524c7ff94010e4a04e446983c500f9140628085030dc5525e3a29495843a07f253ccffb00863f5c0228ff514f2295428a8aaf2926229c7f884d91f7a052607e81490271524e2e185c70e7952460e481e0a1e709c4879548f83ca078c11285caa91b0b0c122832aa917173c97385c8a91316c411291aea11b42347c5817d2029521e0aa811aa83f1ba4a0f4d39990e077469c548581c64b52a41c6a10d3a191aa40d4810ae2158c5f0548197b21594699547f8092011c0d9547d837e0704a3b860728f71ab4a3cc37f0e89)))) (q (q (ReplayFast.packedGroup 6 0x587e37e958eac3b0fa43c04491892256e2b0dc24106d20cbab0cc7190b911d0e36786d70e851f6e3ed87a6a3a31c5c8e855d582ce5752a0fc72709a6507aafbd1c1109e12fc0b395f6ac2f012c02685ceac2b07bc3e187a6ab8f19b4ae35613916e1d4ab08c7af02d5582e385960aac1f4b34284560d880a109ab05c2b7289d58260f6886cac0f05740c256058cda175c38385b8ac0700c401a84e2ac03175c3838728abbb1614aee55ff90821f9aadec6f50c9e56f445a55fda8824dca26ec4dd2bf7210444055f982ce57c4940831a8ceb19d443c43a580520e94ac748a58dd62292afbc5470c4e0c6aad2c6eb2b491ef637587bcabeb189c18e55f38736507aaf8c1672b8547be42791c123dd57be344846a914b1c24452410b821605eaaf6c0770c2940be81795b71eed4db6ae1936d0311508ea118692abd75564ae155e98f721f3aaf3c39509c557963ff85472bc7188c44b55e1897e059caec95c2abbf05f427155dd8e26225aaedd20510ee09cc34a81eb26691e1e40c87868f7b161438395908ee71ef43b955d990a6216444b92790c4a0c7aa27c6eb289d575e1fb83a8abab12fc2038546a423101490855d387f20ea2ae8c40f089d56fe1cd95beab9f1b0443f4f2b9e56554a9aec70b26b9573626a8826ab97027c32e825ea4234844ae155c98cba21fa44fc457113d571e2eb8694a13309041974f9598f2300c0f68bea888b40cc84c817d1f2910d621a84450c8d571623b88770d2d511637a839b288a570e25f95c0a843192ca1055c1880a151aadfc64b0bb6507caded4230d2956ee4138860a88b51142ce55b9881e494aadbc0eb015956d6315863908910e2e1c583aeab670fdc1d655b18dea192c2ed84bf073610142cb94450a8d19c63388694ab5f17b438c85caab5b563caca83a8a46f008c91b55ab87160ea2ad4c05d10721222ad3c6fd0bda4bac2d585af07da0e2433383a8ab4b1c2428a872aab4740f484f817d1f39568641b8886a5570a3414586892555567e0a78136ab3b12fc2a3520ba3f63d1c28748af8dfe1994aca88af2aaa482aacdc2c328ae0ccaaccc08f0515565e30985aa8b7f52442df920aab2b563c03d83f903c216aaac9c8a32b2312fc44a558f8b6252240f0558d8cc61a0420787fb08d64ffc028844ca4a71a24929558b84820da41994f0d881e198c3fd93ff089d3b3e76795891e1918a6202862910fe49e442a889aab13022405547ef83da0bbc13992050fdd561e87382591f51561650a88770b32094434a542d8d0e0a34a1685caab0702f4236558181220cc2abfcb7d1bfe027c66d557d852e1ab2253c6530dde1662250c4a7094155ee1a0833f160555e6a2b93f0aaef176c9d5d3ab102d528e11c86772945506e337864b102e176ca0d55758caa160c0ee8231068621e43e49198a4ef07b493b85d50b75409e813902aaae71bdc2ed9560a8af00840128174a89b513434a541d8cae1bdc2ed9561283a4d7a7c5c09f06863e2a045c0ab0116515aab8c5db2add3bae32585d31dd6558aab7c35b2ac24e669cc8816aadb0d14118829b23423c7cab5c7d111794bde97b876a99ff12ac67f5569988e15ac73355638ba616ea98dc2b906724c6aa18c2b9066e50c2ab0c2fd0e161ca2aa6c2292a994e0e2c69382a69b1d2c9a650bb8e9642eaaafc64d2ac1556e326955ea9a70f64a6941f187be07c21c8c04d072112d638884b4aa8b199caad553f80e2046aa61c3e72a7d4c3e378930e8f07063ca6147378f061cda097c06b025d4d0607e934090eb1c5443a53b18c3e4ec2460c0791181544615f9562a8eb19bca3a52a780924a9aa82c0d92a21531606c94c48b7f087c2df54cf87da533a131c14104c54ede06a93b6a7cf08ac9f353f981c64fe2974c71925d153261f9954488770ff421d53ed87fa4fb22dec3f30b794f0611293c0a94f0fe4a645449843e5412a0fc64b283d0ed633a83b4a7b7197ca2440b581aa02d299fc22103c94ace38692b29127193499f488d8e1a224a442c13d11191f6638688848543035c15093db0fb1000601f800080a30fb402840e181c2529aab3c3f710b541b61f7906c84eb18bc13a5201839248028fec3ed23f9559634480c7052912d61a984b5241d558e11a8353062d55869859474aabf4bdca3a4847828a211a1d3c5ff074d5576a7c85c8aab717aca248439235d4a2630d86490c3a556c7368cd30cb619743288e751bee39c437f875f066a0d2c7308dc316ea0ae40b3831d1002200c93a88570a8e1aec2628e550ad238c43408493081e51cc352846b251239baaadc65719a55566940831c8c2f185c30e93aeaaaf0ffc29f4179844e05e2aaac22103c1554e44a87eb05dd54661d49519075955461f380df0ee1553e07680acaa9b4a1c30945a789da15d4aa685a70a4155362768457076d552e02081410f01552637e85aaaa8f090c1448092aa8b170c1e755438c6211c2aa0c5290a0d4eb61fc93acaa7f15d422d8488aa0f541c08e553d81d64772418c831091109fe010827f2995167e31d864508e910ee21d859f0761474e11491d2812f025c04a8646aa7703c425c45bd8b7a11941e753c383924f0aa9cc0e7096154de340840f2a6b198c32352a782964a9a94ac2bf05ea4a5418b55338cc6103c3fd827b84f654c6072889caa5f100c2115225a44a1a5aa96c6fb2559) (ReplayFast.packedGroup 6 0x551496f4a338dd60b841718661146528de2c188270d8a218493c88b5286232ea0b9c02502e528ce18284bf1d3e2e3c19c81171d4233a2182c68b05c61bac9ef8569146628dc725830519954f7e17182bf0e0a1bac74f8b8f05fa160c19c8f3d822e209cb65431598b22e3c0bb854d02be42a2171c3151bc219cc6b082e306b6347c1ae8c0f05c21bac6e98f3d1bc6175c3f5888b0ad236e434480c727be191420782911b5a0a5c3278694a7bf494c65584770ca21a4a79ec66105561a0c05d86ab092659623f5c5d70e164854432960505ca1ca205dc66105561a0c35386ab01765b4c1fe80c709610c566b082e306b6347c1ae8c0f062a36e45448736862b15a46e942e39ac21c2c37583151bc6205c46388c5118649d443287eb1bc21614b00960505c656446e947eb902e23143f58d610dd6374c2b58c0f0ad236e49b18a890ba255bc68f4a89818e4f7a3f5c6eb0e4214d46e584bd0a2a3cfcb2043159ac21c2c17086eb05fa0adc6e984bf0e6e0c546f085850fc2554c2b48d1f03d636e4155856b0516031c60743159ba612fc38e85691b724d8ca3985f50bd636b41d88ddf062a0e6c79e40bb80e602ec96247e19ac20adc17e870b0dd607b493b82ef1bbe1fac8eb87e1066a592416d47698cc21bfcaae43159ac20adc17e870b0dd650ecaa9886103d659dc54442e1acbe0b8437583531b42363c25f835506ae15a46868bf90ace1da46bd96911b0a031c45c88b711624f7c43b884f1b364d5c18a959d2b86186c2008d6f24a6124c23b945d1b395a46b488b2cacb722e445b927510ca5b5a92ec49324b90b8639b8d612cbe0d6c68f835d181e379c38586eb1ba6596c25f8769018e4f7c6f085852db2378c32685d70e9e22dc432933905c21ca2b6cc68905561fec1488dad045e101432c923b24814f7e34493630796470c2cf846d081e0a441fe82ab27bd5b5eb0082e52c0904c60989556ad370d04b4d9690adab21c4b69c28b043e4b12b68c34525ed1c8e32f8722ad9f19bcaaf4ffb82ce3fec18f568f9ba60afc6c7541f8dd6176ca0f5271846a0cfcb479271062d5b3692f811f058a0cb2b65c7df05b55b262e89560ab93100cae452b98dd64ae2b63c21f03fd5b160f69604ad870bf489e53a5912a225c46188b7274916de2eb85b6ad83210427056ad865a523492f96acad2b1744b4a48258cae2092b5fc2ab093d5636249958cab9f0cf411a86512b9d5af6325829b26be3c167828f1ead770ae416f56b987de12e2b5bc1e7234d5ad608b82b92d6707749af96b19e2a0b7ab57ccab23b236b29dfc2b9046a077418e93bf05bd55f604f839b0cae285441687cd116a10acae585d108ee55f2b56c1e72d5707741a190149d430ae411a865703ba0b7c3f28a150f9a1664b4b8f1f0ba23a8414b8f5aad530aac92c549d82be46ac9f0d49d03111eee04f87bb031510be15586830d5610e421785b127c2563ab53c2b90e0a4ebe1aa867b04724eba542c15f06ae2a143b552998dd612f428a882725315a8e2ed864b0e0a1bacb5156a58536506ab51c8c7118a5a8450a88650b320b243944305866e0c12b50c5db0b061c1437588c7118a2854432941f112d178e063868924a6191414845e18b0a19cca234305857208d438285830cae077443e86c5142a1f343f4927926be3c7c13082d9062e178c2f080db060a0d5495d569f8cc21d8a408d1c110c11db6461919b28611c8e2f586a6873f1db4408839e8c4f12fc08b86eb0572059c19c87230a8e189c3118a1b06395a760c68f0aa74b4e943a7569b916218348e09450ad331d3c3a9865b068e2c22b4bc5d526bd5a565b3936317395a4e3399244a62b159c627488190a21dd498a959c8e470ae4375885310b2215c41e87e324f2138416d831d0e461894440569186821d4ab47c33f26e95a36325887eab2f0784aca9596ad175654b17807ca9471614a51568981c6032ab43d15722b61c9489d45ab8dfe16aab42c6610eb95a0e1fa846aad03582c3ff567f87961c74342948aacfb0f2ca45567b8cf64bdab3cd1d91d3d557633f955cacef17442f588b51bbd1fb640b87ed2be559d62f59362aabb17acaae91aeace715bc7415671a0c2461426c9172acdf19ec3b5566d9162183440b42818d1259341408f42acd719bc32692f6a45748ac45856678ffe599ab34d3b10d8a225c93c9667918a5142b32d2470f7a230a9d8c6252761598e08b9060acc359742b8856b1c81597e2a7916aacbb31642b48c32a4ab1a0c92a565b9ba659662b48db8acaf455c8a884d9208959565e4856b19d1029603f80d501492a3e54785691471594e1fb853eaca30fcc283564f8a12141c26683ce8ceb16142038674ac9b54cc24f564b8ad228d2140c49f05021feab24c1171685591e08b9044ac8b045cb21d14502a64182b20d35d1ac158fea2788b6ac7b3fac0ce907a9e1b124c786563b892658e6207844cac6f0fd41d8410b812e042aaf6d55707fe57b2ac9c6eb1bbe3584ab982b70b061c2cac9543b8e1650eab1ac3f7076158ce23b846cac631bfc33285b0ac5f00f401d85b0913b038c44e562d8ba24d8ab15c1eb151158a624d9252a6af16149ab56278fd222f2aefc8b1109e570c25f88b7107a22e441695df26e5474615f86f123a158961f5884aab9f573c18e562382ce151ab10c6f1097a57728e8c4bd23a1)) (q (ReplayFast.packedGroup 6 0x1534b4f92df066a1f1c29ccb432d5e377a204c5ef1b950dbe05d836f08120d9477e80bb069e1bacb678ea30ad631a2204c36f01760d3c2048de717463b2c40b88c323361da467e44098dd602ec1a7870b06de102415f861886df02ec29c836506c60dbc37587650ea63bf23b2c70b1162183476196491a891d4e920919f197514e63b28ea706de1c2c05d834f0dd614e4458860d23822e3c6e9968f115d14e6920875316aa0d046d6436f8e1602ec1a786eb06de271c1b183652c5614e45d1816118d9271e1b787658e1602ec37589c71bce1d944fe49c7897e0d3c205856b057e303c1b38ec686df3a9c05d836f06c61c2c3758d451d86230c3ba919f19d10dbe4e380bb1a960dbc24f836718b215c47204d4b9a96271e3858dd31d4e5a3c4e349c38c2e270a763cd1f1d86230c3ba919f1955352e05d83671ba63a9c62c854f171e05dc1a0815f2149323608b833905b528d611c82bf0e161bac25e88970ffe218c18b817f2531271e6a28b8f06824eba4e1d2f70c423c6a457c34128a12206340964c8f771c74b3e4539897e220420585450ad65954360853917c11c8e33f87228ecb0afc38580bb069e1bac753969d097e59946368ec706ce354476188c5112e160c76085eb26c61d1a30cd6cf081610ce25f8ea288174e9430c861f24561d3a204d6cf1bc50e7e19b87c6859319bcaad42bd8bb6561215dc7e305b102ee21980bb057636841a58b2d022e5b345968c9b0686411215dc74d0866270c4e380bb0dd61c146c784bf0ad235ec2b5856717f23614596854f068e045c99988b9116e22f450a9275107a138427185110a3a0b246cd85850ce64d5c15d82bd1936196cb4b87651a1a08c443f87bb081610241cf47658482559490d81eb055658146ce42c990ca4d8c38e868507962a242e785d10a0e4f0c39491cb203a3bcc16488968b7f0bf49be44338e4202ecacb96770696523451a86ff0cca1d94219832f065a18ec12386d7058a1534b1783a52c8510ce05d9597069628d43b28d4b056a15340ae80bb06965b343909677146a10cc457870b0dd632340b89545102e230c2df8ebd90a212fc2a386232b21352e05d9597069628d43b2832b048e1534646c0bb06965b343909677146a10cc45786650dfe58bca4683a51a9632342dfc5bf19d1323637584bf1919352e3858ec3102e2674aa2816f005532360ae88c5118621442a3862326b916fe5c785bf1a8922be67c8b9f1a9a16fe1a1811706b64102219c34b291a1d943a5824124ae4bf4162854d0cca1bfcac795950b1610cc3238687115e16fcacc955c946b02ecb3b834b2d9a28d405d948d03ce3af49ef8c8d283a352a9efc70b06b63b0cb518b9b2d3233d251ac0bb069652340f3967724ae4bf40ae925f056a1b7c1628ebd146a597c9ef8cf52b6232ea9efc6eb27be570cad8885317361f8c08b82fd06860b6a9efd41d1c3128d6120874b0cd2597c2b593df02e215a451a86470d12392ca0e8cca946b103c2088a39146a00aab4cc1170686410275eccf9173e469c75e567786965234330875f23ae46e436781e704820cb492f967706b65a468a69681a1ce0b5c8265677991a352ca0c81172d59597e74f8ea3283a33a2b24c56b17c1591617e82b7068e4deab21d6452ab9565eacb854f22d65924b21906105ce472c8445649ac92045c5d156498a9e3d7425f86eb2d324d7445b5645ac2e00aab15c8811e15582e1e38392910315ac4408be111863b0aacbc54f171e0bf4b22556f9d86205c6a6555d8cce58bcacb83a500ca00aaaa9c117209955161ae835b17c153461298fb2a8bb055c0e153df98d23194a0e8bc8a76300f401b8450a45f14fc2854f3f8e3a58aa761c35b2cdd0b8e8d794f9245d02ee05d82e31b1e2cb4726c7050c4d02ee17180bb05c30cd43e340bb85c2475c05d45ef86721f1a05dc2e3057e17bc1a988172d42230c337870501761bac74f95910c4a22640b383148bdf02ec1718ea30ad631a41a982bf05c21d2479f858b0dfe1994b328ec30ad2159c7268e910d0a2a2438e9363079617bca4585cf00524f0c0e791f70b613cfe05d86eb05c61c147518ebd097e0afc2c1889710a61ffc1a98ffb173d33de3b68816946f045cb5947c785fa0d4c15f87052cce4ec4b054769867a5442217ccf9060a33d218acb9f17360c16b50881681770b8c38287c70e0a0b843b4866105c61d2437582bf06a602ec37f91d725be0cd42a682fd1e7e162c21740bb85c60d4c15f870505c21da433086eb060a33dc43880bb0ba20c5425f856b146e3192182c2e306a61c1439082e10ed2198417e8cf705561a0c438849f0d5650fc18284a3097e534474f8ce903ba434279fcf3f0ffe50c48278c8c9e7f1f8c65682db05de045c5ce81ed16393cae11a84b499ef0bf415f8cf71d7633d46a594311d4307b43ff8cad05dd33de17e82bf0b0628cca1883372d0128ce67b927719191da617187050ed21f1e6c7862716591da617087690dfe4b7caa2854c8ed31da43f882e306a60afc38286eb0f8e4f7c44b87ff286222ae2b38ce08fe312fc25e8e828f8f1c8429a85831e7e1454746476985c60d4c15f87050cfe1bac390871d0ed24d8c1e585d10b9e07ac17e82ef0fe222ac39685110a0a141c25d87c71e551da638e82e114661da418284bf1d3e33a470691d9171d28ce1708a330dfe) (q (ReplayFast.packedGroup 6 0x1294355527190a6216444b92790c4a0c7292ec49308d53cfe2a791849e430a5cae54f0b8cca58ba779c5eb0b593b0e3be91989d6701d498b4e81818e470a4c6c66d0bae263266ac7ff06392636a25898c93230afc790485184720c5a3f0c71d1de516ae733855b1ce10eae66a8eca85830e241d542bd86a61c2c15e82c10ae616ac3f0924710a2156c4c885611e163acc5448e8a8fc30af416085ab1186466c2ad87e09a7b19bc3494cf3a6c6314266ac55b1d6d32f62ad8e6a90a33b0c2ad8d488b573cfc2d5834110a22c1a4b1c55b172121462ad82c08f77156c5ca42c185820d4c3dd88171186466c15e885119fa1da45d148518f760b041a986e712c60b22180c14129350bd6021804105e90b860b3952485830d4c3dd82bd05c21c2c15f830f197a1bac160856b0602102c4284cbd86a6205c461919b197a1b9cabd82c8997b33743b48b7e92c70d042d58b088f8f15a45b347bb8f761f1c1a9870b057e1bac205896296170d045b947c7857a0b8418782c10f771eec15e8cdd2af63cfa3ddcb0b0f8e16ac15e89631cea3a045bf8e0102ce129433187bb2d5234f2585c7c7083216ac15e82e10aa62c2c5bf833d22b12c2e2d58963857a0d4c38582bf017615ac1808851837a2bda3e3c5ab057a0b8418782c11cd516ae19f8f3e88131bb4ab0439f8ad631921b5d36723310c1611a865110fd0af618282bd05c20dac1cf855b16e90e7e1a981670f76156c69b8339229a15ac2d5436b860a0b841a98b7305fa0ce49c34305857a02ec2ad839f160e0af405d851b19e50c060b38408857b0b841a9870b0ae6481c8eb836b102e23144328305057a334465a896312be33543749577285639fc2b3830105fe121624084850b8d0af61a988171186466c34582bf046a194415e8769063e2b9c0b48b72860b0d4c40b88c310a20b848eb9207057e0c143e38ceb161657c465e47c786a60afc18288171186466c11a8769063e2e440b48773837a2bba1b5c2e10e160dac3e38cd906a60afc3b99568a45715ac5ca51bb82be317a3e3c9870f8d0dae17091bb24560dac6688b0302ce0ce4853436b837a0daa915c1bd073e1f1c19c8b070ad62b6a8ddc30f037a05da73fc6e928b133ce1a9870b057e0bf437683390e562194b33436b85c21d7c37283530e160afc18783372cce4534432836b2d923a9a15ec2e106a61c2c15f82350ee619bc40b84b5118e0cf45bb86e905791dce5bd833d275e45341b38d3a88131bac25f840883bf1dcc0ef4987866e0ce458745ab86ce3102170c33505c23cfc2d589870ab633ca4c3c33505c23cfc38582bf275e15cc2d58235096a19cc33c85610ab6261c7858e8b1a922a247594e5f8ade3a2a3a9c4a50ea513a604f865d23750b862d582e1066a3cfc73a84e91d0219bc25a823519b913a62d582e1066a1c2c15f93af1e7e34f41a9966710ca0aac66e8235096a19cc33c8e7f1c6a1c8c24d90131cfa1ab431886e90ba24c04b34872709d2397a79fc70b0dce10ba69cc661202516ae37685aa95130d9c54445ab866a0d4c15f870b2cce21943f193af05c20bf4ab082d90ba207542d5921f06a634e466a957319b134e667b81dd1cf116ae0ea86611d4e16ac69c4f1b82ce570277ed36319d93bce1e5850e9d8f1a0492e4ea78cc221c2720c2351c812d8e2b48b6e8b7f16fc2b3856d16c916fe5c0856916c510be15f83530c2e1d4421785be9c8319bc25a4d4b8c6218e43534a35a606200a457c07300e20c323a9c6632d510b0605d88af05823724310c56f0c410b063a98ddd0582376437581bd181a32a45a08ddd0cb60d2492591590ae2375c2a994731b6d28ce25286ac915f1c2c05d86eb115e0afc1a9969b24e22c1a4fec585279616ea4e3c5f50e3a19fc1e285c8915f22bc0de8c62915f2e640c6815f02ee429c19e8cf28fc333cc3b48b9889bb160c1cd84dc8f7719eca904765837a302a160c2c10ea70d74310c1bd181916261d996330d2d0b0637596ce85031624160882681770a046c78b2d050202ec38286271ac20d942b58bf88bdf08c414d95ca862b21943758583062916fe30b92f6881712fc205442f916218848e0920e88135764af28ffa86df1bacb224315a83e225a140c36f05020d2c8eb8409056e0c52204c36f05020d2c05d83652af20d8c385834f0ea60adc08b842f0b064a6415b82fd03ce17bc2df840919c21a043dd45ef86865aac0ee8153219d10be632856b1d3d0c561408315022e0bf405d8363069e1bac3f088c50fc60b6c1a1842e862b02ec1a782b7062916fe5e48571199510263858a3319e90a061b7870b01760a042df82bf0eca0d9c2f780bb069e2c7418a8409275d1f86385956e8b7f0a041b780bb069e378c40b88c50fc616fc6e991d72b2516fe5a186eb066a16fa3b2c0bb069e1bac30c82bf0ea60bf419c811705b61f7c8e0931b2652059c62c4753971e15ac5764619981e15ac6e94409866a475a140c70b01760d3c375872105020d9c3b28ec3118a219430c85350fe21d4c20485151eae28d4b2046198e160dbc05d828106ce1d9476188c510ca32b43f08619057e0ce49d746198dd65b2430c47e181760d3c3758b43171e0afcb3285692d2a55823b2cd1f0bde2c723a9cb8305fa569230cc70b01760d3c68f87e105fa0adc6f08f3f05dd0a061b7874901760d3c1b596610502) (ReplayFast.packedGroup 6 0x3ad2170c2b905c13d062ad8aac98f747f42834aad9e8231ec2b58eb48cef19dc5564f41837a022a79ec33f046a0d54358c67b0d613bc625f86f91e793b3632d96d09d4b0d4c8e84ea1822e4142739c0c925aa4cda6f2c2b9022e367e9f0831c8117022c7524ba1897a1c3cb3443218e2a3a82045cd9f0e22022c6f28353057e39cc25f832110ae2e840b38ffb0a8e1ffc37c95e29d9312fc97d45a18b1a1c741e586850fc21b8c2e794010b413b1620b80c308e93afe19c816726253a4e2c1968c9c9f160c329923b23bd33ee4588754885733ec2158ba09c3f3bc418e442b9b3e022c6f281670cb60cfc11a918f24f222f43aa44258856186c2124d4f8b1a162c3084ab58cb25832558d2e11dbe4d42358cf4f0d621adc8ce46b18ed61ac47a748c986a651d2190c08b1bca57041908ec911925b6491048638c9a1d42412c71128a10c8667d88031d4a0c8475f88251d9a022c6f28ba1067e196c11a88031176059c3a886b7063920960458de523ae0cd415c8ba119f6059c9864321864222ec434808b1bca209470f8cfb15623b3419f886295633a9c2e8935e90c7195491448259d4a0c84155808b1bca127c72784070cf233ec2c1823510490c866a78ea5011637946cf88030642218a556c351132207b455a82728a87087492d432182ce2e82045caad2dba0c842a192571a9e367c76281ed27e208040458cfb15624402520d215148131ae115830c83cb08940f24aadadba2ab475f83210a864fc40458cfb065a0cbc36b863b291e077486d8ab186862e82556c3210a86495c5588aad2dba4fc4196832f0d9e1b5c16286330c76091cac7948b071200aa2c4c2c3048a0cca2a1c34b1d9a33ec8d088b10c1a150c1b1963a8a870d2c7668cfb234222c4306963b06963b3467d91a1116e1bcc190808b04820ccc6cf82b521563d0438888970a863a92190c3210b122e82190cba1011633ec76683490a9e45ac19091588b13022c67d834b23ae39cc92f8ebf0686045c82096ab06ca515c0f3408b811631ac1ae8d9e8117022c6cf834f06b6353c12096431c9e559490d821b231a2a2474985671d49022e7528d9f01163b3467d91a1117221dc93a865b069e4cbc35d84c51d260d6c6a782410ad2393c54480c72aca486c76281eb052e0aac33992450b123b22997c08b1d9a2e843888cfb234222c4427865b265e188c2a3815d06b6562c6a7408b8116353c1ad8d9e81170d3c1a5948d19f62ac455682412582495c6cf86cf058a0d746358171174200ac1a196e11c3e022c04f854d1f455b865d08cfb074a39cc9c796b71d7d5b7e37c811705bd4e3e08f925f271d4b8e32c92e2adbb0d94635856b1d495b6e044802aadb31c446cf51f1892a47c2605cc0b057a2fd292ec40f24b95b5e15e8d82ad97303415e8bf6ad930fcc1e756c182be0c729d0c65327424c22b57c8b725c155f6118957cad5b191422456a3a252165486654cba996029aa94c1a52a515a8615e8d6cad3b0d7468253998e0a4e62b4dc35517d55a666bc82bd1b6d4c3e28a839b25c24bb498756978ab6360a9ccd3991cfd5a566e182bd1afd394e7298c3f0ace30f2729c56b0ade394ab49c68108d55a3e1aa941a84bf037c06e825e9bbb377415e8d96acfb146c05d567786be300ab32c35f06b62b7ab2fc2bd166d595615e8c029a7719bc33d8d3aac93156c5cb56458e1e2e2aabed3772afa22e2217c33f085d590e2b48ea4ac83447c7f4826d220558ee6a7924f1b3d58ce2a985809a4b34541a98d24aafb0d24abe51118736194c9b995df0ea206040c195c322225882b15c55d1891588625f839b09c53cce79990daabfb1b34363850eabcb0e6cafe9350abb30afc50d920eab830d4c6cf55b18ba631daad2c56b18910ed62e983b48a27144c897559b8ad631caaccc711085d565e1b28c24a81f1934a074131a6c6517c09887e0a8d31a14a345209ab8648249705595808a010c9d255938aca316a1e3c3c70a1d561615e8d90a5a34b4497052db8e0e4b6c446557b8e0e19342eb946aa8c71934b0294630e9d55ce5f5829b17a155be5a082bd1655558603c80770c1e1d123bfc5fd0d59179e3bf85e6a9e311ac93fc3f107a1375e11f828c8b53197c2fe94e51e5e16a4352927f0e7d304e1fe94f08f83304c6eb81bd0f81225615b86f9112955760ac807d07e20fec2364c13982615ac6eb555b873645d26f0c3c108d91f062ad8de084f3086c0e7827903f100263d287c10011551603f80b0aa4b1064a7c5521827604d438d9400a9871bec3ae549ba25e40d426c9128a8e70b1419944fb89f611b2a37c023004256b2a2cc29704b5512e45a839b2bf9472604f865d239150beb6087e68f6702acac482470661169e1ee85a6801b00343d9816aa857198cac586df2506495215dd1a1068a077415d88b6a623090498846758cea22c2253c4a71dbe4c2294cc6632531507e202887ea7cf487ca4885caa4ab1d2c92a43a58cce0e929efc2452b354f2e06c94c2825f018c09753518dea4d429d2c70d2d254e1e331963a916b1bd445a535f8cae4d7a9bec04727cd4d768f6807d008e11b2165c6ed05954cbe379932ea6af01cc30a4f198cae4d7c0ee8f18a6530e6cb54887108ee1744a97944111693a8615f8ea113214c5e626962118b94c0e11c942ea6031294227844b27ae1044a80946ea533))))) (q (q (q (ReplayFast.packedGroup 6 0x481c4774a4d80d600e401d806f0a7e59f480d90df05a643524f2ca05069607744f288e9057a23924f2c34b140a00e401d8a4d2a3a2792526c34b066a434c008800f007629340bd81672125434e15c86e90e0a195c08b86272d6617442ed8ea7153d281653386f503ba434c1a5890d140a045cb968aa2a1a7434c1a1890ca1a7299c01c803b2e72405281dc9472e7a5cfc81d897f23b2243281dd73d073601ac01c803b007a01b488a894d057a254c1a5830d05fa40ec86982d7226d4456b9e911523b2239288ad73d073601ac036830d007600f417e9114ae7f251cb9e8f0b00d601b456089cb061a25cc17e8903007200dc04f81171ee944560ee90d29f3700dc01d803d21a63e6c1299114ae7b299cb9dc9b7057a27947858a590696258497e941d0d9e1d7c5315739822e24327bcc09f022e3de2b9bc39b03ba43aa4a3ca6d2c9601b4035830d0072251c81f52b180824ac2b9ac1dd094d27a69b189e9057a26ea503ca0723255cce2ad8a7085770adc17e82baae63197c2d8572bae561142568c58315a13e2e0ee8f8aae5f1744b75572d8686059c9df572b881e12dab94c0c70b3e5592b93c9db057a2822b92d721057a5c8e4fb8f0b14115c864e58f0b13b55c7e2e885af14b15c76329865b12e5592e4ed82fd15b13d3e0de83671512478cab286451e9e12e49294ff18b0621e43e48f1e94a729342ad8a52945f592c5468563145d2a9e37a8ff09487290c2b48aa6a88b19540ee9444ac5f00ec01e86672c5d592e2ad964a9e0b4d7c19b8f04ac5f58bc2d686fd0c254b460ee90ec914b4b44452571b8736464ab8cc64d2495583e2b589289e171bfc78547d78fae50c2518c5290df6583c3a04931923e15ac2b88a30923f247c2b48930925324bc2b38928a77b0e1402e8823277a0eda160c3ed05815c5e0b782c52b1552ee07383ef08ce52ec1e75493805e00fca4952bb8d220fa495d5715832a3ca2b88d54316e9597eb2f8bb6ae175c44b8549fd8e2a27f2b89d70f167d5c465a0856b037a2b82b87c56716815c3623b8580849b093443c570b96865c262ad8b40ae0f2d0c2ab8b409e4713d40944ee186f60cac0bb4edb9dc23b6c06c8f22a68f00dc2c8858f268d5c160a881c2a9bf0c4c590405380a6015ca6f8128ac2b0e141db5567ac2a049aa6fc7a7103e0edaa57c3df24c14e868d694aea46708ac8d94f59809248ca7a9c6f72d653d361f38489252214827a4cb29057a2cfa7a2c0fb06010ebe7a293a11e923d7cab386d30c6a18f436e858b00a214142358f4d1ea63d6422b83aea7433d14ab38f452742537c7a4cf491e89537e31a862d29bd5c0e3528bb2adeb11542b1966094ff5bd453f56d98c6a18f423854df8d4a41ac5d953a18b16163ca804f4987ea216a783c4bd09c53c0e345860e9dcf49ec75a8e3f9ec65b647a943af89da15d41d74e39a35a2212556c6ef27410ebe7a28ee72ace38e41d78e3f155a0d246634e3d9c7a13b42778f029c7b3d2427a8f069c77052ca6f4aad8c6a162c316858d1c7638f471f86530dde1d4445c8a150b2e17442e985d50d4a41ac55655e380920414af1570182b2070ab7fc0e903854ed60d181c281434ed40505471a8e205b2b7ec6d30dba0124026850a930b0bb44c25347808e4d1ab7dc37b2db90a8613782a0a46703f491951cf8c5a5bea3fbc13f05d2473c18387c30fed5bee365875cadf303b421f80acadc310fc2a656db8a4259f429255e38b22163c01b96daa39f082417481ee9e8718d431696e11e86473c3534f439e8618b443896a9043e578a7a1c6d30d965bdc7a141af835e0cca7a1cf430e7d5bc6023804b05295af631a863f0b1616347a1828d0556182c369858b0b1a1b2cb5e873ea51b5bc402586350c7e0da494696f18dbe5bc253ec2bf14f93d0e2c685911e4b087c0fe4f1d9e3a3c947a143af8b16163c36592ad075d3b9e2c5858f1dcd5bd6b7a8f62aa57194c377952b26115bde2c6859129295bd678e85b51e995bc6b78958aade73d8c7a285951e2d5bc60b7817124653c961358f24addf08ac369858b0b1a1b2c9638ed72dc95bb63e88260add74d7c4089430add303ac00bc017014d5b9e11595e2adcb18d431686aa9fa33f4477c41fb843e07eab70c58d0b225b82b71c81b076d5b8615782ab03f55b7636986cb0e813b4e78b8f2504a63b4a798cf171e620b5477c51cf843e473ab64c58d0b1e5b22b6cc6911e494cfe2c58591267d5b4615c86f7046a077478f914705b15af63a083ff232d5a361ff860eac870b4c16a90e0ac773accb13c3fb096d583611896bcabc70ff46a755c18c6618ec353557ba09a40d41378fbca5170fec94555438176022aa8ec11703ba4082a89d12d21de094c7d654eb8c56550aa6dc0bb14a553461a1890ea91f00dc01d90f129a244c2a45c3f92a395146b3e872aa803181c304807ca7c318aca7553b19ff2117c8bc532f8dce55ea932c681009a011c2079264a6273eb4857817d20b54c361f883fb08d54bee2f99618a5ab0d1c4315245868e4cccb1382dea47700eca6d43cd87e2145c27e80270799482e90585612453159c751520b9d22156c74351d180920134287519d856e0bf4a27518f8dae482a750c39b1d41440622d93b69ff70134a894f4f8c8a18cc9d84f418ab615946304a35867a027c51a91a889bb1bd426e4eb59e82) (ReplayFast.packedGroup 6 0x2a7c51d88ef0a9528ee51b8a9f0556523c4b548ef8cf21d344778122946f15cc5178a370cf21d342b98a3b0a961a2c035806900da01bc7a781ae947719e413e940f117221dc326866f0ae61d3401b803d081e28dc1b380c7147611dc34b82970b8a153c2284a3bab7228de2b2855b125d287e337835d2abd286608b88e49413271424189b093db0e6c4a345af8dfa16ba4d7c123135e2af450f86fd14bd26be33c874d024600f425680150cc62862477c663002919e633c898111de2b1413e80390076547448748ef8cf2048c37e8a5f144a260413e8039006e282448746798cf209f40918f0b0df60d2c8ca866911de29dc51d8a1891df19e409186fb06964654334875f24ae09f4008800f11de0e6c4d7897b14fa06f40ba49af84fa0d2c09186fb232a19a4477827d073600ec01e92d091df00e401d8957234e23ba33cc27d0cf25c8c2c186f512a607744d78711056e23a41a1811705be1f7c41384bf13d919e633c894d0cf209f4b9088e50dea045cb9689be90231bd432b96b48edb1be432b8a368cf3048c3b6867910222604a36897a902309f453186f50b061c4401c803b046a29c419b81dd2bb2204426b901494e309f4091803b007a1bec8ca875f0cd2287c19b81dd07364372531c12312463c2c37d875f157919e63b6835302460cd4531951124f2232c53889231e162af433c9247157529c619a95110ffe0afc1a9871104fa048c2c186f5112e12fc5388ad5002a198c512839b102129c654f972f1d4d298e3b6827d006e00f44c08a7712f63a9c2e88a7110c222d44ab887ba70e21ea3b6ca6304fa00e4008800f0eda23740bd896b022e0ce40b3900894fb255c3458069007a01bc4b784b9090645c23b6c8c906a61db2531c3350cde298c7958a7793023c2c4b94a63866a048c5318a771c822604a968ac694ef19bc795895694c70cd41a9827d07362044538886114c529c613e86f50b060afc38891c1104e544425f896a94c7048c13e839b007200f48c988b511ba17442e9811712ee411c38c836d237d20464c095111022464a217c711085d297e01d803d0cce16c2529c5d1149b19bc34a4a478cc2530a51dc903145300e401b8a09822e027c7be49f78df21c4415b882709ae0b7a4f2c353067e29f24a3d1a11dbe464a494c1eb2055248e01e8ac5095a2b52479c12313ee2af451d836305564bec2f9829108ce1ab213ec27d024601ac034803b007a01b403789b714b23c2c25686fd2b4e29b453185af0b62478c326866f0ba218ac319896123420d1437988b9059221dc1a7926e84fb09f45298123261229b4a968a0f11e6258401b803b013e07747c746798be63a9a215c6ef248109f652988b10c1a26dc388827d0ed60d740de892284fb048c335866f0cf219cc5318a2914be40ac2f9849b0d4a1ab4318827d08e10aee494960f0ade29c20d7c1af2e6629da0d7c5610ace2a32091c94708561b9c4f28123035e0aec4db49e9806e00f417941af835e048c4f28947085600dc01e91a103ba22e45588a1513624d7c2ed89d305e74e1c4df8569136506be2158123128e1c144f2858323420d1417e82b72c7d048e4f2894708561b9c382806b007a01b452688b710ca0c340918a5913960bf41a282f30e55048e52688b1238222dc432894713ca10ac373870502460af44db943106ae24640d785d10e4e06f4b3e41af824610ac15e8a09139e0c3c4df85690ace27a44d94123949a22dc4328cad1412251c21586e7007600f40d785af0b5a1b1c36686cf0c5618cc32f86670246293445d87b9116e21944f2894708561b9c3828345148e1cac17e89af13620d8c199815d26ca2392523c94713ca0d14036806b061a293445c882d116e282421586e70e0a00f428a82f3139e26ec4e989b126c626cc91688e485e71f8c17e82b7289e0b6c26c8f2c82471c144db8a5f0b960bf415b81eb0e560bcc288812309de142452341af949a22dc432894708561b9c38285d10e4e06bc28a8409136d06be52688b710ca251c21586e70e0a174439385110e5222e443b8a0913ca196c035801305fa26bc4e789bb04820d8c34385eb0e3a274c3378695285a0a5ca24829123f6141c0d78938949b251c4f2865b268a10aa504c94713ca196c21586e72616251c4f2865b08561b9c3a789470856491c1a7806900da01ac03785b323c6279438288b71412175c5268abd13961a0c15582bd051a09044fb4a09916e219445c9275128e10ac92386e70e0a1ca44468a0905ca15c42b18919037a536a526c585007600f42e885d70b5a197c4e98a63068a4672504c8b710ca22e493a89470856491c1a7806900da01ac03785b323c61b9c38280110e521c9c3ec888d0a220ecc27682e5137626cc2839729026927964b089470856237499988b70fc60dbc4a64943868e2372215caa3128e156c215856b037a250a4a3c9e512fe251c4f2903b12ae25843348705141209041b1926c941325ac4a9862711b927964f28ad92076289401b803d149a28243a582411526290e9c38a42952701b403789db15aa5074562962f0cce47e45214a4d861e5c9a502c7112bb12796785903b13ca29645608705140a0d2c48189f70c4e2a4a502d03b13ca3c2c5608a190cd25c941208363237127964f28a05007200ec52696ab022e5cea526c8f313ca406c0ee8a0500d601b41868a4ca037)) (q (ReplayFast.packedGroup 6 0x94c53681171ef90b3e12b8015121e0bcc01b803b007a3e3c04f8a431449095e00982f30246005401c80370226095c1298fa51efa0d2c0ee82d52e463e7c1aa836d1f51095e17980130226048c118803700763e3c12b8011807643941a58f0b024619ec007890311d20b3c1aa82b90d7a10ac37d87030ff9003e1a5803700763e3c01c90210022003c0be817b21250b3e09188e92d4e2432089c03700764732009c013066a044ca36806b00da107418682ce883b00e401d82d105a64082167c0390076436416b903e8227005400994d105e5004e09182f304621a2c00a8013059e248c5628113083a2b3a26bc039121e045c1bc903488570ae49d7441d802a2b64382867b13b6592c1ad82b70fdd0b3e179803b03ba0b3c1be90cc859f00ec872401385e600e401d803d1e16004ca36875f1e6e439482291510dca07745608a5905aa0b3c38284d909ae4e8a009c1230cf60bcc1188f0b002a0d2c009972306aa50c415c8801275e4814382870d04e62b044948aba8027048c33d82f304620d2c01b803b007a195c009842b03ba3fc47c7841d21d9004e0068013001e0bcc091867b046219841a582490e92195c01b803b007a07747f890cd1e2e1004a41844c8857048c118867b13be3c7c1aa86bd0f91102e374803b1f3643142ca872885e70bcc4bf8705002a29dc2c1827d118625844b584bf112a2532179c2f3002a51b44c042f3802a26043308335024619ec1a5895306aa08e415c904f275e2004382870d240a25fc81389768577254c11c84b51299048e006898f001a2524006801513563c2c4cf8039007654744704015824600541a282bb0cce0bca00ac0150c9a19bc0068949129a2584388835b0de2250c97b42f3801a01ac034806d00de0bcc4c789830de6238c4cf82b7022e077492242f3802a0bcc9ba88b10c1a493cab689ca85e755b452c42bb801a0bcc4c789610de60aea179c015001a01ac0348013007a01b403786f110c622dc45887e30c1a09f415d898311c60adc1b78117248a26940ee961f133d0aee00a88631162183445c87cd0cde00ec01e924f04620a6c9138f1f0ba216b44e5427d801a0aec4a4412382460bcc1ad89b71362253497088b90f9a0d1413e42f385e60054215840b13622754b3692e088170bcc20596cf002910ae179840b002a19bcaaf89b688171b9c3788a6685e70bcc37980150c9a00eca0b924b2d9e22c44e789b70c1a569c91089cb0d760e6c97788e485e7005450782f31361048e00a866f001a263c37881232abe260a091c00d0246266c4c1835d037a2452179c6f12d9d06be1aa81ae8247005433781230c9a00ec01e88c7118621dc3ba940f141e120c920842b0d261b94b8f4123801a048c00a85730cde493c32689b1136e282497088b910ee1a5c140c29b1299048e2ad8996805b120c8c04015824600b432c8015001a00f43798281095a299c4c78961068a1c1433d92f706b626da140c015001a263c14089731286477c458860d0577493c4a6428185024684458860d249e272a140c345046219ec01691df1c9e22e450a8281083a464a140d1df11721f3401682310cb20774130402d805a048c4ab8037007a21ea0d7c2390d61048e4bd802d802a00b400691a111621834927898e805b26dc00ac02d024606bc3a680150cc600f425686f1001a260c4e589b1129a55f447241138cbe044a0d7c00d1306275433d8705035e1dac4a68345234222e43e689e9136209f60068983046201b400981f9007200dc4728a19013e572c1358f70835f00dc01e88c30eea4b8417989b0824700b44e94113807600f4779402d801a048c089802d132e493c4618775234225aa016c06d00d60c340068037007a156c2b49543005a26944c582fd09364e1c89f8f9f2282107c4c4402d8e221bc401641238e221bc400689a3005a2a7a089c72100da003400981f90de21d3481580150c92048c25f874f056e044a091c6f1001a265c2868a98822701b4006801303f21c4445b933915a215a42b38123022628fc541967f1595048e0068013147a2a04b3f8ac8822700f4256902b157500b61ad82b7081500360918a37001a25bc4b5856b0ad22444248895c801b003438889bf0e1a1c443878123146e15a44dd89c513664d2c4e7400d8cf20d1409188ef083209f400689af0b06251c0ee91a1116e22c43f189f713a5003633c865b068a28dc13e86f10cde4bdc0068a8d137e0d740de892e801b19e413e86f1234222dc51b84bf0ad6003451781af138a24cc15b8a8926722aaa006c67904fa15a42b584bf234222c442786f10cb622dc01c8037005a0aec4f282b70502225c31185871dee3b442a3811702260204466800c8577048c48c84911365048e13e8123142625ac51488f8824715ac09188f30d1628dc33c874d00d601a4036806f0a9628bc0d78f4f1265048e0de812304fa19e43a68039007a0aec29485532ce123ce036806b00d201bc33c874d11e62a7c2b585690ace24fc51e8a810aa63d3a479ca370cf21d3413e8123007a1a0c25680152e3a18c451d84bf0ad615a452f88f3138a26ccb14891894bf048c33c874d002a18c451b896f122258a44ae48f38e2218cc13e86790de2279415b91a1116e2b4499c88f3157528ee33c803d024612b413e806b00d201b40378a1312d627b494d4a378cf21d342b98a370ab6) (q (ReplayFast.packedGroup 6 0x12fcb01883d2c25299e533890494db00cc01a86ef0b39299e1a4897494c707fc100807b00520f3a006c00d1eb1297e006928a94b300349464a43801a5bba51fc00d280128f60068ffa8b5300342d446af801a1aba51dc00d285528de006955c945f00349ae44a1801a1282514c00d19fd289600692a694330034aa64a13801a51f2507c00d23a528260069476940300349c149e9801a46da4f2c00d2699277e006939c93b7003485d49d5801a42e24e9c00d2539274600692c890e7003443949cf801a3b5a4e5c00d13a1220e0068882938b003494149bf801a4a1a4ddc00d249926de0069238936700348fa49b1801a47b2015c00d005501f6006807c935f0f649de49ab9f4a094c87249a59a4a0d6c1aa8d649347102448688a0933f07fc990821f0e89266e7889194932f00341fd927c931f04fc093498d8dea4442091c3e702450d661ac92688a8b05642a2498b8dee5cb2008c23500211fde10487f693131b848c7498381765a524c0c6571ea525fe3a5931092f708d47824977866e5b424b9c14b276925be37992d492d7103c8f849618dea58824aec6552895255e32a95e486a31b9ca31432186a20c8248ac6f91229243e19b890e92071ba448146b181ce1ac24a9c3d92c290f4620b83d080df0fc40374205840a545a4a6c4cd2c15252606a9544928f0694a4249438dea4ca233ec70d0cf924fe383898c9267198c9804931867a52722f0c70d0bc124be38a927692531a04a99485b90b647da491c71d28d1246637b8f18922b0ae464649118df24dea487c6f7277d2436376943a92171ba4a1049038e0a55da47cc6ed2ae1082e01a94d283e3082c0f848f3801a0ffc11489d091df068c9a04007833a04f407b84f5000e5292091c5750245238e471914d23ae23940ee90e703d2088c474c221070123961a18b4491c745348eb948d03ce439cac38251224e54f4196832f0d9e18cc8ca48e18df24e3246ec047009a11b449848cda112063c7fe487b8df6018c026804900ce1b1c366922e8fdf006c03281e104a91ca645393868dcb3b1c249840f0d02163c2c683af29fe0e5423793ff270d1b660068ec7093e08a42498681081e1fec235964d01ca0fcc8f686cb0dba1b4c6a7852f100a1422067c5f71eb5032e00691d48123118c06780cb096e12c404886832a691b160068c128a8b494429e431f897e1c4433783530d8a511c93c8545063d001e3c9881f0166001c1db46bb805e03543b846b188ce032a34bc00d0daa1cf4a85822b260919e600681bf250d19de33486fb0e8a0de48ca4369818e1a241b492d88c470034344871d0796173c7408ec503ee493485c81330a1d16be2b68571189904b618394b7025916b6137826d220d16567ef8fd504d63fb212dc65104620a6c12e409d813a0a7c12d4517a1ba50fc8a7450d856e0bf400a44e58046009c0bd44df81ce4f3226bc0d701b63daa20ecbf906a6303a205c14102510f4612180c501310bce241847b1b710aee37d85d10ba61cf438c87c0850356dc7d9427d89ca1ad426f425984820a320bcc00d00fa05e4114873e84af1a1cad794912b4d095632f85fd2a91048e0a284ef033a5b6c5158884822700340248ed880df13f428b802707a101b68b28fa7083e457a034c6f1256e567201ec645089900eea1881dd23821ff201cd1231f2e09648664037847219da00ac6f726a5004e2ed960c80230cf40ee8ec32861003e2e885ae801b005412b8013024619ec037800d12fe003c008834b0575004637d803d232a4544334895707362582007c00f04ae0054006897f0df6048c009806f12f6192c33d8039006e00f419a82d7232a3df482a86690b2a255c13e841f2821003e0068039006e00ec8108f8f001e43940c188dc801f095c006800f11b900360918013001a095c03782310cae07740898010801b01a4009800d00da0acc12b803900760954866903505aa0b5c88d912306da0d2c36c912684ab048c009825700de01a4006806d056600ec7aa406f80d2003403682b31e1600e401d8abd12e60a6c86690350b5a0b54035d12306f6446a00ac2571e16004c091800d00d601a401b803b00da1c8400a830d05660bcc1a5806f157a25cc14d82fd2226431412c8f9280df004c09186e900de55c4036806b0e420c3401b803b12f6077417e90cf04aa3e22037c0690026003403682b30246493c462886500d61c84186835b0e0a506c4bd82fd0815005620e8257002a048c33d870500da004c0378f0b0e4218541a5828100d2003415984d70a1a5c822d6c039006e096416b8f728a1b00ec374864b0bb6432ca2682d12241135e00989d28503004c4e9828102451076036801300de095c78587210c2a1c140918015007200ec26b841d053629dc4a986e90bb60d5421593ab05a20b4c80f44d78e0a004c0918a0108560ce4485441d8026048c00a800d00d201b4159841d14ee5a3c4a9441d80da004c03782571e161c8430a8123002a1074b91835519ed107601d85db03ba432a179c013024600541ad82bd1402254cb52972284af0bcc12b8013001a01a401d806d05664332179c01500262b54179812284af00540098ad50246095c179c29b13010b3e0be909a84af005401c803704ae40d47cb898104b2448c16a911b09ae29b212bc0690026003403682b28027005401c803705e6004c12b890f059e) (ReplayFast.packedGroup 6 0x21a60f581f910da0d3ca46482f897e10141cd9351120221a42ba882f084524061cd927326a123f68d187630d9e4dfa47bc6691f4a553c8aa48f18ba207ac446430582ce0c121c6c3f9071a0eb2476c081030205aa473c02f01b64982470c1410a4a28ac20548db81ba540a182c235060a200418d40b18b161bf437140098df646d2002c2152575000e10380090f2202c400180052acd02de22d80b691ab09041b182908b9f0d8c38c92fd0d9e1cfc1c085fb0bf2273a14ac71905ee0c2c18482ef03d6173c2e58295051a03944d848d18e3217b437e873e90bb0fbc23395389083059c8d4483f86862d1a414c6fb237e23cc3a047cfa8da198438c85f31f9e0de48df459d90761f7c37c8117122a50d427042cd8b060b5c16695bb0b391f2e16094bd2c6a14123dbc34b240d1cb6b08878e8d6b1a0433086a48ce31984355461da35a539a2cdc46b07fa5022279c3fd0971109637494530e590dae04f882d0f9a0dac2124491837206d403e44298cba1f34416809f238d0e9614d867085bb047401281e08313199c3a58647048e0e9401540338c3a0b740c4833500662acc2ad8aa4806700cc01884290cb6236c379894b056e4912214c75511761ee445b859b11e21bcc35a4189866a00bc0198031069613cc3db8829148e530c96f864912122404214823504c21f2c3e788190f7220bc0c48167107e1244508483f806a464c5544491907e1242214c9dd13e227fc21489f490530cd43ad802f006600d45288a0d11e2257c4f191c90cba08d440c893b2332295c3e7882f107e10948de8a6108ee20a451347b7806600d43db89dd11ce254437c86b523911ede01780330df21ad43e587b711da236c32e823504c11ede3db859b805e00c40c544f3805e00cc01884f30b36217453088f112be278c328823502ce0984af481888b3700bc019896913d6292c54e8651046a1be413086b50f9513ce27985851082234447b89eb1496166c53782b90df21c0c47084bd2bf523464688557148923460178033006a00c425f86f909c61ad442187cb0fd2156416f82b913c22544a2c849e89e727c447e8a5109e62a2a420c71b11a2166e0198035006225a44f58a4b05721be416f87e50fce2854420919304fa166c54848d1805e00c442e88f112be278c11a81670572367a42ec035006600c425f86f909c6210c3f482df05720adc4d644298852510441fc02f006a2412414c5fd10b91b0e3788a7725da505a35ac03300621b0a2cdc5111e5d13ce017803102ce1ad452e8188892300bc01a8a1d153a19749b944298c96166a0dbc1b7037601f216ec83f0c3a10a416e8491158613cc37e88d50a521c6c4fc89710e81040e08181548923249c41f861d05ba234449b891d022625d454e892d105212444ca8a4b137a0d6c3789718925b24b42b78a6e9053044c5378a4b10522842493c83f05ba24dc08985670ad606f449341138dfa14a438d873d0e82180c302830b022601344e841138e3614a4aa089390376044a48eca2d0ad606f448e49758bfa0a0a49bca910ad606f449b48d185ba23442b48a9091a320fc2b688d10ad229ba468c9750ad223424bac5290e361bf43a0873d12e3180c4e846798cbe282c80985ff0cf120fe550856b037a2502414c6f112e220f4b5742dd85ba187441f882892e300d40188f06905310a45358033005e255c55242dd8c3a10a4414883f144627644ba875315a6174c325859b10c220dc3ec870d10d61fa450a858505b913ce4b88a8685bb0ecc01980310dee0adc43e82dd09e60bdc5438529111d25d64d488d5006625c454385290dee27647758ad3094a284a4b8c567154920fe01980352a5520a630e842915ae194c5368819116e25f421491a115ad10a60178033006a20a42148abf107e28849038335069625f48c98a030cae21ac11a96ec907f20a45508429157e00bc019895714c910a637f92ad144229942148aa0905300cc01a803112e225d441488f712d22a448eb83350696292c8e489eb0df21f8cb5d482992e225d437d8429005e00d44af88f114ae19741a191d726e60d2c41489e3109e470411a889a8853101401780350df229dc41f883b105a213c21486490cba465446d834b2be225424bad52d006600c45088a1723ae0cd41a58a0d13ba0ae44ba4971aa5a25c432a865712a925c6017803312e2299c4b4895712bd299e4b88a67066a29f401980352392206449d4a7d805e00cc53e4a6792e200bc019946d14ce29f647b895711e1299e53391d91495299e0178033006a4dcc4ab882b14c220642cd4971aa5a23b4508895512e251b450e8a0d0b361bd49248a7692e300c41a5898b13b92426019803112e2254437b82b92d6224ea480c0311212239c48085d3057226022cdc033006a174c2cd461d8c3a2a5a482c4830849187630e890492eb12fc37c96032bfe0b7a49dc033006a1bdc2ce461d8c3a0d0c4ba461d805e00c449d861d0c36299c3e0816703121ed442791c123b5299e49d897514ce2b3432b923f157129763db84bf107a580a49dc93b0df2297235ac6b70d6a00bc0188167031247bc3da493b805e00c449d81890f6e20f452e8a77897e580a49dc15d02c2059c49d87c114ce2b34017803300620d2c1b2832d065e0ad44ba822f05be451c13046c3907a1f8cb0186c305bd29c69188ab494cf2a5c52e8a670de2)))) (q (q (ReplayFast.packedGroup 6 0x189411c8711190e3b24645403788060afc16c866108ba17f4438946d066a1f3c3888037191e1614643895f191500de37287ff195a100c15f871105ea1f8c40082d908ba1c84a3687cf00660cd4345803704ee0bdc48a8cd684ef17f43e791bf0e36338c2b38cec806f19ec3889275240a07b419080370b764a5413b93a5042e04fc06b83df12f10b6622e85fd0cc221c420186e528da0cd43e7930305b22bec57c8b0d0e22264433d81ed064200dc400929505ee0a5c9029275237e539413b93a50e361a0422f84f5198d0b6620186e5286251b419a840308ba19842fe88710ffe1f8c12a81d505720b6417d8777165215b42b08b2505062cb23bbc5fd0df627e4314cb2d0bd3156c59542d9962e2c6c16c8b1d05ee15848df871b16310bee37287ff195a1c8434587cf28da0cd45238033080611742fe880124ea1c4415c82f5105a4abc14c890705f60ac41578379237e1d1438d8873170e15845ce42fb872a1dfca72847708721a045ac8b690cba54ba14cc1ed064200dc2dd93a525660bec14c83df0bd111763e786e5080608ec22e87d71ced13ae11a865d0c51117611d84030dca1f3c22e8ba50b0a1c3415c94310ffe3b245c8445d880608ec11a86e528da0cd43e786fb08ba13ac75486e508061f5c11d44eb8ab63aec2c2870d0572257a22ec235255a117475495f91c4511762c2870d0ce608d415c943108ba257c4008d391c1e1f34790445d846a0ae4a18895f1002383cae48e42880751b41a5845d0bfa13ac3bb8c11080606f46ef440388ba17f4275946d0696358c15b87cf0f82100c5a2823b0ba21b942ad8a410b7625f23bbc45d0bfa51b41a584eb08062d1408b823b066a1bec33e85651bbd19f69568daf1baa027c0b0936c89d726b420186f508ba17f42e8946d06961f3c3e085850e2a0adc27584bf0ad2209c4fe886126be22d44408c832d7e3282275d46d069632a4a36834b056e11742e88403066a260408b8b4088bb1984438840328da0d2c3e787c10b0a1b9419a870d0ce626b433e84eb0dea0adc3e98b411a3a32a43bb811703da08c432b8dab05be3b1c3f28db7240a49d443f827708ba4e923e9c4bf104e1f7c16c82df0ace0bdc08b91bf0e362cfa275c70d0b0a51b419a86fb0df20adc2758b41022e0b7c45f87de89d71be425f8569104e1f7c16f8567022e13ac5a2467da8da0d2c33081d5243e19f46ea855b0ad2377c5058dba8cfb100c4d6946d06961f3c3e0870d0b0a19f48df871b03ba32a42b38ca68cfb0cd417b82b703ba2bf47788ca88b5316a41bc95550e8a00a4aeb45a98d5a1a9c1fa8681075212c4014807303c113ae4758b3b167e1a0438d85a8880751b41a586610df6100c2fe8407141627e46da856d1b7d101e6e0855b1b85100e275866110e251b41a587cf0f821b9419a8673167a35746528dc51a36195c11881ed0806369c7638dc11b6a101c33e440384620774aba919908061f246da87d30d02452c1394875856e357a3fbc1c50fed13ae27582b728da0d2c6ae44eb8ba251b41a587cf0f821b9419a86fb1286253c275874105ee21d44ca933b1232358a4cac9191a4121d6648933b190513ae4a187cf129e267ca36834b0f821b9438d943f0ba235746528dc51a3636fc37b81dd10ea07b44fe84eb2181253e4a1946d06961bec4a7836d06ce1d0438d8c090ade36fa142c28508c6191a4a7c6612d520aac341860728da0d2c3e786fb2da6011c07380cb0e821c6c11e87369287250c1558a470cc21a0c2bc826528da0d2c6e185651351250ea36834b0e5e17443e787c1066a1bec6ae8ca51b8a346c2dd865703ba20dc3fe488199464d7c6dd48119a360d7c60446e5932a0d541a983571022341c4dc86e517e520464ca835706a60d541a7946d066a19843e78749137a27344408943102254b44a78b151317045c4c5494f8c0e1a0c15596a92da65afc2548047147e032cb5e81b50121250e1ab8353129e24ec5dd48118ba2250c4088b229287195c8ec8adf162a1a0c15596d31286031c59249cd8bfa2fec4e6893a937b51b419a86610f9e21c458a8c811a2208d42c2870d0572257c6854995932a26b6a36834b0cc226b45238d5f137a153450585691ab526f6a36834b2a5a3b1c6b085591ab526b6a36834b1642357464885fd1ac647646ac8d5f0ad256346ad4995a8da0d2c3e787c10ce61c3419a835d06b626a44d68969132a32a24d6d46d06962b84a0c88eb0dc926a6a36834b1a36279c3728c08932b0adc1ad946d06961f3c3e086730e1a0cd4330896912fa17f44388d1c92fb045ca36834b066a34746ea8ea712e317444c04969822e1be415b8585097e3bc4ac8882705ee0b94437883b0b724a3c270495f82ce3b2466a495186aa0d4c64048819382342c5fb86e592763a9a36cc6d90dca22024a5c339085524ee0da81b9147d20a686d913505aa4102255d0612726461216dc34b105108ee11d8ceb0ad606f45e5423d838206fc11e8a3f0a6215fc357423d838206fc5048a3f095651ea11dccf50ab633aa0efc2b70e22231446187e3112e466c16d82df0982130c90782f9047608f40ef493784720d5418d492d83d6490a493c5d326bd24761a589098a9a5a7a1c9c3c907252416162816f06591cae37594508e170bf4385872a905320a41c048698e322854902935f266a21a410e821f0e7d) (ReplayFast.packedGroup 6 0x2b82474c6fb247a475c45f81bd06ae0d4c56f8bbb17f62fcc8ec8bee91c7426c8578691216d237e9cb8be6917f1bec17dd23d05f522ae238847510d703c4b5c48518ac23422420c34f23ae07a418488e889d70cf4275480586a635ea3fecd5d1b0225dc64a47f38aca15842ad8c4c8fdf067c83447d38e361f4a3ebcff912923eb23e9d6510e791f46319862b2de11f3e1ad835d17722f5c5ef8be3288a2f6a3bfc33712a11dde641835b19211b963728d1f06b63582372c35506a6343230dc61b06b618961aa835f17d9186e2cb835319020774687459797aa0d74681431b8636121e00483530c4a35ba14ec235066e1c840ee897b0ffa4d7c4c08919053a47044358143063a1f4418382610fe61e6c9dd43878a9a4b7a1acc34321c90c6e18d834b1b5a156c6d5431b8df60bee2a691a285e352440f482a505190b6e1a98c9280130bec461919b001250c415c82db066a0c6457f816719710b6e8cd943105722bfc19c931b10a22efc64283672299002617d88c700120ad415b8c931ab2285401b86fb06964bf48ca91d71aea34143158d7110d2249c6b9400985f6231c93a88c5006e002465d8cc119420d2c8eb8c9304761c4437b8ad105b61b5c38c92fd197e558c64242db99261c4437d834b232a192431591d7006e330411d866f118a32b4463887724ea285416d82f705e20bbc0f5831b0b9632fc2e9956322da0d8c642431b8476255466089590ba24f442cb86950d260e1c10380df090e0c6c269814110190c6e1ba916885b7256c16d83650aca2efa004c00905f6186c4638a1506361f041a591d711c6388c9af85d106ea46fa18dc2fb0c360d644639205142a249c18d834b23ae35c4b0488e306c634b218dc2fb118e285430d8359124e19b400488c5195a1f8c93a92051ab236bc38a96091a320c6c2dc82ef0ba20bdc8df431ba3ae2ce419a858b0df61d246d39405022e5b7c488904d03aa0bdc1748367243e1d04a05900280130bec30d83590e3600246d685611b51002638d86d705f6231465688c7142a0d2c00492fd23ae1b94493831b1ae11b9670485671c210d664628cad006e36c4714834b1aea1b9436b871b00124bf47058c2706b234ba372d1d71c4a183437d867706862d6a30dc2fb118a32b44638a15006e1bec38c82e30c3636c4712834b26be46546ba85d10c5646fc2e582f703d60bba171c7190df619942f682e28c37194438c82fb118e1bec30d8daf069619bc8ca88e30c560d8c696829b0462576a30dc71905f6231465688c7240a285430686fb03ba19dc9af83350ba246548df862b05ee0c242e581e903d621b41778d591a0a0d8c87342ef8e220bba2ddc5d32dd516a6b6f936704f90c6e7038c2506b234b217dc31b05f600dc2d482b9066e50c48e085bb1c3a194430d92471c35186e37d87190d0a4afc2018e188b7700dc30d85ba8cef195c95f44038e32100a30dc3370cde3cac31245a98b52186c38886258ab635b230dc5a9006e48842ddc55b1c2516a617d8dad0696475c70c81dd1c1a15ac611800906ca0b0c5aa81e70686436a18dc31b1bde15a4706431b85f60c6c19b8563006e37c43378f2b1ad1117617b81d50e8216c4288839504f9100e2f693e68637158c6d2834b0aca238c1b28c1a85f732ec2ad8cb885c322ac67442778ac2156c66f403785f60c6c01b858308061b94a3683350cc21f3c37d82770caa0e9c15c86f708ba2c0c4b28cd7192a334438a840505c2059c3ff94a3112e321c2628ea705565aa466786090c0e34e4514871b100a268222ec45d11be08f222ec11708ba25b411e445dabee20ec4b04277863609dc01b84030dca51b419a87cf06420e9e15c96eb2862174440087ff0e8a28543f182f7140d0c862c18c9315fe32fc65a8cb905721bdc38a84bf14360b8218dca4704ee0c5e2bd854c85f709dc2a68a4684ef00dc2c9958d0dca100c01b952d04ee1744b7582fb19d2158c66442fb8ab615a466542f5acc25bd42ad856518610b662ad8b0884ef54b4a36827706f646fc38d9292853301ec03b853684ef198443886fb2a5a100ca3683350f9e3d9438d91bf05ee0c241bc86ad095209dc39e830b07f601f213bc99913820c8454d403788061b94390946d0f9e291c01986610df611742fe92af10e20b6401b8277053254b41d38ec708721fbc3bf89bf0cee14bc949429988060a6415f80370dca0b643e7872128da00cc22e86610bfa21c413b88410ffe1f8c19a92af072a09540ea880108525b7c17a85691bd90bd62fe8255050616a214cc03708061b9416c87cf0e4251b4523803308ba19842fe887104ee21044018857066a4abc1ca825503aa200421487cd02ce08d414c95d5097e151c30d825d052e1dfca7284390d0235a214cc03708061b9416c87cf0e4251b4019845d0cc217f4438827710820cd4957839504aa075440084291ad654b47638d7f0ab235da13bc25503aa51b419a8277057250c43ff87e32dbe35f213bc23504aa0754a3683350d161c8415f831710021ffc93a87e3057e5b7c69a8e65149e0a6201bc4030dca51b419a827705ea326401b904e85eb100c13b823905b211742fe86e528da0cd43e786fb02ce0c6c01b8c9d0ace0ae42c2870d192e156c4af89f919a509de22e82d90cc217f443884030dca320464582e1006f100c15f845d0bfa198443887ff006e)) (q (ReplayFast.packedGroup 6 0x50144b08ae8860b093c24e86fb232a18cc19882c50dc21b5c197836523ae15ac2b3830514623142182c55b073d0aee4ac89fa849f0ed40048405093a1bec8ca864923ae48f401b83050cfa160c37b81dd0d1a2d1c3378b3d097e0e6c9a8890112ae21842888879117e0aec12790e3287a145a346c59b23b2371a33ec3b5060a1bec8eb8dc50ab6377c5a288e5022e19f40de8c108b370d0c0ee91d70b36456ca1f90e48b371bec8ca862b23ae48f42e882bb0ba64e4c3e089610e32078c2e5430585e650c44018857100208d419b82b900121bec8ca86490c6218ac8eb923d006e156c2cd868d060a57c43b9c56b0ee50c162028b771cf2027c0b3866f1d9e0c12346d43110021f3450a8235066e160c0ee80112dd63c7ca0f93510d1a2dea2cdca15080a1f2c37c84bf0ad217842b3971b253e392c75d93630796166a3e5ce6d1ce219bc74943b5876a002424e91d70df648f42b3895b0476325464b8afb07361c6c3e581670672428a4adc5670ad215ac37d923d23461c442a682b923ae08ec37b800905e61bec8ca862d006e1d244bb871b0a5206f43a08bc112b625624bbcccf2bc22c121dac3b50ab606f465543b58ad62ef2004c3b50012127417986fb232a18cc8eb923d12ee2bfc5ab83a716720cbc1b2856b15c525de3a486fb006e475c8ca862d001225e445f83b5093a0bcc319923d12ee08ec65a84bf12f625f465083392bee16724bec32f06ca15ac5df497b8dae1c641988321194125e6a02815302421c64ab04977868625846fc8117208240240b381612b2e36ba4b0c34303ba4e2c84648bf83d250fc1848744876b002424e82f30df6465431991d7247a383c65c83a71b5637d45a993f1271e5ada004c49d0df648f40048df527262d4c08b83b52089002637d923d12c20024294939312ee22fc0b385671b5125de37d91950c66475c91e832f27e20d940f3897715c6307461291a7177d25de0b0856f16a1002617986fb247a0022487c117121d258617986fb247a002437d923d0a5214cc09088bf0ace32dc6f98343022e402246fc6f52362570a24ec6fb234648f42a686fb234615ec24e48bf8ace2d420e6c1cd03cd00ee15c83370075183e6778eab2dd6376224ec60f0df6465431986310c56237c4b0849d117d131626284bf199d25961b18176893b0c2c18481bd02ee125c2388375011e0cac1628174892f127424b807c92c318c43158047009a11d24adc30b037a54824acc71b0a0e1f4c39e83cb258d1fce3f989592ce631624acc56b26292556a60856b0ae22d9246fc6fb117e183c185830905ee0bcc8ca86330c5a1d241ba837f037a0704a9485c52a421d5c0bb807d06564ba43e982b50dae237c39e85af0ba239146bc933b1a610e9e19b83a68c1f1bec8d191950c5618c43a0871b0e8a183c1f983fd247a1534235894f837a2462307c03723ae1d1437d87410e32269c38d91950c6218ac8d1860f232e01cc1c081a7038648dc2be94ff08d6246646f85af1c6e15bc61848df8ace15ac2b48c2e9157120c23c8b6a91032e7c5aa847b16cd214e2bd853690830d6ca0c47fd8a72370a20ec35708391cc664a835319490ed61a18cb886230e6c42a8853105a20f49b9818312c10bce1798841062252841bf90be862322fc37d91a30af622fc37d923d23ae4654319834f006e4e2c42082f306220ed439888df06561b5ca21473184760d0c5d343b58df600dc8ca923d23ae0bcc45f91a3069e0c4431983b50476239419586d70af6510a1dac6fb117e468c2bd834f0df648f442088bf006e46548eb82f306221ff432486330c6218aca3c9443052e1b5c38d87190e620cac8cb87c107fa0fcc33688ab08d61a544458819242a22041da847b1b511ff637d91a3069e465431985d10af61cf415d877f8dae0caa188c297130e23ac18885d1066e0b6c1a9866f2b7a3252188c8eb0b060c4c1888297069e19243bf83370fa20a9415488730e8a0bdc3fe82db06a619bc9088c9891d70cdc11d47fd861e0d4c3fe48e991ca08ea46fcb47195e3e2c6d848aba1de45541689140907f48f42a647cf9116293230dc07500f60aca179c6fb232a0d3c319923d234600dc47482f301e215f4279953b07f61cf436b871b06561cda179c6fb247a468c17984d1837a1532179c34f07020c2c179811b02ba210437d923d27164654319862d23ae468c01b87492a4205dc19586d70dc20b1430d857b234a05d4284808f0b8a13443e7834f0df646542e28e53293620fc08b90452af64734640483f95f60a6c58d461b8df646541a78037247a18ac1c0830b05e6046c31881c301c61714455948106be0d6cabd8bf3022e2b7a268cbff06b6237a179c8e9069e0e04185830910821bec91e91950c5618cc31691d7234600dc3908749065e0bcca9088eb123215cc2bd81c12942429c4a7861b0fa20a3406592e90fa607f4014802503a21344371873111c620fc657494fa0ca423c848900501ee067c1f3894389de238248cc34f0386038c2e2861b21250bce319834f065e4e2c0de8919069e06f4319832f070218ac318951305e622ac0dc81bd008e032c23583c10e6d0bce1798dbd1bc50bce1798dad08fa369248cc34f0eee32ac2e280c70ac6328a475c8e911d62ef41ae8c9091d71bec474923d23ae23aa483cbbd1952058457e48eb833230246028c1123b2) (q (ReplayFast.packedGroup 6 0xe1a18fc05900120d2c18f8085070e14e2042c52900121c6c37d8084863f1c6c00486fb063e14a404244038ee62e421b6c09f0ca208d420295f102ce215442c882d0f9a49e421395cb0d1e573a18fc24f00b21c6c18f8b550df21bec2a68b8f25be12fc5cd91a503ba0e6c48090eb0a2222fa18fc059049e1c6c00483350df6153496f849d2cf2383202cc71b00120d2c19a80370df654b402c831f06da3a8c24e8de286db0c7c02c86fb00121c6c1b6952d0696100c6e9811708ba13043e084c3181e05dc0b083712015130638d952d00b20c7c201800906961bec6e984bf09a6045c1b6824f066a138c2fd85ed1a3e07a46ef84c103ba303c0bb81612009134e004834b066a134c15b8d6089c717442f6960d1bbd130e004834b2a5a016420184c11a3e11746e984bf049e16143868d61112a1f54b0444c1aa5a00241a5840300b2117437d8dd3063e045c4f9871b0cd2530c1b680370e920d9c2608eef0ad236e42078689018e191c929896b047e123c21c80cb2c3e46fc8cb96d288bb00241a5952d00b2100c6e9831f066a117433786e509821f0438689691ac113064f986232cb11176004834b0df654b402c84031ba60c7c08b871b06da303c0bb81612021100e1278651063e016433486fb2a5a1c6c00483350806130415c81170df250c401d87ff1d3e20f43f1891508ba0b7a260c3531b1d100e18f871b00120cd437d849c863f093c02c80372a5a00245cf834b16862e3c19a8b2d046a0ae425f86510df25444388831f0ffe2b442b4858517362d9c5ce86850805016601b80590f760164004834b2e12093c02c8009066a156c7208b2a881b012c10f807c8777031c96240598df61c6c02c836da726054c3a0418ba6ce5b7a02cc009066a045c2ad84e30572093c38d803700b2062c8df85d113023aac2f691c50ce63cac6ca418b86da36541a9904c80b31c6c00486fb00b202161bd874080b300241bd8009066a093c08b855b09c619bc79586511dee0ae411a82d90df6106438d84e70e4246fc81f85d10a2e1304261818b106e470443c831d010a158c20687850ff2203c3d2898f200613f482b83bb076e4acc02c83068317045c33786510f6a1f7c44396df0d2a094c0c545178cde0ae437c859d104e1d9c35e44e380120cd41a586fb049e1c6c1bd91bf25a61d0443a852f0ba227bc4c08dd50c0a01f42b281b91819134e08b86f90df646fc39e82f70a2250bc48842d982be527cb60424f8e36002419a86fb049e0b6424e8c99006e1bec0048335093a33bc15c81170cde0d4c3888a852cce4ebc5e387e3191624541b382f7209a4e4c3a042d985b200241a58cab05e7156c65442d9849e0bcc11d871b00120d2c19a86fb255a27e429491a50ba21d0417b836d02a60b646488ca1056e22d478a891085b3045c2c186f9057224543f287df142a22d464982db0e22412482384d3104d093e179871b00120d2c37d8afd15f60ae416c92ad13f214a457f85d10e820db40a983530e22093a1dac55b160d0bce004834b05e62bf408b86f9066a32a425f83b5072a138c41d88430fd21be464882b72dbe0754ad387c10b0a1c5441343b5897e00241a582f315fa199437c83350df646bc2d885ed03aa1f042c28c91056e1c54182d3232dbd0bce37d82f32a5a1c6c00487490b1650143328037060a17b497992eb0e7a13dc0584305860a0b6616c8b06860b0ae438d8335022e0c1428883b5093a33bc67687150a2e1f7c41d85a88a2f18341a99220893b0ae425f816723de16721dac2b90df21c6c64c8c9d097e16142ce870d104d0c1608b82b90e360cd43a082f706da24443f387b9060a32640b38184860b0d4caa942f38e364b7c37d854d0a521d04166c37b0011093e11d91a50b061bd41cd88b5208e4574ae6886080230b04b4183b080131bec8eb9195006e00241278305059a004474f8eab09062e441a1809f11ed0046182824f0012127417986fb232a18cc8eb923d006e0ed400885170b36376228bd3f10662079c36b82c512c24e4ca1c43b5860a077437b824f093a0bcc37d91950c9218ac01b8b95076a2d0492b941916563bac9278b9310d2231a1dac5bb00761c645c942cd860a093c004849d05e61bec8ca86490c6618b48eb923d0e92145c38d89f90a524694a02943f0cfa1bdc0ee83b516e62cac1cd90dd203243a438884d5059919f65c88e630686591a28bc6fb060a093c004849d05e6465431991d7247a00dc28b8b911d0a398c7558343013e12f437c81170cfa375415c94310ffe4704aee859d0e323aa233ed257271e351c14d902e8a2f1bec182824f0012127417991950c66475c91e85830dee07741da8b7317024d4425e8a1516560adc38b887c876b00448ec8dc127e24e3c0f38960860b093c01b8cef23ae08ec00482f30df64654324830519d2120c2b0856319be332464c87112442231c43b8d3d0ba2174c77e4305837a0c121cfc4bd2bf63c1a182c24f0df6465431691d7006e1d245e3856f0ae2337c664871b0a520aec3a0814d2a41093e24e86fb232a18cc127832f06620d9436b86e1058a0c142ad856b0ace2f245188bc4860b093c2b5855b060a1bec8ca8633093a0cbc1b29257001210141cf8be115da19ecaba439f849e159c2b58305093a1bec8ca863306620b1437086d723ae4fc40f3832f06ca18b491e87491462) (ReplayFast.packedGroup 6 0xdc956818b03be045c14e809f126200ec0de8c4c853b1bec00483350076183c1278403006e4ab40c58e0303bf08d415c849d06da159c38187191c1216144af418b8df600dc95682b9049e100c37c803b00120cd40c58cb719be12fc24e95f105c61c0c96b418b8572093c20181170df20b3400483350df612f438781df04761994468856719da1614413839f0fbe062a0efc24f0df2100c08b82b90e1e077c25e8583104e1bec01b92ad0b3a1c6416d832083bf160c1cd839e806f00dc2b084c30c1e00dc328870f049e12f437c82cd00120cd437d81df0e32234414e93a683bf1bec00483350c1e093c201803703be19bc7958d9a83bf08d438784bd0572045c37c85850e26209c50287df1b325b7c33281d50b620e541cf40378572093c20182cd0076002419a803711a2077c11a84c51d1e1614386895f1d0513160ef860f0076002419a8e412d2d077e3908009006e0b3446880330b26093c20181170df2183c01d833512ce338c2c28c9703be232201bc60f0cde093c20181170076002419a80370df61d2426984c5093a337a262c2b90e061b4c2158a85098a325c6448bc506a60d9c82644d38572093c20181170c1e0b3401d8009066a134c0ee89812dbe17442e987df237e470438c87691b11134e307803b00120cd47208d868807183c01d800906960cd420185a90d7a00241a5803b0c1e093c20185a905721be419a84bd0d1a134c38c867c8d1b158458444d38e1e093c25e868d00120d2c01d860f080616a437c83350df6194414e84d28e27160c15c87132b76249a346c009069600ec30784030b520cd434686bd960a3904594468d859a2344004834b0076183c12784030b520ae437c8335097a19f633e95dd161a3904598467d8ffe15845969511161116a6b838b3e880700ec004834b2e2600ec2018b050ace2c1a201c6fb255a00ec2018b51080f159c5a9440380760b34307824f0df21bec15c8651046a100c5c084bf080a17845c3871911a21d048df84071709100e004824f0df208d419a84bd0806159c5c98585140a2caa201c009059a183c12786f90df6194438784bd066a1c64468829d0805101e28885d1154d0a7615c85a8849f093c37b829d080d13169c98978880f00241a587310076333c3878ca505720cd4b3484c519a10a7614e8009069600ec33e429d8012093c30782cd00760cd401b829d0e32109c72086bd164d0a7632586fb237e174414e424f8c1e101c004824f1605101e01d8009069619f4004833500760b34307868d0e2e234420386bd8ace39642c286bc8e2f00ec72b85671cc51af633784eb1be654b42ad8e548c1f00dc307803b0d7919de08b86f9057212f438786770b39183e166803b00120d2c19a80370df60adc3078b471b8e373c6578711022e1be425e87170f82161441387df10765b7c0ea81dd1bd21994af385b08e2f1c6446891bf12e237a238ac5831409183e0048037056e0b3401d83350e2e183c6728b890e2a0d4c3ff92790fc6232cb6f81dd1d2e23449238e9a8c1f00dc004833500760b341a58717097a1be430787670b0a28142b3823519dd1d9e2b38eb08c1f0d4c38c88d1237e17442b3860e8e2f396c2b38e668e2b544467246bd9b16159c6ca43bb8d120eea2d4c5830b511a36667856719a119f66df85671b8119de77b88268c9354b439b45a9904e4afa163c021058d166e4a887768aef07440fe453987363de411d451782ce3052271c27705c1130e2b38ce889832e0c2b38b8e890f35042b38d4485c7059caac8f1a8473560c51740858b4650fa02ccc9b0ab6326201dc03b037a00241bd871b237e174404282390832016401b86fb090e4a246698e7105c60a7615c96eb06a60a72243c059006e16ac38d86fb0e8214448df82390ba250cc448877b090615da042c23900b21c6c004834b006e1bec6e380851b86120c16691bf0e821744288943311220c6e3bd857680770164004834b0076302404285651b8500ee01b80590076311c0048335090e39045f9403b890e00ec11c83570635121e02c8bc30ad633421c3c17721550c6e0af8a3485c70e1c736403b8472106402c871b00120d2c01b86fb16062cf45bd8ae70cba08d41ab866f286200ec4008b7705c62de42c2941f16e508e602c800904722c0c01b8b7b049f0d2c59e83351c822c9a11cc239063606f411c8059183a15ac6fa423980b2002419a80372a5a093c11c84270ab615ac620445d86ae0d545ed42398472093c02c8009066a00dc21384870ad21172243c3672a5a103c54480c70d12494c740896b091e013438d8037019646fc4608a0f2da511766628e331c8235da18fd47f0366038c03e42c7803e0b1a11cc03700b234ec12786fb2a5a1c6c0048335084e059c18f85ab08ba321c64a82390969117615c8235063a470433b8e411b01109e7338cd1080f39046be431faa5a059c2d5831f190e3904683431faa5a24dc40087cd10ee0c7c2ad8cd2863f194414d825b03aa294c90f424f80b200241a5952d080d016618f8059049e1c6c37d8427234a130c22e84870ae61534b9b8962890f130418f857300b2121a269ce41165d130e0f4943f061246fa260c31f0ae6016412780090696117459c84c1070e2d12260c65d0df207744178b4088bb0c7c2b980590e361bec3a481170a9a1d74316940520c1109e18f857300b2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x26a40d480c308ce0e3428788370d9a1b844ea86330e7e103411281d293531fdc52e868b01e2265420c8455031a27d44d4438d8e36298439f8605071a29aa53ec46d09fa06ca53bc8f708b62842536c0f1096d1fde0d287f694cf3ff422d91808fef1fdc75991dd0fee3acc53381590a7e019c03d8a3694d701442874a678d161fdc53392df2bda58ec4cf49839306022a533d487031a139c533845503461872533c7f70d1658ec532c1592aae27723fbd5230fee068c22a9487031a139c30ecfb320c23ff4844861d1109298638d86cd2316143a3fbc1a300122974297852d0e42521c0d381b913ba10343fb923b1469297e893907305ce446a52ec68b01e2589a433c46d2db2219a52bc74b269d294e2b1855b1a61294644280a58f461e9c3c48793014a0a6c4a4497d92fa158c2ad8b6492fb2d9c2b48b8e8c5f57449eb862f12f9293e1368f909497103cada846a948f115c8954a45a0c229068a282d521e126a64d48ffc88234b7c1fb84112c6928d68c090611ffa45f4898908901ae19f2518d4230b31281e9d4929e92b7256c5034a2da442488c5264a2b8b1e163431e863529e1289e70685671c09288e31586330519288665c829b1a55168e26085610b45287698383329437410c81e82d1203910ae387842a92af0d342c48956912b0134a6683c91129285e32586510475284e482811c94233eec7b5817d1f95283601080a694134c1c1974a079c56389a4fec9fd22ed27e64fc90ae8c4318849d84a0387f615fc9ec486990d23fe48bc9085225a035c00349f381b2037c7f0400393e6000a473c3df11cd174e2e9823a93ff036c06e912c90b3036c42c4069880a01a2257c68b095e26aa4fec45f1fed27e60cb8ff893eb42d4830817d1f6527ce842910d05d24502237c2c129aa11ba4f8d4ad206927be0b882c3005527ae2a793d693cf2bd456f82bd15c1278e4dc89ac8823112c33492df089e10441d649e1839e07e24eec54f133d276601c8ada93a305f40bf8fa4939f403c0c18f86939b422c839869121092706348916c800744b48869141210a000c7fc49bda18640b416a90fe8007035c09f800293730bb4174913c935b41fc83882e520e91fde2ca90f1228a443c3fb90889357152c4cf49a9a76e3eca016c02d119b233485a417981d605e2016cae3005a2bb24d3cf971f6a1a447d6453d80ce018c29e49a1a06a418c348905a933f4604898869123112666b519132932b0fec25c49918d1616342c5968d1c7d25c607281788b5b17ec03e45958b5a16544b8912491ef41647d5817d21591d5ea2b875702ea26ec47b497d88964fac20783f710b60e24235496b827e25aa01ec633007925ee020908092f318b431e84488e2f5234482871692ef091c015497184e243da29bc06700c614da4b5c2e9000520de41b844a82b7056c186496995c20cec57b496780f64f8a4b0cbb706762d222d6c5ad0b29257ea8f80a892b7176c2eb8e2291571a2c4ad48818d162204455847d1699256ea4c8bae92b3072c0f346e98c961ba4a298e7e92af0b140154951858e1b8a49bcbbd06762f42498d031222e0b5486349158c9a5184a144173804205ca448c1e1278a224241bc3fb106d23de047847091cb239463985d718dd23962ed95b091a318ccb5648cb89ea03ec029489583a200aa448c5910dc502d635d878d0169221e025821b00f921f6a73939f1f0121d6025807c90d321a48c183df22f121a61f483db22fd216606a80dd1fb9215e7f09505225521564dd91c290870ffc29e4837ae5612e2417c6872c2d024e1218093051d209621e94a687db01341f6807c8ba7176c2e98d00901b094c11d40a18142539a3ffc0f702551ff602294ae8fd3039c2c947e784d609bc7db47e581da12e23efc4192a051f564429385278d1f2e01a880c8f830564a7b47b58ab6158c3c2d6991c8d1b4636d86d102960564284445988b254149fd895288f303743b887810f1a1e2ca73847901451dee3bd9119041a435a3bdc20f042643223bbd0ff040e446a3b9c2d305ae43423b4d65f16951d9e10b961c8ecb28f41ff92f488e713c4131847307711cc610d81f88e2f4cdc01547138e262fbc1ad8bd68e270d7cb4e42efaa8639c20f6c2fd03da0bba381d48d06ca55e235ec5850bae268a001c26d0005001e22f80068d1b506408b8bda8cfb0f6c22b80068cef46047d9841f22e519267f084592255188622d84571fe9183e1078213219900e601c85a9a39a26aa167c2cf1f2d168e2ad8b808b3b5924045459387ea12e2269c55122b1131652c897e89871be49b8449d82ae03c43624403a382183415f835310490e7e32d8f3c86db08d419f84b4864348d492742e3808e297a16dc1cb03c10b3607d83e71e8a59f44704095811e0254148429d887a553a127c4432771078e2d181e283bf056429b418b873608ea01dcbff05fa3ad201bc4bf154d002601d818b006e00241a5856103be153496f87fc83bf062c01b8009069618842b3818a807754b401b803b00120d2c39b418b806e00ec004834b0c9200241a580370076329c1278403022e0cd46d491d9013e373496f8dc90a9a4db40b08764806f1bec0048335059a093c201818b053a0b6c38c860f0ade12f401d8037255a077c11a86f9037a2fdc62e858514090b6e3a093930ced0a7637d8009066a00ec307824f0806) (ReplayFast.packedGroup 6 0x290682590a902fa3e9a4f6cde3057a3672433c2bd17f10eae1d5835714f91f9e3f3886704d609bc7b34867949e3da23f3c7e702fa219c135826f1f89219e7e4826d21291f9e3f3902504da3ee227dc4fb10cd23463318645048e234422884a9014d25de087858912ee0cca048c0e7012127ae841908b0b6a41c24cac1950336419a4b6c6832da924061ed83e122dd20f634084748c3b45f47fe845f0c3919d66ee8eb88a730ffc1fd86ac89c30af46d0427d8cc609f213ac00904ea153c7af4453857e3672219c047009a11b2156c4530d490a9e15382ad00f909d61be8274875730541aa8be686371594534427d88a61aaa13ac00904fa0eac2aa843304ea19d435684772a9e0c6c5ba8df719a63984971809f14e10c6e2ad8fb31bea2dcc04f8cd084eb10cc1d5852d0e3609f413a9635001215549c983350a221bc433a86ad08ee553c18d8747150222dc41e811720a2138429c84bf1c191d1e5aa8b9b13da2c2218dd35b063622ea33ac3ab0a5a1c6c13e827500121554288873b287e29042554433875614b438d827d04ea58d40048555272610cc3568675197a39d233ac0090e8e0024aa785110cea045c82885390ab6385a33ac6f916be2c4c5d58b9903ba12fc48044338a5a1c6c13e83ab04ea00242aa943f0866380466e8b7f1cfa027c0ee938b1f1910ce296871b04fa0eac13a85d1001215549c985112cc626521d5c27d0cc6127c7e7896d08660eac43889eb19a64a247378e311a6e39848d082310ce927ae2ad85631c5d10ce24f8009086525b613e849f27262334b31897c87570eac13e852f0a5a182424f8663001225b435589a913d525b6254896c95034ddc8ef823a935303a400b499596be2eac55384bf17311d1e5d18e211d423b02219ce750ac638d21d5c27d0012127c3a3427584ea1bf432f8995297226a213ec009005a144413e855507564e4c2198b7b1bfa3364449c09f0ea34e2c7d9443391260cd43788751116e20f45408b9f022e10cc2704a8180122a0213ec009005a0cd42889393075609f4540c5ab0ab6153cb318b9484fb36745cf8e7119f2468408b82b7116e20f43f1827d2dbe0e540ea8a8126d5244615b89108757002401683aa9503199c9ac4a7d86be348a534c55b18bd28fe0ea95488bc308d42f0499584aa1bf425692f125fd25b62e885fd147e2a3c2ad8a952e6a25b24b8cdd906a6365242cc04712e1104e20980cc835f19340d746fb8c9a4894a1445d38df614fa016c37d0059165e5fb855b17f100f61a9835b0b2d00b601e88590d16265471f83fb005a29a42c5858d0b2200240f38f631da6174a535d57b14ba299688d8a6185aa4332529ca531a6615a46a24a5d9aaa09ac1378fd68faf416c3eb8e392109295e0cf81a11f8500f601e899582b22654aab4a51a09a3ea40be90aa859f0b3c81a4a3593de28d40c881951f8528d67e6819b20d127be7f7907f031e42aa4d7c9bb2bdd00f64ca802d007a25461fd950e807b00f42a6802c807b00f401689af09fe13e44ca8eb30a9e0d2c3a4875912a2029a4d7c03d239626844d389af034606ac0d488e314fa27ba4d7c995140502960be88e2807b00f405289951d660dc4434d3ff23ba06ca42cc54f005900f64ca8a03031a00b44d389cd09ce543c1f883f7007a114c51a9487034a268442c8621110a21a44d787a70d221e4ca738fe0946b00b447189dd0e921d6c9c986471342103c4f74a039d665c024f7c17d12f927060ce8a50935f3ed48bf91751ffe254c03f93fb0165265601688cd8012153a3fbc55b1a1500ce2b18bf0805b3d7c0168a61006518de4bd859e814b03a4b804033933e02f4016c02d135e1cd429780331ec25482016c0330e361fdc4d7852f038603a407184e7272600b439a863709ee28d2016c0a513ea00b2052c419119a26547d99131014a3ff24d7c7f7135700244ee4995a0c22214844497b8aca15ac5c7416f82de27ba05bc0d9016d0e9632883a48d7700fc35d45af8ad216ba3ffc13d0ffd25360a896fe91031a0492e4415882a253218ac8190629001606f8004906f449c0cc909a8fef14bc01992128feb0d7c1ab85968fcb27048b3463794ae05da2cfcaeb0ab62bb2019c37b0065110622a861c80674e4c019863714ca02f61fd950c806702f49ff80bd06e218dc3fb80e90a5e14b4390818d006627742068595230241848a29131216a3ff48b5910f13e6050c1098f2905ca1e443fa8306806702f41b887f70a5e14b4390868b155e1f94501844108aa51fc0d994bf09fa080c2cf84af23f200cc4409061228a44c47fe917d106e45ca440c045007e3fca41bc14301ae26ba31bd1cf0e9202f40048eb302b214fc1fd83f7260e029c9c595b5082619a4323462f808a25ea257c6370c8211d205ed39301790e365888afd057a2bea05ec837017a0564aab899e817b0e3425780bd008e20dc317852d0a5e01f40048a5d135512be41b838d08aa0634273846d09fa18721c6c837132a0e3444084af14c30564aab488188960fdca86438d906e1fdc1c6888094bb0894522438d8a5e14b452e88370fee112c0d681a9071a0c7a52ec8370fee220441b87f7083206348c08ffd1f6627d488049a98dfa181439f4995906e1a2c96f8009132922068c089f511012656af6899e906f1fdc34583fb14ba0dc4a3f815901e214fc03e89950e36)) (q (ReplayFast.packedGroup 6 0xd1c67092970a9e1fc49778395001e3504b8b82812436047c70295b71ef1003ea1488b910ee1f34ab6825b074a3a340ea800e845f48a400d8249087608bc77d424984923bec140c64d0cde4a5c2718ab5081e486c45c9253052e5712124c01b0aa20b842b38e0d013e4a5c140921a845f159c24384f31b1d06be8ab84ef20f5006e39b801b0c72022a00dc00900361cda063c5d10fb1006e00d8efa80db1a0c15594e48037006c1a78341049201b200dc1af0036092434182ab045e53940458295057a1b9c6c2842b018d08be155824906821bcc16d959905263614063c2b9068215b440280c7250a08bc70f81671b1d10ae32d82e085b7194c951429581161b9c1a082938572270a0d7c34104921b94036c2b90de6270a00dc01b069e01b46f18dcb1bce19bc387876b11861dd4558942880db3bec1a0801b06ce06ba00dc7370036022c270801b01161b9c1a0829280372ac400d8ecb1bce36843378f2b19f9006e00d806d1bc63674a0686731e5633e2036c7370cde0a4c35b829502ce01b214acd8f1e5633a2149d5990a7906be12481af1bc6114c6a641af85260924372893d0ed5006e0d7842b0862006c7658de31b3a09163799598803710c4343801b1bce3684124866f05720d4c25a9667045e32b414a401b84ae19bc124864d08620c241858719105e006c379824525ee1cbc2e88ad525ea2aa416d918b069a2aaca5f89d30a6e16a44cc472fa5f20912215cab1003611242158e951bce368473a8ec106a62a2a215c6f30856372cacc8d848857159c39b95991b1d091633782490c9a4bdc4318ad5117221dc5268693052e11dc2f141af835e10c439782451bce10ac6a842458dca09120d7ce911d2a372c0d78d408e5f378c2158d4c88931c6437e9436886b19bc48a40ed815a029c07693f3086a198c046c08d089118e615e853d9b1e159c6c245379d1a39b46ef8ea51b31114e22993ae89e70d6c18cc6f305910a4e337936e848b19343aa88b10c1a4884a3a870f1b09074e12282c303a501b644c94291162470418c831d046a2aaa00dc53500da1cec0ac81b906f60dd4004837f06120a4c29c86ad2b82032c17192851472007400d8ab711fe27244ce8681092613cc1a3835b29ca02b44ca880d23d10a4e036837f00121cec0ef83fb0a9e267c905406d80da0d940368377035a14dc4b3853d052628dc94b40b5807e02d229bc5370a72077a29bc5370012077c1ff89dd173e4c94563406d80da14de1fd81de87233ea489380db15990c8e06b896a8173480c05c406d82b206e403692970186210c1ff8609145d030e340843300de4c34357406f8c6218e4352406d8372056403688430e6a1cbc1ff840d00de1d2c94b8a2b086628bc1b4940311e6181411285fb07024e4c43480c3034a0c8c1c8846c818729e44de82cf14a209ac243406f80da0ffc0ac884303724a5c51785fb00de069423684e524fd01be03683ff252e056421988f30bc6210c0dc8a2f0bf6168c06181b300de11b2061c6e527264ffc528406d8a6a482c036837d135501b60369297086606e4482948d1376030c568890502b20cb450981390dae14da036d297086606e40368967146e06940d480c727aa0fc439b85a324161f041be88e3139a059c2438e8306aa13d48b147c1a7aa186c1c040c3834a0a6451b406da52e002421981b903be0a643e0854f07e228dc52580c7018602a451386e500d92b5656a8dcb0ada36e256ac8052b3215b46c24ad383e60a2a568c6cd0daa1cfa567c80d22392b36893907f1fde44f44b591089597171492c4ac99f3240dc0be909c958f3a447658e711b3a3a946f1493d8c9a485a3f2c7e5224d111e22394ca8a6f1cfc0ef85370d9e24f44bb40a5934202944d34a7b86660d3251cca7b0ada28e2562c689260e0a42561c0d50f052b06104821321f12afe631833b1819265611181e0832306447f6907d031e42a20c8c9951f9606447e04abda13239ca543ca8717d1203679990db101a3e8255dc6010bfe01f255cc3f52b551a8604080831ed91a7623186a10d3a09ea559d15722860b4c82f4aa7810606541504aa58c6218e435444f389261a04a718ee481e703cc35184f2926f0b9c4c748cf926e0cdc1a28c18814301fc050443b954a2acc5534393919e10ec1c94ab5a3423bea559c34715492ac65588349068232aa558ccfd067a379a557c6f3143d2aae64d835319552aa62fc871907864bd20d7c341035d107620e8aa9181d226644c8cfc95530d746b04899846a379c7658da10cde226253ccb2d14f22c741908b9c954f0d145844aa599fa0d0c5d1443188620d14757443199fa0cdc6f340ed81da553c983843089e3461484484f122f90b6ea4882db2ac92a8e5a5833716252a861ae835716412a7e03c830c930f261c5a34a9d930e0d0c6574a9b9e922e2a54cd66528310e7e1cf8b04952f37ac5da833b168d189603a9356807b2a4401e833b0c4a340a54acc0b18a92a4e12083632a4d0a3e0fb828e93c308744f04a91952230641af8d2695230d5cb4d4a8f963e0ce46934a81950231fa124c70f0e2236120e5d1e503960a2c12444a98952128c03e4a8d842a4982545c6f5057e2e82270c4e11bcd2a1e5e982bd17a92a0e31886390d552a06b2a8c1894fb4ffc055954f011a11c2538ceb5168e0af45994a69ad4236aa527d56f172d) (q (ReplayFast.packedGroup 6 0xa061c086631455038600981bd06ce270c023893b070227b40da80e127020d344fa811d2e2e162408e8101066657043e0916b221e45148988fb321e20b94135825319010386009877b093e03841a686630352011c0da81bd0502113ca5d84a30a7e141a070c96b01c1270e1b383810372270c7a18a31135628ba518c1b506ce270c13b89ed0d16063415042778702047413b81010c6629ea515c34d0b120a044ee4277823a28acb8b827685430a84ad14a2f869a4c1c3a5858901da19fc1004a2b823a00944eec9dd03f1270e1b389ed138606cc8e586c113e9281e3198ed493870d9c4f681bd138519d633a86ac92770e0413a893b0e89270e14589678b2a294a3bdc67f12ee4cf233ac22d0951135e0de871b04ea542c2858745009a24ea1b3c9ed00261a2c273818d035a0d940d5837106ce259c4e18a0727860e4c3bd911f214a41e48708fa309ae04fc07d812904a619d2503c9ed140d289e34094eb0d55259e9c5896706ce27b40dc81b50cc6128c503804b090e28341004a07835606b44e749fdac82294a4b3c367035606b44f681b90d5a259c4e749ed837a153a3f3c2cf0fce294a498ca5314ba24c42ba912e93cb299481a49df8d561ab433f96c693bb033c10049cf831a0c8e844910f228a44c41918ffc878f50941e349c9939206040c1900693933dd40bf8f828fb7273c0bf81811ef507ee2e181fa8ceb1f6c15144458862156c33a412d8e4a04b21e3c509122a1b844f242478e3604ba066c32d0dae0cbc123925728fe06cc1e380cc854329042228a1104262a9c150807f1f09270e89c909f03023e72227d3eb089e271419949aba60e4a124cec2e70e4a53ba33ac3470ce9266638e81fc92ef1c744e396170bee12423e4c26b0f9125c6b298c7a92d74ffc1454967941a4b9a4abc13f0259252eac58241051618e42bb43c78e06241401589d5078d24f6283804d13bd05ee0d381a302f6142248ac6c70d9a1422404c45b273d14de7d18537214904b6173812c8f871f0c404417b8dc2133c0bd489b85ce4ac244cc9fd08ae116c7f9489781ce12da449c7252c4922068ee8a08882709ac1728360871f47f4209844d00ea0e3a0ffc20103fe008403980cc906320c475a4413ac72104c22648438686166a25bc467096d20c64f6855b12e120be9e19201243120361f3848925221bea403c52f0a5a01f22d6c5f90b59201619c834319210bce1a1833905e51fc61a6895712ed11f619c834308f91dce3b9901705a240e23e4c26f1fa511f66558a9d08fa328a3e0c22503c11cde69182bd1a251cbe881914904e23fa20bdc089065605ea085c58d02151c2e1f385c6825f048408f9393025d1bee1f38524896f0fbc25b46b5a65628f2328d0f31fb1111e07584468a6f05f482144c5a07e42840be8f9e8927429c4e8904484c3077432b826086d305f482e40138026138a149ccdf013e380a009c57300264a5a13bc2ab06ce096e1a6838082df1bb4385401382de0da412d80130926138c2b9891d0d69004e271829304ee0d0c00986511d6a37447208d8c80270d0c334840f247e0d941a584c50e065b340f385370ab63a1c74280131a7d14de74c91a71cb90a4e27186b504ee48fc1a5938b0e06079c2b9855b140e3e2c701425b84b6138c1b485370ae60a4a29bc53709c5096e271816f06d2096c35ac6b50ca315cc2ad96d70e6d096e271816f06d209dc29b83c90d6a103c2b9920b0ab619bc3288e8b0eaa22e450a82491d0a199c2628d3f05361bec2ba825a8d6b156c74446538ba21ad2270c4e11ba9151e2a38dd884b714d479f416f8ca605bc932893b1d8d05be2718573241600241b484e302de156c3378cdf1d1637241b68d8282df194c271840f0ae60d9412d84c514b2486c3e8837d02dd096e271865306d200241e4866f0ab6337c7458d3f282a1bccab6829b11723a1491387cd0cce174451f825a8e530d1c547465389c60da400485378ab615cc2a88cdf1126380a1e4c3470ca50e4e1a18339068e32ca1b4c56109c505be1b38689081e586c90d8369258225fc15286e102de46341e4838b2bde0e4cb0c4493892614da387c9bf0701192e3258a308dd33ab48ec8e1486b3175c1ac46c18d024ffc3fd8a7c8d7f1b9ca0b43058df20d0c18246b9894a198c22746b78e22360a359c3431999194e1a18ce68c731a1c14844eb846a572c3e4884f2382226a263c40509d60cf426345ef8f9a17ba30bc5db0dd1161e73482bd1af90c162c181dd0609151e15e8d948a7b0af464c44c78d66131a147c46d07e601ba11fc23f051d0f0e7d99159030641821c5c685078617e4b0c40118716004229bc8812b1a1fec9ed93ff0e5113ce382894a89c706f400744e1ab0a3ab2263c6bf0d721b049388546896b1c14b37448780fa26fc06744538dfa1cf2201c711080510ae4618775284d100e15f834106a6100c30b8cfa86b35b14ad083a485c31dbc40342db8b0e131c44b42958dae1d02007c00f0b450a06120868305563efc51d401b86ca0d2c19686cf0ebd003e00d8365001e00241a5923f2a8652347368cd303ba079c1ac400f801e0a04149d2970a9e3c32140c00f09c6154494b8a270d02027c53e8fb2845f0364418939e801f482c007822f003509262ed935e845f002491f808b2a8635fc736941d19a5003e00d822f1d223a5472a864d2a86) (ReplayFast.packedGroup 6 0x96c91e9195234654f413b81ff1086099415287d109220a8428393e112a20a02150c01309ce063443583c1050311f43eb4097a942000c1be80970a9e0f0a04bc0032a7a00b6001837d294200b4004898323ae025a12dc9150d6a57f20ffd13b1fd641ec7d2904501aa01fc44287a70f260b54a6381cba1ca52448824131a2aa3eb40c090ae812f483417990be80a35284016c54f0459000e0988009037a06d4001853f00ce4cac0098281070200b41a594a10372006c15082ad146e06941584003837a004c098800905020e041a589830e92528400d84e7031a0e3c1d08051058e068c0d293e9122a141c02683c107961244101800308ee4b74232886b08c21064334875d012e191c21c81cb0b6227940ff839104b6255c80182d520dd0e4681f8fe520ea27047cf425b942e156c17e8d7d127e364a0ffd07f1fde41344e08fa8800706342f18201072207fc00189a50f82096a163c013003604c414083a100a20e3c0de800907020d2c4c194a1037251fc52882cf098a0b1c98983bd026606a41d683d10c460eec56989e90a0621521d6c59b134a0a6c1d643bd8a0e12dc0d942c78aea042e8598fb102fa417a028c381069600243a481b92a4621a49ff938b29f64c1c562947f0cd2008416391f904020144b7c848f25be042c24840518cd21d2423696d90a021d6437f805124c50e860de813100120a041c0834b0f6a260a1c7c13105020e041a58009037a006c17dceb5130616ac418851b22d10ac64188a50855b002475a834b0e9206e40de84e7031a548c43493ff271653ec983866900420b1c56291f90e6e08042ca8f1d14ba1d64b7084430a02033a150ceb50542260a140c131036a06f400981ab06e20bec48a95fd07e2174a098d4a1037206d40de801305020e040988275111e1d1491d88cd148904c6a50818d0262068c0d289ed20c2451419182d5292243c212dc2ad21e904c60de801b0502528412d89ed0262486c8b589f5226242d48a293ff04260a2c4a58ffd043e4f4c4cf8aa6826327b4140801304b60c3c0de94a1037206348b589f5226242d48a28a1d27fe1b847fe80d704de5c5452987950262202c90e8413221d096e140825a855b15d43489186850352840de81a706e20a04466822c85030dc41b281bd0a9e09f62229158845b418485a817f22b1042e0f3860b0459038609f889a819f0d9c89640cd803e53ea00dc01b0346004c06780cd055e0ac40da837d0ebe245451e95fc819b006c0668381019e198400981bd036a03843ae8009069606e48ee854d0cc203843ae81a50ff613940858971050209f44a88506821719843a4871d0cfe042a140c971079e128c13e41ff851626f41c88a6b0dca278c3fb40cf819e0a0402683f103fe0abc4e54281837a006c0d280cf03fe006ca9e94870026139c0c6854f0c3909de8268fa9030645320ffc0cf002603341c084d7037a06d429c853e81db297489390f904e23f82067c01b24be06f406795890aaa03b41be83c281db004c4fd801b24be141c0de81b9034a033ca7c85552b122454273818d01da2a4c0ff93c32e620e843568d4b07de1104a5a41ff803606940de80cf0aaa273a067c0130a0e006c0da81b9009a198c06782af07da26c425495230559033e00d8013019a141c0da81a50ff6198c0de804d01da2a4c2a7896713be298c06784a881db096c066c1a70035030629489fa803b09d44fd401b8026030415782ab0562006c02393ff035a0df40de81b50352124406689c729420a0433091d72d3e1d7c2a6958d2bfa12a41c7401b81820ac41558013036a03b406081bd06fa006c48480c1003656dc1bb81b5037a0df400e8a130aa20f0a00ec1bd0726134a00dc0c1037a0074004801b03fe0df48eb920d294242fa0ffc2f3130500760608377036a06f41be82af03fe09dc1408589065e0cb4aaa86cf0a9e4fac46886a3094612a400e951885030e4c249427781820ddc0de837d05620aac50483930ff6153c3978a5283ff03041bb828081db47844e388868183004c0de81b50182198407681a901c21d742a680c10cc2004c0de81b501da06a4070875d008e06e424f8277077a128c243840d10e207fa1ded6a913bd09de009877b018206f400d800901da06a40da82771306127ca50804727fe0e04330875912e209f44a884a90a0e52249fc81e714a213144de82e50ac6156c6bc42a18ac6156cb4c40ed8026030413b868b031a03b49c583bd29420a821dec0ed09a10eb617e87f686cf44ac7f0912908b2426a140d1cb036503b600980c104ee19840dc81b501da0d9c14092df13ba277c0148021094653ec20683ad1a9652ca1b3cea71596128c20642818026030413b866105023a9c341897712d90a060dc80c10cc2004c13b80ed050206f4a509491093e294426282cf14a655ec13788d2850326ac21f89de81db0304a50801304ee1d240de81b9036a1a2c0c682812d0a473c96f887b05424c1ca7d80ed004600840f386752a021a64ada42818026030413b828b2942127c0de87e70026030413b81bd003600244c194a1093e06d4a7d843f00421ab43e09557051624c213bc1b5037a06ac1b8875f01c3245429c85d2818306e40da81bd00260d9c1c089c3008e06a449d80e104ee0a041a68589089e562c06086d70dc21fc449e850f077a14fa227c20125ce271cb3f84b10d59)))) (q (q (ReplayFast.packedGroup 6 0xbc2087c6d71129026603d8764812f0f74239404b8caa0c4200bc9150fa500367af80170da61b740068067009615ec8e893d480970034b7e801709a2013402580490b1a38f453f400d812e1b4c006812f0b46025c00686d3025e000c3f94097813218b4365919506fa025a04cc00d0a9d025e04b813709d5025e006858b0b22025c04c81ff0541026600b858b0b1a164430581e5096e3cc204bc0170c6a18b41bd80e92df2043c35481790132025cb8041378b1616440f3400d8afa15ec006410f802e18d42c5862d0b1a1aac305400d8c5a1b2c00683af2329026600b858b0b1a182c5d9400d821e134c09b88ef001a18f431f809903524d02269c13724be043c1d786dd0da6142400b863f0dbe16342c7833109ca0dfc79c839312c23d2493d94ff1c7904de08783af09ca4cfc1bf8ee8821f18fc1d786df021e578c19886dd02961b4ca7d93ff003e5b640de81370a0a5b2479c839309a5043e1d786d30ae61b7431f86df0a12043c4eb85010656138c0bb450186ea05e499f8ee8821f043c1eac15101d2541a1d7c37b06fa05e2087c6dd0da614242b986df0b1a163c08793472db20f5471e83af09c616ba1d7c3af072a3f4471644e5802e18d42c5862d0b1a1aac0bc860b03fd134e00b86350c5a5c0a0bcc0170c6a162c316858d0d56182c773401991fe156c47d40178a02005c00c811f0b1605e43bc8ee882f3005c031801906f6292408e84ea802f005c269815902f203c41fd807d0a021b4c365873f044a048477444d3adba05e600b80f102f20fec065417982ae005c07886c520d5005e00b86d30d9605e426988f30e7d134e280801702f213949c98ee882f30dfc26940178d961b4c3a08f5f06fe005c28086cb0c5a46542a740178da61b2c39e8a4314aa18d40bc86070a02005c31f86df0b1616340de83752dee0cac1469465153238f45c48b85170e2cfc2dd8b048a031b4c365850106f61cfa280d6fb07fe3d7c13a815910a513ae79c8ef905ae3c5a272c6d30c6a162c316858d0d961aac275873e89a71cecb728e3f1492005c1d783950b165bcc5d342758a5209d20ffca49075e0e542c584d2802f005c272815903fe000c90941ff89ca056400b81ff01de143a0ffc01709ca14cc28086350c5a1aac2728017075e0e54369863f0dbe162c2c685910d96000c0f3931f2e025a344c880e30e7e0dd4962832b03fd14ce0ac80e90a1f000c0e1450189ca005c13a86d30d960dec39f83ff03bd13ae112968c89cb1b4c365874109ca01d403080f1148641aa272c0170da61b2c3a0800328b905e636586d30e821cf436e96fd02f2141200bcf5f00120ebc1ca80170c7a18b42be844d0aa505e652a8a42802f0ebc1ca80170a6605e408e801f09ca03a42bf895e82f313942c6858f002e14a493f85310a6615cc1d783950da61b2c074857f12f2257c27194a92702007c0bc8ee31ea23bd47a5959f1db60f840038f0889cb15ec00bc6dd0da6005caf185090ae618fc36f86cb0e820dd42718ee0802f15cc39086d30c6a1b7431f86cb0e7a1d0411580e902ae13944d8850509c60dec1bf96f706ea4e241468e3d1e260f2400b8f351e1e3c0476e83d701f6063c47044e5aa5a02b226bc33d09d5111e00c8063023903ae07584470159123e61c848f17e1134eb798ed3047512de31a862d096e1a9a268c06700ca353a25bd6e70d5512a67d490e704a6449a251d4ff0bee26c20bdc9ad05ce05ea249c2e72111123e15e8c06890f197c33193c91dca1ab21b4cfaf06d242c223ecac10eed119607782b288c31c443828c0088bb0d1c35943c787de0f1a227c167182d111688489b920fd110601195d2882701e41e8c07b06190f1e21f8a5a877b00840f043ad868e2a421d0c5c10c150e4622e881085e70bcc60b438f86860ce465842fb977a2eec15e8bce85e7059c63042a183ce3cc213bc0e928b9091e4e48ac883ff000c1d58a9d159d0146543835b06aa2fb2016ceb517fe0af460a40138e36141c48a8509009a1f4c34b4003802600b4123800306f600240de854f078600b400481bd0372000c1bd91dd00a100b6001837b06ea00b40ff876104ed07fe001802d06ea0dec04b81ff120a4b0c1e141ff80060e4c016837b22b100b64f6800306ea06f41bd815700260c34995827703fe15340d1802d247909de009800306f60dd41bf8157061a01ec10e82a102a6088c04b80390b3609da150ca23051606a415041718e2e05c4015427d8f92194204bc0e900060dec04b827d0ec619a4056427d80060dd41bd80e91102000c04b81bd06f609f204bc00302ae0c3403d938b2a1e004c001837b06ea025c4f68157061a01ec334843f0542068c0018157061a08ac1bf86ad037a260c0a9837b05f62684471817f05e50bee0018375037a0bea04bc0e9012e068c50442f3a2ae0b1e2ba9154856308ac54f861483ff24548ca863303fd0ab673486e919e10a9e34182a70af10a863b191952a1e2452140c031006a41520bdc2ed21fd025e9838097034e1dfc0bd41ff812e069c0b8948d06561b5c49e40978a0e01341e3402d8d9e0cb200dc88f13621d12001c1bd0006004c0da81b906ee0df400d802d00121d842a6923d0d9e096c0d1832c805b5284001837d0a9e41848ac82d32289006ea50800306fa0ddc0dc81b50036004c273818d005a068c0d280970012) (ReplayFast.packedGroup 6 0x235c1d1878b0f62028c0b58419061e1a8cb1943a387ce004483980490ae6203c42487810df6080c1f691b3225644cc22b85d90771026607c808108b6065c880809929ce106420d84210f221e3ca7c880f0f5e44ac0b585e10771076e84d857d225a0f9c2b993ff00023f844f9845b0106065c11780b30f221e5c42488390916193c337806b206a00c40a287810df6148437587050bca0c0ca264089802241cc2be912d07ce15cc0ed80e927fe3f8422d8089213602b60cb822f083202b2044c1050112068c0ba41db802241cc03582cf010f04140d1931880d700448e59072802315cc2a5912d0022426c07d91310af644bc0c984ef02820f9c180840b11c21e8c3d387a10f121ebc3c981db206a526c0358f9729fa110c04394f910ad01ae07d912d008227fc040817d27de3bb40b58337060601aa0edd1310af644bc2778011213603ec0c9840b0f4e1e4c2b9854b225a054422383d51f2e27fc0ed80e310123f820edc3e702820104277840b0f424fbc10187a7104223840ed841f22520fb48d9912b2266115c2ec809683b7080ca6b848d225617944d891328257008c4af4011a262497c81a81db2252152c89685730af644bc27783e700223f844f9819d000e221489587a729f2208420c93ca8023497c81a912d034a4ffc4a395291f2e1a2422a89ff025610640088177247e154a095c3e709de03dc09e803100821224ad4880d106a1e94095840b05fe067c88d8375224d076e1ca925f03b6526c2bd913083b7497c81a813d0a9644b427b85730c5e076c9ff8f9713fe44c42bd84cd225d076e2a5912d24be40d409e862f09ee0f8401a80410ae627cc24495a9106a20cc10188150746076c9f290cc8c5f1154a94860788b63f8227bc419083e13da2a5c57d226113deac48f9681ff03fc0d29266899f064c92f909a87cb0f9489943bd8832107c9d69128814f0ef405344cd89de3d3224cc22b13610a3e24c828e886f07040df807c836f14a4266406580ca18243038437099e14a437281b6899f134421bc437099e1336372823c886f129427b84cd086e4ffc35a891889ef12942c084cf899a019430486072a1214a49328918899b08f4266857324ca1b9426744cd80ca17f42bd893280cb019411e4067804653ea032ca33094a01bc26686b900c6019403396e8899f138c48c44cd94660dfc954415589f213dc26684cf0db614b438d852f10b209d429484e708aa11ac3188645081e465442d854b230244c48be9173211218bc48080df12a600d441187150406017409e815520c11c5602380e3100d162e344868723f9066e0cd82ed2742531a1c9c3930b151c3e04580bb817616fa00ac3450029097632d92b52ad60972372c0491ca118fe97287d888eb11d43f4846a8b7f18fc2df465386965a7a31fc56b1cc116fe620800316e916568eb823a89d704dc9c084a889bb2a4cb5484630c7d134e2698c1f0ad6380a269c4d11c06156c702442386b61c44b3d43f9a55a152425292990dfe24ccada86ad0cfe54041fc80230c2201cc0534407967a1b945bb439b945226fc35542958b2a0a545b8856716e50a56269800909d648fc37c87b700120a542038b51170a0adc1cd86550b06002414a8b81080a12fc76488271056218421195f3116a11dc2df86531711101e91f87b7056e101c28a84bd09ba159c5c845958b2a0024b878a9a8dd32cd438a8ba88b2b00242ca46e5add62c0a371c52d04ea14bc38746df94ba449a36ecb071722077430b46d38ad62e5a215c42b0b191b2e0b3816915b9162e2c58aa28d8b1b9ca3546b58d0211c2359c21d25551aa6354859b18a51aa62b7856718bd17ae5fb856717e9166e2b5859a86ab21045908355162914ce32f82830bd6404c2ff8a1883ef133c0fb81788a0314041af853280a31fd402846a7ac5a10222f0c2b90bc11a962e88c3519e623922c3c5871b811a8e00489e68d3b00245e74699a46e515cad645178bb625720b0c1610a2d113e0b0844e8adb05840b38c08824b04944f543798ada30f21b9c35d1b0503ae1b983790655003600680ea8d2f003444e4675801a1a72049c00d01250a160068284820700340814189801a0622328c00d12fd0246006809084f7003413d4647801a548231fc00d24a918f6006953084ff003413f4635801a551a316c00d2a6d188e00689288c3b003495e4615801a1ce2084c00d0211178e00694068ba7003432345c1801a1b8a2ddc56b0b5d16de3268d3c875f0ebc5be45af8ad230ea2d5d6cb18c1151e2a38eb48b3715bc743459589d60af426945918c6618ec35244c782ce131a272c4e51816159cb6544e589ca31822c7c34706862f422c6c35d28e913ae2758b9688f312dc23c458b868a0cec57e4171a91a05c22bccc2d186a47645e0453386ba342a280cbf706b62f7a275c567171513962b38c5489a72cac2b38b2889a315cc27144b78ad615bc5c0447995d6159c57444738ad6397a216cc630ace315a1d7cb27057a2cf2188c66d0b6d0bc660482bd17e502e605695b700e602e215dd4170de21b9c5be42958e0a591205cd381015602b41458021017103063678294803b030400e4179886626ba050c2b702f1026606a80a080f301e404c40178a5a005a11fc687047d0a862168ab883ff00d49de403f807e11e20f6c915057507961b28a1282f30d6c0f6413792b2)) (q (ReplayFast.packedGroup 6 0x15c8918381226206b47f0807707ea0fbc894912b08be254a03bc07d2df21b9447a81811f2d016e27785750599015e01f907309de014c0da818d213603ec20587ab109a050401a801103720dc403b9127063e15d44ce912d07fa44ca029c03f20e606947f0805300aa016c02b815102ae40d488d847d000e085c307912b226602660e4944880a700fc83984ef00a6446c0ab8057a4be015a03bc511001e5b6c37283d700f9015e0d39127034a3f8401f907309de144401a8011206a03dc091912d01e206ec03e88750dca43e414582711325014e0d39127007e41cc0c6801105ce255cb3e800324be27c201ac18d0406071417b8053225e051c02b8035224e00fc83984ef13ca04b404c4035806a069c84d4057806a426c03b811a80a700d484d81ff00ee004401a909b034e00fc83981c5040601ec0c680f700a61c8429f403580ae07140c68011006a00fc839813f01f6028c00784e702521eac4268127225e0b34b6d912d07c60792093c03f038a00d40ae8126814700fc0e2803500ae0574051912f024f049c1b8912305a64e4c81a4127a7fe06ca051c575226210fc8964053a0e604fc17b912714be53b449b403580a63e5c0408057083200d40e2818d002200fc0d69073224e03ec49b87a30f12000c05189ff08ce25f2029cf97010200bc02b8419038a080c0c680011fc2035401f9073027e03ec09394930f021e9c3c589370146449c0c08052824f00fc839813f01aa01dc039807b024e44b41f49133081a43e4174845b0f05049e0939129087244c2093c12707c9015e02b8fe1000205740ed938b1f2d076e0e2803f20e604fc0398011006a080c03d818d005e03540ed912d09621154a7c94e722521e4409383e50f01076e06a809b005e071401f9073027e00d4101818d03b61dc43c6845b10f9076e1f094f92251015e01a81c505ee080c03b818d00224e0442e8f97225a00bc4ff803f035a41cc8938a5f008204fc07d89370f521e9c3fc951524c20c1c89483e70e42594c8974035831a44ac01a81db2136071401f907301f6082c3d3879300ae3e5c89893812df23f84a82912c80af076c84d802f038a44ac01f907301f6082c3d3881f027e00d4039807b0022098c02b89ff0962115427a83b712a60e0c1d4912884c70114101807300f600443fe926122660f741ec83db225e44a489696350c0212e2105c03f20e604fc0c68f2283b700d4895807700e600449dc8f9703b60f741ec83df225e44a489996530c0a58d20ffd4872069079621e9128806b00d4898405386e2448a01ad12b008a0714101818d006a3e5c017803f20e604fc029912d13fe0f6c930877103b61e9c3c6909b2a0a03ec7f08937035a449a029c1c5007e41cc09f80351f2e00bc20c912b05ee01dc03d818d002210e489483d9070a076c84d80fb03ca03547f081ad224e13d449b80530f4611544098a6d073a07fc090949a83ff01dc03d82990a7e57f4304871b0e7d07961ec80450406004493087a704c604a489784e70531076e0e2803f20e604fc17b8203031a06940d38fe114be035435d845f27b900d620c843f088644b4894912b070a07140c6803f20e604fc523803513e60694465909a806b01141f0803504061dc440d820b00ee01ec00894f32b5207fc28941c5a23600fc8398223219a01cc03d8077136643e41bd91eb22460bb400182d7206a47cc84d81e529bd049e03b8011242600fc839812701f603dc84d925f2069049e0c6803f20e601dc03d80f1081a43e41748225219a0714017813f0082049c3d487a30f8a081416a8265206a0b4492f811d2246426c00f83710102449c3b78271070a3f8426f912a807f0044024814b239640d401f912d01e225cc909909b035206ac07c80011fc206ec03e820303b644c4167c8cd0a7d076e81a909b01f206ec8939131225e076c84d8083206a03e40c680112df23e5c06a82cf29360d9e21c854c859f051408c879f0f320fac3c69133298e103487c41db859e5be489841bba06a0f5c1fd83f507de44bc894949b225605141c2845f09da0edc40e879b032b000c08c4099844a44ca02fc71b0e82462c447403fa39640d404c837b2236050c043909b0062052c0248011007e070c0c681a900023f844f9845b273e1e443b3913300be0894530405f80fa46cc4d883ff06ce44ac276912e807f472c81a809906f6446c0a18371224e021c84d84770062004403a80e301d206e43038fe10d423e5c1678195276e2bb45728419083e120c23f912915e600fc02f86810c1e16942374099a39602641ea9034815b0b4c8914099a39640d4043909b224605fc07c9127062602640c681a91fc227cc041845b0e5a4e7a04cd123010e426c0a58135020e0cb48938313239640d40bf970a811351c40594011802244c2035c2170ff90046008857b225d004600890730afa01ac27384ed2256052400890731c76426c89683e70ae640d40a280891f2e03a49ff8fe108b602b2044c031002241cc71d909b225a052c4ff817d011206340dd81a900023f8422d939f29d21e44894878104060fb2044c011271241ca035c01120e6052c03581a3204501ae044857d03b601ac84d8f97206a026441b841b86e20f561ba83a3a2460b4c88d4099802241cc0a58573225a0f9c81a814501f2211c26d85112936135404c8fe101c606a404089ff005e) (q (ReplayFast.packedGroup 6 0xa9a11cc019073505c600c8170843f006424e420b803216b20ffc019100d07ee00c8aba83df006442a41e5803208f20edc0190b9d071e00c8678838b00649194189803206220ddc019132d06ce00c88f2834f0064357419b80325a2a0aac0190941054600c8a28829f00645074141803246ca09fc0191401049e00c89e8824700644ed411b8032275208ac01913a5039600c887281a700644e540cf8032220a065c019138901f600c89be80e300644dd4063803226da015c0190055018600c807c809b006406540498dce19343a788b710ca22e443b92750b0a19b42eb8351265e1c1cae39601009201c434981470802554443f87bf04ce071c0f740498cda175c18894670d25006607280d3123e10cc00c806300c2143c072804d009215cc2bf857d0a0e138c06741098ac2015a072c04d00920394283856f0ad629d2072c18d00c601840e1857f11b9033e067892a81a706f400c806300c2143a067c04d009213c201ac13f0069006600c88d90ad623ea00cc1bd003100de6188c1b185a00dc61a40bb8ae215ac3c240af891e15a42d540ad8e0a515440b40a7aae631f204ec71d0d0a490c9b19617043e0ffc04e852b014e125c03e905308d60394541409d815a1f840a793632aae1c74342961726c60ffc921821f015a1f840a7807d0be61cd404e80af092a0b8c8d29409095e105420b81090bc600ac16185a0815f11acac186410c8d02b69b183ff2486087c38e86852c2e0564aab807d0be602b424a953a815b1b340aa846c814f4d8c1ff9243043e1c7434296170a524a942959361092e08e403e846b08da522c31880bf12464f0c36685b08147229c23a409d87964baa03fd45b26c501de34488d480e3084c10b869480d3490c9b186250819016e004971080af2bb402d8c6d00d2303c1a08057179219bc7958bf880d3016c6368aed17920d2402b80bb011601a45f0896f00e222e42f78c2280e3015c14d823115da0d24379896f2ada097445c8c6503aa21dc37e8667263a0e92034c05700b631b45768bc906921bcc4b788b9116e22c450a87cd00d2597420c87e304821d2c02b8aed126a1a2420785d30cce31942c1892703ba4d7c8c985df18ce02742e885dd26c62fe46278711056e27dc16d82df022a1f2a034caed00ae016c636896f117220b45e48c23013e48b4619868914fa15547d9405b80ae0024045805b17f22f2491f941d18c9016e004808b10ce303a02bc70f001231a402b8c6517922bb463685bf26ee22e4416805b1846263462c405bab1a597202bcbc915da31b42df93771172016c3418057181e09041a4874b0cbe17f425682550ba60e540ea82a108522a9461186232cb9016e5e48c6d0cb62bb41a48be10eaa22c4306924f17f1015e5e4805718da2bb419e8bf92a2249e445e939480af0024433808a80a71964034403f801e2bb201ac20905d24ac2008c03f20e600442679035033e106c8934011807e41cc029912f028200d40088057206a05444a6970524263e5c071912d1fc20f9c02d912306f60dc488d912714be497c08e909b004e03d4561898f133a115432487a72266532423e949280b7004401a8057206a5c144a68f97066a016c0c0953f2135016e008803500ae40d44a689d9002200d40a8931f05b9015e0088035007e41cc02d912300e23e5c0c189d905a6446ca2e91eb01a6038c7f0807f0336015a038c035002209dc88d80ad00b700fc83980f7006200d4008931f00a644bc1bd83712236449c52f899d126e246c89987a705aa433402d8071014e0dec1b8911b05aa43347cb8077225a02bc0518fe0815f00fc83980f72236449c49b87a70f2601fc06a819b129243e413293c2814700d4008837b007e0dc452f925100a644bc8398f270122119c28384ef17e901de01a837b007e0dc452f911b20e603dc89389370f520b5486687a70f261e8c3c4880b00a644bc4ce91330062050402083e701ba498423e81c900ee3f84051909b128e09941b0830f02ed028e1de88da80ef01fca628949225609940fd405b8f2600d40089251263e00fc8398053225e05040209213038652fc89680d301c63e5c1f38fe124c201fca62894908fa44ac13281c903f5014e9c99035006a004492881590a7e014c13a939080a7014c1d14057a92243e2029cf27002200d4029903502b200fc83981c324a209dc8f5837506f6034c0718f9722463f840c1807f13b214fc0cd800921f220bc4b44053823e18545014047a7fa4e7a01ac03f20e600d40c68053225e056402b909b01f6016c7f0804701c60b8c0d68a3d00fa44b4893912b07ee13d489494dd10461eac49b88852236054c81a405b80a644bc01f90730022016c27384f522560fc40ef405b815e015c029912f031a016c1fd83f707e2033a02dc0350922015c01f80af036641cc84d80fb031a0134895845f00b61e9c10583752235016e3c9881f29ce54144a98f97225a0a74894405780a644bc0ff81a51fc2015c89689f300a644bc01f9073006a19f4895804d07e2124202bc1a7224e06947f08053225e056401f9073006a03c41fd887500fa43e414582711309014e01f907309de06340088053213603ec20587a30f5e016c896805706ea449c0d9837b224644c418988ed29563e5a02bd11b0022063401f907300a6426c02d912d01e213bc0da80fb08161e9c40f8511006a) (ReplayFast.packedGroup 6 0xd2c38181e704c6000c17786610ebe137436686cf0f660c4c18c828f0ad615a40a643198696198400184dd0ebe48fc3668313022e0c4418c856b0ae2332218ccbc10ad22f1a189c66100121d2469c86810936282c49182af0c7a3784308431186865aac7bb809f1c1e15ac61242ef80060bbc1888c710ad63aaa188c1172d5633bc2b58bcc85df000cab4429580122474177829500061eea14ac91d060d098e3a482db052a000c48c86a91a721a0424d866109ba0abc13142e38a020b8a183c2eb06363a8a175c55b0ad6015a16dc2db0fe50b9e0048cf1047633bc171c817118e2854a0d939905c659f414742e38696481c0b795f314410b7e68e94131a3e15ac0de8bd484bb0974296852f0e76013407881a685bb045c80842cd82ee294215fc003185230142798bd6857735ac16e8dff0e0a0b343378b4f057e369c15d8c1d05fa0d7448188171bf2230c91f877512de380216ec2cd00123804a0a88b10c1a0aec60e858d1ad50b6e00185a2859b0b746b5818d05b600246ff8dfd0cc20b346fd82bd06ba0adc17e8da7247e13746fc892f1a510b6e6b582db1bfe38041668dfb0ce632d414c835d05b90b6e16d81e51bf90b366fe82dd059a15942df89c705be17dc00c42dfa6c615c46f642dd8576307216dc5bf0ab605ba166cdf3169e000c2b78c1c857f0ae419c8003150a307215dc003169d05be147816f0012161c147c28f16e50a9e503821f2b810a3e0018c3f051e34d433d835f054e002473583470de6334432d82bb25ed0a9e0018c3f051e34d41af867b1cd20a9c735829919a10a9e1478d351cd248fc73182a71cce23e46be42a7a47e000c61f82a70ebe5a7c36782bf0aca16fa15fce63054e000cabc854903ce37d466887b31f150aee3888d7c854f0a3c69a8335069639ac66886f30cb6108c6be428f96e60a3c0018c3e851f35f45b9835d054e399c15d92fd0d9e0a3c73586f3068e0b2215dc35d066a0d2c18c8e6a854f0d74120868306c62a4c1558cd127fe0a3414ed49109510a3e004875f247e39a47338e6305fa240a11ec30f031a0d5c0af838682df37041878e6b1afa161c0b78cd1067e10bc21386ef00da398a0b7cd7d057e1c4469a8b0b275d02b6056816f093608e60de895482df0a3c0b780ad0a56149c03e870504721bac28881a70ba21c9c45488a3114249d43ba860d25c20a9c11e829c854f0044382875325322c6c335867f249e12d413585b916610a765a98569169908f6541809d0d02127c31f8b5882df08f41388b98815b02b4294823d051e144414e816f16550a765cc8b9511461dd415d40ad847a0a3c38282390dd6144414e8bb5054e02745d885d7015a1c9c96d88a30f7a0bac59b42a7847a2d8a14ec239051e1bac28885690ad6031c14e8b2516d6505c45b886502dd0a7614e828f04721bac29585270a22027416682a71636210492796cf11861dd48cf8b0e859b2ccc9978b30854f045490d423d853a08e429385290a221edc1a5923f0df215ec329926b11fa0d3c0ae82a7047a2ea45ae88df172d0a9e2bd829d24d60d9404e8954847b08f445580ac853b06f4063856b2ade0a3e2948b9704e315ac12ac1bd018d08f65ad8bad0762182c5d385d52ab508e62948b7d0e0a1444138823916fe1b9c58182550e4e174411e8b7b0cde0a6212ac8a30eea468211ec52b0a4e01f4356849b051d08e658185110a522df4138852b0a4e0954a0c829d16f61a0c3308ea7047208f42e886010ca6101a14ed39919ee2ddc91f8b3c84ab09c42948b7d0a56149c0de87050a22031c12a8b3d0f6e48fc5938b4f16ee0bf415b865d273207744978b7b084a2de403e86610ba23d6a12accf70ae22dec12a8b6085331bb43828ecc84e314a4295852704e22c9c1d78841022a486c147cb730ad22d82138c0c706ba2c9a12ac07d1a7102761e5809c829b031c2bc8c1a818f09c457b82551162183414c80150a22031c578827115ee2b6c12a88b1116e21943f188b9142a2b7c1a2816f15ea095c1474015818e2bc41388af715b6095445c8a15029a00542e885ed26be2bba00ac0c715e2053438c8adb04e22bdc12a88b70fc62b7c15b829d05ee00542298aee853b2b6c1388af704aa22c40638af115be0d140a688b70fc622e450a8449051f2bbc2c181dd232627dc573414d88f209c457b825515ea031c57888b710ca2b7c20485d126c65302063c28f15e609c457b82551162183445b9247018e2bd437387eb15bd031e23c80c70a52167a063c4790e3609c457b828f15e6095456d88b924ea285445b829d15c21d2c379892715de1bf456f93790976141428480b10766191c0a680c70e850a761388af7051e2bcc3378adb06da2b7a147c29d283209c457b825511621834147429d854e0a74578827115ee095445c8a15298211e49a4967526c62b8c57785d1116a2b9a153c2a70c6d0a7631b827115ee0954458860d117249d4923834f053a0a9e24d94c0853b0aacb5486ad11e2288a14cd419051f493c56f42718b3e099e0048af504ce2bcc56d89e7247e2bbca0e8ade84cf198457587490ad22b94340849b141634e4b54822904c718f4238828f003109562cf826315e62bac1338ae329820196032958d037e0952133d2410ad21bbc3738ae515de25d457a4263a81e2b9a00cc019086d097600c86e284ab0064299423d8032))))) (q (q (q (ReplayFast.packedGroup 6 0x11c8aa83e70aea00cc273837506ee44ec00882130b8e212cad496572d0e106422094fc81070054822817d01e502064e880f2802b002c04390a70102020c7d293ff1fd6065c0de80148107002c01984e722ae011c8aa83e70aea411404390a701f2211cb2b8081028a00c406e808929ea1064a7c9153008a115c0de80150106066441a914d09160dd4345913b00be42f4035889321ca4f048ad408981021e2c0de80838016455c023915507ce00cc2738575208a05144248525010e429c07c88472cae00c40a580150332065c8a68feb06ea038c89d90bf2d0e0bf406681408103002c8ab804722aa15d401f40478066002c8ab80f105c602248539159010206a4099811f208a01740a280f90b7e020c08c879d008e5b847d2408185c60202066d13b22ae08641108225220a00448ad96870086036c1f591fe8167119c8a94047831a06a40238fea81130b8c0788972806700cc9c440818296484a019ce3b214e002c8ab81a91fd60524822915909a200cc8aa80f100ba0204041d6f913a1020682280f922ae0514041818d02321e643d6816b061e078a02ed65705420fd421c8593096253e441e404781061e443d894e70ab205b2019c575001d002e00580278af64562005c14b0102009c00581332425002e01383fb144a021c853808109fa139c0a58135035206ac7f5914d041e002c08f904480173fac0c683fb22a60444019801101ae002c1ef915b043e089489d82d521c900ce11380d3217d002e0188feb0106080c02280b3008e1e440058781028644ec1158227043a456c13e81f12209009e04390a7010213f48a984e722aa0f6c013818d035204cc7f580d92a0a1164023878f22a20e0c3c49159023e0ad48228fa50fbe575a013c08109fa454c8aa845707b6021c02284f909fe139c0a58f3b1e8e4d040138107208a00c401983770022037c044915112a6208c1ba913b0396050c02e408987ee56cc058853e8067454c8aa8457214e45341968199083a00cc044846c806700cc1a98c068103052c09c8081264d02260719700810338ec85380cd1f4a020407e904513a203d40c681a9035624147f580d50111083e22a845f079a454a044c03f04ce157c2ab808883c705b401f855704cd072e89d8209041e072a079c087214d01ae89d820f03c64392017c0f109724e047d2846722a613d402080fb032604a43d3831122761154233915309ea03ec0c981290f4e207c4a991510f521f743459381005e03cc8ad83df076e0e0c177402f9f4a00bc00880db042601ac151915b010a00e2188c21f019e456c008821511cd078e89d8209042e44140f1915a85df0fd41d442e787ba0f8c8a9838922a10b8e2be915881a7088406942b588860c5a0e7c3890b7a4fb4a2485c3039e41b42e942ad8452050214ac57b2e01011e22f8046851f40040ce8fb880b741dc0ce8fe6807f13045c7828f1612468445b8b2d056e016c2df86f1097e4ce45ce88b10c1a10ec01f8b9f0e221634b35856900ae21045448b66807f25ec14a8b8f007e015c14783650b7e1c3c38d825d1e5e1d1cac687c6852b2cb45a1828f0b7e1bc42178b08847308e44be428f80b62e8a139c0fb1285099e1338b8d167e09cc5c286ef160a10bc594427384e62e2459f828f0bfa2a6a147c65f073e21c4a0c42738cde2cfc1338b8d160a0db45944269920a05c2133cf4900122e2a126c84f238257d41264263897e130a126c4bf2c45092678d92811d7d08c604e945e83cf103c328409580120d2c0a68095051e079c1188573240e06f415d86f72b4a19bc38285db0ace15ac5e1892512420774485864b0c2e051c181848484630254118828e83cf025414781e7046300242ad870e83cf0254147923f037a15ac62140958012079c91f80950462566c7564231812a0d2c00482632a86481c0a681e7046248fc1568b96846348fc50b866f049215ac1a58009179e09341188be924ae0574a22424d880a160c43c88612e350926004834b240e07362b58c28812b053400482632a8648fc1a59207142e079c33781cd012a099ca0d95bf056a4bf438940958696053400482632a8648fc9038a17039a160c04a81e70cde0a5c139856b04d22ee45eb8249080a145c126886084d3160c337829b177e1fb420295f304d21e1a0e6c095029a48fc0f3823b039a0a5c14d82730ad62f8a139c34b00120d8c12091b90702150c51141cd812a05343758705001248fc1a58a1703ce19bc0e692fd24ae0ad40ae8ebd0ace15a42b588890d4a1a520e6c009029a025491f81e70e0a285c2b58be317f60d6c2b38a2d0ad21a9204ac14d247e079c337868b012a1404171881705ce316c6c88d47118e0a6c11883590ae215bc90282731d52390c4968e84812b053400482632a8648fc1a59207142e079c1b1824125fa495c8dc82b5058a0734a5095890c5605d404a829704ce16545c881170621099e38285db062a1f3a131c1e7029a48fc13182670ae659f438295930c2e07742b28bc684cf15cc175426383ce00247a041e78696475c00481bd0e1e156c00481bd0e1e079c0018b9683cf0534382851b00061b720a6c1e7029a1edc1318003060d098e3db874900061b6417a41e7829a1edc1a580092e221eec8eb958d12f905361318295029a06f4133922b037a48fc1a586610ebe1374366831312a9053614a94a1247e) (ReplayFast.packedGroup 6 0x23ac1ab941b0da502ce05181770242091c1c7810b0e4a02cc19e823d05f502ce50b88e9149a222c40c86ed05a21662051ca9d130d02660df837d010204540de80ef0a4e0a543b1862b0c624c3448c4089870a169a042c085012d020615281bf022a06f41be837700d60e4ca4692fd24ae021c36b86e1058a02040444097818e025c1a28afb16220d74b61409796262cdc1ae95868113142423c8085879215bc2c740818a4e06ec1f88179123101ae1be800680bb0e240954055a7fe00ca023c1612376376201ac90702ce057c5e34033a94227d2017c5290025009e1ff840c800f001c0138feb01aa3e9406c91552df24562013d3ff000e009c000907b294241147d280dd22aa06bc171802f031a069485389d122b21f541b39656805f001c7d280db224603748aa802722ae5284000907b208a3cec0d782e306fe44ec02a813d24a219d4048846306ee225ca9d8469229a141c13d819f025a314c334843518ad001e013915700660b1c0178feb006615cc0139157000241eca50904501ee04f401a800722a606bcb1e840b22b21e8c3d387ab01e201741e3879b109a1f547d2806b0a46524c181800328ba44ea003c02f1fd6009c8ab800120f6528482283dd000d00d622a802f1fd6009c8ab800120f6528482280f7035e58f420591590f4e1e4ca7396f91f4900be0198573004e455c79d857522aa021401783d707ba02cc048402f810a009c8ab80330aea45540739159000206bc2b9907b2942411409e803100823cec017965707ea10e4a588035012253e41c1877108aa5b8c8a9402f804e455c019857522aa021423180e722b200040d7857320f6528482280f7027a00c4020808908aa119c23491530a0e011c1dc83b712a616cc1c1915107ea10e401a80a31dca00bc3b8865f214e1e84040840a808f009c00081af22ae41eca50904501ee04f401880411036208c42287ab0a46102c023913b06061dc2044d4a1208a000483d95292766429c4e881930fa902160139157006615d48aa80e7000206bc83d94a1208a03dc09e80310082063420587a30f4e1e6c0359261006a595c0ca403587ea00d2035c02722ae000483d94a1208a03dc09e8519012e046201ac20300d6055c0304033804e00040d78033004e455c000907b2942411407b8097006a02140238300810b026401a8033012e021441a802722ae000483d94a1208a03dcb2b9159008e2384b3e857d22aa02dc0448fea816f009c8ab94a1208a000483d8007279654948a94089a6fa0222023c001008e41ea04cc0350066025c0139157000241eca50904501ee04f401880410ee21e84023840a806b00cc04b802722ae000483d94a1208a03dc09e8031008244ec01a910501321dc407087a1229a102cb1e819301c60a1c0d890a6813344ec0139157000241eca509045027a01acb2b8521108a1e8417c87fe812f009c8ab94a107ce0f8c1f582e722aa45448ad821f217e529c412843907850216013915729424114000907b1e761e943ff808507ce0f8c1f583dd22aa45448ad80b722a50216000907b294241143d287ff004e455c07b840b109204f4018954b0a4a0bfc89d804786ea011a019c02722ae000483d94a1208a04f40188f370132033426d84d5010a454c1ee80330f4a2124aa593cf0a4a0adc4d1890d05fe084477f4033906a456401991550afa00fa019c033019e429a019c02722ae02148a983dd294202640669657000241ec82280f7027a00c4020803308ae064c1398feb0916102c04b87a70bae49848ad937d00d5033e23b8027010a000411c850708da069423c4085804e455ca509045013203348ac9657000241eca7c84190872110c8aa8fa507ce033c85380850f1620d4a8d84891fd61154a944085804e455c000907b2942411409e80310f4a2124042954a819f03dc0c995032542102a042c7ff010a1492066c02722ae000483d94a1208a03dc09e8f3b108e04641f383e307d60f743cc915522a2456c8a987a10ffe02de0e7910505d2087c89d4099804e00040d74089a2b608541bf9122810b0bfc89d837f0022081c10a820d220a456c04c90e4804f009c041c083031a280c004854f22b1020e041800120f65284822808507ee0fc48a9808909ea2212044d15122aa000483d87a7103e5372042c08322aa000483d94a1208a03dc09e815903be14fc27381290f4e0214000907b2942411409e80310082033c39d801122b6037c1f48a8c810b000483d94a1208a04f40188041227642fc069801101be084c930951507d24544042915a810745641fd8159059d02060c6800120f63ceca94894708d20a14023c19f229900ce8ab800120f6063c07d81af08b6536420540158afa484a006c83f0a9d002e08b8c2c8003472c0059157008e45541f38575208a00540068feb08b600040c681a3214e27441178419271500060239155001a3fac00591570aea000402b819701e500060239155001a3fac22d800b0b020704000400d802a41149ff80808003002c8ab9045028a00c4023915507ce15d401984e702963cec0008feb01b2020c7d28089229a068405b837f001a44ec31580cd2cae1c2c7a68217041210648ad910504fe02aa066c24f00d64cb485340b7a29a06848ab9045028a00c41f3857500220e0413780b7000a1e448ad8849038a595c29040898016455c82281450062)) (q (ReplayFast.packedGroup 6 0xc00a84b311fa468c05186c729990506b4f8015034d028e1c980030042028c30580a50fb6005401a895a82730dec003412b80060dd401080dd048204b4186812b02460a2a096c0730d6504ae001802106ea0c3400480e3025a04ac9558241008904ae095830c825b0c340048123008904ae0049257008904a60fc920311a9048e0108375291a07e40fe824124ae18e4a9480e30716018208fd64321ae0b5c89c4119a06640a41368fba8223365c17e8eb88203001c7cf8183207d03f68f992c302020cb207dc6770ac2134a07cc0352942598c15d408da71653ec334808c80cf4b7c20880672b6503de04a80d90b0259c496f9637087a05dc4fa40df8cee0aea06dc0df01b63eb2070c56f00cb246462680e10b3603d40328e8b0e92025436c8dc902de11e419e815f046a0a4c6f240e1989a0384032847281c3313404a80091b923a241ab8cf701e9019623c8065069203d2032c6b700ca1aa462686f306e659aa032ca6f14e6246422a87f30936019401080f301ea1b042698a831d0a5a4c16080e081eb03d42b5856f19bd03d65e38567178903ce0df81c1004207ec35640ef9876025461680c70c4e301a070c6ad0ba21bbc32b85730d16004433b84a7233e2ab42bd81bf038207540ec825304a2092c45c83990932544c7d88f9f0f9a097c0a386c881b3000c04a816f02ee15b485a409b846a46ac3be8260806b036404d809f000642d404a80348137497c06c809b01ba0d2c1e140dd800605da06cc4190ea101161a680d680870114021910a81a7059c12640cf80aa2842065c0030b1d01e603a8078818700841c040b780aa29da00dc1ff0035018e0318188810b02141a2833b1921021664f83371acd00860108084804b030c1a39676804302dc010837d004a001c2c785650875030e1a38d16804b02541be8007004a201205bc003010b0094010862881030d5c1af82de804b5284012406ba2d6124c8a2405182f61112012c05106fa0dfc1bb800700d600940bd8087010205fc84b82e5214102061bb837f00d600940bd808706fa020492b8840804b00941be800306ee09e4042832b01030204035408586fa0094035800301de06d4443821b000e00841bb86d70dc207442bb873100f202144828171077e141416d40858d9e0e4c04291a2812f021c06e4025804a01ae1bf837700d644f203ecc1700123062012c37d000e01ac028837f05ae4364a48955521fe0094176931920e901ae02882d300d5014603e805106fe0b9481f407d80fa40b2042c54f012a02061a9970a80fb52441be800706fe40fc168902080a30ddc8264021810200840f2846506ee008400481bf024202040de837d01de0dfc11082290e8a0a5406b8881010a0362010c1bf024202040de837d06fe0ddc03e82210042014203ec07d01021192044c1b3029e1602010c09506ee0df4a468021037e04840de80ef06fe2204aaa80e1000d02161e18a9880fb00840df81bd00fa0abc0a885810a4e06cc06189188043021401081bf024202040de837d06fe0ddc028c05101b1008604080ef04420084906865f056500860de802101124c6401295548113088400c8081278602142bd81bd0a0e24541e080f303c222b40b98088804302041108085037e04840de837d01de0dfc1bb8097128e3c4c06480211336033c0694097837a4e24042808106ee55540b9805113de1392044c085011215ec04081bd06fa0dfc1bb80b6810b02242bd857d010206f41be80ef06ee1d2ca468e730e62032c07a809701ee1b3c16293190a12533c07c94eb235e02141108890810b06f41bb837d01de15f42bd8089019603d404b80f7058a025498c850906fe2204042800681f303d404b808906fa0ddc0de80cb0af615f407b82c52632142448c40f781020df41bb948d0e6206f40778e730e961704196832b010e18ec3228591122a172c238861b07a5025e1bb837d037a03bc0408e73291a15f41bf86c70dae0cacaaa88810c6618ec322919508e2001c04b858f0ae2117207ac57b06fa0ddc07b86d7065a03d4043850681ef0ddc1be857b037a032c28280f5837a0ddc1be80ef010239cc2be846d129d032e36686e10daa048c07a40898af606fc0de837d01de0ddc11489b101961b8436a8939011203d69b4832c81130204114837701de0222079c37d0ebe1192065c229003203bc04080cb0bea0aca044c1bf13620ab42bd857d024206f41bf8088819703bc11481bf13620ab42bd857d024202040de837d06fe0ddc0659389010e47ec196808980a244f4826916922c2458c8b3814709b20222065c37d000e15ec0778229037e26c4283871f01020acc11480ef037e26c42be8081037a0ddc34f869b019601441c987490d2e05dc23689ef015d032e11480190bfe1a2c07781bf055a15f41be8377110205343a5869f0e0217042a980cb089902de0038a35018e0eb405b913d22d21c948b640e788da2462070c3c3012d037619682c5263103663b9882881af0e4c00340d5a15605fc82640d3818e50641af8007227a0b4c82640cf800e0eb4528405b80b60a3c0c18f69033a3dfa066c2f3089e057c6ed40b7816e269422240b79b460d046b240b388e610b204cc5310c061d12040c2ab037e06f41be837f06ee0a5c04091d7240e00249c5806b0132025405180b3018e19bc05b8b49167a2d14adf8b38816f) (q (ReplayFast.packedGroup 6 0xbac6c7408b812a007415e85650c31001609e800480f7025403d407d8ad62caa03dc07b003a5c2c15e8271165501ee01f80090259012e2ed866f0dda0774b86864a807300342714035921e33ba00ec009003a00d4903808b0096007401a8009240e167201ac01d012a002419a803516fa2c445a48b970df212fc11a8039007e4ab437f86e8807300d40049648806b0cd400e809500121d3400180cd00f61524045803500720ae411a807d02de318408b82d880fb0cd415c831d10061ee4001962b022e061201ac009003a01ec2a4808b000600d203dc095000605dc00480cd01b2045ca50900c8097000c7a040399bb6157403e403599e2157434e401d812a00d400e81bd0012376c3a6856b00f900d600e8009012a15345a480351b65007600e8039001233c201cc01d00122e5c01c801d0012027c0b78003067a08d418780cd1bc900e600e80091c290076004801d25be153401c804b16ba000c0e6404b846a002415c91d7066a012c5be95eb02d20952025c2350dfe19940048ebf098e135c400866b052e0dac23b868f0ce23ad201cc0091622000c2b5869c803b00e400e804b00f6002415c80d31076098c0c58cc280f70024588404b807212fc00e8009046a012c5d485830dea281459a404b846a00e425f8009131609247134039803a00245be8e7b2afe336c001809b189100760048039003a2df419e8cda80732ea419e823a803b0cdc0048b111986012caf8401794d23852006c01d002e00040de81b5037200e403d825b001901ee12d91a28073007401c80c306ca035a01cc01d002e06d41e881b9000606d4030822306ea000401088690072042c5884017803a00040dc807b035a005a03dc009003a001c00081bd004206d40dc818d01260dd400d854f0646086403d4093803a00040dc80178186005c026407ba1e2528416b906080f345ac1378ffc803b00841bd8001003a000c0de803f06e201e489e855b16560bf45cb4079803a01e4096803e80f300fc4be921b108217a2000c021035206ac000800301bd00060da81ab000206a40d181bd004206e4001809305b601e403081f300f625f2049c00306aa1624100897d2cfe0b6a03dc1330d1207bc14884fd0a06090c093407980f601e41dd897c80f318e432185c50d0e08fc38e83c5012601e408d8504800306ac09581230346472c06a8000825b156c527412b804206a40d58123025a50640da81a30dbe030c10e89e1065e04aa096c1ab018606a40d18021036a4264145821d02570114004830c8247000c01081a903560dec8e5913d209a0b54873949105161b7ca0c409d87960274b3f846d27ea141a08ec08f0d62141a085c10b00420dec1ba8007023a198415391b92e160af419b8afa823b1c84085815701fa00841bd91d706ea004417b830d115e0ac4111811d14e222042d48b0e823b475c01f80070e0a04844b185db12160b5c831410b81fa008401f837b06ea0044003810b00e6088c08e8881239a0ed208ec7210ed20cecb84410b8e42496a07ec1c1037a031c07e8a9915420dd41bd802102ae426412080e1025a048c18640fd86f6001c1ba810b291a03f482682d7132a439a085c37b00420dd40ab8045021600249038223271612a41c6410b800e01148eb812103d25a02070d09904824aaa06fc28b01da506206ed6710896037a062c0030c4e305205dc003017605dc066800329420b7462440bb812a2f3c63f93331162183445b88b90ad2300423082b7249e2fa41b193df0176187c7648c488177196c3798567004230e4344824106c649d462a8941128a01dc14680c503d6046c1188c770b0a4de444693a5099613242a083df076e21fc40e823704661dba05ac003182231cc7268c42815f0dbc063402582ae0092052c44d0afa1142040c117018d01a60108010805b0dc41bd8021012a52840bb938b13ea15342bd857d010205dc1d582bf00221314989810b090211ec1c88213028e045c7be957b016a3ef200ad38b0eb61d641b8854d0af6000c04a81770242005401096a900d202bc344802d014a182ca45958f2c6207246eb40af817602ba049c243012618d41484069800600849fb96a92716070404a81770242037401680a5023a04ac2d580e101761c7449c83c100d104ae2b3856b015e2a54062811b046104762f8819a81bb1a1c01093f7051618e40fa8645033611c49c58003012a05dc0908021005a02944d883a112722462016c5470ad600b2051c0030d31016e22a83cf11310096012805a812f26844d38183000d016e04b93ff000600841ba80a30516025c074805b06f6282408e81388147025c07480a301ba26a4506830d0bf2525208ec3ad0dbe1ca2051c05b012e028c06e837b000609dc010811d06f603a41ba8a09000e054c54b89a102fe238a08ec0e9000600540aa80a9003e047411640a38006025c13b8021014628cc9c540a38006025c13b81e518d5016e001809700b609da04bc12b01c60dec0518375000e000c1c98097146a032a095c13901460dec1ba814081bb0094001931f028a016e1bd80a3240e4e2a012c37b000e0dec1ba95230256037404a80cb128e497c043800300b60d740124145861222bc1bd8375000e050600183930196025c55e8a3481470dec00180210012104c18688af263e087411592070242001c0a080a3014a025454e40a3a3ae) (ReplayFast.packedGroup 6 0x9c00c840d22d64514112910f21e20b9413581050d96014a075c419018e03ac1e19589045903ae20c8751000e060492f90b4817f0794050c0370b02126c04cc569031d00de01b8099031e0de401b80a10216318462692e1116e1c2428a84bd05963d742bd8f56814f027c0634099806e318408580a102de3134452930f0ba20a0c62d40378142042c63086e7006e126c025924102de317445c8a15038e4ae462d403782de042c05092e1117220b420c80c7006e02645e340a19842129401092990d5a1a0c33f85d117be31741908bf6813311dc24d84e9031d0206194862c806719ec034402785561ab43a996a903824e2c14a8027018e288c4b2803280d30084034812b024e0d6c01480a302461c143b588c50fc632b406380cb014214340798723012901a60538068805300a403ac0570ab6042a014c0290a5202ca036c2a9017e01da014c0990e3600a43a086fd012a06541a780c3066a03e43a285d1024e028c06382b70ed900a60ca834f0102049c1a9835b01ee04ac1208075004201b40f284dd0346025445f80a30cc652540558029090e03e4046973680eb0654093835301ee05cc1ad812b01320d3c040819b04821c6c08480eb06660a2c95580bf00ea593a084c30b0e361b3c37082c30e7a142c1f992c7022a288c12c858b2c3d026609980990211068e01088b283374f7ca4a409981fa049c0f280c5037e070401087450ba203040ca834f010203cc1a9835b01ee04ac120833301464aac0f5840d111a0264437809510be249a0cac127010203cc339870d01f20adc3b5870d0b0a065446240818146020409382b70e221c6439e86fd012a03e40cd8133097a0c14063419b81024d8c0044173824e0d3c1ad8173048204aa040c5d10be617b40628095024e1c440409221118e28549af80a2832b3b240854081832a049c2fc834f06b604ac34380810616013408a80e3243102060ca812706b604ac15b85ed012a17440ed80f9066a028c0408980832b03dc2f68095024e0d4c1d380a280cf07ac9218066831f002c17a412d980e04b45f88403018d002e0968bf1185a063c45b88b111761f8c30687b9032a30dc0cd9475249e0d3c5ec800b015e30e2005c241001614a448c400b81fa2f0406380c10692002cb0383328337065461b818f116218345f888c9180d06560c788b10c1a22e450a8c2d17e206540f2848e832b493c5ec875309ba306c32f8bc12e3630d20c7cc2d018e4ddc5e0418b822e2fca0c4c52900f5014e5ef8bdb00a62f5a0c2d089032642d20bdc17b04cd05fe0bf8fcb03323fb20bfc1a1032e42a20bdc17f037a05ea0c1c03f0ab6047a0bfc561007d05ee2b780c682f3031c0bac56b023d03be077806905365062077c0ef053601a2077c003017603bc2158d1482e74b3ca3992cc82e34e2451a416da27a519483f409daa460f0a025c04b013905ae37394172cb65b3a02cc05914cd05a60088ffd22d6462485a9145133e085c5534167804a030a09fc46d29d604fc93f416185aa00948a2415fa68227d207ec02501f9034612080d0820b08143e183608013002408240b3801202ca088c00902210116004804481970024065408580120212053c009014d055e00485ae82ab002422e415180120f220a7c009157d053600488ce8293002421d4147801210c20a2c0092c65050600489b4827300246a441338012315a096c009187504ae0048bea824f00246014123801231fa08fc0091731046e0048b8c821f00245b7410b8012318a07cc009189503de0048c1881e7002463c40ef8012355a062c00918f902de0048e9c816b002475b40ab801230aa051c00917a102560048c74811b00242a8403d801200f2045c2150bcd0226004855280bb42d40cb8ffc804f0564013405b823e286a01bc0090aa600842c086ad038203cc02c85110a4e174400c80370bee226402d923700ba528405b407b80122a0200dc5290e3606fc0e080251272004c00d874507e604d42fd92ca80cf00247ca4059aa520152025c23124860f2c0fb4035993200d42b58bba806b06f402c402d8012318c606824517ed0026004808a803b0dc40034017821e172200ac57d0d55002600a80170012007404a807b0e0a000c016856b016a0bc42c18003097e03142ed862713462fb2016c07b0006007400b874d0cc2008480987050ad215ac07740178112005c2bd807b00ce023422580f8802f0254004802d002a007403d802109c2028c05580170a920fe40b7804b006902ae00a800909c2007405191d902dd028e29e8ca8806b3aac6ec8047006902262be802d00f652842bf80f680df1604541806f02b20222016c57300710056051868b25be52842a486ff23ae199403d8009012a000ca3780ab037e00540e08371059a032401640a3a5be52842a486ff0cca48fc085807b003a000c05180470e0a51bc05595690236031462f411b800655a42b581171c2633bc04f8f6e82174b7c2be80f280cb06342b7856b00c9041608285710b763922082c5af18c5036605d86e70c9a1d3c45b87e3018e2fdc06bc36f02dd03563448bd28177031c05d8c6081a70da42ba88f6819b1c642e6409b811e15cc0bb945702ea04140868021263e251c071836304824aac16d89990a11024e2a7808b8116000c03d408b803a02540458093057a015c2ad8c0c8127165c045c08b0aca)))) (q (q (ReplayFast.packedGroup 6 0x1a6039924f0256079c0c785690215019e0858079021603e425f812700ea00a409186bd01e600cc055934b02ad00ce0858079083200cc1b180b9018e028c04f806880670024093812b06b61c44b3788c7240a00cc033886d014501a60448fb2806700cc202810a806701a404a86550832049c019862b014601bc1a7835b025604dc05a81dd2702029c7c7406f8066028c3158069012a160c01081270e224644095836309d602d2019c0bf006604aa034c02100de022c05f814100d101e62b38132804f008403c80a08027009c00940418082004a01bc0370025005600a8012818b097400940398072004a05fc4dd002502f60db8012816f22cc00940b59526004a056c68b03d902a60f2801281434a6400940918ea6004a045c7230025021634588c0810717d400940818d06004a03cc681002501ce331801280df197c009406b8d1612e2030c49b00250176356801280b3014402c8bdf283204e4a1388b10c1a163468540598ad615a42ad82eb0256244c48b818f17b6506402c8bd726962f945dc805d01de1c6c2948113025e2f8c45f951c80bb1bc4a0b88b710ca22e443b864d265e0d442eb95c72c02147428f82090b6e0a7cad4405982562f6c37894171162183445b87e3117220b4a0c864d122e244c1879209131a577c0b2816317c60e5c08980bb102e2ee4065836f0d1a0d840eb82e080a301945ef856b0ace2f7201dc5650ab62f7a01cc0211465004e009856b0071004e01d81bd0026311a01dc0390026156c2df403982de004e01c87bb002500e6001831b0025008e0a9925f00460cca009c0390b3601645ca8cef00264ddc45b87e30692014401c818d17fe0adcb6f891103ba00ec0898eaa80b315ac01cc05104aa00e40288059179a2ffc15b8013068e4ddc45b87e32dbe0774354811318e1016601c80131d6a0d1c99888b70fc60dbc5ff405180a200fc001805680a30634183401380a20314006801280a315ac05a4013816e159c05a400ba4a24c7c028814b038626a4071800b012605fc0af80c6801701440a581c301c6494498f89a9144a472c0098375001601643878ab30aea27e409880c680b3002c028837524a24c7c0a589a9144a472c049813b00be0372005c0510296070c0719251263e289400584fd012611b444c805d031d01460498185018e004ca50822c80271fcc02881c302965c1400c837b06e24c7c92880210126004c368850700b201840c8846701210186063906100d6062a02cc63705ea015451383cb0c2605a2028c01906e203c407494a101260144069863680a300fc02b80cf03422902027d45d018501363f790aa808f31442b38c5a808756040644041811a02040bb40318002038c98c801f0191008e36786d70206030200cc00b001a001413a8a028023590408c82d31fc643f413691188017002c00285a28017000c3f980058382001407280230af606f4005801902f652842bf802120c21aa44cf822502c243c2002c019294215ec2bf8573004200140ac853b009e0ffc1fb899f002246048a2906122fa0a04109804080470064010815903ca14e429d4019803202b400581bd0af615fc010817700aa01742948511017600448c090b503121c14023864d0d221b1200cc57b015a06f4005817700aa15fc0108a2700320164096401980aa0172007c1a11f99002ea5080210af615fc002800b0d5a008c021400b800a002c2938019040602b401081bd0af615fc2b98011001e0dc49ef8031133e010e3e08a44806314445ff803109fa01aa018c4ab230245148be80310083050c44f400b801600f60de8478804707040ac83ff081a006411281d2801706f42bd8159004215fc0e094a1007a0dc400589f5246e0c949c48005123203d401186a9133e00441ff840d05364aac028806517a5008e0e0806f01425a4a005c03d06e21d2c0de81c10afe4774a7d93ff260e1624011801f027e53840208621001501060de8170807b15eca5081bd001e11e200bc537019615bc0a8400f813a08b2002c0fd02b2001407883fb00c20c2405e8005801e01342a2837b0106005c0ac800f26aa004402694a1017e0dd417b8721061200940398061147a0f5c1fb828100f2033400280431e2639cc06d803d02da45b43f2904d23ce458c09e85b5011500169c480110d5a0bdc07680050082273487d82ed10a2343203cc1f9291a02a2039c0e301be2a649e1969080834e249908bff01da354c6a1812517cd005e1bd800f009a1514041826502b2003c9aa8011009a528405f837505ee005c14580e30612018407083f7050200140a6835d0109005e007873302b24d5405f8375008a0874a46925725fa0b14a4a92030252023c00b9688800b05b48b3916d209a0104002404d804a01340ac800f26aa0dd4b8080e3283200440498078809b0dec0ac800f26aa0dd4026807301c60a2c022948d025101361bd8159001e4d541ba804d043a038400380a9829a15940a3404d83fe056a007c00d0a6a0dd40dc804d004a0dec007817b07ee09a401180eb011a02a407d40eb8046024ca8f40bf87fe056439d853e814300840df84a30d59014e2b28148804f07940508027004214e42bf86ad1506006411280bf27fe289c02940bfa1e2004435c8fb304a62efa029ca67031d009e0f2803701d602fc010857f0d5a14e40ac8335083200440e0837106f6) (q (ReplayFast.packedGroup 5 0x447e18017001600440028045002a034448c939b06660dc41984015800a009c03081448023004400780130332065c02280311fdd00469a0800b002e00840e0800f0026065c1ba8371008a0d8c98c801f020e53ec06483310c6618ec00a8010802f0114010800b0382003c0098199032e005c0198023146a4d040168fb904824c1c02c8f69053605f42b58b068067005c00780130332064c018907e802f002c0e081bf000a004c1b8801700760b1409a939b00c9005e00580170afa0dc4009800f0326065c7e19319020e0cc431d864508e225540048347000d005e1b8800b038206fc009800f0326065c019801726823f0c01d86cf0dae187200bc371001607040028013001e064c0cb80391f864ffc01d939b002e12da01cc375001600841b183710382003c00981972632007ca7d80c90023033c008400f802600e402680130072010c00790aa808700e4022803180620904016403b86c6010a01cc00b06e20dd40df8007214204841699010806f0d1c08840338e960112016c08728e64c62008c0112786016a008c01128310076009834f003a15940a480a9005a15c40aa402da83219ec2b8810f16020a645b64029939a067c3f2805c80473f6c0cc8fc6803713b48434013805a006c009802900360364014801b0176008c5f98099006605ac622403380462fcc00d80bb00521afc2b388b7187a21943534023803602ec01486c30d7e026445c88b710ee1f8c01980af0cde00a432685eb00462ff2019c70500521afc458860d244222e443b92750c9a56540b596052b8e012413580d4804701fc0254013806e00b404c8027005a00a404480128037011401d801b008e00a401680a90072218c458860d018e22dc3a585eb0e220b2415b924f069e394c02881170482095c01180331dee3b22023c029068a03d201dc02d0226006e01680a9008a00ec29480c70036032c05681c101fa001c04380c100be0dc450e833302be18cc32280a5011100ee063802d005202a44b788b70fc617ac15b8e5301ea00ec0ee804680770d1cb6f402d80760bac0a7802c8077015c01d8563031d00ee16d8029018e4ccc2cb88b710ca22e450a803b05d62f1c62e9363079617449af840918b64bac630403b80ae00a40639333116218342cb924f1172285445b874b0b664d0c92384bb069e0bac01d93df178e0904036868900ce1c6c034892718b61bf405882c5131201c403183c10ca2023403594eb0eae0152034c021016e0314792949680cf00a499988b70fc6035c7a040398de600a2019d317005300cc014807a8067049c38880330156019c014812300d2231443280f905fa102439585d10071) (ReplayFast.packedGroup 4 0x21c07180148003002c0c6804f001e021c0c68001064a0dec92f8015128e0024955400b801e021c00a800f038200840c68001128e03fc12092ab01fa0026a48904d21ce0b5489e4001801a000c005801300020d3c4a38015001a000c00f4001804200a400c802700120d3c12080010036005c005809b0e1d006e1a78029003200240068025004e090400089fb0fe5002601481c1000a06fc1a782410002003419a8009004e004c005815d28ae4aac91b86f3002e54a4047828900560434016857d00463c94a24840d0462020c9528863003622ec26987b9030e027c5578034805b067c8444017804e005a014c34f02ce0032004c009004f000c0064009801a00941a780c300324f7c009824100020084005800901661a2403b850704b20474a24802380520172000c001005900360068013004605d2006c023023e00342b3811a8047009c0118478804f008c0de85a28047009c0068023006200fc05e8b972ade008c018803f017a2e5c0098b0716560d7401994190cf60a62019c021010202441b1825901720a72018c5650025008e01185a3007a008e006801300461bcc50f807c804f00342b580128047060c0de8178803f021c005401b8036420c277917a802f004c00aca571fde067483f401182ee002a007c18d0017004c0078193032e))) (q (ReplayFast.packedGroup 2 0x15f4073400b813a0032004c74b031a0004010837506e20c9c1b1894700124c7c0fc925f0016005400b818d263e07e4029809313f9005e38d9251263e003492180852dfe484c04b8f030dfa13ec3a04015831a00043a5925f06c600341b8801d00820272005c18d0fe5002600083710e0500060108001001e) (q (ReplayFast.packedGroup 1 0x41b88375001e497c0029523000e0034080856b006d00160078009038206fc0008375000a1d141058363128e021c1b8818d005e48dca7f925f0016) (ReplayFast.packedGroup 0 0x3400180130022)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34409 : (runProg 6 (evenMask 217) (s34409,get4 s34409 0) p34409).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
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
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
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
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z347 := (m.upC 7 0 [5, 3, 39] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z608 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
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
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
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
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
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
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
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
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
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
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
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
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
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
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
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
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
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
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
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
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z3895 := (m.poolC true [13] [1, 2] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [1, 2] 1 0 (by decide))
  have Z3942 := (m.poolC true [44] [1, 2] 0 1 (by decide))
  have Z3963 := (m.poolC true [59] [1, 2] 1 0 (by decide))
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z3975 := (m.poolC true [13, 14] [2] 0 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3977 := (m.poolC true [13, 21] [1] 0 0 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3993 := (m.poolC true [13, 28] [1] 0 0 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4001 := (m.poolC true [13, 37] [1] 0 0 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4009 := (m.poolC true [13, 41] [1] 0 0 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4017 := (m.poolC true [13, 44] [1] 0 0 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4021 := (m.poolC true [13, 47] [1] 0 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4025 := (m.poolC true [13, 49] [1] 0 0 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4029 := (m.poolC true [13, 50] [1] 0 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4033 := (m.poolC true [13, 55] [1] 0 0 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4053 := (m.poolC true [14, 22] [1] 0 0 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4055 := (m.poolC true [14, 22] [2] 0 0 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4077 := (m.poolC true [14, 38] [1] 0 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4081 := (m.poolC true [14, 41] [1] 0 0 (by decide))
  have Z4082 := (m.poolC true [14, 41] [1] 1 0 (by decide))
  have Z4083 := (m.poolC true [14, 41] [2] 0 0 (by decide))
  have Z4085 := (m.poolC true [14, 42] [1] 0 0 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4089 := (m.poolC true [14, 44] [1] 0 0 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4095 := (m.poolC true [14, 47] [2] 0 0 (by decide))
  have Z4097 := (m.poolC true [14, 49] [1] 0 0 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4101 := (m.poolC true [14, 50] [1] 0 0 (by decide))
  have Z4102 := (m.poolC true [14, 50] [1] 1 0 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4109 := (m.poolC true [14, 59] [1] 0 0 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4111 := (m.poolC true [14, 59] [2] 0 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4129 := (m.poolC true [21, 26] [1] 0 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4132 := (m.poolC true [21, 26] [2] 0 1 (by decide))
  have Z4133 := (m.poolC true [21, 28] [1] 0 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4141 := (m.poolC true [21, 37] [1] 0 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4144 := (m.poolC true [21, 37] [2] 0 1 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4149 := (m.poolC true [21, 41] [1] 0 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4151 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4152 := (m.poolC true [21, 41] [2] 0 1 (by decide))
  have Z4155 := (m.poolC true [21, 42] [2] 0 0 (by decide))
  have Z4157 := (m.poolC true [21, 44] [1] 0 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4177 := (m.poolC true [21, 59] [1] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4221 := (m.poolC true [22, 44] [1] 0 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4243 := (m.poolC true [22, 59] [2] 0 0 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [1] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [2] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4337 := (m.poolC true [26, 44] [1] 0 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4341 := (m.poolC true [26, 47] [1] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [2] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [2] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4377 := (m.poolC true [28, 38] [1] 0 0 (by decide))
  have Z4381 := (m.poolC true [28, 41] [1] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4389 := (m.poolC true [28, 44] [1] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [1] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4409 := (m.poolC true [28, 59] [1] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4473 := (m.poolC true [37, 41] [1] 0 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4481 := (m.poolC true [37, 44] [1] 0 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4497 := (m.poolC true [37, 55] [1] 0 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4501 := (m.poolC true [37, 59] [1] 0 0 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4513 := (m.poolC true [38, 41] [1] 0 0 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4521 := (m.poolC true [38, 44] [1] 0 0 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4525 := (m.poolC true [38, 47] [1] 0 0 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4527 := (m.poolC true [38, 47] [2] 0 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4543 := (m.poolC true [38, 59] [2] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4553 := (m.poolC true [41, 42] [1] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [2] 0 0 (by decide))
  have Z4557 := (m.poolC true [41, 44] [1] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [2] 0 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [1] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4565 := (m.poolC true [41, 49] [1] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4573 := (m.poolC true [41, 55] [1] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4577 := (m.poolC true [41, 59] [1] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4589 := (m.poolC true [42, 44] [1] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [2] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [2] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4621 := (m.poolC true [44, 47] [1] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4625 := (m.poolC true [44, 49] [1] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 55] [1] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4637 := (m.poolC true [44, 59] [1] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [1] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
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
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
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
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [14, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z6025 := (m.poolC false [5, 63] [48] 0 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6076 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6153 := (m.poolC false [9, 45] [48] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6165 := (m.poolC false [9, 63] [48] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6497 := (m.poolC false [27, 30] [48] 0 0 (by decide))
  have Z6501 := (m.poolC false [27, 33] [48] 0 0 (by decide))
  have Z6508 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6569 := (m.poolC false [30, 33] [48] 0 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h26 h46 h47 h63 h64 h78 h80 h86 h90 h91 h96 h106 h109 h128
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u16 := (R u80 Z758 80)
  have u32 := (R u96 Z1606 96)
  have u111 := (R u47 Z2401 47)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u63 (R u57 (R u53 Z3116 53) 57) 63)
  have u127 := (R u63 Z3211 63)
  have good : Claims4 f s34409 := ⟨⟨⟨⟨⟨⟨(R u1 Z11 1),Z3594,Z7044,(R u1 Z11 1)⟩,⟨(R Z969 u91 91),Z4406,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1871,(R Z4963 u91 91),Z1871,Z1871⟩,⟨Z2705,(R Z5670 u106 106),Z2705,Z2705⟩⟩,⟨⟨(R u1 Z180 1),Z3808,(R Z7274 u46 46),(R u1 Z180 1)⟩,⟨Z1163,Z4606,Z1163,Z1163⟩,⟨Z2042,(R (R Z5058 u86 86) u91 91),Z2042,Z2042⟩,⟨(R u117 Z2835 117),(R Z5784 u106 106),(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4025 u78 78),Z7588,(R u65 Z421 65)⟩,⟨Z1404,(R (R Z4757 u78 78) u86 86),Z1404,Z1404⟩,⟨Z2230,(R Z5184 u86 86),Z2230,Z2230⟩,⟨(R (R Z2998 u90 90) u106 106),Z6194,(R (R Z2998 u90 90) u106 106),(R (R Z2998 u90 90) u106 106)⟩⟩,⟨⟨Z660,(R Z4182 u86 86),(R (R (R Z7839 u46 46) u64 64) u128 128),Z660⟩,⟨(R (R u96 Z1654 96) u128 128),(R (R Z4868 u78 78) u109 109),(R (R u96 Z1654 96) u128 128),(R (R u96 Z1654 96) u128 128)⟩,⟨(R (R Z2501 u111 111) u128 128),(R (R Z5467 u91 91) u106 106),(R (R Z2501 u111 111) u128 128),(R (R Z2501 u111 111) u128 128)⟩,⟨Z3353,Z6767,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3647,(R (R Z7094 u64 64) u128 128),(R u65 Z29 65)⟩,⟨(R u68 Z1008 68),Z4501,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1940,(R Z4994 u109 109),Z1940,Z1940⟩,⟨(R u53 Z2729 53),Z5691,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨Z249,Z3858,(R (R Z7352 u64 64) u128 128),Z249⟩,⟨(R Z1207 u32 32),(R Z4637 u109 109),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2067,(R Z5103 u86 86),Z2067,Z2067⟩,⟨Z2901,(R Z5818 u109 109),Z2901,Z2901⟩⟩,⟨⟨(R (R (R Z492 u78 78) u90 90) u106 106),(R Z4081 u106 106),Z7650,(R (R (R Z492 u78 78) u90 90) u106 106)⟩,⟨Z1476,(R (R Z4799 u78 78) u91 91),Z1476,Z1476⟩,⟨Z2264,Z5229,Z2264,Z2264⟩,⟨Z3052,Z6468,Z3052,Z3052⟩⟩,⟨⟨(R u47 Z725 47),Z4234,(R u47 Z725 47),(R u47 Z725 47)⟩,⟨Z1736,(R Z4886 u78 78),Z1736,Z1736⟩,⟨Z2600,(R Z5492 u91 91),Z2600,Z2600⟩,⟨Z3422,Z6839,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3713,Z7128,(R u4 (R u1 Z90 1) 4)⟩,⟨(R u117 Z1064 117),Z4543,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1966,(R Z5014 u106 106),Z1966,Z1966⟩,⟨(R u117 Z2749 117),(R Z5725 u109 109),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨Z321,Z3881,Z7496,Z321⟩,⟨(R u57 Z1250 57),Z4682,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u57 Z2091 57),(R Z5134 u86 86),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u57 Z2927 57),Z5841,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u4 Z555 4),Z4109,(R (R Z7722 u64 64) u128 128),(R u4 Z555 4)⟩,⟨Z1510,(R (R Z4818 u78 78) u109 109),Z1510,Z1510⟩,⟨(R u47 Z2306 47),Z5278,(R u47 Z2306 47),(R u47 Z2306 47)⟩,⟨(R Z3101 u128 128),(R (R Z6597 u64 64) u128 128),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨(R u96 (R u80 Z804 80) 96),(R (R Z4340 u91 91) u109 109),(R u96 (R u80 Z804 80) 96),(R u96 (R u80 Z804 80) 96)⟩,⟨Z1796,(R Z4910 u86 86),Z1796,Z1796⟩,⟨Z2648,(R (R Z5543 u106 106) u109 109),Z2648,Z2648⟩,⟨Z3501,(R Z6913 u46 46),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3775,(R (R (R Z7169 u46 46) u64 64) u128 128),(R u68 Z160 68)⟩,⟨Z1101,(R Z4573 u106 106),Z1101,Z1101⟩,⟨Z2004,(R Z5033 u109 109),Z2004,Z2004⟩,⟨(R u117 Z2781 117),(R (R Z5761 u106 106) u109 109),(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u68 Z361 68),(R Z3982 u78 78),(R Z7527 u46 46),(R u68 Z361 68)⟩,⟨Z1342,(R Z4737 u78 78),Z1342,Z1342⟩,⟨(R Z2159 u46 46),(R Z5158 u86 86),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u121 Z2944 121),Z6078,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z603,(R (R Z4150 u86 86) u106 106),(R (R Z7775 u64 64) u128 128),Z603⟩,⟨(R Z1574 u32 32),(R (R Z4849 u78 78) u106 106),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨(R u63 (R u47 Z2407 47) 63),(R Z5424 u91 91),(R u63 (R u47 Z2407 47) 63),(R u63 (R u47 Z2407 47) 63)⟩,⟨(R Z3207 u128 128),(R (R (R Z6700 u46 46) u64 64) u128 128),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨(R (R Z911 u86 86) u90 90),Z4377,(R (R Z911 u86 86) u90 90),(R (R Z911 u86 86) u90 90)⟩,⟨(R u4 Z1831 4),Z4930,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2680,Z5567,Z2680,Z2680⟩,⟨Z3564,(R (R Z6981 u64 64) u128 128),Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3610,Z7058,(R u1 Z15 1)⟩,⟨(R u4 Z978 4),Z4414,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u53 Z1888 53),(R Z4969 u106 106),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨Z2710,Z5675,Z2710,Z2710⟩⟩,⟨⟨(R u65 Z206 65),Z3827,(R (R (R Z7289 u46 46) u64 64) u128 128),(R u65 Z206 65)⟩,⟨Z1174,Z4614,Z1174,Z1174⟩,⟨Z2052,(R Z5064 u86 86),Z2052,Z2052⟩,⟨(R u117 Z2848 117),(R Z5793 u109 109),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4033 u78 78),(R (R Z7604 u64 64) u128 128),(R u65 Z428 65)⟩,⟨(R u96 Z1438 96),(R (R Z4761 u78 78) u86 86),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨(R Z2238 u111 111),(R Z5213 u91 91),(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨(R u57 Z3002 57),(R Z6218 u46 46),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R Z677 u46 46),Z4206,(R (R (R Z7851 u46 46) u64 64) u128 128),(R Z677 u46 46)⟩,⟨(R u65 Z1689 65),(R Z4872 u78 78),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z5476 u91 91),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3373,Z6795,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3671,(R Z7103 u46 46),(R u65 Z33 65)⟩,⟨(R u68 Z1015 68),(R Z4514 u106 106),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R Z1949 u46 46),Z4999,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R (R u53 Z2736 53) u61 61),Z5698,(R (R u53 Z2736 53) u61 61),(R (R u53 Z2736 53) u61 61)⟩⟩,⟨⟨(R Z277 u86 86),Z3862,(R Z7366 u46 46),(R Z277 u86 86)⟩,⟨(R u96 Z1216 96),Z4649,(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2072,(R (R Z5107 u86 86) u109 109),Z2072,Z2072⟩,⟨Z2908,(R Z5823 u109 109),Z2908,Z2908⟩⟩,⟨⟨Z515,Z4086,(R (R Z7666 u64 64) u128 128),Z515⟩,⟨Z1487,(R (R Z4804 u78 78) u91 91),Z1487,Z1487⟩,⟨Z2274,(R Z5248 u106 106),Z2274,Z2274⟩,⟨(R Z3074 u64 64),Z6494,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u80 Z736 80),Z4245,(R u80 Z736 80),(R u80 Z736 80)⟩,⟨(R Z1760 u106 106),(R Z4891 u78 78),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2607,Z5523,Z2607,Z2607⟩,⟨Z3428,(R (R Z6855 u64 64) u128 128),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3727,Z7140,(R u68 (R u65 Z116 65) 68)⟩,⟨(R Z1070 u86 86),(R Z4555 u106 106),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z1971,(R Z5018 u106 106),Z1971,Z1971⟩,⟨Z2753,(R Z5730 u109 109),Z2753,Z2753⟩⟩,⟨⟨Z328,Z3885,(R Z7508 u46 46),Z328⟩,⟨(R u26 Z1290 26),Z4694,(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨(R u57 Z2100 57),(R (R Z5140 u86 86) u109 109),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 Z2931 121),Z5847,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4122 u86 86),(R Z7737 u46 46),(R u68 Z574 68)⟩,⟨Z1520,(R Z4823 u78 78),Z1520,Z1520⟩,⟨Z2388,(R Z5290 u109 109),Z2388,Z2388⟩,⟨(R u121 (R u117 Z3136 117) 121),Z6634,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u65 Z840 65),(R Z4344 u91 91),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1803,(R Z4914 u86 86),Z1803,Z1803⟩,⟨Z2660,(R Z5551 u109 109),Z2660,Z2660⟩,⟨Z3527,Z6923,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3782,(R (R Z7187 u64 64) u128 128),(R u68 Z164 68)⟩,⟨Z1131,(R Z4579 u106 106),Z1131,Z1131⟩,⟨Z2013,Z5038,Z2013,Z2013⟩,⟨(R u117 Z2787 117),(R (R Z5765 u106 106) u109 109),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u80 (R u68 Z371 68) 80),(R Z3994 u78 78),Z7541,(R u80 (R u68 Z371 68) 80)⟩,⟨Z1349,(R Z4742 u78 78),Z1349,Z1349⟩,⟨(R u47 Z2190 47),(R (R Z5165 u86 86) u109 109),(R u47 Z2190 47),(R u47 Z2190 47)⟩,⟨(R u57 Z2948 57),Z6114,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z615,(R (R Z4157 u86 86) u109 109),(R (R Z7790 u64 64) u128 128),Z615⟩,⟨Z1593,(R Z4854 u78 78),Z1593,Z1593⟩,⟨(R u63 (R u47 Z2415 47) 63),(R Z5443 u91 91),(R u63 (R u47 Z2415 47) 63),(R u63 (R u47 Z2415 47) 63)⟩,⟨(R u63 (R u47 Z3231 47) 63),Z6722,(R u63 (R u47 Z3231 47) 63),(R u63 (R u47 Z3231 47) 63)⟩⟩,⟨⟨(R (R Z916 u86 86) u90 90),Z4386,(R (R Z916 u86 86) u90 90),(R (R Z916 u86 86) u90 90)⟩,⟨(R u4 Z1837 4),Z4934,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2692,Z5573,Z2692,Z2692⟩,⟨Z3570,(R Z6997 u46 46),Z3570,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3632,(R (R Z7067 u64 64) u128 128),(R u65 Z21 65)⟩,⟨(R u4 Z986 4),(R Z4481 u109 109),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u117 Z1903 117),Z4973,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2716,(R Z5682 u109 109),Z2716,Z2716⟩⟩,⟨⟨(R u65 Z213 65),Z3831,Z7315,(R u65 Z213 65)⟩,⟨Z1179,(R Z4625 u109 109),Z1179,Z1179⟩,⟨Z2058,(R (R Z5088 u86 86) u91 91),Z2058,Z2058⟩,⟨Z2878,Z5798,Z2878,Z2878⟩⟩,⟨⟨Z440,(R Z4050 u86 86),(R (R Z7632 u64 64) u128 128),Z440⟩,⟨Z1449,(R (R Z4765 u78 78) u86 86),Z1449,Z1449⟩,⟨Z2242,(R Z5217 u91 91),Z2242,Z2242⟩,⟨(R u63 (R u57 Z3012 57) 63),Z6358,(R u63 (R u57 Z3012 57) 63),(R u63 (R u57 Z3012 57) 63)⟩⟩,⟨⟨Z717,Z4218,Z717,Z717⟩,⟨(R u65 Z1700 65),(R (R Z4877 u78 78) u109 109),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R (R Z5482 u91 91) u109 109),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3385,Z6809,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3689,Z7112,(R u4 (R u1 Z37 1) 4)⟩,⟨(R u53 Z1027 53),(R Z4524 u109 109),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1954,(R Z5004 u109 109),Z1954,Z1954⟩,⟨(R u117 Z2740 117),(R Z5710 u106 106),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨Z302,Z3873,(R Z7388 u46 46),Z302⟩,⟨(R u96 Z1228 96),Z4664,(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2078,(R Z5112 u86 86),Z2078,Z2078⟩,⟨(R u57 Z2914 57),(R Z5828 u109 109),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z526,(R Z4092 u109 109),(R (R (R Z7684 u46 46) u64 64) u128 128),Z526⟩,⟨Z1498,(R (R Z4808 u78 78) u91 91),Z1498,Z1498⟩,⟨Z2285,(R Z5260 u109 109),Z2285,Z2285⟩,⟨Z3087,(R (R Z6530 u64 64) u128 128),Z3087,Z3087⟩⟩,⟨⟨Z745,(R Z4322 u91 91),Z745,Z745⟩,⟨(R Z1764 u106 106),(R Z4896 u78 78),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2611,Z5528,Z2611,Z2611⟩,⟨Z3445,(R (R Z6877 u64 64) u128 128),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3735,(R Z7148 u46 46),(R u4 Z147 4)⟩,⟨Z1087,(R Z4561 u106 106),Z1087,Z1087⟩,⟨Z1975,Z5023,Z1975,Z1975⟩,⟨(R u53 Z2757 53),Z5736,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨Z333,(R Z3942 u109 109),Z7513,Z333⟩,⟨(R u26 Z1299 26),Z4704,(R u26 Z1299 26),(R u26 Z1299 26)⟩,⟨(R (R Z2131 u106 106) u109 109),(R (R (R Z5149 u86 86) u106 106) u109 109),(R (R Z2131 u106 106) u109 109),(R (R Z2131 u106 106) u109 109)⟩,⟨(R u121 Z2935 121),(R (R Z6025 u64 64) u128 128),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u80 (R u68 Z583 68) 80),(R Z4133 u86 86),(R (R Z7747 u64 64) u128 128),(R u80 (R u68 Z583 68) 80)⟩,⟨Z1564,(R Z4840 u78 78),Z1564,Z1564⟩,⟨(R (R Z2398 u78 78) u109 109),Z5296,(R (R Z2398 u78 78) u109 109),(R (R Z2398 u78 78) u109 109)⟩,⟨(R (R Z3180 u61 61) u64 64),(R Z6658 u46 46),(R (R Z3180 u61 61) u64 64),(R (R Z3180 u61 61) u64 64)⟩⟩,⟨⟨(R u65 Z851 65),(R Z4352 u91 91),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1815,(R Z4919 u86 86),Z1815,Z1815⟩,⟨Z2666,Z5556,Z2666,Z2666⟩,⟨Z3534,(R (R Z6958 u64 64) u128 128),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3787,(R (R Z7226 u64 64) u128 128),(R u68 Z168 68)⟩,⟨Z1146,(R Z4590 u109 109),Z1146,Z1146⟩,⟨(R Z2027 u111 111),Z5043,(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨(R u53 Z2810 53),(R Z5770 u106 106),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u80 (R u68 Z378 68) 80),(R (R Z4009 u78 78) u106 106),(R (R (R Z7563 u46 46) u64 64) u128 128),(R u80 (R u68 Z378 68) 80)⟩,⟨Z1364,(R Z4746 u78 78),Z1364,Z1364⟩,⟨Z2198,(R (R Z5169 u86 86) u109 109),Z2198,Z2198⟩,⟨(R u57 Z2952 57),Z6140,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z639,(R Z4165 u86 86),(R (R Z7807 u64 64) u128 128),Z639⟩,⟨(R u96 (R u80 Z1635 80) 96),(R (R Z4859 u78 78) u106 106),(R u96 (R u80 Z1635 80) 96),(R u96 (R u80 Z1635 80) 96)⟩,⟨(R u63 (R u47 Z2421 47) 63),(R Z5448 u91 91),(R u63 (R u47 Z2421 47) 63),(R u63 (R u47 Z2421 47) 63)⟩,⟨Z3323,Z6735,Z3323,Z3323⟩⟩,⟨⟨Z940,Z4393,Z940,Z940⟩,⟨(R u68 Z1853 68),(R Z4955 u91 91),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2696,Z5659,Z2696,Z2696⟩,⟨Z3579,(R (R Z7015 u64 64) u128 128),Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3641,Z7087,(R u65 Z25 65)⟩,⟨(R u68 Z999 68),Z4490,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1924,Z4977,Z1924,Z1924⟩,⟨(R u53 Z2722 53),Z5687,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨Z225,Z3839,(R Z7339 u46 46),Z225⟩,⟨Z1185,(R Z4630 u109 109),Z1185,Z1185⟩,⟨Z2062,(R (R (R Z5094 u86 86) u91 91) u109 109),Z2062,Z2062⟩,⟨Z2891,Z5804,Z2891,Z2891⟩⟩,⟨⟨Z462,(R Z4062 u91 91),(R Z7639 u46 46),Z462⟩,⟨(R Z1470 u61 61),(R Z4775 u78 78),(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨Z2253,Z5223,Z2253,Z2253⟩,⟨(R u121 Z3027 121),(R (R Z6400 u64 64) u128 128),(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u47 Z721 47),(R Z4224 u109 109),(R u47 Z721 47),(R u47 Z721 47)⟩,⟨Z1724,(R (R Z4881 u78 78) u109 109),Z1724,Z1724⟩,⟨Z2582,(R Z5488 u91 91),Z2582,Z2582⟩,⟨Z3412,Z6829,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3696,Z7119,(R u68 (R u65 Z63 65) 68)⟩,⟨(R u53 Z1038 53),Z4528,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1961,Z5009,Z1961,Z1961⟩,⟨(R u117 Z2744 117),Z5718,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨Z310,Z3877,Z7491,Z310⟩,⟨(R u57 (R u26 Z1242 26) 57),Z4673,(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨Z2082,(R (R Z5130 u86 86) u109 109),Z2082,Z2082⟩,⟨(R u57 Z2920 57),(R Z5835 u109 109),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R Z543 u91 91),Z4098,(R Z7693 u46 46),(R Z543 u91 91)⟩,⟨(R u26 Z1506 26),(R Z4814 u78 78),(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨(R Z2291 u106 106),(R Z5271 u106 106),(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨Z3094,(R (R Z6566 u64 64) u128 128),Z3094,Z3094⟩⟩,⟨⟨(R u96 (R u80 Z792 80) 96),(R (R Z4332 u91 91) u106 106),(R u96 (R u80 Z792 80) 96),(R u96 (R u80 Z792 80) 96)⟩,⟨Z1790,(R Z4904 u86 86),Z1790,Z1790⟩,⟨Z2635,Z5535,Z2635,Z2635⟩,⟨Z3456,Z6892,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3741,(R Z7159 u46 46),(R u4 Z156 4)⟩,⟨Z1093,(R Z4566 u106 106),Z1093,Z1093⟩,⟨Z1984,(R Z5029 u109 109),Z1984,Z1984⟩,⟨(R u53 Z2761 53),(R Z5756 u106 106),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u4 Z341 4),(R Z3976 u78 78),(R (R Z7521 u64 64) u128 128),(R u4 Z341 4)⟩,⟨(R u26 Z1310 26),Z4722,(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨Z2151,(R (R Z5153 u86 86) u106 106),Z2151,Z2151⟩,⟨(R u121 Z2939 121),Z6052,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u80 (R u68 Z590 68) 80),(R Z4143 u86 86),(R (R (R Z7765 u46 46) u64 64) u128 128),(R u80 (R u68 Z590 68) 80)⟩,⟨Z1570,(R Z4844 u78 78),Z1570,Z1570⟩,⟨(R u47 Z2403 47),(R Z5419 u91 91),(R u47 Z2403 47),(R u47 Z2403 47)⟩,⟨Z3203,(R (R Z6686 u64 64) u128 128),Z3203,Z3203⟩⟩,⟨⟨Z877,(R Z4361 u91 91),Z877,Z877⟩,⟨(R u4 Z1822 4),Z4926,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2675,(R Z5562 u109 109),Z2675,Z2675⟩,⟨Z3545,Z6972,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3801,(R Z7253 u46 46),(R u68 Z172 68)⟩,⟨Z1156,Z4595,Z1156,Z1156⟩,⟨Z2032,Z5049,Z2032,Z2032⟩,⟨(R u63 (R u53 Z2820 53) 63),(R Z5775 u106 106),(R u63 (R u53 Z2820 53) 63),(R u63 (R u53 Z2820 53) 63)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4018 u78 78) u109 109),(R (R Z7577 u64 64) u128 128),(R u1 Z392 1)⟩,⟨(R u26 Z1396 26),(R (R Z4751 u78 78) u86 86),(R u26 Z1396 26),(R u26 Z1396 26)⟩,⟨Z2219,(R Z5174 u86 86),Z2219,Z2219⟩,⟨(R u57 (R u26 Z2956 26) 57),(R (R Z6166 u64 64) u128 128),(R u57 (R u26 Z2956 26) 57),(R u57 (R u26 Z2956 26) 57)⟩⟩,⟨⟨(R (R Z649 u78 78) u109 109),(R Z4172 u86 86),(R (R Z7822 u64 64) u128 128),(R (R Z649 u78 78) u109 109)⟩,⟨(R u96 Z1643 96),(R (R Z4863 u78 78) u106 106),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2491,(R (R Z5456 u91 91) u109 109),Z2491,Z2491⟩,⟨Z3335,(R Z6744 u46 46),Z3335,Z3335⟩⟩,⟨⟨(R Z964 u91 91),Z4400,(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u68 Z1860 68),(R Z4959 u91 91),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2700,(R Z5666 u106 106),Z2700,Z2700⟩,⟨Z3586,(R (R Z7026 u64 64) u128 128),Z3586,Z3586⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3595,(R (R Z7052 u64 64) u128 128),(R u1 Z12 1)⟩,⟨Z970,Z4409,Z970,Z970⟩,⟨(R u53 Z1874 53),(R Z4964 u91 91),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2706,(R Z5672 u109 109),Z2706,Z2706⟩⟩,⟨⟨(R u1 Z186 1),Z3809,(R (R Z7277 u64 64) u128 128),(R u1 Z186 1)⟩,⟨Z1165,Z4610,Z1165,Z1165⟩,⟨Z2044,(R Z5059 u86 86),Z2044,Z2044⟩,⟨(R u117 Z2836 117),(R Z5789 u109 109),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4026 u78 78),(R Z7593 u46 46),(R u65 Z422 65)⟩,⟨(R u26 Z1409 26),(R (R (R Z4758 u78 78) u86 86) u106 106),(R u26 Z1409 26),(R u26 Z1409 26)⟩,⟨Z2235,(R Z5208 u91 91),Z2235,Z2235⟩,⟨Z2999,Z6206,Z2999,Z2999⟩⟩,⟨⟨Z669,(R Z4194 u91 91),(R (R Z7842 u64 64) u128 128),Z669⟩,⟨Z1659,(R Z4869 u78 78),Z1659,Z1659⟩,⟨(R u57 (R u53 Z2512 53) 57),(R (R Z5473 u91 91) u109 109),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3355,Z6768,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3651,Z7096,(R u65 Z30 65)⟩,⟨(R u68 Z1010 68),Z4505,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R Z1945 u46 46),Z4995,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u53 Z2731 53),Z5693,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨Z250,Z3859,Z7354,Z250⟩,⟨(R Z1208 u32 32),(R Z4638 u109 109),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2068,(R Z5104 u86 86),Z2068,Z2068⟩,⟨Z2904,(R Z5819 u109 109),Z2904,Z2904⟩⟩,⟨⟨Z493,(R Z4082 u106 106),(R (R Z7651 u64 64) u128 128),Z493⟩,⟨Z1479,(R (R Z4801 u78 78) u91 91),Z1479,Z1479⟩,⟨Z2266,Z5231,Z2266,Z2266⟩,⟨Z3062,Z6470,Z3062,Z3062⟩⟩,⟨⟨(R u80 Z732 80),Z4238,(R u80 Z732 80),(R u80 Z732 80)⟩,⟨Z1738,(R Z4887 u78 78),Z1738,Z1738⟩,⟨Z2602,(R Z5506 u91 91),Z2602,Z2602⟩,⟨Z3424,(R Z6844 u46 46),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3715,(R Z7133 u46 46),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u117 Z1065 117),Z4546,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1968,(R Z5015 u106 106),Z1968,Z1968⟩,⟨(R u117 Z2750 117),(R Z5726 u109 109),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨Z322,Z3882,(R (R Z7500 u64 64) u128 128),Z322⟩,⟨(R u121 Z1279 121),Z4685,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u57 Z2093 57),(R Z5135 u86 86),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u57 Z2928 57),Z5843,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u4 Z560 4),Z4110,(R (R Z7726 u64 64) u128 128),(R u4 Z560 4)⟩,⟨(R u26 Z1517 26),(R Z4819 u78 78),(R u26 Z1517 26),(R u26 Z1517 26)⟩,⟨(R u47 Z2308 47),Z5281,(R u47 Z2308 47),(R u47 Z2308 47)⟩,⟨Z3102,(R (R Z6598 u64 64) u128 128),Z3102,Z3102⟩⟩,⟨⟨(R u80 (R Z806 u78 78) 80),(R Z4341 u91 91),(R u80 (R Z806 u78 78) 80),(R u80 (R Z806 u78 78) 80)⟩,⟨Z1797,(R (R Z4911 u86 86) u106 106),Z1797,Z1797⟩,⟨Z2649,(R Z5544 u106 106),Z2649,Z2649⟩,⟨Z3503,(R (R Z6916 u64 64) u128 128),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3776,(R (R Z7172 u64 64) u128 128),(R u68 Z161 68)⟩,⟨Z1102,(R Z4574 u106 106),Z1102,Z1102⟩,⟨Z2007,(R Z5034 u109 109),Z2007,Z2007⟩,⟨(R u117 Z2782 117),(R (R Z5762 u106 106) u109 109),(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u80 (R u68 Z365 68) 80),(R Z3984 u78 78),Z7529,(R u80 (R u68 Z365 68) 80)⟩,⟨Z1343,(R Z4739 u78 78),Z1343,Z1343⟩,⟨(R Z2161 u46 46),(R Z5160 u86 86),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u121 Z2945 121),(R Z6086 u46 46),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z606,(R (R Z4151 u86 86) u106 106),(R (R Z7781 u64 64) u128 128),Z606⟩,⟨(R u96 Z1581 96),(R Z4850 u78 78),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R u63 (R u47 Z2409 47) 63),(R Z5425 u91 91),(R u63 (R u47 Z2409 47) 63),(R u63 (R u47 Z2409 47) 63)⟩,⟨(R Z3208 u128 128),(R (R Z6710 u64 64) u128 128),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨(R Z913 u86 86),(R Z4381 u106 106),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨(R u4 Z1833 4),Z4931,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2681,Z5568,Z2681,Z2681⟩,⟨Z3566,(R Z6988 u46 46),Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3611,Z7059,(R u1 Z17 1)⟩,⟨(R u4 Z980 4),Z4470,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u53 Z1891 53),Z4970,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨Z2713,Z5676,Z2713,Z2713⟩⟩,⟨⟨(R u65 Z207 65),Z3828,(R (R Z7292 u64 64) u128 128),(R u65 Z207 65)⟩,⟨Z1176,(R Z4621 u109 109),Z1176,Z1176⟩,⟨Z2055,(R (R Z5065 u86 86) u109 109),Z2055,Z2055⟩,⟨Z2859,(R Z5794 u109 109),Z2859,Z2859⟩⟩,⟨⟨(R u65 Z430 65),(R Z4034 u78 78),(R (R Z7617 u64 64) u128 128),(R u65 Z430 65)⟩,⟨(R u96 Z1439 96),(R (R Z4762 u78 78) u86 86),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2239,(R (R Z5214 u91 91) u109 109),Z2239,Z2239⟩,⟨(R u57 Z3003 57),(R (R Z6232 u64 64) u128 128),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R (R Z678 u16 16) u46 46),Z4210,(R (R Z678 u16 16) u46 46),(R (R Z678 u16 16) u46 46)⟩,⟨(R u65 Z1692 65),(R Z4873 u78 78),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z5477 u91 91),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3375,Z6796,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3674,Z7105,(R u65 Z34 65)⟩,⟨(R u68 Z1016 68),Z4520,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R Z1950 u46 46),Z5000,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u117 Z2737 117),Z5699,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R (R Z279 u78 78) u86 86),Z3864,(R (R Z7369 u64 64) u128 128),(R (R Z279 u78 78) u86 86)⟩,⟨(R u96 Z1217 96),Z4654,(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2073,(R Z5108 u86 86),Z2073,Z2073⟩,⟨(R Z2909 u128 128),(R Z5824 u109 109),(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨Z517,Z4088,(R (R Z7672 u64 64) u128 128),Z517⟩,⟨Z1495,(R (R (R Z4805 u78 78) u91 91) u109 109),Z1495,Z1495⟩,⟨Z2275,(R Z5250 u109 109),Z2275,Z2275⟩,⟨(R Z3075 u64 64),Z6497,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u80 Z737 80),Z4246,(R u80 Z737 80),(R u80 Z737 80)⟩,⟨Z1761,(R Z4892 u78 78),Z1761,Z1761⟩,⟨Z2608,(R Z5524 u109 109),Z2608,Z2608⟩,⟨Z3430,(R Z6870 u46 46),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3729,(R Z7141 u46 46),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1077,(R (R Z4557 u106 106) u109 109),Z1077,Z1077⟩,⟨Z1972,(R Z5019 u106 106),Z1972,Z1972⟩,⟨(R u53 Z2754 53),Z5732,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨Z329,Z3886,Z7510,Z329⟩,⟨(R u26 Z1291 26),Z4698,(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨(R u57 Z2102 57),(R Z5141 u86 86),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 Z2932 121),Z5848,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u80 (R u68 Z577 68) 80),(R (R Z4129 u86 86) u91 91),Z7739,(R u80 (R u68 Z577 68) 80)⟩,⟨(R u96 Z1530 96),(R Z4824 u78 78),(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨(R (R Z2395 u106 106) u109 109),Z5292,(R (R Z2395 u106 106) u109 109),(R (R Z2395 u106 106) u109 109)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z6638 u46 46),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u65 Z843 65),(R Z4346 u91 91),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1808,(R Z4915 u86 86),Z1808,Z1808⟩,⟨Z2661,Z5552,Z2661,Z2661⟩,⟨Z3530,(R Z6928 u46 46),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3783,Z7203,(R u68 Z165 68)⟩,⟨Z1134,(R Z4581 u106 106),Z1134,Z1134⟩,⟨(R Z2024 u111 111),Z5039,(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨Z2806,(R (R Z5766 u106 106) u109 109),Z2806,Z2806⟩⟩,⟨⟨(R u68 Z372 68),(R Z3996 u78 78),(R Z7542 u46 46),(R u68 Z372 68)⟩,⟨Z1352,(R (R Z4743 u78 78) u109 109),Z1352,Z1352⟩,⟨Z2193,(R (R Z5166 u86 86) u109 109),Z2193,Z2193⟩,⟨(R u57 Z2949 57),Z6126,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z620,(R (R Z4158 u86 86) u109 109),(R (R (R Z7793 u46 46) u64 64) u128 128),Z620⟩,⟨(R (R Z1605 u91 91) u127 127),(R Z4855 u78 78),(R (R Z1605 u91 91) u127 127),(R (R Z1605 u91 91) u127 127)⟩,⟨(R u63 (R u47 Z2417 47) 63),(R (R Z5444 u91 91) u106 106),(R u63 (R u47 Z2417 47) 63),(R u63 (R u47 Z2417 47) 63)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R Z6727 u46 46),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨Z917,(R Z4389 u109 109),Z917,Z917⟩,⟨(R u4 Z1838 4),Z4935,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2693,Z5582,Z2693,Z2693⟩,⟨Z3574,(R (R Z7000 u64 64) u128 128),Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3633,Z7082,(R u65 Z22 65)⟩,⟨(R u4 Z987 4),(R Z4482 u109 109),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u117 Z1907 117),Z4974,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2717,(R Z5683 u109 109),Z2717,Z2717⟩⟩,⟨⟨(R u65 Z214 65),Z3833,(R (R Z7319 u64 64) u128 128),(R u65 Z214 65)⟩,⟨Z1180,(R Z4626 u109 109),Z1180,Z1180⟩,⟨Z2059,(R (R Z5090 u86 86) u91 91),Z2059,Z2059⟩,⟨(R Z2880 u64 64),Z5799,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u26 Z450 26),Z4053,Z7633,(R u26 Z450 26)⟩,⟨Z1450,(R (R Z4766 u78 78) u86 86),Z1450,Z1450⟩,⟨Z2243,(R Z5218 u91 91),Z2243,Z2243⟩,⟨(R u57 Z3013 57),Z6362,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u47 Z718 47),Z4220,(R u47 Z718 47),(R u47 Z718 47)⟩,⟨Z1706,(R (R Z4878 u78 78) u109 109),Z1706,Z1706⟩,⟨Z2560,(R (R Z5483 u91 91) u109 109),Z2560,Z2560⟩,⟨Z3386,Z6818,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3690,(R Z7114 u46 46),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u53 Z1030 53),Z4525,(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨Z1955,Z5005,Z1955,Z1955⟩,⟨(R u117 Z2741 117),(R Z5713 u106 106),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨Z303,Z3874,(R (R Z7391 u64 64) u128 128),Z303⟩,⟨(R Z1231 u86 86),Z4665,(R Z1231 u86 86),(R Z1231 u86 86)⟩,⟨Z2079,(R Z5113 u86 86),Z2079,Z2079⟩,⟨(R u57 Z2916 57),(R Z5830 u109 109),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z532,Z4094,(R (R Z7687 u64 64) u128 128),Z532⟩,⟨Z1499,(R (R Z4809 u78 78) u91 91),Z1499,Z1499⟩,⟨Z2287,Z5261,Z2287,Z2287⟩,⟨Z3088,(R (R Z6532 u64 64) u128 128),Z3088,Z3088⟩⟩,⟨⟨(R Z757 u111 111),(R Z4326 u91 91),(R Z757 u111 111),(R Z757 u111 111)⟩,⟨Z1765,(R Z4898 u78 78),Z1765,Z1765⟩,⟨Z2613,Z5529,Z2613,Z2613⟩,⟨Z3446,(R (R (R Z6880 u46 46) u64 64) u128 128),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3737,Z7150,(R u4 Z152 4)⟩,⟨Z1088,(R Z4562 u106 106),Z1088,Z1088⟩,⟨Z1976,Z5025,Z1976,Z1976⟩,⟨(R u53 Z2758 53),(R (R Z5753 u106 106) u109 109),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨Z334,Z3963,Z7514,Z334⟩,⟨(R u26 Z1300 26),Z4713,(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨Z2138,(R (R Z5150 u86 86) u106 106),Z2138,Z2138⟩,⟨(R u121 Z2936 121),(R (R Z6026 u64 64) u128 128),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u68 Z586 68),(R Z4134 u86 86),(R (R Z7753 u64 64) u128 128),(R u68 Z586 68)⟩,⟨(R u63 Z1566 63),(R (R Z4841 u78 78) u109 109),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R (R (R Z2399 u78 78) u106 106) u109 109),Z5303,(R (R (R Z2399 u78 78) u106 106) u109 109),(R (R (R Z2399 u78 78) u106 106) u109 109)⟩,⟨(R (R (R Z3181 u46 46) u61 61) u64 64),(R (R Z6670 u64 64) u128 128),(R (R (R Z3181 u46 46) u61 61) u64 64),(R (R (R Z3181 u46 46) u61 61) u64 64)⟩⟩,⟨⟨Z859,(R Z4354 u91 91),Z859,Z859⟩,⟨Z1816,(R Z4922 u91 91),Z1816,Z1816⟩,⟨Z2667,(R Z5559 u109 109),Z2667,Z2667⟩,⟨Z3536,Z6961,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3789,(R (R Z7237 u64 64) u128 128),(R u68 Z169 68)⟩,⟨Z1151,(R Z4591 u109 109),Z1151,Z1151⟩,⟨(R Z2028 u111 111),Z5044,(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨(R u63 (R u53 Z2817 53) 63),(R Z5771 u106 106),(R u63 (R u53 Z2817 53) 63),(R u63 (R u53 Z2817 53) 63)⟩⟩,⟨⟨(R u68 Z379 68),(R (R Z4010 u78 78) u106 106),Z7568,(R u68 Z379 68)⟩,⟨Z1365,(R Z4747 u78 78),Z1365,Z1365⟩,⟨(R u47 Z2200 47),(R (R Z5170 u86 86) u109 109),(R u47 Z2200 47),(R u47 Z2200 47)⟩,⟨(R u57 (R u26 Z2953 26) 57),(R Z6153 u46 46),(R u57 (R u26 Z2953 26) 57),(R u57 (R u26 Z2953 26) 57)⟩⟩,⟨⟨(R Z646 u78 78),(R Z4166 u86 86),(R (R (R Z7814 u46 46) u64 64) u128 128),(R Z646 u78 78)⟩,⟨(R u96 Z1637 96),(R (R (R Z4860 u78 78) u106 106) u109 109),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2454,(R Z5449 u91 91),Z2454,Z2454⟩,⟨Z3325,Z6736,Z3325,Z3325⟩⟩,⟨⟨Z944,Z4396,Z944,Z944⟩,⟨(R u68 Z1854 68),(R (R Z4956 u91 91) u106 106),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2697,(R Z5663 u106 106),Z2697,Z2697⟩,⟨Z3582,(R Z7018 u46 46),Z3582,Z3582⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3642,Z7090,(R u65 Z26 65)⟩,⟨(R u68 Z1002 68),Z4494,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1928,Z4991,Z1928,Z1928⟩,⟨(R u53 Z2724 53),Z5688,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨Z228,Z3840,(R (R Z7342 u64 64) u128 128),Z228⟩,⟨Z1186,(R Z4632 u109 109),Z1186,Z1186⟩,⟨Z2064,(R (R Z5095 u86 86) u91 91),Z2064,Z2064⟩,⟨Z2892,Z5807,Z2892,Z2892⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),(R Z4064 u91 91),(R (R Z7642 u64 64) u128 128),(R (R Z487 u78 78) u90 90)⟩,⟨(R Z1471 u61 61),(R (R Z4776 u78 78) u109 109),(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨Z2254,(R Z5225 u106 106),Z2254,Z2254⟩,⟨(R u121 Z3028 121),Z6424,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨Z722,Z4226,Z722,Z722⟩,⟨Z1729,(R Z4883 u78 78),Z1729,Z1729⟩,⟨Z2583,(R Z5489 u91 91),Z2583,Z2583⟩,⟨Z3413,Z6831,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3707,Z7120,(R u68 (R u65 Z64 65) 68)⟩,⟨(R u53 Z1041 53),Z4530,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z1962,Z5010,Z1962,Z1962⟩,⟨(R u117 Z2745 117),Z5719,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z315,Z3878,Z7492,Z315⟩,⟨(R u57 (R u26 Z1244 26) 57),Z4674,(R u57 (R u26 Z1244 26) 57),(R u57 (R u26 Z1244 26) 57)⟩,⟨Z2083,(R Z5131 u86 86),Z2083,Z2083⟩,⟨(R u57 Z2921 57),Z5838,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R Z544 u91 91),Z4101,(R (R Z7696 u64 64) u128 128),(R Z544 u91 91)⟩,⟨(R u26 Z1507 26),(R Z4815 u78 78),(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R Z2292 u106 106),(R Z5273 u106 106),(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨Z3098,(R (R Z6568 u64 64) u128 128),Z3098,Z3098⟩⟩,⟨⟨(R u80 Z793 80),(R Z4334 u91 91),(R u80 Z793 80),(R u80 Z793 80)⟩,⟨Z1791,(R (R Z4906 u86 86) u91 91),Z1791,Z1791⟩,⟨Z2639,Z5536,Z2639,Z2639⟩,⟨Z3458,(R Z6897 u46 46),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3756,(R (R Z7162 u64 64) u128 128),(R u4 Z157 4)⟩,⟨Z1097,(R Z4567 u106 106),Z1097,Z1097⟩,⟨(R u47 Z1986 47),(R Z5030 u109 109),(R u47 Z1986 47),(R u47 Z1986 47)⟩,⟨(R u53 Z2762 53),(R Z5757 u106 106),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u4 Z346 4),(R (R Z3977 u78 78) u86 86),Z7522,(R u4 Z346 4)⟩,⟨(R u26 Z1311 26),(R (R Z4733 u78 78) u86 86),(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨Z2152,(R (R Z5154 u86 86) u106 106),Z2152,Z2152⟩,⟨(R u121 Z2940 121),Z6054,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u68 Z592 68),(R Z4144 u86 86),(R (R Z7768 u64 64) u128 128),(R u68 Z592 68)⟩,⟨(R u63 Z1571 63),(R Z4845 u78 78),(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨(R u63 (R u47 Z2404 47) 63),(R Z5420 u91 91),(R u63 (R u47 Z2404 47) 63),(R u63 (R u47 Z2404 47) 63)⟩,⟨Z3204,(R (R Z6688 u64 64) u128 128),Z3204,Z3204⟩⟩,⟨⟨(R u26 Z879 26),(R Z4362 u91 91),(R u26 Z879 26),(R u26 Z879 26)⟩,⟨(R u4 Z1825 4),(R Z4927 u106 106),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2677,(R Z5563 u109 109),Z2677,Z2677⟩,⟨Z3548,Z6973,Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3803,(R (R Z7256 u64 64) u128 128),(R u68 Z173 68)⟩,⟨Z1158,Z4596,Z1158,Z1158⟩,⟨Z2033,Z5051,Z2033,Z2033⟩,⟨(R u63 (R u53 Z2821 53) 63),(R Z5776 u106 106),(R u63 (R u53 Z2821 53) 63),(R u63 (R u53 Z2821 53) 63)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4020 u78 78) u109 109),Z7579,(R u1 Z398 1)⟩,⟨(R u26 Z1397 26),(R (R (R Z4753 u78 78) u86 86) u91 91),(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨Z2223,(R Z5175 u86 86),Z2223,Z2223⟩,⟨(R u121 Z2973 121),(R (R Z6168 u64 64) u128 128),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R Z4174 u86 86),(R (R Z7826 u64 64) u128 128),(R (R Z650 u78 78) u109 109)⟩,⟨(R u96 (R u80 Z1644 80) 96),(R (R Z4864 u78 78) u106 106),(R u96 (R u80 Z1644 80) 96),(R u96 (R u80 Z1644 80) 96)⟩,⟨(R u80 Z2493 80),(R Z5457 u91 91),(R u80 Z2493 80),(R u80 Z2493 80)⟩,⟨Z3337,Z6746,Z3337,Z3337⟩⟩,⟨⟨Z966,Z4402,Z966,Z966⟩,⟨(R u68 Z1862 68),(R Z4960 u91 91),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2701,(R Z5667 u106 106),Z2701,Z2701⟩,⟨Z3589,(R (R Z7030 u64 64) u128 128),Z3589,Z3589⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3596,Z7054,(R u1 Z13 1)⟩,⟨(R u4 Z973 4),Z4410,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u53 Z1879 53),Z4967,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2707,Z5673,Z2707,Z2707⟩⟩,⟨⟨(R u1 Z193 1),Z3823,(R (R Z7282 u64 64) u128 128),(R u1 Z193 1)⟩,⟨Z1169,Z4611,Z1169,Z1169⟩,⟨Z2046,(R Z5061 u86 86),Z2046,Z2046⟩,⟨(R u117 Z2844 117),(R Z5790 u109 109),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4029 u78 78),(R (R Z7596 u64 64) u128 128),(R u65 Z424 65)⟩,⟨(R u26 Z1410 26),(R (R Z4759 u78 78) u86 86),(R u26 Z1410 26),(R u26 Z1410 26)⟩,⟨(R Z2236 u111 111),(R Z5210 u91 91),(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R u63 (R u57 Z3000 57) 63),Z6208,(R u63 (R u57 Z3000 57) 63),(R u63 (R u57 Z3000 57) 63)⟩⟩,⟨⟨(R (R Z675 u16 16) u46 46),(R Z4196 u91 91),(R (R (R Z7845 u46 46) u64 64) u128 128),(R (R Z675 u16 16) u46 46)⟩,⟨(R u1 Z1663 1),(R Z4870 u78 78),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z5474 u91 91),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3357,(R Z6775 u46 46),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3665,Z7098,(R u65 Z31 65)⟩,⟨(R u68 Z1012 68),Z4506,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R Z1946 u46 46),Z4996,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u53 Z2732 53),Z5694,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨Z251,Z3860,(R Z7358 u46 46),Z251⟩,⟨(R u96 Z1213 96),(R Z4641 u109 109),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2070,(R (R Z5105 u86 86) u106 106),Z2070,Z2070⟩,⟨(R Z2906 u128 128),(R Z5820 u109 109),(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨Z512,(R Z4083 u106 106),(R Z7656 u46 46),Z512⟩,⟨Z1481,(R (R Z4802 u78 78) u91 91),Z1481,Z1481⟩,⟨Z2267,Z5232,Z2267,Z2267⟩,⟨Z3072,(R (R Z6490 u64 64) u128 128),Z3072,Z3072⟩⟩,⟨⟨(R u80 Z733 80),Z4242,(R u80 Z733 80),(R u80 Z733 80)⟩,⟨Z1744,(R Z4889 u78 78),Z1744,Z1744⟩,⟨Z2605,Z5521,Z2605,Z2605⟩,⟨Z3425,(R (R Z6847 u64 64) u128 128),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3725,(R (R Z7136 u64 64) u128 128),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u117 Z1067 117),(R Z4553 u106 106),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1969,(R Z5016 u106 106),Z1969,Z1969⟩,⟨(R u117 Z2751 117),(R Z5727 u109 109),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z323,Z3883,Z7501,Z323⟩,⟨(R u121 Z1280 121),Z4686,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u57 Z2095 57),(R (R Z5138 u86 86) u106 106),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R u57 Z2929 57) u61 61),Z5844,(R (R u57 Z2929 57) u61 61),(R (R u57 Z2929 57) u61 61)⟩⟩,⟨⟨(R u4 Z561 4),Z4111,(R (R (R Z7729 u46 46) u64 64) u128 128),(R u4 Z561 4)⟩,⟨(R u26 Z1518 26),(R Z4820 u78 78),(R u26 Z1518 26),(R u26 Z1518 26)⟩,⟨(R u47 Z2310 47),(R Z5285 u109 109),(R u47 Z2310 47),(R u47 Z2310 47)⟩,⟨(R Z3103 u128 128),(R (R Z6626 u64 64) u128 128),(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨(R u1 Z814 1),(R Z4342 u91 91),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1799,(R Z4912 u86 86),Z1799,Z1799⟩,⟨Z2658,(R Z5545 u106 106),Z2658,Z2658⟩,⟨Z3505,Z6919,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3778,Z7174,(R u68 Z162 68)⟩,⟨Z1129,(R Z4577 u106 106),Z1129,Z1129⟩,⟨Z2009,Z5036,Z2009,Z2009⟩,⟨(R u117 Z2784 117),(R (R Z5763 u106 106) u109 109),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u68 Z366 68),(R (R Z3990 u78 78) u91 91),(R (R Z7530 u64 64) u128 128),(R u68 Z366 68)⟩,⟨Z1346,(R Z4740 u78 78),Z1346,Z1346⟩,⟨(R Z2162 u46 46),(R Z5161 u86 86),(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨Z2946,(R (R Z6098 u64 64) u128 128),Z2946,Z2946⟩⟩,⟨⟨Z608,(R (R Z4152 u86 86) u106 106),(R Z7783 u46 46),Z608⟩,⟨(R u96 Z1582 96),(R (R Z4851 u78 78) u109 109),(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨(R u63 (R u47 Z2411 47) 63),(R Z5428 u91 91),(R u63 (R u47 Z2411 47) 63),(R u63 (R u47 Z2411 47) 63)⟩,⟨Z3209,(R (R Z6712 u64 64) u128 128),Z3209,Z3209⟩⟩,⟨⟨(R Z914 u90 90),(R Z4382 u106 106),(R Z914 u90 90),(R Z914 u90 90)⟩,⟨(R u4 Z1834 4),Z4932,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2684,Z5569,Z2684,Z2684⟩,⟨Z3568,(R (R Z6991 u64 64) u128 128),Z3568,Z3568⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3613,(R Z7064 u46 46),(R u1 Z18 1)⟩,⟨(R u4 Z982 4),(R Z4473 u106 106),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1893,(R Z4971 u109 109),Z1893,Z1893⟩,⟨Z2714,(R Z5680 u109 109),Z2714,Z2714⟩⟩,⟨⟨(R u65 Z208 65),Z3829,Z7310,(R u65 Z208 65)⟩,⟨Z1177,(R Z4622 u109 109),Z1177,Z1177⟩,⟨Z2056,(R Z5066 u86 86),Z2056,Z2056⟩,⟨Z2866,Z5796,Z2866,Z2866⟩⟩,⟨⟨(R u65 Z431 65),(R Z4038 u78 78),(R (R Z7622 u64 64) u128 128),(R u65 Z431 65)⟩,⟨(R (R Z1444 u90 90) u91 91),(R (R Z4763 u78 78) u86 86),(R (R Z1444 u90 90) u91 91),(R (R Z1444 u90 90) u91 91)⟩,⟨(R Z2240 u111 111),(R Z5215 u91 91),(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨(R u63 (R u57 Z3010 57) 63),Z6253,(R u63 (R u57 Z3010 57) 63),(R u63 (R u57 Z3010 57) 63)⟩⟩,⟨⟨Z705,Z4212,Z705,Z705⟩,⟨(R u65 Z1694 65),(R Z4874 u78 78),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z5478 u91 91),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3382,(R Z6802 u46 46),Z3382,Z3382⟩⟩⟩,⟨⟨⟨Z35,Z3675,(R (R Z7106 u64 64) u128 128),Z35⟩,⟨Z1018,(R Z4521 u109 109),Z1018,Z1018⟩,⟨Z1951,(R Z5002 u106 106),Z1951,Z1951⟩,⟨(R u117 Z2738 117),(R Z5708 u106 106),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R (R Z280 u78 78) u86 86),Z3866,(R Z7384 u46 46),(R (R Z280 u78 78) u86 86)⟩,⟨Z1218,Z4662,Z1218,Z1218⟩,⟨Z2076,(R Z5109 u86 86),Z2076,Z2076⟩,⟨(R Z2910 u128 128),(R Z5825 u109 109),(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨Z518,(R Z4089 u109 109),(R (R Z7677 u64 64) u128 128),Z518⟩,⟨Z1496,(R (R Z4806 u78 78) u91 91),Z1496,Z1496⟩,⟨Z2276,Z5252,Z2276,Z2276⟩,⟨Z3076,Z6501,Z3076,Z3076⟩⟩,⟨⟨(R u80 Z739 80),(R Z4313 u91 91),(R u80 Z739 80),(R u80 Z739 80)⟩,⟨(R Z1762 u106 106),(R Z4894 u78 78),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2609,Z5525,Z2609,Z2609⟩,⟨Z3441,(R (R Z6873 u64 64) u128 128),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3732,(R (R Z7144 u64 64) u128 128),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1079,(R (R Z4558 u106 106) u109 109),Z1079,Z1079⟩,⟨Z1973,(R Z5021 u109 109),Z1973,Z1973⟩,⟨(R u53 Z2755 53),Z5734,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨Z330,(R Z3895 u78 78),(R (R Z7511 u64 64) u128 128),Z330⟩,⟨(R u26 Z1294 26),Z4701,(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨(R u121 Z2123 121),(R Z5146 u86 86),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2933 121),Z5850,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u68 Z580 68),(R (R Z4130 u86 86) u91 91),(R (R Z7740 u64 64) u128 128),(R u68 Z580 68)⟩,⟨(R (R (R Z1551 u78 78) u86 86) u90 90),(R Z4838 u78 78),(R (R (R Z1551 u78 78) u86 86) u90 90),(R (R (R Z1551 u78 78) u86 86) u90 90)⟩,⟨(R (R (R Z2396 u78 78) u106 106) u109 109),Z5294,(R (R (R Z2396 u78 78) u106 106) u109 109),(R (R (R Z2396 u78 78) u106 106) u109 109)⟩,⟨Z3158,(R (R Z6650 u64 64) u128 128),Z3158,Z3158⟩⟩,⟨⟨(R u65 Z845 65),(R Z4348 u91 91),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1813,(R Z4917 u86 86),Z1813,Z1813⟩,⟨Z2663,Z5553,Z2663,Z2663⟩,⟨Z3531,(R (R Z6931 u64 64) u128 128),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3784,Z7205,(R u68 Z166 68)⟩,⟨Z1135,(R Z4582 u106 106),Z1135,Z1135⟩,⟨(R Z2025 u111 111),Z5040,(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨(R u53 Z2807 53),(R Z5768 u106 106),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u68 Z373 68),(R Z4001 u78 78),(R (R Z7545 u64 64) u128 128),(R u68 Z373 68)⟩,⟨Z1358,(R Z4744 u78 78),Z1358,Z1358⟩,⟨(R u47 Z2194 47),(R (R Z5167 u86 86) u109 109),(R u47 Z2194 47),(R u47 Z2194 47)⟩,⟨(R u57 (R u26 Z2950 26) 57),Z6130,(R u57 (R u26 Z2950 26) 57),(R u57 (R u26 Z2950 26) 57)⟩⟩,⟨⟨Z621,(R (R Z4160 u86 86) u109 109),(R (R Z7796 u64 64) u128 128),Z621⟩,⟨(R u96 Z1633 96),(R Z4856 u78 78),(R u96 Z1633 96),(R u96 Z1633 96)⟩,⟨(R u63 (R u47 Z2418 47) 63),(R (R Z5446 u91 91) u109 109),(R u63 (R u47 Z2418 47) 63),(R u63 (R u47 Z2418 47) 63)⟩,⟨Z3317,(R (R Z6730 u64 64) u128 128),Z3317,Z3317⟩⟩,⟨⟨Z935,(R Z4390 u109 109),Z935,Z935⟩,⟨(R u68 Z1848 68),(R Z4952 u91 91),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2694,(R Z5653 u106 106),Z2694,Z2694⟩,⟨Z3575,(R Z7005 u46 46),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3635,Z7085,(R u65 Z23 65)⟩,⟨(R u4 Z989 4),Z4486,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u117 Z1909 117),Z4975,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2718,(R Z5684 u109 109),Z2718,Z2718⟩⟩,⟨⟨(R u65 Z218 65),Z3835,Z7323,(R u65 Z218 65)⟩,⟨Z1181,(R Z4628 u109 109),Z1181,Z1181⟩,⟨Z2060,(R (R (R Z5092 u86 86) u91 91) u106 106),Z2060,Z2060⟩,⟨(R Z2881 u64 64),Z5800,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u26 Z452 26),Z4054,Z7635,(R u26 Z452 26)⟩,⟨Z1459,(R (R Z4769 u78 78) u91 91),Z1459,Z1459⟩,⟨Z2245,(R Z5219 u91 91),Z2245,Z2245⟩,⟨(R u57 Z3014 57),Z6372,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨Z719,(R Z4221 u109 109),Z719,Z719⟩,⟨Z1712,(R (R Z4879 u78 78) u109 109),Z1712,Z1712⟩,⟨Z2576,(R (R Z5484 u91 91) u109 109),Z2576,Z2576⟩,⟨Z3388,(R Z6825 u46 46),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3691,(R (R Z7117 u64 64) u128 128),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u53 Z1032 53),Z4526,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1957,Z5006,Z1957,Z1957⟩,⟨(R u117 Z2742 117),(R Z5715 u106 106),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨Z304,Z3875,(R (R (R Z7394 u46 46) u64 64) u128 128),Z304⟩,⟨Z1235,Z4666,Z1235,Z1235⟩,⟨Z2080,(R (R Z5128 u86 86) u106 106),Z2080,Z2080⟩,⟨(R u57 Z2917 57),(R Z5832 u109 109),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R Z540 u91 91),Z4095,Z7688,(R Z540 u91 91)⟩,⟨Z1500,(R (R Z4810 u78 78) u91 91),Z1500,Z1500⟩,⟨(R Z2289 u106 106),(R (R Z5269 u106 106) u109 109),(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨Z3092,Z6550,Z3092,Z3092⟩⟩,⟨⟨(R u96 (R u80 Z790 80) 96),(R Z4328 u91 91),(R u96 (R u80 Z790 80) 96),(R u96 (R u80 Z790 80) 96)⟩,⟨Z1782,(R Z4899 u78 78),Z1782,Z1782⟩,⟨Z2623,(R Z5532 u106 106),Z2623,Z2623⟩,⟨Z3451,(R (R Z6883 u64 64) u128 128),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3738,(R (R Z7151 u64 64) u128 128),(R u4 Z153 4)⟩,⟨Z1090,(R Z4563 u106 106),Z1090,Z1090⟩,⟨Z1977,Z5026,Z1977,Z1977⟩,⟨(R u53 Z2759 53),(R Z5754 u106 106),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u4 Z335 4),Z3966,Z7517,(R u4 Z335 4)⟩,⟨(R u26 Z1302 26),Z4714,(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨Z2140,(R (R Z5151 u86 86) u106 106),Z2140,Z2140⟩,⟨(R u121 Z2937 121),(R (R Z6028 u64 64) u128 128),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u68 Z587 68),(R Z4141 u86 86),(R (R Z7758 u64 64) u128 128),(R u68 Z587 68)⟩,⟨(R u63 Z1568 63),(R Z4842 u78 78),(R u63 Z1568 63),(R u63 Z1568 63)⟩,⟨(R (R Z2400 u78 78) u106 106),Z5305,(R (R Z2400 u78 78) u106 106),(R (R Z2400 u78 78) u106 106)⟩,⟨(R (R (R Z3182 u46 46) u61 61) u64 64),(R (R Z6672 u64 64) u128 128),(R (R (R Z3182 u46 46) u61 61) u64 64),(R (R (R Z3182 u46 46) u61 61) u64 64)⟩⟩,⟨⟨Z864,(R Z4358 u91 91),Z864,Z864⟩,⟨Z1817,Z4923,Z1817,Z1817⟩,⟨Z2668,(R Z5560 u109 109),Z2668,Z2668⟩,⟨Z3538,(R Z6967 u46 46),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3792,(R (R Z7247 u64 64) u128 128),(R u68 Z170 68)⟩,⟨Z1153,(R Z4592 u109 109),Z1153,Z1153⟩,⟨(R Z2029 u111 111),Z5045,(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u53 Z2818 53),(R Z5772 u106 106),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z387,(R Z4016 u78 78),Z7569,Z387⟩,⟨Z1367,(R Z4748 u78 78),Z1367,Z1367⟩,⟨(R u47 Z2207 47),(R Z5172 u86 86),(R u47 Z2207 47),(R u47 Z2207 47)⟩,⟨(R u57 Z2954 57),(R Z6154 u46 46),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R (R Z647 u78 78) u109 109),(R Z4169 u86 86),(R (R Z7817 u64 64) u128 128),(R (R Z647 u78 78) u109 109)⟩,⟨(R u96 (R u80 Z1638 80) 96),(R (R Z4861 u78 78) u106 106),(R u96 (R u80 Z1638 80) 96),(R u96 (R u80 Z1638 80) 96)⟩,⟨(R u47 Z2459 47),(R Z5450 u91 91),(R u47 Z2459 47),(R u47 Z2459 47)⟩,⟨Z3331,Z6737,Z3331,Z3331⟩⟩,⟨⟨Z950,Z4397,Z950,Z950⟩,⟨(R u68 Z1857 68),(R Z4957 u91 91),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2698,(R (R Z5664 u106 106) u109 109),Z2698,Z2698⟩,⟨Z3583,(R (R Z7021 u64 64) u128 128),Z3583,Z3583⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3644,(R Z7091 u46 46),(R u65 Z27 65)⟩,⟨(R u68 Z1004 68),Z4497,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1931,(R Z4992 u106 106),Z1931,Z1931⟩,⟨(R u53 Z2725 53),Z5689,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨Z242,Z3841,Z7343,Z242⟩,⟨Z1195,(R Z4633 u109 109),Z1195,Z1195⟩,⟨Z2065,(R (R Z5097 u86 86) u91 91),Z2065,Z2065⟩,⟨Z2895,Z5812,Z2895,Z2895⟩⟩,⟨⟨(R (R Z490 u90 90) u106 106),Z4077,Z7643,(R (R Z490 u90 90) u106 106)⟩,⟨(R Z1472 u61 61),(R Z4777 u78 78),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨Z2256,(R Z5227 u109 109),Z2256,Z2256⟩,⟨(R u121 Z3039 121),(R (R Z6446 u64 64) u128 128),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u47 Z723 47),Z4228,(R u47 Z723 47),(R u47 Z723 47)⟩,⟨Z1734,(R Z4884 u78 78),Z1734,Z1734⟩,⟨Z2585,(R Z5490 u91 91),Z2585,Z2585⟩,⟨Z3415,(R Z6835 u46 46),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3710,(R Z7124 u46 46),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u53 Z1043 53),Z4538,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z1963,(R Z5012 u106 106),Z1963,Z1963⟩,⟨(R u117 Z2747 117),Z5720,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨Z316,Z3879,Z7493,Z316⟩,⟨(R u57 (R u26 Z1245 26) 57),Z4678,(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,⟨(R u57 Z2086 57),(R Z5132 u86 86),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2922 57),Z5839,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u4 Z548 4),Z4102,(R (R Z7704 u64 64) u128 128),(R u4 Z548 4)⟩,⟨Z1508,(R (R Z4816 u78 78) u106 106),Z1508,Z1508⟩,⟨Z2293,(R Z5275 u106 106),Z2293,Z2293⟩,⟨(R Z3099 u128 128),Z6569,(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R u96 (R u80 Z794 80) 96),(R (R Z4337 u91 91) u109 109),(R u96 (R u80 Z794 80) 96),(R u96 (R u80 Z794 80) 96)⟩,⟨Z1793,(R Z4907 u86 86),Z1793,Z1793⟩,⟨Z2645,Z5538,Z2645,Z2645⟩,⟨Z3495,(R (R Z6900 u64 64) u128 128),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3762,(R Z7163 u46 46),(R u4 Z158 4)⟩,⟨Z1098,(R Z4569 u106 106),Z1098,Z1098⟩,⟨Z1990,(R Z5031 u109 109),Z1990,Z1990⟩,⟨(R u53 Z2763 53),(R Z5758 u106 106),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u4 Z347 4),(R (R Z3978 u78 78) u86 86),Z7523,(R u4 Z347 4)⟩,⟨(R u26 Z1312 26),(R Z4734 u78 78),(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨(R Z2157 u46 46),(R (R Z5155 u86 86) u106 106),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u121 Z2942 121),Z6062,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z599,(R Z4146 u86 86),Z7771,Z599⟩,⟨(R u63 Z1572 63),(R Z4846 u78 78),(R u63 Z1572 63),(R u63 Z1572 63)⟩,⟨(R u47 Z2405 47),(R (R Z5421 u91 91) u106 106),(R u47 Z2405 47),(R u47 Z2405 47)⟩,⟨(R Z3205 u128 128),(R (R (R Z6697 u46 46) u64 64) u128 128),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R u26 Z882 26),Z4373,(R u26 Z882 26),(R u26 Z882 26)⟩,⟨(R u4 Z1827 4),Z4928,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2678,(R Z5564 u109 109),Z2678,Z2678⟩,⟨Z3550,Z6976,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3805,(R Z7261 u46 46),(R u68 Z174 68)⟩,⟨Z1161,Z4602,Z1161,Z1161⟩,⟨Z2038,Z5052,Z2038,Z2038⟩,⟨(R u53 Z2822 53),(R Z5777 u106 106),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4021 u78 78),(R Z7584 u46 46),(R u65 Z415 65)⟩,⟨(R u26 Z1398 26),(R (R Z4754 u78 78) u86 86),(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨Z2224,(R Z5176 u86 86),Z2224,Z2224⟩,⟨(R u121 Z2974 121),Z6184,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z657,(R Z4177 u86 86),(R (R (R Z7829 u46 46) u64 64) u128 128),Z657⟩,⟨(R u96 (R u80 Z1646 80) 96),(R (R Z4865 u78 78) u106 106),(R u96 (R u80 Z1646 80) 96),(R u96 (R u80 Z1646 80) 96)⟩,⟨(R u80 Z2495 80),(R (R (R Z5465 u91 91) u106 106) u109 109),(R u80 Z2495 80),(R u80 Z2495 80)⟩,⟨Z3341,(R (R Z6747 u64 64) u128 128),Z3341,Z3341⟩⟩,⟨⟨(R Z967 u91 91),Z4404,(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u68 Z1863 68),(R Z4961 u91 91),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2703,(R Z5668 u106 106),Z2703,Z2703⟩,⟨Z3591,(R (R (R Z7033 u46 46) u64 64) u128 128),Z3591,Z3591⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3608,Z7057,(R u1 Z14 1)⟩,⟨(R u4 Z976 4),Z4411,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u53 Z1885 53),Z4968,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2709,Z5674,Z2709,Z2709⟩⟩,⟨⟨(R u65 Z202 65),Z3826,(R (R Z7286 u64 64) u128 128),(R u65 Z202 65)⟩,⟨Z1172,Z4613,Z1172,Z1172⟩,⟨Z2047,(R (R Z5063 u86 86) u106 106),Z2047,Z2047⟩,⟨(R u117 Z2845 117),(R Z5792 u109 109),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4032 u78 78),(R Z7601 u46 46),(R u65 Z427 65)⟩,⟨(R Z1419 u32 32),(R (R (R Z4760 u78 78) u86 86) u109 109),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨(R Z2237 u111 111),(R (R Z5212 u91 91) u106 106),(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨(R u57 Z3001 57),Z6214,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R (R Z676 u16 16) u46 46),Z4198,(R (R Z7848 u64 64) u128 128),(R (R Z676 u16 16) u46 46)⟩,⟨(R u1 Z1668 1),(R Z4871 u78 78),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z5475 u91 91),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3359,Z6777,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3668,Z7099,(R u65 Z32 65)⟩,⟨(R u68 Z1013 68),(R Z4513 u106 106),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R Z1948 u46 46),Z4998,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u53 Z2735 53),Z5695,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R (R Z275 u78 78) u86 86),Z3861,(R (R Z7361 u64 64) u128 128),(R (R Z275 u78 78) u86 86)⟩,⟨Z1215,(R Z4642 u109 109),Z1215,Z1215⟩,⟨Z2071,(R Z5106 u86 86),Z2071,Z2071⟩,⟨(R Z2907 u128 128),(R Z5821 u109 109),(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨Z514,Z4085,(R (R Z7659 u64 64) u128 128),Z514⟩,⟨Z1485,(R (R (R Z4803 u78 78) u91 91) u106 106),Z1485,Z1485⟩,⟨Z2273,Z5233,Z2273,Z2273⟩,⟨(R Z3073 u64 64),(R (R Z6492 u64 64) u128 128),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u80 Z734 80),Z4243,(R u80 Z734 80),(R u80 Z734 80)⟩,⟨Z1750,(R Z4890 u78 78),Z1750,Z1750⟩,⟨Z2606,(R Z5522 u106 106),Z2606,Z2606⟩,⟨Z3427,(R Z6852 u46 46),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3726,Z7137,(R u68 (R u65 Z115 65) 68)⟩,⟨(R u117 Z1069 117),(R Z4554 u106 106),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1970,(R Z5017 u106 106),Z1970,Z1970⟩,⟨(R u117 Z2752 117),(R Z5729 u109 109),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨Z327,Z3884,Z7506,Z327⟩,⟨(R (R Z1282 u90 90) u91 91),Z4688,(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨(R u57 Z2097 57),(R Z5139 u86 86),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u121 Z2930 121),Z5845,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u4 Z566 4),Z4114,Z7733,(R u4 Z566 4)⟩,⟨(R u26 Z1519 26),(R Z4822 u78 78),(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z5286 u109 109),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨(R Z3104 u128 128),(R (R Z6628 u64 64) u128 128),(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨(R u1 Z823 1),(R Z4343 u91 91),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1802,(R (R Z4913 u86 86) u109 109),Z1802,Z1802⟩,⟨Z2659,(R Z5547 u106 106),Z2659,Z2659⟩,⟨Z3506,Z6920,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3780,(R Z7184 u46 46),(R u68 Z163 68)⟩,⟨Z1130,(R Z4578 u106 106),Z1130,Z1130⟩,⟨Z2010,Z5037,Z2010,Z2010⟩,⟨(R u117 Z2785 117),(R (R Z5764 u106 106) u109 109),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u68 Z367 68),(R Z3993 u78 78),(R (R Z7538 u64 64) u128 128),(R u68 Z367 68)⟩,⟨Z1347,(R (R Z4741 u78 78) u106 106),Z1347,Z1347⟩,⟨Z2189,(R Z5163 u86 86),Z2189,Z2189⟩,⟨(R u57 Z2947 57),(R (R Z6100 u64 64) u128 128),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z609,(R Z4155 u86 86),(R (R Z7786 u64 64) u128 128),Z609⟩,⟨(R u96 Z1587 96),(R Z4852 u78 78),(R u96 Z1587 96),(R u96 Z1587 96)⟩,⟨(R u63 (R u47 Z2413 47) 63),(R Z5429 u91 91),(R u63 (R u47 Z2413 47) 63),(R u63 (R u47 Z2413 47) 63)⟩,⟨(R u63 (R u47 Z3230 47) 63),Z6718,(R u63 (R u47 Z3230 47) 63),(R u63 (R u47 Z3230 47) 63)⟩⟩,⟨⟨(R (R Z915 u86 86) u90 90),(R Z4384 u106 106),(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,⟨(R u4 Z1836 4),Z4933,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2691,Z5570,Z2691,Z2691⟩,⟨Z3569,Z6992,Z3569,Z3569⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3620,Z7066,(R u65 Z20 65)⟩,⟨(R u4 Z984 4),(R Z4474 u106 106),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u117 Z1900 117),Z4972,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2715,(R Z5681 u109 109),Z2715,Z2715⟩⟩,⟨⟨(R u65 Z212 65),Z3830,Z7314,(R u65 Z212 65)⟩,⟨Z1178,(R Z4624 u109 109),Z1178,Z1178⟩,⟨Z2057,(R Z5068 u86 86),Z2057,Z2057⟩,⟨Z2869,Z5797,Z2869,Z2869⟩⟩,⟨⟨Z436,(R Z4042 u78 78),(R (R (R Z7629 u46 46) u64 64) u128 128),Z436⟩,⟨Z1447,(R (R Z4764 u78 78) u86 86),Z1447,Z1447⟩,⟨(R Z2241 u111 111),(R Z5216 u91 91),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R u63 (R u57 Z3011 57) 63),Z6254,(R u63 (R u57 Z3011 57) 63),(R u63 (R u57 Z3011 57) 63)⟩⟩,⟨⟨Z716,(R Z4214 u106 106),Z716,Z716⟩,⟨(R u65 Z1698 65),(R (R Z4876 u78 78) u109 109),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R Z5481 u91 91) u109 109),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3384,(R (R Z6805 u64 64) u128 128),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3677,Z7108,(R u4 (R u1 Z36 1) 4)⟩,⟨Z1023,(R Z4522 u109 109),Z1023,Z1023⟩,⟨Z1952,Z5003,Z1952,Z1952⟩,⟨(R u117 Z2739 117),(R (R Z5709 u106 106) u109 109),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨Z281,Z3868,(R (R Z7387 u64 64) u128 128),Z281⟩,⟨(R u96 Z1226 96),Z4663,(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2077,(R Z5111 u86 86),Z2077,Z2077⟩,⟨(R Z2911 u128 128),(R Z5826 u109 109),(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨Z523,(R Z4090 u109 109),(R (R Z7681 u64 64) u128 128),Z523⟩,⟨Z1497,(R (R Z4807 u78 78) u91 91),Z1497,Z1497⟩,⟨Z2278,Z5254,Z2278,Z2278⟩,⟨Z3086,Z6508,Z3086,Z3086⟩⟩,⟨⟨Z742,(R Z4314 u91 91),Z742,Z742⟩,⟨(R Z1763 u106 106),(R Z4895 u78 78),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2610,Z5526,Z2610,Z2610⟩,⟨Z3443,(R Z6874 u46 46),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3733,Z7145,(R u4 Z145 4)⟩,⟨Z1084,(R (R Z4559 u106 106) u109 109),Z1084,Z1084⟩,⟨Z1974,Z5022,Z1974,Z1974⟩,⟨(R u53 Z2756 53),Z5735,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨Z332,(R Z3935 u106 106),Z7512,Z332⟩,⟨(R u26 Z1296 26),Z4702,(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨(R u121 Z2125 121),(R (R Z5148 u86 86) u106 106),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2934 121),Z5989,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u68 Z581 68),(R (R Z4132 u86 86) u91 91),Z7746,(R u68 Z581 68)⟩,⟨Z1553,(R (R Z4839 u78 78) u106 106),Z1553,Z1553⟩,⟨(R (R (R Z2397 u78 78) u106 106) u109 109),Z5295,(R (R (R Z2397 u78 78) u106 106) u109 109),(R (R (R Z2397 u78 78) u106 106) u109 109)⟩,⟨(R (R (R Z3179 u46 46) u61 61) u64 64),(R (R Z6652 u64 64) u128 128),(R (R (R Z3179 u46 46) u61 61) u64 64),(R (R (R Z3179 u46 46) u61 61) u64 64)⟩⟩,⟨⟨(R u65 Z849 65),(R Z4350 u91 91),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1814,(R Z4918 u86 86),Z1814,Z1814⟩,⟨Z2665,Z5555,Z2665,Z2665⟩,⟨Z3533,Z6946,Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3786,(R (R Z7214 u64 64) u128 128),(R u68 Z167 68)⟩,⟨Z1137,(R Z4589 u109 109),Z1137,Z1137⟩,⟨Z2026,Z5042,Z2026,Z2026⟩,⟨(R u63 (R u53 Z2808 53) 63),(R Z5769 u106 106),(R u63 (R u53 Z2808 53) 63),(R u63 (R u53 Z2808 53) 63)⟩⟩,⟨⟨(R u80 (R u68 Z377 68) 80),(R Z4002 u78 78),(R (R Z7556 u64 64) u128 128),(R u80 (R u68 Z377 68) 80)⟩,⟨Z1363,(R Z4745 u78 78),Z1363,Z1363⟩,⟨(R u47 Z2196 47),(R (R Z5168 u86 86) u109 109),(R u47 Z2196 47),(R u47 Z2196 47)⟩,⟨(R u57 Z2951 57),Z6134,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z637,(R Z4162 u86 86),(R Z7799 u46 46),Z637⟩,⟨(R u96 Z1634 96),(R Z4857 u78 78),(R u96 Z1634 96),(R u96 Z1634 96)⟩,⟨(R u63 (R u47 Z2420 47) 63),(R Z5447 u91 91),(R u63 (R u47 Z2420 47) 63),(R u63 (R u47 Z2420 47) 63)⟩,⟨Z3319,Z6732,Z3319,Z3319⟩⟩,⟨⟨Z938,(R Z4392 u109 109),Z938,Z938⟩,⟨(R u68 Z1851 68),(R Z4954 u91 91),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2695,Z5656,Z2695,Z2695⟩,⟨Z3577,(R (R Z7008 u64 64) u128 128),Z3577,Z3577⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3637,Z7086,(R u65 Z24 65)⟩,⟨(R u4 Z990 4),Z4489,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u117 Z1913 117),Z4976,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2721 53),(R Z5685 u109 109),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u65 Z219 65),Z3837,(R (R Z7331 u64 64) u128 128),(R u65 Z219 65)⟩,⟨Z1182,(R Z4629 u109 109),Z1182,Z1182⟩,⟨Z2061,(R (R Z5093 u86 86) u91 91),Z2061,Z2061⟩,⟨(R Z2883 u64 64),Z5803,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u26 Z459 26),Z4055,Z7637,(R u26 Z459 26)⟩,⟨(R Z1469 u61 61),(R (R Z4774 u78 78) u106 106),(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨Z2248,(R Z5220 u91 91),Z2248,Z2248⟩,⟨(R u57 Z3015 57),(R (R Z6398 u64 64) u128 128),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u47 Z720 47),(R Z4222 u109 109),(R u47 Z720 47),(R u47 Z720 47)⟩,⟨Z1717,(R (R Z4880 u78 78) u109 109),Z1717,Z1717⟩,⟨Z2581,(R (R Z5486 u91 91) u109 109),Z2581,Z2581⟩,⟨Z3390,(R (R Z6828 u64 64) u128 128),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3692,Z7118,(R u68 (R u65 Z62 65) 68)⟩,⟨(R u53 Z1033 53),Z4527,(R u53 Z1033 53),(R u53 Z1033 53)⟩,⟨Z1959,Z5008,Z1959,Z1959⟩,⟨(R u117 Z2743 117),(R Z5717 u109 109),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨Z306,Z3876,(R (R Z7397 u64 64) u128 128),Z306⟩,⟨(R u57 (R u26 Z1239 26) 57),Z4668,(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨Z2081,(R Z5129 u86 86),Z2081,Z2081⟩,⟨(R u57 Z2918 57),(R Z5833 u109 109),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z541,Z4097,Z7689,Z541⟩,⟨(R u26 Z1505 26),(R (R Z4811 u78 78) u91 91),(R u26 Z1505 26),(R u26 Z1505 26)⟩,⟨(R Z2290 u106 106),(R Z5270 u106 106),(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨Z3093,(R (R Z6565 u64 64) u128 128),Z3093,Z3093⟩⟩,⟨⟨(R u80 Z791 80),(R (R Z4330 u91 91) u106 106),(R u80 Z791 80),(R u80 Z791 80)⟩,⟨Z1787,(R Z4901 u78 78),Z1787,Z1787⟩,⟨Z2634,(R Z5534 u109 109),Z2634,Z2634⟩,⟨Z3454,Z6888,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3739,(R (R Z7157 u64 64) u128 128),(R u4 Z154 4)⟩,⟨Z1092,(R Z4565 u106 106),Z1092,Z1092⟩,⟨(R u47 Z1982 47),Z5027,(R u47 Z1982 47),(R u47 Z1982 47)⟩,⟨(R u53 Z2760 53),(R Z5755 u106 106),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u4 Z340 4),(R Z3975 u78 78),(R Z7518 u46 46),(R u4 Z340 4)⟩,⟨(R u26 Z1305 26),Z4721,(R u26 Z1305 26),(R u26 Z1305 26)⟩,⟨Z2145,(R (R Z5152 u86 86) u106 106),Z2145,Z2145⟩,⟨(R u121 Z2938 121),Z6036,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u80 (R u68 Z589 68) 80),(R Z4142 u86 86),(R (R Z7762 u64 64) u128 128),(R u80 (R u68 Z589 68) 80)⟩,⟨(R u63 Z1569 63),(R Z4843 u78 78),(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨(R u47 Z2402 47),Z5310,(R u47 Z2402 47),(R u47 Z2402 47)⟩,⟨(R (R Z3183 u46 46) u61 61),(R (R Z6685 u64 64) u128 128),(R (R Z3183 u46 46) u61 61),(R (R Z3183 u46 46) u61 61)⟩⟩,⟨⟨(R u26 Z869 26),(R Z4359 u91 91),(R u26 Z869 26),(R u26 Z869 26)⟩,⟨Z1818,Z4925,Z1818,Z1818⟩,⟨Z2671,(R Z5561 u109 109),Z2671,Z2671⟩,⟨Z3540,(R (R Z6970 u64 64) u128 128),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3799,Z7248,(R u68 Z171 68)⟩,⟨Z1155,Z4594,Z1155,Z1155⟩,⟨Z2030,Z5048,Z2030,Z2030⟩,⟨(R u53 Z2819 53),(R Z5774 u106 106),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4017 u78 78) u109 109),(R Z7574 u46 46),(R u1 Z389 1)⟩,⟨Z1394,(R Z4749 u78 78),Z1394,Z1394⟩,⟨Z2217,(R Z5173 u86 86),Z2217,Z2217⟩,⟨(R u57 (R u26 Z2955 26) 57),(R (R Z6165 u64 64) u128 128),(R u57 (R u26 Z2955 26) 57),(R u57 (R u26 Z2955 26) 57)⟩⟩,⟨⟨(R (R Z648 u78 78) u109 109),(R Z4170 u86 86),(R Z7819 u46 46),(R (R Z648 u78 78) u109 109)⟩,⟨(R u96 (R u80 Z1640 80) 96),(R (R Z4862 u78 78) u106 106),(R u96 (R u80 Z1640 80) 96),(R u96 (R u80 Z1640 80) 96)⟩,⟨(R (R (R Z2480 u16 16) u46 46) u64 64),(R (R Z5454 u91 91) u106 106),(R (R (R Z2480 u16 16) u46 46) u64 64),(R (R (R Z2480 u16 16) u46 46) u64 64)⟩,⟨Z3333,Z6738,Z3333,Z3333⟩⟩,⟨⟨Z956,Z4398,Z956,Z956⟩,⟨(R u68 Z1859 68),(R (R Z4958 u91 91) u109 109),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2699,(R Z5665 u106 106),Z2699,Z2699⟩,⟨Z3585,(R Z7023 u46 46),Z3585,Z3585⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3645,Z7093,(R u65 Z28 65)⟩,⟨(R u68 Z1006 68),Z4498,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1937,Z4993,Z1937,Z1937⟩,⟨(R u53 Z2726 53),Z5690,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨Z248,Z3854,(R Z7349 u46 46),Z248⟩,⟨Z1198,(R Z4634 u109 109),Z1198,Z1198⟩,⟨Z2066,(R (R Z5100 u86 86) u91 91),Z2066,Z2066⟩,⟨Z2898,(R Z5817 u109 109),Z2898,Z2898⟩⟩,⟨⟨(R (R (R Z491 u78 78) u90 90) u106 106),Z4080,(R Z7648 u46 46),(R (R (R Z491 u78 78) u90 90) u106 106)⟩,⟨(R Z1473 u61 61),(R Z4782 u78 78),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨Z2258,Z5228,Z2258,Z2258⟩,⟨(R (R Z3050 u91 91) u127 127),(R (R Z6448 u64 64) u128 128),(R (R Z3050 u91 91) u127 127),(R (R Z3050 u91 91) u127 127)⟩⟩,⟨⟨(R u47 Z724 47),Z4230,(R u47 Z724 47),(R u47 Z724 47)⟩,⟨Z1735,(R Z4885 u78 78),Z1735,Z1735⟩,⟨Z2598,(R Z5491 u91 91),Z2598,Z2598⟩,⟨Z3417,(R (R Z6838 u64 64) u128 128),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3712,(R (R Z7127 u64 64) u128 128),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u117 Z1062 117),Z4542,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1965,(R (R Z5013 u106 106) u109 109),Z1965,Z1965⟩,⟨(R u117 Z2748 117),Z5723,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z317,Z3880,Z7494,Z317⟩,⟨(R u57 Z1248 57),Z4681,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u57 Z2089 57),(R Z5133 u86 86),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z2926 57),Z5840,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u4 Z554 4),Z4106,(R (R Z7711 u64 64) u128 128),(R u4 Z554 4)⟩,⟨Z1509,(R Z4817 u78 78),Z1509,Z1509⟩,⟨(R Z2294 u106 106),(R Z5277 u109 109),(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨(R Z3100 u128 128),Z6581,(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨(R u96 (R u80 Z803 80) 96),(R (R Z4338 u91 91) u109 109),(R u96 (R u80 Z803 80) 96),(R u96 (R u80 Z803 80) 96)⟩,⟨Z1794,(R Z4909 u86 86),Z1794,Z1794⟩,⟨Z2646,(R Z5542 u106 106),Z2646,Z2646⟩,⟨Z3498,Z6903,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3763,(R (R Z7166 u64 64) u128 128),(R u68 Z159 68)⟩,⟨Z1100,(R Z4570 u106 106),Z1100,Z1100⟩,⟨(R u47 Z1995 47),(R Z5032 u109 109),(R u47 Z1995 47),(R u47 Z1995 47)⟩,⟨(R u117 Z2780 117),(R Z5759 u106 106),(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u4 Z353 4),(R (R Z3980 u78 78) u86 86),Z7526,(R u4 Z353 4)⟩,⟨(R u26 Z1313 26),(R (R Z4736 u78 78) u91 91),(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨(R Z2158 u46 46),(R (R Z5157 u86 86) u109 109),(R Z2158 u46 46),(R Z2158 u46 46)⟩,⟨(R u121 Z2943 121),Z6076,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z602,(R (R Z4149 u86 86) u106 106),(R Z7772 u46 46),Z602⟩,⟨(R u63 Z1573 63),(R Z4847 u78 78),(R u63 Z1573 63),(R u63 Z1573 63)⟩,⟨(R u47 Z2406 47),(R (R Z5423 u91 91) u109 109),(R u47 Z2406 47),(R u47 Z2406 47)⟩,⟨(R Z3206 u128 128),(R (R (R Z6698 u46 46) u64 64) u128 128),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨Z887,Z4374,Z887,Z887⟩,⟨(R u4 Z1828 4),(R Z4929 u109 109),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2679,Z5566,Z2679,Z2679⟩,⟨Z3563,(R Z6978 u46 46),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3806,(R (R Z7264 u64 64) u128 128),(R u1 Z176 1)⟩,⟨Z1162,Z4604,Z1162,Z1162⟩,⟨Z2041,Z5054,Z2041,Z2041⟩,⟨(R u117 Z2833 117),(R Z5781 u106 106),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4024 u78 78),(R (R Z7587 u64 64) u128 128),(R u65 Z418 65)⟩,⟨Z1403,(R (R Z4756 u78 78) u86 86),Z1403,Z1403⟩,⟨Z2225,(R Z5181 u86 86),Z2225,Z2225⟩,⟨(R u121 Z2977 121),Z6188,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z658,(R Z4178 u86 86),(R (R Z7832 u64 64) u128 128),Z658⟩,⟨(R u96 (R u80 Z1649 80) 96),(R (R Z4866 u78 78) u106 106),(R u96 (R u80 Z1649 80) 96),(R u96 (R u80 Z1649 80) 96)⟩,⟨(R u80 Z2498 80),(R (R Z5466 u91 91) u106 106),(R u80 Z2498 80),(R u80 Z2498 80)⟩,⟨Z3351,Z6755,Z3351,Z3351⟩⟩,⟨⟨(R Z968 u91 91),Z4405,(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u68 Z1864 68),(R Z4962 u91 91),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2704,(R Z5669 u106 106),Z2704,Z2704⟩,⟨Z3593,(R (R Z7036 u64 64) u128 128),Z3593,Z3593⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34409 ok34409)
